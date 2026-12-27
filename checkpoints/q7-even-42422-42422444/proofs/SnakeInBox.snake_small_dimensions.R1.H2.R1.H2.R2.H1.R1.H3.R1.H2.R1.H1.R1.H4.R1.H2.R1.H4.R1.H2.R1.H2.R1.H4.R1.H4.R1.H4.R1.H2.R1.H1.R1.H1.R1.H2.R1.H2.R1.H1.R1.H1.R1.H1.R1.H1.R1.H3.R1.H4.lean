import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s18451 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 1098953083654127624) (lf 1204363) (lf 1204363)) (lf 4228341807) (lf 14967070927) (lf 963877533110681628)) (node (node (lf 116558702772370) (lf 891790796242960398) (lf 116558702772370) (lf 116558702772370)) (lf 99135754527527676485861384) (lf 1135039063399415980) (lf 6862945485923151052828)) (node (node (lf 1319071) (lf 1062964968028782618) (lf 1319071) (lf 1319071)) (lf 7583965263) (lf 16577650871) (lf 8043735266125826129950)) (node (node (lf 3892740147) (lf 1126008766681628722) (lf 3892740147) (lf 3892740147)) (lf 135804116066455) (lf 3490073) (lf 115459526115354))) (node (node (node (lf 92369178460297) (lf 76968230076428) (lf 92369178460297) (lf 92369178460297)) (lf 499769) (lf 1827033) (lf 963883583041880142)) (node (node (lf 963870386017198226) (lf 1125982378402201622) (lf 963870386017198226) (lf 963870386017198226)) (lf 7969930299079227113608) (lf 1974385) (lf 8043618171436002656284)) (node (node (lf 11879653513) (lf 108856349179940) (lf 11879653513) (lf 11879653513)) (lf 5772050515) (lf 1121530463204868280) (lf 8043699252721969889338)) (node (node (lf 3825655833) (lf 8781596042767016542276) (lf 3825655833) (lf 3825655833)) (lf 14564384921) (lf 3375425) (lf 134149076582436))) (node (node (node (lf 774704907479523466) (lf 891789696731332620) (lf 774704907479523466) (lf 774704907479523466)) (lf 1630403) (lf 65978214719528) (lf 6862963493724590800912)) (node (node (lf 50031738740763) (lf 108856349065242) (lf 50031738740763) (lf 50031738740763)) (lf 130306155323533) (lf 16846332147) (lf 7527046288075924013086)) (node (node (lf 130304007577741) (lf 1071965570347876388) (lf 130304007577741) (lf 130304007577741)) (lf 14564368595) (lf 114852675792889672658288700) (lf 725162012505718792)) (node (lf 1531963) (lf 104576584825608357357961242) (lf 3359067) (lf 7231763262812585050120))) (node (node (node (lf 927837190414786698) (lf 882783596853805070) (lf 927837190414786698) (lf 927837190414786698)) (lf 5235081287) (lf 68727060930637) (lf 9297870665461944008728)) (node (node (lf 34636696870935) (lf 137447141163034) (lf 34636696870935) (lf 34636696870935)) (lf 7449731087) (lf 136905641074869) (lf 7379535385880762466334)) (node (node (lf 1071961176731410574) (lf 1126034055449444388) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 65426781003799) (lf 137454927200446) (lf 1107974028549603342)) (node (lf 4094124077) (lf 6241755165) (lf 3473785) (lf 1125974681820807176)))) (node (node (node (node (lf 106505) (lf 7748515291257270468616) (lf 106505) (lf 106505)) (lf 12819325111) (lf 14967038111) (lf 878304192522305566)) (node (node (lf 1237015) (lf 8781532962685419290638) (lf 1237015) (lf 1237015)) (lf 110514274869385) (lf 7517102158) (lf 8043555121041219354652)) (node (node (lf 29140078370853) (lf 1126015363751493658) (lf 29140078370853) (lf 29140078370853)) (lf 5436416017) (lf 66528440393785) (lf 9298140884738121613342)) (node (node (lf 64324987412517) (lf 1098993765584617522) (lf 64324987412517) (lf 64324987412517)) (lf 5973401685) (lf 3440925) (lf 130852689133594))) (node (node (node (lf 900812294652559497) (lf 945832893064888332) (lf 900812294652559497) (lf 900812294652559497)) (lf 96718788214909369626001440) (lf 1810641) (lf 6346364587667236257808)) (node (node (lf 10330428900450345598984) (lf 945838390623109142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 6040436812) (lf 111225898279995991998988336) (lf 8043681221830785957916)) (node (node (lf 15637749897) (lf 130849266090020) (lf 15637749897) (lf 15637749897)) (lf 118211795902611) (lf 8255127610) (lf 8043744288718243676218)) (node (node (lf 3825541145) (lf 9076861041537218084932) (lf 3825541145) (lf 3825541145)) (lf 14564270233) (lf 3506497) (lf 891820487016497220))) (node (node (node (lf 1171471) (lf 1107962482066341900) (lf 1171471) (lf 1171471)) (lf 5167980613) (lf 136905372803241) (lf 9297933711458680799248)) (node (node (lf 1286173) (lf 130849265975322) (lf 1286173) (lf 1286173)) (lf 130306960629901) (lf 16846315731) (lf 6862972508620426952734)) (node (node (lf 1062952877965025420) (lf 1062964968028782628) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14295916741) (lf 139105067245789) (lf 1071945231127920648)) (node (lf 8254906427) (lf 137453853442267) (lf 3473761) (lf 675614714251886600))) (node (node (node (lf 82209907429036952849072140) (lf 1107963581577773070) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 963883583378350274) (lf 68177238007852) (lf 6346391615862070296604)) (node (node (lf 52231030431771) (lf 1062957271447273498) (lf 52231030431771) (lf 52231030431771)) (lf 131405666967751) (lf 1135041812513849524) (lf 8043618172535514284062)) (node (node (lf 3288670225) (lf 1044942872669356082) (lf 3288670225) (lf 3288670225)) (lf 135804250415315) (lf 1056881) (lf 1062938032812687382)) (node (lf 8389107765) (lf 14832853149) (lf 3416479) (lf 945830694041714696)))) (node (node (node (node (lf 565261) (lf 8781596009781667708936) (lf 565261) (lf 565261)) (lf 1564855) (lf 778333) (lf 1080971123556745246)) (node (node (lf 47832447049751) (lf 882787994900316182) (lf 47832447049751) (lf 47832447049751)) (lf 119310502125705) (lf 16175194347) (lf 8043591149838238384156)) (node (node (lf 12215238824) (lf 1099008059235991578) (lf 12215238824) (lf 12215238824)) (lf 16174948559) (lf 113643749955258445145505848) (lf 8043618178033072422952)) (node (node (lf 65424633258007) (lf 1108015258624950322) (lf 65424633258007) (lf 65424633258007)) (lf 8120901717) (lf 3408159) (lf 107756703219745))) (node (node (node (lf 3020038157) (lf 1125976880844062732) (lf 3020038157) (lf 3020038157)) (lf 1548473) (lf 999920078052524192) (lf 8043483056850111528976)) (node (node (lf 10268893321) (lf 891795194289471510) (lf 10268893321) (lf 10268893321)) (lf 1679437) (lf 132507192107185) (lf 8043735265026314502172)) (node (node (lf 475180) (lf 891820483057057828) (lf 475180) (lf 475180)) (lf 8929206032956583854226) (lf 9298289549712696230074) (lf 7896161338824648720460)) (node (node (lf 12416639129) (lf 9224317901636362715206) (lf 12416639129) (lf 12416639129)) (lf 67626206978075) (lf 3490121) (lf 5239505895649074839560))) (node (node (node (lf 43433863667727) (lf 7748524300655548481548) (lf 43433863667727) (lf 43433863667727)) (lf 117111747322053) (lf 136355549880488) (lf 6862891440528599253016)) (node (node (lf 10478164998020239958042) (lf 107756703334426) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 1695823) (lf 68727329169461) (lf 9150368773764572102686)) (node (node (lf 7449485359) (lf 1126015363751493668) (lf 7449485359) (lf 7449485359)) (lf 14832804037) (lf 1139544861982818492) (lf 88520081571852)) (node (lf 67623924949019) (lf 6241869909) (lf 3375473) (lf 882780298318921736))) (node (node (node (lf 7674638256168252850316) (lf 891790796242845710) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1646665) (lf 132507057873069) (lf 7379409283991684235292)) (node (node (lf 999903581619609750) (lf 1126007667169984538) (lf 999903581619609750) (lf 999903581619609750)) (lf 131405532684431) (lf 65978684325942) (lf 8043681222930297585694)) (node (node (lf 11879702673) (lf 1107993268392067122) (lf 11879702673) (lf 11879702673)) (lf 135804653068499) (lf 3547567) (lf 2416189466)) (node (lf 12685107381) (lf 14832738461) (lf 3539325) (lf 1107960283042971656)))) (node (node (node (node (lf 22541666230281) (lf 639588115316588556) (lf 22541666230281) (lf 22541666230281)) (lf 516157) (lf 1056857) (lf 1135014320964337722)) (node (node (lf 100615985488019) (lf 1062931982679490582) (lf 100615985488019) (lf 100615985488019)) (lf 128107668906181) (lf 16040943823) (lf 7527109337371195686940)) (node (node (lf 1384489) (lf 1108019656671526938) (lf 1384489) (lf 1384489)) (lf 14027432081) (lf 1121531563521933528) (lf 8043618181331607306286)) (node (node (lf 12819292311) (lf 7748524331441874059332) (lf 12819292311) (lf 12819292311)) (lf 8120901657) (lf 3506479) (lf 115457378631716))) (node (node (node (lf 86321394720907) (lf 945832893064970252) (lf 86321394720907) (lf 86321394720907)) (lf 1515681) (lf 1908841) (lf 8043492064049366286352)) (node (node (lf 7969822190145161576584) (lf 7748515298953851863062) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 5167947789) (lf 1085498367919390896) (lf 9298140883638609985564)) (node (node (lf 3020201997) (lf 1107993268392067108) (lf 3020201997) (lf 3020201997)) (lf 64327135158341) (lf 68727732019261) (lf 88520216551438)) (node (lf 16711622837) (lf 8255135827) (lf 3539285) (lf 8781280757807751200776))) (node (node (node (lf 96217938927759) (lf 675618011847245838) (lf 96217938927759) (lf 96217938927759)) (lf 116561924366530) (lf 16040960235) (lf 7600770210677578252312)) (node (node (lf 14832345229) (lf 129749620244506) (lf 14832345229) (lf 14832345229)) (lf 7449731143) (lf 139104664576213) (lf 7822230222052832739358)) (node (node (lf 11879702671) (lf 1071986461069115428) (lf 11879702671) (lf 11879702671)) (lf 65426915254355) (lf 16846282943) (lf 78067741761550)) (node (lf 137451705696443) (lf 6241820749) (lf 3539313) (lf 1062924286098096136))) (node (node (node (lf 14161207443) (lf 1071934784022020110) (lf 14161207443) (lf 14161207443)) (lf 57729259986953) (lf 139104396091565) (lf 8043492070646436053020)) (node (node (lf 270367) (lf 1071965570347876378) (lf 270367) (lf 270367)) (lf 8781650092566125265038) (lf 16712130775) (lf 8855364983772758523934)) (node (node (lf 11879653521) (lf 1062958370958917682) (lf 11879653521) (lf 11879653521)) (lf 135804116164759) (lf 3522833) (lf 107756703195162)) (node (lf 16980091061) (lf 6376054863) (lf 878304192388087836) (lf 945830694041829384))))) (node (node (node (node (node (lf 1597579) (lf 1107960283043086344) (lf 1597579) (lf 1597579)) (lf 4228341791) (lf 1827035) (lf 981891931620196380)) (node (node (lf 116560313385106) (lf 945833992576712718) (lf 116560313385106) (lf 116560313385106)) (lf 114912455614661) (lf 1135037413930401964) (lf 8043537106642709839900)) (node (node (lf 1319069) (lf 1071972167417741338) (lf 1319069) (lf 1319069)) (lf 5436465169) (lf 2039929) (lf 8043744273325080887326)) (node (node (lf 3892756531) (lf 1044950569250865202) (lf 3892756531) (lf 3892756531)) (lf 9076798002144061571270) (lf 3522841) (lf 127554154201114))) (node (node (node (lf 109961364504713) (lf 76969169600524) (lf 109961364504713) (lf 109961364504713)) (lf 499761) (lf 1827025) (lf 963886881576763476)) (node (node (lf 963870386419859607) (lf 82466727821334) (lf 963870386419859607) (lf 963870386419859607)) (lf 8560262142083443769480) (lf 62129856946281) (lf 8855274910680699322396)) (node (node (lf 15637815465) (lf 115454224252964) (lf 15637815465) (lf 15637815465)) (lf 6040485971) (lf 2056315) (lf 8043708259921224646714)) (node (node (lf 8120639543) (lf 9002956971651933814852) (lf 8120639543) (lf 8120639543)) (lf 14564368585) (lf 3408193) (lf 107762944606258))) (node (node (node (lf 918820095555379338) (lf 945832893065084940) (lf 918820095555379338) (lf 918820095555379338)) (lf 1728707) (lf 61579698176040) (lf 7527046280379342618640)) (node (node (lf 49480036745243) (lf 115454224138266) (lf 49480036745243) (lf 49480036745243)) (lf 130306960629957) (lf 16443662547) (lf 8043555122140730982430)) (node (node (lf 130304812884109) (lf 1098987168514752548) (lf 130304812884109) (lf 130304812884109)) (lf 121510330785989) (lf 114852675792889672121417788) (lf 74769005494280)) (node (lf 67624059232283) (lf 138003542139091) (lf 3375457) (lf 7305550239107557474312))) (node (node (node (lf 927837191354318991) (lf 891790796242763790) (lf 927837191354318991) (lf 927837191354318991)) (lf 5771952199) (lf 68727060930605) (lf 8043618169236979400728)) (node (node (lf 52228882915351) (lf 891820483057057818) (lf 52228882915351) (lf 52228882915351)) (lf 61028197523471) (lf 1135043461982863572) (lf 7527109338470707314718)) (node (node (lf 3288719377) (lf 1126035154961088548) (lf 3288719377) (lf 3288719377)) (lf 65426780905495) (lf 135255903944894) (lf 1125988427059118094)) (node (lf 4094124061) (lf 8389369885) (lf 3506553) (lf 74770146426888)))) (node (node (node (node (lf 303113) (lf 9224254817156718952456) (lf 303113) (lf 303113)) (lf 12819325103) (lf 1827023) (lf 927848736225869854)) (node (node (lf 30238650343447) (lf 8781596013080202592270) (lf 30238650343447) (lf 30238650343447)) (lf 128107132035271) (lf 7517102126) (lf 9297933718055750565916)) (node (node (lf 3557138469) (lf 1062977062656868378) (lf 3557138469) (lf 3557138469)) (lf 7583965201) (lf 66528440295513) (lf 9150666011339979096094)) (node (node (lf 11363716799950966136868) (lf 1108000964973576242) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 5973401673) (lf 3473693) (lf 134151224066074))) (node (node (node (lf 9597722763) (lf 1062926485121351692) (lf 9597722763) (lf 9597722763)) (lf 1564861) (lf 1810593) (lf 5829873768000938803216)) (node (node (lf 10330573028833030774806) (lf 1071939182068531222) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 639052) (lf 111225898279995991730552880) (lf 8043699236229295472668)) (node (node (lf 1044936280432255112) (lf 134148203626532) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 8929206034056162730178) (lf 16980599027) (lf 8855419042361449857082)) (node (node (lf 8120639513) (lf 9076897070334237114436) (lf 8120639513) (lf 8120639513)) (lf 16711884953) (lf 3522881) (lf 945863684692525124))) (node (node (node (lf 25840603766799) (lf 1125976880844259340) (lf 25840603766799) (lf 25840603766799)) (lf 5704851525) (lf 132506789159081) (lf 8043618164838932889616)) (node (node (lf 33537051025421) (lf 134148203511834) (lf 33537051025421) (lf 33537051025421)) (lf 1062970472298815684) (lf 2007157) (lf 7600842271570151194654)) (node (node (lf 1062952877965025420) (lf 1071972167417741348) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16443416787) (lf 139105067245757) (lf 1098966828892192776)) (node (lf 67624193450011) (lf 137453719216338) (lf 3490145) (lf 7305586267904576503816))) (node (node (node (lf 82209907429036952849072136) (lf 1125977980355690510) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 113263121064130) (lf 61579966644268) (lf 6420178592157042720796)) (node (node (lf 86441664369572614550798358) (lf 1071964470836232218) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 114912858267791) (lf 2023543) (lf 8855274911780210950174)) (node (node (lf 7583703057) (lf 1062957271447273522) (lf 7583703057) (lf 7583703057)) (lf 135804250415303) (lf 3449251) (lf 1071945232067444758)) (node (lf 4094009373) (lf 14832804045) (lf 3441021) (lf 1044909887320260616)))) (node (node (node (node (lf 565285) (lf 8781695088973470040072) (lf 565285) (lf 565285)) (lf 12819226783) (lf 778321) (lf 1135014319085289502)) (node (node (lf 47281013456919) (lf 891795194289274902) (lf 47281013456919) (lf 47281013456919)) (lf 128106595147913) (lf 16175194319) (lf 6863008536317934354460)) (node (node (lf 1425576) (lf 1108015258624950298) (lf 1425576) (lf 1425576)) (lf 14027448465) (lf 113643749955257345633878072) (lf 7527109346167288709164)) (node (node (lf 93696104730989123407855638) (lf 1108016358136594482) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973385241) (lf 3490079) (lf 108856349065249))) (node (node (node (lf 24740957921293) (lf 76969169682444) (lf 24740957921293) (lf 24740957921293)) (lf 1548465) (lf 1990891) (lf 6420178585559972954128)) (node (node (lf 12416393367) (lf 945838390623223830) (lf 12416393367) (lf 12416393367)) (lf 5436448837) (lf 132507192074449) (lf 8043744272225569259548)) (node (node (lf 475182) (lf 945863679390810148) (lf 475182) (lf 475182)) (lf 8929206034056095482002) (lf 2072701) (lf 8043744303011894837332)) (node (node (lf 16711622839) (lf 8781695123058330501190) (lf 16711622839) (lf 16711622839)) (lf 6376087635) (lf 3539273) (lf 630578717038575624))) (node (node (node (lf 25290780835855) (lf 8781596011980690964492) (lf 25290780835855) (lf 25290780835855)) (lf 954875284611965122) (lf 131957033337000) (lf 8043483061248158040088)) (node (node (lf 85837127663781805736280076) (lf 108856349179930) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 5436465223) (lf 68177774944340) (lf 9297942726354516951070)) (node (node (lf 7449600047) (lf 1071984262045827108) (lf 7449600047) (lf 7449600047)) (lf 16443416773) (lf 16846348527) (lf 882794047046451212)) (node (lf 8254873627) (lf 6241869901) (lf 3457393) (lf 891787497707880456))) (node (node (node (lf 7674638256168252850312) (lf 945833992576598030) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 57729259987013) (lf 139104127639725) (lf 7526983236581629083676)) (node (node (lf 999903581619609742) (lf 945864778902454298) (lf 999903581619609742) (lf 999903581619609742)) (lf 1071978771065200838) (lf 7986659382) (lf 8043699237328807100446)) (node (node (lf 16174686383) (lf 1126007667169984562) (lf 16174686383) (lf 16174686383)) (lf 122609976631447) (lf 3440913) (lf 10804822042)) (node (lf 12685107373) (lf 6376087639) (lf 3383707) (lf 1125974681820889096)))) (node (node (node (node (lf 40133852274697) (lf 639588116256112652) (lf 40133852274697) (lf 40133852274697)) (lf 516153) (lf 1056849) (lf 1135017070347386952)) (node (node (lf 118209782210711) (lf 1071939182068449302) (lf 118209782210711) (lf 118209782210711)) (lf 119310502109321) (lf 16040943791) (lf 7600896313666168111132)) (node (node (lf 57727112224777) (lf 1126034055449444378) (lf 57727112224777) (lf 57727112224777)) (lf 14027399313) (lf 1121531563521933496) (lf 8043618184630142189620)) (node (node (lf 16577454263) (lf 8560181070686570725444) (lf 16577454263) (lf 16577454263)) (lf 14564384981) (lf 3391797) (lf 127550328438817))) (node (node (node (lf 112709673787531) (lf 1044912086343516172) (lf 112709673787531) (lf 112709673787531)) (lf 1450145) (lf 66528037642313) (lf 8855148803294062952464)) (node (node (lf 32437673631771) (lf 8781532967083465801750) (lf 32437673631771) (lf 32437673631771)) (lf 7315628109) (lf 1085498367650955440) (lf 6862945487022662680606)) (node (node (lf 7315234853) (lf 1126007667169984548) (lf 7315234853) (lf 7315234853)) (lf 12544308438262711230546) (lf 68727329366077) (lf 10805583898)) (node (lf 12416524441) (lf 6107586587) (lf 3359063) (lf 9224002615577585745928))) (node (node (node (lf 113811198697611) (lf 7231799294908138962958) (lf 113811198697611) (lf 113811198697611)) (lf 1630279) (lf 16846266603) (lf 8043492068447412797464)) (node (node (lf 990895282853224588) (lf 130849266090010) (lf 990895282853224588) (lf 990895282853224588)) (lf 5302181903) (lf 139104664576181) (lf 6863008537417445982238)) (node (node (lf 12819226767) (lf 1108016358136594468) (lf 12819226767) (lf 12819226767)) (lf 65427317907539) (lf 16846151871) (lf 945844441963970574)) (node (lf 16778756283) (lf 8389369941) (lf 3408249) (lf 1071931485487054856))) (node (node (node (lf 14295441555) (lf 1107963581577854990) (lf 14295441555) (lf 14295441555)) (lf 57729796874309) (lf 132507057627309) (lf 8855148809891132719132)) (node (node (lf 270365) (lf 1098987168514752538) (lf 270365) (lf 270365)) (lf 1071978770998018190) (lf 16712130743) (lf 9150512888952648220702)) (node (node (lf 16174686377) (lf 1071965570347876402) (lf 16174686377) (lf 16174686377)) (lf 135804653068487) (lf 3408153) (lf 107762944606234)) (node (lf 12684992669) (lf 6376054815) (lf 900827138327379996) (lf 1044909887320375304))))) (node (node (node (node (node (lf 1597587) (lf 1125974681821003784) (lf 1597587) (lf 1597587)) (lf 4228309023) (lf 14967038159) (lf 1135014318951071772)) (node (node (lf 116560313417874) (lf 1062927584633176078) (lf 116560313417874) (lf 116560313417874)) (lf 119310502125765) (lf 1957999) (lf 6862963500321660567580)) (node (node (lf 1319065) (lf 1098993765584617498) (lf 1319065) (lf 1319065)) (lf 5436448841) (lf 66528440393833) (lf 8855419026968287068190)) (node (node (lf 1482805) (lf 1062964968028782642) (lf 1482805) (lf 1482805)) (lf 9076798002144061571222) (lf 3375389) (lf 129753177489434))) (node (node (node (lf 109962438246537) (lf 882782497342177292) (lf 109962438246537) (lf 109962438246537)) (lf 466993) (lf 1826977) (lf 1135024766928781398)) (node (node (lf 963870386419851410) (lf 882787994900398102) (lf 963870386419851410) (lf 963870386419851410)) (lf 8560262142083443753096) (lf 62129722695761) (lf 9150422815860589019164)) (node (node (lf 12416524425) (lf 127550328553508) (lf 12416524425) (lf 12416524425)) (lf 6040502355) (lf 68727731871803) (lf 7896161328929044070458)) (node (node (lf 3825639449) (lf 9224317900536851087428) (lf 3825639449) (lf 3825639449)) (lf 16711885013) (lf 3440961) (lf 115459526115378))) (node (node (node (lf 918828891648401546) (lf 1062926485121548300) (lf 918828891648401546) (lf 918828891648401546)) (lf 1613893) (lf 65977744687144) (lf 7895981161854204739600)) (node (node (lf 49481915793435) (lf 127550328438810) (lf 49481915793435) (lf 49481915793435)) (lf 121509793800333) (lf 16846348531) (lf 8855211861385427648542)) (node (node (lf 103365905588364) (lf 1126008766681628708) (lf 103365905588364) (lf 103365905588364)) (lf 14832804051) (lf 114852675792886373586534460) (lf 88519813054472)) (node (lf 4228341811) (lf 138003676356819) (lf 3408225) (lf 675614712641273864))) (node (node (node (lf 927837191354310794) (lf 945833992576516110) (lf 927837191354310794) (lf 927837191354310794)) (lf 5772001351) (lf 62129722466349) (lf 7896161310237346398232)) (node (node (lf 34636696870927) (lf 945863679390810138) (lf 34636696870927) (lf 34636696870927)) (lf 61029271330831) (lf 1135043461982863540) (lf 7600896314765679738910)) (node (node (lf 7583703087) (lf 891820483057057842) (lf 7583703087) (lf 7583703087)) (lf 103367511432038939215151126) (lf 1056893) (lf 88520752578582)) (node (lf 8389107771) (lf 14832853205) (lf 3539321) (lf 882780298319003656)))) (node (node (node (node (lf 565257) (lf 7748524298456525225992) (lf 565257) (lf 565257)) (lf 1564859) (lf 14966972575) (lf 963877533244899358)) (node (node (lf 47830836387863) (lf 82465788215318) (lf 47830836387863) (lf 47830836387863)) (lf 114912455614601) (lf 61580100878382) (lf 6862972507520915324956)) (node (node (lf 28590255439909) (lf 1071984262045827098) (lf 28590255439909) (lf 28590255439909)) (lf 14027448525) (lf 66528440295481) (lf 9298239963929923944478)) (node (node (lf 134153036562613) (lf 1126015363751493682) (lf 134153036562613) (lf 134153036562613)) (lf 5973401625) (lf 3490077) (lf 135250735710234))) (node (node (node (lf 9530605707) (lf 1071933684510310412) (lf 9530605707) (lf 9530605707)) (lf 1564849) (lf 1777825) (lf 6346382602065745772560)) (node (node (lf 84628054252200188107210760) (lf 1125982378402283542) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 737356) (lf 111225898279994892218925104) (lf 8043708243428550230044)) (node (node (lf 3959808045) (lf 135247849472036) (lf 3959808045) (lf 3959808045)) (lf 8043744303020015894674) (lf 16980599019) (lf 9150566947541339553850)) (node (node (lf 12416639157) (lf 9224480030123436720196) (lf 12416639157) (lf 12416639157)) (lf 1794139) (lf 3547567) (lf 1126027460996972648))) (node (node (node (lf 43432789811215) (lf 7748515293456293724172) (lf 43432789811215) (lf 43432789811215)) (lf 5704884293) (lf 136904835670185) (lf 7896161305839299887120)) (node (node (lf 51129237069837) (lf 135247849357338) (lf 51129237069837) (lf 51129237069837)) (lf 990906280989720716) (lf 68727597867093) (lf 8043564129339985739806)) (node (node (lf 1433647) (lf 1098993765584617508) (lf 1433647) (lf 1433647)) (lf 14564368581) (lf 1139548161054572732) (lf 1125988426656464904)) (node (lf 3959840795) (lf 137453853434066) (lf 3514795) (lf 74769206820872))) (node (node (node (lf 82209907429036952849055752) (lf 78068681310222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 117661167575234) (lf 68177036410924) (lf 6641539521041959993372)) (node (node (lf 86441664369572614550798350) (lf 1098986069003108378) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 131406606491847) (lf 8054038614) (lf 9150422816960100646942)) (node (node (lf 11879702701) (lf 1071964470836232242) (lf 11879702701) (lf 11879702701)) (lf 119311441649815) (lf 3482023) (lf 1098966829831716886)) (node (lf 8389107757) (lf 14832803997) (lf 3473789) (lf 1062924286098178056)))) (node (node (node (node (lf 1122313) (lf 9224470989938833129480) (lf 1122313) (lf 1122313)) (lf 1564847) (lf 761945) (lf 1135014320695902262)) (node (node (lf 47282624118807) (lf 945838390623027222) (lf 47282624118807) (lf 47282624118807)) (lf 128107132035269) (lf 16175194287) (lf 8043600157037493141532)) (node (node (lf 1491112) (lf 1108016358136594458) (lf 1491112) (lf 1491112)) (lf 14027432137) (lf 136905775554793) (lf 8043618180232095678508)) (node (node (lf 12416639127) (lf 1126030756914511922) (lf 12416639127) (lf 12416639127)) (lf 8120901705) (lf 3506473) (lf 108860308766756))) (node (node (node (lf 42333143965709) (lf 882782497342259212) (lf 42333143965709) (lf 42333143965709)) (lf 1548449) (lf 1925315) (lf 6862900443329807499280)) (node (node (lf 14563877015) (lf 1071939182068645910) (lf 14563877015) (lf 14563877015)) (lf 7315529805) (lf 132507057856721) (lf 8855419025868775440412)) (node (node (lf 1417261) (lf 1044942872669356068) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 68727732084845) (lf 9150548947436481200212)) (node (node (lf 12416622761) (lf 9224444009022999085138) (lf 12416622761) (lf 12416622761)) (lf 6376087579) (lf 3359055) (lf 630578717978099720))) (node (node (node (lf 42884040736783) (lf 9224317869750525509644) (lf 42884040736783) (lf 42884040736783)) (lf 112163609419970) (lf 136355079848104) (lf 6420178589958019465240)) (node (node (lf 10478164998020239958028) (lf 115454224252954) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 7449747535) (lf 65978550091828) (lf 6862999530218191224862)) (node (node (lf 7449468943) (lf 1099005860212703268) (lf 7449468943) (lf 7449468943)) (lf 9003002018649834406084) (lf 16846348511) (lf 1098966829160628236)) (node (lf 94905178124558541550665754) (lf 8389369947) (lf 3482023) (lf 945830694041632776))) (node (node (node (lf 1237139) (lf 1044913185855143950) (lf 1237139) (lf 1237139)) (lf 40136939708425) (lf 130307900154029) (lf 7600770212876601507868)) (node (node (lf 8191210140627843072142) (lf 1044943972181000218) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1071971074416623758) (lf 16712130803) (lf 8855355976573503766558)) (node (node (lf 11879686313) (lf 945864778902454322) (lf 11879686313) (lf 11879686313)) (lf 135804116164807) (lf 3457297) (lf 8657338394)) (node (lf 12685058221) (lf 6376087631) (lf 878288798419763216) (lf 882780298319118344)))) (node (node (node (node (lf 110512261177481) (lf 675616911664529420) (lf 110512261177481) (lf 110512261177481)) (lf 516145) (lf 106390194915959185433296928) (lf 954875284275494988)) (node (node (lf 819742003801809042) (lf 1098960780235325462) (lf 819742003801809042) (lf 819742003801809042)) (lf 128106595131529) (lf 16040714415) (lf 7822257242551085383708)) (node (node (lf 57728185999369) (lf 1126035154961088538) (lf 57728185999369) (lf 57728185999369)) (lf 1728595) (lf 1121531563521802424) (lf 8043618185729653817398)) (node (node (lf 16577388695) (lf 8781541999571487998020) (lf 16577388695) (lf 16577388695)) (lf 14564384969) (lf 3359031) (lf 130852689133604))) (node (node (node (lf 112710479093899) (lf 1071933684510392332) (lf 112710479093899) (lf 112710479093899)) (lf 855787295642878112) (lf 66528037642281) (lf 9150296708473952649232)) (node (node (lf 50029859676187) (lf 3355738138) (lf 50029859676187) (lf 50029859676187)) (lf 7315496973) (lf 1085497268139327664) (lf 8043537107742221467678)) (node (node (lf 7315365933) (lf 945864778902454308) (lf 7315365933) (lf 7315365933)) (lf 12544308438262711230532) (lf 114852675792889672658419804) (lf 134151224172660)) (node (lf 16711622825) (lf 67626072694811) (lf 3424599) (lf 639585916293333000))) (node (node (node (lf 783713206245908618) (lf 78067741704206) (lf 783713206245908618) (lf 783713206245908618)) (lf 47834058006599) (lf 16846282987) (lf 8855148807692109463576)) (node (node (lf 1302559) (lf 134148203626522) (lf 1302559) (lf 1302559)) (lf 7449862223) (lf 139104933028053) (lf 8043600158137004769310)) (node (node (lf 16040583343) (lf 1126030756914511908) (lf 16040583343) (lf 16040583343)) (lf 65426781003847) (lf 137455464202462) (lf 1062938032275816462)) (node (lf 16778772667) (lf 6241820701) (lf 3424633) (lf 1098953083653931016))) (node (node (node (lf 14295474323) (lf 1125977980355772430) (lf 14295474323) (lf 14295474323)) (lf 99135164195684672269221896) (lf 139104127393965) (lf 9150296715071022415900)) (node (node (lf 270361) (lf 1107994367903711258) (lf 270361) (lf 270361)) (lf 5436465229) (lf 136905775308983) (lf 9298086841542593069086)) (node (node (lf 32439284441139) (lf 1098987168514752562) (lf 32439284441139) (lf 32439284441139)) (lf 122609976533143) (lf 3424537) (lf 108856349040666)) (node (lf 1564735) (lf 6375989279) (lf 927848736091652124) (lf 1062924286098292744))))) (node (node (node (node (node (lf 13020315786) (lf 7305793433487435923464) (lf 13020315786) (lf 13020315786)) (lf 4228243487) (lf 1827031) (lf 878297595452440606)) (node (node (lf 116560313417880) (lf 1125977980355887118) (lf 116560313417880) (lf 116560313417880)) (lf 128106595147973) (lf 62129856700463) (lf 7527046286976412385308)) (node (node (lf 1319057) (lf 1108000964973576218) (lf 1319057) (lf 1319057)) (lf 5436448785) (lf 66528440393817) (lf 9150566932148176764958)) (node (node (lf 31339638579237) (lf 1071972167417741362) (lf 31339638579237) (lf 31339638579237)) (lf 9076798002144061472918) (lf 3391773) (lf 130849265950746))) (node (node (node (lf 109962438312073) (lf 891789696731136012) (lf 109962438312073) (lf 109962438312073)) (lf 1056817) (lf 1810649) (lf 5829855753602429288464)) (node (node (lf 1253401) (lf 891795194289356822) (lf 1253401) (lf 1253401)) (lf 6107553869) (lf 62129722695729) (lf 9297996768450533867548)) (node (node (lf 15637881001) (lf 129749620244516) (lf 15637881001) (lf 15637881001)) (lf 120410953392339) (lf 68177976049722) (lf 8043735281518988918842)) (node (node (lf 8120639541) (lf 8781695121958818873412) (lf 8120639541) (lf 8120639541)) (lf 16711885001) (lf 3473729) (lf 891820483057057825))) (node (node (node (lf 918828892453732493) (lf 1071933684510507020) (lf 918828892453732493) (lf 918828892453732493)) (lf 46734412161093) (lf 136905372803273) (lf 8043555114444149587984)) (node (node (lf 49481915809819) (lf 129749620129818) (lf 49481915809819) (lf 49481915809819)) (lf 130305886822541) (lf 16577880275) (lf 9297933719155262193694)) (node (node (lf 129754989985965) (lf 1044950569250865188) (lf 129754989985965) (lf 129754989985965)) (lf 134704470319301) (lf 139105067245805) (lf 74775447945224)) (node (lf 4228341787) (lf 122060556427474) (lf 3440993) (lf 675614713312362504))) (node (node (node (lf 44533509398537) (lf 1071934784021938190) (lf 44533509398537) (lf 44533509398537)) (lf 118211393167559) (lf 68177238007884) (lf 6198817663272125448220)) (node (node (lf 52228882915343) (lf 1044942872669356058) (lf 52228882915343) (lf 52228882915343)) (lf 100949364644900102929432590) (lf 1117027414004367540) (lf 7896044219945569435678)) (node (node (lf 3288702993) (lf 945863679390810162) (lf 3288702993) (lf 3288702993)) (lf 119311441748167) (lf 1056889) (lf 1044923634303172630)) (node (lf 4094074909) (lf 14832853197) (lf 3391869) (lf 891787497707962376)))) (node (node (node (node (lf 303117) (lf 8560235080896750436360) (lf 303117) (lf 303117)) (lf 12819292319) (lf 1826975) (lf 981891931754414110)) (node (node (lf 47832447000599) (lf 82466727739414) (lf 47832447000599) (lf 47832447000599)) (lf 128107668906183) (lf 7449722926) (lf 8043564128240474112028)) (node (node (lf 12282355881) (lf 1071986461069115418) (lf 12282355881) (lf 12282355881)) (lf 14027448521) (lf 113643749955258445950812216) (lf 9298275992726942973982)) (node (node (lf 1499191) (lf 1071986461069115442) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 3359007) (lf 137449758998554))) (node (node (node (lf 1155085) (lf 1107962482066145292) (lf 1155085) (lf 1155085)) (lf 1564833) (lf 1712289) (lf 6862891436130552741904)) (node (node (lf 10330573028833030774792) (lf 882787994900512790) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 737358) (lf 132507192107241) (lf 7896161312436369653788)) (node (node (lf 376876) (lf 137447141163044) (lf 376876) (lf 376876)) (lf 8929188018558074372242) (lf 16846250203) (lf 9298140900131284402234)) (node (node (lf 12416639145) (lf 8781596043866528170054) (lf 12416639145) (lf 12416639145)) (lf 6241869907) (lf 3457353) (lf 1126029660020228204))) (node (node (node (lf 43433863553039) (lf 8781532961585907662860) (lf 43433863553039) (lf 43433863553039)) (lf 46184589230149) (lf 136355549880520) (lf 5829873772398985314328)) (node (node (lf 10478020867438799962124) (lf 137447141048346) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1062970472298815628) (lf 68727597867061) (lf 8855220868584682405918)) (node (node (lf 3288719375) (lf 1108000964973576228) (lf 3288719375) (lf 3288719375)) (lf 16443449557) (lf 1139548160517701820) (lf 88520081489932)) (node (lf 8254873651) (lf 1810525) (lf 3539297) (lf 74770146344968))) (node (node (node (lf 79724190736521) (lf 882783596853886990) (lf 79724190736521) (lf 79724190736521)) (lf 117661570228418) (lf 132507057873101) (lf 6862900449926877265948)) (node (node (lf 86441664369572614550765582) (lf 1107993268392067098) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 122609439662223) (lf 8054038582) (lf 9297996769550045495326)) (node (node (lf 11879702697) (lf 1098986069003108402) (lf 11879702697) (lf 11879702697)) (lf 122609976631495) (lf 3514795) (lf 1125988427595989014)) (node (lf 8389107741) (lf 16980353229) (lf 3506557) (lf 1071931485487136776)))) (node (node (node (node (lf 1677860873) (lf 9224479997138087886856) (lf 1677860873) (lf 1677860873)) (lf 1564831) (lf 761937) (lf 981891933633462330)) (node (node (lf 118209782161559) (lf 1044917583901573142) (lf 118209782161559) (lf 118209782161559)) (lf 114912455598217) (lf 132507191861423) (lf 7379535384781250838556)) (node (node (lf 1491118) (lf 1126030756914511898) (lf 1491118) (lf 1491118)) (lf 16174948557) (lf 136905641238745) (lf 8043699245025388494892)) (node (node (lf 16577405111) (lf 1126035154961088562) (lf 16577405111) (lf 16577405111)) (lf 5973286937) (lf 3359023) (lf 115454224138273))) (node (node (node (lf 42334217805837) (lf 891789696731217932) (lf 42334217805837) (lf 42334217805837)) (lf 1515697) (lf 16242262210) (lf 7600770206279531741200)) (node (node (lf 12416393353) (lf 1125982378402398230) (lf 12416393353) (lf 12416393353)) (lf 7315497029) (lf 132507057856689) (lf 9150566931048665137180)) (node (node (lf 7315267629) (lf 1071964470836232228) (lf 7315267629) (lf 7315267629)) (lf 48933972369477) (lf 68727732084797) (lf 88520082333708)) (node (lf 12416622745) (lf 67626341195803) (lf 3391829) (lf 7305541231908302716936))) (node (node (node (lf 96216999387275) (lf 675618011176157198) (lf 96216999387275) (lf 96216999387275)) (lf 116561655931074) (lf 1117024664621220008) (lf 6862900447727854010392)) (node (node (lf 12684861581) (lf 127550328553498) (lf 12684861581) (lf 12684861581)) (lf 5436465167) (lf 68177573347380) (lf 7527082316872943042590)) (node (node (lf 11142328850567662002190) (lf 1126027458379579428) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 1761367) (lf 16846282975) (lf 88520215707662)) (node (lf 12752224443) (lf 6241869853) (lf 3506545) (lf 1044909887320178696))) (node (node (node (lf 1728659) (lf 1062927584633061390) (lf 1728659) (lf 1728659)) (lf 57729796874311) (lf 139104396091597) (lf 7895918118056491204636)) (node (node (lf 1318945) (lf 1062958370958917658) (lf 1318945) (lf 1318945)) (lf 1071978771065200782) (lf 136905775538359) (lf 8043708244528061857822)) (node (node (lf 16174686381) (lf 1044943972181000242) (lf 16174686381) (lf 16174686381)) (lf 118211661586583) (lf 3490065) (lf 10804936730)) (node (lf 12685058205) (lf 6376087583) (lf 878288799225069596) (lf 891787497708077064)))) (node (node (node (node (lf 110512261243017) (lf 675616913275142156) (lf 110512261243017) (lf 110512261243017)) (lf 1056831) (lf 1827037) (lf 963882483530252364)) (node (node (lf 963857191877664914) (lf 1107967979624284182) (lf 963857191877664914) (lf 963857191877664914)) (lf 128107132035209) (lf 1080995317913600174) (lf 7896044218846057807900)) (node (node (lf 10920940896786848227336) (lf 107756703334436) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 50033618231379) (lf 1121531562716496056) (lf 8043681238323460374586)) (node (node (lf 1107989974287310998) (lf 9224263857341322543172) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 16711885015) (lf 3359035) (lf 134148203511841))) (node (node (node (lf 112711552835723) (lf 882782497342373900) (lf 112711552835723) (lf 112711552835723)) (lf 1614019) (lf 65978214719560) (lf 9297870661063897497616)) (node (node (lf 50031738724379) (lf 107756703219738) (lf 50031738724379) (lf 50031738724379)) (lf 114912724033677) (lf 16577896691) (lf 6862963501421172195358)) (node (node (lf 7315234829) (lf 1044943972181000228) (lf 7315234829) (lf 7315234829)) (lf 119311307530437) (lf 114852675792889672658419772) (lf 137449759055994)) (node (lf 16711622809) (lf 8255135771) (lf 3539287) (lf 639585917232857096))) (node (node (node (lf 927828394321764490) (lf 78068681228302) (lf 927828394321764490) (lf 927828394321764490)) (lf 47284235075655) (lf 1941613) (lf 9150296712871999160344)) (node (node (lf 17044242358287) (lf 135247849472026) (lf 17044242358287) (lf 17044242358287)) (lf 6375989263) (lf 139104933028021) (lf 9297978755151535980574)) (node (node (lf 16040452239) (lf 1108019656671526948) (lf 16040452239) (lf 16040452239)) (lf 47834326425623) (lf 137455464071358) (lf 1098966829294845966)) (node (lf 4094124085) (lf 8389369933) (lf 3449251) (lf 1107960283042889736))) (node (node (node (lf 98966516727954) (lf 882783596854001678) (lf 98966516727954) (lf 98966516727954)) (lf 99135754527527676485877768) (lf 1135039063399416012) (lf 9297870667660967264284)) (node (node (lf 270353) (lf 1126008766681628698) (lf 270353) (lf 270353)) (lf 5436465225) (lf 16577880247) (lf 7896161313535881281566)) (node (node (lf 3624304691) (lf 1107994367903711282) (lf 3624304691) (lf 3624304691)) (lf 135804653068439) (lf 3473689) (lf 108862456250394)) (node (lf 4228341815) (lf 14967070935) (lf 954870333855924252) (lf 1071931485487251464))))))
set_option maxRecDepth 524288 in
private def p18451 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x62a4a1c45d025e053408b818f09de14144a18a7f12620adc5374a9b86ae1de41368a1304e20b4415782ab07760adc54d84650886046424e811295371174097814d022e063c2778505119629fc45f47798ef22a6609d8a948ef304ec098812f040205344ed835706ba0d641ad877908ba045c089818f0232004c2778505153225f453f89649533073454b8a7f11c52a5e0e68a6711f51de6005845d04da284c089827105a204642228443055e0aac08685050a1a129c25283bb075e0adc0ef8a970ef216aa54bca7f05121f720bec17d118a0eec52182af06ae0d741688a13127d2a560978a93829a2a462798a8f831e045a0bec13b026204bc0a6817d151e2a4452188d695230d744bb4a8f8276073408884f306ba23d20bec117031e13cc1ab80130016284c13682d1055e0eec47382890fad04460c7817d022204640864a8d948629e6157835714f12a2e1dd8a8993aa09aa543c15f0225280e09782ab08d605345014a8584e20b441354a83898215242984a81823205340894a7f847e284253ec339064129ee058808094f30b445094a77827e0af42364a75942629ce16882aa94a70aac1388a5185620952523c2bd0555290e1dd8324945b0b6c1324a05895216de2e985c681f703ec2db40cf81f6033a2bac30914a103f607e857493e303ec51645db8aca176a4f6c3d713d9278e1218a048be703ec4f145df8726294a2e7c0fd148517362b28a468b9306d44f845138ace144a288c5670a21034e07d80d281a303ec068450f8ace143a29fc5650a7d01b607f806c80d303fc03444ad8ad212b2057c0fd015d02ae07e80aa815303f405440ad81fa02b22a0c5650a8115162b285448a7b159429e45438aca150a254c569095116c62e685b08b2717342c945bd8bbe16f22e0c5f30b8110762e7841c8b8f172420e45c58b8e10722e1c5c5083916a62e1841c845316a411445a78b4e08a2538c23f136d03ae07c80ea81db03e4076406b81fe01aa077c0f901dd28fe07f8a3e948b0f5c5224a198ad22862515c243145528361d18a0c94170c5450549f3836a27ca039c10700e5095611f825480e3041c03840db8206036a07ac10101e903c608080f0865f090c197432d84860cb2195c2430655094e11f825284db0904136426b848209aa198c24306610cce121833281e704040794579847e15e2537c46b0556280e25082d1093d16ae114841d140616aa536c13b025d29ae28284ec8b5b0eec15745a18b4208a2211c2290b5a16aa17dc02b00de0112137c24105e209ba17ac2fb08460bd22cbc5f30b2d29a61ab8324813302640cf4a6783120432532c36304c9298e06f805494c314142784a5f827604c252ec3bf055d296e0c7818294b31a1401a864094af04fc0984a55809a013c3664a5381f606a40574a518036059c0198a1a89b3136421b4a4f8806158a526c4070705292e18a83e7086112ae2b484aa949306e426f851c948f07bc2a1405181f20bf40288a29883a28a40774a4581f6078c05f80d094870e3404680aa81ab03fc01a83e101a9290607d81eb006603521a5c4c3048601dc1a583308aeb06ac1cc841d0aea02aa2b5c0ff03560e642b5806a8aef17342bb4a3f82d60c2c0344a3b80ea027a516c3e3145a28ec2a24a3d84820a2412a4a3b8bde16362e6858c947312fc21b49dd93ba12b251bc1d3026128d607d80af0b0e0342519c3e3146303ec06a4a2381fa288a2bec5df0af916962d28228943703f450d4a2f8afa177c2b9459d8be616724f6c0fb017a0fdc4f680d28b0317342c04a2d83de0352515c077065d15be2b780fd0b0202ba514c58f0b85289e20e85758afa177c2e3456d8ada15d22c7c5f30b1d289603a808084b308fc12c4a23815e161c06a4a2183a2060a50fc0b100ea02822eac23f0ba928761dc83248bd30ef419245d586a609622bcc29d04a915c62b885788b0f161c2f4857a8ba715b42e945af8baa16ba50dc06d0ad715cc2b5857d015d28660b5830b0959176e0f783e30a2615142ed85e78bd2179a2c1c5710b05285e1bb8a12942b102c218468b889214820f6c1ed03ca078434541ed8d0a07b43534a13848209ba506c315141916de4f680d4867b10742db833c9423130421b4a0f83e2075a506c2510541282e12883eb0599168e2d18228941305340974a0789461232502c32d065e13241e44257847e095a501c5710b9d17762b585dc93db10742c385e90b89033e4f680ce8b6f17142f485b68b9715bc2e5841c94030efc06349ff807a001a2cdc3bb12a1062e0c582290b3617a42d149fd877a0c8a4fdc45b09051136226852093f305d40fa814493ef09441aa49f5898a10da4f9c1f5031927c60fa8175047927be22d843693db1634114856f0b5127ae10481d693b308fc4ec43a9847e001a05cc105075202e24f4c1050171278e0f789e293cf01dc003459f8be6167a4f2c45d086d09a6120826893c715941f1822901aa168c4f0c5e90b0d277e2b484ab13bb08a42e985d50b4d276e2b2856908d127661a483308b7717cc2dd45b58be616d24ebc06f00bd275616882ae93a70b6c15749d186ba09924e7c35d06492736143844e939701d400349c9831206024e3c243069209624e2c2b10559270e16c82ae93830adc15649bf839a060a4dec02b00de01824ddc251059526e616c848c886b10d44dbc02b000d) (q (ReplayFast.packedGroup 6 0x4ec098812f140605341588ac902222b2c4c187a504b209541a68351052a155c2184acb8a0a2ab2088c189022205fa564c45d14fe04ec0988905039a2622557c35715292ab608b818f09dd2a6e144826c94a7294c1304a99801a1fa254bc33104a60eb44e24a9388ba04fc15e8a02950326fc4614a7586ae098a504c191137d119e264846693b70d1c12b499b856e2a9c168826b055a09c41d6824f066a119a4aac077068a0cc249fc3430315204e2648077069228ac198825306ce0a0c3be480785b6274c13287cb875a0d5c02947b78692095a3d3c3ad055e0b443db87a68f870ab415882588f6f1edc4de8825039a20fa3dbc861039a21fa3d3c7d1039a1fd23bec3c3078a10c22e3c147008d119e03b833085a70a2413582d105560ac451e427d868e096208ec4c9086d014e264833280a3047413e8a4300a2014c55382d105b2230413582710886003446282930f99014e08e827d0efa290c028852300a610e45538a95026e0ab41d983af06420cdc19c88c90ee21dd4465845d1422090446082d30b86171c2f385d30956119a3d0c45d1421047608e805104fa290c45f479f824e065408a477d84fa290c08e82b700a222fa13ec27d06ba014454d827d0ba30d5c53a452b923e110600687e284fb014408e835d056e24c41ab8a1305a216b445f411d888209f408e825f85b20aaa08ec52b1486014408e825f118114ae2208051023a097c557444190260ac4028811d04be0d7412c88c1066a2b121adc44f06030c4425c411d80a2091413e8301023a290c4628a93158504761ae835906b624fc3c98795023a2a6a180c3010882290c13e805105560b441358271118a110e2518ac31502110a220c301102503fe28280fe86030d5c50982d105560d5c50982d104fa0144180846509110c061ab826d04e2284c168812f055e05341dd8113118a04640ea42b592aa1e7c3d0811c84fb09f4028805304be0b5c52188c084fb0144029825f06ba269c460425f850e2aac0b2c26b06ae14aa061c45d14fd014609d8165025e04c42438051056e030c549835706ba097c47181cd12c9030e09d812f00a22a4c09d812f090e0adc0a689db08820d5c1ae835901861e9c13e899a81870adc509826d02260b441388119055e07541dd88e680a304ec0978487057a0ac40aa80510af21e441ab835d06c22aac00587c30f961edc03a8a7080a304ec097848705621e4409d812f090e04ec098812f029a044c08c810d03be0d841ac835d001e0c04122815313b6110415d82b501f617441dd80c300a20aba2e8c8f50efa0472180c14d0226045c08c818f0602167e1ab84f28603002c509826d05a209c414482af07761f5c0eac4a3088505960298165153204ec1ab835d0026075412fca1304da0b4414982af07762ab20eac00b100e04a4504811282cb014c21c813b0a462a5c12f8a43055604bc098846b08da053410081650602079425585d10b3e13cc08881d4958f0644550425f82760d5c1ae8aab158e097c0984ac7827611745014a9780a604ec158879105620d5c1ae8aab152e096419a88f9158b0eec1914a9786ae2aac1ae82b10af2117453f812f0262053454b81cd00161fda54bc11302322a5c469446788d6119c09e85409587128c2454ac18512095a55fc1ab0b552af6141826a95770a1c1354ab9850e294613582d114a20aaa2d7c155025d11061d982dd055d0476251827d088204dc09e82bb023911060a9848a84fb128c098812f08d211ac100815107be079408ec2b50b56171c28685af087e110408e827c956f0b6413244878556121c2354ab5801a1f32559c59304512ac61d682ae955f0d7454d4aad80161f423e0c00b0f812aae143826c95530c84125826285af0b5c5374aa7856e0aaa295c2d10a552a9612b825507360fac2184aa3873e1472295c2ab056214ac1294aa1831205fa54fc271066a095a54ec241086d2a6e15683bb118129be295825693670eb415649a7877625ee156832312870ac4486c33504b1204e15887918a5609623c3c27304c51de60c787598232045226ac50509a9152e16d82aa8a570cd419042df835e067a13dc2b707760ab213bc4c108ba14c42ac854b04790716295843683170b1412c414f829e08a2029c0530316071413d894106ba09da16bc27104c509ee0e2827706ae284c16882af0776232213bca431191071609d89db026204bc0a68201038a2a441ae825f92f6073447c41c5822e044c0c78119021a077c279835706b20d6c1368a1304e20b442228443055e143425384a507760ebc3c385aa8317254c0c589b306ba290c486418b8026002c4d38813121a0a24545417d8f8e0034452405382fa1de422e818b1486071416b8137027a2a440a6815f026613cc0c781ff022a046427685050a161434465885d118229fc4e9856707660ebc12f8053088609cc13d87930b55014e2b3805284bf24c43c8886f0b560b6c13b825e85af062c54a41c582fa062c521877908ba2a5409b813d152205340af813310ba1dc43ba80ff0a0a142c28688cb14fe22fc15b82ab055a0b7c16b83af0b5607fc27940ff89e2063c08a8119088a1104138846514e609aa029c4a50b5603e407f80530eb1062e3bc835d1536062c0a6813311820734490418b8ef20d7454d8943027a04dc3c98795022e063c49084ef02fe060c282850d038a) (ReplayFast.packedGroup 6 0x274e4a68708937302f435349af8d561bcc05d872093471c4c34380bb0d811b0e33486c3017e1afa4d0c58d01a1267602682aa8ef3034c51f856d0b1501560a6805489e311143bc84f085530aa41688a691425266e0e98132929b1cbc05d86b8928f0ddc199494180ee276249ac3bf055924c615c82aa8bbb17742e248a586c20c92445c6e70db6023c32b453b8a7616aa444c19109e121c622c8436909f09cc130483b8bce170a41bc5d30b1520d61ab8a1c81330264222482d839e060a407c2b1055515be2b782288f9712742b141b38366147a3d5c0db03ee020a3d3c3e507911e7609381148f37084c0794795850a095a235c4a308d51e4e15582b1138d1e060a68a8e8ecf053409680548b67102c179459f8ece08f2295c35d156d14362f385a28a170d8419044ed85c212360aa82dd85ba04ba221c9c70562110a232ca5b0229110e15683ad00ee13244ec43958322060a1c8c45d02390d6e3c0823c865314142224327885610bc08181070596010a16bc17709710ad61ae82d683470b444de417d8a760f542d5413d86ba098a09bc31104d5048e4de882c81ff0eec546409984e20d5c136405594b6045a028c09900a2143402a812301fe04bc0998137027a0ad456182ab055a0b6416a83ad0f261e54498817d0992014c1988357066a13cc276824f03fe068c1ca800d084616cc13f42b5856e11944dc893081ff048c02a80990a1a05340aa80ff0556121c16882d9027e21c441b8931137a00343f340ff80aa048c04c80510a1a0adc07f87cb1261048e02a809900a21434091812f027e0ad416ec2ab08ca123215ac2d905c20ad2091c05501320144286815502460aac24382d9027e0ad6438883714e205f603c888a8247014403b82bd00aa055404c80510a1a048c53887cb106d048e3e588708133048c04c80510a1a01540978133026e04f415a8ac305560ab416882dd05aa285c1358a13091609c41ab856909e613b40c781ff03460454193812902fa06442954327926a1e6c127842307a20e4420e42b5825e04fc12182b708ca03fc41a848d05c22222091c14d022e063c193805502aa026402882430a1a0af415b883510de00ac00380ff80f2213a04cc0510a1a0154091812f027e03fc1558ac305a20b8455d809881ff0154091812f027e091412d80510a1a0ac4232848d05a20b741708abb04d6284c1388357013210fc07f850b04fa0ad204cc0770131048e0a68117031e048c193c2ab05a2167c509412389d6014402a814d0226045c194811902aa1434242845f057a048c25181d504e209ac16884888247132404c828715562aec54b832702450ca60d7807906522ae43ce412389920cc4029833f068e099c2dc809902460d6a04cc87514e220ea028c50d00aa014404c893d05b22a9c52989328133143402880550f4e24cc55382d104d602641388443128d1e9e02a850d00a21e9c02a850d00a2053408981170232063c2cf8aab04da251c13881d48f4f2ae456189468a1b143403b80550a1a1eac09d812f090e0adc15e8155029a04c454a835700161e9c02947ab8f5614323e5c2d9055e0eb40298357156d1e760cf822d02550ca61448ac1065209b2286c055027604bc24382b7026201443ce805500a214343cc813b026223cc0e689748f3b259c0e688e48f330b64529450d80aa04ec097814d00a22a5408983570232002c555826d04e20a240ea880e80ab14343cc8055114a1e64286879d128201544a687cb126d25361218aa705b621e441ec011000e00ac41e48b9853a095a3e5c7990a1a1e744a08055100e21e4538883d027e0af454a87cb05591e76286879900aa13244cd89370f3a229603c88c911562824494479d8f3a0d24264833110260eb41418a889117229c4608a09124122264db886e909f22fc4528a09123d21360a6813290271324198832f06ce1df23dcc2e915791e6628680550f32004c3d5899d0486003c4278077000e201c01588888f5701dc1a4813b09922abc19747998a1a04ec02a80130016003c098812f029a044c08c810d030a1e644b681cd11d51e661a4824315821d243dc8077102627fc04247978a62084452745b9836614722acc2e9051609aa286c0550677132412189e482231324515405580a204444a5805512662a9c1688a9310720cec04c850c8677014402a8933152620e455382d10676143649e82db10e600340af89bd0fd10cee028894700aa24cc22e82b7140604f409b82ad154e0b443cb879904d6284c1388357049e13b407f8a9107a2142c286814d067604cc46185b9038e108a13bc1130896127a04cc26b05262a6202ac45d00a213ac53f894d152620e402a8947157224f452982d105b621cc0af8a710056044c08b8065024e156404c40558a0a2ab40a6815f026604bc43984ed06ae09dc49e82db13a6015406088c284ef284c13682d104e20aac232843e8223044413b8013134109de088813b025e002c0a6881105a609dc4d747a585b6294a13bc00f14a6214c16882db137a222a088c13b0f4a09dc0098131025e0534088896684ef1e9409d827700261eac0978a930016053442688091522044c08b83630232049409088b9021a02c40cc8075030a08f44ccc0d700fd09de3d2813b002626643d589a3026204bc54a800b038205341ab88090226284c092812105a22ac413b47a588ba))) (q (q (ReplayFast.packedGroup 6 0xe6416b84bd0d6a0d940f08689046a08ec0a343658206041c318830b02d60e640d585670996109407b822f0846168411485e50bb2165c2bb8acb09d6158c24284a9084a08bc2758563090a040c083863102d6040433c83650d1e04bc3e5813f0d5a013451f43658096055a16bc1030d6e159c21582350a9e154426581010cf2080c08386310c0603dc217823b08721e8428984b90bca1ad40b5842303c2051c34441a7884a08bc2968a3915cd064e08081030cf2080c08386310cb610bc0f281930d6e06ac1cc81a706ca10e416b8533073206ac2b28103020e18c40808679084a03dc1178423045217942ec85810a2213ac2b1848508ba2bc44ef85310d6a132424984950d5a018c026875b0b9e290a1b2c1ab0732159408181070c62109407b842f047608bc25e86b502d60c2c21182290bca16041b2851113be13ac242856286cb17c4081823b085e12f435a81c3020210ac21d86a906ca14fc2a184cd07be1ac44dd89ae86cb040c11d842f097a1ad421d86a9020e18c4185839903561594080867901ee11844d78365083a0ec607180aa86cb040c217842b07b626ec35841a7884a08bc2af85650206041c31880f7085e13ac0d384390a22179421182d782ce058c0b586890d1e1ad424a82d6834f13ac0e187af0aca040c083863101ee10bc11d84bd0f5a1ad40b5843d08c6108c34186890bca143c0d384cb13e61a420c9c533085a109411c822f0326158c2af851d08ba1304298419383ca159408081030cf2080c08386310cb6070c07b842f0476041427584fb09f21a54051808b03421dbc2a984b90d6a05ac0e685a10b3a064a0e1c425045e148c2af81c309f613e41b281d302020414051842b046a148c2a7810701ee040c217823b0dd2192c39786a10cc61ca438e856507c607bc048838d07f6068410287690a6a1db428a84bd0e5605ac18585aa86cb148c212822f0abe13ac2b0842b046a153c08080f7020a0ec41de83b70396086c32885650a6e02f410f888b0dce0e342e285bd06c914de2b28101020a028c08380f7020619bc31786930d3e022c0d08205071a0d943b485bf0b7614e42c185a10b52019c05641cb8202040c29b41c3885608d4291854f0202040c0e181cb0a6f030405f85250cfd072e2918425045e157c2758561020e040c4dc81cb0a6e087c05e862f06160c0c35184930d3514de10d8399035610ac11a85230a9e19442b283b70762041c07b8103085e08ec2ee85cb0872178c25e850f0a6e16ac2f080bd0c5e05ac35145e1820e040431a816b0dd5072e21582350a46153c328821b084a08bc2b084850abe13ac2f081ca9373040408186ed017a1a92328c101020626e22f0c1070206087c05e82070c5e1a3418584950d45087e08381010c6a0c2c18186eb09261b9210dc1010206041432880bd0cad072e10e821b043e0edc1d8810101ee040c217823b073217742e584390bc6175c25e850f0a6a12a437580bd0d45070e2918425045e1584242855f09d610ac11a854f020e040407b842f047604142f084bd15f2070c374864b0e5e198c396872b0aca07bc0d5839902d60c2c57a85830846038405541c3820e040407b81c30396196c05d87070e1218e457b870495f3041c07b8103020a1a8435c86b70c62194c35a81c303962bde2b281ab073205ac185842315eb17942ec850f0a6a12a22f0c523084a08bc2af84eb0ac210ac11a854f0872074c2f04af38d6e02ec3834af1890a041c0818631159a0c0c35a84930d592bbe05d83e30e11196e0808103020a196c05d86528bbb159c0d583990bba14422f0c485020e040407b8103020a1ba4325872f0d42198c396856507c606ac1cc85110bc2178c2e98acd0e56124c39183fd0606172a576c42f0476112425e4aeb80d615b42d34ab38116068455980ee937326e43774ae98e9e0af43c24a8387ce2a0a556cae315592b9e2af87a10ac513860dc84e10a412b960ce8a9495c709b41878a1295c3116c26085470a61103e207855e95bf0cfc12b40b7816e008256ec28708a52b6e083810300852b661af832480bf041c080805e95af0344075858f0b092b560808105013e1d9226dc0ab0afa169210cc2190436136c5184ad383de1502568c335010d06b60da81ad02292b3e149826a8637009c010839d063610c2566c16b061612aa179c24109260c441794a2f83560e640568a2f00d52b2e0d5850e95930e8c1cd826c95870f2c1e4840106de284a501c02b02b601741078116893f284c24f845d14052b060cc8116955f0d7c19041b183620452556c2a504d92a6620582118422157a17ac3ff05e91026204879a952f0ee41914a9582be045a549c30d05ed1f2e20587ca94970ee415744f78252044a17ac39d149503d60d984f7086d026e107840d05ea0bdc07a830f013609b20bac17503e608f2548c3bf0a512a3e1af82648eff098c3bf4a8d862e12ea544c5b909ee27ba27ec4fd0b7129a61cf851e94cf01e41bc84c7065d11360de844c94a70f8c2f389e10a86074c06941a7834e133c2874a03880e280a527c0630812026c10780f094070844280855e93ff153c22e89e5942215422c3c3811425136e2c380aa83f3136c0fc843708ba153a12ac2c704a9085610a81dd895e127a06cc42701b20d140428081036e27a2093c127032e04520edc1db045607724ecc13b14cd) (ReplayFast.packedGroup 6 0x3dc11d81a50b86179c2a18463028e1b0a0d2c103020217dc08281a50c9d052e0c9810301fa028c0608107020202fc31580e50cf60c2c2b485f7020a193c0e180f70996052c33f83d503ca15042f785cb034b0e341cc867709f219f20a5c10301fa028c0608101017e17dc11a842b0a9e13042968436810f136404340e581fa028c05f80c10202040c217823b097203941fa84930ce9039607e80a3018202fc0d280e50202040c2fb842f047612e40d3867f03ca0f542b281070c56041432781c3085a08e407b85cb083a17bc2c185410996052c338801b076219f4576851d0052154c3a643b182020414081864f035602ba0a5c1a50202040c083862b020a193c0a585110cfa199c0d58019015d069608081050206193c1cb83990ce2052c33e40e58146040407e80c1017e040c083862b0606055c33a40a3820e0404051863501ca0c2c18186eb02ae1b92072c1a501fa086c07289b90732040408180a30cde0f5c07b8193083a06ac0838635002e08762c180ae83270ed407e417d947215442984157885e08ec24984b881cb069408080a30c1203f40ab819301ca0fcc0be41a58202028c30481c3046a10ac2b2873f0a7e1bba0c9c1010146182407e821b071a05f627c86e6829710bc11d814a82af04040838635085e08ec18583090dd61b840a5c4470979039607e81010206028c33783d7020e18d410d80f7085e08ec2e585c3083a17bc4f0858301ca1bac25e8aed088e1aec37081a90879039607e81010206028c33783d70436070c11a842b01ca132c2a886510b9a118c3618101020619bc0f7814b005e28ca0a5c2350476052a072c101020e18d4081866f046a10ac56986ef0aa2137c36a81a50a6d028e0728107020603f405e862f0bf20fdc0e1842d0472040407b842f0476028c35184b90a72124c24881a70d1a1a6c031821d0ca2058c02583030eba1d8c2b285530f421d8428e875f1372141c284853a8147039408180fd017a17e410d81c3085a109411c8101045e04140c9817d02ae26e427d84f90d26028c045876f0aa6165a0abc485020e040c05e862f0d1a012c185816b0ad20fdc10d80f707320ec42e5859902ad0ec6081823508560f5435383bd0a9d05f607e80bd02060394212822f02f9064e07280fd017a1094081822f032605f62b1856109d605f44dc83b107aa1a9c1dec52d04390ec607e821b073206ac0838103017a18bc185816b0ad203941fb80f7046a10ac11d85ab0b96178c28784cb0aa2051c0f6417d884a08bc2b18107020602f4317830b02d615a42fc83f7043608e408080f7046a10ac11d810509f613e434980a30d3e022c0d08769071a1dac251859f0a2a15443b6817d0ca1064e0838103017a18bc18585690bf20fdc10d80f7090a126c24e869b009a08740c989b909f613e4349869f01160e3451441938732064a10ec1030bf208d421583d507a21a9c34e84d90aa1064e08381030c5e0c2c0b58569085a03dc21785cb0b5210742eb85b50ae212ac173806b087210ec12d801505461a5a072c107020603f405e862f0bf2086c10e80e501c2081c102868d0d2614e427d86a313720c2c00b8a2e81fb04040c986e901fa1cac1d882070a721c621d8c10303261a8408086e90c2e10bc11d80fd0e5612e40d3894d03de0f8c082866307621cb41cc81ab077a10bc11d84b9020e192c08086e901ee14e424987190e46058c1fe83030b55069e11a842b13fd03f608281930cc60ec439683bd02061a84083864b02021ba407b8235085603a44a6854f0aa2185c0d340e982d60e640d581ef01fa03a407184da81fb07bc1f1830b02d60e640d585ab01c203f21d8c3bd0326185c0828663076206842d043bd8326185c08086e90386040c11a842b0aca1cfc4a6852d13c90ec60c985a50ade0ef4082866302061a84083864b02021ba40e1842d047203dc11a842b047608a42d185770b0216742f3871f07621c4400c85df0e4e13742a88521129a111c1f185cd0e560c2c231806d0e2a00bc0a543b1832616942b783bd020e192c0e18aed07620c2c39545a58c2e040437482050b4313ec38e456f8206064c35081010dd208d421581e703de1c6c2b7894c8763041433181030d42041c32581010dd210b407b82290b4616042f3859d0e3e113426e872707ba0e4c1d885aa8b3b16041cb843c89bb132c26e894d07c615021dec1070c9605a40b5871115da1caa0c9c1010cb6064c05d860f077a0e341cc87030e0e13e62168425047208bc27c859795ce14721dec101032602ec083863903c6196c1de86bd003205a40d485970e0a0c2c50d8101020608d411d802f0066052c361436583520d922cbc107020218e407b842f047612e424985390dee018c366830314aa080439c8aea877b04040c980bb0c1e196c1de81a103561b7427d87068adf137c2a844fb885a109411784fb15ce16e21dec1c7077914fe0d385508a7310bc11d8538877b064c05d8107020218e4217823b077a058c0b586cd0e0a14e624a84b8877b064c05d81010cb6041c31c80f7077a078c2d2857d0a6f005c0574511885e08ec22584bc887b006c05743bd820215a42b3870515da1c1a16bc103020a2b420c9c103046a10ac08281930d72154416b84df09ba021a1b2c01902d215ba16bc42b046a040c0c986b90aa2040433c82030cb610bc11d86b70356)) (q (ReplayFast.packedGroup 6 0xa1c3bf414f8a0a13c20a4c0110ef504b63c5842d085608fc121877b06aa0ae4072861c81fb028c076c03f08b614c4075c45b0389039611c8235047608bc19a833908ce0d6a051c0a30f1e1ddc0e78528814703943c78425047208d411d822f0abe03ac01f80a310e103ae263815681cb1094117856081a7073c09940d182d612a2051c239046a08ec117824302ad021e0b5830b1409018e1cc8abe807f028c3c280e5046a08ec0a380d1005e018c0518103007e10b42128107020a011c31486410c8e18b4158820307ee021c1eb81e301a6148c2c2858f0b8203b407583c102960224046831d0f1219142a9838481a3018c0518785020e08d4217842b04761d3c0a4813f059e2ba43214087820e08d4215854f0f1e14943244063814600fc03182b1020e040c5748047026a010c0158757009604ba031c10301461e1401f8107010e04d409f874f00c60102043c0a3007e10bc2158087059e26740c98756810f028c081803f046a08ec04381490d0e1c5c38983d707ee080c0f1899d01da053c2c8408795b6018e015899d0ead017e28a844e807f00fc043806301461e1402f855300a21e3202fc42b046a15442508785084a08bc3c4856309461e0c28a844f01a2017c072c13b0ee503460838103046a08ec15885c715d1017e3c4842f029605f43ab802b00be0c9c14385b2807f00fc07281e300c6028c3c280d10f1203f4096846102961d5c0be8193805629cc02f417d820208d4217842b04760b3c0a486c082970b84155412d884a041c0808235085e08ec384863f0d8e0f5c0a4802f0ef2012417082f70df903f60f18107020208ec1178463025a04fc384863f0da60f5c3bc804902c1034601f80e503c6021c031810101461e1439d842d047203dc08284850aa611743c685310992130428e878b01a21e0c28284a7094a1c1c32f83d709de29ac0ff81a107e60e342d540d18f16078c2508107020210e4227814b01fa1c1c31e83d7159a20dc068414b847208d40c640fd820e040407e87090c7e2b342eb858d148903f621681010856118426784cd0dae27dc36c40e5810e018c250810101461e14216823901fa154c22e878d02961bbc298846309821afc28e878b0dda133c28280e50da9052e07e81010c12069a07ec03f02021ba41eb81070c6a1824043806301461e14212842f085608bc3c4856301fa14b437781ef08c21b8c15582cf05c200bc3bc40fd898a08d4215817c810f109411785610202028c3c7878501fa14d43c58425045e021c0c9860902961b220c9c425020208bc292860f0d9a052e2af849b1471021e08080a30f1e1e1407e85350f161094083822f032614943078639010e157c0a586f683270404051878f0f0a03f429a878b084a041c11786090c6a021c372855f0297126451c40fd8202028c3c2878f085608d42a78063007e1cec38486ef07ae078c07e81c90295055e1dc835a82970404083863f02d603dc114858d01a600cc01a846c81fb041408086610c2606840d586df09f61c3a043c14d020e0404168819280c7028c0808107046a10bc215823b00c6153c3c78087097203f431f8539092607e40c986d281fb08ec2178101085608d4031854f01461e3c04384b90f0a109411785350f16052c30480fc82971094080822f0a4a183c07ec55f092228e2043c6eb0e0a149438640638202028c03180870a721be424e814a810f018c08080870d96055c367408780c600fc0518101020608d4215810501fa11740e181f90c221c34043855083f30404249860b034e1bf20e1c45d0aa6040439d842d0472041c07b81050a660f8c0f78531098214740fc84930dca196431b81c30df507e60f783e3020e040407b81050cba1bac31d870b038708040b181ab134208a207ec063020210940838235085e08ec25c86eb0df203f417b414b89121e2207ec05d025a00ac0a486c480c7028c07e82d1020e0404217823b029612e429c80630eae070c31f804f0da5070e0838101046a10ac2a881c3009e17d40d341c38c0e1e820a5c2d1020e040431d870d0a5a052c367819380c6064a0a5c42b046a040438685510c220414081814d0916021c3c440fd85a2028c080842f085608ec07e84b90f121c1415382e10dea1d5c167802b00bd03f629982d1014604042168239020e154c22e85310982147407e875702be018a07ec101014600fc39d8107029603f431a86eb009e14e4364414b820e040431c87050a72295207ec1ef07c6040407b810507ea03f40a5830303f214e432a81c30da107e60f783e3020203dc082865d0e16070e1cc85c3029f2784068414b820e040431985390c7503f60f78107020203dc0828201009e18f431381ab148a16340a7403f814604040818107085e08ec315803f0cf612e429c8493038500fe080810301461e14217842b01fa1e240a5867f08c2118c3398669059e00fc15582d105c2017c3ab414b8202040c2fb8235085614fc2a740fd8206040407e814b0cfd070e33580630cea064e0278756829710ac11a854f08ba154408181010bee0414043c1f9010d03f62508101020619e433780a30f0a10b411c85330a4a118c3c786690aa61174298878d098214743c5867d099e141433680e58f0627cc22840a38296040c07e80a30182040405f842b046a154433f81e507aa064c083862b01ca19ec18585690386) (ReplayFast.packedGroup 6 0xc1c1858303135e055c356847b08de11dc07281ed03ce150c2f88423035206840d586830d2a033c22480f483cf109411780cd8a46124c2b040a380ce028c0f381f9038e03320fcc1070202019c05180bb0c7200fc08185690aca055c384847708f21bcc02380350e6d079e083810100ce028c05d8639007e1094081822f02ce058c0b586c30d9a055c2388479092a15842b180e9898a14c2066c10100ce028c05d860f0cb603341c683990e0613e406740cd8202019c05180bb0c1e196c06681a10356038c36e40cd820e040403380a3017618e40f1865b007e117c21680f7020610bc2d385a30452174c2c0859d0de203a41b280cd03ce16ac57783e107ba26bc057870108ee00541288157054a10e40fc41e780ce028c05d81010d7a1bc40838639007e117c217823b03ce12a40ab844b0976124c24a8a550ded079e024810100ce028c05d8425085e121417282f70ded033607b80a303c6168c07484230be2169c2e9856d020e040403380bb0c7200fc22f8425020608bc0668069082200cc01a86c3135e11f423d80e502ae150c0688523090a1582074c1070202019c05180bb0c72078c01f845f02060c1c18589af02ae11dc23d80e50d8600cc52940a3807e185c07d80a2819b169c2d5856d019a01a2051c1050cc6079c0678567020e192c08086e90c2e019c01f80f7046a10ac051872b01d21cbc06ac0eb0a99028e08086e90c2e00fc212822f0146081c38c8495019715842b180ab898a27ba051c1050cc6079c06783990ace028c05580cb020e192c01f845f01ee040c217823b03fe10e425d8201084603542f8871500661d54023847701ca0f8c2a24201820e192c0b184950e3107fe2b3845f0bb6144c39785e508f2108c0b3871483cf028c05580cb020e192c0828663007e117c216823901ee16940f3873d0a4210e40fc872b0d16111c388802900321d2a0f3c617023b00fc07dcae10259028e08286630c2e06840d580a301c713ec06740ab820a198c30b803f085a08d421584cb01f61cbc2a680ab034206ac0518a89019d02ae083864b01c61c540b380cb020a198c07b80ab083210541cc8a41019e16342d28228815700fc11a842b099603ec397854d08b6041c32580e30e2a0414331861700ce10b408081030aea1c7c05583e107ba26bc3938251023a0d52055c1070c96041433180e30e2a15d438f803302ce132c06581010dd2019c21680f71482288c2c4858d003215f438880ab089a03840678567045103ee083864b01c61c540198167020a198c08086e900ce0f8c07d80cf073206ac2f980e1043103ee26581070c96038c38a816703fe1cac2b280cb020a198c216823901ee14842d2868b088e1c4438f81a90b3a08a2071c4cb0196041c32581050cc604043748067007e10b411c81e701ca15941f180d5044a05a40b587110e561a2c23d80cf0e420e641838035146203ec2c480e30afa02aa06ac1e701ca041c32581010dd200fc212842f03fe1cac23d8721060e00d406a856d00d20124025804d0e321c8c24b82f681ab041c325803f03ce03940ff872b08f61c84065858b01a907fe2b280cb020e192c082866302021ba430b8067007e117c216823901ee03a406785210b4a10e450c85d9084607ae0d084fb0145079e06581070c9600fc23c847d0e561c8401a83e103ce162c51841e7820e192c185816b007e117c212842f0ada174c51f84a900920b8424282f70e45032e033803f0442088c0f580cb03ce07bc38a871b0e5e11e439581ff020e192c18581050cc600fc22f842d00da286c2bb83930732175c39380cf095a10e427041ff820e192c08280170cc507e60b5830b13b9072608181070c621a84033803f02ce05ac344847902ad070e18585b71431069e0be803f15c2040c0c9c5f9025905f601f8ae100ce040408180bf018217dc09641578202040c35a80bb0e090526217823b097e145443884ba825b109411785610abe03f622c8a38819f019c067872c81cb019c080810313a5033e080810315e5028e033810102061c7436d80bd0d25019e01f80a308b6019c26285310a662b8411a82390f161dcc3bb818d03120b5c26b406780ce028c264803f020603f43a7845b0a62033c19883350a662b843c5810500fe061426b40cf820e040c000804108fa010a033c239085a00fc0518ae10a3a1e3411a823b045e0d6c09681490eca0d8403380cf0f221dea067c101020600fc05180fd15c21e2c39d842d0856041412280e506aa1cc433287350dfe1c9439986af05660e640f189ec80cf08bc11a8101020608e411d835b025a05243b2878d06c210b401f80a315c2147407e874f0f161cec083842b020a0b1c192877b06aa0ebc1d980e50e6a193437f87250d5e199428485070406078c51a80fb00ce033a0a4c10301fa1d3c01f81070112052402182c70ee6004c3bd414980022b52096c42d084a0e1421684250706040c01f80a315c21e3407e874f0f1610ac082812d06aa2892096c2c704aa28f413882870e8a1e0c3b9811b8a0a046c22240fd807e028c570878b047208d4217842b047608bc01780fd059a08fc07684c9098a0d6c3c6812d14de10bc21582cd04e2055a096c101020a05f207ec101007e028c5708239046a08ec1178105025a03f426484c506b61e340a4890d064205f61ab836114761d920abc14f0f06)))) (q (q (q (ReplayFast.packedGroup 6 0xcc05e83f70052086c1cc8567007e03dc03580190d0200d420e8583020e040c317821b03560e6411c823b015e005400d812b08961a5a01ac06300ce00cc05e810300321a04083862f06060c2434d8697089600d200cc03f00ce018c05e806b020e040c31783f70052086c0d583990ace109407b822f00d20c0c34d80cd017a040c083862f01ee086c1fb806b00d20c1c34c84770ca211ec0f6801902d2117c026854301c217ac2be80ac80d7040c1ea83d30ca211dc34c4069803205a4027c0e3083a15c4035404d820e040c317845f01ee105c183869908f611dc0f68651084617c42a140338202013435d81070c6a00a40318067007e10941178033060e0c2c10f86e30dd6158c2b0846f08ee03a2019c21b0202041c31a8019020619bc1eb860903560e642b3845f01ee08d4215821d0be210741db8032809b018c08081030cde0f5c30481070c6a00a4033821b03560e642b3803f08be03dc026804f087201a40e186ea80d3109411784af0195013e08081070c6a10b407b842f047601a437584bb006a121410f84950dca16a420e86c90b6a160c10e804f05ce10f400a825b05461b82034c23901ee08ec185841d043a0054095404d80ce0ed40314035885e08ec24984ba8067173406a86508053018c033803f08be10b411c81070202041401480bd017e18d432b86090dda00cc01a844d0a421a2c37084390dd628642eb81eb0b3900d60318067005202f408080bf0c120472019c06300ce00a405e8101017e182401f86bb01f6019c0318029017e041408080bd0cae041c31a801902d21bb4304803f08be10b411c81030a3a1484026806900da00cc01a86c30dc611d40ff40698202041c31a8239085a14840268439020a195c00c8169035215cc2bb857d0bae12b4375844701ca1b82026c30b06121bac22386e08053018c033803f08be10b411c81070206028c0d3808b0a4201a4067821b0c5e00a4026830b06121a8c2238696809b041c081862f0d0200640b480e700d500a608381030c5e1a0400c81a9020219bc11c842d0a4210e422f804901be013434d80290d4628642eb8581015100a62128107085e041422384af00520be43a0838104d9039e08381030c5e1a0400c8169035208e42168521087215cc2bb857d0bae12b435184470d2e03961cb80ae819f08e42168063034e148421c8067007e041c0808103020a0304315864f0cce06a40b48019019e19ec22384af005219c43a480e50b2a047a072c103020e04043158309020a193c1cb8425085e15dc2d8806b04fe012412d82e305f219d2067c101020a040c03380630182193c083862b003200fc22f8a190bae06942c081a9015d01a60338063014608e421681a70a4210e401f845f00d2113407281070206086c31786a3019e1a5a072c239085a018c0d385210872019c01f845f020e04040818105018218ac327867b0ce2033e0b5830b14320e5c00d85d70aee16c403680110501028e08081031372030433e408b80c610b411c81a70a3901a6031842d0472040c03486a5034e1a2a034c06300ce10b411c81010206030433e817d0d15018e033803f085a08e408381030146180c350863100c605a40b5868302ae01a4067868b0892052428f40698146018c03381030d42041c318816b02ae01a40b4868302c61a3c11281010cf20414329839901ca02b4045810f0d29039605180630392039408181070c62059c344803f00ce1a840b5815708f61aac1ef83070446089c080867908be03dc2bd857d0bce17142a183fd03ce1ab2071c0df01ce289c05640698206041c31881690d06041432982390476005400d86a9089604aa031c1010206028c33c81070c62018c024804b009a1a3c356823b045e12740b0406380c6040c0518603007e08d421580690a460236096854c80d3041408180a30ca6041c318801700c603d408180a30d42040433c8203020e18c401f842d047203dc0358577011a038c067851d00d2292457086910e7e077c11440e38206041c051863101ea040433c81050ca608e41178a2f0112022c0cf8694811b040c08380a30c6203d40358577020219e4082865301c6033c517808b011a1a5428086b281c7018c08180a30d42040433c82030c0600fc07b806901c608a40f0868908e607fa071c1030146180c01f80eb0e7d01a608281030146194c30181a109f61a52031c1030202028c33c81070c62180c212822f00d21ab4031804b0d1e12743e58561098a03b2031c0a3020601a435680e500c60f6c358810100ce0f7c4d784110d4207942b280f50cf2080c0828653020e18c430180f715661a5427d80cf0356169c114856d0b2601ac07780150036023435486b304ce2832034c1030146039403183db0d62040403383df135e104435081e50aca03d433c8203020a194c08386310c0603dc0268ab30d2a13ec06781ab0b4e15b40358069003600bc50586a880c7040c05186a101ca07942b280f5020219e410181050ca6041c318860301ee07e40f386ad009a0ff4559806301c5079e2918425045e040c03380a30abe13ac2b084850c06079c24c8af903ff13d421b41f98206028c35081e50aca040433c8203020a194c301803f08be03dc2a185f1084606840d580e381c61a5207ac10301461a8408086790406041432981070c62180c033803f08be10b407b841b082e) (ReplayFast.packedGroup 6 0x9044db42698982116c54e41f383e6075a02fcacf0526017a133c2d904c109362a389fa84970d7453e4201845a075a0fcc4c1040104ae03a88a6823f077c009812b0026077c0fc811f118108e60cd815b022d05ee22a817b097108c603a88928453057c01f4227897e1454271422386be2ada0efc3bb03be0c8a110c2d90b5907e618e81f880e705e4039420b880e15720fcc0f103f203fc111820711c2080c11088df04162372111c01f11b107e607880ff0389064e257845281e3004c0788193032207e454040f183f203c44a7419383f2004c0c94217842e158a10fc0050f4107e607f821f01e2004c111401d803a12bc0fc422586c22872111c8cd03220d842794221800a086a10fc0ff002604aa10dc45b1421085610681d683ff07fc57042018a8e13a20d2c3c7002903c610a821b043e0044009800d034a080c00c8089039a076c00a883912a21fa41df80f1040221ca0d2c0130436007c0d2421f8436087600988c2843703fc009821b0406081c467421b803e231a10cc1390261081e1dc8206842b004c0d5812a840f29e450e4203800a02aa0e5c0771211007e009801e80bf145402f845502f60c020a5c075116902be03a889e811f01d43e2401f8406007c13d812a803f02bc1018005056e072c4648ab503ba0ce4125801f00a2081a00fc8bd063a233c00c81db0772073c416832508ca1c7c047801f0cc502be05781cb025502be0e582b7015e052c42e40af84060adc00082a903ba0ebc1d9831f066e1dc43ba8aa705a20b5420e8583001a1f3400880af01ba2082105c3390a15081e22e8067086e13044af41cb84060adc0e5420380ee079a100c0df018d07fe106856283f30bc40af849f152907be27484e3037229a20f6c191105906560ca80cc83d707340b341e7924606ac46140eb858203aa078c00100de280c05b80f10172056402080d7047903c60378001137a017417780f083cb0bbc175843083c30dec1778a1283bf0934156414385da284a05bc125016d022e0378042805300a4045401d84de0bc40af8a95150e00740a18a4e803b09bc178815f152a2a1c527801d04d507762e8832083970eec15441c986d6071e148826c838b01d4447417d80ee05f20e1c8c300f222320d5c1cd025a1d9c09941a986be290a0d3c07711c9037606e89d682e701dc0b9419380ee064a0d2c0771291068619c8ac4832701d4454417d80ea22ca0b9c075112905ae20680f082d301dc4b3416782aa04ca0b1c14d002d055e47881cd12e5052608b81af0225050e0bc80fa825b0734098412b80ea223208fc35f1551047653e88ca821f073c09840af812602540d080ae81f7044c08b81af025503de0ce811481eb09d413040ef82be26f2076c35f04c503ae1648430817b02c450f8409013900a656781290226045401480bc81d306340fb808080730e841ce80810072008a073c103020e0102072c11705be044a071c1290229033e10480ce81c308ac1198231033e04ac08a40d58a0a2222059c0b10166025c08a811702de04aa068c2b704bd033e1058116819b049408a40cb90ce0b6443140bd84ce02f413384570622125c25c40c186ce0a3c13640bf839a04ca05ec17308ad02e60a18141047902b6094802681530d9c13640a386ba0c82046c28f06da09b2045c29304d9021e1af878680db073c4e4406b93d202e41d0826880d307bc4f8406788ba27d2031c35304ad013e14c8ade809b01e44a3403f88b2077201ac459042900ce20582f28063085c2074029873e13f200dc3ad06ae0cca00cc3cd083e0f2a00bc19d022d00562128101020608bc01f845f00ce018c00a80bf0182006400b841108260fd433a801b0cfe07942a185ed0ba600a42b0856308b603a2014c103020e040431584850926034433d401b8202040c0338063002a030405f803f0bee03ac11a842b011900660808103017e03042fb82350856148c04681ca802f019c00a81c70202040c033802900c6005405f81050182193c1cc81070c5617dc2b3803f08be109411780190bb2006c36181e102ce005c20b83d507a619fc33984770cf612a424280eb0ac1005e2f8845f020203dc081841d0a86005c33f401b8206041c080862b01ee006c20e8307061619cc23d867a803704040818030803300a40338063002a02fc08081050206030432781ab020e18ac2b3803f01ee006c361801900630f541e9867f08fa19ca00cc067020604040318015018203dc0148567017e041c31581050c9e06ac00d86c3073217dc01f845f084a08bc00c867f08e611e433d8087090a07142b0401b83c2059c21140198052019c0318015017e040408281030182193c0d58399020e18ac2b3803f08be03dc0f28543084617bc0b581670b9619ec361830708f619ca00bc103020e04043158307061619cc23b867a802b018c0808067007e00545708017017a18240964017820600fc00a8ae103250056014806700c6086c0d583990ace00fc08380f7020600cc1fb80bd0c5e0054351816b061600643428017009e0f541e9865108fa1a6200bc10300c6019c01980bd020e18bc00b821a8033018c0338033017a086c00d806700c600cc05e8103020e18bc00a86a3061605ac014821b03560e6400c80df015a15fc2b6803100d9006e0818107002e18ba00cc107020618bc185816b0ad50056081806300ce)) (q (ReplayFast.packedGroup 6 0x1421b413f835e05d202bc3e700ad04161d18302817700040af806480d3004c4b5403583be2322019c3df0ad2118441d8542805f130422d843703f207c4260854709c606e4121802f0066116c2988403078e109c21483e70a3e11fc2a98177097500ce0fc81f103ea0852017c4c10a8e07e427181b903e207d401a8177020208340fc81f103ea00d40bb84c10a8e138c0dc8145005e04040fe8447096a12bc23d8517044e090c120845b08be132c29185310f2e100c0198a4d042e04fc1e783e905e601a4306861f0c4a188c31080f907fa1594123406985e60e2c03485f701f20802034c0690c32185430981e301760c0201ac54708b611fc26084e30a2e089c11f81f103f206e401a8141020a114c14f816d01720b3420f83e703fd05b6260854709c6116c23f81f903e2145c0fa822d02da0512082c1f10a8e116c23f84c109c6145c08281f88283116c23f814108a6041608289f902db156c0754141847e090418a82a0806b151c22d847f02da02e40a080eb006a100411e416d8a8e116c23f81f5028a27e4116816d08a600fc187810703e62a0a09fc13f097508062ff86050c0217ec2fe856507b614f41fc82ff107507c6126845b0a8e120418b84c109c608dc0f88227095e145c0ff83e7020507c610d8243049a07c41f383c683e3093422d854709020c5c26084e303f206e457081f1041a04042588200846f093422d854709020c5c26084e3046e0934158845b0a8e120426084e303f206e425b89b3047b2b842ad823c846f108411b433d87ce10041e34201840212ea171c1f113d5069617181a4832f066c0cb8100807700ec1364333857a11aa197c4c706650c6e015806f00b90a060008280860b234406988f085e717ec034861a846f15542ab851f046e12ea123c30507b2091a148c34705210bc61b7834302050bb6261801485cf10cc27342e581620272122c2ed05c90306009800d0f9a0cbc06082f100260bcc015800d0fce1ef416d82e70f9903061228013001a0bc417987cd00561ef40608a1305a20b9e55382e681830ddc06c80c10fde0b840aa82dd05cf29743f680370fe50916009800d05e20bcc3e6802b0f7a000412287eb06361f9c17387f1067a0d5c1bb87c701be02540c887e2867b000419bcaad084e10841a089e285cf131c1ba826d05ce2ab218dc013001a0bc4179802b06361ef2198c0df14010b3e11c82cf02010bc6006801305e21f340038243065f077c3f442f1848a01dc178432782b62b0218fc3ff07910c6e16d884e8633090c4f3430b85b61232184c90700a2240214ec2db045f203c12c4025825200920e0c37500f70ccc038c32f14262b8c20083e51592040a02bc401061a040a01dc40503810096089823f053a22e42bc807b004a0c640038057007601c2115c19d002e1e6c05241b595820664109809c816702cc0418081035a08aa0c6c0b106620cbc041808106e607dc1f4818d036a08ba074c0e9010508ae0fb818c829f0d5c0a741c786da071a0b8c7ab01010586115823302c101c60b8807084130d0c12c41bd939a2b740de8aa3155505d61048174848f0e3c123833c860f073c4cf413f8a2e040a092c125104204fc463430387d607ee18a8102808700ac17d81fb008506fe1d581bf0a390c061fd809115ad0be60c0832309a2149a060c5590182040c1b7814285eb04fc53b852502610bce00680110f650bc63f487e503be1f32084c109025d0bbe16d8ab085d30ee456c42e787460cba172c2e902050b7e163825885ab002c3ef42cb8026259a092c139027620aa00ac0770692005204fc075013d0486090812502010a062618347002900de121803684e724240e788d4849f09cc1274015802a0cba11ec1f10201005600a8280846b005416a418b802a062a075c01501d5079600a81e48173005405c422f802a0c6a0bac01502e9070600a8aa4828f00544094135802a1df2083c0151429041600a85c8820700542184101802a08f2056c3b9055901ee03d80ac81cf08fc033404785b2297200ac015020a051a00ac42f0856005416682cb026a039c0e04037899227ba00ac13505be011c3a987a3020e04040818235045e00543bd81d7039a29644d1401585be1e8c11a822f0ef6075c0e68015075a0ab401b80c485bf004c0088751008f041c0818046825b04e409640e78006039a082c077020908ee1388256808f04d40234105820604141a4808083b30a1c12b41a582aa123a0a3c425046a10ac11781a4826b04d411d8235028a051c08381030086000c0e0c1d908b610dc0ec8425085613241e381c083b3109421583c903b106960eb81a483b3005411a822f03b1070611a822f05bd04d609a82b1026207044d9801485bf075c00a42d7816a0d3c040418b85aa062c3ca843085ab0d341a88430859f04540b78116859304840ac81128583074c0e788bc85530aa44d883bf11e50aa61dd83b911fd0a960b8816085332b8420183e5078d05760ae8ac080ff01fc04183ed01b505ae0b583bb077e26920b5c8f10772239204dc09b119e0ee4461409b877e166a030c09b081a1e6c08b405d80ba05ac030409f8162027a148c4c306610a3e26084e909c60e9c0dc851e8517130c1a3832e8503095c12c82f5066104de1458137089d09fe0e787e080730e6c01c40d980ee0362034c56500d109d616d8a8e84df) (ReplayFast.packedGroup 6 0xce00e8027065a017c019885c80bf007c1978027003a0b6c42788c50182038c0ce8aaf111900ce00f8027003a131412d8239006604f4462812713de0044060800310420b24071806f0172065c020c0d7008100ce013823908b6007c00e831d02da151c06781f303ae120446284830466021c5468ae511190076009801f004e0c744608033013600744e088c6803b22f446782410582007442e8167119203f41a1401d8472078400e85608067007c013802f118e0adc120811f03ba0ce44658a3900ce232402f88c509da11ac42e8435024900be19e8027803e0c740138033002623bc1ae802f02d60c92017c01f004e00cc00988ef014223441ae80a3066a07fc017886111da2a840c78a95156e23aa038c891151e0b4416c82db001e002c4758861104a03bc3e84033804e007c45f88cd00e20b144674027804e00cc00988e28067007c00988ef0066081c4784033814209a447688d1031200cc4738ac702fe1354448818f066a002c03a87d10166287a019c17f0016063c07187d0804f007c18e88bf119a230401388c71382014404d4027804e231418e8033119e04c604d82c10a5100ce466832f04d2232c28285230ee2135426981e906460c840ee83b304920d641598033087d009e4668027118e029415b8130804f0c74013809b0326069e15782d10416284a013c241043603040948293004d04c605688ce803f007c10e405b8482067402d40eb8392078407582fa819f131428a816d0a8e13940678a0e803f007c0d38131117d069e00f836a82f7296c071401f836e007c45f81a7048605ec471800f104a26dc4038860803f004c00f423b80ee05ea101c3790475007e00f88c10406231c15b832a8407090c055401f82f6007c10188c6836f06dc10e405592122354139805486a3034c115c781105906de115835106da04c647888d1036e042e085813086eb224c143839486db08ac1b5c01306a3233c45e82c100ab0154069422b845600dc1a880a486cb055c0c1435b82ae0e521aac8e112362b1c4504351802602820c9c19301810d3e16c8a4a85bb0eb44a0427f801609fa09ec8c1027a232a136c8ff1142088c48b425385b20b72104c4c7069225041d683c5078608b44e28252820f0b4c18b403b86ea02a41368ae3142604d401d8209020d0d3600587ce86870be4465434190d626dc418429b9182231c55389c105b60a6a19ec45b098a2a72197c335067200bc465432d918e2a9c16c855311910cae121839104be232200fc4c506ea007c03d421d843a239218fc263055a0d5c1d68246859b0a241664291815a250c54b4105820a271a145c23f10e107be1a3828b052207bc18f431780161f52187c2b511a50c3602889108607003c411430180161f720a3c237028d070626482ff0149015e0e0805685ff08fc4f742f5856a2302179c8e9036e297a16bca99007d0b3641a826c858b0d7450e42a791a6223c0f188da85370bd414d8820854305341608132853726dc42e429990c626dc4134267801e20a20dfc1bf04d90986028890a83ef014446c411d80a223da038c0a506ba04740fb802e809b0ddc026807900e108ae466801311dd029602888c6814301444744081810200fa04ec09d0812028202dc11700ea161c1c080a5000e016c206822a849f272c0588a1f00ea00ac0da809d06fe03ca0c9c1290526064a0fbc3350145020e11f80b1139601d41a9825914f6020c0fb803c849b06144cc423b898e090c03c8a67065e10dc201852f0f4d063603c8349031907ee0fd826280af093413e80a900ae284a0e0c37506de0d9c1a381ef046e040a0dfc29904d5009e01381bf08a905ee26381c080bf017c3e68515026e05ec00688be8053017c014413d849e287453e8321119e22fc19a823b0279093e1ab835f111a093c1308a1f0f9909861af824f04f2098413382db11922a5442e424f833a223209ec24f117e08fc133813d1192019c466424f86720c8c12782a7109d08b614d822c81b70ac412f403d87e200f406d429f86ee01e4196429d85b224c214cc36703c9094600587e08103102c0404235862608d2052c3810149041e18781068077131c186832b04a200ea082c377142601e41bb826d04a20414196429787ce0fac1964287850e07340e98980850f234c0e788fe848f0d24123424d868e130c195424780ee0cb2035c07700d507be26181ef07de09f20dcc343037108f649f8102846f0a0c12b417b850e05ea116c2970205089e458888101be234a10bc28713b5085626483c312a908462618870841b046419481fb84e21eda042c4c70029020627f821080d70214035808082af055c0dbc1d3039e2342035c1b700d506061358a1306fa07ea021c06f008503b60768a9f155d042e0858180821b04ec086420186ba17a20ffc2db13a107f61a4829c83f30d5c51641f5857e094a02ec22d00b907c628284ee83c70b64532419f83a6059a054c285015105e608a8117023205340cf405d82f201720ddc00b001e1ed20d8c1bb036107561dd83bf1319067e5038a8503a9052608b814901f608b40cf41b9858a094a0d9c18902fe063c3ac89d8821f04ec08741af832a04020bdc17b089d053e5098271029d05de27284e9074a06ca04cc50501322982082c401020a0cf41f389e282eb0674052416d853200ba0a2c07505ad00e600080388283))) (q (q (ReplayFast.packedGroup 6 0x156061890305b20d4c117404f807601542a9804e80b313141a48a2b12820dc41b483c3026a08b40fa404f898a002c104804f0fb5015602a855311ea04ec11f88f90b5e0ccc03b829880ab131417f88f700aa154c4874055898a013a00ac4c5004a002c00a87d4807700ec083404f85b20b7415740338006007402280270066223c02788d306be154c55b88da809f002c16987ce809b1f1411187da8067235400180330039011645e804506a2233a022c027111a000c00e803311860114460835f047e019c55b88c8808b000c00e84c505fe231c07388c9008a0b4c3e6404589da217400481e110422944141818a807b08e418d4033898a0052013c01d000608fc00b8203029a009c019803d00160114069819d001e093c4184045802e053406987e08083034c47f403d804e016c46a88e111a6292c1a782db11b62b9442f4033802e053446780d31179009e02d8017029a08fc26282ff01ce009c019800b007a29b40ce800f049e20aa01ec7d904a61f6a019ca6d11ed009e46088c704a6232200ec01d004e233446f891d005f073c0854027804e0074001802f006600f402082b506e901061a68025008100f600e8027005e000c019803d15720b4c0a4814d04fe04ca01ec8e1044a223a019c31d01362294446402f803a009c0178033007a01040228355039e0e54036889c808b0074013802f007a00cc0208045112a09cc1ca4045800601dc0f7404191ae234c447836304c609e41538265145a1f3c168885f02be26f4181403d80660074013802f0006009401e83170f6e0d2412c827105620ab41d6824714ea0dd201ec8d511a6223c1b181fa80670074013802f00062ae401e804100aa00cc0014041803e041a01ec00311aa00ce11f8077138e0b4c1a480070562038401e82ab05a201aa017c8bd119e07b44464027803a000c013891d0522009c4668003120e00bc027802505a900be1768002804f009c00e8003005e00cc022829100ea23fc0208250808b0c7445e88cf11960b0404d82f8806700bc00e8027000601340198045009e0156484806d1209013e03a834904b202cc15889b3048d011646a834904b2095c1588271008901360018025003a009c0178033062e01d4001879f005e0d243db804f04b203a414a82b1055a0eb41238373012e08f4081811705860534092812e808b0c7c46940339182233c46588c3058200cc4628133029a08340894033802a0d243db81fd04b210cc42e82b10556097c16888c902be09da017c01d004e000c0178033008a018c1a980750752020c12c83150546109c05a814502e2035c01e4045804a0162019c02f003a000c0198075010607bc18b4033805e000c00e802700ea0ea4140827314be01d41d485d505020ac447989010a962194155825f05a208a4481402f804e007446088cf058a000c044823f1186070c1408006804f000c013801d000601540268045157200bc1288a4b150a00ca022c01d0089013602a801d00060134169805986a6096415880ad04a1013600182d3003a015418e809b0f9a069c3dc8009009a208202ac01d0006015402c810504e623544e4890480b3000c08288c280ab007c02a40458006233c4658ab9118a292c168814f14a1007e10b8056803b000c00e801f00b2233447e88df008a244c02f8915018606cc48c405f85b20c2c54782ab10d20af441780af14e1011611f821b1232062400587df02fe1e940c7800f10d2045c066882f00de00ac0ad82c70172011202cc05900a20ad447b4059847e086c17a830f00be01645638aa1031e003c08b82b5104e224c1188a710179017e00582b50fa5016615a88fa8083065405880a3066a03a200fc01f004e000a017c28904d62a6c55c80750162008c059837d0469009e02088cc803f00bc00e80270006007c02c80a4803f29fc02f801f06c206441a9888902fe140c0c282e680bf2ae40318353050a096414782b10a920aac1688180805f000c134802f00b3000c1698ab914a209c4019404d83160df40a14033860200cc550818f022a002c08c83290fad00ce3e7811b11ad00be4658ab914a223141388329023204540c781f0803b000c11f801d0886230c48388d500a2240410d8905158e05cc3d2886514e2099a00fc0511131007600e800311fa23cc26482ff02390076001801f0612000c00e801f005e2ae402b84c9004e0104186803303120d5c0bf807b1536002c0c8808e8083002c16987de80670984186805101aa2262017c01f061200a6264804c804f07dc46f401f803a0bfc2648106803b23340e088c280070074013801f0052238c00188f1005e0ba4448402f802e05341824003803a00a4471801f117e009c00188e9001e002c41287d100e203dc0ce801700ea02c40ca8119013a0b3c126810c8007009c262801d0052238c00f88bf08b60504007800b104a1f44038819d002e02c40ca824f05ca06d404e82cf0172000c02c80408053007c00e88d1117e009c18e802902d623c40ab82f3048200bc430816711d603f417c88ec805f22fc11c800f001620943e880eb00de02dc05c40298482007445f8027005e019c474805b11d6003c00588250fa200a447384ed02f221840cd831b029a29b200ec013003a007c013831d0066006404d88cf04b6047c0ed82c100be185c14d405f919e22f40ed82c10c2e0d0c07e834f1191) (ReplayFast.packedGroup 6 0xd740ce896280b7008449e4053801e212a020c01312c900d64b28a711081008e0d488ac802f067405e80168043008403b803480430084494802100b600d403f806d10f202340118079115623240e680bf01be05340638117075a063c0208052811b256c028803712b101fe010895d00b624dc49481cf00fe21e416d884f12a605ec011406d926e090c41e40218042016c03f808d00da055416c8a63000501b603688a2811b0b64437886d012a000c0e6884f02f621d2010c05b006a01fc04b808d05b2027400180c103d600844278924813b034401b8876812f016c16c807f013a025c010884f034a21d203cc379002e03dc0ba821300f1027648f893b10de073c04e40978182023648f806d10dd01fe01a805b0023090c4db807f00220114419407f808a247a030ca5d125d00d6030894b00b600d449b407b83be000a010c0b101c604a427b8199054a008203cc1610241016e02d80451251016e02d8061808a248c022822111790026004883280b70d2406d825880af016c157402980060b4c07f801f005206ac4914029803e06ac165401f80c200a40468029142e0b4400f805703c90186030807b003e00a403c8377142602a40f28297138d01ee014807906ee0cda030c02906ee284c00f81c703ca0b4402bc2af075a015a01ec2bd055900a611d8028807725a4530896e8053000c014803b0356027c45b4029807a00a201dc0611572018403d82d3003e0524070815902b604040d680a9007601dc04b807e80f700f4030c0770052007c03081ab125a265c0e9821904de2122030c0291412007c137807b002624bc030883280f7055c548897280c30ae449a40298992007c03b821504de01ec0df836706de040c14681ab0051015e1a2829e807706c44f4402d827228da014c0570059007e11d801e804724dc00687ee803f007c01e8045013601dc01d801f042a132403d802906ae0d9c1b78103051a09ac1898023014e0184001409b90da024e009887e80c3024c00980611145024e457806181be024a022c1ab000500ee00f80950006009c060802900ee0734264807b06ce08541b78103067600ec4268148807704dc04d834b075a031c0b380df1175007e11d8045003e0ddc50980610075011600f81050089009e01380130881011600f800306ee030450982d114ba0112013c027123d0116050893a803f007c056804510b2004c169885a815b0114169801f000602b4436887d10f607441ca40ad803e004c00e887e808b007c02280950152025e4e380d9057e2b0c081836f048d025606087c110dd011604a800b008902563de80091031015e00680110f6900b63fa8009107d007e00f802d1146004c00588af05a61f22016c04f06a222b200fc01f005a02b404b8929125a02541708057124a123c495814d0131025e016801f015a002c16980970ffd02b605a8929015a24ba05ac01312da25cc056c19f000500b600f802c812f0b843c9402d809e00b44ae806d83d6000a016c00301be0744500401f80da007c056802d012e24bc496892512560a8404c40978016025c05b89c70562000c49a8804812f0b4c0dd402d80da007c0568097005a258c4b08957032207c2016c02d016e0524001814d133500b6120802d13cd025e036801f0016003c0178097016e205c0c880b4816f0a24054826b0372091205acaa11029025e16987ba80db01b404b89730006055c1984097802624bc00180df03a62802036c241012e01b4261887106ca064449c89ad021e26a2036c35b127226b403689aa812f004c00180df039a0e54500896280af025c02b40ad837a076455584b301590186030840d02ba03ca04cc1170226063c08c8098816701444b840af833a093a02ec16f00b9026e04d8518807b01dc01e40ad867e0bc2052c2430421028e07c8a288143002c405409f877e074c294409d82ce24da04dc51d0b721e7204bcaab15760d1c1b7823705ed02565558abb06de2a4c17b831104fa06f2047c9bf000502264d38002810f07840c5807185d62af2037c00f108629c4165406b936e2102031c00b0ffd017e007884080b70eec001405581fe000a027c01d000501360078842808b003c3d8404186ae025201ec349028d00ee1bb809e8067131417f402780161fd200ec1cd0215005600981688007000c00e8027008a0054019803b00aa013c01e804d05d2013c026822b0081013647f804d0472057c00587e1001e0c6c4184055805e08fc48488ff098e003c0e5894105de0d02027c02f114100ee0198015008a009c01d888f11c2234c11188db1496003c00582d105b6208c3e780ef10bd013613a886a807b0a44136403b803a000c04288d480670054022801d000600cc00582d306a21f82019c8e10066002c16687ce806708ec46a4015808a009c00e8003098a0bfc0198015007601340058553009e04ec536814d00aa00f447c87db151e0b4416d80cb001e048a01ec14d09da121c15e82230fa6218c01e882680ab226c44b87c509da0ccc42b803d1039013e47b88990446243a026c23f004a019c005804d0fa500ee26282ff0a46039c005803b009e0b4c09d87470e861f6c251817908d6063c15d846914da2a840bf81e90a82054c0a881870a19013e55c82d30fad00ee3ec828902ca2a6a00ac0330006007426282ff008a00ec00a804f120223cc02a81b31209)) (q (ReplayFast.packedGroup 6 0x140228921003e01544914005808a00140208005008a00242218974801300140228034800b0114002809305a60032002c04500120b4c00280c304d20114016813b0b5e018a002c04500520014006c00b0f7d00160228009000a01140058029006609043fe84ed00ce1ffa002c045000a00260148026800b01140028ab90052002412a82c704b209c419a8015001600a43fd880101320ca426a814d0211002601481ba800b00a400e4001800201dc00480050002011412189b7001900260028011000100160008085000201dc000801f008a00244bf800500a200dc4bc400d8026003c41f40098012001419d8000801301140028009001a01440178992801b00041218009008a00144db8037108a263c14e896a801300042218005800201dc0228001003e090c0028921001e01aa002c0450002090c0028003136e027c0294005800a01140008243125e24b44928021152a2a1c0c7811900060b041df89b71066295c49380a512560abc530825d065100160228001000a007c4c0809f11a50016022800502be2a5416b84f70012000c00383bf037600ac15782d100620192004c045124e24bc3f1800d123e29c441982c114ad00160228001048600840028003077e270c0e98219136e211a002c021000201141218995000a001e0058804800b26dc012884b053a25ca000c0050002001c12080ab0002001401d81e70052001c134804513161fe44c4800f108600f40068008807b095455c82710236260a004c04512cd001e01e803b001200140148006807b079c01dc0550009002600280090076011416981bb010e001201dc00505a600040048045003b0074016c00b0ff900760228051002b002c4014009800a01c4000804505a601740f087e303160022003c013003900160008007000a00540228975005a057c54a8067131605f403a8a6501ca0b4410780ba805b00540228975000e00140008987005a02ac4c282d9154e1e644b3402d802a01144ba80071316261c0f1817c802b001c000811f002a011401e8a95031e0014033821f02be047c001802d134e25c401f803a805b047c4d380b312d5005600a8007023e00b401ec965006b25ec1dd88d2805b0054003811f005a00d40348002806b00044d38005015600d2016c015005a001c08f8001007a011c4b6403d800e005401e80ed0442052a01ec0ed038900d615a88de802b001c0278021118204ac0e683bb137e290c04880c6800f001c00a806f124500760058808802b005454a818f011d0056003800100b600742628045002a0bfc165401d800e016c01a8975130e0b644c5803d12ce0a7415588430562078c07a88b30ff2010c00e403d94e2013201ac007009e016a00ac98712ea261416c8a47108629c45538966800f0004022803d0092001c00a8553006a0054036815f152a063c001803f00be00ee1ae81df007501b653880030776003c4e78848807f0eec4ea803e800f012401e804500022484003891f002a24ac1258553125900560008a87002a2a52003ca95031e08fc033800712590126022804900da25f404489650342000a036c045009200b4020800109820bfc01e4049808a00b4036800304420122036c045007a000411f80ab00060eec11089cf132501a6110896c807b0114000803d00f601b40348a71001e2112036c05100fa154c036407d94e2039c007884880f7154c02e406d80a2017e009897080bb249c028892c806b25f400181a1001e00d201ec045005a000c01e8979001e2104538827b12c900f6000803d14e2017201ec3bb0442263c01e884680bb011c024c01312d9011e111804700d203441298163115d011e023852b1321011e028802f81a225c2016c021124100562a98014803b0b2419381ae802b116c260816d0a8e04fc1718481095e05da003c35d09e50006003801d00020054046892301e224ca00ac02d000e000400e802f008e2a540c7882d0029011e4c681ab039500b600e805b0002001c00181ab0029000600e8001011a079a000c01d000e0004001802f005a057c54a8a87012a01144c681d300ea017452f898505160b1c040825901f601f4045402d805a263403f8974805b00b400081cd008e0124154800b14ba031c40682d101b901260e683bf126a002c06282b100da01ea023c9b10f3226d2017c05f003b015400e402381fe233a00ec007023e01240448023003a267c3d48965060e0ee400189bf13fa031c06282ad055e290c1fd820507ba0bf4017401d800e047c001804702be0074007883f0b5a068c0134047823e00744b6804712e501b6064808a805f02441c480a2800f001c017806d011b00a4022807980161fe2036c00703cd00be003800300da00640ed808d012a26dc03c81d30c2e00bc0ea4095952a02540c781d3001e060c4214095801e2152046c1db005a26dc03c801903a6185c1a881d480f306ac4c6402d80f2074c016821910a100b6016804710a501fe023898680f7011c408407990aa04b44c6406d800e017e001805b152a063c4a881d30306248a003c07b00aa01e4036800700fe000c54a818f1442017c007808d15ca0ba440f408d8402212203fc06d000e01e400181d3003a01fc10c884080ff003c023884680f301b40038003003a014a003c1db003200ac538800702ae05ac30b406d80aa008e0988945119e008454a8a430046) (ReplayFast.packedGroup 4 0x8005000e0114436800b05b6000c00480608017011400389230016247c08f886d000a03040ff892d04ea005c451400b800e01144368923000a0b6c0058a4b125d002e0028007008a21b4491802103fe039c496400986760082003c005008a0024003809b001e206c42f825b0016220c0068349110e0b7c0e98a5f1109002e4d3885e8013004c002804f0022002c16d88d1001229744b9400b8026013c008896700160012008c7a500090026264807700110036264831905da0d244a08059031a04441e28039070d002e16d805680130b6c516801b055d001e027800b0f9e1efc013823f0376001400387f906920b7c3fe813b001228dc4024009869207e4088400785b60eec0ff89c310061ffc0338a5d100900160028007001224841a8894480130024003801f1246001449783b910da00a4001801903b60b045458027018e266c141804b029a192c039811280130d4400f8007000a008c4a84007800e00240208007001200144c088d3077e00341a487c2801b00140038009130225d400587f70772006414381db0c2e004c0078965108200944bb800d032a020c057897d0a3625fc282872c801b0ee44698227018d00260038005050e042a003c045003e00a403c8207008a00140148006800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18451 : (runProg 6 (evenMask 217) (s18451,get4 s18451 0) p18451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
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
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s18451 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6836 u89 89),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1574 32),(R u112 Z2429 112),Z4168⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z7119 u89 89),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,Z1844,(R Z2782 u114 114),Z5077⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7469 u77 77),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2038 48),(R u127 Z3044 127),Z5293⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z7704 u89 89),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2235,Z3437,(R Z6322 u77 77)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z6932 u77 77) u82 82),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1632 32),(R u112 Z2473 112),Z4628⟩,⟨⟨(R Z562 u67 67),(R Z7306 u77 77),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1866,Z2840,Z5143⟩,⟨⟨(R u83 Z1021 83),(R (R Z7513 u82 82) u89 89),(R u83 Z1021 83),(R u83 Z1021 83)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z3104 u128 128),Z5720⟩,⟨⟨(R u32 Z1419 32),Z7750,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2275 112),Z3614,(R Z6391 u82 82)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6983 u89 89),(R Z294 u66 66),(R Z294 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R (R (R Z2650 u50 50) u51 51) u180 180),Z4802⟩,⟨⟨Z634,(R (R Z7402 u77 77) u82 82),Z634,Z634⟩,Z1966,(R u113 Z2924 113),Z5213⟩,⟨⟨Z1137,(R Z7535 u82 82),Z1137,Z1137⟩,(R u74 Z2166 74),Z3181,Z5966⟩,⟨Z1466,Z2318,Z3733,Z6738⟩⟩,⟨⟨⟨(R Z349 u67 67),(R Z7072 u77 77),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z2748,Z4935⟩,⟨⟨Z736,(R (R Z7443 u77 77) u89 89),Z736,Z736⟩,(R u37 Z1993 37),Z2988,Z5258⟩,⟨⟨(R Z1198 u85 85),(R Z7565 u82 82),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2205,(R (R u127 Z3261 127) u128 128),Z6162⟩,⟨(R u32 Z1521 32),(R u48 Z2363 48),Z3862,(R Z6792 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z6841,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R u96 Z1599 96),(R u112 Z2434 112),Z4212⟩,⟨⟨Z512,Z7133,Z512,Z512⟩,Z1848,(R (R (R (R Z2808 u51 51) u53 53) u63 63) u183 183),Z5097⟩,⟨⟨Z894,(R Z7473 u77 77),Z894,Z894⟩,(R u48 Z2048 48),Z3056,Z5305⟩,⟨⟨Z1316,(R Z7715 u89 89),Z1316,Z1316⟩,(R u48 Z2243 48),Z3454,(R Z6334 u77 77)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6939 u77 77),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1642 32),(R u112 Z2478 112),Z4736⟩,⟨⟨(R Z586 u10 10),(R Z7313 u82 82),(R Z586 u10 10),(R Z586 u10 10)⟩,(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),Z2864,Z5152⟩,⟨⟨(R u83 Z1025 83),(R (R Z7518 u82 82) u89 89),(R u83 Z1025 83),(R u83 Z1025 83)⟩,Z2113,(R (R (R (R Z3131 u53 53) u57 57) u63 63) u189 189),Z5738⟩,⟨⟨(R u32 Z1430 32),Z7761,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2286 112),Z3618,Z6535⟩⟩,⟨⟨⟨Z300,(R Z6990 u89 89),Z300,Z300⟩,(R u2 Z1725 2),Z2672,Z4811⟩,⟨⟨Z671,(R (R Z7407 u77 77) u82 82),Z671,Z671⟩,Z1970,(R u113 Z2936 113),Z5224⟩,⟨⟨(R Z1145 u85 85),(R Z7547 u82 82),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u74 Z2171 74),Z3190,Z6014⟩,⟨(R u21 Z1481 21),(R (R Z2345 u77 77) u101 101),Z3761,(R Z6768 u89 89)⟩⟩,⟨⟨⟨Z377,(R Z7080 u77 77),Z377,Z377⟩,(R Z1812 u115 115),(R (R (R Z2756 u50 50) u53 53) u182 182),Z5058⟩,⟨⟨Z740,(R Z7448 u77 77),Z740,Z740⟩,Z2009,(R Z2997 u114 114),Z5263⟩,⟨⟨(R u32 Z1218 32),(R Z7691 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2218,(R u48 (R u32 Z3284 32) 48),Z6274⟩,⟨(R u32 Z1532 32),(R u112 Z2378 112),Z3875,(R Z6799 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z6865,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,(R u127 (R u96 Z1605 96) 127),(R u48 Z2456 48),Z4240⟩,⟨⟨Z531,(R Z7297 u77 77),Z531,Z531⟩,Z1853,(R u127 Z2815 127),Z5122⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R Z7480 u77 77),(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,(R u112 Z2064 112),Z3077,Z5368⟩,⟨⟨Z1376,(R Z7725 u89 89),Z1376,Z1376⟩,(R u48 Z2254 48),Z3462,(R Z6361 u82 82)⟩⟩,⟨⟨⟨(R u2 Z259 2),(R Z6945 u77 77),(R u2 Z259 2),(R u2 Z259 2)⟩,(R u96 Z1648 96),(R (R u112 Z2487 112) u128 128),Z4763⟩,⟨⟨(R u74 Z593 74),(R Z7344 u89 89),(R u74 Z593 74),(R u74 Z593 74)⟩,Z1924,Z2870,Z5173⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z7522 u82 82),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2134,Z3156,Z5796⟩,⟨⟨(R u96 Z1445 96),Z7781,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2305,Z3658,Z6713⟩⟩,⟨⟨⟨Z320,Z7002,Z320,Z320⟩,Z1749,(R (R Z2676 u114 114) u115 115),Z4910⟩,⟨⟨(R Z694 u10 10),(R (R Z7434 u77 77) u89 89),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1977,Z2965,Z5232⟩,⟨⟨(R u21 Z1152 21),(R Z7551 u82 82),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u74 Z2180 74),(R Z3210 u128 128),(R Z6046 u82 82)⟩,⟨Z1485,(R u48 Z2349 48),Z3826,(R Z6783 u77 77)⟩⟩,⟨⟨⟨Z403,(R Z7086 u82 82),Z403,Z403⟩,Z1818,Z2764,Z5063⟩,⟨⟨(R Z773 u77 77),(R Z7452 u77 77),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2022,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5272⟩,⟨⟨(R u96 Z1235 96),(R Z7695 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2227,Z3339,(R (R Z6293 u77 77) u82 82)⟩,⟨(R u96 Z1546 96),(R u112 Z2389 112),Z3879,(R Z6804 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6887 u82 82),Z158,Z158⟩,(R u32 Z1627 32),(R u48 Z2466 48),Z4548⟩,⟨⟨Z550,(R Z7302 u77 77),Z550,Z550⟩,Z1858,(R u127 Z2827 127),Z5139⟩,⟨⟨Z989,(R Z7486 u77 77),Z989,Z989⟩,(R u112 Z2071 112),(R Z3099 u128 128),Z5537⟩,⟨⟨(R u83 Z1403 83),Z7734,(R u83 Z1403 83),(R u83 Z1403 83)⟩,(R u48 Z2261 48),Z3542,(R Z6375 u82 82)⟩⟩,⟨⟨⟨Z275,(R Z6952 u82 82),Z275,Z275⟩,(R u96 Z1653 96),Z2628,Z4779⟩,⟨⟨Z616,Z7355,Z616,Z616⟩,(R u37 Z1931 37),(R Z2890 u128 128),Z5185⟩,⟨⟨(R u21 Z1101 21),(R Z7529 u82 82),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2144,Z3167,Z5883⟩,⟨(R u96 Z1452 96),(R u37 Z2312 37),Z3715,Z6727⟩⟩,⟨⟨⟨Z334,(R Z7054 u82 82),Z334,Z334⟩,(R (R Z1763 u66 66) u114 114),(R u113 Z2708 113),Z4929⟩,⟨⟨(R u74 Z715 74),(R (R Z7439 u77 77) u89 89),(R u74 Z715 74),(R u74 Z715 74)⟩,(R u37 Z1989 37),Z2978,Z5240⟩,⟨⟨(R u83 Z1180 83),(R Z7557 u82 82),(R u83 Z1180 83),(R u83 Z1180 83)⟩,Z2192,(R u127 Z3252 127),(R Z6113 u82 82)⟩,⟨(R (R Z1516 u77 77) u85 85),(R u48 Z2359 48),Z3832,(R Z6788 u77 77)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z7091 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1828,Z2775,Z5068⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7457 u77 77),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2028,(R u127 Z3031 127),Z5288⟩,⟨⟨(R u96 Z1244 96),(R Z7700 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2231,Z3399,(R Z6309 u77 77)⟩,⟨(R u96 Z1558 96),(R u48 Z2406 48),Z4148,(R Z6832 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6837 u89 89),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u32 Z1575 32),(R u127 (R u112 Z2430 112) 127),Z4172⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z7121 u89 89),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,Z1845,(R Z2785 u114 114),Z5083⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7470 u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2039 48),Z3052,Z5298⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z7712 u89 89),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2236,Z3439,(R Z6326 u77 77)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6935 u77 77) u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1633 32),(R u112 Z2474 112),Z4652⟩,⟨⟨(R Z563 u67 67),(R (R Z7309 u82 82) u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,Z1869,Z2841,Z5144⟩,⟨⟨(R u83 Z1022 83),(R (R Z7515 u82 82) u89 89),(R u83 Z1022 83),(R u83 Z1022 83)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3105,Z5727⟩,⟨⟨(R u32 Z1420 32),Z7751,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2279 112),Z3615,(R Z6494 u89 89)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z6985 u89 89),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u113 (R u65 Z1705 65) 113),(R (R (R Z2651 u50 50) u51 51) u180 180),Z4804⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R (R Z7404 u77 77) u82 82),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,Z1967,(R u113 Z2927 113),Z5217⟩,⟨⟨Z1141,(R Z7536 u82 82),Z1141,Z1141⟩,Z2167,Z3182,(R Z5969 u77 77)⟩,⟨Z1476,Z2327,Z3758,Z6739⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7073 u77 77),(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z2749,Z5007⟩,⟨⟨Z737,(R Z7444 u77 77),Z737,Z737⟩,Z1996,(R Z2993 u114 114),Z5259⟩,⟨⟨(R u32 Z1209 32),(R Z7566 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2209,(R (R u127 Z3262 127) u128 128),Z6166⟩,⟨(R u32 Z1522 32),(R u48 Z2364 48),Z3863,(R (R Z6795 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z6847,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,(R u96 Z1600 96),(R u127 (R u112 Z2435 112) 127),Z4224⟩,⟨⟨Z518,Z7154,Z518,Z518⟩,Z1850,(R (R (R (R Z2809 u51 51) u53 53) u63 63) u183 183),Z5100⟩,⟨⟨(R u2 Z900 2),(R Z7474 u77 77),(R u2 Z900 2),(R u2 Z900 2)⟩,(R u48 Z2050 48),Z3060,Z5307⟩,⟨⟨(R Z1333 u10 10),(R Z7716 u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2247 48),Z3455,(R Z6338 u77 77)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6941 u77 77),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1643 96),(R u112 Z2480 112),Z4751⟩,⟨⟨(R Z588 u10 10),(R Z7316 u82 82),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),Z2865,Z5160⟩,⟨⟨(R Z1041 u82 82),(R (R Z7519 u82 82) u89 89),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2130,(R u127 Z3132 127),Z5743⟩,⟨⟨(R u32 Z1432 32),Z7766,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2287 112),Z3619,Z6542⟩⟩,⟨⟨⟨Z308,(R Z6991 u89 89),Z308,Z308⟩,(R u2 Z1727 2),Z2673,Z4854⟩,⟨⟨Z679,(R (R Z7408 u77 77) u82 82),Z679,Z679⟩,(R Z1971 u101 101),Z2946,Z5227⟩,⟨⟨(R Z1147 u82 82),(R Z7548 u82 82),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u74 Z2172 74),Z3191,Z6018⟩,⟨Z1482,(R (R Z2346 u77 77) u101 101),Z3762,Z6770⟩⟩,⟨⟨⟨Z378,(R Z7081 u77 77),Z378,Z378⟩,(R (R Z1814 u67 67) u115 115),(R (R (R Z2757 u50 50) u53 53) u182 182),Z5059⟩,⟨⟨Z747,(R Z7449 u77 77),Z747,Z747⟩,Z2010,Z2999,Z5264⟩,⟨⟨(R u32 Z1221 32),(R Z7692 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2223,Z3333,Z6278⟩,⟨(R u32 Z1533 32),(R u112 Z2385 112),Z3876,(R Z6800 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z6870,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R u96 Z1606 96),(R u48 Z2458 48),Z4248⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z7298 u77 77),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,Z1854,(R u127 Z2821 127),Z5127⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7481 u77 77),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2065 112),Z3078,Z5455⟩,⟨⟨Z1383,(R Z7728 u89 89),Z1383,Z1383⟩,(R u48 Z2255 48),Z3465,(R Z6365 u82 82)⟩⟩,⟨⟨⟨Z261,(R (R Z6948 u82 82) u89 89),Z261,Z261⟩,(R u96 Z1649 96),(R u113 Z2515 113),Z4770⟩,⟨⟨(R u74 Z594 74),(R Z7346 u89 89),(R u74 Z594 74),(R u74 Z594 74)⟩,(R u37 Z1925 37),Z2872,Z5178⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z7524 u82 82),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2135,Z3158,Z5838⟩,⟨⟨(R u96 Z1446 96),Z7783,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u37 Z2306 37),Z3660,(R Z6717 u82 82)⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z7018,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,(R Z1759 u114 114),(R (R Z2677 u114 114) u115 115),Z4916⟩,⟨⟨Z695,(R (R Z7435 u77 77) u89 89),Z695,Z695⟩,(R u37 Z1978 37),(R (R (R Z2967 u50 50) u57 57) u186 186),Z5233⟩,⟨⟨(R u21 Z1163 21),(R Z7553 u82 82),(R u21 Z1163 21),(R u21 Z1163 21)⟩,(R u74 Z2182 74),(R u127 Z3248 127),Z6062⟩,⟨(R u21 Z1486 21),(R u48 Z2350 48),Z3829,(R Z6784 u77 77)⟩⟩,⟨⟨⟨Z404,(R Z7088 u82 82),Z404,Z404⟩,Z1821,Z2769,Z5064⟩,⟨⟨(R Z774 u77 77),(R Z7454 u77 77),(R Z774 u77 77),(R Z774 u77 77)⟩,(R Z2024 u101 101),(R (R (R (R Z3025 u51 51) u57 57) u63 63) u187 187),Z5280⟩,⟨⟨(R u96 Z1236 96),(R Z7696 u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2228,Z3394,(R (R Z6294 u77 77) u82 82)⟩,⟨(R u96 Z1547 96),(R u48 Z2402 48),Z3881,(R Z6805 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6890 u89 89),Z159,Z159⟩,(R u32 Z1628 32),(R u48 Z2468 48),Z4584⟩,⟨⟨Z557,(R Z7303 u77 77),Z557,Z557⟩,Z1859,(R u127 Z2828 127),Z5140⟩,⟨⟨Z1005,(R Z7487 u77 77),Z1005,Z1005⟩,(R u112 Z2074 112),(R Z3100 u128 128),Z5603⟩,⟨⟨(R u83 Z1404 83),Z7735,(R u83 Z1404 83),(R u83 Z1404 83)⟩,(R u112 Z2269 112),Z3564,(R Z6377 u82 82)⟩⟩,⟨⟨⟨Z277,(R Z6953 u82 82),Z277,Z277⟩,(R u96 Z1655 96),Z2645,Z4780⟩,⟨⟨Z621,Z7358,Z621,Z621⟩,(R u37 Z1932 37),(R Z2891 u128 128),Z5197⟩,⟨⟨(R u21 Z1102 21),(R Z7530 u82 82),(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R Z2159 u10 10),Z3176,(R Z5895 u77 77)⟩,⟨(R u96 Z1456 96),(R u37 Z2313 37),Z3716,Z6730⟩⟩,⟨⟨⟨Z342,Z7058,Z342,Z342⟩,Z1765,(R u113 Z2712 113),Z4932⟩,⟨⟨(R Z721 u77 77),(R (R Z7440 u77 77) u89 89),(R Z721 u77 77),(R Z721 u77 77)⟩,(R u37 Z1990 37),Z2979,Z5247⟩,⟨⟨(R u83 Z1191 83),(R Z7562 u82 82),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2201,(R u127 Z3253 127),Z6142⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R u48 Z2360 48),Z3859,(R Z6789 u77 77)⟩⟩,⟨⟨⟨(R u74 Z489 74),(R Z7093 u82 82),(R u74 Z489 74),(R u74 Z489 74)⟩,Z1830,Z2776,Z5069⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7458 u77 77),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R Z2029 u101 101),(R u127 Z3032 127),Z5289⟩,⟨⟨(R u96 Z1245 96),(R Z7701 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2232,Z3433,(R Z6310 u77 77)⟩,⟨(R u96 Z1559 96),(R u48 Z2408 48),Z4152,(R Z6833 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6838 u89 89),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1578 32),(R u112 Z2432 112),Z4184⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z7123 u89 89),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,Z1846,Z2787,Z5091⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7471 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2041 48),Z3054,Z5303⟩,⟨⟨Z1307,(R Z7713 u89 89),Z1307,Z1307⟩,Z2238,Z3451,(R Z6330 u77 77)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6936 u77 77),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1636 32),(R u112 Z2476 112),Z4688⟩,⟨⟨(R Z564 u67 67),(R Z7310 u82 82),(R Z564 u67 67),(R Z564 u67 67)⟩,Z1870,Z2852,Z5145⟩,⟨⟨(R u83 Z1023 83),(R (R Z7516 u82 82) u89 89),(R u83 Z1023 83),(R u83 Z1023 83)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3115,Z5732⟩,⟨⟨(R u32 Z1425 32),Z7753,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2280 112),Z3616,(R Z6506 u89 89)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6987 u89 89),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1712,(R (R (R Z2652 u50 50) u51 51) u180 180),Z4807⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R (R Z7405 u77 77) u82 82),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,Z1968,(R u113 Z2930 113),Z5218⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7538 u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u74 Z2169 74),Z3184,(R Z5970 u77 77)⟩,⟨(R u21 Z1477 21),Z2333,Z3759,(R Z6764 u77 77)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z7075 u77 77),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z2750,Z5036⟩,⟨⟨Z738,(R Z7446 u77 77),Z738,Z738⟩,Z1997,(R Z2994 u114 114),Z5260⟩,⟨⟨(R u32 Z1210 32),(R Z7688 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2212,(R u48 (R u32 Z3280 32) 48),(R Z6234 u77 77)⟩,⟨(R u32 Z1523 32),(R u112 Z2375 112),Z3864,(R Z6796 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z6849,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u127 (R u96 Z1602 96) 127),(R u112 Z2436 112),Z4232⟩,⟨⟨Z519,(R (R Z7293 u77 77) u82 82),Z519,Z519⟩,Z1851,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5104⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z7475 u77 77),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,(R u112 Z2058 112),Z3061,Z5308⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7717 u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2249 48),Z3456,(R Z6342 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),(R Z6942 u77 77),(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,(R u96 Z1645 96),(R u112 Z2483 112),Z4753⟩,⟨⟨Z590,(R Z7319 u82 82),Z590,Z590⟩,(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),Z2866,Z5167⟩,⟨⟨(R u21 Z1044 21),(R (R Z7520 u82 82) u89 89),(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2131,(R u127 Z3133 127),Z5744⟩,⟨⟨(R u96 Z1440 96),Z7768,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2295,Z3620,Z6670⟩⟩,⟨⟨⟨Z309,Z6994,Z309,Z309⟩,(R u2 Z1730 2),Z2674,Z4883⟩,⟨⟨Z680,(R (R Z7409 u77 77) u82 82),Z680,Z680⟩,(R Z1972 u101 101),Z2958,Z5230⟩,⟨⟨Z1148,(R Z7549 u82 82),Z1148,Z1148⟩,(R u74 Z2177 74),(R Z3207 u128 128),Z6026⟩,⟨(R u21 Z1483 21),(R (R Z2347 u77 77) u101 101),Z3763,(R (R Z6779 u77 77) u82 82)⟩⟩,⟨⟨⟨Z379,(R (R Z7084 u82 82) u89 89),Z379,Z379⟩,(R (R Z1815 u67 67) u115 115),(R (R (R Z2759 u50 50) u53 53) u182 182),Z5060⟩,⟨⟨Z748,(R Z7450 u77 77),Z748,Z748⟩,Z2020,(R (R (R (R Z3020 u51 51) u57 57) u63 63) u187 187),Z5265⟩,⟨⟨(R u96 Z1229 96),(R Z7693 u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2224,Z3335,Z6282⟩,⟨(R u32 Z1534 32),(R u112 Z2387 112),Z3877,(R Z6801 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6882,Z141,Z141⟩,(R u127 (R u96 Z1607 96) 127),(R u48 Z2461 48),Z4508⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z7300 u77 77),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,Z1856,(R u127 Z2822 127),Z5133⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z7484 u77 77),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2067 112),Z3080,Z5459⟩,⟨⟨(R u83 Z1394 83),(R Z7729 u89 89),(R u83 Z1394 83),(R u83 Z1394 83)⟩,(R u48 Z2259 48),Z3514,(R Z6367 u82 82)⟩⟩,⟨⟨⟨Z262,(R Z6949 u82 82),Z262,Z262⟩,(R u96 Z1650 96),(R u113 Z2516 113),Z4773⟩,⟨⟨(R u74 Z595 74),(R Z7349 u89 89),(R u74 Z595 74),(R u74 Z595 74)⟩,(R u37 Z1927 37),Z2878,Z5183⟩,⟨⟨Z1095,(R Z7525 u82 82),Z1095,Z1095⟩,Z2136,Z3163,Z5840⟩,⟨⟨(R u96 Z1450 96),Z7829,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u37 Z2310 37),Z3680,(R Z6720 u89 89)⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z7021,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,(R (R Z1761 u66 66) u114 114),(R (R Z2678 u114 114) u115 115),Z4923⟩,⟨⟨(R Z697 u10 10),(R (R Z7437 u77 77) u89 89),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u37 Z1980 37),(R (R (R Z2970 u50 50) u57 57) u186 186),Z5236⟩,⟨⟨(R u21 Z1164 21),(R Z7554 u82 82),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2183,(R u127 Z3249 127),Z6090⟩,⟨Z1489,(R u48 Z2351 48),Z3830,(R Z6786 u77 77)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R Z7089 u82 82),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1822,Z2770,Z5065⟩,⟨⟨Z775,(R Z7455 u77 77),Z775,Z775⟩,(R Z2026 u101 101),(R u127 Z3026 127),Z5281⟩,⟨⟨(R u96 Z1238 96),(R Z7698 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2229,Z3395,(R (R Z6295 u77 77) u82 82)⟩,⟨(R u96 Z1556 96),(R u48 Z2403 48),Z3984,(R Z6829 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6917 u77 77),Z186,Z186⟩,(R u32 Z1629 32),(R u48 Z2471 48),Z4596⟩,⟨⟨(R Z559 u67 67),(R Z7304 u77 77),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1860,(R u127 Z2833 127),Z5141⟩,⟨⟨Z1009,(R Z7488 u77 77),Z1009,Z1009⟩,Z2083,(R Z3101 u128 128),Z5658⟩,⟨⟨(R u83 Z1406 83),Z7737,(R u83 Z1406 83),(R u83 Z1406 83)⟩,(R u112 Z2273 112),Z3572,(R Z6386 u82 82)⟩⟩,⟨⟨⟨Z282,(R Z6955 u82 82),Z282,Z282⟩,(R (R u96 Z1658 96) u128 128),Z2646,Z4781⟩,⟨⟨Z622,(R (R (R Z7400 u77 77) u82 82) u89 89),Z622,Z622⟩,(R u37 Z1934 37),(R Z2892 u128 128),Z5203⟩,⟨⟨(R u21 Z1104 21),(R Z7532 u82 82),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R Z2162 u10 10),Z3179,Z5943⟩,⟨(R u96 Z1457 96),Z2314,Z3719,(R Z6734 u82 82)⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z7068 u77 77) u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1770,(R u113 Z2718 113),Z4933⟩,⟨⟨Z724,(R (R Z7441 u77 77) u89 89),Z724,Z724⟩,(R u37 Z1991 37),Z2984,Z5253⟩,⟨⟨(R u83 Z1192 83),(R Z7563 u82 82),(R u83 Z1192 83),(R u83 Z1192 83)⟩,Z2203,(R (R u127 Z3258 127) u128 128),Z6150⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R u48 Z2361 48),Z3860,(R Z6790 u77 77)⟩⟩,⟨⟨⟨(R u74 Z492 74),(R Z7094 u82 82),(R u74 Z492 74),(R u74 Z492 74)⟩,Z1840,Z2780,Z5070⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7459 u77 77),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2032 48),Z3035,Z5290⟩,⟨⟨Z1255,(R Z7702 u89 89),Z1255,Z1255⟩,Z2233,Z3434,(R Z6313 u77 77)⟩,⟨Z1572,(R u48 Z2410 48),Z4160,(R Z6834 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z6839,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,(R u32 Z1580 32),(R u127 (R u112 Z2433 112) 127),Z4200⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z7127 u89 89),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,Z1847,Z2797,Z5093⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7472 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2045 48),Z3055,Z5304⟩,⟨⟨Z1309,(R Z7714 u89 89),Z1309,Z1309⟩,Z2240,Z3452,(R Z6333 u77 77)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6937 u77 77),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u32 Z1640 32),(R u112 Z2477 112),Z4734⟩,⟨⟨Z565,(R Z7311 u82 82),Z565,Z565⟩,(R u37 Z1873 37),Z2853,Z5146⟩,⟨⟨(R u83 Z1024 83),(R (R Z7517 u82 82) u89 89),(R u83 Z1024 83),(R u83 Z1024 83)⟩,Z2110,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5733⟩,⟨⟨(R u32 Z1426 32),Z7755,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2285 112),Z3617,Z6533⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6988 u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1723,Z2671,Z4808⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R Z7406 u77 77) u82 82),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,Z1969,(R u113 Z2933 113),Z5220⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7546 u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2170,Z3189,(R Z5971 u77 77)⟩,⟨(R u21 Z1480 21),(R (R Z2343 u77 77) u101 101),Z3760,(R Z6765 u82 82)⟩⟩,⟨⟨⟨Z372,(R Z7078 u77 77),Z372,Z372⟩,Z1796,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5057⟩,⟨⟨Z739,(R Z7447 u77 77),Z739,Z739⟩,Z2002,(R Z2996 u114 114),Z5262⟩,⟨⟨(R u32 Z1215 32),(R Z7690 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2217,(R u48 (R u32 Z3283 32) 48),Z6270⟩,⟨(R u32 Z1531 32),(R u112 Z2376 112),Z3874,(R Z6797 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z6863,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,(R u96 Z1604 96),(R u127 (R u112 Z2437 112) 127),Z4236⟩,⟨⟨Z522,(R (R Z7296 u77 77) u89 89),Z522,Z522⟩,Z1852,(R (R (R (R Z2813 u51 51) u53 53) u63 63) u183 183),Z5110⟩,⟨⟨(R u83 Z967 83),(R Z7479 u77 77),(R u83 Z967 83),(R u83 Z967 83)⟩,(R u112 Z2061 112),Z3075,Z5310⟩,⟨⟨Z1360,(R Z7723 u89 89),Z1360,Z1360⟩,(R u48 Z2253 48),Z3460,(R Z6346 u77 77)⟩⟩,⟨⟨⟨Z247,(R Z6944 u77 77),Z247,Z247⟩,(R u96 Z1646 96),(R u112 Z2485 112),Z4757⟩,⟨⟨(R Z591 u10 10),(R Z7343 u89 89),(R Z591 u10 10),(R Z591 u10 10)⟩,(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),Z2867,Z5172⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R Z7521 u82 82) u89 89),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,Z2133,(R u127 Z3145 127),Z5745⟩,⟨⟨(R u96 Z1444 96),Z7778,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u37 Z2300 37),Z3656,Z6686⟩⟩,⟨⟨⟨Z310,Z6997,Z310,Z310⟩,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z2675 u114 114) u115 115),Z4904⟩,⟨⟨(R Z692 u10 10),(R (R Z7410 u77 77) u82 82),(R Z692 u10 10),(R Z692 u10 10)⟩,(R Z1974 u101 101),Z2959,Z5231⟩,⟨⟨(R u21 Z1151 21),(R Z7550 u82 82),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u74 Z2178 74),(R Z3208 u128 128),(R Z6042 u77 77)⟩,⟨(R u21 Z1484 21),Z2348,Z3764,(R (R Z6782 u77 77) u89 89)⟩⟩,⟨⟨⟨Z380,(R Z7085 u82 82),Z380,Z380⟩,(R (R Z1817 u67 67) u115 115),Z2763,Z5062⟩,⟨⟨Z749,(R Z7451 u77 77),Z749,Z749⟩,Z2021,(R (R (R (R Z3021 u51 51) u57 57) u63 63) u187 187),Z5266⟩,⟨⟨(R u96 Z1232 96),(R Z7694 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2226,Z3337,Z6290⟩,⟨(R u32 Z1535 32),(R u112 Z2388 112),Z3878,(R Z6802 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z6883,(R u2 Z152 2),(R u2 Z152 2)⟩,(R u127 (R u96 Z1608 96) 127),(R u48 Z2462 48),Z4536⟩,⟨⟨Z548,(R Z7301 u77 77),Z548,Z548⟩,Z1857,Z2823,Z5138⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R Z7485 u77 77),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,(R u112 Z2070 112),Z3092,Z5476⟩,⟨⟨(R u83 Z1395 83),(R Z7732 u89 89),(R u83 Z1395 83),(R u83 Z1395 83)⟩,(R u48 Z2260 48),Z3536,(R Z6373 u82 82)⟩⟩,⟨⟨⟨Z267,(R Z6950 u82 82),Z267,Z267⟩,(R u96 Z1652 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4776⟩,⟨⟨(R u74 Z605 74),(R Z7352 u89 89),(R u74 Z605 74),(R u74 Z605 74)⟩,(R u37 Z1930 37),Z2879,Z5184⟩,⟨⟨(R u21 Z1099 21),(R Z7527 u82 82),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2138,Z3165,Z5879⟩,⟨(R u96 Z1451 96),Z2311,Z3708,Z6722⟩⟩,⟨⟨⟨Z329,(R Z7053 u77 77),Z329,Z329⟩,(R (R Z1762 u66 66) u114 114),(R Z2679 u115 115),Z4926⟩,⟨⟨(R u74 Z714 74),(R (R Z7438 u77 77) u89 89),(R u74 Z714 74),(R u74 Z714 74)⟩,(R u37 Z1981 37),(R (R (R Z2971 u50 50) u57 57) u186 186),Z5238⟩,⟨⟨(R Z1173 u19 19),(R Z7556 u82 82),(R Z1173 u19 19),(R Z1173 u19 19)⟩,Z2189,(R u127 Z3251 127),(R Z6110 u77 77)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R u48 Z2352 48),Z3831,(R Z6787 u77 77)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),(R Z7090 u82 82),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,Z1824,Z2774,Z5067⟩,⟨⟨Z777,(R Z7456 u77 77),Z777,Z777⟩,(R Z2027 u101 101),Z3029,Z5287⟩,⟨⟨(R u96 Z1242 96),(R Z7699 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2230,Z3397,(R (R Z6306 u77 77) u89 89)⟩,⟨(R u96 Z1557 96),(R u48 Z2405 48),Z4124,(R Z6830 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6921 u89 89),Z187,Z187⟩,(R u32 Z1631 32),(R u112 Z2472 112),Z4600⟩,⟨⟨(R Z560 u67 67),(R Z7305 u77 77),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1863,(R Z2836 u115 115),Z5142⟩,⟨⟨(R Z1014 u19 19),(R (R Z7512 u82 82) u89 89),(R Z1014 u19 19),(R Z1014 u19 19)⟩,Z2084,(R Z3103 u128 128),Z5712⟩,⟨⟨(R Z1409 u89 89),Z7740,(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2274 112),Z3589,(R Z6389 u82 82)⟩⟩,⟨⟨⟨Z283,(R Z6982 u89 89),Z283,Z283⟩,(R u113 (R u65 Z1695 65) 113),(R (R (R Z2649 u50 50) u51 51) u180 180),Z4782⟩,⟨⟨Z628,(R (R Z7401 u77 77) u82 82),Z628,Z628⟩,Z1963,(R u113 Z2921 113),Z5211⟩,⟨⟨(R u21 Z1105 21),(R Z7533 u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2164,Z3180,Z5951⟩,⟨(R u96 Z1458 96),(R u37 Z2315 37),Z3724,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7071 u77 77) u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,(R (R (R Z1787 u3 3) u33 33) u163 163),Z2734,Z4934⟩,⟨⟨Z735,(R (R Z7442 u77 77) u89 89),Z735,Z735⟩,(R u37 Z1992 37),Z2985,Z5256⟩,⟨⟨(R u83 Z1193 83),(R Z7564 u82 82),(R u83 Z1193 83),(R u83 Z1193 83)⟩,Z2204,(R (R u127 Z3260 127) u128 128),Z6158⟩,⟨(R u32 Z1520 32),(R u48 Z2362 48),Z3861,(R Z6791 u77 77)⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),(R Z7118 u89 89),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,Z1843,(R Z2781 u114 114),Z5071⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7460 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2035 48),(R u127 Z3038 127),Z5292⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z7703 u89 89),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2234,Z3436,(R Z6314 u77 77)⟩,⟨(R u32 Z1573 32),(R u112 Z2428 112),Z4164,(R Z6835 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18451 ok18451)
