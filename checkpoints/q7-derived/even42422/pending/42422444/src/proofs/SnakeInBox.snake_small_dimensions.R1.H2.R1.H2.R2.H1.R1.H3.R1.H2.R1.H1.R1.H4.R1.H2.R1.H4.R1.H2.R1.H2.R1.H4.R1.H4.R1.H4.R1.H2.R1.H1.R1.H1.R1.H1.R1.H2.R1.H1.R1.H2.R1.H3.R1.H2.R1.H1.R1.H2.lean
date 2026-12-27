import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s15539 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 891790796242960398) (lf 286731) (lf 286731)) (lf 8389107741) (lf 1056889) (lf 6346391615862070296604)) (node (node (lf 7674566190327676371080) (lf 1107975676205760534) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8560262142083443769480) (lf 3408193) (lf 1098966829160628236)) (node (node (lf 417827) (lf 1125991174495420454) (lf 417827) (lf 417827)) (lf 16846053531) (lf 756683904920084496) (lf 630578717978099720)) (node (lf 11879702697) (lf 16577880275) (lf 963870381587218467) (lf 1044912086343385100))) (node (node (node (lf 13356032135) (lf 3355623444) (lf 13356032135) (lf 13356032135)) (lf 17114325179) (lf 3449251) (lf 7895963155152276619294)) (node (node (lf 47832447049751) (lf 7748371185964799000602) (lf 47832447049751) (lf 47832447049751)) (lf 1728595) (lf 3293523) (lf 108862456250388)) (node (node (lf 127004935774343) (lf 1108000964973576242) (lf 127004935774343) (lf 127004935774343)) (lf 1810593) (lf 702645109250031640) (lf 1107960283042856968)) (node (lf 64324987412501) (lf 1135043461982617780) (lf 1144050653250650179) (lf 7305649320498383061004))) (node (node (node (lf 1812045835) (lf 945846087204503572) (lf 1812045835) (lf 1812045835)) (lf 1450145) (lf 3277079) (lf 7822230227550390878248)) (node (node (lf 1270046982634954762) (lf 8560235090792355086362) (lf 1270046982634954762) (lf 1270046982634954762)) (lf 1098999269854716114) (lf 3260783) (lf 891801247240732698)) (node (node (lf 6789194545579406164104) (lf 9076897078030818508882) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15503777959) (lf 900805692213452828) (lf 7748380183268449107976)) (node (lf 135252682408119) (lf 136905775456473) (lf 7896026197850478526480) (lf 9002902897670079692812))) (node (node (node (lf 1171471) (lf 1108000964973576212) (lf 1171471) (lf 1171471)) (lf 1035945575462789254) (lf 3260711) (lf 88519813251080)) (node (node (lf 86441664369572614550798350) (lf 1107975676205875236) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8120901657) (lf 3162491) (lf 108862456250418)) (node (lf 12684992653) (lf 1007723) (lf 1080956277062393896) (lf 9076842994153359736840)) (node (lf 16711622809) (lf 2072701) (lf 7379454317788934766616) (lf 78068681195534)))) (node (node (node (node (lf 1204357) (lf 1125977980355887118) (lf 1204357) (lf 1204357)) (lf 16980091067) (lf 2105593) (lf 6641584557038233780252)) (node (node (lf 14161240211) (lf 1107976775717404694) (lf 14161240211) (lf 14161240211)) (lf 1630351) (lf 3162439) (lf 88520215674894)) (node (node (lf 1315079681179164706) (lf 9224263840848648126502) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 6241755165) (lf 810727102260609040) (lf 6051171642093026263048)) (node (lf 11879686289) (lf 68727329169461) (lf 102259682205754) (lf 945832893064855564))) (node (node (node (lf 40133852274697) (lf 135247849242644) (lf 40133852274697) (lf 40133852274697)) (lf 17114325167) (lf 3244301) (lf 7896017198347805163550)) (node (node (lf 1252047979033116695) (lf 7748380193164053757978) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 14430150867) (lf 3375457) (lf 90170758299670)) (node (node (lf 1035927981128999046) (lf 1126027458379579442) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1153042465383121056) (lf 900803493190197272) (lf 7305604282303086018568)) (node (lf 134152768102564) (lf 69826975031351) (lf 6641530507245635469328) (lf 9224110704167666089996))) (node (node (node (lf 24740957888523) (lf 1098969576328445972) (lf 24740957888523) (lf 24740957888523)) (lf 14295834757) (lf 3195163) (lf 9371846801737359360040)) (node (node (lf 12550627475) (lf 9076897047244492931098) (lf 12550627475) (lf 12550627475)) (lf 65426781003799) (lf 3482023) (lf 1125988427864424474)) (node (lf 8560118009301034123400) (lf 66528037642281) (lf 1144000075715338268) (lf 1044909887320375304)) (node (lf 1515577) (lf 9445854497302812229816) (lf 7379400274593406222360) (lf 9224317869750525509644))) (node (node (node (lf 1215988393138315274) (lf 1126027458379579412) (lf 1215988393138315274) (lf 1215988393138315274)) (lf 14027399367) (lf 3391789) (lf 725157614727577612)) (node (node (lf 855771900802187406) (lf 9002902910864219226148) (lf 855771900802187406) (lf 855771900802187406)) (lf 14564384921) (lf 3277179) (lf 945864778902454305)) (node (lf 3154436111) (lf 16913399980) (lf 783720897659125804) (lf 639588114242846732)) (node (lf 11584834534455804051482) (lf 16980599029) (lf 7379508360984463310872) (lf 7748326143371455447054)))) (node (node (node (node (lf 1122437) (lf 9224263827654508593166) (lf 1122437) (lf 1122437)) (lf 16980091037) (lf 3219847) (lf 7822230220953321111580)) (node (node (lf 46732801155093) (lf 135247849472022) (lf 46732801155093) (lf 46732801155093)) (lf 7583965257) (lf 3293511) (lf 88520215904270)) (node (node (lf 98967590576260) (lf 9076897053841562697766) (lf 98967590576260) (lf 98967590576260)) (lf 1810589) (lf 79169938022416) (lf 74770146295816)) (node (lf 11289668611578937106466) (lf 136905641320661) (lf 1144024264971190307) (lf 693631311784656908))) (node (node (node (lf 1188989886728962057) (lf 945840589646282772) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 1564857) (lf 3293455) (lf 9297978755151535980574)) (node (node (lf 118757994471560) (lf 945840589646479386) (lf 118757994471560) (lf 118757994471560)) (lf 1089988771796639890) (lf 3260771) (lf 115459526115350)) (node (node (lf 57727112241189) (lf 9002956972751445442630) (lf 57727112241189) (lf 57727112241189)) (lf 194620672196642) (lf 711654505380560924) (lf 9224065665972369047560)) (node (lf 30239992635415) (lf 136905775308983) (lf 6715326490739862650896) (lf 9224119711366920847372))) (node (node (node (lf 42333143965709) (lf 115454224252948) (lf 42333143965709) (lf 42333143965709)) (lf 1736836) (lf 3178789) (lf 7896107283534492270646)) (node (node (lf 33537050976269) (lf 8560036937906308562980) (lf 33537050976269) (lf 33537050976269)) (lf 1108004270019068102) (lf 3211639) (lf 90168610930724)) (node (lf 1523884) (lf 1621357445551554600) (lf 963857187447529502) (lf 7748524298456525225992)) (node (lf 12416639157) (lf 69827377979451) (lf 6715326495137909162008) (lf 693632409685622798))) (node (node (node (lf 11745222791) (lf 945840589646282774) (lf 11745222791) (lf 11745222791)) (lf 128107668906183) (lf 3195187) (lf 738678858970333196)) (node (node (lf 270361) (lf 9076743930354720194596) (lf 270361) (lf 270361)) (lf 16711885001) (lf 3473789) (lf 1098987171535028294)) (node (lf 11745419407) (lf 201219084468270) (lf 900815587818102830) (lf 7748272099076415275020)) (node (lf 12819325083) (lf 8523833463) (lf 6863008534118911098904) (lf 6125057700878335901710)))) (node (node (node (node (lf 9597689991) (lf 9224317870850037137422) (lf 9597689991) (lf 9597689991)) (lf 8523341855) (lf 3293443) (lf 7896026204447548293148)) (node (node (lf 1243039680132513813) (lf 1126015363751493654) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1712273) (lf 3162451) (lf 1107974028549603342)) (node (node (lf 1324087979945549858) (lf 1098987168514752562) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 8523603999) (lf 1116971880478433296) (lf 1107960283042840584)) (node (lf 1482805) (lf 139104933028053) (lf 1117024657037197379) (lf 9076491715581447454732))) (node (node (node (lf 7379454313395251101828) (lf 1125984577425457172) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1548465) (lf 3293461) (lf 9371909846634584522782)) (node (node (lf 32437673631771) (lf 7748524308352129875994) (lf 32437673631771) (lf 32437673631771)) (lf 14832804051) (lf 3309929) (lf 135250735710230)) (node (node (lf 92919941079177) (lf 9224416980828165046342) (lf 92919941079177) (lf 92919941079177)) (lf 15638257863) (lf 783712101566103580) (lf 7748371176069194350600)) (node (lf 135802102669479) (lf 9372058511608756486326) (lf 7379454313390888255504) (lf 1098955282677383180))) (node (node (node (lf 774704907479523460) (lf 1098987168514752532) (lf 774704907479523460) (lf 774704907479523460)) (lf 179226167271490) (lf 3326245) (lf 88519813021704)) (node (node (lf 990895282853224602) (lf 891802890870865956) (lf 990895282853224602) (lf 990895282853224602)) (lf 135254360342726) (lf 3408249) (lf 891803996489564198)) (node (lf 11879686285) (lf 132506789159081) (lf 819747495654899752) (lf 9224263824355973709832)) (node (lf 12416622745) (lf 139105067229371) (lf 9297870665461944008728) (lf 1107963581577723918))) (node (node (node (lf 9346855575561) (lf 891802890870751254) (lf 9346855575561) (lf 9346855575561)) (lf 14027399305) (lf 3326259) (lf 891801246301208588)) (node (node (lf 1319065) (lf 945847186716246054) (lf 1319065) (lf 1319065)) (lf 2056413) (lf 684626310546522128) (lf 1108000967859552338)) (node (lf 3288703017) (lf 16577896691) (lf 1116988373153112110) (lf 693631310173995020)) (node (lf 1548349) (lf 140754603163838) (lf 9297978751853001097240) (lf 9076536752677232869390))))) (node (node (node (node (node (lf 548875) (lf 945833992576712718) (lf 548875) (lf 548875)) (lf 12685107381) (lf 1056881) (lf 6715326497336932417564)) (node (node (lf 7674638256168252850316) (lf 1125990074983677974) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 182525104881741) (lf 3440961) (lf 1107974028415385612)) (node (node (lf 1351717) (lf 7748524314949199642662) (lf 1351717) (lf 1351717)) (lf 2056347) (lf 756683906732064784) (lf 7305541231908302716936)) (node (lf 11879702673) (lf 16846315731) (lf 1080963973643681827) (lf 1107962482066096140))) (node (node (node (lf 891803995215036551) (lf 108856348950548) (lf 891803995215036551) (lf 891803995215036551)) (lf 12819292335) (lf 3178761) (lf 774706002426953758)) (node (node (lf 1252030385236410391) (lf 8560027925209495666714) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1522263958689046594) (lf 3342675) (lf 115459526115348)) (node (node (lf 819750800968704134) (lf 1126015363751493682) (lf 819750800968704134) (lf 819750800968704134)) (lf 1777873) (lf 783709901133471768) (lf 1125974681820774408)) (node (lf 64324987297813) (lf 69827109511255) (lf 7379382255796850196496) (lf 7748371178268217606156))) (node (node (node (lf 1812062219) (lf 91262820859924) (lf 1812062219) (lf 1812062219)) (lf 9445588753034933305504) (lf 3293463) (lf 7379517376979811090472)) (node (node (lf 1270046982769172490) (lf 9002956948562189631514) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 1761367) (lf 3285391) (lf 945844442769276954)) (node (node (lf 8560118009301034123428) (lf 9224480049914646020200) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1108013067185733798) (lf 85767007789084) (lf 9224119709167897591816)) (node (lf 135252279746726) (lf 136905775456441) (lf 900799095412162576) (lf 9224263826554996965388))) (node (node (node (lf 17043571204107) (lf 1126015363751493652) (lf 17043571204107) (lf 17043571204107)) (lf 1646665) (lf 3309863) (lf 891801246032773128)) (node (node (lf 105014032031887) (lf 1125990074983792676) (lf 105014032031887) (lf 105014032031887)) (lf 14564384981) (lf 3187075) (lf 115459526115378)) (node (lf 1548461) (lf 16980517037) (lf 1116985074618007587) (lf 9224416946743304585224)) (node (lf 9150418326558640242840) (lf 114852675792889672658288700) (lf 7895963151853741735960) (lf 6051225688587089690638)))) (node (node (node (node (lf 1204359) (lf 7748524301755060109326) (lf 1204359) (lf 1204359)) (lf 12685058221) (lf 2105585) (lf 7379454319987958022172)) (node (node (lf 14094123155) (lf 1125991174495322134) (lf 14094123155) (lf 14094123155)) (lf 13960265870) (lf 3211591) (lf 725164211931660302)) (node (node (lf 1315079681447600162) (lf 9002956955159259398182) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 8389369885) (lf 819734300642795536) (lf 7305550239107557474312)) (node (lf 16174686381) (lf 1675407239156768820) (lf 1080973869248479299) (lf 1044912086343401484))) (node (node (node (lf 40134926016521) (lf 137447140933652) (lf 40134926016521) (lf 40134926016521)) (lf 17114325151) (lf 3162383) (lf 6863008537417445982238)) (node (node (lf 13745439023113) (lf 9076545766473557393434) (lf 13745439023113) (lf 13745439023113)) (lf 14295916691) (lf 3514795) (lf 91270269943830)) (node (node (lf 1035927981531652230) (lf 1108019656671526962) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 876611) (lf 963853888912646168) (lf 7748326140072920563720)) (node (lf 134153036538020) (lf 1684415537923154006) (lf 6715317483540607893520) (lf 747674507313201164))) (node (node (node (lf 42333143932939) (lf 1107976775717404692) (lf 42333143932939) (lf 42333143932939)) (lf 1736904) (lf 3244315) (lf 7896026217641687826484)) (node (node (lf 837756402579759250) (lf 747687701452734500) (lf 837756402579759250) (lf 837756402579759250)) (lf 65426780905495) (lf 3277173) (lf 747687708901818404)) (node (lf 8560118009301034107016) (lf 62129453998121) (lf 756691601501478942) (lf 1098953083654127624)) (node (lf 8120639541) (lf 9445854497302006923448) (lf 7895909108658213191704) (lf 9076842996352382992396))) (node (node (node (lf 1215997189231337482) (lf 1126034055449444372) (lf 1215997189231337482) (lf 1215997189231337482)) (lf 14564270279) (lf 3440941) (lf 88520081440780)) (node (node (lf 104464343359630) (lf 9076689887159191650340) (lf 104464343359630) (lf 104464343359630)) (lf 14564368585) (lf 3375485) (lf 945864784204152902)) (node (lf 11879702695) (lf 2064556) (lf 94563100811308) (lf 6051171644292049518604)) (node (lf 11585104751533025091610) (lf 16980599005) (lf 7896017195049270280216) (lf 8559982882616152113166)))) (node (node (node (node (lf 11074117765) (lf 8560235084195285319694) (lf 11074117765) (lf 11074117765)) (lf 4228341791) (lf 3227907) (lf 9150395794262824747036)) (node (node (lf 46732801187861) (lf 945864778902454294) (lf 46732801187861) (lf 46732801187861)) (lf 5436416017) (lf 3342663) (lf 891801246435426318)) (node (node (lf 1368103) (lf 9224480013630762303526) (lf 1368103) (lf 1368103)) (lf 16980353237) (lf 963849490866135056) (lf 891787497707831304)) (node (lf 1378131176279400482) (lf 139104664576213) (lf 1117010363385823267) (lf 7305604284502109274124))) (node (node (node (lf 92918464454789) (lf 1044919782924828692) (lf 92918464454789) (lf 92918464454789)) (lf 1564849) (lf 3178773) (lf 7896044219945569435678)) (node (node (lf 972878685320454280) (lf 1044919782925025306) (lf 972878685320454280) (lf 972878685320454280)) (lf 1744981) (lf 3309923) (lf 127554154201110)) (node (node (lf 57727112241161) (lf 9076743949046417866822) (lf 57727112241161) (lf 57727112241161)) (lf 1990887) (lf 711654507528044572) (lf 6125057697579801018376)) (node (lf 65424633258023) (lf 9372063017957968232630) (lf 711647911062257680) (lf 891789696731332620))) (node (node (node (lf 42334217707533) (lf 127550328553492) (lf 42334217707533) (lf 42334217707533)) (lf 1630279) (lf 3195173) (lf 9371909859828724056118)) (node (node (lf 85837127663781805736280084) (lf 9002758795676143108132) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 118761685926086) (lf 3252619) (lf 891802896977936420)) (node (lf 1523886) (lf 1621361843598065704) (lf 1116979577059827742) (lf 8560181037701221892104)) (node (lf 12416639145) (lf 1702428837122228282) (lf 6862900447727854010392) (lf 738668406630416398))) (node (node (node (lf 11745353871) (lf 1044919782924828694) (lf 11745353871) (lf 11745353871)) (lf 119310502125705) (lf 3227955) (lf 1157515273583230988)) (node (node (lf 270353) (lf 9224317882944665042980) (lf 270353) (lf 270353)) (lf 14564270233) (lf 3506557) (lf 1107994370789785670)) (node (lf 12819226767) (lf 1974385) (lf 95662612439086) (lf 8559928838321111941132)) (node (lf 16845889723) (lf 8523800671) (lf 7379517368183718068248) (lf 738668407570071566)))) (node (node (node (node (lf 11208302727) (lf 9076842997451894620174) (lf 11208302727) (lf 11208302727)) (lf 12819325111) (lf 3318163) (lf 900805692481929244)) (node (node (lf 30238650343447) (lf 6125057707475405668378) (lf 30238650343447) (lf 30238650343447)) (lf 16174948553) (lf 3195219) (lf 10804707348)) (node (node (lf 1324087980348203042) (lf 1126008766681628722) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 106390194915959185433296928) (lf 1116971880478695440) (lf 1125974681820758024)) (node (lf 33538661834789) (lf 1135043461982863572) (lf 1144046255204073507) (lf 9224065668171392303116))) (node (node (node (lf 7379454317793767399558) (lf 747687700647411732) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1548449) (lf 3326229) (lf 7379472340983537303592)) (node (node (lf 32437673615371) (lf 8560181047596826542106) (lf 32437673615371) (lf 32437673615371)) (lf 16443416787) (lf 3162479) (lf 137449758998550)) (node (node (lf 101716168335497) (lf 9003056058540317540434) (lf 101716168335497) (lf 101716168335497)) (lf 15638257831) (lf 810733699330375708) (lf 9076536749378697986056)) (node (lf 135802505322663) (lf 2039929) (lf 7379508356586416799760) (lf 1107962482066341900))) (node (node (node (lf 85771571798148) (lf 1126008766681628692) (lf 85771571798148) (lf 85771571798148)) (lf 14430052551) (lf 3162407) (lf 725164211529007112)) (node (node (lf 990895282853224588) (lf 945846087204618276) (lf 990895282853224588) (lf 990895282853224588)) (lf 1777753) (lf 3424633) (lf 945847192018108454)) (node (lf 1450157) (lf 1117024664621465800) (lf 837761893560287267) (lf 8560235080896750436360)) (node (lf 16711622837) (lf 16980598971) (lf 9371657641756916432920) (lf 1125977980355641358))) (node (node (node (lf 26939175854089) (lf 945846087204503574) (lf 26939175854089) (lf 26939175854089)) (lf 15638143177) (lf 3391803) (lf 945844441829752844)) (node (node (lf 1319057) (lf 1044926379994791974) (lf 1319057) (lf 1319057)) (lf 1810587) (lf 684626312694005776) (lf 1126015366369067090)) (node (lf 7583703081) (lf 16846332147) (lf 1144009971319988270) (lf 738667307118788620)) (node (lf 4094124085) (lf 140754603131070) (lf 9371765728147973521432) (lf 9224110705267177717774))))) (node (node (node (node (node (lf 141841429446666) (lf 1044913185855258638) (lf 141841429446666) (lf 141841429446666)) (lf 12685107373) (lf 2105599) (lf 711654508132024348)) (node (node (lf 7674638256168252850312) (lf 891803990382395414) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1712327) (lf 3522881) (lf 1125988426924900364)) (node (node (lf 10773132750418941878306) (lf 9002902911963730853926) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 137453719142554) (lf 774698305241579536) (lf 7748263089678137262088)) (node (lf 16174686383) (lf 2007157) (lf 1116992771199516707) (lf 693631310174011404))) (node (node (node (lf 1122313) (lf 115454224023572) (lf 1122313) (lf 1122313)) (lf 17114325175) (lf 3211529) (lf 6715425577628246376478)) (node (node (lf 1252047977422454807) (lf 9076536759274302636058) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 185823102918722) (lf 3473751) (lf 135250735710228)) (node (node (lf 1035927981531660455) (lf 1099005860212703282) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1777825) (lf 783709902542848024) (lf 6051225685288554807304)) (node (lf 103366442524836) (lf 69827109511223) (lf 7895891089861657165840) (lf 8560027917512914272268))) (node (node (node (lf 15944059559947) (lf 891803990382395412) (lf 15944059559947) (lf 15944059559947)) (lf 581699) (lf 3326231) (lf 7896026211044618059816)) (node (node (lf 12550643867) (lf 9076743924857162055706) (lf 12550643867) (lf 12550643867)) (lf 65426781003847) (lf 3309935) (lf 1044923634571608090)) (node (lf 8560081976655523119240) (lf 1908841) (lf 963856087936163868) (lf 891787497708077064)) (node (lf 1107989974287311014) (lf 136905775325369) (lf 5829873772398985314328) (lf 8560235083095773691916))) (node (node (node (lf 25840603766799) (lf 1099005860212703252) (lf 25840603766799) (lf 25840603766799)) (lf 57729259986953) (lf 3326247) (lf 945844441561317384)) (node (node (lf 87971601793166) (lf 7748524313849688014884) (lf 87971601793166) (lf 87971601793166)) (lf 14564384969) (lf 3219847) (lf 127554154201138)) (node (lf 1417357) (lf 2064624) (lf 1116985074618228776) (lf 9224470989938833129480)) (node (lf 1531963) (lf 14020102025499227422780) (lf 6715425574329711493144) (lf 693632411296284686)))) (node (node (node (node (lf 9798992004) (lf 8560181040999756775438) (lf 9798992004) (lf 9798992004)) (lf 12684992669) (lf 3162371) (lf 756690504405811228)) (node (node (lf 29139004497941) (lf 108856349179926) (lf 29139004497941) (lf 29139004497941)) (lf 7583965261) (lf 3227975) (lf 738678859104550926)) (node (node (lf 94569275629700) (lf 9076743931454231822374) (lf 94569275629700) (lf 94569275629700)) (lf 1810645) (lf 837748700024881168) (lf 7748272096877392019464)) (node (lf 16174686377) (lf 1675405039931916340) (lf 1117002666804314147) (lf 1107962482066112524))) (node (node (node (lf 1188972293469110281) (lf 84665750994964) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 96718788214909369626001440) (lf 3211535) (lf 7379517371482252951582)) (node (node (lf 84628054252200188107210772) (lf 9224119719063502241818) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16309215443) (lf 3162467) (lf 10804936726)) (node (node (lf 1384489) (lf 1126035154961088562) (lf 1384489) (lf 1384489)) (lf 876579) (lf 1116976278524944408) (lf 8559982879317617229832)) (node (lf 1499191) (lf 1684412239320891446) (lf 7379400270195359711248) (lf 7748380185467472363532))) (node (node (node (lf 42334217674763) (lf 1125991174495322132) (lf 42334217674763) (lf 42334217674763)) (lf 1638532) (lf 3490077) (lf 7822257255745224917044)) (node (node (lf 1286173) (lf 7305658340891777351716) (lf 1286173) (lf 1286173)) (lf 103366625961301253300994070) (lf 3309941) (lf 90163309215777)) (node (lf 12550791341) (lf 66527500509225) (lf 783713201077731358) (lf 1107960283043086344)) (node (lf 3825541145) (lf 9445854496202495295672) (lf 6198817661073102192664) (lf 9224416948942327840780))) (node (node (node (lf 1215997190170861578) (lf 738675003700232214) (lf 1215997190170861578) (lf 1215997190170861578)) (lf 15638012103) (lf 3457325) (lf 88520081457164)) (node (node (lf 270367) (lf 9224263839749136498724) (lf 270367) (lf 270367)) (lf 16711885013) (lf 3391869) (lf 945864782056669254)) (node (lf 11879702671) (lf 8523751471) (lf 810743593928343587) (lf 639588116256112652)) (node (lf 12685107355) (lf 16980549853) (lf 9150395792063801491480) (lf 9076491716680959082510)))) (node (node (node (node (lf 1155205) (lf 9002956941965119864846) (lf 1155205) (lf 1155205)) (lf 8523341883) (lf 3260675) (lf 9297969746852769595420)) (node (node (lf 1243022086335823893) (lf 1126008766681628694) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1712329) (lf 3457353) (lf 945844441963970574)) (node (node (lf 10846928735012546469922) (lf 945864778902454322) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 16980353181) (lf 963849490866397200) (lf 945830694041583624)) (node (lf 1378133375302656034) (lf 139104664576181) (lf 1144031961552699427) (lf 7748326142271943819276))) (node (node (node (lf 6198790635083801870468) (lf 1098962979258581012) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1564833) (lf 3195157) (lf 7896107270340352737310)) (node (node (lf 1269787) (lf 1098962979258777626) (lf 1269787) (lf 1269787)) (lf 64327135158293) (lf 3342691) (lf 141302814277654)) (node (node (lf 57727112224777) (lf 9224317901636362715206) (lf 57727112224777) (lf 57727112224777)) (lf 1982694) (lf 756690503801831452) (lf 738665109035188232)) (node (lf 65424633258007) (lf 9150697582724241866934) (lf 7895918111459421437968) (lf 945832893065084940))) (node (node (node (lf 42334217805837) (lf 945864778902454292) (lf 42334217805837) (lf 42334217805837)) (lf 179225227747394) (lf 3260709) (lf 725156514947497992)) (node (node (lf 846764701413228684) (lf 9076545771971115532324) (lf 846764701413228684) (lf 846764701413228684)) (lf 135254427492562) (lf 3277175) (lf 1044925284308811812)) (node (lf 1417261) (lf 132506789404841) (lf 1144001175226703902) (lf 9002902895471056437256)) (node (lf 16711622839) (lf 1702429936633856058) (lf 7379409281792660979736) (lf 891790796242714638))) (node (node (node (lf 783713206245908614) (lf 747687700647411734) (lf 783713206245908614) (lf 783713206245908614)) (lf 128106595147913) (lf 3277107) (lf 747686058225090572)) (node (node (lf 1319071) (lf 9224480012531250675748) (lf 1319071) (lf 1319071)) (lf 16711884953) (lf 3359103) (lf 1126008769299300422)) (node (lf 105015105872015) (lf 16175145137) (lf 963865983540813870) (lf 9076437672385918910476)) (node (lf 16845856923) (lf 115457138711704186634616894) (lf 7896026202248525037592) (lf 7305649321597894688782)))) (node (node (node (node (lf 13355786375) (lf 9224480000436622770190) (lf 13355786375) (lf 13355786375)) (lf 12819325103) (lf 3326211) (lf 6715371534432717832222)) (node (node (lf 47830836387863) (lf 738675004639838234) (lf 47830836387863) (lf 47830836387863)) (lf 14027399313) (lf 3227987) (lf 91270269943828)) (node (node (lf 100617059377319) (lf 1044950569250865202) (lf 100617059377319) (lf 100617059377319)) (lf 1810649) (lf 1143993478645309456) (lf 738665108095549448)) (node (lf 29140480991253) (lf 1117027414004367540) (lf 1144046255204073539) (lf 6125057699778824273932))) (node (node (node (lf 7379454317793767399556) (lf 90163309215764) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1515697) (lf 3211543) (lf 7379481348182792060968)) (node (node (lf 10404224882845128286218) (lf 9002902905366661087258) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 16443449557) (lf 3211631) (lf 747686059164614682)) (node (node (lf 128105521160359) (lf 9076843034835289964626) (lf 128105521160359) (lf 128105521160359)) (lf 16577781959) (lf 819740898585133084) (lf 9224110701968642834440)) (node (lf 104465954168998) (lf 66528440393833) (lf 7379517363785671557136) (lf 7748524300655548481548))) (node (node (node (lf 94567664820356) (lf 1044950569250865172) (lf 94567664820356) (lf 94567664820356)) (lf 15503794375) (lf 3211559) (lf 738678858701897736)) (node (node (lf 1302559) (lf 1044925280483164196) (lf 1302559) (lf 1302559)) (lf 5973401685) (lf 3449251) (lf 1044926383820439590)) (node (lf 11611185293) (lf 1117020816129196200) (lf 900812289283219496) (lf 9076743914961557405704)) (node (lf 12416524441) (lf 16846315707) (lf 6641584554839210524696) (lf 693632409685639182))) (node (node (node (lf 79724190736521) (lf 1044925280483049494) (lf 79724190736521) (lf 79724190736521)) (lf 14564270217) (lf 3506491) (lf 1157540562351046668)) (node (node (lf 303139) (lf 1098969576328544294) (lf 303139) (lf 303139)) (lf 2056403) (lf 702640711203520528) (lf 5239505895649074839560)) (node (lf 7583703057) (lf 16443662547) (lf 954862082686738484) (lf 891789696731086860)) (node (lf 4094074909) (lf 1056895) (lf 7896107267041817853976) (lf 747675606824828942))))) (node (node (node (node (node (lf 1106053) (lf 1107963581577969678) (lf 1106053) (lf 1106053)) (lf 12685107357) (lf 2105597) (lf 7895918118056491204636)) (node (node (lf 7674638256168252833928) (lf 945847186716147734) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1712271) (lf 3547567) (lf 88520215658510)) (node (node (lf 1315075283132653602) (lf 9076689888258703278118) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 6241820749) (lf 783705504496336912) (lf 9224002615577585745928)) (node (lf 11879686313) (lf 68727597867093) (lf 1144014369366392867) (lf 738667307118805004))) (node (node (node (lf 22541666230281) (lf 127550328324116) (lf 22541666230281) (lf 22541666230281)) (lf 12819226783) (lf 3178765) (lf 7822230222052832739358)) (node (node (lf 1252047979033067543) (lf 747682203894595610) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 185823237136450) (lf 3318163) (lf 88521021014038)) (node (node (lf 1035923583082487942) (lf 1108013059601662002) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1712289) (lf 810731500307120152) (lf 693629112761401352)) (node (lf 134153036562613) (lf 66528440148023) (lf 5829873768000938803216) (lf 9076536751577721241612))) (node (node (node (lf 42332338626571) (lf 945847186716147732) (lf 42332338626571) (lf 42332338626571)) (lf 680003) (lf 3490073) (lf 8855337967672552390696)) (node (node (lf 12550660251) (lf 9003056027753991962650) (lf 12550660251) (lf 12550660251)) (lf 47834326425623) (lf 3342703) (lf 1107974029354909722)) (node (lf 8560118005452542083208) (lf 66528037642313) (lf 1080949679992627228) (lf 945830694041829384)) (node (lf 135252682399910) (lf 9445854497302812360920) (lf 6715317487938654404632) (lf 9076743917160580661260))) (node (node (node (lf 9961448981879765196810) (lf 1108013059601661972) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 12101532535098593321030) (lf 3424553) (lf 1044923633363648520)) (node (node (lf 104464343359642) (lf 8560181053094384680996) (lf 104464343359642) (lf 104464343359642)) (lf 16711885015) (lf 3244411) (lf 135250735710258)) (node (lf 1433647) (lf 1966252) (lf 1144006672785104936) (lf 9224479997138087886856)) (node (lf 67623924949019) (lf 14020102025498824769596) (lf 6862999526919656341528) (lf 7305604285601620901902)))) (node (node (node (node (lf 11074084997) (lf 9002902898769591320590) (lf 11074084997) (lf 11074084997)) (lf 16980091053) (lf 3195139) (lf 6862999529118679597084)) (node (node (lf 46731190542357) (lf 115454224252950) (lf 46731190542357) (lf 46731190542357)) (lf 5436448785) (lf 3260743) (lf 747686058359308302)) (node (node (lf 98967322140804) (lf 9224317884044176670758) (lf 98967322140804) (lf 98967322140804)) (lf 2072797) (lf 900799095143686160) (lf 74768267247624)) (node (lf 16174686353) (lf 1675407238955171892) (lf 1117002666804314179) (lf 6051225687487578062860))) (node (node (node (lf 1188989886728896521) (lf 891797393312530452) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 1564861) (lf 3244303) (lf 7896026205547059920926)) (node (node (lf 101165808427144) (lf 891797393312727066) (lf 101165808427144) (lf 101165808427144)) (lf 16309182611) (lf 3195235) (lf 108862456250390)) (node (node (lf 22542605918217) (lf 8560235114981610897478) (lf 22542605918217) (lf 22542605918217)) (lf 548899) (lf 1143997876691820568) (lf 9076491713382424199176)) (node (lf 65425170161715) (lf 1684415537855774774) (lf 6346391609265000529936) (lf 9076545758776975998988))) (node (node (node (lf 24740957921293) (lf 108856349179924) (lf 24740957921293) (lf 24740957921293)) (lf 14228717700) (lf 3490079) (lf 9298113875234985246772)) (node (node (lf 15944730714125) (lf 7748380198661611896868) (lf 15944730714125) (lf 15944730714125)) (lf 135804250415303) (lf 3342709) (lf 90170758414372)) (node (lf 1425580) (lf 1621361844068098120) (lf 819741997224189982) (lf 1125974681821003784)) (node (lf 8120639513) (lf 2056315) (lf 6641539518842936737816) (lf 78066802130958))) (node (node (node (lf 11745239183) (lf 84665750994966) (lf 11745239183) (lf 11745239183)) (lf 13490512009) (lf 3162419) (lf 725164211797442572)) (node (node (lf 270365) (lf 8560235096289913225252) (lf 270365) (lf 270365)) (lf 14564368537) (lf 3416479) (lf 1044943976006484038)) (node (lf 12819226791) (lf 201218144944174) (lf 810743594935025710) (lf 7305550241306580729868)) (node (lf 16845873339) (lf 9445872513900345000124) (lf 9297969744653746339864) (lf 9224065669270903930894)))) (node (node (node (node (lf 1351813) (lf 9076743918260092289038) (lf 1351813) (lf 1351813)) (lf 8523341879) (lf 3285391) (lf 9371756723147742019612)) (node (node (lf 1243039680132481045) (lf 1044950569250865174) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 1974481) (lf 3539277) (lf 1098966829294845966)) (node (node (lf 1324083581899038754) (lf 1044943972181000242) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 8523604055) (lf 1080943082922860560) (lf 1098953083653881864)) (node (lf 1378133375436873762) (lf 134706483601589) (lf 1117024657037197347) (lf 8559982881516640485388))) (node (node (node (lf 7379382255801213173892) (lf 1107970178647539732) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1548473) (lf 3277077) (lf 9298122870339612098590)) (node (node (lf 17044376608779) (lf 1107970178647736346) (lf 17044376608779) (lf 17044376608779)) (lf 14564368595) (lf 3178857) (lf 134151224066070)) (node (node (lf 89462576903014139050622984) (lf 9003056051943247773766) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 16577798375) (lf 774704902311346204) (lf 7305649318299359805448)) (node (lf 65424633159703) (lf 9372063017957162926262) (lf 6715371526736136437776) (lf 1044912086343630860))) (node (node (node (lf 9887652997286160605194) (lf 1044943972181000212) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 1468220762355195970) (lf 3309861) (lf 88519813005320)) (node (node (lf 990879889489084556) (lf 9224119724561060380708) (lf 990879889489084556) (lf 990879889489084556)) (lf 135254427492550) (lf 3309943) (lf 91270270042150)) (node (lf 1351112876781576204) (lf 136905372803273) (lf 783718698635870248) (lf 9076689871766028861448)) (node (lf 12416622761) (lf 17114833147) (lf 711652309108768792) (lf 945833992576466958))) (node (node (node (lf 1187857) (lf 90163309215766) (lf 1187857) (lf 1187857)) (lf 15638077641) (lf 3309875) (lf 88520081686540)) (node (node (lf 1319069) (lf 891803990382493734) (lf 1319069) (lf 1319069)) (lf 1810643) (lf 3383707) (lf 1044950573076250706)) (node (lf 855780697969049742) (lf 1153054011328954544) (lf 1080959575597277230) (lf 9224011624975863758860)) (node (lf 1126004373065261210) (lf 1153061709118619838) (lf 9150404799263056248856) (lf 7748371179367729233934)))) (node (node (node (node (lf 11208351879) (lf 90162369576980) (lf 11208351879) (lf 11208351879)) (lf 12819325087) (lf 3350935) (lf 7379454321087469649950)) (node (node (lf 47832447000599) (lf 7305649328194964455450) (lf 47832447000599) (lf 47832447000599)) (lf 16174948497) (lf 3277139) (lf 10804936724)) (node (node (lf 127005875314855) (lf 1098993765584617522) (lf 127005875314855) (lf 127005875314855)) (lf 1810641) (lf 1143993478645571600) (lf 945830694041600008)) (node (lf 64324987412517) (lf 1135041812513849524) (lf 1144050653250650147) (lf 738667308058443788))) (node (node (node (lf 1006739467) (lf 891802890870751252) (lf 1006739467) (lf 1006739467)) (lf 1515681) (lf 3227927) (lf 7379508369780556333096)) (node (node (lf 1270031589472165898) (lf 9076689881661633511450) (lf 1270031589472165898) (lf 1270031589472165898)) (lf 16443482325) (lf 3244399) (lf 88521021210650)) (node (node (lf 128104447402121) (lf 9224416987425234813010) (lf 128104447402121) (lf 128104447402121)) (lf 16577781927) (lf 837755297094647836) (lf 747672308289945608)) (node (lf 1107989974287311014) (lf 113643749955258445950812216) (lf 819734302119346192) (lf 8560181039900245147660))) (node (node (node (lf 94568470151309) (lf 1098993765584617492) (lf 94568470151309) (lf 94568470151309)) (lf 13490512007) (lf 3227943) (lf 747686057956655112)) (node (node (lf 17044242358287) (lf 1098968476816916516) (lf 17044242358287) (lf 17044242358287)) (lf 8120901719) (lf 3506553) (lf 1107976778603741222)) (node (lf 1417381) (lf 1117024664621220008) (lf 92364077555752) (lf 9224317867551502254088)) (node (lf 16711622825) (lf 1144052860663513274) (lf 6715371531134182948888) (lf 738668406630432782))) (node (node (node (lf 6493974569610265067656) (lf 1098968476816801814) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15638012041) (lf 3350935) (lf 1044923633632083980)) (node (node (lf 319523) (lf 1107976775717503014) (lf 319523) (lf 319523)) (lf 1728667) (lf 711647908310794256) (lf 6051162634893771505672)) (node (lf 11879702701) (lf 16846348531) (lf 900819985864507427) (lf 945832893064839180)) (node (lf 8389107757) (lf 1056893) (lf 9371909843336049639448) (lf 7748380186566983991310))))))
set_option maxRecDepth 524288 in
private def p15539 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x45a4f7c61d0c8a02742ef464984c6127a208c41100d5191e01081288c67059c0a7445d81fe11744b7462b80360032061c0430185174e319862b013e174a31ec6470c920db431e49ed804209824f5c3f1075500e600e803893d304c408b49e7834604124b8c971032927964bf811693c705a408b49a385fa268a4f0c0430831277e0b2814e87eb0fd44a249dd836225724b8c9710549276e08389d988a6251c08c49d786f20b024eac01b024d0f2e0ea83ca81d3054c03980e893a7005c12649d1804204aa074c22701d11ad616482a68d671ad4359824281670ba405949cf835a04a24e6c1b5032d272e0ef84089393082c0bf82428cfb19f433d8242822b06cc08a49c784ca127a4e2c2c50211137613f84dc838f0f7c11283fa8387071c11881c2938707944b349c182ce25124dfc133023126f64b084e292c70aec158800904a1257e131824a8ce70ad415144ef85660a92272c02109b1138e097810689bb004412744d98672136223ec1b71289113e227847c89b309b4130447b88f61202269c1e50195132e13182b3049d130e1328108896f04b409444b3814e11044c244ab883212a623b8192862b074c0e04211862a084406d44a7826a041a243c4a108ad120e0ce841e88ff067c20fc19312c6042a202c01704a11006137801d006d0fd6123841e84570ffc26c40ef880a08aa069c0ef01a500e6008803884030ffc10043bf87fa0fd212bc401077d041e07e81068213091412b410581fa0422078c0fd020902b607880ac87c70ffc1f1444f8956113a002c47f000911e623f8478888b11fc222443b88fe10ea221c4a7088510e6253843888f713bc23d44678986132a21bc4c3086d10a62698428884b1394212441d89c612da198c4b30661001620e8004854f091c15340e181da0382205c10112bd06560808194823303fc08c411581fe045208bc0ff022d096612282588813102433943e581f60f92203c01500b5016607e84a88027004c02c408781f6021a040c0fb010101fe07d807e810b03ec042408381f6020a06bc0f701ad035607b80d481d703d407540e781ea039a1bbc40b06ed02c607c80b0879b10241e643fb880a0fea1e5c40907950f2620483c8878f10241e340e581ea0392074c0f501d10fe620283f887ef10141fb43ef880e0fba116c22d090613742334485845a121c242403d82d200f21c1c383066926761b0899c855f0abc19a49bb9292114a4dcc1e502aa05424dbc10112e526d60088280936705940a84033829600cc03a49b182e2007c09549af83ea054a4d6c177029d26ae4a4847084ab253c12a4431894e10c2228c0fd08a126a61658258807b010c01e49838036260a1d6c24504b20eb424784d589861352085c0fd021513a626184e8832f04040cb449f848a0952228c10b0662127c22849a7848a09641b7848d097f134c25f495d820225724d2c48d06c20fc426984bf06e1268e17f81f69343059c08d499f848a25424cec3f106e112f627284bc896b12d4198494b8032260a257c015049910be07f84ae8827098c198894b04a900f606f806d000a104c217403b807a001c01d499b87260cd21f2c1890105036e07b80da840308041f2422b84560fec1fc899986fe1132264c0110991265e1728295065126560cf81a3109d264e0b8815289e70de4226c33706690f9e008826f0499034e185820107ce034c27984ab0899262e1bc833489bf0d0419a403984de00e226cc20106160f8c26c83be888f137c255844689ef007c00644d189ca1342264c27f049912b62568330892b132424a44ed8596194a26cc4d909de13b224fc4e3095910561538005093e130c20a442389c6108a254c1a30215036607b80d886370c6c1fa898b095113d607b8311065113ae27a84f709d526461bd8334931f0bac160498d852a136c19484f185d6094226dc30d04a11206240822c876f05040a5833b02550ece1d98333076d108621084da88d313bc234446d88da1324278498b89ee13d221ec4e5087919ce17883ca8897134c22546718ce619c4121498986fe0cd2057c0f9015d261e07a80f90b9902ce07c80b288bf117c273c4d3085d127624e815d89a6139a02cc15d00b112be22e8116892312bc198444189861102232c4a70921107e23282a7083e128a4bfc96108b5112620f8464885b091c4bf40c381be030c036844908231394216411b81fe104408d44758922129c231441788ea105c4c2c4150009260e008800c9303091c162897f84b20a9c245c48b09ca126a206c40d0009259e07f896688b3107c22c497d8816101c1b2497b802a0942152c247054925560028955021510ce27184328183010406780c092f3057c086496f81fe25ba250c4a7094112c619882a5096225de261849e92eb05dc0a9445d8662117427284ae92e7091c153819712e31284253847692df05a408d495d866225740cb496d802a0032208c45d082211c40cb496b819e02624b4c94708e1259e0d9819692cb12c4198496388de2586271845092bf067c0ca442789c6109a4aec4b112b7130c23a441389a6104a4acc4130009255e08d894d929a117220dc3310966106620d84190009255622884e30819254e00c800c92a309644a7c48b129b1044207c40f0009252e257894989ca122a4a3c4e508b9251607f811a832304040c841938202064a151c2470545) (q (ReplayFast.packedGroup 6 0x19609481df13220f2200dc0c3020203f407f88cb0036049404888e1141204e40a98a0b00ca08840f98a0f0aa9006e07e810101fe232c4708091023e006c39a8877003e1fcc06181d511b202c412c848f088212342738a09000204840328069014a009c2a54065820203f4062814f02a603fc46588e10122047c43b801f0fe6030c0ea88d90162096424684bf0272037c44e89af03e2238c1fb81ab07e226740c480650a39047e07e810101fe232c06181d511b202c412c848d02ba04e4196812302a6282c0f281f311c60fc41ea409181fa040447080ff1196030c0ea88d9012202c608080fd059621da048c0fd020203fc46580c303aa236412c848f12ee02c446d8091054502c607e810101fe232c06181d511b2238412c817d0676076439a83330162047c005801f05620b5c191828a83b3006c09d81228163040407e887711ba238401282bb056e237c1e3883d01620ef4055852c82fb122421180fd020203fc46580c303aa23640958125003604b409e887702fa1cd20eac34113a1024607e810111c2030c07f88cb065e0acc08f8021003621dc46c8735135212242118091024a04b409e817d91ba20f41328159815600c2048c0fd020203fc46588e10566047c01088d9065e21dc4d4848f09aa122420e801b0e6a0cec46e826502b20eec0f081db07560d3c1b6883d0ada0244291415981fa040407f88cb06762374199887711c205641de88df073a076441e80ab05b214aa0acc2d90b25047e061810101fa03fc4658123025604b409e81df03ae04ec199834111ba0e7439a88d911be099412c83bd13f60d4a061ca09020203f407f88cb027206b4061801f02e228040ac88db02fa0ccc19d8341067e047c46e88d911c207440ea82c504b20eb424783bd12ee237c15182b3073905f60be810101fa030c07f88cb003e05c409c812703a6282a0bec10101fa03fc465817d0185056607e8101027203fc46580c302e2284409c810101fa03fc46580c302e2007c0ac81bb067e06e4280415981fa040446c813901fe232c0618a0902e2007c50088e102b2047c0938a0b02fb086c4c9411f823e053c06286cf031206aa0acc10101fa03fc46580c302e2007c0d681d303a20754093887706660cec16588dd075a0ef446f82bb073904de19d8990818703f408080c310ed03160a98205029d030e09b80fd0202031446c87f3141203fc465813902fa154416588e103760cfc0dc80c3035605ac0a78a0b031205644ea84ff0f3e01e439a40c3941203f408088d90aa20b1c46d87f303f2227410c81e5040a18cc06142199412040407e815102c208343cf8531019e20f20fcca09011207d60f681e9019505f607e8101018a23643f980df02fa22720f4c20d02a105f608080fd05fe27fc46d413781fa040406288d90fe606b407f88cb0272000419682c304b2123424784e7097e11044d1816702d605bc08e806d00d6269c1b8817d0432285444e8a19014e04dc0f681f50356238c0dc8328826f03f4080889d01fe232c09c8137035606e447083f1039b0c0c471413781fa040436886cd03f208dc0e083b1026e156c2b181e9039e11ea09bc0fd01fe009c0e6822d026d286607e810110ed2856000810101fa1fcc06288d90586096424684e71346059c50a49a381fa040406288d905860964247897702a6053c10d8205054e268c46d45019416049a21fc28b06460bf416840c5820203f43f981ad01fe232c09c80c50586140444e8a1102ce21dc00080df015201b4273843e8a030b0c08080fd0a020a9c50bc2ff11b5284e1f883ae8a03126c25e810101fa0c0c47180ff119604e4508816705f60a144ce8243059e2382194c3f111c10c760b180d983de0542062c10101fa03fc46580210682098414a81391422059c0b5811d018a0ca412182fb113a09bc08080fd0fe6282439a8085080e1e7c03c8a1309fd031607e810101fe232c010834104c20a543f98001063a0bc4138827311ba1cd404280c5098a10c4035807900be1e7a062c10101fa0cb41b7805f0f3e01e428083490a31017e0b289b300be081c06280d8942b01b4509c0df10ed28461a08021024e074c0a9821b1417282c0a94a0f87e2238a504ca0f020203f450480ff1196054c0b780ea941f087c50480ea941b119424f4a0b829e061e0c382050355282608080fd01fe232c32089928d9f048c27cc21b02a504e608080ff01ee03d407d86d70d9e004c09c86770cc213e403c8691140f007c50044f9820203fc36b86cf0272198434f80fb01f213e405586ac827303ec07c801b02711a7635e80cf0d3904e60078138940b02ac3354139827200d2501c0fb01ea28060b8807493ff0b1c21649fd8012032a4dec12f022e26f422d45cd81ea03e44a4894704b2046404f80a10b991b3e08080fd0d9d061614b818506ed27ee23284b8939302a412c84450925190610f80c701cd182604382f58306053a0c7c18f010d0ba617a82e9076517762ee8641011e18224cbc27b06b908760a7821d02a125f64be89c8931b25f44cb44f592fa2632194c97d09e9090e4be8328835725f412141a9835608dc0d449f986ee0614327c15b029d18560f281528bdf193c2f7808f0c2927de01f841893eb0e3c15284a10999181e24382a4863705540a743198632086418d45cb8c0e026c2e549f38c0602742e349f18266) (ReplayFast.packedGroup 6 0xfc0b4811b036219b2188c311007e010c33743118cd2010434542e7848208d436c82890d1e05dc01f89df0ce90b664a281970443059c30a4063807e0882023c04700c50a7607a80f90ca618e404d85fe84431a4434c82a1064a08fc07d80f7046a0b5434481c1059206d41104237858a0b1c35c417d81f603d407b80f902f9089633c803f0d25087616381b1136d081633b803f0d2105f62e5804502f901c61128071066e078411f823b048208d410280690cf908161028289046e000400180410432087436183030df60d84209832506420b04125421d844a01c419b8068840b0814020803f043908160f0866900860812038c23703c208fc07d80f50642090407c8071040a00fc10e8a07053a006401a8143001e254c01b82510556263a14ec07103c2081401f821d05120864192832705020a7211bc22503c20c9419384f300e2081401f821d051208dc1408219053b011c14e82ff0d8a099432d421984321baa023c0fb01ee011c2e180450c350a7633282650ded08de07d80f5044a13cc03881e1040a00fc10e8a07051208fc12080f9003200d403a812d0286059c0078953006e098c12882ab0dd61b6c08b822d88ea127a038c1e1047e03ec07a823b064e090411a80f900860104334867d0512281c17e86790cea0fe41bb807100ea059c1168035025a050c08b800f08c600dc2328648806b03ec07c8011006908b602086750cf219fc192823f01ea03dc19382410caa0524140813304ca182c05b861e80e319d433c867f064a08fc1938241003201c432a8149050204cc132863c844b078411f80fb01ea08ec1208235044a010c02086690cfa0a2450382fd0d0a0fdc33a86790d060c9411f823507e219b40e282d7036e13b2112c1e101f603d4102803f043a0a24503822d05fe1af436086c7064a08fc07d80f7046a071416b86a7036e0892116c6eb0dc61be411f82350db606fc0d986f9064a03ec07b825305a21ac4112c2cb044317040228618843b1a5417f868a84330bfc3604205847e08ec12082350cfa0bfc33741f98cb204bc35441ef92ce1ae20f0c0fb0642017a0ecc417032d075607a80f90c3e026c2f0413981f603e432185f3004e16f2031c0f701f2004400a866b0caa018c09c85c880c7004400a865500c604b40ea40638022005432a866b00c604e6055866c80c7004400a8655002e001c09c823f01f603d412080f90a52168c2f085d5028200c4212840f00c6280433441d5802a005c0ea81d90cd608d4120823f047619c407c81a50cee06742f441d98cd608fc07d823b011a009c0d285ba83ab19ac11f823b01f2178404681a50c7d011e07d80f7008e012c2d6411f8532047a0e6c1d703a204a206dc31101b505f62da809b0b4905860e7825682bb0bac1718260827f0a5c1bb413b867e2622092c29d0109048e14b89f88187030c1fc4121866e27e208fc18300de020a00dc01b02720292061c2290442054a059c22309f102c611283f6814b005c048c25113a60bac1868295048501fe0af836a80ef08740bb406d884e10aa032c29b06ed00961018150803703f408080ff1196006c19f80c300ca04a40128735027e04ac0b5813902de04ec0d5816302a208240c28368804b03f408080ff1196030c00d833f13621fcc032812b02ce04a4096802500da01e43cf807702ca005402e406d800201ac017842308550096012810101fa03fc465801b067e030c0328129025a04ac0b5816713621fcc504800104c6093400a879f00fe01e427f850b00d610ac21180b30059019608080fd01fe232c00d833f00422364032842d11b601a61c0833480cb0194061810101fa03fc465801b067e049401088d910ee04e416182c711b60e041dc83b503be054c1108a0a80cb03f408080ff1196008446c887700360cfc061816f00ca0b0c16388db07020ee417e83f880cb03f408080ff1196059c01088d910ee030c00d833f13621fcc0008259091a139c03680df113a03f4080842d142d006e08080fd01fe232c19788e10036059c0b887f300d20194010887711b226a406f848d113a12fc4ce81cc80cb006c08080fd01fe232c0b887f302de05ac47080c3027201941fd80a501220fc419d88e3025204fc09e8735035607bc0a881610f3e01fc03c850b0752144a048c06501fa040447080c3014a02c404883a507461602058c0fd0202019447080c301fe232c08f8581016223641a08261139604a208fc10101fa238407f88cb00360fc4471806902de05ac09c83a9063a06ac0f0852b0167026c43b40a580ca01a407e81010186161c2ca80a110ed02462c285930752167a032c01b01fa040407f88cb02e205bc0b588e1018604e41fd80910682096c09480a511c6019405988dd030a047c18e81ab03ba04ec39a81210b1a14b4014851905320212090c3470b220e942bf411f8b06166c1d28596816704f418e81aa814b040407e80ff1196030c04883410252096c00d816f07f60b0c0b887f302ce238400083f1133a164426284c10862135403589eb014a04fc09e8735005202cc29740a581fa040446e8185068e166a048c2c3003603f408080ff119605c40b388e111b210fc12c89a511c50196173806480d32824061854f020203f407f88cb003605c43f9816711c20004196806d086213141b8899d074a0ea447185530aa20b9c21f80210682))) (q (q (ReplayFast.packedGroup 6 0x3fc01e43fd848a106218cc247063103b61fe80ec84e70cf413943158022100213ac37d12c5086e19c8274828f26c40a3899302ea086c18a41018202152a0bac33f003e05c450184b702e916f609889da8b770cf419a449b858e04040d884b1088a11e4002849b032d061e00f833b030d11f623e8221139912ae08084aa82eb051c0b88175141516d60af83668b5b0fa41b54187940605c44c98147029e07cc09e81868b4b0f842d242d9858a06cc16c84b08b4b05541b5433180360cc22d1c01b12a1114e07f845282eb06ec0ba812a85470b1415143298b0626cc18783288b0705941b5454f92b613a40ca854f07a50afe1bc82be812302440af85828b3f0d84484459b86c224022cbc3e906c916560b181ed02a1164e0d984308a5f055428ec51d02a111c6159896a88df05944d983db06d50456237896703ca05440a9815502ce041c4bf811488df11c4237894712c214bc08a459182ca0d9a1cfc3e9073d16360af8235048226b22c3c1b312dd16164a6896e814f02ac0534583846a08ec0fb81508b030d8439e452b8a56040420c41d9820207622bfc3610e61024600480908adb0c84182456386c221321b6c1a106d9156e1b0882a8aab0cf44c445518fca154445b43a581fe0e920e6c1cd12f9154e0d9852c8aa305a423e454f87c206641cf454b8362255a298c1a111d106460968155032112ae0d884aa859f277c16789b283b306c40ec40978156025a070c1350a2500960d280e1004914be1d581068a3b053c167c1e5134109ce167827304c112f60da8a1288b70ad4152445383621064296444f92d2065a212c245129e113a0acc159026a1094229851285b3112423c82d8840f037c28e40fd80861e52036c19d01fa091403641e9897a04c422d89610a2501b620c806c81ab035410381e888c311840d8852d88c611dc16c452b88ee0652294c2cb036a2722291c9d90a2500f6122803c8a3b0b2c0544519833a042a1d2c3a50969144e0ce81048a172764082406d88ae11dc0364501836210c60ce843089ff09144f043b1858a06cc1d8811889f304c422b8463020e0eac4f444ed88ee115c03843b18762118a25ec1310979131609581d3024d11862328460898309140b944bd8362046225bc1b9025512c62498258893b049c09581d30295116646e813311950f1e22c83c6893702ec054419182a20644094448b93fe1f8223dc13507770d541dd4475890e279a0acc265026a0562230c2c704b1113e1638108887f26ec24f44318326107c2388155128e27040a7442f89260422213c21b0355105e0a5812884130f6c10483ee882b192c312809d0bc9104e2098629013617aa209c0a1013e173a1ffc22701d502160c1808487f708a41fc438d88ce0e321ecc45708ee0f56082812d139e064a1e3c47900e10ef607e84b508b204bc27183ab085d0eee22b810487730a2c18f829900bd0ec62328258875b04bc2718117075705543194275803a09d4130419183ca06b40c843a588922574110894486e325844ad806c86db079c4b8431982021052076c0ed06310da6080817286ab03f420c432f86fa0cba08dc24502350d3e0b786ce8617021c30440d387fe034a0bec2451351051e00f817c828b051c11e814482c30b840b042018616080214fc34113d9063e14f818e865f0aec158824f8012093a196c30f07dd0ca610483d907dd0b9e0c68355027d0afe19f8334849306940ce860e844b03d407c85d90c62027c31b4213847e08ec0d34205802a13d412641f98926127a0aec15d048507ae22580be82fb05c409340878312021a0b9c043000905b615e82bf0485046e07f800481e30a5413040e184160692049c17302da06aa038c19d00db042c031c9b90329016e01f807900d601b402b404b854a12741e94047848e12c2022c21303d6113c070400b8012016a000c0710002002c1598045054a126c4a4864904990116038800100160c8419282a1056608fc11d8241046a092400882c1008e012c16382370cb213cc13286b28017002c07d80f7080e000402280708017101407d80f7080e000403882510012004400580fb01ea281c11f8241028203dc11d80f9034a10b416386ab0d521a6c35681f9033a1772005c0f501ee0c44065820503ca002a025c25909160a8a022c42d058e19b2005c03f04a60a8419282d30d120b1c0be89b68003002c202800103c2011411280210622002c038830306820a84192832105660b04152801709360cd400684bd06f20324031868302a61a140b3899c801700040f08045001607840008045009601c41888205044a0d04010823f01ea03dc1208235033a024c15982b504a2002400880cb03ca065423b84a1054e0b0c26c814b066a04a40e083790d0200fc34b4093854a25c424c84a303ca258423c8151032605540d684b701e1012e11f823b048208d4338803f0d19011607d80f5140d002e335803f0d0d0006038823f01f603d407b823501f20b9c000804502360104360804b0dc2002c03a81bd0d5e1a840b381b1128a118c23084a112b60a9c1528193012627ca08dc0fb01ee101c33c404b85ce000437080f501ee000c18180cb0dea07941b089dd0d5d011607d80f7080e0892000c289048208d40bb8071047e03ec07a80f701f200040f0815303ca081408d86690d1206f40d8897313e6012c02285be8237) (ReplayFast.packedGroup 6 0x1ac434d80fb01ee03e40478659062a1abc122814301ea03dc2068419086611dc4b581950d4e07940d3408f8d3601840ea81110d6203ec07a80f703c219b403c85a90a121a9c20c808908ee134c0ca404582221ac434d86ad011e068434480450cb203ec07b840705fe19b42d486a6808b1a6c08886b1008a1ab40d08385064a08fc11d832109ba0f3405c82fd07dd075634480fb01ee00fc0a1c4070cd902e607b80f90bde0e1c2f6408f808a0444358869b070a03d407b80f90d5a06840ea814303b2023c2e780b90bcd076607b823b064208d407c860f00261aec1f783f90bde0f4430b41438002050a0eac0f701f214ec0478526808b044435881930afa1ab40ea81e5032a011423b41d581ea189c07b86110c9a02e605c86a7034f022406541938d36057e0d086ac8287079435681a10a55044634d8001056a091c01dc5fd054900d61bf83b4801f097411f8325001e0ce44c8803b079200d4130800704360a7c11d8241034e0d740a0815f022104e60ec81ee816f0ce419a403b801e0ce44c44035801e0ce400c400f801e0a7c1a08019864a262405b400f81f603e4007803b003200d433086590cbe199c32e81e90cad00d611f8235003208ec12080350d561acc35484f905fa1ac412380458002106201ac00f084e08fc11a81bd006a011436b85550bd501162138045036a155436f403581f603e409c85b70052177a00cc0130b19003e11f80fb048203e40a48143003a003c01b401381f603d40098019064e09040c98377140e08fc01a85b50285064e009801901f603e4008827f006d004e144801282130ce419284d9133202de1c182d4808b08fc07d80f5046a03e40d881bd0bbe18742db809d0052191412d81388027087407d80f5140e08fc07b823b048208d41fa804506fe02dc0c986ab021205243598265026616e430581d50d52004c0af866d009e18ea0eac21d07ea090411a823f0476064c08486b304ca03ec07a8a070d56283427c4193808a0dfc226821d07ea064c12280fb01ea281c11f82410292187c0ea85cd0002103a0eac23f04820524213801712f1064e022837f016e0fd410e80fb01ea281c11f82350212064c0de85d483270dfc05b8325047e08d416182d3060206f411f8241029203ec07b862d03aa109c0098193036204cc37241938d7a19d4020842e8213266402240b7864a0c9c2268280808b08741fa80fb01ea281c19282d7016e118c23b84d7021201142f586d7036a1b7a022c109079e03ec07a8a07047e08d40e2806101ee15640f2815302ce251436b86df05960ebc0c9862f0c320fcc0fd80b90089156611f8235038a15640cb86e68ab303ec07c82cb139a17042fa86d7004e0462084c0fb01ea281c35c86ab021225140b3815313861ab2084c0fb01ea281c08440b781f603d4503821d08ca02dc12c8109059617a436f41098d721aac0d986ac816f119407d80f5140e08fc11a81c5016e03ec07c85c10bea00a408440b788ca03ec07a8a07047e08d40e28237060211f405b849e846f08dc30486b088fb1a9c16586c6816f091407a80f701f211f42e385d1016e106223ec24501f603d407b8029083216ac05b85b087eb1abc07d80f5140e1b6410e86e1036208fc11a81bd048200041fa846308fa1bcc1bf844d02921bbc0998559083111f610e83f508c6128435782fd0d6a1baa1fac0010d5e03ec07a8a070db21b840d889bf0dde2664379847d08ee106412382fd0dd5087617e866501f603d4503865f0cb20a2433183f503ca087433043f58cb20a2433182c701f603d4503865f02a6059c1fa8659036219821d5c423081907e626081f880af0eac02b4117848a18f408b46498d82190e35080cf0cf1109e32184270db9187e36c861f0cbd190e09781330da918fe4b58433081918f620c84628c731a5431ac2470c6918de4a484908c6b17f415346318182112c2e5462d864a08fc19382410502052409c4629864e0a2a254c419095110be122842e8c3f099436e445f80d6117c08b45dd847e03dc12080f9022604bc0a085dc8c3704bc1dd4615931215b2076c3a301d9184e30a81948803106420045fd800a128a2d4c0fb01ee01e406785a88be726442b645ed8c26023c2f6442f800a10ba2eac0f501f2186c2f985d5014217f230dc61b0ca20274316461b813e026c31a4609858e0b2c37c45ff8bee17d41d185fa8bd706c40db86e68bd306c437345e5864a0c9c26f85e4801703ec07b800a8bcb0cec14045e18832115a00dc01b13ed07fe00d81fe84ab006c12a4173803605ca2ecc01b12a913fe00d84fe8983006c2604425803610921fec01b07f9106e00d841a808f006c02344b3803612ca207c01b081d103600d840c8b97006c4ac45c98036261225ac01b096913ae00d8964895b006c256449180361242002c01b000911b600d899e886b03ec07a8a07064e137c1454427826a04cc3654419803610620c0c129030204aa20ac281002209421f1c2e30626090a1dfc31707a20efc27583e2814710d421e80a28403074421341ff848e10620bcc2b513ce01644b58099071e05e40ff815708da08021b6c2b506d9104e20984148b8704bc4f281048b7f05ac327415d82ba0a2a087c017021d161618783048a970d9c1b2820f06260fba12ac26504a912de18682e3048503fe07f803f0b091006231896e807b)) (q (ReplayFast.packedGroup 6 0x1d2c0d1871081a7067c0ce8716800300040e640c980020f8a05fc001096d02960008200814300040ae409f800205b204dc0010409024e0008092811b0004052408b800225f203fc001131901ae00084f480d30004121403b800206aa007c00104860c4c007402d800e0762009c001049609b4135826904860c3c007c36506d6062c032400b81060f9417a4001802603ec07a803b140e003c000800b048a00b403484530db501a600582c700020c64016403b8326004a016c00100161b8c1638068801f0bfc00740138002004c016806b000a00ec370406b801e02d412382188077128c009802d001e02d410c82a5002600b4005800f016a086416486f3048e1a8415a86f1007612ac15f86d88077004c01682b3033a1014369402d8586002c01d809d013e01ac1448241046a05dc07c80fb062a0b0c007823f048208d403f8153037a1364016406b81f203ec18a800f001603d407b824100420d0414f84e5080e022c0048017019612740a6806b140a1952045c00f05fe02d4005823f01ea03dc1908235066a09444c78139070a0e4c1cb81c10c4a180c112808d01a500ee14480f901f60c54161800f046a0c0c03f84d907f200ec0458341064e09041bb800f01f203ec18a80c9001a005c24e814d06cd022e00782ff01ea03dc065800905860a7c005823f01ea03dc190823501f2137c128898f02720e141c9839707220704209808b0b8e17c42fb85ff0bf617e416f81cb07a208aa045c2c3001603d407b80f90142057c2e285d70ba608941d4821703fa0c241df403b848208d401d897480ff03ec07c8315058608fc1208235000e00840de80450292026c4bc81a6808b09b4126403b801e0b0c11f8241046a06f4016c1490136069c00b80c90019004e00782ff01ee03ec203800b01f2011418a82890002004c31c8069063200b433d807900fe02ac01d407f801603ec07c84fb096501a631a86e2805b06b400782ff008a0a24000863901f203ec18a801301ee101c0058319036a06c433d86f90db601e419e8647025a01a405584fb075600b2034c001001e0bfc01d4045801e0bfc00086eb06321b8201dc6a306321a7a00cc41908ee2732009c66106321992007c06901ee03ec20380130d061b1c020800f0de6091401d80f5140e02fa009c0f701f6101c022801300d20c9400782d7001603d407b80f90c921484299809d0a89004e00c800f01ee03ec20380450cf2010420c807f002601a4192800f05ae0c8413a830480ff115c0078013008a08ec19083ef0de20dac0aa807f0da60164350404580160b2c000846c803303dc07d8407046a01a400983f7064a003c16b800b047e03d436486c108fa00641888a07038a044200cc069001e1b0423e846c802701a4009800f0d8211f412280f701f6101c08085a28027004c07b80fb080e0404007800b01ea022c06f8109008a00643218532803303dc07d84070202042400c8045808a002a084c0f701f6101c0808069001e1bcc122803a8117002c07b80fb080e0404034800f0d261a64022c2cb08d900ee34186990d4a033c01d4019801e1b04324803b0d25003e0458017000e08d4034823f038203e407d831504760904007856d03ee054c0228435068204a415684d90295003e00b800701f203ec18a823f0482003c084814b0032191c0d3809b81360692045c1d505fa0764045800c83b3097c12641d5846a08ec0fb856d051209040a9817706820084157800c8137026c00541a7884e199c32e81310cbd069600580f501f227ba04dc09b0142027c4c3409b801603d407c85e3013618820afc00b01ea03e414e80a1013e176a080c013062101a60af8069034a18a40d380bf848a03dc07d8407001608ec11a801303ee054c000816703aa02fc35e81010d7d07560058677020219d205fc245047e08d40de800b017e033c34e81010d3d02fe12285cb0896002c07a80f701f202fc23680a113e5069e07b80fb080e08fc11a81bd00161b8436c86c10cf206c432180410a7a114a0d2c3810b75064e19382530515057e2b6837f064e0cd4009833d051501a619f80690c29050e00482ab04a104e619283210702275a04ac0ab0b9210dc04a411187e20a7201dc03b00150246163846c80d7024403540b982aa16b2048c0fb01ea03dc0488605009e16ca048c0fb01ea03dc02a80530b4d0226164863480d703ec07a80f70c46180402885ae808b090411a828902ed00ee06f81eb0b95002e34d8045001619b411f80f7047608d4356803b0d4e022c06782fd0d7607dc04881e704921aa201dc0450012000404486b1048e0944159803a808b078433680450d6e08fc11d82350d5a01ac15d82ff05fa1a6c20286a703ee1aa40d280cf033a02e2035c06b00021ac412385c912ee0cd427786ad047e08ec202825104961aa4008869b034a19642f2819d0bba1aaa047c2a5093e0acc4af406b808a1adc11f80f501ee08d4199837906fa1ab40e085f3019607943588247064a0b54000823f01f6090407c84190b920c6423b8977046e04e415286af0d560acc18a84e50042101420b406180f201aa022c045070a084a022c0fb01ee050c08886b1008a010417f86a6808b064c34d80610d12023c02282b302221ac417f863f0d4d02e607b860f05fa1ab40f386ba811f091414486ae80c31a6c0af86ad00c2075402282b30222) (ReplayFast.packedGroup 6 0x6141e580c901ae145428d85170a3e140c1a483a31279032612380c90eb6159c2ce83490b41035e12380e500f2204c13380d70fed039612387c70f8a1e8c1f880d7826a159a010c05506820084142809b0102014c01480b1048e02ac03284c5016a15ec283829f09ca15d413380c900f210243e383a30af10156046805300aa088c0bb823d037d01560558065048e080c19c809b050a051404085570a0e015406380790f5a04cc3e240c987e21d72063c7410eb604c439c40a1816a005a029c33d040500a600980b5061a0a1410c823b05da0bbc014809d01e227e414f80ab07ce12bc00b806f03f6014a04ec00700d500a605580b506060c341428065047615c410c82ed0af20bbc292809b00ca15d412380a1003a0394040854d0a0e0274014871e8143019412380f10142031c3e288c101ae097442e40c780ca0d1c1a6857705ce155a055c04505fa0194122807f011a025c14b821b04d2092c13d81a902c206142b7406580ca02ac17e80c7012f0d9404b8366818f02ac03fc2bb00fe092a057c28700d102ae03283650156091c122806506ce05541f08167065602340a988e507b6079442a893507a6138448a89610a3102ae0b380ab00260a140a9809f041102ae0328364812f083c19640558ffe1c340998812809f013c28884fd00aa1412022c2730191005e1f38017011a01140a24017800e005c26c814480cb025c03280b5021e274c05583e7028a096c26c40ab80ca043c4e9818d012e091c122813f09920a5c125816d0282027c13481d712621d4447288550346224c055852680cb025c09380150022005c0c780c700ca091c122875111ca240c12282470f7a059c097855f0a06031402880db0a690196057829b02ce0bdc034827b0c9e0192077c33913f102be05780c7824e001c0c5829704e20dda057c127002200540c7800702ce09241a2824b052e02d4186828b04d201a403a82db01de02bc06381528493092409f4127824e09320c5c18b0c65049e128829b0475025e05a8167012e01ac00381270676048a051c0a3024d025e087829f13a606340b38247048a0a5c09f82e7095e0934264813d0496063c00383b705660c340d680a104d2027c03a875111ca215449880dd0346025c449407f85ee01fc13a4273856e09ac1254271816a1362029c247112e204c3ad87c500a62172134c2b70435099e40c83f1102d02be12382450ea221543de88b901ae033c2a285490a820c5c05782cd094a12541348266815f02ac0738521046202ba134c2910526151c0c784fc80a701e4029425b800e0932053c4d70886029a0fdc1fb0b32163c1a5856483f707ec2ae83470ac107ee1a683490b1506ae13c806881ab00540fd40c9850a086a05ac0c90169014e05584fa809f014c02780510ad5014e2a180530a6d03260098285017d02d612d8247048a09a4168809b0f7a02d445c82fb00d201fc12f8261050e0a5c14c87510582202c1b2807909e60e6428b850f0a360d1c49740b5816a0914123826904b60234168809b10aa03543de80cf01920de448a81a9035614ea064c25b04d20b44122824711ca0cd4226833f125e240c098853505ce05141b2801104be0324128426d8b121434028853e84d3096c10d82a904c30a54125425f84f20044126425d819e14e212dc2e505c6092a078c33901e2096c13040f9807e010c3bc40d381f2034a12dc27100d1095610b825109b607841604139807e01e409c424982ce193a121c2c50961090622b8463075908fe2f084e284770c341758068810b264c0f28084846f06c40da88d4846b0eac018422b93ce121c339422582620894289422988ea116a112c35508ad087609989e284370bdc0344105826a04120ddc2450375082e122849a84130c3c1044183803a09ca03bc18300ed073e0d481ce815b0b8405641cf828a078a0b0c1db1232265446c40ad839e02b40b041f18f1a06c43dd4101820207c448382c7121907c616482cb1205076e0ed819d033e21620edc531107d022e0f885ad06f60fa41cd81db011507ce0c583768117082c0ad803b03e60f7c0a982290115086617c828500d102b622380ac83770d8431b8258837306ec0dc803a842f13c4126421380120932102c1dd0b4a181c02c4203851200b41428013061a0282100c24504a903e609a80f88213042441041fd92d60e3c21d84ce83f709344bd8295013d07c61bd839e83df06340a041ed848e12b20f5c24506610786143809e83bb0ad40d189f483b30ccc1ce406f853201ba0eac041048a18c20e8c3610661029610180a4839b091c20741cb93be06142c8417d801201aa042c17d13562732037c06f010903de0e8815301ee05420e2c3410c8d0706132843f094d06f60aa85bc834f05440a781f103da069a0d5c8e5033e24c20d3c16b007506960be82cb091e135425e4125830604920c9c1d300750526172825b029105b60ee814082bf06cc291415d84a226d4125410f831a0d64032410d92b625dc2748195054a0e241e94001802e00841a081270c8e043c0868223000101ae035824c8297097c0a4c295050104e60b4845e822f0bc414a806882231164097813511f504260d881b3105104064428889058a221a07dc12f022d03e607c819d0346249207cc865033e214a07bc2230115028e19982b0812f025c05580a281eb0d8422e40d381a6)))) (q (q (ReplayFast.packedGroup 6 0x7543db84f908ca0be401689c70e0107564cc89810f7503ee000804105fa08340d580e9086e03ec0c681fd03aa266442e82131275075602080e9086e085207dc851008206ac48e84c90e8e075411080fa842b2504430821381160674238420d8002082e0208005038b128c249808e836f0bf43bf4071800206dc038820d0416071417e8770838b071417e87c48417082c3b984f908ca01ac4e386fc8417010c0d5820b0f1508360db80710f6e07143b641b7808201c40d581b705fa204c01e8896836f010408d84a304a6042614582a505660982038c109133201c43b6877505fa1dc41d881b7025e004437e4071821226640218071031207f417e87c683130bf43da4071808604244cc8071031106de2a984650942084a038c999010207f422b847700e21e0a0c4c7bb022b13041214109821201044cc82fd036e0104040847708ae046c08489990486201c03887d8821301044cc80e9086e042417e818903fa04540e8819d0eba08344b541898082043421e89990311042602080e9086e020423b811b1332090c10a820b0a5a04240ce819512d60794159815309ba059c07d8720831b020423b819f031a102a10ac0410236090c4cc803d1121084e15184cb1389083615984dc836f205c0fe88028313248444781b7040d045642881ef10c100062378001051200040c481d7041a155410980410dfa1db43ba812f0229084e0d5880503fa206a106c1c500a6010c0e8874903de1d820eec0410299075e19c820283130f9c000417b80860622000c00102f62644194833482f7075c0bd81dd00820a840ff845708c611dc1d6825500221c4c038874483af00040bd898903ad04ce0d88132805b252c016821280030834237817b03ba010400041dd854209543be80110e0604bc114820f0f810006106817b05420004050c00904a90006050820d02f6252c14389f906ce0d940aa83e107d200043aa81dd0e250286106846f02f6252c14382f900d209ec12582b303c20a940b08499014210cc381896b0e25083e0f0808a841b11bc0bd820d03ae0cdc0d5880d03a201ac3a941d7841a07fc22b8463075a01ac0eb870a80d70044035420d8082010c3b741ef808607f20ebc04303a21d140fe875682f707bc17e817b06720cf42378289041a083c0e281d70ee1083e3e2893d008207f2106c91d038a200a0bdc2fd122a0bf40f7846f0f7a0104106892f02f62152106c041066e24cc0fec0810aa507be4c88383066a26240f78931126624540d9847f02aa0f740a841fb836603fa0f7c2891312264423781ef03f620543b8819f008202841f3870c83f7010c0e8808108c6161c1f3875c83df200c02183e703a21d1a0ebc0410355074609781898312278a0e2c043035506fe44f8341113506ae04084f8835301c4419418f81ae063c05a41a381a206741b880d6831f256c031418d9372047a0c5c19f02320f620c4c08108c50006000823e82ff000411a417b800208920b9c001077505b6000847a812b000404a415f8002074200cc001003103d600080f4829f0004254401b8002006a0a6c00108a504ce00083a4826300044ee40ff800203fa093c00102e5047e00085d8823b00041b4411980020d52086c001081d03c6000840c81db00042e540e980021722072c0010969035e00084ea81a3000425640c980020cc2063c001092100160008004816b000422840b18566011a055c8af02be20ba053c12f106a057c45a40a18002186a043c0010779020e0f2854e8103000420c40738566022a033c2c9014e284a032c5c308aa059c4ad861280ab0ad40d189e70456142c22a83a7071901461ae81ef06b5013e0008400806f14bc2de402d84fa06aa015c2ef05d600da014c44f0231009e132822d13e1005e000841a8007000408684ea800301941238245065602ac000801700060d941b98297011a0614472828b09920dbc0b887510976131c481896108920eb2001c0010156091c12280031172026c013821107c2055400b87bd016a00a41e783e9126202340a6811f07ae23940748855019e01640d185490a8613f4299854508aa07f41478467060e0b74076838a805302ac2c280038156091412380010136009c1078211002e05fc0aa87bd0dda1ba4032800306060d8c0468855023e0fec472814d04da00a4405806b00120044065875101ba089c03c805b00ce00ec28885170a3e0c24068842b03920a3410a828312c2125c083817b090900a603989fd04a9009e0558001048a091c04d87bd004e013c108836a804f005c04d811e802f053c0558245048e000400b84c900ca15cc04d87bd004e141c0288539041a036a013c299010d005e032857301560004122824701361ef400b836506ce084429c80510a0e062414c8087010600860088254802f0c6c14b806503e615a2000c289050a0f9c000809b010100060168001001f0d041014001816a005c05a84d9050a00a400081850026027c2a540018002071404680b509b20f9c1428247015601942838557018e009c01585250ae2004c177800e8003026c1f38029048e02ac010875f10320a1403287c9010201e42838001023a0282000c3e70052091c05580210ebe20643e48079050a020428180b5005a136449f8133026a243c00088f28043014c01480ab00aa0a1404d8081004202d408e80010162091c14f84e504d6) (q (ReplayFast.packedGroup 6 0x2a643a81fb0f0d02263e980670fbd01463fd88d700a203fc07a40858512020e00188ed06c2020c1dc87a1000605ec3fa40838006236403c88cd026621e203cc99301360a1c1858641140d01de12983b8806f0b2c25e4003806e0bf4001405191ae06c444140378006094c01b807f00b500de001802780fe048c17b80af056e09ec125402382ca277c03b805e8007000c46d89ff10ed000e0be8002804306d410340038042000c01b81490fee008c04d87a2804705ec479400393fe000a010c003006e00840ba80230002233a011c37f089a05d4163894b0606000444d873311a20684261896d12921e7402081cc804327fc479836102ea04cc4674015802a12bc0b2802113bd000e01b8003000204ec43a400390f600dc1298003004e1f7c43a816900d61f7c011871d12da01443c3405b812e0a5c1454057845e08e40bb80c480a300fc08740278006252c441871d10ea0144436802700ad0146441800310ea252c38e842d05860bec0618027036e02bc19b83c104f601444cb81d30765009e1b0837909e621f40138265093e059c247815303c2020a001c2bf000621b4441805790fe0db440f400380ae0afc441887f06c206ec16180c300b60794001405b93061c740ba833f02a605440b3816b02de0ffc0aa81f5019600ec0dc80cd0766016c0ef83c507861e1c094814b095d015e0ba87de806f01e40af80010606015c47888cf1142021401b87f680af0c0c00082c70962111423c8057046e235444d80a90112065a02bc2c709620c0c4c088a500ae007c09387f8811302ec044415f80f2057c47981a511e1057e4c082c7037623d203cc15f000201e446a8981119d061e020800480f3071404e8057930625b40ee87390f46210402080cf01da10a40c387f700f2015c08741878082061c10088ee83bb260410587a6838b0c0c0e288a082bf057c43d4185850e06120e2c981114906f601f87a682bf220444180fb02bd06161858a068293000409d88ce82870cec1c1410f80f2104408640a380fe025c0a1829704360a2c134801f049609ec0a4810f030a028a0dbc09705f60a5c09f81f304720fbc1b5408f929225dc04741b3808203a2091c123012d06a6104836a8343001c12a4067836a019a0c1c18d121502ae0ce884680c7046423b8063023d02560678094814f029c0ce80aa82f700fc0304125807e005a07ac2cf0f5103960d880f481bf0d8409380e48157068446940a79076067c424404f809e2382045c1030001019615a8204807306d401c40618102057a02ec08109d901560c68754807b022c4074039833a053a01bc0df0a510086092805c80030bf42378001006e1e8c18188a1008200e447780210512239417c802d04021ce2010c001006e00e4477802111ca1fdc0b4802700d61ce2010c001006e1fdc18188a1007a15540104039800200dc18188a1007a1e8c02081fd133223c2010c1ef11e1000618182fd000200dc0308055007200844608289117206dc395405586060152030c46f0606000401b805505fa1e543f4803f031a07f40d588c3118a13cc4604055800200dc17e88b0809f06c40274039906226642c988c4806f11bc1818039006e0154030889d05b222941bf844d11460a8412a81b700221c92030c037007201541448303113d01561818039006e1f8c3c7889d007e05344364037860600e4032803700aa0a84050405592960154030812f036e0a1c41989f904520d941f488c680c3085439640559296266403080ab025e01544cc828705f201a413d8229049607844644055825e015410780a681571c9c16c872e80cb00e401b828905420194010872880cb20bc457819d025e02ac45f837f089a22ec032810480c320b416c8836806f0c0c030803700721e4416c879906fe113410a879680c30c0c030803700720b640bd803f0fda0dfc22682150fd505ee04081ab08ae11dc0d4808105b22664276883680c30c0c01b80390fca00fc00281ab1166266412188b6806f00e4030830302f600dc3c281b103ae14740de8796806f05ec0c187dd03ae06c401b87ea830705ec01f81ab03ae0534439417b8f261f9c01f81fd031a06ac45f88bd09e622ea030c30300c200e443787910fca00fc00d846303a2154410c81830e4d0186457803988de05ec150803d007200040d982d900c21e9c37f837f089a1e940dbc28713f2009c1b2816707b6054a030c17b008201820d9c2a1004200e20bdc2a1007200f400082890f42077443c40718566022c4744039813601c401c411b87d6263a038c00100e2018608d81c4807300f404d800100e20534000807103fe118c0d9828500161f7c0fe80ed09ce00040b4817b025a00e42aa87a700c21cea0d9c7f50b0e23ac1bf844d11ce0874035873680e30104021876a807b11bc00088db00e200f43cf81b300421cd20d9c0010082046c12188e106fe113446e8265084a21da0c4c1eb01f71194162825880e300f4000828911b100f623780010fe601c4000803d10ed01c6000811300e21fcc46c8285001605ec096811100721cd2038c00103ae2362000c46f01f6000403882fd031206dc3e281e90f1106260c489990f0607c42184189836614740aa82fd09061dfa038c0fb0312000607d800100e20b6410681d50f02085627c821388ca1284047420d93321e0c0eac3c7038901c607d80710002) (ReplayFast.packedGroup 6 0x14006803503460afc1b0881913022072002c00500370bfc007401984f6002a002c035005600340028253002e00fc0178019003613cc01883b90f8d00c612980310772031c26880370f11006e064803f04a611944e3801a803300fc00c84f304a603240d180fb07721e0a00cc03f04a6032423280fb138e0afc00c402f84a600bc1dc8704805f03240d180fb057e1c62002c00d005600bc002403187721f22017c25300e10016006800f000a00aa00dc3b90f8900661dc87ca800b001401f8385003200fc129836100360ee43e6401b807e04d413281c1093e0554244848f034e05442118961083a256c0e481e5005e00c4082835106a6065c079807b05c2066c201815708d611a42108481035e095a00cc361009d0016129807100c6067400c8005070a090c021801b057e0d844a14043800a090c1b082bf0ecd006e086894907fa12e422b801a806b0c0c007402b801a094c007830300b5003e007802b001a00d402a88b0806b27fc437402b8056003c0068253008600d44014043801e122c006402b8056003c00682bf00fe0174006807f057e010c129820100e2249c4c0891c80bb1d3408a8746805700ac02ac00d04a600d617e80a280570034129828b063e0c8c1608260803703841328135138a09941a9817f084a02b2007c09d001a094c00d800f00561f441dc80f88057094c0218034801f0184007401b80ce003e006800f00361f6c38d8839008607e4236820104c60b0c434833b031621ac1978863012220aa00dc00f001a094c00d802b0fde01041dc87768057094c01f804307721e6a00dc06d0019003e007801b00560bf43eb402b801a003c00d87d104a600ac01ac04107721da2015c00d001e006c00284b1058e1f3a00dc00f001a006c02e82fd00ee00863f480410ee1006e0ea800c80331c54100885c801f003c00680190036008417e883080430cec17e802080370064007800d05fa20c417e8253033a006c01f83b90f29008639588c102b221c200dc3fd08ee01e200cc00d008603a42208019067e0cec02a801b0042020200cc083001a003c27f847708ae0f540cf801903ca054c0a8816b02aa041c09681290056058c0dc402b88ae00ac1bd83e9038d00ae42f81430055006627f847708ae010c0cb8019035a04ac094818102de04b4083815501b200ec0ef8035058611b2041c19d001a13fc1ec401989fe11dc22b8043032e06b40958129030205bc096810702aa036401d813d00360064040c82704021c3a03cc11f032205ca02ac4ff09d9006e43382010e31003e00682530772094c00784a30211003e1e380f900090036000801b001e0034400891b06c204941dc87b280370034007801b0faa019c408401b801e0ee402a800f003601c400787c1031a010c3c9807905fe1ef203cc00f0f8201943be407186760cd4145826104ee0a5c1c8835a80cf0674033405582f60152033c361031d0156007800d10b61f0c01f805c80370034007805506c2049400d40558f8624e402a806b0eb1015601f816d033a216a027c1cb0e0d00f64b0802a805b097c1f4801e801b05f4006800f005a0bf448a402d801a003c46c88010606260c45787450086046422b80ed089600b406a81370f66245c42784a713720302016c00d001e200418188af0086236407884330232133422b83cf123223640b08179109d00360be800c8037068c3be400d8002003c0064015807e03f2006c00d0faa005404d876e802b0c0c3f382fd10160674276843912d60acc15a803c801b260c181800d033a076c389882f026e010c42b8081026a115c05c8106801b260c181800d002a010c00d809b026e06343e04015930600543c9401b80360354381816d0f7d00364c1800d00ba1c4c0b68857067626440c68858803701540b6818d126d003601f804106061f9a004c00d05fa003400d8009008a028c12882b90059006e00682ff003500ce48e874703822452015c10701a6042a00fc36b03e60d9200ec0d7011e031a006c0a10019006e0b8801f09ee054c0a380c5067607dc1188233069e087c019400d929601e2005c2bd0495000600082fd0035000600d806700020074008826f05120a1404d800d0432002c015824e8003019c00880030036000402788cc80cf01c4033801b0002003c465407180e2019c00d800f03ae020c0018285000227e441d808501d210dc237801304060c0c3ce8597056606fc06780a70131021600080430606226a041c0010fe101c614480678036000c46c88e500ce000c3fa883f0606227c08e84a3054a116c03840678006006c03380011199019e46c811302e2051c4d781bf1326079441f809b0f420104067818501ba02f42258473032a083c0ed401b8006006c02288d911da019c46682ff113e079c1b0813110f1019e001801b008a23b403387f505fe037c44f40678006006c0b88113008a23640a989df028e05d40f287a105fe06fc4758041003221e2028c00509460a9415980128037006c1f3801b000623b400188d906c2000c43c805102662332028c011009f05f4315401b8106021402787350fe6003c465809b0f3e006c23189e303ae0442027c0850106013c47987f7001e233c072887a809f0214041800f0136013c39987090dfe00fc0a6871c809f0144029806711aa1fe444081bd009d019e04480a900ce08dc41d80ff0ef5))) (q (q (ReplayFast.packedGroup 5 0x22c0168023002a208a017c0290116004200ec02902a605440b38155003900b60468001005a00340458003048200bc1b0801104262252017c361113100b61b08501001a022c491801113fe022c011c361123500764de8003811a000a009c1a902a100360228026800701ac001800d0b020d843a7874300361c1c009857f008206ac0c681fd0ec600743b24013801a004c17f875e80270034007875908c21c8a007c011001b00ac004c08d00020016004800d02ea0012006c00900a6003c47b8009020601ac39f802711f2006c3d5884300ca23f427988fb001a051408882010382084402680490c19003e00780530011003e004801313320c74081800d004e0fa41f5820907ae003c053803702a60544034828b012605541e2841f035a0ba40e740138026167c011401380260d84013856303aa243a009c0270192084c01740098206000c00480130062026c3d580c9051200b43fe40318026040c001800911fe23dc013818911f100be055818e805b00fc08c402785fa01fc013805a8027002408180030026063c081819d014e01fc4234013801200b40588012805b00240818003004606240d1884a8047068c42240098206000c016800911ee23fc2cd898105fa23e2004c1030006002400dc9df0b060c3c02f802300fa01ba004c02f05fa00d40818003005e002418187ad11520104107818280130bf418187ad108e22a4004819d031a006c039890a805f0d840818003006a244c48782ff0ac6067401780310082053c0da888a806b026c0818003005a0a8401a830305f200dc145820f0072260445587af008226040c68910807321140328904806f0c8c14b82610b2e0b0201ac2a10206000c016856309da128408082a6805b040c0018045005a166c47c846f0f560c0c453804100a100b60228103000600b41b0890f008a11bc181890d008a211c3d688a9008200e4443402d805a004405b8285043227e41f3801305660af41b382a502aa00f424c4011850a004404f801280630d84456402f86c21ec2016c333040500ae0458029811a0002010c0b30325007e07180748037006c0d9401d89e61d9a00dc43712d5005e3a387b50272200a00ac1b10051002600a8020800b040c00240038012000a008c285040603bc04b400d86ca0a5c00f4003801a0014001400f84be00441268217003e00b408d8414800b01ac00782ff000a005c401800d001e0c0c40483610039005e00782ff00560afc006800f000a00ac1818017003616fc1298071027e0d9c0aa81c106c224a200dc3610e9d005e00b803f04a60ee43da81890f75001600d80050056003401787d7057e26043ec402f8056) (ReplayFast.packedGroup 4 0x664012823101ce01d40b380110f6622bc3a280371119004624f848d097e00b2002c01d002a000c00780090226006c015800d050e030c0028097002604844fc837502aa058c00880af05f60c341258263002e127c244849312c201643dc81871169005e48c80651229004613d83c10496265c05f802107650016143898b09e60784090824b02ba0d9c17282f102b6076401c83b2800700240158011002a001400180090226006c3d98801007e07440358744800b0014017801d0012044c02b801b00560234006806b01b60a2c013829704c20a541b2836705660e641f0899b02b60d0c1af812d028208c401481e5002e2604018892c805f0024015805a800b0024015805b09e60054145829706ce055403f806b04c20acc002819d005e00ca013c31f060900760018015807a00240468001002a00d40138961128e0eb40358710802b00240468001003a0054035870e807b00340048851002a2092011c02300b100a60be80288073029407b403780820252001c003034500d600181ec8063000c025402f8006011a016c00306dd00a607580ca804f000c063402392c2000c068401d8006021a00ac0030265001605a80038052001401680290116156c011801d03ca00bc0018029025e00b400a89ff004e2142011c01d03ca00bc0018029025e)) (q (ReplayFast.packedGroup 2 0x1654004800f000a0034089801b011a0d94035825506160d9c005800702b609ec08b82f30686051419a81c3072a078c049801f0075008617d80ae80230034010801106c90086004802b07da0c12008c0090056003401389f906e60054001800f003a044c00d808d00d609540f0830b0496001c13183570742) (ReplayFast.packedGroup 1 0x11a000400a800f003a00140068003002e004c0aa80231256260448f4003800600440108323000e00644fc400780060044010832305f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15539 : (runProg 6 (evenMask 217) (s15539,get4 s15539 0) p15539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u102 := (R u118 (R u101 (R u98 Z1956 98) 101) 118)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u98 Z2554 98) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u103 := (R (R (R u101 (R (R Z1920 u69 69) u97 97) 101) u102 102) u117 117)
  have u109 := (R (R (R u101 (R (R Z1922 u69 69) u97 97) 101) u102 102) u117 117)
  have u39 := (R u103 Z1977 103)
  have u45 := (R u109 Z2295 109)
  have u111 := (R u112 (R u109 (R u103 Z2429 103) 109) 112)
  have good : Claims4 f s15539 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z7119 u89 89),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u32 Z1535 32),(R u48 (R u32 Z3283 32) 48),Z5058⟩,⟨⟨Z401,(R Z7318 u75 75),Z401,Z401⟩,Z1869,Z3615,Z6090⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7587 u89 89),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2340 109),Z3985,(R Z6720 u89 89)⟩,⟨(R u96 Z1232 96),(R u113 Z2933 113),Z4489,(R Z6911 u74 74)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1602 96),Z3333,Z5202⟩,⟨⟨Z531,Z7404,Z531,Z531⟩,Z2083,Z3704,(R Z6198 u74 74)⟩,⟨⟨Z972,(R Z7716 u89 89),Z972,Z972⟩,(R u112 Z2480 112),Z4051,(R Z6777 u75 75)⟩,⟨Z1317,(R Z2998 u114 114),Z4727,Z6950⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7208 u74 74),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1655 96),Z3427,Z5345⟩,⟨⟨(R (R Z643 u9 9) u45 45),Z7468,(R (R Z643 u9 9) u45 45),(R (R Z643 u9 9) u45 45)⟩,(R Z2185 u74 74),Z3822,Z6314⟩,⟨⟨Z1036,Z7830,Z1036,Z1036⟩,(R u113 Z2617 113),Z4151,Z6811⟩,⟨(R (R Z1409 u75 75) u89 89),Z3086,Z4843,Z7006⟩⟩,⟨⟨⟨Z300,(R Z7276 u74 74),Z300,Z300⟩,(R Z1815 u97 97),Z3503,(R Z5986 u89 89)⟩,⟨⟨Z748,(R Z7520 u89 89),Z748,Z748⟩,(R u48 Z2261 48),Z3865,(R Z6498 u89 89)⟩,⟨(R u85 Z1129 85),(R u55 (R u49 Z2692 49) 55),Z4299,Z6872⟩,⟨(R u96 Z1458 96),Z3158,Z4942,(R (R Z7057 u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7127 u89 89),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 Z1549 96),(R u112 (R u96 Z3309 96) 112),Z5075⟩,⟨⟨(R u65 Z450 65),(R Z7330 u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u103 (R u101 Z2016 101) 103),Z3642,(R Z6106 u75 75)⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z7604,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R u48 Z2363 48),Z3999,Z6734⟩,⟨(R u96 Z1241 96),Z2965,(R Z4519 u102 102),(R Z6925 u75 75)⟩⟩,⟨⟨⟨Z159,(R (R Z7186 u74 74) u75 75),Z159,Z159⟩,(R u96 Z1607 96),Z3375,Z5241⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z7416,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u109 Z2110 109),Z3758,(R Z6238 u75 75)⟩,⟨⟨(R Z986 u81 81),(R Z7722 u89 89),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u112 (R Z2487 u111 111) 112),Z4083,Z6784⟩,⟨(R (R Z1357 u74 74) u89 89),Z3018,Z4755,Z6958⟩⟩,⟨⟨⟨Z255,(R Z7224 u74 74),Z255,Z255⟩,(R u98 Z1753 98),Z3443,Z5381⟩,⟨⟨(R u109 Z663 109),Z7486,(R u109 Z663 109),(R u109 Z663 109)⟩,Z2205,Z3830,Z6346⟩,⟨Z1040,Z2646,Z4187,(R Z6833 u89 89)⟩,⟨Z1413,Z3101,Z4911,Z7021⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u39 39),(R Z7282 u74 74),(R (R Z322 u3 3) u39 39),(R (R Z322 u3 3) u39 39)⟩,(R u98 Z1845 98),Z3528,Z6030⟩,⟨⟨(R Z774 u111 111),Z7536,(R Z774 u111 111),(R Z774 u111 111)⟩,(R u112 Z2275 112),Z3870,Z6573⟩,⟨(R u55 Z1167 55),(R u118 (R (R Z2784 u102 102) u117 117) 118),Z4315,(R Z6884 u74 74)⟩,⟨(R Z1487 u21 21),(R u118 Z3189 118),Z4981,Z7075⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z7144,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,(R u96 Z1561 96),Z3320,Z5120⟩,⟨⟨Z475,(R (R Z7351 u75 75) u89 89),Z475,Z475⟩,(R u48 Z2047 48),Z3649,(R Z6126 u89 89)⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7630,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u112 (R u109 Z2378 109) 112),(R Z4015 u102 102),(R (R Z6753 u74 74) u89 89)⟩,⟨(R Z1275 u9 9),Z2975,Z4585,(R Z6935 u89 89)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7195 u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1644 96),Z3388,Z5256⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R Z7437 u89 89),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,(R Z2133 u97 97),Z3771,(R Z6266 u75 75)⟩,⟨⟨Z993,Z7779,Z993,Z993⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z4121,Z6792⟩,⟨Z1374,Z3035,Z4772,Z6970⟩⟩,⟨⟨⟨Z262,(R (R Z7241 u74 74) u89 89),Z262,Z262⟩,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),Z3488,Z5666⟩,⟨⟨Z688,Z7495,Z688,Z688⟩,(R Z2236 u111 111),Z3852,(R Z6359 u89 89)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z2651 u50 50) u51 51),Z4229,Z6849⟩,⟨(R u96 Z1440 96),Z3109,Z4925,(R Z7038 u74 74)⟩⟩,⟨⟨⟨(R u103 Z345 103),(R Z7300 u75 75),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1852,Z3555,Z6046⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7550,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u112 Z2285 112),Z3877,Z6590⟩,⟨(R u85 Z1186 85),(R u55 (R (R Z2813 u39 39) u51 51) 55),Z4383,Z6894⟩,⟨(R u85 Z1506 85),(R u55 Z3222 55),Z4991,Z7082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z7157,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1582 32),Z3325,Z5132⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7382 u75 75),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u112 (R u103 Z2065 103) 112),Z3697,Z6162⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R Z7702 u89 89),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u48 Z2411 48),Z4037,(R Z6762 u74 74)⟩,⟨Z1307,Z2984,Z4711,Z6944⟩⟩,⟨⟨⟨Z190,(R Z7201 u74 74),Z190,Z190⟩,(R u96 Z1649 96),Z3418,Z5302⟩,⟨⟨Z621,Z7454,Z621,Z621⟩,(R u98 Z2167 98),Z3799,(R Z6286 u75 75)⟩,⟨⟨Z1018,Z7786,Z1018,Z1018⟩,(R u113 Z2604 113),Z4135,Z6799⟩,⟨Z1395,Z3051,Z4789,(R Z6989 u89 89)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7262 u74 74),(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R Z1791 u3 3) u39 39) u51 51),Z3496,(R Z5966 u75 75)⟩,⟨⟨(R Z720 u74 74),(R Z7513 u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,(R (R Z2241 u75 75) u111 111),Z3859,Z6414⟩,⟨(R u85 Z1124 85),Z2673,Z4267,Z6855⟩,⟨(R u96 Z1451 96),Z3138,Z4935,(R Z7051 u74 74)⟩⟩,⟨⟨⟨Z354,(R Z7311 u75 75),Z354,Z354⟩,(R u98 Z1857 98),Z3561,Z6066⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7581 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u109 (R u101 Z2329 101) 109),Z3973,Z6646⟩,⟨(R u32 Z1212 32),(R u113 Z2921 113),Z4411,(R Z6902 u74 74)⟩,⟨Z1519,(R (R Z3261 u111 111) u119 119),Z5000,Z7093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z7121 u89 89),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u96 Z1546 96),(R u48 (R u32 Z3284 32) 48),Z5061⟩,⟨⟨Z403,(R Z7319 u75 75),Z403,Z403⟩,(R (R (R Z1945 u34 34) u37 37) u54 54),Z3616,Z6094⟩,⟨⟨Z883,Z7598,Z883,Z883⟩,(R u109 (R u101 Z2341 101) 109),Z3987,Z6722⟩,⟨(R u96 Z1235 96),(R u113 Z2936 113),Z4497,(R Z6915 u74 74)⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z7179 u74 74) u75 75),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u96 Z1603 96),Z3351,(R Z5213 u102 102)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z7405,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,(R (R Z2105 u9 9) u45 45),Z3706,(R Z6206 u74 74)⟩,⟨⟨(R Z983 u81 81),(R Z7717 u89 89),(R Z983 u81 81),(R Z983 u81 81)⟩,(R u112 Z2481 112),Z4065,(R Z6778 u75 75)⟩,⟨Z1327,Z3005,Z4741,Z6952⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z7216 u74 74) u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1658 96),Z3428,Z5353⟩,⟨⟨(R (R Z644 u9 9) u45 45),Z7471,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,Z2189,Z3823,Z6322⟩,⟨⟨Z1037,Z7842,Z1037,Z1037⟩,(R Z2626 u119 119),(R Z4155 u102 102),Z6817⟩,⟨(R (R Z1410 u75 75) u89 89),Z3087,(R Z4859 u102 102),Z7008⟩⟩,⟨⟨⟨Z302,(R Z7277 u74 74),Z302,Z302⟩,Z1818,Z3505,Z5994⟩,⟨⟨Z764,(R Z7521 u89 89),Z764,Z764⟩,(R u112 Z2269 112),Z3866,(R Z6506 u89 89)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u118 Z2775 118),Z4301,Z6873⟩,⟨Z1463,Z3181,Z4946,Z7068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1556 96),(R u112 (R u96 Z3310 96) 112),Z5078⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R Z7331 u75 75),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,(R (R (R u103 Z2028 103) u111 111) u119 119),Z3644,Z6110⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z7615,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u48 Z2364 48),Z4001,Z6739⟩,⟨(R u96 Z1242 96),(R (R Z2968 u50 50) u57 57),Z4575,(R Z6926 u75 75)⟩⟩,⟨⟨⟨Z160,(R (R Z7187 u74 74) u75 75),Z160,Z160⟩,(R u96 Z1608 96),Z3382,Z5247⟩,⟨⟨Z567,Z7421,Z567,Z567⟩,(R u109 Z2116 109),Z3763,(R Z6242 u75 75)⟩,⟨⟨(R Z988 u81 81),(R Z7730 u89 89),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u49 Z2500 49),Z4097,Z6786⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z3020 u51 51) u57 57),Z4756,(R Z6960 u89 89)⟩⟩,⟨⟨⟨Z256,(R Z7225 u74 74),Z256,Z256⟩,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),Z3445,Z5592⟩,⟨⟨(R Z665 u69 69),(R Z7490 u89 89),(R Z665 u69 69),(R Z665 u69 69)⟩,Z2209,Z3847,Z6350⟩,⟨Z1041,Z2647,Z4189,(R Z6836 u89 89)⟩,⟨(R u32 Z1426 32),Z3103,Z4915,Z7025⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),(R Z7291 u74 74),(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,(R u98 Z1846 98),Z3530,(R Z6034 u74 74)⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z7537,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,(R u112 Z2279 112),Z3873,Z6574⟩,⟨(R u85 Z1175 85),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R Z4335 u102 102),Z6887⟩,⟨(R Z1490 u21 21),(R u118 Z3192 118),Z4985,Z7076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7152,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1575 32),Z3321,Z5124⟩,⟨⟨Z478,(R Z7363 u75 75),Z478,Z478⟩,(R u48 Z2048 48),Z3651,Z6134⟩,⟨⟨Z936,Z7632,Z936,Z936⟩,(R u112 Z2386 112),Z4025,(R Z6755 u74 74)⟩,⟨(R (R Z1278 u9 9) u57 57),Z2978,Z4681,Z6937⟩⟩,⟨⟨⟨Z179,(R Z7196 u74 74),Z179,Z179⟩,(R u96 Z1645 96),Z3412,Z5262⟩,⟨⟨(R Z616 u75 75),(R Z7438 u89 89),(R Z616 u75 75),(R Z616 u75 75)⟩,Z2136,Z3773,(R Z6270 u75 75)⟩,⟨⟨Z999,Z7780,Z999,Z999⟩,(R u113 Z2512 113),Z4123,Z6793⟩,⟨Z1375,Z3048,(R Z4775 u102 102),(R Z6983 u89 89)⟩⟩,⟨⟨⟨Z263,(R (R Z7242 u74 74) u89 89),Z263,Z263⟩,Z1765,Z3489,Z5697⟩,⟨⟨Z694,Z7498,Z694,Z694⟩,(R (R Z2237 u75 75) u111 111),Z3854,Z6366⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z2652 u50 50) u51 51),Z4241,Z6850⟩,⟨(R u96 Z1444 96),(R (R Z3130 u45 45) u57 57),Z4926,(R Z7039 u74 74)⟩⟩,⟨⟨⟨(R u103 Z346 103),(R Z7301 u75 75),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1853,Z3557,Z6048⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7551,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2286 112),Z3878,Z6594⟩,⟨(R u85 Z1188 85),Z2840,(R Z4387 u102 102),Z6895⟩,⟨(R u85 Z1507 85),(R u55 Z3228 55),Z4992,(R Z7084 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z7161,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1599 96),Z3326,(R Z5148 u102 102)⟩,⟨⟨Z518,Z7398,Z518,Z518⟩,(R u112 Z2073 112),Z3699,(R (R Z6170 u74 74) u75 75)⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z7704 u89 89),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u48 Z2471 48),Z4039,(R Z6763 u74 74)⟩,⟨Z1312,(R Z2993 u114 114),Z4717,Z6945⟩⟩,⟨⟨⟨Z192,(R Z7202 u74 74),Z192,Z192⟩,(R u96 Z1650 96),Z3420,Z5317⟩,⟨⟨Z632,Z7455,Z632,Z632⟩,(R u98 Z2170 98),Z3818,(R Z6290 u75 75)⟩,⟨⟨Z1023,Z7820,Z1023,Z1023⟩,(R u113 Z2605 113),Z4139,Z6804⟩,⟨Z1404,Z3052,Z4828,(R Z6990 u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z7264 u74 74),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u103 Z1796 103),Z3498,Z5970⟩,⟨⟨(R Z723 u74 74),(R Z7515 u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,Z2242,Z3860,Z6422⟩,⟨(R u118 (R u85 Z1125 85) 118),(R Z2675 u114 114),Z4269,Z6863⟩,⟨(R u96 Z1452 96),(R u109 Z3141 109),Z4936,(R Z7052 u74 74)⟩⟩,⟨⟨⟨Z359,(R Z7313 u75 75),Z359,Z359⟩,(R u98 Z1858 98),Z3591,Z6074⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7582 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u109 (R u101 Z2330 101) 109),Z3975,Z6650⟩,⟨(R u32 Z1219 32),(R u113 Z2924 113),Z4419,(R Z6903 u74 74)⟩,⟨(R u32 Z1520 32),(R (R Z3262 u111 111) u119 119),Z5001,Z7094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z7122 u89 89),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,(R u96 Z1547 96),(R u112 (R u96 Z3300 96) 112),(R Z5064 u102 102)⟩,⟨⟨Z404,(R Z7323 u75 75),Z404,Z404⟩,(R u103 (R u101 Z2004 101) 103),Z3619,Z6098⟩,⟨⟨(R Z905 u50 50),Z7602,(R Z905 u50 50),(R Z905 u50 50)⟩,(R (R u109 Z2344 109) u111 111),Z3991,Z6724⟩,⟨(R u96 Z1236 96),Z2946,Z4501,(R Z6917 u75 75)⟩⟩,⟨⟨⟨Z141,(R (R Z7181 u74 74) u75 75),Z141,Z141⟩,(R u96 Z1605 96),Z3352,Z5235⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z7409,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R (R (R Z2108 u9 9) u45 45) u57 57),Z3721,(R Z6226 u74 74)⟩,⟨⟨(R Z984 u81 81),(R Z7720 u89 89),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u112 Z2483 112),Z4067,Z6779⟩,⟨(R (R Z1354 u74 74) u89 89),Z3006,Z4745,Z6953⟩⟩,⟨⟨⟨Z249,(R Z7218 u74 74),Z249,Z249⟩,(R u49 (R u1 Z1675 1) 49),Z3430,Z5357⟩,⟨⟨(R u109 Z654 109),Z7472,(R u109 Z654 109),(R u109 Z654 109)⟩,Z2203,Z3824,Z6326⟩,⟨Z1038,Z2628,Z4167,(R Z6830 u89 89)⟩,⟨(R Z1411 u75 75),Z3088,Z4904,Z7016⟩⟩,⟨⟨⟨Z308,(R Z7280 u74 74),Z308,Z308⟩,Z1828,Z3506,Z6002⟩,⟨⟨(R (R Z772 u75 75) u111 111),Z7532,(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,(R u112 Z2273 112),Z3868,(R Z6510 u89 89)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),Z4303,Z6882⟩,⟨Z1466,(R Z3182 u54 54),Z4979,(R Z7071 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z7139,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u96 Z1559 96),Z3317,(R Z5079 u102 102)⟩,⟨⟨Z471,(R (R Z7344 u75 75) u89 89),Z471,Z471⟩,(R u48 Z2044 48),Z3645,Z6114⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z7616,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 (R u109 Z2375 109) 112),Z4007,Z6741⟩,⟨(R u96 Z1245 96),(R (R Z2970 u50 50) u57 57),Z4577,(R Z6930 u75 75)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z7191 u74 74) u89 89),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u32 Z1642 32),Z3384,Z5248⟩,⟨⟨Z588,Z7422,Z588,Z588⟩,(R u109 Z2121 109),Z3765,(R (R Z6250 u75 75) u89 89)⟩,⟨⟨Z989,(R Z7732 u89 89),Z989,Z989⟩,(R u49 Z2501 49),Z4109,Z6787⟩,⟨Z1360,(R (R Z3023 u51 51) u57 57),Z4758,Z6964⟩⟩,⟨⟨⟨Z257,(R Z7226 u74 74),Z257,Z257⟩,(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),Z3456,Z5601⟩,⟨⟨Z671,Z7492,Z671,Z671⟩,Z2211,Z3848,(R Z6357 u89 89)⟩,⟨(R u85 Z1070 85),Z2648,Z4199,(R Z6837 u89 89)⟩,⟨(R u32 Z1430 32),Z3104,Z4921,Z7026⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),(R Z7293 u75 75),(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,(R u98 Z1847 98),Z3531,(R Z6038 u75 75)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7538,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u112 Z2280 112),Z3874,Z6575⟩,⟨(R u85 Z1177 85),(R u55 Z2796 55),Z4369,(R Z6890 u89 89)⟩,⟨(R u85 Z1500 85),(R u118 Z3201 118),Z4988,Z7080⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z7155,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u32 Z1576 32),Z3323,Z5125⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z7369 u75 75),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u112 (R u103 Z2061 103) 112),Z3656,Z6142⟩,⟨⟨(R Z958 u51 51),(R Z7698 u89 89),(R Z958 u51 51),(R Z958 u51 51)⟩,(R u112 Z2390 112),Z4027,(R Z6757 u74 74)⟩,⟨(R (R Z1279 u9 9) u57 57),Z2979,Z4689,Z6939⟩⟩,⟨⟨⟨Z188,(R Z7199 u74 74),Z188,Z188⟩,(R u96 Z1646 96),Z3413,Z5271⟩,⟨⟨Z618,(R Z7441 u89 89),Z618,Z618⟩,Z2146,Z3774,(R Z6272 u75 75)⟩,⟨⟨Z1005,Z7781,Z1005,Z1005⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z4127,(R Z6795 u89 89)⟩,⟨Z1376,Z3049,Z4778,(R Z6985 u89 89)⟩⟩,⟨⟨⟨Z267,(R Z7258 u74 74),Z267,Z267⟩,(R (R (R Z1788 u3 3) u39 39) u51 51),Z3493,Z5954⟩,⟨⟨(R Z718 u74 74),Z7499,(R Z718 u74 74),(R Z718 u74 74)⟩,(R (R Z2238 u75 75) u111 111),Z3855,Z6378⟩,⟨Z1095,Z2661,Z4249,Z6853⟩,⟨(R u96 Z1446 96),(R (R Z3131 u45 45) u57 57),Z4927,(R Z7044 u74 74)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z7307 u75 75),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1854,Z3559,Z6050⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7566,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2287 112),Z3880,Z6598⟩,⟨Z1191,(R u118 Z2879 118),Z4399,Z6899⟩,⟨(R u85 Z1512 85),Z3234,Z4996,Z7086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z7172,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1600 96),Z3327,Z5196⟩,⟨⟨Z519,(R Z7400 u89 89),Z519,Z519⟩,(R u112 Z2074 112),Z3701,(R Z6182 u74 74)⟩,⟨⟨Z967,(R Z7712 u89 89),Z967,Z967⟩,(R u112 Z2477 112),Z4045,(R Z6765 u75 75)⟩,⟨Z1315,(R Z2996 u114 114),Z4719,Z6946⟩⟩,⟨⟨⟨Z193,(R (R Z7204 u74 74) u89 89),Z193,Z193⟩,(R u96 Z1652 96),Z3424,Z5330⟩,⟨⟨(R Z639 u9 9),Z7458,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u98 Z2176 98),Z3820,Z6298⟩,⟨⟨Z1024,Z7821,Z1024,Z1024⟩,(R u113 Z2615 113),Z4143,Z6805⟩,⟨(R (R Z1407 u75 75) u89 89),Z3054,Z4839,Z7002⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z7272 u74 74),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u103 Z1797 103),Z3500,Z5974⟩,⟨⟨Z724,(R Z7516 u89 89),Z724,Z724⟩,(R u48 Z2243 48),Z3861,Z6426⟩,⟨(R u85 Z1127 85),(R Z2678 u114 114),Z4275,Z6867⟩,⟨(R u96 Z1456 96),(R u109 Z3150 109),Z4939,(R Z7053 u75 75)⟩⟩,⟨⟨⟨Z380,(R Z7314 u75 75),Z380,Z380⟩,(R u98 Z1859 98),Z3595,Z6076⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7585 u89 89),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 (R u101 Z2338 101) 109),Z3979,Z6713⟩,⟨(R u32 Z1221 32),(R u113 Z2927 113),Z4443,(R Z6908 u74 74)⟩,⟨(R u32 Z1531 32),(R u48 (R u32 Z3274 32) 48),Z5015,(R Z7096 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z7126 u89 89),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z1548 96),(R u112 (R u96 Z3306 96) 112),Z5067⟩,⟨⟨Z405,(R Z7325 u75 75),Z405,Z405⟩,(R u103 (R u101 Z2007 101) 103),Z3620,(R Z6102 u74 74)⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z7603,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u48 Z2359 48),Z3995,Z6730⟩,⟨(R u96 Z1238 96),Z2958,Z4509,(R Z6918 u75 75)⟩⟩,⟨⟨⟨Z158,(R (R Z7182 u74 74) u75 75),Z158,Z158⟩,(R u96 Z1606 96),Z3372,Z5240⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7412 u89 89),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R (R Z2109 u9 9) u45 45) u57 57),Z3756,(R Z6234 u75 75)⟩,⟨⟨(R Z985 u81 81),(R Z7721 u89 89),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u112 Z2485 112),Z4071,(R Z6782 u89 89)⟩,⟨(R (R Z1356 u74 74) u89 89),Z3009,Z4751,Z6957⟩⟩,⟨⟨⟨Z251,(R Z7220 u74 74),Z251,Z251⟩,(R u49 (R u1 Z1679 1) 49),Z3437,Z5378⟩,⟨⟨(R u109 Z660 109),Z7476,(R u109 Z660 109),(R u109 Z660 109)⟩,Z2204,Z3825,Z6342⟩,⟨Z1039,Z2645,Z4175,(R Z6832 u89 89)⟩,⟨(R (R Z1412 u75 75) u89 89),Z3099,Z4909,Z7020⟩⟩,⟨⟨⟨(R Z321 u3 3),(R Z7281 u74 74),(R Z321 u3 3),(R Z321 u3 3)⟩,(R Z1839 u34 34),Z3510,Z6006⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z7533,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,(R u112 Z2274 112),Z3869,(R Z6526 u89 89)⟩,⟨Z1148,(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),Z4311,Z6883⟩,⟨Z1485,(R Z3184 u54 54),Z4980,Z7073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7142,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1560 96),Z3319,Z5116⟩,⟨⟨Z472,(R (R Z7346 u75 75) u89 89),Z472,Z472⟩,(R u48 Z2045 48),Z3647,Z6118⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z7617,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 (R u109 Z2377 109) 112),Z4011,(R (R Z6748 u74 74) u75 75)⟩,⟨(R u96 Z1247 96),(R (R Z2971 u50 50) u57 57),Z4579,Z6932⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7193 u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1643 96),Z3385,Z5252⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z7435 u89 89),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,(R u109 Z2128 109),Z3767,(R Z6258 u75 75)⟩,⟨⟨Z992,Z7776,Z992,Z992⟩,(R u49 Z2504 49),Z4117,Z6791⟩,⟨Z1373,(R (R Z3025 u51 51) u57 57),Z4769,Z6969⟩⟩,⟨⟨⟨Z261,(R (R Z7239 u74 74) u89 89),Z261,Z261⟩,(R (R u98 (R Z1762 u97 97) 98) u114 114),Z3465,Z5636⟩,⟨⟨Z676,Z7494,Z676,Z676⟩,Z2223,Z3849,(R Z6358 u89 89)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z2649 u50 50) u51 51),Z4205,(R Z6838 u89 89)⟩,⟨(R u32 Z1432 32),Z3105,Z4924,(R (R Z7037 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u103 Z336 103),(R (R Z7296 u75 75) u89 89),(R u103 Z336 103),(R u103 Z336 103)⟩,(R u98 Z1848 98),Z3553,Z6042⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7546,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u112 Z2281 112),Z3875,Z6578⟩,⟨(R u85 Z1185 85),(R u55 (R (R Z2810 u39 39) u51 51) 55),Z4371,Z6892⟩,⟨(R u85 Z1501 85),Z3207,Z4989,Z7081⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z7156,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u32 Z1579 32),Z3324,Z5126⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7377 u75 75),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u112 (R u103 Z2064 103) 112),Z3679,Z6158⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z7699 u89 89),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u48 Z2407 48),Z4035,(R Z6761 u74 74)⟩,⟨(R (R Z1280 u9 9) u57 57),Z2982,Z4709,Z6940⟩⟩,⟨⟨⟨Z189,(R Z7200 u74 74),Z189,Z189⟩,(R u96 Z1648 96),Z3417,Z5301⟩,⟨⟨Z620,(R Z7442 u89 89),Z620,Z620⟩,(R u98 Z2164 98),Z3793,(R Z6282 u75 75)⟩,⟨⟨Z1010,Z7784,Z1010,Z1010⟩,(R u113 Z2603 113),Z4131,Z6797⟩,⟨Z1380,Z3050,Z4787,(R Z6986 u89 89)⟩⟩,⟨⟨⟨(R Z268 u2 2),(R Z7259 u74 74),(R Z268 u2 2),(R Z268 u2 2)⟩,(R (R Z1789 u3 3) u51 51),Z3495,(R Z5962 u74 74)⟩,⟨⟨(R Z719 u74 74),Z7500,(R Z719 u74 74),(R Z719 u74 74)⟩,(R (R Z2240 u75 75) u111 111),Z3856,(R Z6406 u89 89)⟩,⟨(R (R Z1119 u21 21) u54 54),Z2671,Z4259,Z6854⟩,⟨(R u96 Z1450 96),(R u109 Z3134 109),(R Z4928 u102 102),(R Z7046 u74 74)⟩⟩,⟨⟨⟨Z353,(R (R Z7309 u75 75) u89 89),Z353,Z353⟩,(R u98 Z1856 98),Z3560,(R Z6058 u89 89)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7579 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u109 (R u101 Z2326 101) 109),Z3881,Z6630⟩,⟨(R Z1199 u119 119),(R Z2891 u119 119),Z4407,Z6900⟩,⟨(R Z1515 u89 89),(R Z3259 u119 119),Z4999,Z7088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z7174 u74 74) u75 75),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1601 96),Z3328,Z5198⟩,⟨⟨Z522,Z7402,Z522,Z522⟩,(R u112 Z2076 112),Z3703,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨Z971,(R Z7715 u89 89),Z971,Z971⟩,(R u112 Z2478 112),Z4047,(R Z6772 u75 75)⟩,⟨Z1316,(R Z2997 u114 114),Z4725,(R Z6948 u89 89)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7206 u74 74),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1653 96),Z3425,Z5342⟩,⟨⟨(R (R Z640 u9 9) u45 45),Z7459,(R (R Z640 u9 9) u45 45),(R (R Z640 u9 9) u45 45)⟩,(R u98 Z2179 98),Z3821,(R Z6306 u89 89)⟩,⟨⟨Z1025,Z7822,Z1025,Z1025⟩,(R u113 Z2616 113),Z4147,(R Z6807 u89 89)⟩,⟨(R Z1408 u89 89),Z3075,(R Z4840 u102 102),Z7003⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z7275 u74 74),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u103 Z1798 103),Z3501,Z5978⟩,⟨⟨Z735,(R Z7519 u89 89),Z735,Z735⟩,(R u48 Z2248 48),Z3863,Z6442⟩,⟨(R u118 (R u85 Z1128 85) 118),(R Z2680 u114 114),(R Z4279 u102 102),Z6868⟩,⟨(R u96 Z1457 96),(R Z3153 u117 117),Z4940,(R Z7054 u75 75)⟩⟩,⟨⟨⟨Z400,(R Z7317 u75 75),Z400,Z400⟩,(R u98 Z1860 98),Z3613,Z6078⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7586 u89 89),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 (R u101 Z2339 101) 109),Z3981,Z6717⟩,⟨(R u96 Z1229 96),(R u113 Z2930 113),Z4473,(R Z6910 u74 74)⟩,⟨(R u32 Z1534 32),(R u48 (R u32 Z3280 32) 48),Z5046,Z7100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15539 ok15539)
