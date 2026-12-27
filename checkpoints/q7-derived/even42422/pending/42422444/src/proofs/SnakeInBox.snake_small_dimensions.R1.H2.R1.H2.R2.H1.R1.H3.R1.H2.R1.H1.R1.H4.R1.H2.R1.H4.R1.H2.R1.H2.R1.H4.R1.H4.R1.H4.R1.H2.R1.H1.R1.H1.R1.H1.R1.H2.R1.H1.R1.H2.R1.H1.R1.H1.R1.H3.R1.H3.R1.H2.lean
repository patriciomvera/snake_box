import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s27595 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 1080962874132160564) (lf 548875) (lf 548875)) (node (lf 1523884) (lf 9372062974519473537064) (lf 1523884) (lf 1523884)) (node (lf 133605361377491) (lf 16510099574) (lf 133605361377491) (lf 133605361377491)) (lf 68727731871803)) (node (node (lf 774704907479523460) (lf 8043618164838932889616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 135802505322663) (lf 8855401025763917086774) (lf 135802505322663) (lf 135802505322663)) (node (lf 16846135515) (lf 84671790792716) (lf 16846135515) (lf 16846135515)) (lf 3244303)) (node (node (lf 972878685320454280) (lf 8043492070646436053020) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325175) (lf 9298276023513268551766) (lf 17114325175) (lf 17114325175)) (node (lf 1712289) (lf 135249460641806) (lf 1712289) (lf 1712289)) (lf 3227987)) (node (node (lf 1319065) (lf 9150404802561591132190) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 1157533966220705818) (lf 14027399367) (lf 14027399367)) (node (lf 66528305913909) (lf 9002956972751445442630) (lf 66528305913909) (lf 66528305913909)) (lf 954842291477438480))) (node (node (node (lf 13355835527) (lf 1135020364117164099) (lf 13355835527) (lf 13355835527)) (node (lf 12819226791) (lf 9150485876150976970798) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 7748272096877392019464) (lf 1761367) (lf 1761367)) (lf 14020102025499227422780)) (node (node (lf 87420906365063) (lf 8043483061248158040088) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639129) (lf 7896134307331279798330) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 9224119711366920847372) (lf 8389369933) (lf 8389369933)) (lf 3326231)) (node (node (lf 87421711769747) (lf 8043600157037493141532) (lf 87421711769747) (lf 87421711769747)) (node (lf 1515697) (lf 891801246032773128) (lf 1515697) (lf 1515697)) (node (lf 15638257831) (lf 9076689881661633511450) (lf 15638257831) (lf 15638257831)) (lf 3228003)) (node (node (lf 1026919682631049348) (lf 8855364983772758523934) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1786062) (lf 1157552658589745188) (lf 1786062) (lf 1786062)) (node (lf 9150688575524852891828) (lf 137453047332946) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 711654507528044572))) (node (node (node (lf 110511187435657) (lf 6420151563962208682000) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 135804116164807) (lf 9224110701968642834440) (lf 135804116164807) (lf 135804116164807)) (lf 1056889)) (node (node (lf 82209907429036952849072140) (lf 7895963151853741735960) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16845856923) (lf 9150512912042392404040) (lf 16845856923) (lf 16845856923)) (node (lf 6376087583) (lf 135249326424076) (lf 6376087583) (lf 6376087583)) (lf 3309863)) (node (node (lf 6241624093) (lf 9371909845535072895004) (lf 6241624093) (lf 6241624093)) (node (lf 14295867525) (lf 891801246301208588) (lf 14295867525) (lf 14295867525)) (node (lf 9150666052579048063176) (lf 9224119724561060380708) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277175)) (node (node (lf 1035923583082487942) (lf 8855220874082240544808) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14966972615) (lf 1107976778603741222) (lf 14966972615) (lf 14966972615)) (lf 135805995245751) (lf 837756396606275614))) (node (node (node (lf 42332338626571) (lf 7379409277394614468624) (lf 42332338626571) (lf 42332338626571)) (node (lf 7852171301) (lf 7896044233139708969014) (lf 7852171301) (lf 7852171301)) (node (lf 8120901657) (lf 9224416946743304585224) (lf 8120901657) (lf 8120901657)) (lf 3416479)) (node (node (lf 151736094523416) (lf 8043618169236979400728) (lf 151736094523416) (lf 151736094523416)) (node (lf 16980091053) (lf 8855401038958056620110) (lf 16980091053) (lf 16980091053)) (node (lf 1056857) (lf 9224110705267177717774) (lf 1056857) (lf 1056857)) (lf 3473729)) (node (node (lf 86441664369572614550798350) (lf 6862972508620426952734) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 113812943986823) (lf 1157533965415399438) (lf 113812943986823) (lf 113812943986823)) (node (lf 1648386739964330030) (lf 7748524314949199642662) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3416479)) (node (node (lf 101716168335497) (lf 9150422822457658785832) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174948557) (lf 1157552661676752978) (lf 16174948557) (lf 16174948557)) (lf 113643749955257345633878072) (lf 1144006672785104936)))) (node (node (node (node (lf 1204359) (lf 837769590745808950) (lf 1204359) (lf 1204359)) (node (lf 1351112876781576204) (lf 9372026947921477763116) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 981902380739747986) (lf 1157560360539963508) (lf 981902380739747986) (lf 981902380739747986)) (lf 67627146502203)) (node (node (lf 7527046286980976582788) (lf 7896134284241535614992) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135252279746726) (lf 9150566945342316298294) (lf 135252279746726) (lf 135252279746726)) (node (lf 14967070875) (lf 6125057699778824273932) (lf 14967070875) (lf 14967070875)) (lf 3490065)) (node (node (lf 32437673631771) (lf 9371657643955939688476) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 9372081016405773746266) (lf 516153) (lf 516153)) (node (lf 1892581) (lf 7748371185964799000602) (lf 1892581) (lf 1892581)) (lf 3359063)) (node (node (lf 160531650773029) (lf 7527109338470707314718) (lf 160531650773029) (lf 160531650773029)) (node (lf 128107668906183) (lf 1157552657918656538) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905641320661) (lf 9076843028238220197958) (lf 136905641320661) (lf 136905641320661)) (lf 1134986279256612880))) (node (node (node (lf 22541666230281) (lf 1144030862041055299) (lf 22541666230281) (lf 22541666230281)) (node (lf 855780697969049742) (lf 9298086850338686091310) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 65426781003847) (lf 9224011622776840503304) (lf 65426781003847) (lf 65426781003847)) (lf 1153060609204125884)) (node (node (lf 96217938911367) (lf 6862900447727854010392) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 14832853197) (lf 9002902897670079692812) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 120409073901723) (lf 7822257242551085383708) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105521) (lf 1044923633363648520) (lf 2105521) (lf 2105521)) (node (lf 1108013067185733798) (lf 127553684439066) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3211631)) (node (node (lf 161631833489447) (lf 8855401012569777553438) (lf 161631833489447) (lf 161631833489447)) (node (lf 1712333) (lf 1157559255659610148) (lf 1712333) (lf 1712333)) (lf 69827109511255) (lf 819740898585133084))) (node (node (node (lf 7379382255801213173892) (lf 5829873768000938803216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879653521) (lf 9371864822732938641460) (lf 11879653521) (lf 11879653521)) (node (lf 1108007568621101266) (lf 9076545756577952743432) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2105593)) (node (node (lf 97316510998665) (lf 7822230218754297856024) (lf 97316510998665) (lf 97316510998665)) (node (lf 8389107771) (lf 9150548940839411433544) (lf 8389107771) (lf 8389107771)) (node (lf 14967070935) (lf 6125012664882062114830) (lf 14967070935) (lf 14967070935)) (lf 3457325)) (node (node (lf 990895282853224602) (lf 9371927859933582409756) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 116561924391044) (lf 1157552656979132428) (lf 116561924391044) (lf 116561924391044)) (node (lf 9150666052579047833768) (lf 9224263839749136498724) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408249)) (node (node (lf 22542605918217) (lf 9150395800859894513704) (lf 22542605918217) (lf 22542605918217)) (node (lf 999913480378695822) (lf 1157540566243360838) (lf 999913480378695822) (lf 999913480378695822)) (lf 135805189939383) (lf 1080950779504255006))) (node (node (node (lf 42333143965709) (lf 8855148803294062952464) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036562613) (lf 7896107283534492270646) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384921) (lf 6051171644292049518604) (lf 14564384921) (lf 14564384921)) (lf 3547567)) (node (node (lf 3691241497) (lf 8855401009271242670104) (lf 3691241497) (lf 3691241497)) (node (lf 8523341883) (lf 9150666037728258162766) (lf 8523341883) (lf 8523341883)) (node (lf 1827033) (lf 7748524301755060109326) (lf 1827033) (lf 1827033)) (lf 3162439)) (node (node (lf 855771900802187406) (lf 6715425577628246376478) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 127008023109831) (lf 1157552657113350158) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663492272) (lf 9076689888258703278118) (lf 140753663492272) (lf 140753663492272)) (lf 3359103)) (node (node (lf 128104984289445) (lf 9371846801737359360040) (lf 128104984289445) (lf 128104984289445)) (node (lf 16174948497) (lf 1157560358258262098) (lf 16174948497) (lf 16174948497)) (lf 136905775456473) (lf 918828887084392492)))) (node (node (node (node (lf 1122437) (lf 1144014369366499382) (lf 1122437) (lf 1122437)) (node (lf 12684992677) (lf 7600878309163263246382) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 6051162634893771505672) (lf 1744981) (lf 1744981)) (lf 1144052860663513306)) (node (node (lf 25840603766799) (lf 9372062961325334003728) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 9298239977124063477814) (lf 3825655833) (lf 3825655833)) (node (lf 16846119067) (lf 90169349013516) (lf 16846119067) (lf 16846119067)) (lf 3227925)) (node (node (lf 50031738724379) (lf 8043555121041219354652) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564857) (lf 9372081032898448162936) (lf 1564857) (lf 1564857)) (node (lf 16443580645) (lf 91269800181786) (lf 16443580645) (lf 16443580645)) (lf 3408225)) (node (node (lf 95119098552453) (lf 8043618172535514284062) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638143177) (lf 1107974029354909722) (lf 15638143177) (lf 15638143177)) (node (lf 139104933028021) (lf 137452242026566) (lf 139104933028021) (lf 139104933028021)) (lf 810731500307120152))) (node (node (node (lf 1188972293469110281) (lf 1135039055815114819) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 3288702993) (lf 9371909855430677545006) (lf 3288702993) (lf 3288702993)) (node (lf 7986733143) (lf 84671522357256) (lf 7986733143) (lf 7986733143)) (lf 1153061709118619870)) (node (node (lf 783713206245908614) (lf 8043492068447412797464) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 16980353237) (lf 115458116829196) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 981886983952629915) (lf 9150422815860589019164) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 680003) (lf 1157559253780561928) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 135250265948186) (lf 62129453998121) (lf 62129453998121)) (lf 3408241)) (node (node (lf 127005338443943) (lf 9150566932148176764958) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832738445) (lf 945847192018108454) (lf 14832738445) (lf 14832738445)) (lf 1684415537923153974) (lf 981870486714081308))) (node (node (node (lf 7379454317793767399556) (lf 6862891436130552741904) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 168229171806260) (lf 8855392017465150701620) (lf 168229171806260) (lf 168229171806260)) (node (lf 1777753) (lf 9002902895471056437256) (lf 1777753) (lf 1777753)) (lf 3219847)) (node (node (lf 7674638256168252850312) (lf 6863008534118911098904) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107381) (lf 9372062992111659581512) (lf 12685107381) (lf 12685107381)) (node (lf 14967038159) (lf 84671925010446) (lf 14967038159) (lf 14967038159)) (lf 3309875)) (node (node (lf 2080595983) (lf 6715371534432717832222) (lf 2080595983) (lf 2080595983)) (node (lf 1630279) (lf 1107974028415385612) (lf 1630279) (lf 1630279)) (node (lf 7584178255) (lf 9224317882944665042980) (lf 7584178255) (lf 7584178255)) (lf 3506553)) (node (node (lf 57727649128457) (lf 7896026211044618059816) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583965257) (lf 17248600134) (lf 7583965257) (lf 7583965257)) (lf 9150697582724241866934) (lf 783718698635870248))) (node (node (node (lf 9887797121270329483274) (lf 6715398548333900709904) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1499191) (lf 9371864823832450269238) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 8559928838321111941132) (lf 16711885001) (lf 16711885001)) (lf 3326217)) (node (node (lf 152837887868952) (lf 6346391615862070296604) (lf 152837887868952) (lf 152837887868952)) (node (lf 4228243487) (lf 9372081009808703979598) (lf 4228243487) (lf 4228243487)) (node (lf 1810649) (lf 9224263827654508593166) (lf 1810649) (lf 1810649)) (lf 3293511)) (node (node (lf 999903581619609742) (lf 7896017198347805163550) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 963883583378350214) (lf 1157559254183215118) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16846332147) (lf 9224317884044176670758) (lf 16846332147) (lf 16846332147)) (lf 684626312694005776)) (node (node (lf 6789194545579406164104) (lf 9150512894450206359592) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1522263958689046594) (lf 17248878696) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 9445854497302006923448) (lf 918829986596020270)))) (node (node (node (node (lf 9597689991) (lf 954876376337989699) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 9297996778346138517550) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 8559919828922833928200) (lf 16443416787) (lf 16443416787)) (lf 1144052310303523002)) (node (node (lf 43433863667727) (lf 6346382606463792283672) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 9372080996614564446262) (lf 8120639529) (lf 8120639529)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (lf 3162391)) (node (node (lf 10404224882845128286218) (lf 8855247889082935050268) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1548473) (lf 1157503178686709768) (lf 1548473) (lf 1548473)) (node (lf 16443547813) (lf 7748524308352129875994) (lf 16443547813) (lf 16443547813)) (lf 3514795)) (node (node (lf 125906229502117) (lf 9371783745845017919518) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698537165) (lf 747687708901818404) (lf 14698537165) (lf 14698537165)) (node (lf 139104664330421) (lf 9076843034835289964626) (lf 139104664330421) (lf 139104664330421)) (lf 1080947480969371672))) (node (node (node (lf 110510650499207) (lf 1144052852273938499) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703057) (lf 9372062977818008420398) (lf 7583703057) (lf 7583703057)) (node (lf 135804250415315) (lf 7305649318299359805448) (lf 135804250415315) (lf 135804250415315)) (lf 1153061708849987774)) (node (node (lf 927837191354310790) (lf 6420223625954293252120) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685107355) (lf 9372026955618059157562) (lf 12685107355) (lf 12685107355)) (node (lf 16980353181) (lf 127552744914956) (lf 16980353181) (lf 16980353181)) (lf 3162407)) (node (node (lf 1946378253) (lf 7896107269240841109532) (lf 1946378253) (lf 1946378253)) (node (lf 15369674953) (lf 725164211797442572) (lf 15369674953) (lf 15369674953)) (node (lf 136905372803273) (lf 7748380198661611896868) (lf 136905372803273) (lf 136905372803273)) (lf 3277173)) (node (node (lf 127005875364007) (lf 9372080983420424912926) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302181903) (lf 11141390374) (lf 5302181903) (lf 5302181903)) (lf 140204444672215) (lf 756691603313459230))) (node (node (node (lf 1197971795471335435) (lf 6346391609265000529936) (lf 1197971795471335435) (lf 1197971795471335435)) (node (lf 1482805) (lf 9298239976024551850036) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 9076743914961557405704) (lf 5973401625) (lf 5973401625)) (lf 3293443)) (node (node (lf 3557007385) (lf 8855256894083166552088) (lf 3557007385) (lf 3557007385)) (node (lf 12685058221) (lf 9372062994310682837068) (lf 12685058221) (lf 12685058221)) (node (lf 14966972575) (lf 7748371179367729233934) (lf 14966972575) (lf 14966972575)) (lf 3350935)) (node (node (lf 52231030431771) (lf 8043537107742221467678) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762355195970) (lf 738678859104550926) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 7583948847) (lf 135250937036836) (lf 7583948847) (lf 7583948847)) (lf 3244411)) (node (node (lf 101716168335525) (lf 7379535391378320605224) (lf 101716168335525) (lf 101716168335525)) (node (lf 14027448521) (lf 1157560357452955718) (lf 14027448521) (lf 14027448521)) (lf 66528440393833) (lf 918826688061136936))) (node (node (node (lf 112711552868493) (lf 7527091316375616405520) (lf 112711552868493) (lf 112711552868493)) (node (lf 7986405415) (lf 9298086854736732602422) (lf 7986405415) (lf 7986405415)) (node (lf 67626072694811) (lf 6051225687487578062860) (lf 67626072694811) (lf 67626072694811)) (lf 3260685)) (node (node (lf 204809) (lf 6862900449926877265948) (lf 204809) (lf 204809)) (node (lf 12819325087) (lf 9298140915524447191126) (lf 12819325087) (lf 12819325087)) (node (lf 1777873) (lf 9224317870850037137422) (lf 1777873) (lf 1777873)) (lf 3539273)) (node (node (lf 270361) (lf 7379517371482252951582) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 738678859909857306) (lf 1646665) (lf 1646665)) (node (lf 16846315731) (lf 137450094542886) (lf 16846315731) (lf 16846315731)) (lf 783705504496336912)) (node (node (lf 8560118009301034123400) (lf 9150548923247225389096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 118211795902611) (lf 1157560359734657128) (lf 118211795902611) (lf 118211795902611)) (lf 69827377979483) (lf 1144009971319988270))))) (node (node (node (node (node (lf 17314627594) (lf 1116991671687995444) (lf 17314627594) (lf 17314627594)) (node (lf 1523886) (lf 9372080988917983051816) (lf 1523886) (lf 1523886)) (node (lf 120410953375891) (lf 17248993398) (lf 120410953375891) (lf 120410953375891)) (lf 69827243630683)) (node (node (lf 918820095555379332) (lf 7527172381168909221904) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 104465954168998) (lf 9150548930943806783542) (lf 104465954168998) (lf 104465954168998)) (node (lf 14832853147) (lf 9002704739286475030540) (lf 14832853147) (lf 14832853147)) (lf 3408145)) (node (node (lf 972878685320454280) (lf 8855148809891132719132) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819226783) (lf 9372062999808240975958) (lf 12819226783) (lf 12819226783)) (node (lf 9445732885817342951584) (lf 137448483930126) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3277139)) (node (node (lf 1319057) (lf 9297978755151535980574) (lf 1319057) (lf 1319057)) (node (lf 14564270279) (lf 945844442769276954) (lf 14564270279) (lf 14564270279)) (node (lf 68727329169461) (lf 9076743949046417866822) (lf 68727329169461) (lf 68727329169461)) (lf 963849490866397200))) (node (node (node (lf 13356032135) (lf 1144027563506122819) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 7896134300734210031662) (lf 11745419407) (lf 11745419407)) (node (lf 5973401683) (lf 8559928836122088685576) (lf 5973401683) (lf 5973401683)) (lf 14020102025498824769596)) (node (node (lf 96216999387271) (lf 6198817661073102192664) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622839) (lf 8043708259921224646714) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 7748524300655548481548) (lf 6241755165) (lf 6241755165)) (lf 3244315)) (node (node (lf 120407060603027) (lf 8855256896282189807644) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515681) (lf 1157533965012746248) (lf 1515681) (lf 1515681)) (node (lf 16577781959) (lf 9224263834251578359834) (lf 16577781959) (lf 16577781959)) (lf 3260771)) (node (node (lf 1368103) (lf 9371873817837565493278) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 11007172644) (lf 1679437) (lf 1679437)) (node (lf 9298262528114529304756) (lf 134155988795496) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 756690503801831452))) (node (node (node (lf 110512261177481) (lf 6715299469142098378768) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686313) (lf 9297996781644673400884) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068487) (lf 7305658325498614562824) (lf 135804653068487) (lf 135804653068487)) (lf 1056881)) (node (node (lf 82209907429036952849072136) (lf 7379481339386699038744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 9298086864632337252424) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523604055) (lf 137448349712396) (lf 8523604055) (lf 8523604055)) (lf 3326247)) (node (node (lf 85837127663781805736280076) (lf 8855419025868775440412) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369609349) (lf 945844441829752844) (lf 15369609349) (lf 15369609349)) (node (lf 9150666052579048063144) (lf 7748524313849688014884) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309943)) (node (node (lf 1035927981128999046) (lf 9150368779262130241576) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893165199) (lf 1157560355305472038) (lf 13893165199) (lf 13893165199)) (lf 140204310323415) (lf 927828389891956766))) (node (node (node (lf 24740957888523) (lf 7526983229984559317008) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025317) (lf 8043618185729653817398) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564384981) (lf 134149546344456) (lf 14564384981) (lf 14564384981)) (lf 3449251)) (node (node (lf 151738242007064) (lf 7896107267041817853976) (lf 151738242007064) (lf 151738242007064)) (node (lf 4228341815) (lf 9150548944137946316878) (lf 4228341815) (lf 4228341815)) (node (lf 729121) (lf 7748380186566983991310) (lf 729121) (lf 729121)) (lf 3506497)) (node (node (lf 122606218076303) (lf 7600842271570151194654) (lf 122606218076303) (lf 122606218076303)) (node (lf 127008023060679) (lf 945844441963970574) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161131920359472) (lf 8560181054193896308774) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3473789)) (node (node (lf 128105521160359) (lf 7600959370658021179432) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432081) (lf 14094180434) (lf 14027432081) (lf 14027432081)) (lf 136905775554793) (lf 783720897659125804)))) (node (node (node (node (lf 9798992004) (lf 927841584031490102) (lf 9798992004) (lf 9798992004)) (node (lf 11068316686594672459788) (lf 9298276000423524368428) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089988771796639890) (lf 1157562559563251828) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 13946306040904549089338)) (node (node (lf 1171471) (lf 8855401004873196158992) (lf 1171471) (lf 1171471)) (node (lf 1107989974287311014) (lf 9298140897932261146678) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846119123) (lf 7305649320498383061004) (lf 16846119123) (lf 16846119123)) (lf 3522833)) (node (node (lf 50029859676187) (lf 7379454319987958022172) (lf 50029859676187) (lf 50029859676187)) (node (lf 516145) (lf 9298276037806919712880) (lf 516145) (lf 516145)) (node (lf 1990885) (lf 90170288537626) (lf 1990885) (lf 1990885)) (lf 3490139)) (node (node (lf 160532187643941) (lf 7600896314765679738910) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595147913) (lf 10805788698) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104664576213) (lf 9224416980828165046342) (lf 139104664576213) (lf 139104664576213)) (lf 1143993478645571600))) (node (node (node (lf 40133852274697) (lf 1080981565829988419) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 9371873826633658515502) (lf 3288719405) (lf 3288719405)) (node (lf 5839151175) (lf 6125012661583527231496) (lf 5839151175) (lf 5839151175)) (lf 8523833463)) (node (node (lf 113810124955783) (lf 7379409281792660979736) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416524441) (lf 9298122885732774887482) (lf 12416524441) (lf 12416524441)) (node (lf 16980353243) (lf 9076689873965052117004) (lf 16980353243) (lf 16980353243)) (lf 3408159)) (node (node (lf 120409073868947) (lf 7896044218846057807900) (lf 120409073868947) (lf 120409073868947)) (node (lf 2105505) (lf 1157552656710696968) (lf 2105505) (lf 2105505)) (node (lf 1908841) (lf 9003056027753991962650) (lf 1908841) (lf 1908841)) (lf 3244399)) (node (node (lf 161631833538599) (lf 9298122870339612098590) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027432077) (lf 1107975679092113444) (lf 14027432077) (lf 14027432077)) (lf 69827109511223) (lf 837755297094647836))) (node (node (node (lf 7379454313395251101828) (lf 6198808649475800924176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16174686377) (lf 7822347327737772490804) (lf 16174686377) (lf 16174686377)) (node (lf 1108004270019068102) (lf 7748524298456525225992) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2105585)) (node (node (lf 6493974569610265067656) (lf 7896017195049270280216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 9371909869724328706120) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 7305604285601620901902) (lf 14967070927) (lf 14967070927)) (lf 3162419)) (node (node (lf 8117414157133615939724) (lf 9372026939125384740892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358017413252) (lf 10805673996) (lf 125358017413252) (lf 125358017413252)) (node (lf 9150666052578913616040) (lf 8560235096289913225252) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424633)) (node (node (lf 57727112241189) (lf 9371756729744811786280) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465169) (lf 1044943976006484038) (lf 5436465169) (lf 5436465169)) (lf 9372063017957968363734) (lf 1116979577060089886))) (node (node (node (lf 42334217707533) (lf 6420223621556246741008) (lf 42334217707533) (lf 42334217707533)) (node (lf 134152768102564) (lf 8855337975369133785142) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564368585) (lf 6124958620587021942796) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 5838725145) (lf 9371909843336049639448) (lf 5838725145) (lf 5838725145)) (node (lf 4228309039) (lf 9372026966613175435342) (lf 4228309039) (lf 4228309039)) (node (lf 1827025) (lf 108861181181966) (lf 1827025) (lf 1827025)) (lf 3211591)) (node (node (lf 999887088878043278) (lf 6862999530218191224862) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 118211393151111) (lf 10805690382) (lf 118211393151111) (lf 118211393151111)) (node (lf 140753663295664) (lf 8560235097389424853030) (lf 140753663295664) (lf 140753663295664)) (lf 3383707)) (node (node (lf 101716168319113) (lf 9371864816135868874792) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728595) (lf 1126015366369067090) (lf 1728595) (lf 1728595)) (lf 136905641238745) (lf 954857684640227372)))) (node (node (node (node (lf 11074117765) (lf 954865381221621818) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 7896026214343152943150) (lf 11611185293) (lf 11611185293)) (node (lf 7852433491) (lf 6124949611188743929864) (lf 7852433491) (lf 7852433491)) (lf 1144052860663513274)) (node (node (lf 43432789811215) (lf 9372080975723843518480) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825639449) (lf 9372026953419035902006) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 9002749775282748817420) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277077)) (node (node (lf 32437673615371) (lf 7600842270470639566876) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564849) (lf 141300532297761) (lf 1564849) (lf 1564849)) (node (lf 1908965) (lf 9002758790178584969242) (lf 1908965) (lf 1908965)) (lf 3440993)) (node (node (lf 125905692598437) (lf 8855274911780210950174) (lf 125905692598437) (lf 125905692598437)) (node (lf 14564270217) (lf 1107970179386490906) (lf 14564270217) (lf 14564270217)) (node (lf 136905641074869) (lf 9224480031222948347974) (lf 136905641074869) (lf 136905641074869)) (lf 837753098071392280))) (node (node (node (lf 1188989885655154697) (lf 1144046255204073539) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7583703085) (lf 9150666020136072118318) (lf 7583703085) (lf 7583703085)) (node (lf 7986667591) (lf 9002704737087451774984) (lf 7986667591) (lf 7986667591)) (lf 1153061709118619838)) (node (node (lf 927828394321764486) (lf 8855148807692109463576) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4094124059) (lf 9298140900131284402234) (lf 4094124059) (lf 4094124059)) (node (lf 14832803997) (lf 9002956940865608237068) (lf 14832803997) (lf 14832803997)) (lf 3260709)) (node (node (lf 981886983818403986) (lf 9297996768450533867548) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295867593) (lf 1125988426656464904) (lf 14295867593) (lf 14295867593)) (node (lf 66527500509225) (lf 137449289236506) (lf 66527500509225) (lf 66527500509225)) (lf 3441009)) (node (node (lf 127005875314855) (lf 9298140884738121613342) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027432077) (lf 1157540564095877158) (lf 14027432077) (lf 14027432077)) (lf 1684412239320891446) (lf 1116978477548462108))) (node (node (node (lf 1006739467) (lf 7379400270195359711248) (lf 1006739467) (lf 1006739467)) (node (lf 20535754804) (lf 9298113875234985246772) (lf 20535754804) (lf 20535754804)) (node (lf 5973401685) (lf 9076689871766028861448) (lf 5973401685) (lf 5973401685)) (lf 3227907)) (node (node (lf 7674638256168252833928) (lf 7379517368183718068248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107373) (lf 9372081006510169096264) (lf 12685107373) (lf 12685107373)) (node (lf 17114587351) (lf 9002704740385986658318) (lf 17114587351) (lf 17114587351)) (lf 3326259)) (node (node (lf 4228112411) (lf 6862945487022662680606) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 1125988426924900364) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584178223) (lf 127554355527716) (lf 7584178223) (lf 7584178223)) (lf 3539321)) (node (node (lf 89464347826477860678582280) (lf 8855256902879259574312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5436416017) (lf 1098987171535028294) (lf 5436416017) (lf 5436416017)) (lf 9372063017957162926262) (lf 810740296400142376))) (node (node (node (lf 9887797121271134789642) (lf 7379481334988652527632) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 466999) (lf 7896134305132256542774) (lf 466999) (lf 466999)) (node (lf 14564270233) (lf 78074720927756) (lf 14564270233) (lf 14564270233)) (lf 3391755)) (node (node (lf 152837888065560) (lf 6420178592157042720796) (lf 152837888065560) (lf 152837888065560)) (node (lf 8523341855) (lf 9298239993616737894484) (lf 8523341855) (lf 8523341855)) (node (lf 1810641) (lf 8560235084195285319694) (lf 1810641) (lf 1810641)) (lf 3342663)) (node (node (lf 1318945) (lf 8043591150937750011934) (lf 1318945) (lf 1318945)) (node (lf 1035941177416278150) (lf 1107974028549603342) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443662547) (lf 127554489745446) (lf 16443662547) (lf 16443662547)) (lf 702640711203520528)) (node (node (lf 8560118009301034123428) (lf 9298086847040151207976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1522266157712302146) (lf 1099005863232700520) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9445854496202495295672) (lf 963865983540813870)))) (node (node (node (node (lf 11208302727) (lf 963883575726948419) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 9371783754641110941742) (lf 3154436111) (lf 3154436111)) (node (lf 16443449557) (lf 76974940848136) (lf 16443449557) (lf 16443449557)) (lf 2072701)) (node (node (lf 9961593097067841052682) (lf 6715317487938654404632) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 8043681238323460374586) (lf 8120639513) (lf 8120639513)) (node (lf 6241869853) (lf 91268860657676) (lf 6241869853) (lf 6241869853)) (lf 3211543)) (node (node (lf 10404368998033204142090) (lf 9297969746852769595420) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 1548465) (lf 725164211529007112) (lf 1548465) (lf 1548465)) (node (lf 1876133) (lf 8560181047596826542106) (lf 1876133) (lf 1876133)) (lf 3539297)) (node (node (lf 1026919682631073957) (lf 7896107270340352737310) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 14631420108) (lf 891802896977936420) (lf 14631420108) (lf 14631420108)) (node (lf 9298276040563618513108) (lf 9224416987425234813010) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1116976278525206552))) (node (node (node (lf 110512261111943) (lf 5756068777307456864272) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702701) (lf 9372080992216517935150) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415303) (lf 7748371176069194350600) (lf 135804250415303) (lf 135804250415303)) (lf 2105473)) (node (node (lf 1187857) (lf 6641584554839210524696) (lf 1187857) (lf 1187857)) (node (lf 16845873339) (lf 9372080998813587701818) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 9003056020057410568204) (lf 1826911) (lf 1826911)) (lf 3211559)) (node (node (lf 4093878299) (lf 9371864809538799108124) (lf 4093878299) (lf 4093878299)) (node (lf 14295834757) (lf 738678858970333196) (lf 14295834757) (lf 14295834757)) (node (lf 136905372803241) (lf 91270471270436) (lf 136905372803241) (lf 136905372803241)) (lf 3342709)) (node (node (lf 127005338427527) (lf 7379481348182792060968) (lf 127005338427527) (lf 127005338427527)) (node (lf 14027448519) (lf 17248337958) (lf 14027448519) (lf 14027448519)) (lf 140204444672183) (lf 783713201077731358))) (node (node (node (lf 1155085) (lf 6641539514444890226704) (lf 1155085) (lf 1155085)) (node (lf 434213) (lf 9372026952319524274228) (lf 434213) (lf 434213)) (node (lf 5973385241) (lf 127552476479496) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 5704491033) (lf 9150404799263056248856) (lf 5704491033) (lf 5704491033)) (node (lf 12685058205) (lf 9372081008709192351820) (lf 12685058205) (lf 12685058205)) (node (lf 17114587295) (lf 90169483231246) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 4228112399) (lf 7527046288075924013086) (lf 4228112399) (lf 4228112399)) (node (lf 1468220762757849154) (lf 747686058359308302) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 8523702351) (lf 137449960325156) (lf 8523702351) (lf 8523702351)) (lf 3277179)) (node (node (lf 92919941079177) (lf 7600896320263237877800) (lf 92919941079177) (lf 92919941079177)) (node (lf 16174948559) (lf 1126008769299300422) (lf 16174948559) (lf 16174948559)) (lf 113643749955258445950943288) (lf 954855485616971816))) (node (node (node (lf 95118293049477) (lf 7896026197850478526480) (lf 95118293049477) (lf 95118293049477)) (node (lf 974903) (lf 9371873831031705026614) (lf 974903) (lf 974903)) (node (lf 12765696389844770185298) (lf 6125012663782550487052) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 3293453)) (node (node (lf 101165808427144) (lf 7526983236581629083676) (lf 101165808427144) (lf 101165808427144)) (node (lf 17114325179) (lf 9371927891819419615318) (lf 17114325179) (lf 17114325179)) (node (lf 2105561) (lf 127552879132686) (lf 2105561) (lf 2105561)) (lf 3391821)) (node (node (lf 270353) (lf 7896026205547059920926) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 747686059164614682) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007157) (lf 9076897053841562697766) (lf 2007157) (lf 2007157)) (lf 810727102260609040)) (node (node (lf 8560118009301034107016) (lf 9371909852132142661672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 133605361361107) (lf 1157562558757945448) (lf 133605361361107) (lf 133605361361107)) (lf 69827377979451) (lf 837768491234181172))))) (node (node (node (node (node (lf 1106053) (lf 1135006070465912884) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 16778535034) (lf 133605361344659) (lf 133605361344659)) (lf 69827243630651)) (node (node (lf 918828891648401540) (lf 7896107262643771342864) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1107989974287311014) (lf 9298122883533751631926) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14967070931) (lf 9076491715581447454732) (lf 14967070931) (lf 14967070931)) (lf 3440913)) (node (node (lf 1269787) (lf 9150296715071022415900) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 9372081014206750490710) (lf 17114325167) (lf 17114325167)) (node (lf 876611) (lf 9076897040647423164430) (lf 876611) (lf 876611)) (lf 3293523)) (node (node (lf 1351717) (lf 9371765731446508404766) (lf 1351717) (lf 1351717)) (node (lf 15638012103) (lf 1157540563290570778) (lf 15638012103) (lf 15638012103)) (node (lf 1675405039931916340) (lf 127556637229126) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 1080943082922860560))) (node (node (node (lf 891803995215036551) (lf 1117009263874179139) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12819226767) (lf 8855364992568851546158) (lf 12819226767) (lf 12819226767)) (node (lf 5973401671) (lf 78074452492296) (lf 5973401671) (lf 5973401671)) (lf 1153060609606975708)) (node (node (lf 113809185431687) (lf 6641539518842936737816) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416622761) (lf 9150512904345811009594) (lf 12416622761) (lf 12416622761)) (node (lf 8389369885) (lf 8560181039900245147660) (lf 8389369885) (lf 8389369885)) (lf 3277083)) (node (node (lf 102815008776339) (lf 9150404801462079504412) (lf 102815008776339) (lf 102815008776339)) (node (lf 2105529) (lf 945844441561317384) (lf 2105529) (lf 2105529)) (node (lf 16577781927) (lf 8560235090792355086362) (lf 16577781927) (lf 16577781927)) (lf 3309923)) (node (node (lf 1324087980348211239) (lf 8043735266125826129950) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1495245659191222284) (lf 17248321572) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 9298276040562678857908) (lf 9224480049914646020200) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 774704902311346204))) (node (node (node (lf 110512261243017) (lf 7895891089861657165840) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686289) (lf 7822320306140008218676) (lf 11879686289) (lf 11879686289)) (node (lf 9076798002144061571270) (lf 7748380183268449107976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105599)) (node (node (lf 82209907429036952849055752) (lf 6715425574329711493144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 9371873840927309676616) (lf 4094124085) (lf 4094124085)) (node (lf 6375989279) (lf 9224470992137856385036) (lf 6375989279) (lf 6375989279)) (lf 3424553)) (node (node (lf 846764701413228684) (lf 9150566931048665137180) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15369674885) (lf 1157540562351046668) (lf 15369674885) (lf 15369674885)) (node (lf 8855486620552901755048) (lf 108862657576996) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342711)) (node (node (lf 1035927981531652230) (lf 9371729708147047514152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972559) (lf 1157562554328760358) (lf 14966972559) (lf 14966972559)) (lf 140204310323383) (lf 954849988058832926))) (node (node (node (lf 42333143932939) (lf 7895918111459421437968) (lf 42333143932939) (lf 42333143932939)) (node (lf 103366442524836) (lf 8855274924974350483510) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564384969) (lf 135249057988616) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 151738242203672) (lf 9371864807339775852568) (lf 151738242203672) (lf 151738242203672)) (node (lf 4228341807) (lf 9298122896727891165262) (lf 4228341807) (lf 4228341807)) (node (lf 106390194915959185433296928) (lf 91268994875406) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881)) (node (node (lf 122608365592731) (lf 8043564129339985739806) (lf 122608365592731) (lf 122608365592731)) (node (lf 118210990497927) (lf 1157540562485264398) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789224625) (lf 108862791794726) (lf 132506789224625) (lf 132506789224625)) (lf 3506557)) (node (node (lf 128104447402121) (lf 7896107275837910876200) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948553) (lf 17248698450) (lf 16174948553) (lf 16174948553)) (lf 136905775554777) (lf 810742495423397932)))) (node (node (node (node (lf 9463472261) (lf 963870381587324982) (lf 9463472261) (lf 9463472261)) (node (lf 11879686309) (lf 9372062976718496792620) (lf 11879686309) (lf 11879686309)) (node (lf 1089990970819895442) (lf 1126035157578367094) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 139105067032763)) (node (node (lf 17043571204107) (lf 9372026932528314974224) (lf 17043571204107) (lf 17043571204107)) (node (lf 135252682399910) (lf 9371927874227233570870) (lf 135252682399910) (lf 135252682399910)) (node (lf 14698569883) (lf 7748371178268217606156) (lf 14698569883) (lf 14698569883)) (lf 3178773)) (node (node (lf 32437539397643) (lf 6715389547731715719196) (lf 32437539397643) (lf 32437539397643)) (node (lf 96718788214909369626001440) (lf 9372063014101892137072) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990887) (lf 9076536759274302636058) (lf 1990887) (lf 1990887)) (lf 3318163)) (node (node (lf 160532187676709) (lf 7822257243650597011486) (lf 160532187676709) (lf 160532187676709)) (node (lf 15638077641) (lf 17248239642) (lf 15638077641) (lf 15638077641)) (node (lf 134706483601589) (lf 134153707094086) (lf 134706483601589) (lf 134706483601589)) (lf 702645109250031640))) (node (node (node (lf 40134926016521) (lf 1117012562409111619) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288719377) (lf 8855401021365870575662) (lf 3288719377) (lf 3288719377)) (node (lf 7986667603) (lf 7748326140072920563720) (lf 7986667603) (lf 7986667603)) (lf 8523800671)) (node (node (lf 113811198697607) (lf 7526983234382605828120) (lf 113811198697607) (lf 113811198697607)) (node (lf 16711622825) (lf 9371909862027747311674) (lf 16711622825) (lf 16711622825)) (node (lf 14832853149) (lf 9224263826554996965388) (lf 14832853149) (lf 14832853149)) (lf 3490079)) (node (node (lf 837756402579759250) (lf 8043618171436002656284) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9445588753034933305504) (lf 10805641224) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 9076843004048964386842) (lf 66528037642313) (lf 66528037642313)) (lf 3260783)) (node (node (lf 100617059377319) (lf 9371909846634584522782) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810637) (lf 891803996489564198) (lf 1810637) (lf 1810637)) (lf 66528440148023) (lf 918820090991370268))) (node (node (node (lf 7379454317793297612932) (lf 6420169578360718196752) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686353) (lf 9150512901047276126260) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621101254) (lf 8560181037701221892104) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 8855247886883911794712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107757) (lf 9298239987019668127816) (lf 8389107757) (lf 8389107757)) (node (lf 17114587355) (lf 7748326143371455447054) (lf 17114587355) (lf 17114587355)) (lf 3195187)) (node (node (lf 990895282853224588) (lf 9372080982320913285148) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 125358554284164) (lf 17248124940) (lf 125358554284164) (lf 125358554284164)) (node (lf 1007723) (lf 115459727441956) (lf 1007723) (lf 1007723)) (lf 3449251)) (node (node (lf 57727112241161) (lf 7379517376979811090472) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965261) (lf 1157552660871446598) (lf 7583965261) (lf 7583965261)) (lf 9372063017957968363702) (lf 1134993975838007326))) (node (node (node (lf 42334217805837) (lf 6715371526736136437776) (lf 42334217805837) (lf 42334217805837)) (node (lf 134153036538020) (lf 9150485880549023481910) (lf 134153036538020) (lf 134153036538020)) (node (lf 16711885013) (lf 7305550241306580729868) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 5838921753) (lf 9372026936926361485336) (lf 5838921753) (lf 5838921753)) (node (lf 4228309023) (lf 9298276019115222040654) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 9002902898769591320590) (lf 2105567) (lf 2105567)) (lf 3227975)) (node (node (lf 999903581619609754) (lf 7600869293167915466782) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 127007486173319) (lf 17248141326) (lf 127007486173319) (lf 127007486173319)) (node (lf 1153054011328954544) (lf 115459861659686) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3506559)) (node (node (lf 128105521160357) (lf 7896134297435675148328) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033618231379) (lf 1157562557281550418) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302812360920) (lf 819750794189783086)))) (node (node (node (node (lf 1155205) (lf 1080973869248479299) (lf 1155205) (lf 1155205)) (node (lf 12684992653) (lf 9150404811357684154414) (lf 12684992653) (lf 12684992653)) (node (lf 14564368595) (lf 7305541231908302716936) (lf 14564368595) (lf 14564368595)) (lf 1144052860663316666)) (node (node (lf 43433863553039) (lf 5829873772398985314328) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639541) (lf 9298276005921082507318) (lf 8120639541) (lf 8120639541)) (node (lf 6241869909) (lf 9076536751577721241612) (lf 6241869909) (lf 6241869909)) (lf 3293461)) (node (node (lf 50029859659787) (lf 7379508363183486566428) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564833) (lf 725156514947497992) (lf 1564833) (lf 1564833)) (node (lf 15638241445) (lf 9076545766473557393434) (lf 15638241445) (lf 15638241445)) (lf 3473761)) (node (node (lf 99517145063557) (lf 9150422816960100646942) (lf 99517145063557) (lf 99517145063557)) (node (lf 15638012041) (lf 1157560354500165658) (lf 15638012041) (lf 15638012041)) (node (lf 139104664461525) (lf 127557442535506) (lf 139104664461525) (lf 139104664461525)) (lf 954846689523949592))) (node (node (node (lf 1188989886728962057) (lf 1135043453861691459) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288670225) (lf 9372026949020989390894) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038939215151174) (lf 9076491713382424199176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445881521099733975230)) (node (node (lf 927837190414786694) (lf 9297870665461944008728) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8254873627) (lf 9371927876426256826426) (lf 8254873627) (lf 8254873627)) (node (lf 16980353229) (lf 9076743917160580661260) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 981886983952621714) (lf 9371783744745506291740) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15369609417) (lf 725157614727577612) (lf 15369609417) (lf 15369609417)) (node (lf 128108608430249) (lf 9224470999834437779482) (lf 128108608430249) (lf 128108608430249)) (lf 3482023)) (node (node (lf 127004935774343) (lf 9371927861033094037534) (lf 127004935774343) (lf 127004935774343)) (node (lf 1695823) (lf 1044926383820439590) (lf 1695823) (lf 1695823)) (lf 1684415537855774774) (lf 1134992876326379548))) (node (node (node (lf 1812045835) (lf 8043483056850111528976) (lf 1812045835) (lf 1812045835)) (node (lf 20535787572) (lf 9371900851529957670964) (lf 20535787572) (lf 20535787572)) (node (lf 5973401673) (lf 8560235080896750436360) (lf 5973401673) (lf 5973401673)) (lf 3260675)) (node (node (lf 14161240211) (lf 7896026202248525037592) (lf 14161240211) (lf 14161240211)) (node (lf 12685107357) (lf 9372026965513663807564) (lf 12685107357) (lf 12685107357)) (node (lf 14967038111) (lf 6125057700878335901710) (lf 14967038111) (lf 14967038111)) (lf 3391803)) (node (node (lf 34636696870927) (lf 7379454321087469649950) (lf 34636696870927) (lf 34636696870927)) (node (lf 12027664488512367419458) (lf 1157562552583929868) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 8523751503) (lf 9076843009546522525732) (lf 8523751503) (lf 8523751503)) (lf 3187075)) (node (node (lf 89464347826477860678565896) (lf 9150404808059149271080) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965201) (lf 1157559257941311558) (lf 7583965201) (lf 7583965201)) (lf 9372058511608756486326) (lf 819747495654899752))) (node (node (node (lf 95117487743109) (lf 8855220860888101011472) (lf 95117487743109) (lf 95117487743109)) (node (lf 516151) (lf 8855364996966898057270) (lf 516151) (lf 516151)) (node (lf 16711884953) (lf 9002650696090946486284) (lf 16711884953) (lf 16711884953)) (lf 3178765)) (node (node (lf 152837888065566) (lf 6641539521041959993372) (lf 152837888065566) (lf 152837888065566)) (node (lf 12819325111) (lf 9372026969911710318676) (lf 12819325111) (lf 12819325111)) (node (lf 2105565) (lf 115458251046926) (lf 2105565) (lf 2105565)) (lf 3424585)) (node (node (lf 270367) (lf 9150395795362336374814) (lf 270367) (lf 270367)) (node (lf 1035945575462789254) (lf 1157560353694859278) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846348531) (lf 134151559610406) (lf 16846348531) (lf 16846348531)) (lf 711647910458277904)) (node (node (lf 8560081976655523119240) (lf 9371873823335123632168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1522266157846519874) (lf 1157559260223012968) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 2056315) (lf 1080959575597277230)))) (node (node (node (node (lf 13355786375) (lf 1080977167783411779) (lf 13355786375) (lf 13355786375)) (node (lf 11879702695) (lf 7600959373956556062766) (lf 11879702695) (lf 11879702695)) (node (lf 16443482325) (lf 9076428662987640897544) (lf 16443482325) (lf 16443482325)) (lf 14020102025499227619388)) (node (node (lf 9961593105863934074890) (lf 6862891440528599253016) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12416639157) (lf 8855337977568157040698) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 9002758782482003574796) (lf 8389369941) (lf 8389369941)) (lf 3277079)) (node (node (lf 10404369013426366930954) (lf 6863008536317934354460) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1548449) (lf 738678858701897736) (lf 1548449) (lf 1548449)) (node (lf 16577798375) (lf 108861986488346) (lf 16577798375) (lf 16577798375)) (lf 3162467)) (node (node (lf 1026915284316102788) (lf 8043681222930297585694) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1687756) (lf 945846092506480676) (lf 1687756) (lf 1687756)) (node (lf 9298276040563618513076) (lf 134154512400466) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1134990677303123992))) (node (node (node (lf 92918464454789) (lf 5829855753602429288464) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879702697) (lf 7896026217641687826484) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631495) (lf 90169080578056) (lf 122609976631495) (lf 122609976631495)) (lf 1056895)) (node (node (lf 9346855575561) (lf 6715371531134182948888) (lf 9346855575561) (lf 9346855575561)) (node (lf 12819325083) (lf 9371864833728054919240) (lf 12819325083) (lf 12819325083)) (node (lf 6376087639) (lf 9076842996352382992396) (lf 6376087639) (lf 6376087639)) (lf 3227943)) (node (node (lf 6241361947) (lf 8043735265026314502172) (lf 6241361947) (lf 6241361947)) (node (lf 15369576581) (lf 1157515273583230988) (lf 15369576581) (lf 15369576581)) (node (lf 132506789159081) (lf 9002758795676143108132) (lf 132506789159081) (lf 132506789159081)) (lf 3211639)) (node (node (lf 819750800968704134) (lf 7600842277067709333544) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448463) (lf 1098969579348983846) (lf 14027448463) (lf 14027448463)) (lf 136905775308983) (lf 810734798842003486))) (node (node (node (lf 15944059559947) (lf 6715326490739862650896) (lf 15944059559947) (lf 15944059559947)) (node (lf 7852171301) (lf 9372062981116543303732) (lf 7852171301) (lf 7852171301)) (node (lf 8120901705) (lf 9003056017858387312648) (lf 8120901705) (lf 8120901705)) (lf 3326211)) (node (node (lf 5704687641) (lf 9297978751853001097240) (lf 5704687641) (lf 5704687641)) (node (lf 16980091061) (lf 9150539936938691559502) (lf 16980091061) (lf 16980091061)) (node (lf 778329) (lf 9002749776382260445198) (lf 778329) (lf 778329)) (lf 3408193)) (node (node (lf 6375596047) (lf 6641611579735509680158) (lf 6375596047) (lf 6375596047)) (node (lf 118211393167559) (lf 1157516373229092878) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523702319) (lf 9224471005331995918372) (lf 8523702319) (lf 8523702319)) (lf 3375485)) (node (node (lf 128104447402149) (lf 8043618178033072422952) (lf 128104447402149) (lf 128104447402149)) (node (lf 14027448465) (lf 1157562556476244038) (lf 14027448465) (lf 14027448465)) (lf 113643749955258445950812216) (lf 1080956277062393896))) (node (node (node (lf 112711552835717) (lf 9150404794865009737744) (lf 112711552835717) (lf 112711552835717)) (node (lf 7986405415) (lf 9371900852629469298742) (lf 7986405415) (lf 7986405415)) (node (lf 14832853203) (lf 7305604284502109274124) (lf 14832853203) (lf 14832853203)) (lf 3326221)) (node (node (lf 118757994471560) (lf 7822131141761518780444) (lf 118757994471560) (lf 118757994471560)) (node (lf 12819292335) (lf 9150666042126304673878) (lf 12819292335) (lf 12819292335)) (node (lf 1777825) (lf 9076842997451894620174) (lf 1777825) (lf 1777825)) (lf 3162451)) (node (node (lf 1319071) (lf 8043600158137004769310) (lf 1319071) (lf 1319071)) (node (lf 12101532535098593321030) (lf 1157516374034399258) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68727597867093) (lf 9224471006431507546150) (lf 68727597867093) (lf 68727597867093)) (lf 900799095143686160)) (node (node (lf 12550791341) (lf 9298239969427482083368) (lf 12550791341) (lf 12550791341)) (node (lf 120410819158163) (lf 16375881844) (lf 120410819158163) (lf 120410819158163)) (lf 68727732002907) (lf 918833285130903604))))) (node (node (node (node (node (lf 1204357) (lf 1144013269854871604) (lf 1204357) (lf 1204357)) (node (lf 11068316686594672459788) (lf 9371864818334892130348) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1089990970954121427) (lf 17249026170) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 69827243499579)) (node (node (lf 918828892453707908) (lf 9371864802941729341456) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135252682408119) (lf 9371909859828724056118) (lf 135252682408119) (lf 135252682408119)) (node (lf 16846151899) (lf 9224065668171392303116) (lf 16846151899) (lf 16846151899)) (lf 3457297)) (node (node (lf 17044376608779) (lf 9297870667660967264284) (lf 17044376608779) (lf 17044376608779)) (node (lf 17114325151) (lf 9372026973210245202010) (lf 17114325151) (lf 17114325151)) (node (lf 23757406274) (lf 6125057707475405668378) (lf 23757406274) (lf 23757406274)) (lf 3342675)) (node (node (lf 1315079681447624741) (lf 7379535385880762466334) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490512009) (lf 1044923634571608090) (lf 13490512009) (lf 13490512009)) (node (lf 1675407238955171892) (lf 9003056051943247773766) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 1116971880478695440))) (node (node (node (lf 1122313) (lf 1135023662652096579) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 9150512897748741242926) (lf 105015105872015) (lf 105015105872015)) (node (lf 6376054867) (lf 9076437670186895654920) (lf 6376054867) (lf 6376054867)) (lf 1153060609606779068)) (node (node (lf 113811198713999) (lf 6715326495137909162008) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 8043735281518988918842) (lf 12416622745) (lf 12416622745)) (node (lf 14832853205) (lf 108861046964236) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 120407194820755) (lf 9371765730346996776988) (lf 120407194820755) (lf 120407194820755)) (node (lf 1450145) (lf 1157540562082611208) (lf 1450145) (lf 1450145)) (node (lf 15503777959) (lf 115459056353306) (lf 15503777959) (lf 15503777959)) (lf 3342691)) (node (node (lf 161631296618535) (lf 8043744273325080887326) (lf 161631296618535) (lf 161631296618535)) (node (lf 1495245659191222284) (lf 1098968479837356068) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 2023543) (lf 810733699330375708))) (node (node (node (lf 6198790635083801870468) (lf 8043465042451602014224) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174686381) (lf 9150485879449511854132) (lf 16174686381) (lf 16174686381)) (node (lf 999917878962176198) (lf 91268592222216) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105597)) (node (node (lf 79724190736521) (lf 7379508360984463310872) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094124061) (lf 8855401035659521736776) (lf 4094124061) (lf 4094124061)) (node (lf 8523603999) (lf 6051225688587089690638) (lf 8523603999) (lf 8523603999)) (lf 3391789)) (node (node (lf 990879889489084556) (lf 9298140883638609985564) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125358554317000) (lf 1044923633632083980) (lf 125358554317000) (lf 125358554317000)) (node (lf 9150634525732254580904) (lf 9076689887159191650340) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375481)) (node (node (lf 1384489) (lf 8855247895680004816936) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 945864784204152902) (lf 122609439662223) (lf 122609439662223)) (lf 140204310192311) (lf 963857187447791646))) (node (node (node (lf 24740957921293) (lf 8043492064049366286352) (lf 24740957921293) (lf 24740957921293)) (node (lf 1098981675520925860) (lf 9297996782744185028662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 137448081276936) (lf 16711885015) (lf 16711885015)) (lf 3514795)) (node (node (lf 151738242203676) (lf 7896134288639582126104) (lf 151738242203676) (lf 151738242203676)) (node (lf 4228341791) (lf 9371909873022863589454) (lf 4228341791) (lf 4228341791)) (node (lf 1827037) (lf 9076545759876487626766) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 122608365592719) (lf 8855220868584682405918) (lf 122608365592719) (lf 122608365592719)) (node (lf 127007083520135) (lf 1044923633766301710) (lf 127007083520135) (lf 127007083520135)) (node (lf 140753663492304) (lf 9002902911963730853926) (lf 140753663492304) (lf 140753663492304)) (lf 3539325)) (node (node (lf 97318121808009) (lf 8855337967672552390696) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027399313) (lf 1108000967859552338) (lf 14027399313) (lf 14027399313)) (lf 136905775554745) (lf 837764093187670060)))) (node (node (node (node (lf 11074084997) (lf 1116992771199623222) (lf 11074084997) (lf 11074084997)) (node (lf 11879686285) (lf 9372080991117006307372) (lf 11879686285) (lf 11879686285)) (node (lf 1089990970954113170) (lf 1157562559697469558) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 138005018534075)) (node (node (lf 43431850270731) (lf 9298275985030361579536) (lf 43431850270731) (lf 43431850270731)) (node (lf 3825655861) (lf 9150666024534118629430) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855771) (lf 8560027917512914272268) (lf 138003407855771) (lf 138003407855771)) (lf 3195157)) (node (node (lf 50029725442059) (lf 7895981168451274506268) (lf 50029725442059) (lf 50029725442059)) (node (lf 1564861) (lf 9372081028500401651824) (lf 1564861) (lf 1564861)) (node (lf 16242229476) (lf 9224110711864247484442) (lf 16242229476) (lf 16242229476)) (lf 3375457)) (node (node (lf 99517413531813) (lf 7896044219945569435678) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399305) (lf 1098966830100152346) (lf 14027399305) (lf 14027399305)) (node (lf 139104933028053) (lf 135253218738246) (lf 139104933028053) (lf 139104933028053)) (lf 783709902542848024))) (node (node (node (lf 40134926082057) (lf 1117024657037197379) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703017) (lf 9150548926545760272430) (lf 3288703017) (lf 3288703017)) (node (lf 6376054855) (lf 8559982879317617229832) (lf 6376054855) (lf 6376054855)) (lf 115457138711704186634616894)) (node (node (lf 113811198828687) (lf 7895918115857467949080) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711622809) (lf 8855419042361449857082) (lf 16711622809) (lf 16711622809)) (node (lf 14832804045) (lf 8560235083095773691916) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 981871590655615122) (lf 8855274910680699322396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 581699) (lf 17248092168) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 134150754304026) (lf 66528037642281) (lf 66528037642281)) (lf 3285391)) (node (node (lf 96218610196615) (lf 8855419026968287068190) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679501) (lf 1157533967026012198) (lf 1679501) (lf 1679501)) (lf 69826975031351) (lf 963856087936163868))) (node (node (node (lf 7379454317793767399558) (lf 6715317483540607893520) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3959873589) (lf 9298086853637220974644) (lf 3959873589) (lf 3959873589)) (node (lf 1108007568553951430) (lf 108860778528776) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195139)) (node (node (lf 7674638256168252850316) (lf 9297969744653746339864) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107741) (lf 9372026963314640552008) (lf 8389107741) (lf 8389107741)) (node (lf 14967070879) (lf 8559982882616152113166) (lf 14967070879) (lf 14967070879)) (lf 3277107)) (node (node (lf 1302559) (lf 6641584558137745408030) (lf 1302559) (lf 1302559)) (node (lf 125358554316932) (lf 1098966829160628236) (lf 125358554316932) (lf 125358554316932)) (node (lf 8523751531) (lf 9076743930354720194596) (lf 8523751531) (lf 8523751531)) (lf 3473785)) (node (node (lf 57727112224777) (lf 7600878305864728363048) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436448785) (lf 13288874054) (lf 5436448785) (lf 5436448785)) (lf 9372063017957968232630) (lf 1144001175226966046))) (node (node (node (lf 9887652997286160605194) (lf 7895963147455695224848) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1098981675520925860) (lf 9371846809433940754486) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564368537) (lf 7748272099076415275020) (lf 14564368537) (lf 14564368537)) (lf 3211529)) (node (node (lf 5838921759) (lf 9372080980121890029592) (lf 5838921759) (lf 5838921759)) (node (lf 8523341879) (lf 9372062995410194464846) (lf 8523341879) (lf 8523341879)) (node (lf 1826977) (lf 9076689875064563744782) (lf 1826977) (lf 1826977)) (lf 3260743)) (node (node (lf 8191210140627843104910) (lf 7822230222052832739358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1035945575865450695) (lf 1098966829294845966) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577896691) (lf 9076743931454231822374) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 128104447385737) (lf 8855364989270316662824) (lf 128104447385737) (lf 128104447385737)) (node (lf 12470404365078758056002) (lf 15570575464) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9445854497302812229816) (lf 900815587818102830)))) (node (node (node (node (lf 1351813) (lf 1117002666804314179) (lf 1351813) (lf 1351813)) (node (lf 846773498580074636) (lf 8043618181331607306286) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832804051) (lf 7748263089678137262088) (lf 14832804051) (lf 14832804051)) (lf 1135045111048782010)) (node (node (lf 43432789794827) (lf 6198808653873847435288) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825541145) (lf 9372062982216054931510) (lf 3825541145) (lf 3825541145)) (node (lf 6241869901) (lf 9224110704167666089996) (lf 6241869901) (lf 6241869901)) (lf 3326229)) (node (node (lf 50031738740763) (lf 8043591149838238384156) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105535) (lf 1157502079175065608) (lf 2105535) (lf 2105535)) (node (lf 2007269) (lf 9224119719063502241818) (lf 2007269) (lf 2007269)) (lf 3490145)) (node (node (lf 99517413499013) (lf 9297996769550045495326) (lf 99517413499013) (lf 99517413499013)) (node (lf 8560262142083443769480) (lf 1157562553523453978) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104664461493) (lf 9003056058540317540434) (lf 139104664461493) (lf 139104664461493)) (lf 981868287690825752))) (node (node (node (lf 92918464454791) (lf 1144050653250650179) (lf 92918464454791) (lf 92918464454791)) (node (lf 7583703081) (lf 9298276001523035996206) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 6125057697579801018376) (lf 119311441748167) (lf 119311441748167)) (lf 1153061709118423230)) (node (node (lf 927837191354318991) (lf 9371657641756916432920) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11585104751533025091610) (lf 9150666026733141884986) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832738461) (lf 9224317869750525509644) (lf 14832738461) (lf 14832738461)) (lf 3326245)) (node (node (lf 1286173) (lf 7527172387765978988572) (lf 1286173) (lf 1286173)) (node (lf 13758963845) (lf 1157503178955145228) (lf 13758963845) (lf 13758963845)) (node (lf 136904835899561) (lf 7305658340891777351716) (lf 136904835899561) (lf 136904835899561)) (lf 3178869)) (node (node (lf 100617059360903) (lf 9372026940224896368670) (lf 100617059360903) (lf 100617059360903)) (node (lf 6375989319) (lf 1157552658723962918) (lf 6375989319) (lf 6375989319)) (lf 136905775538391) (lf 1144000075715338268))) (node (node (node (lf 1812062219) (lf 6198817656675055681552) (lf 1812062219) (lf 1812062219)) (node (lf 20535787574) (lf 9150666023434607001652) (lf 20535787574) (lf 20535787574)) (node (lf 8120901719) (lf 115457848393736) (lf 8120901719) (lf 8120901719)) (lf 3285391)) (node (node (lf 14094123155) (lf 8043600154838469885976) (lf 14094123155) (lf 14094123155)) (node (lf 16980091067) (lf 9298276018015710412876) (lf 16980091067) (lf 16980091067)) (node (lf 17114587343) (lf 7305649321597894688782) (lf 17114587343) (lf 17114587343)) (lf 3506491)) (node (node (lf 52228882915343) (lf 7895963155152276619294) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468216364308684866) (lf 725164211931660302) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 8523751471) (lf 134151425392676) (lf 8523751471) (lf 8523751471)) (lf 3219847)) (node (node (lf 97318121824421) (lf 9371765736944066543656) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448525) (lf 1107994370789785670) (lf 14027448525) (lf 14027448525)) (lf 2039929) (lf 900812289283219496))) (node (node (node (lf 112710479126669) (lf 7379517363785671557136) (lf 112710479126669) (lf 112710479126669)) (node (lf 450599) (lf 9150512902146787754038) (lf 450599) (lf 450599)) (node (lf 1794139) (lf 9076437672385918910476) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 1253401) (lf 6715326497336932417564) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 9372081013107238862932) (lf 12819325103) (lf 12819325103)) (node (lf 1810593) (lf 9076743918260092289038) (lf 1810593) (lf 1810593)) (lf 3457353)) (node (node (lf 270365) (lf 6863008537417445982238) (lf 270365) (lf 270365)) (node (lf 1035945575865442438) (lf 1157562552718147598) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275)) (lf 756683906732064784)) (node (node (lf 8560118005452542083208) (lf 8855401018067335692328) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 120410953392339) (lf 1108013062487457896) (lf 120410953392339) (lf 120410953392339)) (lf 69827377979499) (lf 1116988373153112110)))) (node (node (node (node (lf 11208351879) (lf 1117005965339246659) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 8855337970971087274030) (lf 11879702671) (lf 11879702671)) (node (lf 1098999269854716114) (lf 6051171642093026263048) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 114852675792889672658288700)) (node (node (lf 9961593105864873598986) (lf 7895909108658213191704) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639145) (lf 9150485882748046737466) (lf 12416639145) (lf 12416639145)) (node (lf 6241820701) (lf 9076545758776975998988) (lf 6241820701) (lf 6241820701)) (lf 3293463)) (node (node (lf 10404369013426501148682) (lf 7896026204447548293148) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105533) (lf 747686057956655112) (lf 2105533) (lf 2105533)) (node (lf 15638257863) (lf 9002902905366661087258) (lf 15638257863) (lf 15638257863)) (lf 3195235)) (node (node (lf 1026919682362613892) (lf 7896134291938117009438) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1786060) (lf 1044925284308811812) (lf 1786060) (lf 1786060)) (node (lf 9298276040563618382004) (lf 135254024044626) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 1143997876692082712))) (node (node (node (lf 110512261111941) (lf 6198790635077291409424) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879702673) (lf 9371765743541136310324) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068499) (lf 9076536749378697986056) (lf 135804653068499) (lf 135804653068499)) (lf 1056893)) (node (node (lf 82208726765350394861289480) (lf 7379454317788934766616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16845889723) (lf 8855365006862502707272) (lf 16845889723) (lf 16845889723)) (node (lf 8523604059) (lf 134149814779916) (lf 8523604059) (lf 8523604059)) (lf 3260711)) (node (node (lf 6241361933) (lf 9298122869240100470812) (lf 6241361933) (lf 6241361933)) (node (lf 15369674957) (lf 747686058225090572) (lf 15369674957) (lf 15369674957)) (node (lf 136904835670185) (lf 9076545771971115532324) (lf 136904835670185) (lf 136904835670185)) (lf 3252619)) (node (node (lf 1035927981531660455) (lf 7895990182247599030312) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912858267791) (lf 1157559255793827878) (lf 114912858267791) (lf 114912858267791)) (lf 140204310421719) (lf 819741998096760862))) (node (node (node (lf 24740152582155) (lf 6862900443329807499280) (lf 24740152582155) (lf 24740152582155)) (node (lf 958517) (lf 9372080995515052818484) (lf 958517) (lf 958517)) (node (lf 5973286937) (lf 9076842994153359736840) (lf 5973286937) (lf 5973286937)) (lf 3350935)) (node (node (lf 5704687645) (lf 9371765728147973521432) (lf 5704687645) (lf 5704687645)) (node (lf 12684992669) (lf 9298113889528636407886) (lf 12684992669) (lf 12684992669)) (node (lf 761945) (lf 9076536752677232869390) (lf 761945) (lf 761945)) (lf 3440961)) (node (node (lf 6375858207) (lf 6715398556030482104350) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 891801246435426318) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523472943) (lf 9224480012531250675748) (lf 8523472943) (lf 8523472943)) (lf 3391869)) (node (node (lf 97318121824393) (lf 8855274917277769089064) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027432137) (lf 1044950573076250706) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445145505848) (lf 1116985074618228776))) (node (node (node (lf 112711552966797) (lf 9371765723749927010320) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 8043744286519220420662) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 7748326142271943819276) (lf 138003542139091) (lf 138003542139091)) (lf 3211535)) (node (node (lf 118759605141657) (lf 7895918118056491204636) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819292319) (lf 9372026971011221946454) (lf 12819292319) (lf 12819292319)) (node (lf 2105553) (lf 134149948997646) (lf 2105553) (lf 2105553)) (lf 3195219)) (node (node (lf 1319069) (lf 8855256897381701435422) (lf 1319069) (lf 1319069)) (node (lf 12101532535098593320968) (lf 891801247240732698) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68727597867061) (lf 115462009143366) (lf 68727597867061) (lf 68727597867061)) (lf 927820693310562320)) (node (node (lf 1425580) (lf 9372026945722454507560) (lf 1425580) (lf 1425580)) (node (lf 133604958691475) (lf 17248977012) (lf 133604958691475) (lf 133604958691475)) (lf 68727732002875) (lf 927840484519862324))))))
set_option maxRecDepth 524288 in
private def p27595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a71ac261031938ce32284d70a0538c6121818f03e138be3208457097a1392716c4ed079138a618b84ed02dd385e0bf81488e1f13943178e170e1d1da60bf84ad1c511d763b4876b0eb938ae2b8850e9c53132c2814e2788d6107a712c3d909963874281839908d60d3a2b6c64b07ca15b2711c4ed09de0cb2710c575050d387e325856c9c3b129c254834e8dbb1b741864e1b83e207ec29081c4804b173c01285cd0aee002c1b284469c3309ec46a4de986c2002a2e7c5cf0a1a174a334c6690e351d8e0d682828d3737a434d47178cc61d2a0a5c17f096e01fc0a546678cce1c5c27246c98d921cd43b14e178ed61da270ac7570d35384e0fc8023072d384623885f08d471cfc3514e0f8a260d32706c3eb01ad2cf629f85f296772cf459d832c9c17060470184fb065938262ba850e81f7060407d416982fa05a2703c17d0302228a702c3350a1d380e0c08100804b149429180250015109e35e873f0d01108e213842309c91d663b086a68e631d8439847018e021cfc3ac4de3870a0dba4f0c21301011c2628c850e886b139421a870f0ed61c224efcdf1034d276638f85068d3b1cbc34e460989da0cac18b812702d91816194831f002e005410b45ff89fe0cac1948079019d17de32386450bee17fc30286091611180e325864913c2276429689de8bfb15dc6f145f78c8e19142fb8ab50bfa2aea2fbc6030bee2aca6f0ca9506ad1b0e38686f08cbf1b0c1fa865f0e0d377600c80b29b97194c3514a7b8c96192453d4db98cbe1b0a604c6c317ab0d6c32f86f297530cc4492467f8eae19fa598cde103552b5e13c8ddd1bad2a56378870d0d81195e3678657151b19540014a898022002a53ec64b0c9214c42998a8e94eb0cc453a4a7b8a6214cc57e4a75885224961ad83f50cb71bac3ab86fe8aa7191c32285530c2a18442b885750af2196a326c64d0005196e5f282b1124a1c1432d86d11bae300a492c27706620c5c0d18325050a300c49283f108262ffa492c31f034613d4195839f07420ebc0a58a75124a2e3253ac6490c8a2a242d48a8c924b192c3248329062e0fb453a85a9151e24942ab810b142a2604057822894eb191427d84f5083e29f235bc65f0d6d297600a83af069d0fce19883f294b301546db4a57864a0c7c134480d800636e40c6468d8eaa1a322a9c48b08ee191c322880d0a1a184c15885530ca22f9208ec05502720472506c55f0aae29d2328c50d0a1219243238325063e0cc450683f507e61084208859b14ae095c36686cf0ca2195c35d8723101e2dc452c851d17ea06a40e38ba9039a2cc40078269033d296619881a30c9619141928317050a30242148bd5078637e42d48a9314f615442834a578c92191413882790b9e3022506c3310a1a142432486470c8a13ec27a86ff0e0a194432d86eb0da2095c12a827104f209642ce8c090a4614742e78bd517ea10841ac837906f62a545984a0b885237b2448c3310afe15f412a8deb07e5157638687048aa70c7c18b8be5066215ec28484770346192c32486470c8a0ca4192855d0d9e1b4432b865b0e461c141f985071416295c5868b110aa2154c2c18aef147229741cc81fd0452029c1338ad91b962834448806b1699295e505857b0c8e1914192831f0b0215f451bc26914bd282e2bd864b0c8e0c9418f854f0ab6282c2c0857d04d22962505c4110af6192c3248647064a0c7c5858ae90b060e6452b8267111f005c1a7455d862e0ac423b81a30c9619243238645065209546e8855d1c0638145858b110aae155451b8aed03fa08a405383991416223c56b806b169a372c5d24e05866216047004dff9bfe141a701c3310b06380628383f31bff1c8c579c72f0e05157612c86490c8a157457985531c0237fc51c4e018af6191c32284fb09ea16042bf841f15ed2bce32586490c8e1914586857f161d15762bd864b0c8e13ec27a854f0aba38042c0857f083e2bca700c2590c9619245198dff83fa2e946fec01703412a56008841f06992036245880d0ae215d43078a9517c937ee11482029bf3192c3248645152e2a3c2aa8a769bef0e142a04a95952a2ffa6fac55514e52a5613b81a3062e0c941428477152a195c35f82031be708640d54a958662192432386cf0e06094c54a83f29be3141c35d87570e3d203624586470c8a184c158880c9bdf17346014ded86620fd412b8deb8e0a1c34368480f843606aa406c1a30c92191427d84ed064a0c5c14185cd04ee11244068dcf04ae1b3432886bb0c9619140d5855d0aa62a4a406c6490c8a0cc44078811101a16a45f44de98eae1b326f3c2791b9f141c6e782569bcb00540054de38c92191419283170506173254ac5810b062a526f0c6bb0ca21b3412b4ddf8272039a128c2511bbb06ac6edcda70d99376632886bb0351375e13c82569bab1c8c2834dd38d961abe3aa86ae9b9713d4195831f0026084c6e54dd184ba095233ac7550ce9373e3918dcd8e5e1b3a329c73f0ca5372e0a480869b9316bc51c4dc78b5a2bba6e2c02100152ea65d481cb17e9370e32980029b83192432284410b9536fe0d58daf9b5e1aea6dec5070e4a36ee32d8659000536e635787550c9936de09c80729b6b00640054db386b636c63758daf8ca2193e32780029b5b141c1ad8dab8e3e36a63ab86ea8e431cfc3904da78eae1aea1f7c33107dd) (q (ReplayFast.packedGroup 6 0x1aa205fc6450c92192c5868e4511da0a6c230817900b618ec192831701821a14250866305da02fa175c6450c92192c5868e4511da0a6c230817900b618ec1928317045a030434284a10cc60bac05fc74b02be177c2d3828a81570f3c00f808b1cce2a4c29586450c963914476888d02f2016c05580ad136e28d4178822d094203e405f44a18c8a19243258b0d053611840bc8647161e18ec19286850d0e198c332874b0dc21784186857f059a296c7188a08879f19143258e4511da397427f83cf1c5a399c322864b111a19245868e4511da11840bc805b0c8e2c3c31d8aeb1cd628d404a822d16c203041db86870cca0ebc38a819509421392735c329062e39a60d782289cbb192c32284ed06560c5c0108171136e39740758afe9ccf1914325888d1c8a23b40bc805b13fe00a411a8e6713d639a43318685018a02fc04583ce9cd308d401486450c92192c586829b08c218ec27f84fb0d8a1d2c73483970a56074c2ef81a30b4e3982734c009000a192c32284ed06560c5c6f4802115d62c640b88093136d399e322864b1c8a23b4276832b064a0c5c00c8e65803605c44db8e6381d20a0c0af4e618c96191427d84ed064a0c5c226828b1cbf2bfc076815e9cbb192c32284ff06560ca41b5801d06ca2bac0688acf111a00ac0498b18879f191432584ff06520cac068888d079e0ebc0ca4e5b88562bfa524c53114912af600f800a84172efc19283170506082a538c64b0c8a29c42968abc94e3192c3228a71159d198629786609cb313ec276832b064a0c5c701801902e11aa635481608ed71dac3544e578b6a3956366873d8eae1cf2729c2b51b9d391e6f582529c870c9418b82871806390613d815e9c27192432285230b992b665e88ad597ca10a4601492798060c9418b8926957b14cc4ff4a978a32067a538c52f13d129260168b2a8147028c0528a3b0ab22bc2503c329064a0c7c18b801b1c1527ae32586490a92191458688ed13fe2b3c299802f165524ee161820291cb0c9418f8264910f0e541a547318c96192429081e50a85082e13b815e832b191418f8195174a0c94105466180522caa105c26504b629220cac6450c922b643258ad5032a004c10589eb0a5e19840ce851517e119861098194846736ac283420b832a004c02d81850c8a192456c864715b6192c56a863b0cc22af41e8852d0416281c0c9834a841708cc166820b0ac61cc436346618c8a23940218661110d2396195864509f60c94597810301f22392330c0bb032a004c33041958c92191456c864b15aa13ec27a832b064a0c7c0ca852d0a5e2af44f58a71031e29240a6893b1c26040c54b4e13808a2a5e06c88e4952713fc27d8329064a00ec7094a718c8a192456c864b15aa06542968abd0a5e27ac537888709ea0cac18f8a07169a019c5384a6f89fe0cac194804301a5065632284f506560c7c537819514e3053449d4a6f97e21914324864b09fe13ec1958329064a27ac2a4839501a6040c44388e500522cba51fc6470c8a09e460789d78c26152e1608552832b19144eb8a4917e213fc1958329031e06540f78a0701a6152c4434a058a2a192c324852103ba150a4ebcbf10a2a19243228ad90c8e2b6c3258325062e09642bf8bff0b3a14342b7854318060774493cbbb050a1d3e13c815e8e3b1c74283473581aa107a37bc00d042d152e09b820500ce02245a645498a9614242a445a58bc20dfc3a787350ded167e2d2850b0b3d1cce009800a8deb1bd43a68732874f005c00881fa83330ca419281f303f2003c6da415f8c961924322863b15262a5c0af8a6f07a211742968199140a08cc2b187330cc61bd41d3837e8d4f061413741998c8a1a9c3258a930c922a5c0af8a6f0a5a191c54c8325063e249c2bf8a3f17e209bc32586490332063c2a549278d4e2ffa43fc1ef03391a9e322864b1526192454b815f14de14b422e83d10c7613ec19583250af61a9c50282330ac61ccc331874b0bc20a6c07f88de8d4f1a9c28886490c8e192c0af85410a1a16742a58325063e391a353c6450c962a4c0af8a6f0c922a5c2968bf08cc3084c042415f82be0e9e013864509f60cac192810301f2237a0afcb2f0c8a192c5498649152e395c29789d70c8e2a6472980450086237c43f817907aa057c53884a10d4e016c06286830cc21bec1d346a78c8a2d34034892682bf19143258a930c922a5c72b852f13ae010c43f804511be3954729815f06660cd45a686a7140a019c493ce43124d1a9e322864b1526192454b852f13ae191c194831f042e39040c785a482bf19143258a9307aa192454b846102f2191c54c805b018a1a0c34386610cca1a9c36386e10e2a057c493807f140a0b34104415f8c8e191454c863b09da0cac18b84a5059e13940a1830d02be04140b689849caf2cbc1ca8bf09cab0a6414d89d7008a237a729c2370472275c021887e9ca310cc5434e4f84720f540624623859e12942f086231c9b1d243afc7610ebd392e27f832b065201e40694e4980fe390a723c18f04c91d663ac87489c8b13ec195832501fd39063228e431c82249a721c4f506560c7c0a64e418c8a13ec1958325063e09a407f8a3f01b2237a71fc31f062e154c1614e3b8af238ea32ac3f500061c0c39786548cdb1d543364e3d9be206aa71dc6470c8a184424785529c7309dc5984e3781aa) (ReplayFast.packedGroup 6 0x2f842f080db0e962bdc3a683330e262b6c1e684a3084616962238b0480830e1c013820702ee145c2bd86470c8a192458880a10c7601040228893140608e41ea852f17c22f342d28bf90bb615bc3a5859b0e9a0ccc3428adb00d203122d2c6470c8a13ec27685a708521114582445d87a214b422e85a491db0a1c3a348e5891a0e7a446c205010d1d66323864509f613b422383cf0e8f1a0c54c47158ade1444370c51d0a1d1b7e05086470c8a13fc27d8329064a07ec1cb8a030d8f292456946a98c8e191427d84ed064a0c5c2248287160a03bc0af4195864a0c5c0ca815f050e0f3c2b784a08d0f00441c3834a832b09c40ca8e42840f145c10346838c8e19140768b048cd737b45f446658c96192428f85428cc70e1c02645358ade143a250c5170a1d08ae1158949126a045c484422b845626640858ab485e3149c11442eb87860e82116c387009508ae0888109136906562b78e1281572edc13c8bf88143192c32284f506560c7c05080ab029a252a05fc3cf037902ae322864b09f60cac19282f101560bac32586450cc62c1c24680bf0c96191427d84ed06560c9418b80110016006400e8171088e26dc57f80eb094102fe246864b0c8a13ec27a832b064a0c5c30480ff083e26dc0ca88ec81570bac32586450cc62c1c2468329064a0c7c18b8e0b11da02fc30480ab136e065628b80e901d6057c57f8287079e08aa05fc64b0c8a0bac05f8af506520c5c18f83251c16198c583848d0c9208b4285850d032a27ac33585410016005c0fd41958c96191405f8af5032a192c3228329062e0c7c1928e0b01f223b2116c6450c960ca418b831f064a382c47684ff06560284069888d05d6198c583848d09f613b4116800b0cd6065401489ff1526397429a84470cca2bfc07589b6832b191432584ff06520cac05080d3111a2c5c0348333032919ae322864b06520c5c18f83251c1623b427f832b0142034c44684fb09da2b3c0158e5d164e111c72d8b22845b19143258329062e0c7c1928e0b11da13fc19580a101a6223419d8acf00562c5c034822d0329198e23b86628ccb13b418b832b02e2192c324864509f63964010801f11da111c2e58e608cc70e84325864509f613b41958325063e03fc47680d901b6296c57a826504d214642c6850f08320f3c0af80ed15fe0da422343cf864a0c5c1418525050d0bae32586470c8a13b41958325062e05b44db83cf160e042c72288ed01d2057c1758b971c421842175c6470c8a192c587831f062e17d430082ea879f191432584fb06560c9425086450c960f3c06d8af4894303fc47643cf8c8a192c18b84ed065605b44db8647161e1924586863b09f613d4230829b01d603a457f815f07ee112424985a70b9217042fa850f061615fc52d851b11c90c2e16784a50c3e39342ee42f195ea03fc06d88ec845b192c3228011068202fc57a422b8b82143a0a1c51b069902fe325864509f60cac19280db020623b2050c6470c8a192c324814314b6005405f89b7014239144768325062e03ac0748aff02be0a1c2e080d9129608ac00580d5045a02aa115c4f506560c7c0a4414382860054192831f14ae099428c82130339050e192831f04ca09a40c7857b0285081e3248647083215cc2cd41438c8e19143258b0f14120b3405f89b7040e19245868e4511da0a6c23081790c760c9418b8143035a28d4178822b061a1b7c331874b0bba169c14341438c8a192c05f89b71c8a23b4074815e817f0c9418b80bf050e02846f286450c960c5c276832b02da04142d38649161a3914476829b08c205e402d8647161e18ec09080d5129602ac25282cf0af6050c3ac85dc817f081c322864b1c8a23b432480bf0a4a17342b785770157191432584fb09ea0c9418f8269083e02aa05fc15f01423794322864b1c8a23b427d84ed0616035422480be861713b4195831702d9048627a832b063e04840a442eb85862ae2103c015014219143258e4511da0c9418f800b05d60c2c134864b0c92191c32284fb09da0c9418b8519040e0a0c2cd815f01da2bfc1fc84471c261122185c64b0c92191c3228a5b06161464103859c8617191c322864b161e1924586857f04150bae322864b0c8e2c3c3248b0d11ca296c2bf820b1c8a191432588ed11ca19243238207045b145c2ce42078c96191427d84ed064a0c5c2b785730516112472f40bf81da2bfa055caf501ba296a054c5130a810286322864b0152391447680ab014226dc00f8325062e398a055c6450c9613fc276832b06520c9418b8e6501a102a6322864b06520c5c4468e670152009c00c801d003600ec56783d3015614ac05f8229146902fe322864b0c922c3472288ed053611840bc805b0c7608b406286851cc2198c2d3874b0bbd02ae322864b111a399c054803b159e0f4c00d802706520c940f981850c8a192c72288ed02f2016c3238b0f042628241668231040e031436387610d0502a673386450c96223472288ed1cba02a4567802b01562c64591864b0c8a13fc27683c907722baa055c0090c9619241948325003e06640f88e610a2a14742a040a99cce1914325888d0c922c3472288ed053611840bc8647161e18ec27a832b064a0c7c549852b079e022c00f80ab15d60f2c1758a35015226dc26280bf061608c45048e3114b615fc06c85e112961d1c0a4866b020a))) (q (q (ReplayFast.packedGroup 6 0x192458880a109f60c9408188ef002a050456980a30052022450140a380722c640518b22828311841ea823902f614b401580c506fe1a2c37386f8824300946f286470c8a048456984ff06520cac01c80d1112600dc3238645065613ec27a84ed064a0c7c081814911de0354091802b083e111c5848b2715ee0fb45824121804a00e400a803f806e191c322832b09f613d4192831f02060524477800b01aa389c1348af701ba297a01cc0250c8e19143248b1101420cac27d84f509da0c7c18b8027024214b42978ad31406081c0228043007e23bc4498179053611841ea8039018a1a2434587190dce1b8c38d8171137203ac58284470282022471b8148811300dc3238645064a0c7c4a680db01b22bdc52f833304de063c04441418c8e19142768317065605c44dc863b09ea0c7c59b814d02b605744a6830d0282139201cc6450c8e02843248b11024214bc50183a503b600e21d2c05b014219143238649162204842968ad30a5e280c02288ef006e191c322832b09ea0c9418f814d04de04fe4a680d914bd04860908395027d0e2e137826114bd081e05086470c8a08dc11c8a030086224a090c121027f2da45e680a38c8e191427f84ed0772028a090c6490c9615240f2803989fe13b41948317007104065ff82611749028e1e48af0804b13b418b80250036007427f832900730f2411480a2804b191c322802515a60cac27f84fb09da0ca4192831701a2224c01c8023020205c447789b900562c640488229147500e601c84ff06520094325864909da0c5c2a483c91cd2028e323864515e210c405040398c8a191c27f83290656034444980a10c922c440128ad30a5a00145b48b2b0dbe02f428d834b075e2d22012c0390c8a191c0128af080831c6434440258012001432386450142192427d84ed06520c5c2ac8a3b0452281c0db801b004623bc54c8025024100de32386450c922c44050863b0af6010429582071c8a23bc0bc829b08c217843a5874d0d0a04fc02d80a3006e224c11c83d5018a00ac0148ad3140600e45788e6b086100e627f84ed06c20f2201bc64b0c920cac27f832901a200e401b8548814704fc02d86470c8a1924588857b040e3914477829b008214ac31d84610bc21d2c3a6868502f2028404580c10146224a060c23907aa030209fc6470c8a1924588857b040e3914477829b008214ac31d84610bc21d2c3a6868502f2028419584f5064a0c7c0a6894d0716224c11c83d5074a04fc045801f0182030c0338069005600a45078adb15a6280c71883330b3d04fe32286471c8a23bc07c813e8863156451d413f8c8a191c103838b11260e9405083d5063e13d4195814d129a1924588857b1c8a23bc14d80410a5618ec23085e10e961d34389817909da0c5c58c8b17027e13940b8815d13710e9605082390c76191c3228649162215ec1038e4511de0a6c020852b08c217843a5874d07aa1a140bc832b09fe13b41948317004e007400d8019018605c41e4822913722bc404c8a3a87170cac27f832901a600640674207808214ac28b857b0c8e19143248b110c9618ec19584fb09ea13b4192831f062e081c39885a5074a0e2c341814d129a3914477829b08c217843a5874d0d0a10c453785430a3a11341458746886305dc01380a10c8e1914194831f1126011c11c83d503de10c2341c6470c8a0cac27d83250bb6016c1038027008214ac2bd86470c8a192458880a10c7605e414d84610bc21d2c3a686850d06393c44946838c8e1914324820700820e941c585170c960cac27d84ed062e031c02181710a8626e428e80eb089a2c122d2c011040d10c60628067042e283a103c3a500820e14323864506560c9427d810311de081c218445d8c92191428e85ca886313ec27684470c9219143ac84230ade172a211c6470c8a0c9418b88ec874b192402085170c96150428e8521124d048622686828083191c32286491622028419584fb064a117408188ef0846191c322864916220cac19284fb08ba040c4778461053610c418f84f50082053402d81490a2e15ec050863b002a081c0058121024626e458486a90b4e15bc2ee859b0e920ccc3b08adb0df60f3424b83a488bb10c418f84f5065601040a681490af6191c32286491622028431d84fb09da0c94013800d0016035409089b901fe23bc14d845d15a603ac1c385a488630cac323864509da0c9418b8e4511de10c400d801902e226e40748283153119862158be0886319143238e4511de192458880a1065613fc27d832908622b4c54983971406008433080d1112524263308a02886319143238e4511de1924588829b0af6028431d80f908b9108e569852d0845010632286470af6192458880a10c760cac27d832500822b4c218802708ba0a6c2edc0ff11dd10c605086470c8a1924588852d065613ec1928103165603e447740418c8a191c4a684ff09f601040ca8396884703e459540418c8e19143248b1100820a6414d8a03008a23ba020c387004e081c2bd86470c8a192458880a10c7613ec276804111de1184211852f1406010c449823907aa24242ee85a7088a2c142ed8177094601a4062868b0dce1c6c21884e4921302841ea82390c8e19140bb874b0e9a1a1406280690bb7036c56d833315ed108e32386450c922c4402088ef08c20e1c10381770af6028431d84fb09da) (ReplayFast.packedGroup 6 0x97c52185f91481180e32481990c42180c31d85310a5e2a7a476c31f062e0b0c19786f1178a2df42a68e528de3057c210820304320cbc325864703561b0438686f106b60d641da855506f2299454885fb17f61c6c1d0840303311d3e325864709f613b41928317050a1964197874f088a169456a815f150a2a04476862b0aaa155c3458bc491db0c5c192828502be303c5e18be91246057c32586490c8e08642ab820315222a3c15886518bf219423a7c4fb09da23b43a749238bf62cc23a7c9b504320c5c19282850e9e16940af862b180d1d3e2d289b68cb30c5c192828517ba2f643a78bae80f70cbc18b8325050a192c0af89b70c562f145cb81ab0e521b0438686f10cb20d6c001855500aa04345aa807b124526de6078bc3172a0ad459849b5862e13ec276831f04060b0c476c0d5089a23b24d1c4ff09da0ca418b8b5d04520f244d147598eb2173a4d0c64b1341268e10182b1079e268a2d6c64b0c8a16b451149a38c9609dc4d0cb31141a057a449c89316ed266610c8b3092cf0f3c22385ce92c7192432280a1160614b4565494d94e616ac571494b8c96192457e85ab15011d2e37c874b0aae24d632589349293282c5f0463b8df2192c324863b0bf6180c55b8533153918ee32586490c8e18ea49ac9f714f62b1a37cc6490c8a028453886f90a622b42380c60b0e020fd23a5c64b0c921d2a484c52f0a622882477ca33138214cc50f48ed8a1a12342074893862e0c941428b5d16ea1d3e315874e91231b1c5fc48878c9219140508b030a5e27ea43acc0f17ba192c27d84ed089a10cc13d8a808ca32244328475984e2373a3a5ca2f137e14bc5164749865e36ca3a3c4291bfe0fd238dc64b0c921c6c53e8a6b0a5e29b239ac70507e91cc61978c0f17da09e4214865f03551ca656b8c0e8e4f2edc0558b308e37192c32489d313aa14b44e647139be206a237dc9ef13e214b44f146f98c9219145388a008ac318ac2b046e197ba13ec276844d086609ec539437f8c9219141bf46df8c9619245138a250a5a2872363c62b1c8116b6573855715c10dfe1bf85ad0b5616a450945ad8c8a19241bf815f0b5a28c2354c7570e511a2e60481aa8d1314b44fc468395f217ec57d46658e4e141a329c00f001518ee58589fd0a662b32310c4ff09f60e5c2edc0191511169613b8bba8ac7191c0af8a630bf2299a2afc6070c02009224bc509002a0d2a22ec55510ea024c4b344318abe156405044238c9619144d189a10aae258a1f6c3790a0e36ac1ab43df943a2b142ab8abe80a3054404f80030ca61a02027c051000a013a1e6c58b0b2a143a1d2c643046e14c42b1438b848a033a1bfca151b9228ba178c3e9049a034214cc3df0952140a105c18102e1081e1f380ce82b7191c15485910bdd05360bf814c827f0b3c31041038aea1b82061c0110a26221a022c46509a20f64281403f86420c44178403b8006372c08c403788d203fa012c025006e191c322832b09f613d4192831f0022005400b814d04de040c09f4025804a00dc3238645064a0c7c01d800b003e09a41c5820a8077002401d86470c8a0cac27d8325008a0e5408188ef01862bdc06d803f1299030e01b84fb09ea107c1ff83f908ba108a022c03b0a2600dc32386450c96192419584fb09ea0c941a68541083e14741fc84230bb500ee01b86470c8a192458880a109fe13ec192831f02b600ec57b83a50a5a14bc5698a03072e011447780dd146d00ee1d2815b004a022c01b86470c8a192458880a109fe13ec27a852d0a5e2b4c501839706660cec01d8043004e081c56d800b11260f340bd80c30d161b9c38d841f07f20ff45828b09092e38ba0adc0a10c8e19143248b1102b62b4c2968025004200dc27d84f50532005c28d814300161cd405086470c8a19245888ad30a5a00940108325063e0c5c1bf8e3f05862edc29382230a1e38840e2437f97120094323864515760ad45fd8553176e0576111820282b70094010838702ba005c00580370c8e191419584fb09ea0c9418f815b01aa03fc134841f06fd056e01b86470c8a0cac27d84f5064a0c7c081814902b504fe09f88ee874b00dc5fa86470c8a0c9418f82690717097c52f415d8c8e19143248b1101420ca419281fb140614bc14c41418c96192428f80a9870a02a201cc5230281009601c815d070a00921bfc37f14bd00960ae80250072191c3228649162202841948325053214bc501838703f50dfe47780dd15ed057601286470c8a192458880a115a614b40ae8299806e2fd45d086470c8a0c9418f838a82bb192401c864b0a3e02a2051cb7116d217645ba408985320752012c039006e191c322832b09fe0ca4192831f004a224c06880cf001e0e1c28d834b00f209a40d04025807202241c3832b0112003c05d802509f60c9407f80488113028c0098088828315dc6e040898c8e191402d814115a60cac19284fb020623bc05d8039004a192458880a1007e0e14044890882831914323832b064a13ec08188ef0c922c440a080a081471914323832b064a13ec08188ef0072028427a831f029a253406d80d915ee297c28d8b4d00ce01a45078adb031e0ccc50186650d8d00e601b86470c8a0cac27d84f5064a0c7c01c80a3020605340adc8ef129a036451b4121875e020a051c6470c8a048402d84ff06520cac01c80d11126)) (q (ReplayFast.packedGroup 6 0x8a40ff851f065613fc192835f06da19440f981f904260644067854a8ca306cc04580910a4e0c5c194822901561084291851f064a1b7c10d874b0ca22fe236fc325062e2edc5e186f90b5e0a1438d43df865613b418b817082df12442a940ab8366022c0488527062e0ca411485230a3e0cac27f84fb09da0c940ff820307be02ac0f981f90426064400e80cf001605bc22483b513a905be19584ed062e04940b740ab87be0ed40d9808b0122149c18b83290452080c15885230a3e1b7c1b184310e962f841d08477015637b236fc3df0366022c0488527062e0ca4114864b0c8a10c444943df8366022c0488527062e0ca4114852309f613b41ef86df089216b236fc1b301160ca419584ff0a4e0c5c11481ff0a3e0c940f98213019e07e400e800f06be152e722804887bf06cc04580910a4e0c5c19482290406148c28f8645080616b41b183df176e2fe410d8a2b0c56152c5fd43df87be192c32486df0df1100e0d9808b0a4e0c5c19482290a46147c192835f06d2100c5db8bf904361946142837e812313ec27686510a4a11140d9808b0a1a191c322832b0e16184c1608e2915b2024236fc6fb0e0a1b7a048c4ed09fe06cc04583c9073a14942908091037206c44f589f1110e0ee42aa894b17b102460d9808b03fe23bc2ff89c3133e0244444470b8ca2149456c88908c7718ec37c85550e15224632889db040606ec0d881b9040213ec2768525088a148444849f187722f32448c4ed09fe06cc04583c9073a22440d9808b0bfe0cac27f84fb064a0e5c19b80ff008d25364a68ae693b719442928ad9063e0c5c16184fb09da1944292844509fe06cc04583c90a42276c0dc81b103760e741d0812b00160cdc448cc07080622424f5c6490c8a2b9c5718a730b56300a4edc31f062e0b0c27d84ed0ca2149422284ff0366022c1e481ff0b5a0e741d085ff0252275647789c3812a026443246f19c7e2eea328c6f10ca11d2e324874a8e9f022c18b8329045213b427f83c90c9619245db890907be1be437d87058aae1d3a37dc64b0c921bea328c1b301160c5c194822909da13fc1e48325050a13ec22286490c8e191410182b10e0a19644e185c90c420ee410d837f1456289c514865117d11c160d9808b062e0ca4114820305821c1471f89089387022c18b8329045213b427f83c909f6111432c83b90b5924d624886108e1718ec32486470e1617ec4ed852f154918865ee8621181d17262e48bc28e0b143432386450c220b0423b8e3f175e1c145e1490987722eba477c64b0c8a288c449ca2d0aaa28c23a5c8ef1212270c29689ba8b932ebc2148bb28807192420185c88e0b29d45d946898a5e2fc2310c42917d9100e324893514f61a220d9c50d0c8e191444986110916224c322850d0c8e184c0d984030a4a2dd42938b61065e184423b82b10a1219245b2842907ea1c1438686d104aa09642ce825f16e106ce322850d0c8e224c308848b080627ac29385210c42088c322850d0c8e224c30884770c260ac429289d504e206cc3a58c0293ab13b444986450a1a191c30982c10806007c4f5800b044607fc290832b06520c9418b81bd032227524f5c4030a4a0c9418b828713d5252619783568e971d2c4a48bcc8e9713ec276844515b21d2a4f5c4030446007c0de85270c8a143432388930c2207fc27d80070a42142419584ff065227ac0ed8213072e034c05a89ef87320d2a4f5c4030c8a143432388930c260b04276852106560ca4192831713ab07ec0b68403044607fc00f8329063e02c4063821691270c5c2018525064a0a1c2018b6d044607fc449801f0016148418f8329064a06f437bc1910dee07ea449c00908060ca418f8317044607fc10182c3025604941e780b1037a0e7c03c8e4b03b6085a2e4c935159214bc4f244038a1a191c32289d50b92148c20189eb1125248e18b8325050a1694491871b112127ae28f81990a460c5c19282850c96191c1e189eb13de303c5e185a5134217ec548855514f127be2918317064a0a1428f864b0c562f145fd82790e3637e41b185a91bea2a024f5c523124d1826315815f0df209e45db44038b92148c19584fb064a0c7c18b80070012224c175860907860e7405989ef01aa100c16180ff06e2080403c89eb1c9527be1ce8523064a0024003832b09f613d42768493025603fc100844900f2392c1b889eb94de198a2b1c5630abe191c0af85630bf62a2a2e4c50d0c8e19142e489d58c26274e160855317751c2e4f98531158511ee23d862f0e161c643b649c1802e06724dfc5570aaa1a2a03ac075042d1a2e197868a87bf192c32283de93730cbc6f081aa8d07191c32286830abe2ab42fc8aaa93471cfc395496782be1554540474f8a662ba2341c6470c8a1a0c55445c993461d3c2e486f091db153428346f18c92191427d84ed12cd172628e85c9175e2f3437880d5079e066431088ec8de32f745d7831f062e0b0c5c08203056a086471c45c98a3a192432285c901aa066431083cf0b9e169437848ef8c96192447746f188420cbc38d8bb70de20ac45988257086226d65ea86d292472f145fd88ed84ee1c6a2e4c6490c8a17241e785ce8c070ad45c445c9863e0c5c161851d0a1a142432486470c8a0cac27a84ed064a17240b688ed04ee2f145db8b7d056a180c20183f90292166c1158bbf04d2) (ReplayFast.packedGroup 6 0xc5c2fa86f70a960fee37d82c30406080411183c907420e742ff871f012213fc27d8329063e0ebc30282170016146c00d850f072e0fec0a1471f81220cac27d8329064a0c5c0038009080a0a1c07f850f0386064c19a804903f51c06323864515ca2a842fd8ae68df713fc27686df0daa0f2201ec1fb007a02c237bcad90a9613ec2768445065e13fc3768683040611dc11183c90dee1be63228ae707722db2376c4fb09da111419784ff05621b541e483a108ee1bb437bc62b17d22dd4378c3b912491bb62a6832f0c8a2b9c1dc870116c91b560488325062e0a1c0cc454b82962f0c0dac62b124d0666111801f0389052e32386450296142c0da819913ae2f720ccc54b036a0664603454b836a052c28581a3064a0c5c142854b1c7628fc304c15f181e21d421989be8aa718242a9454b89f613b422281a3062e0c94142864b0b4a2b64376854a8d770b0410141b5836a2f422fbc5070e4a373c386855f0e6906d60a5850b0122192432281b50d76080c10c854d0bed1aee71f86f101aa123435d41b58b9a172c2108271065e153436a81b506b51b562a6832f04651aee0a5850b073e10c619f840c836b10c471e41998dd6154a0a5c14b0122068c2fe85d28297052c0da80d5034613fc2768e3b0dbe12341e4839f03321bdc49141b59c7e068c2a98659062e0c94142814b0122192c324850f0ae6080c10c81b50bee15346078c0b04f217640af854f151d17de19781a30a0e1c7c3ab86bb0b4a06aa0a5c4fb09da11140d1864706520c9418b86f1050a052c0828203043208a404585a515b2057c0d58a61150a1b0417485fb05921c3415b869f0daa1d84355854b17b22c4c316816101e9152e0d185a5062e0c9414284fb09da111456c864b0a95052e0d18317064a0a1427d84ed088a026427a831f0aa6124c32c8203043206d410085f7172e303c39486210e620e7c13c81110296247a2fbc4ed09ea154c24981a3062e0c94142864b0c9217dc2b18279172a2fa415a847915622abc29789de8def13fc27d8397066e36d22a5c9670a951bc60d18e3f0582196418b8325050a0ac437885a513411bc60d18317064a0a1427d84ed088a192c1da85a515b2152c376c15f0aae2a02375c6470c8a12442ba86108d1726d412b46819b521b322e9c0910c92191427d84ed064a0c5c14184470ba5194627d84ed0a161942329cbc3175e0cbc323864509f613b42228bb30b920d6c37587570d9a1bfc1fa83f108ee194c12a82b10abe18545e246538822192432382590b3e2efc2ec858316011946226840e8c13191c32282c102de18522a5c5a515b21a2a1abcdb106ad108e12e8186836b152c5fd41b388660d6a04cc32f06622f22048c091036a0c9429380990652147c0fc801d03e6003c00580d5062e06cc04582290de2080a0dac609013206c40da852101220ca4192831f03fe080c21180d50dee002a304c1b301160c5c1948229040613b427f83c901222eec36f8e3e8c0725ec049887a879f007432941bb8c9219140dd8dc702bd06ee2d485af14ed02ae19584ff0652034400680ce813302440d9808b09fe13b405585210a4e0f2404c8bcd13e206ec10c86df03660cbc5c4805180ae01420ddc0ab0a4202642928bf90406108c1608bfb079e1b1a04cc0ab0a4e13b427f81b301160f242928091013208640dd8bd9065e0ee41bf83790c060d5c06a86ed172a1cfc0a880570d02027a0ddc0ab0a4e13b427f81b301160f240dd86f906fe1d6c1dc862b17b906ee05580990376149c27684ff0366022c1e48521065613ec1948325072e004407f8047019e02fe1d7839c813302ac293852109fe13ec04c8397003602fa04cc32b0366022c04880ab0a4e13b427f83c906fe1b7c714839d0c9607fc3a585ff012a026443488610a62215a301c5270a4213fc27d83970b57006c54440ab8366022c1948317045202aa2a5c6030e4d11764c0809310f9100e2ec85b286ff192c37d837f0a6614bc55f437f8c9619245748531158102ae04881b30116192c3248645065607fc1bf84030a3e148c5e18bf904361d2c1af854b073a1b7c2ff8e2908ba02aa201c37f0366022c27f84ed0806221c5e1851d079224242a58bb688070dfc10181b311122ebc5e1832f0a3a24243a783790ca10dfe04884030b56147c448837f0c120d8c71d874b176d22462d38325062e0a12304c51f06fe0d8c3a5860917f516ae20185a70366022c27f84ed064a0c5c44383c912120a142d54887840602440d9808b09fe13b471f83c90dbf12341d045ab942219243228a2b0b56289a201c2030366192c32484030a3e15241bc8889175e2424197865186ae1bac3ab871f08460b044768bc488470c7c18b875b0585100e2d382030366022c1958887111210c42018651058238a45be81510845100e1af86df0805222610d81b2910f169c294475b8122143432386450e83122c308471b89160b0a385c72f0e811c16397875a8a97192c32489bd144e14bc51240ab814228e429789c4812302ac21080910a4e0ca428f83250a961c140fc801d070e0dc2382c1b3011602442938317065208a410189d30122148c18b8527064a0a142a581b301160ca41148203056202ac210851f0ca20dfc5e185a51661194632486450862086c5db8bc3178a18ac0508aef0a5e27d22a5c1b30116024429383170652)))) (q (q (ReplayFast.packedGroup 6 0x4fe31f813e8ce3192459e45e18c8217822efc6410bbd18be31e862e8bbb19042ee461d8c7e18721aac32f06a90d661978358818b05ec062461f8c7e187a337c7190d59000e36c80028cd71b6436946698db21a82330c6d90d2d197636c867c8cb31b6433846538e1a1a7a328c70d0d2918ee386867a80b31d8402c46398e5e1ce231bc72f0d4918d639786928c671cfc33b46318eae19ba314c7550e6d141e392850689cb1c44272430d8dc60c3202cc67300b1000e32e800288f718fc25f85f9093211ea1f8c33107e10fd619883f482c305d40b0435b865e0d6a1d2c3d10749082e26a820a8c4f1924708438b83060e2a103c183040d048600a8120806f060401b4143802e050a060c17b0181189600989e081a7060c06940cd83060332065c183019503460c180d0819f060c067414782fe051a0a2c17f028905c60be817082db05f40b6456b8c9615aa2b4c64b0ad1159e325856681fb060407e40ff830203fa310c6470c5117ce32485f28c13191431c45f18c9217c22f7c6490bdd17b632485ec82d705f40b545ad8c8a18da2d2c6450c69158e32286328ac31914318455b8c8e189a2a5c6470c490bc60c182f089ff1d3436243fb861a139433486e486571b6c18641bb861a1b9c37240a3818e021204cc5070e421caa03dc07b012202642bb80a302df144c287407b813201ec0a4c6450c8e152a03dc0a300f6026427684ff02920f241ce8329140a0c7c18b86df058617f4100415f8c56390a0a5c54d0ac1052636a807b8cb2026427f84ed06520c7c18b807b079208a436f893a80f713ec276844d013201ec36f831f062e0b0c10182190b4a0c5c192828502be37e44db85a9037615544a5407b862e0264051831f029612341cc82c30406080410c80ad014e052400585a500f610cc4db414981220cac27a8329063e001c20281490a1e020c28a8216829713ec276844d01320e7c05180910c96192418f831702960b0c06a865108120ccc2a0414b862e0c9414285a50ac618245e240998122192432284fb09da156c1fd8bd1013213fc276862107920e8423b816f0772052c5b2874716e905be2ad84ed09fe18841e483a108ee028c0b784fb088a18ec5f28ad904e2024432586490c8e19146f685ad056206b4309850b0a8518ee31084ed09fe0f241d0847709f6111404c81bb17d22b644924621814605bc0488223033205740ff82710562188423b8c0314162f92310ca0506520c7c1cf85fd875e085a2e9cda90d6105be2ad816f0aa62eba0b7c55b062e0c9414284fb09da111404c864b15b216940af8a810ba611dc0b78bc31766155453a45d38c8e191430a82b10a9e373a2adcbd109fe13b42ad85d30bfa0f241ce80a3140a024432586490c8a13ec2768329064a0c7c18b84470b96173c28585430ec60ebc2ffc21703fd17f60518a0506520c7c18b8223003e05740ff82c3042e0ebc6f2812b073d174e2e9855b89fe13b419283170bfa0f242ad82870bfe303c5bb83b90dc117fe27684ff079213ec2228325062e0a1c56c86ed0e020ee43638b748bfb1b542adc4fb09da11143258325062e0a142ad8bc5181e188413c815f137e2a022adc317064a0a1427d84ed088a191c2d28ad902be2a1431585fb0bf219aa2a8c2b103270814100414b8ab6154405040a397a2052c05186450aee191c3a0819286ff088c00f80b883270244051814b0aee192432285cb08420cbc2fe819306fe2fec5b485f78a9a0ee46d6437f89da13fc0a580a30aee02442fe81930792143c32486450b9a0c7c18b86df073a0b0c19a8203035a18ec38f837e832702442878329064a0c7c18b8223003e05740ff81c10586064c06a8a8903f5052e05180910c92191427d84ed02960fee2ba84470b95052e27d84ed088e052c27684ff07f60f2405186490c8a173c2fb866116d20ee434445f7829613b427f83fb07920cbc1d084770bee2fb45bb842b0de117de05186490c8a02442e584ed09fe0f241ce85cf04e2142c1978329063e15346e7850705621c8c10182010e5e06b4367863b04a60cdc12c83af033e085a0a5c4ed09fe0fec1e480a3065e052c1948317178a2ecc1148b5d0a9a0ee410182b10bee10844928477074117de32486450eb10fee048831f062e0fec111801f0332080c15882c30bfe0ed42fb45ff874204a405c45f784e20cbc2fb8bed08561a2a2fbc271065e15346e745c98122192432285cd04e217da1fdc5d30147191c32280a307f6152e2bc874087f7028c2a5814b09fe13b418f831707f62f12051c6fb074211dc32980a317f22f845b483b914e9028e37d839d074211dc329854b0b9217fc27d84ed088a0cbc048864b0c921bdc1dc8b6516ea10a41fa86f90e0615543978afd0e46028c3938e2a8def1bec27684fb088a1bdc601471f87722dda2e4c54b029617245e246538a96052c38f86d50b931bec1d08477073a13ec2768445065e052c048864b0c9219145db8bc30b922ecc32983f50e061cbc39187270a1e15c45df85d90a0e2bf42a78b028e4f0cd4283855b12c51c7e36a8bc48df713b427f83c9076a1b54329c14b0ca62eda2ffcb77077217fa37bc325062e0a1c0dd46898c96192457185ad15c206b434489ec8bff13ec27684450c9619246078bfb0c4206ec57185ad15c214bc0d689ec837706ec32486451299152e27f84ed063e) (q (ReplayFast.packedGroup 6 0x153c6ea407180e2301c2a68a2f177606d42bb8be5066209dc4ec85071b4e1574407831716d906d60da8c02862f01ec04883c300422882055c2b10405028613b8a4280e301ec0488329063e0c5c01180ab03fe080c10282c3074e002c092812b01aa02841cf83a30abe085c4fa8b6d17ca2d345978053066201c22afc07b004602ac10183a700160c5c18f82c302560f7e1d7839e874f02ac30281fe845b28fc4d9419594a6233c06d891a82bf042c49940ab844601ec0118a2f180e02ac00583df032a2f942bb815e832b0fac10c8a2f180e191c32284fb09ea0c9418f8317045a0ac40fe82c30256157c1d083b5074e065412a86cd0d52052c601856f04d2107c52985f914a90e9e012825904b606845d2422d945e301c100822d0abe065412f83a68abf28bc6038413074f0e9c5ff4195945e301c4fd8195074f15bc0af422d980e11dc23c839f171a3924098419587d6301c27d84f5064a0c7c2af83f30e0e19ac07f8269083e094c464814181d225ba055ca2f180e02ac3158c030ade15dc50c8bff04be2f94603864709f613d4192831f056209a420f841313f617e4529410180a636ea055c223015601ec0118645064a0c7c0ca8017074e05041168ba504de04045f88b2f039e272a50cc6050401285e50c8a1b0bf2285a535c1c7033d1c3e26382f30e1d0e9e0a083a6913f23fc074889e94cf23dc075889a94cb1084350448f81aa123c0974a6185820802517c025145d297e0e681a694b725444e880eb1179295e13b825294930de44a44a4384ae1b346d3880e947f2acc0848946926b19fc04e40a3801a028a375c6af0315026604c814a82bf057c60146838046070a324cdd50b93373412944ed843207fa050c3c306fd00e66f8880e804b00e45f283310a16192432284fb09da28fc0508b8d0b9211246018683180e153431580251606375457983f10afa145c5ff46838a16191c32289348b9302845c6850b00722f9451f83310dd6301c2a685c88143142c01c8be5147e024432486470c8a02842e682710d06290c603861108ee37b2521cbe5147311e46f646838a16191c32282b10c260ad460340a1820a142c5f28a3f0c8e191427d84f509da112405082b10c26124c3418c068143142c51f83311806142c19283171472390c1438dcf0a9e028251fc0910c921914210842d0b96300a51cc0910c921914138827b1bdd10c61978dbc807305246038a3900f60f0c218803916da13b418b81710c8a15346018b8d0c56015c0a887cf1b7910c621888e49477006c00544318a1628e41cc80d5086125de4c7897701da22a251cc149063e0c5c36f82c306520c7c28d80bf146f085c1004a3593ce27a42ab89ba9467008c1ba4a318426004c0ce4a2f8122143a34ac27b0d2928b600d800f03b60132512c00f144928ae2bc850e874f0ca419283a6945300741164a278396069a512c1db0339288e130818a93f727ec12a4927838e249a378c6f106b528861bb84210e231c441d04a1f8d86252250ec329062e00840118228942b1b4412b4a0f8436069a506c0571b75282e00e83749413007400544e58ebe1392503c4110d15280e32f81aa92ff1c2c6ea48d991b203ac4bf4a0184ee373a4ffc05300e127f62a7850693f737ac1f941898312376435849f99b5e06a24fbc56f083d27d60ed801b038127ce15185f093e3005c1a549ed848215aa4f5c02303892786235846306dd277e28b841b070600541a649db817202cc4ebc23f01a5275621683f493a7187c3af86dc938b10b41f849c384e2070a4dfc27d035126f618d832104d126de13d8256936b05b405c49a185b208ec1964967968a2d0c1964963970a2e0c196494d84f2094a4a5c46f01fd24ee123856a924f09640cf492584f21d060d481c70e81248e2d989098e161afa3a0c741033d224e290889291df0a7c0cf472b885a1caa476c42906b1224e0ee81c083db07b4448c263152d223e1f1838a8e03097c380488988420d6a443c50906e521f618981fa8e430e5439048758c32184416b862090d30034026486185ba1882146c2a30bdd0a26146831105111d8e0e681a88ec3144c1c2834a8eb7145c20c834e8eb30ab42f747578e9610323aac6170c420c3c304474f8a2e0d2a3a6c41908161d2e003834e8e8f15e4207474184b2094a39fc3e10ad51ce61ed856a8e6f104c1f847358ae2144428747318022012a386c27b0e191cbe011871e8e5709f407a472980220e1c1a6472787020dca392c51f070a0dca391c1c903111c860088e0e8e3f147c38f46d784fa06aa344c6890e8519be33786d68e3f0e141ba471988ce17ba388c47707e91c3612e82528e130de4208834c8e070dec1ac470184f6094a37dc2710df3071c0e145858bb2161237bc6890a0d1bc632d83f08ddb03e4373c0f30d3a2a32372cdbb0da2094a371c29f050d1b8613181d9152d1b6e12980dd07e11b6612f82528dab146c6fe46d387c60342367c4110d8f09642d046c58aba1ad2356c2e10c411a9612d86968d43104c12f869f9c8e0fc2038c0bd1b8618cc038469b84ba1a5e1298dd3031912862b884a08d2b276439e85b28d27146c1a7468b8a36223a344c55d07e119f66d483588cf715c4384467784a61a6c0794673870e0074024465f8662197a185c63f0615188e31f86228143252c05046638022198a116c0110459) (ReplayFast.packedGroup 6 0x29cc59e8883030605f44b784fd09de0c8c2808327030207e41cb8060917f2c9c58b84fd09de0c8c0c1817d0a020c9c0c0871513ce2c4c0298a73167a25bc58a81f9072e220c030c93700c20e644f18bb1164a2f7c22381cd13ca22fc075895493c70c9c19181f90a02387c2778315091612342d68b8716f62c6c0e689e2926f2cac2468b8706f62c6a441cb19178d01860c1817f00c2220c02e893696572c941bd8bde962b060c0be8b270e2a279c58b8b1300a629cc4b78b3d06460c9c0c08019146a02c405981c703e608641da8399001e36d402483790d260ff45e38bb1034e27a654a894893cf2c5c2778323030605f418e8501064e0c540c0805700aa2cd44b38b3d12de122c5a08b3f0b5a387c4f383b513d202c410c890b146a071c0f981a7001e1b0402486c3149128d60c181810022011a485c055167e2d045a384fd064605f40bf8501064e2c540fc8397039a0dec485810712a927a659f8b41168e13f41918501064e00640568b1503f20e5c0e6837b1469279e59f8b41168e13f4191818302fa140419380b300322c540fc8397039a0dec4f1c9e913c615544f34b27962e13bc191818302fa0c741938315164e015c02a8b3512ce2cf44b7848b16a6169459f8b4116a213f42778323062a18ac145844d04fa3942593cb17030605f4589805314e62cf44b78b2b091a2dec5bf8b9109fa13bc191818302fe0c54145844d04fa2c9a595cbc717ce0c8c18a8bb1050a09e45954b3d830605f459bc021165f0f0c0594b2b97ce13f4277818302fe0d442228b2788662c8e43d805d123d29ce5b1848d16ad180e3018a72963312345bf4b17830605fc0904b1386460c74193831512ce123459c4b11825a0ac471c4b0f84ee2eb2586c2b1030605fc10c81fd01022c22585c5770a1d2c2671c8b3e960f0b3c30f46578cae095a582c1830302071c014804f162927360be818112aa03a445f4877830606044e688d3005221da429c0f9162901860c1817f00c201944294ad187ba2b42581c2a5053a070a580c12d10cb12b40a6444f90ca03a4422444b889e13a42254aff853e08f40d681f895fb0a6c2ee44db89b605c224bc3af092d2bee235846306e92be62ea85cd087617ca57bc3c307392bd61ae8ac113e212bc0a14af18a4a3822577c42b07e12bae26583c895d3070c17e829d00492b9628d819e951f006c0078ae5054e0a84547819e95cf084c1004ae5808e081c5164ae38956156a570c55b0b4506fe10681be95b708041018211041a2b66110807a953b14840ee851505520a8c54e819e837f084429081dd0a2a07f444981bf000a0bd40cf829d00f50c5e109831695af0f6c2b34ad58a2a040a569cacf0b592aae28c8534862f07fc100831715552a4e25a8a9295a308fc05380ce959f0c1417d8202959b11c4236814293f30bf44fc4acb860a2a2a564c615158f18642b886209567005c28d8ab295270cb4549855a958b135c18085a4957f2afc1ce4ac389920244232846302852b0602284d10286118c0484abf802e146c349839f13e211ac26584a707b2024255bc39d07420dcc1bb8a6d899229b2555c013042628c45558ab703411396272861e95730014559c20103fe06740d08ab305a22ae255bc2d1156d2aee160813295730bdc55bc23d00f52ad625b814c95670684152819c955b003c0f5819c9557084c0098a31054a0682554c0090e8e1034231844c8ed3008c3b44aa1801e076c5504aa5895e0242550c19d05b2067a54fc1dd0a42067454ec00503852a66011837695270b5c1004a9185a20802547c509038514de156853703f52a2e26b860893d7149c4f54a8586f629f607c803494f7148439a4a7989161d1a53ac20305a607fa538c4d70b590ae615c812d14ab0b7c10044b994aa12e4098424d87d209342b54a6f8c5616d2536c46504d5295616086150c3208042b886ac94a70aec1004a43875a0e0c0484a218a4e008c5104a2f83fe0bd414f8a189443070414f820305ea286e50d8202943b13540b84a1b83fe286612182d300f528160de89f985ea080a4e9c20d03fd25be00f896e9397060c0c0801b001e076c02349a1830605f44b7c2230161246e2158ba8914705f40c08da91b4e0d6c0d480ed01de228a473c18302fa06044738845012622ba467c3db0483090470f47698a4e0dca282c5050c9d19c61f285668c9713540b5464781ea0d6c322c6690de5181623185c789a20242094c2f9099e04a40b64075848a01d22afc27713f1028e063800d0146154e041854f85be385a281c0d309f708fc0ff44f588ce17c2271c4df09c2138c2fd82e913a511d615686708847134c18085c70b490e9e10181ff05a6091410b432d85c2156a157c475055e380a194c24d01a50c961c88546863f122c1cf431783fe0bdc1004299895212bc206426d810e020c12280d0804b00944d0426b804a0a62022c025008906d60128e24829300943b44091804a140a03dc025065901c6136831904d50096038814917ca024401280710a1e01ec2ba8c0280f701c404880250a1e15c45ff84130c8e01c432281b50562185423b807b0406287410082050122154c1f986fd0e0e1abc314866b1776097c129858504e22fc40e18a05038e108c5d241b5866201c404880250a1e15c40a4864b0c8a13ec27a8325063e107c134825f04aa104c6e68a5514a2))) (q (q (ReplayFast.packedGroup 6 0x8b44ca8aa38c2a30124cac61b09fa13bc1918315132a16942f785710c2d26560be817f1202181c2dd80e9124108b627783150bea16b41164931830605f442f8239132522a60be817f132a042c498415f82fa05fc0af489d82fa05fc0c0889d021622a2060c1390181285e08484a51365181e0be817f030222c408488a08a771404193853b1c3d08b627b831d0bea156c0be817f045608b45a78501064e15ac5578557142e13dc18e85f50ab608b45a78501064e15ac55785550aae13dc18e85f50ab608b45a78aa30a0205f44c8818111c213bc30383c9044603a45988bb88c0f0f0c0a88b6a845b05f40bf86070bf608b25a7c17d02fe17e40afc15f132d2d360c1817f063a0c9c10b801501052d261d78015017e0e7c0da834a968f10a439b4b458012122c18f8407095e2cee57d8090964f08ec10b4b23895a385a2a7c4ad0a9d2c6e351811a963311bc7014b1784460702434c0cf10d2034258ac07f15692c4615485930be52c3612280d2960b015c0014a81883610740484a6586ea0f641bb4a3785b20992505c39f07ae0e824f3c01106912796088825493c70e1c50549ad844a087c03d49a9875e0e6a37cc25b031b0634354c55104a918161c1834c85330f5c2bc82990af21d1c302840c8cdf14740b74545861e0afc5678ac8888b0cc470042b785ce0adc337816087df147c1c285130a89023e1da891a80cb0d6c32d83ee80c3023c03283b500c211dc48d40658df2023c1cc868b00ca2c5c05089550046242c37c80610922023c29383b507d613f427b84770822107c1f98517002e1bfc287800b0d5215bc095844516a2080c5a9821902951be658b8065014221e4030890b12aa149c011832302fa05fc193831508ee096c37c84131352001c008812d05620954368855d07ea10841ba871f067a07ec28781c3050e15bc5a7805316dd26a618e8327001604ac51b46f987e627ec37e870705621abc335820104a6081413886f9030d21e6191831d064e0c5459d805316b102860c1817d12dd01960308323030605f40bf8315030211dc5dc8065014226a402a8b7f10f200240588283043209dc0d586c10d7e15746e683f507e6094c06f8a669353060c0bf893982422d0243ccbb900ca05f40bf8001092204b45ed82b10a9a2802050c18302fe04844aa4065811e0e6457b8327062a08a40308323030605f40bf818108ee2c5c10182b101422cd414182771bda299c032805d10f1242e485805300ae2ce2485cb3500aa2d5a047c18302fe0484047488588560d62047c939135a13f403083eb11d22cf4277818302fa02cc22383270d26023c191801f03f214041cb890b13c626a44428b1e93c72c6c442c37b085622124d4c8e9030605f4059893900c200240bf8477135124e6474818302fa02cc00f8009016e08643498b3d011e05fc5d68b1712162c445bf4885830605fc0c0888511c624e44f2805d160926b6474818302fa02cc047801f176a1a4c59e8bcb001201840bf8477135a2e1c090890a935b05f40bf89a9825a22fe15888be91d323a45b5499f8356095c475c219015523a60c1817f0242014c5a548e7809e012400781f28cbf1534283444580a6197a047c18302fe023c0908444910705f40c08a81135203a4474460382fa060454389ad01d223aa222c061030605f423b844500c20fac27e84ef0646060c0be83151106014c5a88449050e10b413d86029107018459a865f96e60fac27e84ef0646060c0bf831508920a1c216827b164511164b78b3d0d2602dc10c888308560c54191828b07d613f427784450cbe0fd437f8da91b4e239c5e08b5107da06aa473c35903061b5c59f8b1f07da00b443d4883862a0c8c14583eb09fa13bc222818302fe2d045eb8bad085a09f4591465f87d613f4277844511062f5c5d6842d0cbe069a441c31506460a2c0c1842b07ea1bfc6d48e151b4e069c59f8b1f07da0d6443d802b01e5023e38a851d02de11dc03084f709de0fac2ba8493162e023c28e817d02fe2cf44738b4f133e278c004812d0562220c6f649e394ca0dda4cfc277133e2cfa473c05311ce09dc5ad899f80461c92473c05316de1a84441c4211bc5023e1f584fd09de05f4441837f12aa111c047805316de10ac35083ed830605f40bf818107d9023e4aa8b35169e0fac27e84ef030605f40c0842b088e239c350844f01d2023c4cf49559682014c5af4883830605f40bf888316822eb40298b5f016e02cc10c80091621220e1f584fd09de060c0be817f0302220c59f805316b602cc004812d088e0ac421583ed1bd9220e441895500a624dc5a7495596de24de21582770d4122fe21582771bd9220e1f584fd09de060c0be817f030202dc0598219000a00240968447161a10ac1fa86ff1b4e06ac1f6c89f00ba113a030c4ef030605f40bf84f7164e018428e893712de0fb405b80b3043200240b785750aee2ec4588849287db2c9c030851d162e0c8c18e8327062a0fb44aa896687db0e641da8937167a018445f800100aa220c4f18b8309222fac2a6851307da13f427b841f068d278e59380610a3a25562bb816e926f24dc02a805314e524de58b8b3500ae2c4a349c18302fa3772030c8bf162e0c8c0c1817d09ee0c9c0c089e71626014c539896f00c2006451a80b303e60e640078db500921a4c1fe8e2680c3279c58b8b1300a6) (ReplayFast.packedGroup 6 0x2243108aa309ee0c743108916811302240bf804100fa045c0c1817d02222124488890307aa08e43218181112a08b40b9857b015a241c24c82c90c3e1d94333845b08b2118447e88ff120a164c15988f504560a4c27140ad863a13dc2ad8571015a165c28740ad808201f408b811102fe05f447a8181112a0f3406e88fc8113010403e811702fe05f40888181112a13bc18e84f7062a12f425f88ff045618242d685bf0b86143c30b86210b2a165c47e80dd11e901f60c1817d0a020c9c044885f00fa0f542b5899280fb1404193856b008205f40bf808911f201f4115810f0f82264c6dd89fc80fb010444e807d1152118414d80c502fa05fc04488f9093608b42778173063a13dc18a80ad0cce1d443b286090b4e042c2ee40ad808205f4044889d097a263c0be817f11f213bc18e84f7062a18242d685c30b7e185c28786210b2e02b203ec0c502fa0224020817f027a01f406084bd097e263c159822a818b05f4044817f063a140427b83270c8618f431f89930456265c70f85df0c4101f60be808902fe23e4020889d045a13f422d845908be26344c78987056608ac09f807d162202b606c896a80fb04ec498817d13260acc09e818310be0c7427b8327062a0604295853f12a600a414b80c50d0a13fc0e981d5034606142ab855512c2262c11480ad04022b241cf8217166601f4023413f82fa060c42f817f11f201a4199898882771404193813a827b05f40c1885f0a020c9c1ea83d31326261c09dc5391c3d0306020817d02fe022447c849b02e6199c3b2804102fa05fc04488f909362274116831d09ee0304085c57b0c4204fc0af40c182fa05fc47c831d09ee2c1c4cb86210b1e036c4c64089811213dc18e8995011208b4551408982fe01040858501064e02242b5892e8113010408584ef02fe0c5430485ad0b4e15d406088a9027602242e185c5125603bc48e413b80822274230829b030605fc085885107aa190c2608173063a13dc33387510bba15ec3108616818305fc085889d0b3203a448e408982fe0c7427b8499092a24cc49483cd0c4101060448501064e06ec0c0808911c2056c5588461053608d40bf892d030622040be899102e6030409d8040818305f40a98990808301041ea8239027a0fea020c23902b2055c18680410181056e11a8089030223840bf892d030622040be8991045a13f41918173063a13dc118815b052e0a4414989dd14c6290429d8599155e08ac1ea84c705c618842f78475147e169c54d84a508be1c3a171c18111c205fc496817d132205cc2bd85930b222a9c51f849f08b6139211ac0890a020c9c32181bb8ad62aba0adc089046a08c40ad818111c205fc496817d132208b40b9831d09ee1b743af80db154e06ec3108a3f059f129409f423582fa26440bf82f305da08ac2cc8a62846305fc044892d02fa264418e84f705960b3c52085bb147d06ee2bd858f147e129430f415b8306220411a823913ba14ec5574089845a060c0be817302fe181c1188109058e219c04484dd09c2137c22d845908be11844d289a7133a26c40ad82b304560b8c17281bb046a08e44ac861b135d0b9627e817d052e0a4c4ac89730b2611d2171c4fd064605f43b787670c5e169c2f7857b0b1e1902159c4ef062a16e4304415b82fa05fc17182e912fa1664115408982fa08c4084818310ce0b1c303832302e605fc18e815b12b200a411a8297056608ac48889af0c860f5417282e312fa16644d8852f0272031406c868512e61c5c27f85e1011215ec35342e5852e08d4014830d00820b9a159c607052e060c0be810910ce08d401482c702e61404193863d05d20c3409c8041018a0f543a9415b82fa08c4084818310ce181c116817302fe0c7427b82b305ca0c24148829b052625f44d889730a7626bc1ea85990456056c2d385bd134e130c317876d0cce285c2ddc5910c41056e0be817f02121664115818310ce0f5416384fd02e6056c1468a17136618542bd8c0d0c3e1d9431686668b3313bc18a85bb0c110b96118810902fa05fc2cc82e505c60ba44b2897d045619ec48bc4ef062a245a33dc1ad09de0c8c18e84f7064e0c542ad86210bbe07cc30485c50cf5245e3048b550b5916661188109030605f44338501064e166411c87538ad626ba320c61f13651666118810902fa1d4c4b9860702e60acc16381bb0ece0c7427b86410c42166442ac0db13491d4e11880d90c0d19061188109045a05f450b813f1365186e28083270a7a387a173c13901890ace0be86430c8226bc29d89b08463181c0bf831d09ee08c44a38621056616442c7891701ba24f2159c4f7063a05fc11889470c4205f448082e70c0e140419389450c36387c4a18ac7056605fc0c188550472118414d86410af613bc0b9831503761d4c57e4ac782fe08c44a384f7063a2656563855a8c3b15c430c461b89ee0c742ad86210ae218642efc4ef062a1c54304423182fa05fc48082e7030621543038501059226544a285df0a5608c4230829b0c7e05fc1918173063a06ec3a985e10af615fc13489168bbf186c14d8461169e185431f817f0306215427781730a020c9c18a8e1f128608e40dd87530c3a2d4c2ef461d8ece186c116861d0bb230045aac5750c2d2bf657e8b538b4e18225a7c22d1809244628083270ad508c61188239122224ec4a149958c36)) (q (ReplayFast.packedGroup 6 0x49c19f814101c924be03b8065192124b666e88cb1a7924ae4658c72848f091c70f47538a361d4a494c41315dd2476215886891e732744658c748aa701546dd44ad8a2e34ba03bc5050df1019628d83af0aa6019404588f301aa12b403b491789c2376c440409b8cfe026a479c0bf075e0e7c265851b00ca022c1a888f3079101961a883af00c9244636882549213122c1d04647886609ec3234907874208641da805084a309dc12848f991f2015c0a883b51b8620341d086a3040a11dc10082b1023d241621980f489b7136c332490384ba063247fc491074123e602b88f891fb096c26fc27709bd23e640684ed00a123d646486f88d6b015c6de418d8d6a1b440c6469784ee096c34b48f3800e05ca470c6b10d66369c6e68a2711d60952465c009030d23261978a0c918b096c28480090b711be636886b50df122060e58880916b071414f81c08a0b10ac361850491530cbc582489d876a1db2446c1c7137d220613b81a890d30cbc3b7485f84fe07123b7c0030dd31bcc38385028b2f0ee44a4418793421424111819903ee28bc0ae41238d6e19ac0c640658a2e0192051c1c1038a0a7c0fd4065830e048c1ce83b5073e001c032885f10d2144c2cb80a31b39165e1ce83b5073e001c2cb80a387fa028c05d86e906f20d22374c9490dd219b43b7459784ba165c6ca4869873e0e741da80071a9a0c7c1fe832f06920de44a48da913b2219e2a68d5a90bf0e7405180a718c60e7c61e851304ba0e741da832f0012001c28488670c92276438e82711b521abc0e2886907fa217a434cc55188a072c51148678a9a315c18f8c668edf03e401941878a2e061a230c22303fd061e032839f08ee0e741da876f10ce144c2308da306f6073c4a4825b030d219e2308c6290bf29241a4476f8ede25243778af307e6104c6ab476f987a0dec3a9c5131aa51bae08980f48247145c09145d384b6073c0c5876f0d61165e0e7837b0ba50b7e13d8e56824701941d78077800e0e7c1ce80a307ba0344136831b024601da0c3c6eb0dd1056e6ea84c70e39056635b85968147001c0ac808501060b7c3a9406581460194063815a819300241cc81270165019605180d500ca096c0048007017e056c1d78173030603241cf84770996048c2418091010e0e4c1028349082211bc43481c7030e1ad42ae83f319e9028e42f83af0145217e00380bf075e0e7c2658553095a21460b983c8895b02fc1d7839f0996001c2564553800e2d3437b44ad88fa0ff42a980910726279a051c0c7000e0e7c25680a28f83121c1e4458f839e36ec2c746c58d8a288a3b7c6310edd12b625680828edf0dec0e78a7c8edb10ac1ad446188260e7c23b83f30dfa1a34357800704c211823b3c10f01cd1d9621586f08ebf02cc181816c80cb337466c8cd7075e10ac20980648ea7385c03f875280ef385c03b8753895a0e7a25bc4e709e2111a040c081010a12dc70b4751841e08023a6c07b1c4613f422347178396072461143ab875602441dd839c8e230e841ce84c90952124a387c3c107551b4e04086d3010d1bde0bf81830101074e14e81d28dbb0b6454845d38316174c4a4469784a61a5c36682051b4e37cc0ff46bd9bd60fc2353ce5508051a163798358894b0bd403d43ab875612922a9c3ab073a0f742a9467b861e0c6c18c828703f6070a331c50b0a12198a333c2d51c2d198e21b8afb0815190611e81fa8b8f0e8450585c68c37006c0e14607947a25a407588c48c0318044b880e91195180607780ed1149178604182df0109177e07e88c88bbb0f241ce45c9860605c22e2c23f01a116fe0c585c90d6516f635b866b0b3116ee12e85988b731ad436885998316071c4e182528b2f19ac37c45958a9a340a2a9c55301091646240839e8b1f1ad40c5453f894e12bc1cf453b84fa06a448484028a7311dc1cf45058aba140e1ad84ff876a1c42032c39f073a11dc1da806489db0814276429989160c7c14c83a089c7129c04844e184ba295a26fc25303921bac36544dd8582186226dcdb91b9e23ac0d544c78d5e37340c644c18c02161a25ec21514a512c615a8a38894b0ec4048449b8926010224ac2b508f227ea23aca6d074111860738e35026e223222fc3310ded11662918af887d3008455443cd83b62a3a196c51b15e90ca61c08a4282e70f5c0b941578ae6055a192c0530a090c361108a0486132c342814307944227aa179c51306490ba610e89d285cf145c3a641b3865e06ca044c51d011107de00f8b1683eb07dc19081f485cb145454f42e3803a198a164c2df16290a5e2938a9885270c1c26d42918a4e28ca11cc3e9065108d625a832c8463146c4f841d7838607140ec81d715b103fe02482ab01fd08b61ee80ce84570b84258855a83ab149c28741d385a209ba0ddc25b031505ce27984f907b2057e1a583490a2e107a0adc3af02b30484091839e82af106420580070699054e2198358827f268c35e413d87b20e7209dc1a302fa05fc19383150116086c11488f282231494287410b8c2e18542ba8a8a818b086405b40c18aee110420740ad81d603a443d40898a22178c2a0404182fa05fc0988041171501f60be8181116a260c07689aa808305f40bf804100fa045c0888181112a13bc18a8089015a18242e185c511fe03b447b40ad845a0c7427b8ac918090226116831d09ee) (ReplayFast.packedGroup 6 0x39c2c3822f059a082436482ce892b104c24a460b829618ac305460788d2380a300c6010c0d129e25384cd012127964f283f2960f2cec1e44ae58a4a149c2254ab1802e2b92396c53f15611c161ed89ec8c17182c382872c801b003451d4493892612a41ce44ad816212b405a4afd803e06f2538cacf14e12be62b980090816001428b8a8a95eb15cc206415384a61b346d4815295d3020c1ee80a504d92b662b9841908152b1e286839f081a103c2578ab188c6171a1abc37b06ad2abe253846309920242545ca8b06992aa65058e3307412a9653683ad008a0e82545c34f14da1032512c34d0696118c55249f5875e0d2a4d8c4d90791137626e88fe93430f9c58644b9897223fa4c8c01b144922064d88a7890bf0cbc6dd4655866219521f4c57907d11c3e00d89f48bd7147c2f543cd86420f32371c51115150f1e01083c682af145c0ab4673802219ca173c57305cd1afe35f84890e1d1afe3878483075507de215876e833306640fb815d044e0bd437142278a4a007c11189a110be089a0c4c88103961afc0c48dcd13212866291850e862f004c18b4893876a0e6a0c3c01f030d1bae21582770dd219a433580030dd6095a30dc5151125079629081e50c351c8e00f8521143106960e486cd0d96369c35781a509da1c8a475c6d711d626da553c42d0d412a7e0f7800f033d089e0fb8223044e286a4cbc021132d1bc61da86f0924b1bbc3798dcd1b7224920d4c429035128664d0822302ba07dc0ff82bf03c62862483c42904f2241c3744a259542272c0ed8a25041a2a7a35ecbd71a8e224c6c445b38b46166c12c85d704a639542d941a98d7a0fc437f87071b4e19ac0d4894c8e8309dc3a041a984b2093c0d446bd88521af46eb4aa388c61742113c281044e071254fc30d00f52a6e2a38a99849615aa547c42907e1224e2908892951715bc2f1859a822315bc08844dd89ba1aea535c54d1a65045608a8dba94c70924068469d89a61582344c6890401045621686530aba045208bc42d04f62a3432a869d1b9a03d408b89b68d3f09ec216869e92cb014c4b2480f84f2203a52bcdaf101d295607c80f294a715346bc45df804e03e42ef40e5923a0392524c54d1a69126e18a84f7063a0b0c24d449584be125227ac5231c110a8e15184f4942f09ec50b44b98582124425c810a948709dc13d8d6e9483071c13885be8e570ad44db4115822a1caa4c7c05702a2290454645eb871217ac2a0411f80ae054408f8a8c8b97263c2e546c78bae1b1a520c69d01e928fe161804093eb272c4fa4475967a0f0c23a8af6947b0de453e4a3984260682519c5e30b9508ae2d0822b0b3927d655089f503b628940e1819f04760bf4581807a835329ac0d44893912607740cf8ae9033928be58180248def37c451742fb85f6182218bc31704261bda517c2770c92249c0d4414184f20502513c5a30b360aa427a4a218a7e101a50bc2771a29283613b8dbe8c53110406b45858d9618a42c24a05860a29c24fec2b104ad27c613b86e493bb15346d049d384ee195a4e1c25f0c9126fe07c80e493671b74581826481ff015c07f43c788860f1c1bb49b1801214241bb8a650a160f045a248c581aa344207fcdbb1189012e07f804a935f12441cf44dd9596124426e40998a9a02624d5c6c10351269e4758050934b1424004899693471c3c24384810755267e1498130823f18dc08f468983fe0ac44cc4403885a09ec34484028e1f0e84387839e933b1764216869493072cf44c1499787862cf455b499584ee203a4c9c3a1131a0e7208ac11507e9261e2848009130d26462a88256931f17441808a70931b0e643b48a6d052d262e13d8a6e931310ec1ba49878a7e2cea4c1caf707861da423a829692e70b24098497188260fca4b5c27712cb36ec0a049618a1621d2093c5090012199432486b7024d254e12e8122928f0414706494581ea045c12b48cb82ee05e407046fb9a9a0354685418d821a0952093c6fb03750196465812701aa0634032892f00aa24c628d8c90925f146c685492b80aa3242483cdb90cd6267a465c51b1195241628b8d569197049c1978dbb0da203540c680651922342c28b8139120a355c66d825f1196094c13b8d3a8ebf1d7c05a490582a22a3401d86370562046c1018477120d049e28d8126920705444824127831a049c6a648f380ae31fa30bc25b065e24ba256c4d902d90636197861701aa2514479818d122e240c6dd805500a624c20c6c8f30c2e0354197825b031a36ec02a84ac91f336ec37c48f3928a0cbc032861701aa23cc48b825d190223e44958c9a91e7145c641825b11f223cc35cc88103961ae435781ba928b185c06a832f128a251c4818dbb00aa144c69449478a2e144c6d1494580ca250e2898cb88c2f250c4a28917128e09740c2812700ca0cbc0c681231b76199402980d70c2e33d4465854d1ae1251e09380651961251609385131b29250e093893d8a2e3672499c5170a26365a498ccd111963442497cdbb0319049e1f58126925b014c66346178a16298416086bb09222c9c17086168cb7221432d8aee923b1a343654145828a0b5452a422d849208b2103c047040e0132093c51b125e049c282c5050ecb09dc0a0c6c10da2267a093c0770856247406b80530a2e01c4496841304be1a843b28aef076a1bf41d0839d0d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x22e4062832303060c540c08b5b050609dc1a9c87710da00ac45e4251818a060c0c0810f009e0d4c5f78b6b165a2ee40e6810f04a10d4e0c1817f0c4a2d2a128c18302fa060405e877710ae20fc0748586834f09dc4b2410f8646060c193818103f207cc00e800f00910316191818302fa0c9c0c0896f018a00643498353021e069c1af88e6834f060c0be80c5003202c410c8693076a25bc51a81c704a22f8c5dc8bcf0eda2a540d3425186a603140c1801902fa25bc1918327146a07cc007810f0a1202c410c848b00820ac40fe81a104b209445dc410f967a060c0be896f084e2ee40628183003206040be896f06460d4c1938a3503e6003c02483790162086434983b5021e1d9413b81fd0aba26e402084e117ad109e1a980c50032060c0be896f06460c9c51a81f306b3146c7044353818a00640c1818100220e5402442b38582124402040c5967a0312145c51f09fa13bc289871f020606965158448822b0c8c0c1817d062a060413b8283117a254443680eb005627441ae8876821f09dc34440c5834a15d43378747022a0acc1bd81a50aea0a2c197818302fa25bc27e84ef064605fc19381f9084e0d64425844f173e0d4c223848f170e03143278061020e043c4ac40c5830605f46d388a3034e0ed4062435386f615ac21583531656228c0ab86b114462fca2b5c183030216d2227c5750516060c0c081431562146c704844f0ad62cac21585b590de00ac460456b86460c7420c8268889f15d427e84ef09ee113a1acc575051613f427784f7005a00bc45c81430a3638241ac844f888e0fdc2e18a6886b3060c0be8181107a0c8c18a884501de0a0c42142b3834a15d414581150e8e060c0be896f06460c541598359050622aa1acc575051613f4277832302fa05fc18a8421088e123c1418323064e07e40c1817f168a273445c862504ee2dec59f80550d090ace0d2857505160fa44558323034a13bc27e844715aa1c54193818302fa25bc0f8851d145615d4210828b022a0cbc28084f70ad60d642a486f305662584030800287d3060c0be896f06460c54141428b89fa14043378396834b04540c1817d12de13f4277844d034a1b04368874305160b1613b827b17810ade1da8748851717d40c1817d12de0c8c18a828b011605fc12b82b1040608640d58bc1086616d4129897b123e18b41628109056d06960c1817d12de1d1c36181a507d20d6c1ac83b5016600241978323030605f40bf83270302113c44f802b005a22bc46081f11b761894030805d020e2ccc59c43e9886609dc5e041a58d86060c0be896f06460c5414581a50306060443d88d500560d620d2c6c3030605f44b78323062a0a2c19784ef02fe2c5c24786d7034a25241da80b313360fa236bc43317210696197817d02fe06040d2889b114e041c6dd41a5865e060c0be817f005636ec427810710b904563a3818302fa25bc2778323062a2eb41418277034a010415882c116fe1b5c5eb89b716621b4410c80b107d22f1c19881148daf2eb413b85750ec61b5c50a4763830605fc02a89388daf2eb419183270ec506960c1817d12de2eb43a3827706460c54141832700c2069436086d717ae15d43b1c66f03f22f2c0e687d51b751b5e3a381a50d821574270c477091627545e341a580c2060c0be896f175a09dc27e84ef0ec62f2c0d2844d17ae1b5c47582190da202c46dd8009066229e45e341a584ee2b5427081a51735138656a8715173613845e94747912e122c0c1817d12de2c7c13b889700820ac412b86cd1b52369c3a38b21004226640584747830605f40d58219016202dc00483b511121d1a44bc18302fa25bc58f8b25112e0104158827704ae19ac59e8b2108561ba244bc477164a060c0be896f163e2cf459088bf167a2c84215818302fa25bc58f84770406086413b8a029097060c0bf8181109600ac44b4b5d8cda19322cbc8a90de6165a5aac00506992d4e276806e827704ec589cb7f137704e45a048b996a62c4c5da486b937621ac01588b8884f2eb42138b1e96a707240e68b9e90e3060c0be8870969f19545b1411d823a1a8c6e14b4589fa0c8c2808327072e07e443b4b3b96be2eb4277818302fa1404193831504520f2410d8870966705f40bf812e8d0b0cbc3424a69883221d24fec3410819266e0308dba92f314840b7442786f62ed204ec09d084e069a489ce090935238e32a8dbb08ee1b444fe8040909b25bc1e4413b975a13bc0c1817f0a020c9c18a8b5f079208a410d813b109a024c48948d3870a383a24dc4ef09351a160018684915705f40c0897911a622ac07788e292f3266c53480eb12f1266e07680e913352c5e215843317cd284646d88d50b52237a420c02f005a2102438ca1110e2024c4af45fd863a0c9c2fe4b1596b627fc59f4b13839e07345cc4a73820a03545398b1313fe2c92588c4770562010254fc515153d21fe12181f8806f0aac01b4547895e107a122c5130a8d079e28d801703ce0914027475d8d1a26fa322c64506b118be0e1823d0389187e28a887e8987130c2fd862f0eba187a3a7c74f083d26ae28d819c8d930bfc0b446918506089c1434607841a079c0ce4587820226aa252c6330d210916122819c85b70b6c0a642a18542181a167c2a11c050b3614e84a4845f0cc46dd40e58826097c07286d88413104c5118e351bbe) (q (ReplayFast.packedGroup 6 0xc9c0af851b0c4a242c0cb81f90a4e008c4f58a2b034a0ddc10c81fd076a37f412c811704aa0c8c18e8327062a1b34368867f1b76027c198815112c5045e0238b7316ae2d8c1988116832f146c18a8323050e1404193819d03fa387c4f58115034a1a24162836282bf0c5418e8041058604540c081830ce60c8c19381fb063a0c5402082c3018a011c14384a10d06065c1b340e981d2180a084c405022a10140af860f0916042427784fd008e112459e8315064e080c1148297076a113a084c315008e0c8c1438331021209ec5f3444f889e2daa084c32302fa05fc18e8327062a0cc440487bf0f5204244b1444f88ee113c5c5415f880a13bc27e80470916112424d839902be035c005415f89fa13dc1b0815e89370dbc702839c880b0c5418e82c309362cf40238323050e0c9c10182290a4e008c0e1800b0cb6101428746a391722ca458e81cb163d180e0be818114b503a607480ef01da381a074c17d03022304074895686c70c54277860906c6180c2ab8a1286c70c54277860902fa0d8c4af855713090d8e27e83230be206040758363142222f42978bf68d1305f40c0868911b2220a349c17d0302180c07780ed116d1a260be8181110603bc07688b282df147c0b74267818a242a09dc2330ed9046e191818302fe0c7419383150242259a023c13b0236011c2d583270a260c7428b83230a36099c0fd86a317460974344817d030222ec2df80e9129d011e289851b0a12060c0c080070012196c0e1804704e21a4c351c51717f91a4e5d1825d0b7e1a2659681cf17dd196e03285130a360c8c0c18327030207ec3398bce82770c8c08d851b0a2e142428984fd0be6142c18a82830ba2173427785ad0276046c28b8513062a13bc27e83230be6142c28482830b9a16b406285d108821a2209dc0c506ce0c9c18a8323063a065c3a6411b8276196c35886890d2601ce197817f0306048418e8315018a0b0c0208201040611dc03082050432046c0398a0d16f5046e5068b3e80e70c8c18a828302720cbc6e186a30c6605f40bf8181023601cc1d1839d076a1d240778a668d2705fc0c1812106460c541418bad16fe2d0413b89bb00aa1ea44b546898d261a22358c57714311a4e1938315045213bc18e850106a20f24101871b07411a26191831505062c3c59d413b893615d40bf818302420c5432d84ef0a020c9c28780c50a460f2411483a1040611dc158813b12160cbc3448b7b023e2d6a344c32f13a51a1600389fc8cb7149458589128c6f13f427b857713ed18b64fd8b248c3f104432d45b59bd20e722cec0f9151a18d40704587801e187a08cca8d0c6e0462270c42b0e91113e4d3811e80db01b4270411982a20464588844e80db060c0be817f00da23ec033886280db060c0be817f00da01ac424456b885a1952270c18302fa05fc4ad88f100d22162247cbc706a62dfa22ec327062a2cf4114444f82a22c6c6e144278c562a1a1acc1390ee50d4e06a848d1665069e1bc8142832f065c1a98197022a069c28d81a4834f0d6413b819706460c5414184fd0be613bc0be842712f626040d385a90c1226120d3c17f02fa060c3df8625034e2d42213c18109fa0c8c2f9831505060d6413b836302a2109c22785d917f9113e1598b86884f0acc5c8436391b603ac5414359832e0c8c18a828309fa17cc087818302fa06045da8bbd06a62f0413d85d908ba236c4c08a7701d60d745414353822a0d620cbc323062a0a0c08780c5030605f418e83270302099c0cb8bbd17320974300835d06c62dec0a8896d10b60254114895c832f0c540cb8115034a043c19380c504520d4c0ff4363818a0c9c18a82290d75065e191832703e60c741338315050613f42f9811502fa06043008197056609dc27e83230be60d8c12e817d17562de45cf85d902a226021b1c17d17e62e9c5c781cb02a225421a9c335169909960c1817f063a0c9c0908216832f15d42e84115821e0314191831d064e0c54284850d0a4e147c1af83630452065c132835304d204540fc819f06ce0c8c18a828302fa06042138bbd17320974300442786460c541418277043621c21b3cb5b16ce2dbc48b8b5886a7001c19d840a84cb0c9c18a8527018a08a435d810f06ce0d7c1ce80d7066e002a128cb1f17620cc458a4197864e0c5429380c504521aec0ff84ef0a46182427e851f064617c408783670a1a142418e82510b3a166c3088265032e002c1fe80d684a30c9c18a8527018a08a4101810f06be18341d0410f821e147c1288375000a1cd427e84f70a26234c515841e84a3043c28f85130349043e0878291062a0c8c128828700460acc08a8353001618a41484353862a0c8c14382b3088209c421080c506a600545b1890b0662238a1a9c441056609c429381a508420314191818302fe0c74193831506a6263c4b188e30242242a1a9c441064605f41938331164a2f7c5c1851b02a207ec5ce81cf0f710946191810f0046149c0e183270522069428d811503f5069627e84ef1c12069208ac183030219ca087c1830302043c0278251022a2c7c59486b916390456128810f084e043c45c8323062a0a0c1a989cd06460c5414188b909fa0c742808327022a2ed45cc827b1782148c25085f3177a099c70f825d138e14b44e44353830606041a94115830605f413b811512a221b404989ce884f) (ReplayFast.packedGroup 6 0xde41a6406d808e05f40bf806d08ee04bc06a8be3008e05f40bf806d08ee04bc098805f09de0c541988dbb00061b44383807d0742028c2d6804701aa001c15884fd09de0c8c12b825504e20964056842106ba11241f8841111a60d34285851708b102b60c081830ce600240038323064e1c7c08a85270d0627ac32d81fb03fa0682051c17d02fe011c036847702620ac402f84ef030614044e9884d175901f60be817f008e01b423b82c10261018e198805f03ed018603e818302fa018c4b7806100be0cbc1cf8477013e25ac5d8409f8856017c32a406380c601f629c806c80e7145c088406386a213bc28085dc80c30d4c023405f80c20e7c277804702fa05fc030812f01aa13f40398447001204c40c188e9016207f41f4809f00fa018c02f805d121e03b4486409f91d205f40bf804700c204bc00481830162088c1d7821902620ac4584406380fa13bc023817d02fe018409780d509fa01cc2238183015a060c0be817f1092018c42c407d89de011c0be817f00c204bc06a84fd00e6111c0c1818100fa211442180ef107901f60bf818100be017444c4073808e05f40bf8061025e00240c18b2f11d101b604f806d00c2011c0be817f025e035402082b1030606045e7867300fa03ac039890080fb060c0c08061108e05f4458808d02fe228402e818302fe048459e8b3480db027c03680a3000601f2051c047020a0cc4247407d8e0e027c0368047020a123c1f9809f00da011c082848f085a2f5c198841317a6145c03e89f102222eb203ec09f00da011c082848f085a2f5c2098bd30ade145c208807d02fe060412c80df04b6168c4508b9b092237f411a868a80fb027c0368047020a03b4247833100061b9438380dd07e501b6210807d01d603b40368b3d01da03ac193831504522cf40c081830ce61084023832302fa0c9c18a811704060a0c38f897d03f204ac074800b002e1a8a036c181030619cc023817d02fe0c9c011852705221cbc14b812101b2001c00b8337025a028c0fe806d10a503660bf817d001603641cc833310aa240206cc047073e04ac100811b008e0d4c191817d02fe13dc18a850f069e389c31b858d050e25a406c88f682bf147c6f141098a120d7c1a5407d967a06040c186730842011c277817d062a0acc08b871f0b5a0424148807d0562057c458879701de195a0afc2b10a4e0c9c0238181030619cc191817f0256002c00b833b136607ec341827104ae1b446dd878d0f22037c3ca407d88420a5c023835302fa05fc0208201025a0e64003807d0237146c132407d88420a44191817d02fe13dc18a818103aa0d3c71386370af6162c2c68589050e180403e889b11a2236c50888df11ba115c14a85fb061501f6210817d02fe06040778693112a22b44bb807d0b5e0bbc16584a3098504261938315021237ea08bc04706a605fc0c18121030219cc210832302fa14041938315000a0024011812f025a0a0c08c81f901d21a8c28d819d1c3e07f41028689022e148c1b68363073a09dc1d18250822f0c8c18a802305061a240028181030619cc193811903f203a4351851b033a081408a8009008e0d4c0bf8121063a045c2da83a304d20944555827706c50466289851f070a045e4f7836e822b0c8c19381f901d22ac43514109808e1084191817d064e0c540c0828303f203a43518017001604ac45880ef11ad028628d89c0813f011c1a9817f030604840c080a10ce62cf4084809f169e195408a8b43017a03e40c181810ee21b9a08ac271008e0d4c0508b3d02122d3c0c081830ce6027c0bf81210caa09ec13b8b4317ce2ec405e85230d06071c07c877116ba00c2084cb3d008e05fc0c1812100c2010459982b10212149c08a8ded07ea09c438389eb0d0619ac0fe865b04aa096412d8dfd10f10456023835302fe060c0908b6300a62d0a084cb3d02fe060c090804700c20e7c1d1804105620604339835306460c5422e828303fe08141288277124201cc46b40a1808e0d4c0bf818302420c8c18e8327062a1d345a0810907da01844aa80a1050629fa084c655178d03166dd86d1136d027e32a8b2480e703e406c80db0c59011e023817f030604840628b511722015404f8bd7065e04540be896f00e5031604f8bcf171610cc0848749076a0cbc0bf818302420e8423b8b4b018a301406284f7063a156c2778315008e03142d284fd013e11340bf8139023a25042fd893e8213031418e831500c228fa062c047013e060c0bf812104ce03145bf86d702120adc4844109808e031404f8b7f0dae0cbc0bf81830242099c3b78b82818b03140bf81830242099c02384fd09de027c226817d022e05440af8119021226ec3d04109808e13f4277809f089a05fc0c1812104ce045c0af8109023305440be8181065e22a421981190e0e1d2445783b5121204e406d83f10235057e0bf81830242099c023809f17ae0cbc08a411782fe060c0908267008e027c5af8b73065e10cc0018749076a24243748b62822b2d445b981390231043e2bc84068213027c5bf8b1302322d7a04fc09f002e005418a804706460a1c18e81090586080c59382008213005c0028181030619cc1918327022a043c145833d03f6069434186a301d1027e18e831502120104161809f070a043a04fc31d062a042402082c3018a06040c186730562011c191828702fe))) (q (q (ReplayFast.packedGroup 6 0x1bf434680e30dfe385421580f30e0e0cc400180f1020e0bb46d4835b012e0edc02c43a58dfe36a444e423f8dfe36a43b683b50dfe36a437e868d00ca001c1dc888506f20d34208823f04b626fa11fc0650dfe36a4442837908561c1c19880030e060e9411f405982c2016435543a588561bfc70a80f904ee03ca11fc007069a104437e868d0dfe18c411f83a519aa03e407189bf00ba249c018423f800e0d2c0138009017202cc11f83e313ea034a1d2c009000e27d46358c710d7e31a21bec3d10a620e9437a837c8ec7096c6344757887602423a6c3e306951d2e3a58d69085635ba3a5c42d08663582117c331045e141a17dc4d305f51d2624383a08e8f2b3c30445b384f616ca3a0c4a909920242240c4cb09020eec048472d8726050c23780488e3702b41d483ad023604541d04281850209fc03d471989160e6a305c54d0c151c2e00480070c1e0dd22e5c5230aee110428781d70b961c2c23e8a208e1711041e083bb0a4602441b3846d06ea002421c440f8aee103a24dc4d9015e126a378c04f054e252a377c37b143e1a3a373c46d094517ae01185270381138e28f83850a2615042f585e908da138a1abc32f06ad1b6e076834e8daf080430a84b50d590ca61c283288083145c0204499860628721e9c3d309311b364de819a8c1b183457146bf802e09aa358c4eb09f2111a351c3a9012117f605f89f514ba0f642fe413b866204ea349c41915e91a3e197850680db0eec036407d8a1601f2344c43d0d0b105c048411d80aa04722a7c3ad07520f04076852313120242041c0830a9e0212341c5190ae6106434581430b3611c405146818a1214342d0435f8a460d7a33fc3d907ce02ca32dc34d01120f840da43298a260dd41b983290a26183a32bc4d9015e1722321c517083215cc1a38685069918fe0e38ab084170194005417982f205ec46580330c621a3a053c3dd014d05de0bc817702f605d4068883b0416212231bc50d0a1618b60e1819f038206dc0ce415384f6054a04dc053017a026c32742d195fa05c214cc2d10531189626583d70121188e1068acf00f5186e11e832106260482307c4d10629180e2368aa28c031474519458584be16144a645fd836a0ccc243839e8bbb001c12985dd0d9a10443188a3d06991776129891d137d171600b851b1bfa067412c81c7137e29f40d3c411034d16360d98681136d10e62bb840d081611f421c809086cb12341d783a9075a1054048812f06ab136436f412f826a04bc16a8ab4863b1234162858d063a002c1aa833306ca10221aac3a9075a0d3420a8091087a0f041b7431d875a001419b8375086e0bba053c0a70b8906e614e820306aa0802026c04d1296050a0dbc1b703720c722e3c5270d05032e12480ca8b6b151422c45ad89222aea2d2c3b511fd1636285848d0b1a103a03ec07d081d1636285848d061610322c5c48b08191626004800507320d241a7850b081611f4022457b836610cc377870b131515b615581f08a7b13e42338291079114e600e8687070e221a280c23f019d13f610d862b0fda2044182856289f70b0c17b81fe89ef145c2b9875689df0d241a380070a161032272c4070812142c3a544e38a26234c6fb83ef000a0ab438c871e89870b4c25fc2bf00f5129e125853d0ad9128e1c88e0e89370be40b8406187c6018224cc63f093212fc2fc84e4887f15dc21f840e891f0b4417b807a88bb005c011852703821a0c55889ab063b0bf418e445b882a024222cc8ff09220b04085445785d201ec15e8182889f297415989a8883f0014202c39d07db027c1cf43e9875e02b2119c32f046623b2166c41905990eae02a892c871b02bc1018a7505850b7e16f89b686cf11c41b1c3d901210d7e2218376865709ec13b8c48846f190c11b832a8537116c14d857d0c450d5617e802486a71434205433d80ca143a01cc54d00710cb636686ff0db5078652e80bf08221bc20efc1df03c201ea194c3d7071a0d2a193c4d106960f5c18a40418ae61064020840a8647002405a404180822a2a18ec041145d0c560208a2486170104396430780822aa2177c0410b8d0b360208af8858b010456342b78082129a159c041155d0a6602082cc852b0104552428b80822c1a143c0410d7d09ae020861a84cf01044c642658082264a128c041130d07de02089a283af010444041d580820a620dfc041075506d60208a80834b01040eb419780822d220c1c04115b5060602089ac82ff0104536417d80820cb20b1c041037d04860208a1a82370104561411780822ae208ac041158103be0208ab281db010419440e980822ada06cc041060d02b60208abe804b010401240a3808209aa022c0410089027e02081b481230104048407b808201ea03ec0410a120ddc2658a650816198c271406d87520e72031c04100420dc455783a080c301e4586405f82c6276a023c0cf071613ea020c17f03060484036805f065e36ec36886c100c20e8c023818302fa05fc1a98063056201040968477000e0194064809f040208142fe8a730e82272c5d84063808e0d4c036805f065e01f403189d31761018e031806c80fb011c1a9806d00be0cbc6dd86d100fa01cc05189b717cd028e0238353162e017c434407d808e0d4c02f832f00061bcc27e817d02fe13dc5f1842b013e11dc09783a1000e01941da841f06aa) (ReplayFast.packedGroup 6 0x14ac2ec85ed106d15fe07c877080cf15fc03380690fd115fe3d6806b0f4904f609e834685b720a406e80db100e0b6c3db45478c5604e43db44df8d4e1b62262c79d0bf21e7a119c45f0e1208ca1c4c51f14ca0e241ba4499891a0b1221dc48508750fe63a083a0876719743834389871202421bfc37f149629342be8a4e86ff0ecc1bf8adc876716042c18aec86ff15fc56f435f869a151c1a5430389ce156c2438618857322143848aee83a7074c0dc421f8a7e11ac0484025843e089401283028527015c63541e58a9a330a0c9c9310326306c0f28c9b07f2093e12e84de83cb064c60d83f903ca24c412e85bf039e250a0f2c93103ca09ec6608293098a093c2fb4293865e0cc46538cb100460eca0f2c1a3098a0ac41fc80370a1614241af8187040608044988057040a0614640869b164e0ae4138827b052612642ea8cc083271314158858506fe163464d81e504e2064c352458d8b0a0dfc26282b107f209dc0c9869a8b0b32e42c68585193516361fc89171261161601b85aa898b131436586af07f200dc498825d0a26062c65c81cf0396306c2d58c9a898b0fe412f8254896700dc0078a3a888f00dc0054403806e28221d9c03707650fe628b8cbe87db108c562837687c310a437443b3888201f21bfc51519210d7e64d818718e507e600a83b3069100fe0d7836f0042147c00e803f03f1010e02189a0866b01e444742e185c22c9a196c0bf077a065214dc465088d09462ec897f0b61075e01b8196838b0ebc1f680be832b00dc52e828f017e14fc2358169878a02420adc03714ba0ebc1fe839e81fb04a40ae83b505621632079c00901fe00dc003837306be03b40488e1d073503964c587430e7a194c19680f280cb0e0c21b837480a309dc13d8d3e806f014428d80651a8a00dc4d28cda806f00dc082808b00a2146c0328d45120a145c284800902a203940b48d4d00e2097c0ad837513c60e0c61e80fd01f222920adc5170a3601c402880651a8a24143a985130c5210dc6ac85ed02b505a64a380378116014428d80651a8a24143a985170a120024003892f0df60354198841300e21314201825f1ab203fc01b8c3d0b16177c0298339067e1d3c259826d126100de028851b00ca35142848009000e24bc06a84c5011600da0adc5d912e9049e1d78348806f14240048007070e278c1b984d104a20d241d78047006e28a207fc38313110396325816b09b20dda028c051034603fa028c51700a2049c6ba405180a2245c07f405180a2144c6b9851300ca361428482770d42039421080f913c6316a028c0510a2603fc093825d02b6365406a8d2913e2015c0eb415b922e049e28b8513024d014628b851301fe0144093c6b91b45014619885170a26146c032825d122e36146ca80d500e226941bf83c103ae34a41da816b0436014207fc5170a360194284807102b6096c0ca818719d603fc1988d7f01aa34740a8816881ff01940c38ceb0a16049c2a68d910b0a03fc68e4195830e0dfc03683c1032a0a4419a8383073e024423e848301ad065628b81c500da0f0412880090a12144c31a825b0a3601c4032850b000e0d741fc854f075e0eb41338acb0a02024443a8451086e0f84234854b01ae1264024867b156a196c0ca81310562095436586af03760df45228a47122a231c297829a87f31424004800706920a4457d83f90a7e1d3a32dca511232036c46646358ce22b5c1b941c584b6142400481c514820702028c65b00a118961d789ae83af144c0328d85134a33ea0adc51b0a2e01c4004825b0c6a35d40ad8d6d0c4a35dc091837f0a9e1c1c1cf847712e1056e06a8d1103ae056c4d2837f078233940b5865a83af294c0eb848b063e10dc1d682ee8cb705443de463580ca3592312c4130d3d188e19888f88c0310b413d80f48607123c100416980121ef4300816906060712306c21901b1181e362897089e7199c27980d08c0301c436487bc81cf279407345f78aa220322c5ca8d0c6a26fa140c281034916164d784910582298430c82c9133d0dfe284800906e614240048377074205fc1ce412987420dfc094815c8a832a6c2a0453d90d621044398029118513de1908319042e13ec100443b88fa024217fc43b06dd05b617f816c898b05cc393404d80220132254c33113390f9e19785f687c311c429e43d18422188a1e3c4130b09018e1e1806280bf13ac02f43b7865e1baa1d2c0110e590c7606a831c86cb03541b243298ade1802176c41909ed0b5e2bc858a851f00544fa4245801e181a11fc00f0e1d08de16b860c82eb12a431241618a460f1a083c5d109a6173201bc509003a0dd401b804881e30f9c0218a628167002400380978a3e0ca2044c34b0a3a196c04485e309d62a6412240598012001c05c80b300b21d344eb408d88ce024202ec2f9058500c637f842b1c2a00c40a780f901e1016e1f380cc80b3002433f89da806308fc1d287070662000c37f8da908561c0c37e868d1c2a18c403283eb0012001c07c80f301e209c4176867d06f20d341a580590822038c4df828f0596016c0e181c7006202ec046805d016631c435f876280b7041c0ba8da90e0618c4004852115ca0d6c04b84c502c21dac02d8031017601740598c7080b7009c0e3802d046e06f402d89d70482222a02dc3e107c6222a02cc05b00ca001c1a6841101f2)) (q (ReplayFast.packedGroup 6 0x55609c83310f421edc3d887b502aa11ea1a2c32f19d50d06197834119e20d146364343828e0cbc08784070aee0d0c6788c6d19de0d162a38cca86870cbc1a08cab0afa34821a0c32f0682054468e4341865e1f3c3d0862b067d0bbe20c8573080d08f61168399024e0cc419783af075a16c46bf823d082a0e4c1b384730812043c20380d50aee15cc2a582ee867f32b409c8d2285df051c197856105b60cfc6c98cad05de348a19fc32f067e18ac07c8c52845b0e6409383c1045a03b411e85b0867f13143cb42f3817a15fa16dc2db0f3d0bbe09c8236845b0f04093822d01da0a42116c3c10b620f0c1e0833107ae049c1d780ed013a2b5c11680cd00022b3416f82ef19ea0cc462b80bd19610bbe3c2877d0a5a1e1a16fc3311b2908b629d861908de0b8c1168672813b1c7c32180050dcd00061da80010662099c6798caf1ad631546a5821b017a072404e4267866203340fa8c5719ea35b465880bd039a1dda123c8370fee155c41742418662368211ec4150c32102211bc7af0f6e16a43d941f9806e143a0f9c237106105fe31582de824f0ea41d68127008a05fc1d041af875e03540974095865e347c04a8cec824f049c19f83410c1e0acc1d0412783e606bc1d0843b08ce0eb40fc8177022a049a0fcc1f908760bba0fcc11508ce15244f6893b03fd07ce0d78331065e07cc70780050e4a35fa0f9c3ad035e050c1fc8331065e35fc2348467022a00ac198876908860b8c34e85670a62366c62a8d4b1b3235ac31581c90fc106be0d784d10b62119c08a8331065e35fc1b4836b0c8618d42988d94835f0eb42688091086e119c30c811507320b141798127835e0cbc0ff8241024d06be1978247024f14c46c241158056049c0d784d103e6099c0fc83af075a0e642d88045022a119c30c82c5081a142c18a8011047a090c10b8319068508f61cc820103fe126c11e812f09ee0d0e2a081fa83f3049c0d784d103e6099c0fc8465059710ec1cf426788c61a120fcc231068e279c28981f503e606bc268812702ee061c1e441f3835e049c01583d907ae08c40f984ef068e07e44f3848d0a2613dc320812083e706bc1eb812707ee0e7a0d7c02b024e099c232846307420b2c05f8513091a18640a1839d0686002c27b8121047a06bc0f94121824207fc53a8313042d0b2e093826709f2119423183a1080212340a1802b0c52113c008850f059607d40d884f710fa0482165c26708c6049c27c8465074218a4200848d089e00440a1802b12f213dc0f88313047a0482133c39d07520fe211bc8390aaa20820bbc437087a16c40bb843d086e16c41dd835d0d1210ec277417780da10ec1cd41278bbe1c6c0368a99024e05dc1ce83a104ca1d0415984e30e5207d20bbc1270bbe01b454c84d1046e11242718176846f0d741b5806d0886153c29f834682ef177c2ec806d024e0d7430780110e3607d406c823d03f60a941568319044200ac2688ad3078608b422484f108a2118c2ad814d068e167c2c087b302ee099c40b8837106a20b411b878710060b2c1e941278bbe1764036871b0056142428580370a2e144c4cb85fd09a20dac569800b00220d141a181f5073e036411e8aff03f614dc18c82a509ee173443284830b02049a2fec0e904ca00740fa45d983ae0054005836b017d14ae6cf862b1b41032e1988cf51b2a14ac28b868718ae170c0658cb1017a1e2a2e1c1d71bc914ae1988d9f0a56367224cc0d5093116462aa87c88b071ce439f839c87030e043e244df800a0d2a255c27b09bd11fe23f878085db145c2b98a27096a12ac176457d82a217f2299c7430ca62952298c533105e205c29887de8a6714cc3eb852d0fb914ce299852f102911fe3c3857d0f110e063e5857d0f9902560a887c30eea02543dd42fb87020d341a3800507ae1c9a11bc8251006160c41a4127904a200c06f87b2805711fc11b8591005615e421e8441091621d417d87548057164423f806d0b8611fc2c8827d005601b422182370c22190c23284630c3214ec2c08015024d160619880cd08ea0cc46cb8cf3195e315405e85808a77007454444759b3e17646ce427d80da008417583c3132e11d403184c9092202fc28487290bd900ae23f85910c2201b43218567105e00ac04884d109a6207c2aa883680570cc423f806d0b2218443218567105e110c6cf842108ca118c23486190286205c3cd827d032e1ca406687870056315a06ec07101ba200a13ec3310a76352c679864b004600746b58c55039209f2325c3310016004407c8c548a7714c449e853b1ada008c005801101f2315a221c4430ead190e28f83850a261502308c06d08ce170e04884c905dd16063c085810afa1dec430878884fb283c13e89228b230eb42c8447f8b86177c2bc864308fe184425a831e8c87177c2bc85c3046e21d424585de8c530d3c0bf834c871f0e3c04845c386620cbc2e18d7e8c33001c01b834c8b87075401b85c3145517f609c87a086c716c420b871906c60d2a2fcc3850c85170e2e184d30e8d08de11b848b052b0bb414a86428bef145c00a85fc846f08dc2efc32f066235fa11bc5df13be08dc1b484a0846f118c23384650ae2145c0a1859b074208dc10182e1040117b63af80d313ae0c4c4da45df8baa134426483a08bab16342d8c3ad0d4516361ce8481073d161623b88928a57) (ReplayFast.packedGroup 6 0x1e3c1c182ce81e3311462a81cb187503ae01f80a7022a0a7c078824904d208c40f840a7807e028400e80a701d601b406640a7814e0e72075c0a100d21f4405f801d05e201a43fa85d90fe60cbc1b087ef08aa0df2050c5c301be14041c580a1074d037e1dd872681bb148c01180ff0b8609fc033803f073a0e7c05680d900da01cc1e0814903a61c140d685c90a0202441f78a290a7e17cc16f8e030a620d7406e80eb0fa61f6c06f87a281bb209406e879a81d714bc3e4882b01d61e62015c03f073a046401f802b000a0d841a4402b877604640158067007e1a2c134871f0b86000414883830b19046601f802b073a0e7c29f83bb0782120410f846d08de05ac08c83890516159c284829100ce00fc134828f03c6029c298817a823300ac01f839d07820eec10f829102d60e7c240846f135e019c002801d014e02b408c808704ce05ea0b5c02b007e26bc1ce83c100d20e7c240846f0f1e01a43f9816b01d61eea033c067007e08b20e4c31b045105162bb8439090a1032043c0150105019e01f839f08fa0e74033851708320b9c022834680cf00fc1cf847d11ca0e74197814503fe0804333808715a23474653806706b1021e00a8086828b0b2c01f88e5065e08140568d451b1a364468e82611c6a1acc6e68071856a0952034c03f065e086411c824b054a01c400a82b31a8a3634653826103fe0e9c472814504de1dec3d380690ff901c611c824b05960a940e4803f065e1d6c6a28d8d04c201c440085590aae1ffc53888068567092c01f851708320b541a3426f85b209bc190821682d30ef40b442a5807e02b2125c2390bbd06560ca8de4847300fc1168238848f338c61081cd19e508e611c82190bd600fc1988af719ea086c6b642398c1a08de08a803f03c508b611b822c83c709a40f180ad073e04640fa41e3800a005c38f81f4839300fc0f181c9022a129c118823904d207d428984df0e3d08e601f81c9094e08c412581e306620cbc2b4839d073e144c06183db09960d1c2b681f1036a051c1528d811896350c13080f90f2107260f1803f05b60054008801704720acc19d82c5048e072414682dd008a121427241c986620cbc6258d431ac20cbc1988ca3043200fc0e4839f0fb21ddc53a806910ca1e8a16ec2b307ca00fc1468091072219c2162c2f305670b6c002803f058a0e741ed82dd06ea159c289834705660e7a16ec51f0acd0b161628739048d0b1601f82dd0a260d1c16d8007064215942ef8419082e10540a38091058a10fc2f7854085bb00fc16e42f3870a19c20f1c219007e078c16d80050382148416e42db807e0bcc16d833908090bce1a5851305bb2b5c1ce42db869e144c33841e3807e129c118824b043215a428981e306960054090407d806e01f216ac03f051a0b9c022839c85a7001c01b834a859700fc18f42b7880a0d2a146c47d073d09a6343850913c5091e01f839c846f10541c18619068e0d240028662845b01b416541f387fa18620aac27909f9050e257845a824f143404a85f106320aa457040958a1a1a0411b859a812700841b84043803a0dc201fc155024e0cc41d783a90086057c2b3809506660dbc1b88523003a00841d080cd028e00fc2d882b7099e121c0f980931066050c11e4093866233d4049852b1045024e2aa80930f9d07ce3bf87850aaa1e2a01fc36f06e20e840a3801d00420334291815f09d2106c237846d0e8e00fc0bdc33119e631541798cae807f0dc4010801d06de148c198815f0ace0a5c133853101de083401f8475048d051e20a843a80b30bac2678058828720743e480930f09016602c8dc481b708d42ad82dd0da90256021812702aa050c1c380db09d212ec1d4833102be159c1d783a1012a1334267848715260c2459b814703e608b42d38cf504d205ec146877e82f718f4198832f02f60b4c40e881907aa12742298434845b0cc4116823c85a7024c2c842698f06206c04987c6845b09a4116881c84d309a4146c5550f0909a6049822d0f9108f667c862b19ed08b61988d9f0aaa206c2d785a9101627cc40f41478662208c3e7878b012633d20a1c36f06e214245aa40db8b6203b41b783710a1200143024095890a03b41b7861906a5010e1d683a9075e05542ef86df121208b40a383a11526121421d841500860ac410082d5012a2b4c3db82db105211cc06f8143051a201a04ac32f012a1ed42fd8d90812b0cbc19f80950bf61b741348827054e036c3ce4095865e0cfc2fd882701be2012021c41512121b7c02187eb0f4a1f9c27d86dd01be1f92021c4150742121448486df05aa08f40fe82d305860c4418982f904d2085c0a18acd1562010c05b8094847b08f43d542d58a2e1a0c2b985a3051b13dc51b423d9026037c3fd86dd04d20a9c06d8792846f0b742ad4095812a0d1423f838101260dfa116c20502aa177c48486df075e0cbc077820109f60b5436e8ca7065e34746a2813904b61e9a0aac3af047a0f1426c84e7045a0e64198832f051a04bc0a38155194633a42be8d1882ab049c1cc822d047a139c1d7828d09b204bc0a383c509ae13a419782ef14f2103c2a58d1d065e329c1a2813902aa1edc11b87ae851b08b4198832f068235fa11bc2370b5e0a343d44341875e08f41e284d909ae139c1168399024e06bc0a382ef06860ffc43a854b06820cbc1a28ca71a3a)))) (q (q (q (ReplayFast.packedGroup 6 0x96c15943458a3e02a43218739064217ba137c10904dd0d0e21082c486830efc393433f8bce168219dc2d918a10cc6361870285fb36e433588ea83ef054432340e784b6039a047c08f01bb0754022c57909160112057c4d106d20f22047c697011e353203fc491135e23fc03f8304808b0e841cf82fd075a18640228406810b09dc042408f81ba023c4d788ff092207dc03fc2c10d762984057807f026107de0d189af0762124416086bb0a8a1d4411441cb935e16b403f8a60811f07dc68581f701ba072c1d7839f08ee023c05f41cb87d6021c1d7839f038a128423b809f01a2346c68f81cb0c0d037618281f71a160c140fb8331067615d4337825b01ba34a219dc9071a610cc60fb8331014a3472198c305066207dc6404331860a07dc178805319a10c1624882c10d7629841708459060a1852176c2ed06710bbe13b823684db014c00141f787d607dc1368105010d09b61db81f70d2e02941778c8a84d3148c4cb41f7876e09b2068c3af002a176403681f704d20c6c06885e084db1a5c1988105097a35140fbc1f703ae14ec136433985be1752198c697048e0cbe02a805718d10ca62ae86c30852140a193c3a31b6d06563b38970810f00541d780bf02e60e7c0438194863f05a41d040dd83960372180c05705e105060a086c30aba0c02185c05505e10b6608486d104ba0b646e8410182021be2180ca8f0e1223b217ec4af0916016a17dc4d310e90bce02a805718e10bc608486f884db13e42788015075e385c13642ef80aa091a176c4f909e2190c308809c84fb0154639425180ae094208cc34908ee0462052c2eb090e0f0c57b802104fa03b41b84087814a021a04fc015075e02fc1cf8513013e0d2a173c2770479019e2ed806705a507162848497002a071216fc3c10e910b7602b808485b704240a04295852a0bba128c251141d052e10d814a82df05bc12d84c702e902ae0aa8da701550b662a881f085ab09ec05042cf84f62a9a165c27b02690b161fa8af302e90ace08485b8855f096c0ba817b1b9a1adc2cc42ad82f61adc0ba8dcd0b750a960da859a854736a40aa42a182122442128c1090d8100060008250853f00046f8428b8002163a142c0010b150476000811c84ff00042ce426f8002197a04dc0010135031600080c48073000401c426780021b92125c0010aa504060008100823f000408f4247800225aa120c00113e108f600084da84730004500423780022592119c0010ded08c600086b483eb00044e141f1800220320f1c0011609074e000855e837f000434a4099800202620d6c0010dd906a6000864e834f000432641978002370a0bec001151905ee000866482eb00046ea416f80021c720b5c0010a0d055600089d8800700040014149800227fa01dc001007504d60008dce823310442224115870a144c16684190bf21c941cc834681530fbc05484e30eb10236008801d13c60e1c193837280cb02340324109800236ea055c00104f206ac10c80ab1bcd037e21680de81e31d7437e40eb885208ca06fc53314dd037647081ba819b005c28d8925002e146c0d481a711d9032e00082790dca36ec12c86c1111a2a5a053c0010e2501ae2f1806b06510286000864880cb0b3417782e700ca05d41bb408d888210f421b851708320bb417d8090810b000452b406b8ba20c040f6828280d3146418b406787260e3a024c46f08d6012202dc579083210541838874807f1324046402f960204d2016c577081a0c2c207402b86f627a452f40299b7a0006033832f066235fc01f8af7007e01b40178001019a034412480a70b86142420f8496800300fc1ce802f005a00a401f806d00560cc403383c100b60014011836106da1d842b3823106960d240fa80010a1614fc0df860308da14c46798d6b02aa366202dc05b005e00a401f802b0662019c38f806b00d2149c4f5862f052228141c182a503f60ab42e7852b019501ae01485c700d30a9402d871f005e01b403385c30001016e0178029007e01b4198806700d204542ec835d02fa171c00083ef0c861c1449d82af0fe21de429e87e300d6305a017c03f002214e400e8269021204540508a28805b0cc4033802b1b4100a601f802d0056019c0148240805b00442018686805302140158067005a008c29380df0b860fb40668029035a117406e89ed07de00bc151805a805f0cc4017878b0c56367a06ec1ad08ba149c01183ed06620a4414b872f0706233c4f9805b005e1e0c3c387850f161ddc29785a91b31016e19880dd18aa1f84419852f106d00be198805b017a33cc11e802f19b1016e1988cb5195e3234315802f839e1f82014c02d0a4e008c06f85c3019a021401583ed0662019c03488b500521fe43bc82910e5e1fcc11e80dd017a189c65a85a90fed00b601f80ad010a00b417e822906420a12016c06700d20cc4014802d0a12147c0cb806d03ea03343e88779048e03c405e8c99039a32ba014c08500560cc40338069022a176421182a10fa21fe43c780dd005200bc3bc805b0fdd03763158c58810b148c06e80eb046e28a4152802d0bb21704033803f073a05bc0368000805b03ac11b82a51452019c01f81190ec200b417e839d045201b4000820f010904660338005002a037c38f800106ed00b607580690ef208dc3e882a514520cc4033803f0ec203c401680290fde) (ReplayFast.packedGroup 6 0x392016c2b5005a11dc08f8cda82db0194113803510ce05b20c4c2771a8105b60608d5b1a160ad411c8d3a81830354246802c80cb01941a880350156030207ac3510a2e10642b9829501ea0a3430c813d067a01f6242807d0121030606081890af6356207ac517035503066af8d0f01ea3382055c48d0dbe239450583c906aa06ba032c867006a05b406080ab1abe019468641ab883215cc3498ad9051a143c242844d08ce02520c9c1f51ab9030606a82a3018105b60b6803482970ad40a5416d9a76007c0ae8223033207fc53a84990a420b0c1888313061a0be40fd8217018f031c4b740eb80a608ba072c029017b0cbc1d58c7880ff187436b405184f6039201ac035006e014403f808f15e234ea03fc037000e219c03f82b7075e03ac6468cd9017a05aa075c26f00ff219c0288227046609e2028cd4d00a201fc14740b584f6240a03fc07f006e078466d407f865a01fc004822302ba07fc1d38a75016202d415f8217078a186c0b682d080a301440758d4f1aa233641dc857a81d7219c0e68037000e03ac66f405186a2112c196813b00a20854144805108561ba46dc866b04ae0ac41018219044a06ac2b18d3f084e350209dc009044605741d380b10646049417c838c806b353413f803508561ba4137808f039604ec66a81e31a0d04ee578818902761db448d8da908ee336c1cf8325075e064a137c18904dd09fe01a827f044e0a3e0478d3a84ff08cc6a8854d044e09e61738d38846708cc1da826f90ce04ea119c42b074211dc43382c4839307246f2421b861e0c6c1148a7483ef34ec61e8cdb1922086c0cbc0530351044e28b856f0bca0a9205ec05310bd00d601a808f039602f46a78d391a1203f466c80f5877207da05ec1cb011e10ac37486690cd602f40288d3f1a0e03d40898256817b10ac37481cb032e343405e801f03c6337a0cbc42b0dd219ac334827b0c0226dc0cb8113928a044c2b541978396342a01ac03500a2065c10acd511a9e34e42198a6f05fa1d120cbc05108561ba46dc866b04ae0ac410182190356065c69f4035806a35446a7857b01fa0ee466c403588561ba401a81970856357c1f38cde832f0ca4433816a806b19ac32c85ab044605740cc80fd0562148461f82571aaa03e41bd8271006a071c57e40bd8b56379410a8c3b191a015409c81970c6608cc66c83b9017a2d4c0d4423380aa088c0ae872303fe0ac46a58205064e08ca10acd5908521ba449580028397072c18241c9875e02fc10a81c884db0ef4184424f80a632520bfc39d074212242d8414b886605fa09fc80f027e052a0d4c0bd126a06a2123c41b083a06d40b48748810f05cc04387c080bf05a402f41f1856a07c2120c28f14ba0de430f414b8772052a08ecd0d023a3252119c3570b0a0472116c08f10cd07866ac842903c21ba41368c9083e311e408e41d382d6157421584ff0275030624686df11ca0ed41b280c106b507361dc813a83930e7c591834a83130ee466d41458832145c09e814480570ee410d802a81bf09ec06f417782121b4435481f080970124025415f80220e1c00e841b00960f8c1b441438302080a093cc8f039a304208ac13904fd031601b83168087004c51c40018002265c24c8042814709ec05086c7037d010e0008021078601b402182eb0b8612142f6407d88e20252032c277059900e601083408003028c062803900fa000400b851b063a05dc66483770b2a08ca000c03900fa005c0bb822d075e0eb41bb824100ca16546818d01056a26dc368810900020bca062c177052e08b201cc115018a028c0bb822d075e01f414b83a300860c7450b80ef040a00e463d81491855045606280a302ee08b414b83af06ee0c7468b8c87142e08da062c23100ae05dc1168377052e35e40af807c814f07fc10082f7039213ea04ec05304dd01f603e831d02ee08b40518043075a0a5c1bb809d00ca031466d80a704f2093a053c7170b2a029a062cce7024e335203ec0c500fa023c43381d280fb031418e80a3013a09dc123818900ae34a2021c22d02ee01b400e8011070e010c03e834d0782050a062c115018a05dc11680a3052e34fa062c115063a05dc116829706ee35040628d06822b04540bb822d052e028c6bb41158b4e0c740bb822d075a0ddc14b8363013b045404e43638b4e0194093c1271b9a0d8a093ca5302e9019628b80650832055c1c1812686c7169c38683631a250a5e1488297078203b21bbc04514f10dd606c80e904320ed404c41f9800e0752051c5230aee07e405140c580ae0ad406243738a9a0b9a1b7cdcd02e90db62a6816e8183108420440a38a4611042bb80c10b96102c242839d06de278405142a184b6015c15a82a0855f153415742318a9a08c21b5c54d056a0b2a1b4c0cf064209244a582e2859b0ad409a429f84f2029c49380a08483025c166809c83a70a7c4ca415f83a6057c1204345833e21fc0d0415f84b218fa04ec177015202740af83db06890d9e53a85fe849f3414613824f19bd000667f827b0c5600021b1cd7b0e5635f21aec675034d0d6620a8362812b142404a409d89f20272079c52301e50d4e01b870a81a3029406840a98a3e02a209ec3a90279036e25a80da835f12340d7434b800a2ba21a4c4b313210a361d6828c81ff148c07f431d863a23921a3c0370bb9022628880888567)) (q (ReplayFast.packedGroup 6 0x1bcc01480110036277410582b707520eb42d88047090e0e842a28307076a01fc4a482bb06f2077c398408381060236178805700a60db4643408380e600d4008801b010602ac1784083841605641f08af104b61be40bb88c900a6321203ac4a30b6100d603a803500b501d601a816f00e60bc402983510a9a020c661403580ea00d40468037039502362b8811109b901e618289af076223fc24884bd05821514310810a80eb01d401a807919fe254c2ca817a80eb01cc01a8079011a09741a8808312a605dc02980751985023603983510106040465f4079935e0ebc182405b8b2a05ba01ac073006a33441a8808304fa0bc201ac07300b60d44046807901ba00d4041809b013e00a416c8a4881370ee402b82d902a2026c1508cc480f30d4403c82f10106027e0298c8080f3001402b859705b20de41dc805706ae027c499834d082201e204fc05707721382046c8f51861016e1b6805b00e60234681835100a6015c0418c86811b185c039405b811a01cc04f80af06a2016c67a40c7999a015463740af818e33d204fc08d19a20234039809f0a4a0bc402a86f90652071463b409f8566015405783eb011a035c250809e815f096c20986f90ca215740ca409f9bca31d2046c07700e60234072852106a2027c02dc48b0742282c1e480af09ce016c08740e5811a01dc0398d27018f15e419e81d4813f30b42e98d24811b23d4039407780ee01ce0398048810b03542d5407386da01cc04f8d90810700541d780bf03ae3794042839f11ca16240a383dd010502161d780bf073e132c0a24073813e01cc04280230a4e0004036808d0a4e01b401185c3004e0364074821d0782340c1ba8d0101fe153c048839f090613dc0fd85c704e2096c2df81cf19f5021603680230a4e03a40428c2481331534633408d8a260e1439787250a820f0423384490b6e143a039c09f0a4e008c04680730a4e008c2e180d901d208641da8197055e330a039c0230a4e03640748219076a319c04c854d18ca0ab40398c62811b0044223808c813f027c02440c18a4e00dc003806d04ca0f041a9821f0db5027e04f80c1006e001c06e82b7075e33ac6538d7f00a6188a060c03715e2036411082df0c12000406b81710971027e024809f0002149c01180d901d2072c1dd82ed0942170c19c8085070603fc14884210cf62c9c10082b10182096c67a85bd04aa1c1c3658cfb07e21abc0c58413018d0306293802301d20ed406c821904b616f412a87070d961abc0dd80c10e6e031c62e81971975031e0e78c628183008c2938001056602ae02988f2813f33ac12d85ab039602ac68e80570182027c53d82d91951030606085f7182a0a2c65240ab81560bc2060c33b05160b646c340ab80a601540e58cca80f3096c14240758a9a05ea01ec03d01ba019601e806504461aec06b4065807a088c0ff815d057e1aec53a801f157a01d4256403d807a04ec1118a7503fe080c00f820f00ca0b0c18889f9061a0be40638e1a80cb088c0ff8203024a04ac4b78079073d00f60328223003e2af4101819914ea1484161831106260c3417c803c814f015442f409d8c8a2952031c4f90bd20e442a0404980c6029c04e801d00220e1c05e806d0b86002c19c804700921862053c0a7013a018c1478cdb187a008c29380d901d2170c10c83b5032e3242053c063014a0272049c0010155018e01680630002351203ec5230a69018e060809d00fa018c072821b0126029a072c09d00fa007429380e907760212060c09d00fa02f607280370bb5024e00e806d0b8613dc5938047024228a2042c527070e0d4c2d5407d80fa018c0428d5119b208c4684408580c6027403e8085018203b40538093092a03b415a847903e202f46448c6919260b6c128811d0e2a049a076c2b508f2008c06c82650b8608641da860b092a0ad423c81f1023a01cc64940c180c6342a049c1d7039102166878ce101ea35040c482dc80fb027403183c3132e0bac57b87110a12124c049833314ba0cdc02c4063810a027400e801100fa0e1c036800b00c61862033c3af017e0e7c0b984830912019c1e4409d805a3512042cd4d01820274076811f0a9a04640428c37183e0bbc60841198b8600541d780bf073e0d8408c4085823e0214097852302fe0e0c17f408581be34fc66f824f010904be1da81f6823f33846a08189046e325c143886713be064a076c0f50046149c03685c301b203a41e0865701da120c04880ff06ea3562076c3c100da0e7c09780ed06a503d6011852719c231042e180d901d2325c10c83b5032d030604e80f50182354469c854d04d2290c11e40c181ea0274060854d00420f0c175817f08ee0e0c1a1837081830f0c57b899704d205fc5498867018214242868d5f083610b42d940f5930602760168d490a9a30e407a8cd7023e12240a2809d1915051600a8851017d0276016809d19ad047e1cf83a107460ebc1da8c8b00a6052427681a881eb00b403282e71a6d01960cc81c500c903961c3872900da018a03ec01d00da00441c385c30016186416980370096057c067835f049211bc17140358ae600d2032c22300ca0d9a01ac07d01e900b601a80dd005901f620c8517052a143c146813d028a01f40f940c18312064a032c15d057a088c0ff832104861a4457e402d80ca05b401a88671ab60304685802d02b6) (ReplayFast.packedGroup 6 0xeb42a2807f02162b2c35682e10452008400c4039935e124447f82c10d76298432b897280570e7c575839c802b005401282270105009601285f5030a03746b681590df21c1c39d8651005601e46ba8d11082601dc6e980e6805717dc1828c9b04963442012ca5302dd00766738053193d00560b7801d030a00f400a8a531aca35b424583a104b60ed409186f3036635da00ac01d030a00f41f5802514a6005405f8625010e0f7a012c185007a294c64d83050616344200ec185007a0074529862501a100760c2803d003a009426e80a519ca0c046884025830a00f4529401d830a00f428689970a1606145298e2b00f20bc400e8cc900a631ea00ec0550525004600e80690022007401c802b004a0044000801d0a32005c03680b7015a03bc18483a3040a016408780ab008231940a48d008057004400e802b00730b7c28c801700da02f2015c1e5005600946618041198100ae00880250002005c027402580fa004600e81a3004a0044025802b003a02b406d80ef040a0e8c00b807b00e6347401c8d8f19d6014c065407394b219e46e68d8f00e6364203dc505003a02b406d80ef040a0e8c04880f30072367c066813f1b41012e077820d015a005c28c8e2b0a5207b407a8074805700740088025002e14646538cb102823302012c01d034615bc05680ef0cde0e8c1d4820505920064012804b01fe0324048807b186234740158cd080f730bc0a48cce8097009405683a901de068c00e80190ade0b24108820d040a0e8c008866f002e03b406d80a9012a01ec2d880b9009602446998cd10a9a03aa012c1a3003a00642b7866f194e009406380c981de084410680ad0752005c28c80a907a2130c309830301e10096056801d0ade19bc0778ca70752068c00c82c90422083400b81e501da036c054809500f616c405c816b18e62324640401981de084410680ad075a0ea42b7866f002e009407680db0152025403d80190b6102f619c81b50c0902de3438729017a057a03ec01d0a3201f203ac3a9036a01d204dc0ef0422083400b81ed00f602b41d683a903020324101806105f202dc1e28169036a128a01cc0ef042202b41d48039013606d42d88263159a167a07fc2c111fe12444d88130804b15bc05683a9002e1464123802504c60cfa05cc48902ca0af40984019803205a40b38181017103b605683a901b602540778211041a1c6c00b851901da0e5c131834d07a201ec2c989f90b9d03c60da80508023005c008803e81db15bc28c81a101da0d12064c58703de2a7c390839512760322076c5e7045503262c98548804b0094106861b03390096012821101fd009601281a0815307ac448404f803a146414f8cb4809b091400781ff04022ab424781a0808f07bc54f8395008a0aa41538549049a013a00ec3e9008e0464000851b002e02b4077801d074601841028059197e33fc0a48c62808f046402681010232000428d8017015a03bc1d6801d0746081403086ad00b202a4209825f023e011c07884f51a520f1c698404784ee011a054c25f0826044c27a8cb9078e330202cc00105d60f0c0528dc500b20324249404d8a2a03b42c185150002013405441198232363428281008233040408c811d04be104c05680ef0746081408f8d1d01de02b41d686ad01e20dcc6c8411f94b212946ef411d926e040208cccbf020224dc653411383ca11140bd81750cd618e466184c104a9044600b800a821f315c0a48cf4820304040878cb1015a03bc1d683a3040a1ab404880f11a4d043e4ee82e682030404087871b015a03bc1d182050122018c1b98d32821f0794173410183f20042078c4910b69024602a835d14b1011e12f81f5008e099a031c0d5091a0d9420440118a360042026c01700c60e141af4045809a0112025c0910095033e358829b0629007600e800f0a3601b41c380bd0e520d7c1d2846f03ce033a061c41301e224a2028c34f069a0e4c2d8404583de161c54f839501861c8419a86f0808310b40284011808a01042bc804500220b5a04dc181013607fa07fc4c30285033668080cd19e903d626183d1090e01fa079cd31019a349a076c20d03d21b32063cc73183600ac65c40ab98ce330c0a48d02812302ac063403989d20f140bf4025804a07fa010c1610042148c07f8039012101360f7839500320132074c15502ea2bcc6d482b881cb2b342f940af99520524628409b8406083415e807a80c71474031409589d2044a046c06d01e500361e6800c810b019469c403d807a0032041c18500190196032800c80ef09841044059878a016201fc5730a2e106414a850f027a0a3421d809508e200fc0ab407184be01c2039c2b51bad019e34784330661016e29385251b05012e4ee8028808f165402981e4806b133c0b8400d80e600340164011882e122c1bb82fb06b10036008800d02de03742ca4011806a003404280350036004400680dd0016075c046400d801a011c01a807300220d44033830500b5003601a800d008e33d4023803500e6334413e80110036082c15b83a304b61be4025863b0ca231cc6db8139040a03840ff80f7043a06c4103404b8df205bc2ae859509422bc467f8b471a01011e01a8047001b004400683af006e0ada023c0770106011c029836d060a32da023c077006a01cc00d80110016026c27c8393008e012c30c409b8006))) (q (q (ReplayFast.packedGroup 6 0xe4008801500b60134019805d007e02e40048007007a09ac06a80b718be00ec00d8cfc807702dc004800704d600dc1118055034201a402182051b4a32f415a803a80ab02dc004800704d600dc12c8055002632f201fc0b90012001c01e826b006e09ec219806704b2094c01f86d101f2092c18b8c1880cf0024219827b000e00f4135803700d2010c03381ad02963182033c0fd05e5017601e805d016201ac01e806704f601ec05480830cd2096415882b5016a01a40ae8c2880cf019c025824b1839017601e805d04b201da02ec037000e067c0e3805c80ef03e4014807b0cc219ac0c680e08067004400a805b009a00f406a8037000e01dc050819f04b202ac05c808501f20dec0208179172601ec02580950cb2198433586c304e609d453e8033137e038412a8703129207441e5849f058e10bc21283fa817302c401e40ab8012001c01e826b1a5a10cc0a9803f06f203dc07c8a2d185d02860048007007a09ac06a81db014230bc69680f9086600fc12f80191a55028601e81db038e0354042805d80ba2a12042cc35015600646194077809a01ae05b803c80a300dc00480070c590136008801500d601244628037009a0c5c03b8c12809b231401b804d04260142035c011002a01ac062804880d700646ba825f118a015464d4067806e004a02dc05b04b203540008067009202dc0348d8f1b220dac68e40678002359202dc0011aca012405880b701aa000403d804b012a1984335827b04aa314c69080f902120434070401180b609dc05c80110091016e00880a10109015e2b780070a3a01aa008c057002235b202bc06500ae019405b80c91b06029402d82b103b2060a02dc065006e0024003819d033e096403380a900b5031e01b8007018d02de0048007006e0ba405b81a115220ba429282808193019406b845d03b202ea05ec25f068d02de29280b680cf063c0e181b70381015e05e80d7009632c442f80530012001c13580bb05d202c418c81d900ae06940de85250446019a059c51d016600dc003856f0bc6031e08380cf0ba102fe58c8e0308e6186202bc037000e015c47740bd87d20192034c037000e06840cf824303b201a2058c0370162003205dc0ef0422115a05cc25b012902de10882808163076c518405d8c62017204fc0370481015e14c81b880570ba428d81dd0b0600ac29081dd0a86058c54e81828037146c18b801b00ae027a04ec3b9013902be0128d36806b007c017803502e2139c0a640ab886612aa02ac055022901f612c807d04a9018e03188e4809f04dc1648a0701c50016002804e8153001416a40a3800a028a052c00505950286002816e813b00143774099800a12a204ac0050141024600281be811f001422f4087800a05d2041c0050269020600281d280ff0014074407d800a0dba03dc00502f501de02a801a80e7112c70c4035826600d4096402d805a34da033cc2119e633dc002806680df10b401f406183b22c0c0cd405d800a0552025c00502d50106219827b013900fe13d867680730014173402b84020b9414c819a80530014218401b800a00a200cc0dd007d004e18b803c801f0a9c155819e800b006c01c800500ba006401e801b00da0c64174800f004e004c1098ae70da613cc0404005803200f400284f909d616c405640058036006401e806d00ba076406e800f000a09941ce83a1074611dc00b80ef15621b841028259005601040a48ccb199a030c669404198fe31f40618c828057006400d803d0a362bc403680170dc20764558825901de081402e80dd001e00ac0208057003603740be8dcd009632cc3808cb48097003c0be8af3004e19544b8842b015d01066368c75018631ba015c019009600f2002c019007a146c00c803d008200140118117003200f400d806d0dc2017418c80dd001e009c01583c9075a0e6427484d715920d7c0b183968083006401e80410035017600c803d003601b4188800f004e061c111801f062e1aec094826d0959006600d803900ba006400d80a51aca344403080150059018600c807280bb0064007801500920fa407780ad193608141d1814919c9006e00c8a53007a006c535800f004e146c00b80ad01de0c5c1d18061040a07940a4859512de05740928abc8037041400c800f004e294c01e851b015a03bc18b83a3040a084403081e5029216540ae805d12dd006600788fd002208b2007c00f003200f418b84b300ed003e007801980de01ea007c01900ca01dc006c1db09660d24007819f001a0a741118afc803301bc00c807d14a601dc0ed801b09662a8400783491c6e00340ae830d058501be008806e80fb00f403dc01914a501e6012804880df153401e801900de00546a0406f8d2e012201dc13900aa069c01d8675029e01bc05d80b080ef026400cc019007a0fa400c8077003600e460d804b186101de020801880db0ba4034404185d203bc02084c30305010600b800b0a362bc406e81d90c6e137406b401980da0104623801905823444039c3e900a3012c64d401980da2b9c06e8d6d19360804102800f0a3602b400c83a308ee121c24880511a22104452c83b307e501b6008808e80d3060c15d84be80b3014c26e8ca0809f05ac2ae8d690e9609ec0df84a9138a02842eb86cf1acd012e07780ad040a0e8c0484041811e008600a80488033080c11d83a1075e) (ReplayFast.packedGroup 5 0x37141e78c9b19ca0524623400580420e8c0564003800e000c00480048007003c01c80031aed001e007803900f1000e00780030072004401b8007085a09ec04c8d75012202940148095011e175c158857104b210442cf8201046a0d3a001c005018200e40018d7280130024046854f0159003e06080058072003c001801107d600dc0048007000a358c0328185004a362c00e86bd085a09ec01384b11b0e005468d401d801e000c002801107d600e400e8d62804f0b3c008402580220fac0018039001e00146b18065030a00dc0048007004a361c01382cf0d79009e0078005000600946c3801107d600e46b18065006e15d42928051047e071c0ec8c4d01ca031c13880bc804b00441f580030072003c0028d6300ca001c01640058072003c00883eb006e009c2d38099004a00c40328d750ae20012018c011004e02640078d8d004a00e400780071aca00b6370806c805300442168037011e10440514025804a003c6c84027804e00e4007801107d6019405740278072003c01380b71ac9009e0078d8e804b009400883eb00ca003c05880b7189e037c6c74025801e00e46b2401d816e019200ac6e10175003e0408010800700540048007012e00e4019801107d6000c6ba801d0e96003c12f86a101860caa00ec01d006e040a001c01d006e000c081800f807200cc00a8009000e025c62180f900220fac01b82890e9635a4225827b00de235401d800f01f5000e00883eb01ae009457784110c320de444286f3000e00441f580d7003a00945778411094600dc1a7842b07ea11dc2b885f5007200cc39a803f075a0c7c28e8ce500b2000a012c011003a1bfc6d485a50ed900560038011002a011c3908411072a00740048007012e00e40198011006e34dc0128d7504ba1a7c0818d68804b00240038097007200cc0448d6904b602a200ec0330072009400e80471a75007601c8033188e00cc01c801d1aea0044013842b00621cda013c0330072002400380971ac900760048007012e00e4019801107d6010c013802d03da02fc00e80f900520a243a580731ad100a607c801107d6001c0f680d70012025c019803700ae02cc21080cf096e1ac408d84d504e20a0c52a82f50d3204c4336868d009e171200ec01107d6010c016800701ae009c0048039006600dc0188aef0822027c30c834f09460eb403a837901b61b8c014805f00820072016c0250012001c04b8039006600b2021c0250012001c04b8039006600b401c80330012001c04b81ed008a310c01f8c130052014c04d8ce4807f027c0084025807200cc012403b84b60122019c01107d60024003826b00c9005601b807e8023)) (q (ReplayFast.packedGroup 3 0x31ca006c03d0116024c00d400b9b2a00f400380090026003400780bb001633d462b809d1afd002e01e81d90015003e01e80090026006c67a8003800600f400682e9001d001e004803d0002260c003801b19e9002628d803c800b00141f580650a360022005c22302ba2bf415882710105002600183eb00ca004c07780170422002c004801b01760c440ec803515620ac403e400980060fac0328017157a00240408cea801f007c55e8461044606441868129095a0ef4069400980060fac03280230221001e00180230e660364132852701760c64030865703fa00ba002c003000a0204010851b01de005c18b82051aca) (ReplayFast.packedGroup 2 0x39000a000c003800900961b0c0008d651a221b7c1da888900c500260028003001235d40438dcd000a000c00380dd00e235e2004c019000f00146b68003807a00ac00380090026002c006800f03321264001400f812633ac0258cd1014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27595 : (runProg 6 (evenMask 217) (s27595,get4 s27595 0) p27595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h11 h25 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h98 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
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
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27595 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4455,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5416,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2121,(R (R Z6682 u54 54) u118 118),Z2121,Z2121⟩,Z3115⟩,⟨⟨(R Z294 u69 69),Z4854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1404,Z5694,Z1404,Z1404⟩,⟨(R u101 Z2329 101),(R (R Z6941 u54 54) u118 118),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3385⟩,⟨⟨(R Z616 u75 75),Z5068,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1605 96),Z5860,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2485 112),(R (R Z7165 u54 54) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3701⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5255,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 Z1845 98),Z6316,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2962,Z7779,Z2962,Z2962⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4643,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1185 85),Z5548,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2189,Z6741,Z2189,Z2189⟩,(R Z3182 u54 54)⟩,⟨⟨Z331,Z4916,Z331,Z331⟩,⟨(R u96 Z1445 96),Z5726,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2362 48),Z6970,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3430⟩,⟨⟨Z645,Z5133,Z645,Z645⟩,⟨(R u96 Z1652 96),Z5994,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2605 113),Z7459,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3769⟩,⟨⟨(R Z934 u81 81),Z5288,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6380,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2996,(R (R Z7826 u54 54) u118 118),Z2996,Z2996⟩,Z4123⟩⟩,⟨⟨⟨Z185,Z4737,Z185,Z185⟩,⟨(R u96 Z1236 96),Z5603,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2229,Z6805,Z2229,Z2229⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z377,Z4946,Z377,Z377⟩,⟨(R u85 Z1512 85),Z5765,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2405 48),(R (R Z7029 u54 54) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3505⟩,⟨⟨(R u10 Z690 10),Z5182,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u98 Z1756 98),Z6066,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2675,Z7500,Z2675,Z2675⟩,Z3855⟩,⟨⟨(R Z985 u81 81),Z5336,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z2014 101),Z6442,(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3041,Z4211⟩⟩,⟨⟨⟨Z251,Z4774,Z251,Z251⟩,⟨(R u10 Z1327 10),Z5657,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u48 Z2261 48),Z6873,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3331⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5007,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u96 Z1560 96),Z5824,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2466 48),Z7094,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3617⟩,⟨⟨Z748,Z5224,Z748,Z748⟩,⟨Z1798,Z6136,Z1798,Z1798⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7598,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3875⟩,⟨⟨Z1023,Z5370,Z1023,Z1023⟩,⟨(R u112 Z2070 112),Z6632,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3078,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1119 u21 21) u54 54),Z5505,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2131 u97 97),Z6704,(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3125⟩,⟨⟨Z299,Z4877,Z299,Z299⟩,⟨(R (R Z1410 u75 75) u89 89),Z5699,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u101 Z2336 101),Z6946,(R u101 Z2336 101),(R u101 Z2336 101)⟩,Z3397⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u32 Z1628 32),Z5868,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2506 113),Z7404,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5259,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1852,Z6328,Z1852,Z1852⟩,⟨Z2975,Z7785,Z2975,Z2975⟩,Z4043⟩⟩,⟨⟨⟨Z158,Z4671,Z158,Z158⟩,⟨(R Z1199 u119 119),Z5564,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2203,Z6747,Z2203,Z2203⟩,(R Z3210 u118 118)⟩,⟨⟨Z343,Z4926,Z343,Z343⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2376 112),Z7006,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨Z660,Z5141,Z660,Z660⟩,⟨(R u96 Z1656 96),Z6006,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2626 u119 119),(R (R Z7474 u54 54) u118 118),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3820⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5299,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 (R u98 Z1951 98) 101),Z6392,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,Z3005,Z4143⟩⟩,⟨⟨⟨Z189,Z4751,Z189,Z189⟩,⟨(R u96 Z1244 96),Z5624,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2238 u75 75),Z6816,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z391,Z4984,Z391,Z391⟩,⟨(R u32 Z1523 32),Z5776,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2428 112),Z7069,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3531⟩,⟨⟨(R Z720 u74 74),Z5186,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6080,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨Z2679,Z7538,Z2679,Z2679⟩,Z3859⟩,⟨⟨Z992,Z5349,Z992,Z992⟩,⟨(R Z2028 u119 119),Z6576,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3045,Z4239⟩⟩,⟨⟨⟨Z262,Z4780,Z262,Z262⟩,⟨(R (R Z1356 u74 74) u89 89),Z5666,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2275 112),Z6887,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339⟩,⟨⟨(R u11 Z518 11),Z5043,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u32 Z1576 32),Z5832,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2473 112),Z7138,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642⟩,⟨⟨(R Z771 u75 75),Z5235,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1808,Z6148,Z1808,Z1808⟩,⟨(R (R Z2888 u118 118) u119 119),Z7603,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,Z3880⟩,⟨⟨Z1028,Z5381,Z1028,Z1028⟩,⟨(R u112 Z2076 112),Z6648,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3086,Z4335⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4511,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1126 85),Z5524,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2136,Z6717,Z2136,Z2136⟩,(R Z3152 u117 117)⟩,⟨⟨Z308,Z4902,Z308,Z308⟩,⟨(R u32 Z1419 32),Z5703,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u101 Z2341 101),(R (R Z6954 u54 54) u118 118),(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3415⟩,⟨⟨Z628,Z5097,Z628,Z628⟩,⟨(R u96 Z1644 96),Z5872,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2550 113),(R (R Z7418 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3759⟩,⟨⟨Z921,Z5263,Z921,Z921⟩,⟨(R u98 Z1858 98),Z6342,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2985,(R (R Z7790 u54 54) u118 118),Z2985,Z2985⟩,Z4071⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4715,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5576,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u11 Z2208 11),(R (R Z6788 u54 54) u118 118),(R u11 Z2208 11),(R u11 Z2208 11)⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z347 u69 69),Z4932,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1466,Z5744,Z1466,Z1466⟩,⟨(R u112 Z2386 112),(R (R Z7017 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3489⟩,⟨⟨(R Z668 u69 69),Z5145,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6020,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R Z7481 u54 54) u118 118),Z2647,Z2647⟩,Z3827⟩,⟨⟨Z969,Z5304,Z969,Z969⟩,⟨(R u101 Z1959 101),Z6422,(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R (R Z3021 u51 51) u57 57),Z4171⟩⟩,⟨⟨⟨Z193,Z4757,Z193,Z193⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5634,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2242,Z6853,Z2242,Z2242⟩,Z3320⟩,⟨⟨Z404,Z4991,Z404,Z404⟩,⟨(R u96 Z1546 96),Z5787,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2432 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3560⟩,⟨⟨(R u11 Z735 11),Z5196,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1765,Z6094,Z1765,Z1765⟩,⟨(R u55 Z2790 55),Z7551,(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3863⟩,⟨⟨Z1008,Z5357,Z1008,Z1008⟩,⟨(R u48 Z2047 48),(R (R Z6584 u54 54) u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3049,Z4259⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4814,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1360,Z5679,Z1360,Z1360⟩,⟨(R u112 Z2285 112),Z6895,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3359⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5058,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R u32 Z1580 32),Z5837,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2477 112),Z7144,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649⟩,⟨⟨(R Z775 u75 75),Z5241,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R Z1813 u97 97),Z6160,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2924 113),Z7617,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3975⟩,⟨⟨Z1036,Z5394,Z1036,Z1036⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R Z6656 u54 54) u118 118),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3103,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4623,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5540,Z1148,Z1148⟩,⟨(R u98 Z2170 98),Z6725,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R Z3157 u117 117)⟩,⟨⟨Z320,Z4906,Z320,Z320⟩,⟨(R u32 Z1431 32),Z5707,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3422⟩,⟨⟨(R Z639 u9 9),Z5123,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1648 96),Z5960,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2557 113),Z7454,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3763⟩,⟨⟨Z927,Z5267,Z927,Z927⟩,⟨(R u101 Z1899 101),Z6350,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2991,Z7821,Z2991,Z2991⟩,Z4107⟩⟩,⟨⟨⟨Z174,Z4731,Z174,Z174⟩,⟨(R u32 Z1221 32),Z5585,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2218,Z6797,Z2218,Z2218⟩,(R Z3262 u119 119)⟩,⟨⟨(R Z352 u69 69),Z4938,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1500 85),Z5749,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2390 112),(R (R Z7022 u54 54) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3498⟩,⟨⟨(R u10 Z676 10),Z5151,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u98 Z1752 98),Z6042,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2671,Z7494,Z2671,Z2671⟩,Z3847⟩,⟨⟨Z980,Z5312,Z980,Z980⟩,⟨(R u55 Z1996 55),(R (R Z6430 u54 54) u118 118),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3031,Z4191⟩⟩,⟨⟨⟨(R (R Z218 u21 21) u37 37),Z4769,(R (R Z218 u21 21) u37 37),(R (R Z218 u21 21) u37 37)⟩,⟨Z1307,Z5648,Z1307,Z1307⟩,⟨(R u48 Z2249 48),Z6867,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3325⟩,⟨⟨(R u10 Z471 10),Z4998,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1556 96),Z5815,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2436 112),Z7088,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩,⟨⟨Z740,Z5203,Z740,Z740⟩,⟨(R (R Z1789 u3 3) u51 51),Z6114,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u55 Z2797 55),(R (R Z7559 u54 54) u118 118),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3869⟩,⟨⟨Z1017,Z5363,Z1017,Z1017⟩,⟨(R u112 Z2061 112),Z6596,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3054,Z4279⟩⟩,⟨⟨⟨Z289,Z4840,Z289,Z289⟩,⟨(R u25 Z1375 25),Z5685,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2314,Z6932,Z2314,Z2314⟩,Z3376⟩,⟨⟨(R u11 (R u10 Z567 10) 11),Z5062,(R u11 (R u10 Z567 10) 11),(R u11 (R u10 Z567 10) 11)⟩,⟨(R u96 Z1601 96),Z5855,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2481 112),Z7157,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5248,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z6294,Z1818,Z1818⟩,⟨(R u113 Z2936 113),(R (R Z7626 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3995⟩,⟨⟨Z1040,Z5405,Z1040,Z1040⟩,⟨Z2113,Z6668,Z2113,Z2113⟩,Z3108,Z4419⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z4459,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5417,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2122,(R (R Z6684 u54 54) u118 118),Z2122,Z2122⟩,Z3119⟩,⟨⟨(R Z295 u69 69),Z4859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5695,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u101 Z2330 101),Z6943,(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3393⟩,⟨⟨(R Z617 u74 74),Z5069,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1606 96),Z5861,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2487 112),(R (R Z7166 u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3703⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5256,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u98 Z1846 98),Z6322,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2965,Z7780,Z2965,Z2965⟩,Z4027⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4647,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1186 85),Z5560,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u11 Z2193 11),Z6742,(R u11 Z2193 11),(R u11 Z2193 11)⟩,(R Z3184 u54 54)⟩,⟨⟨Z332,Z4921,Z332,Z332⟩,⟨(R u96 Z1446 96),Z5727,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2363 48),Z7002,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3445⟩,⟨⟨Z651,Z5134,Z651,Z651⟩,⟨(R u96 Z1653 96),Z5996,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2615 113),Z7460,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3771⟩,⟨⟨Z936,Z5291,Z936,Z936⟩,⟨Z1924,(R (R Z6382 u54 54) u118 118),Z1924,Z1924⟩,⟨Z2997,(R (R Z7834 u54 54) u118 118),Z2997,Z2997⟩,Z4127⟩⟩,⟨⟨⟨Z186,Z4739,Z186,Z186⟩,⟨(R u96 Z1238 96),Z5606,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2232,Z6809,Z2232,Z2232⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z378,Z4969,Z378,Z378⟩,⟨(R Z1515 u89 89),Z5766,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2407 48),(R (R Z7030 u54 54) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3506⟩,⟨⟨Z695,Z5183,Z695,Z695⟩,⟨(R u98 Z1757 98),Z6074,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2676,Z7532,Z2676,Z2676⟩,Z3856⟩,⟨⟨(R Z986 u81 81),Z5337,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u101 Z2016 101),Z6444,(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z3042,Z4223⟩⟩,⟨⟨⟨Z255,Z4775,Z255,Z255⟩,⟨Z1348,Z5658,Z1348,Z1348⟩,⟨(R u112 Z2269 112),(R (R Z6875 u54 54) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3333⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z5015,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1573 32),Z5825,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2467 48),Z7100,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3618⟩,⟨⟨Z765,Z5227,Z765,Z765⟩,⟨Z1799,Z6142,Z1799,Z1799⟩,⟨(R Z2866 u54 54),Z7599,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3877⟩,⟨⟨Z1024,Z5374,Z1024,Z1024⟩,⟨(R u112 Z2071 112),(R (R Z6634 u54 54) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3080,Z4315⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4483,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z1121 u54 54),Z5506,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2133 u97 97),Z6708,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R Z3131 u57 57)⟩,⟨⟨Z300,Z4890,Z300,Z300⟩,⟨(R Z1411 u75 75),Z5700,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u101 Z2338 101),Z6950,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3399⟩,⟨⟨Z622,Z5078,Z622,Z622⟩,⟨(R u32 Z1629 32),Z5869,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2508 113),(R (R Z7406 u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3739⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5260,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1854,(R (R Z6330 u54 54) u118 118),Z1854,Z1854⟩,⟨Z2978,Z7786,Z2978,Z2978⟩,Z4047⟩⟩,⟨⟨⟨Z159,Z4679,Z159,Z159⟩,⟨(R u32 Z1203 32),Z5565,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u11 Z2204 11),Z6780,(R u11 Z2204 11),(R u11 Z2204 11)⟩,(R u55 Z3222 55)⟩,⟨⟨Z344,Z4927,Z344,Z344⟩,⟨(R u96 Z1456 96),Z5741,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2377 112),Z7007,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3462⟩,⟨⟨Z663,Z5142,Z663,Z663⟩,⟨(R u96 Z1657 96),Z6008,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2628,Z7476,Z2628,Z2628⟩,Z3821⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5301,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1954 101),Z6394,(R u101 Z1954 101),(R u101 Z1954 101)⟩,Z3006,Z4147⟩⟩,⟨⟨⟨Z190,Z4752,Z190,Z190⟩,⟨(R u96 Z1245 96),Z5625,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2239 u75 75),Z6849,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z400,Z4985,Z400,Z400⟩,⟨(R u32 Z1531 32),Z5778,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),Z7073,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3553⟩,⟨⟨Z721,Z5189,Z721,Z721⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z6082 u54 54) u118 118),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2680,Z7546,Z2680,Z2680⟩,Z3860⟩,⟨⟨Z993,Z5351,Z993,Z993⟩,⟨(R u48 Z2039 48),Z6578,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3046,Z4243⟩⟩,⟨⟨⟨Z263,Z4785,Z263,Z263⟩,⟨(R (R Z1357 u74 74) u89 89),Z5668,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2279 112),Z6888,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341⟩,⟨⟨(R u11 Z519 11),Z5046,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u32 Z1577 32),Z5834,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2474 112),(R (R Z7140 u54 54) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644⟩,⟨⟨(R Z772 u75 75),Z5236,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1809,(R (R Z6150 u54 54) u118 118),Z1809,Z1809⟩,⟨(R (R Z2890 u118 118) u119 119),Z7612,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z3881⟩,⟨⟨Z1029,Z5389,Z1029,Z1029⟩,⟨Z2083,Z6650,Z2083,Z2083⟩,Z3092,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4527,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1127 85),Z5526,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u10 Z2146 10),Z6718,(R u10 Z2146 10),(R u10 Z2146 10)⟩,(R Z3153 u117 117)⟩,⟨⟨Z309,Z4903,Z309,Z309⟩,⟨(R u32 Z1425 32),Z5704,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2344,Z6956,Z2344,Z2344⟩,Z3417⟩,⟨⟨Z632,Z5107,Z632,Z632⟩,⟨(R u96 Z1645 96),Z5918,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7420,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3760⟩,⟨⟨Z922,Z5264,Z922,Z922⟩,⟨(R u98 Z1859 98),Z6343,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2988,Z7796,Z2988,Z2988⟩,Z4079⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4719,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z5581,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u11 Z2209 11),Z6790,(R u11 Z2209 11),(R u11 Z2209 11)⟩,(R Z3259 u119 119)⟩,⟨⟨(R Z348 u69 69),Z4933,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u25 Z1472 25),Z5745,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R u112 Z2387 112),Z7019,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3493⟩,⟨⟨(R Z669 u69 69),Z5146,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u98 Z1749 98),Z6026,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2648,(R (R Z7482 u54 54) u118 118),Z2648,Z2648⟩,Z3828⟩,⟨⟨Z971,Z5305,Z971,Z971⟩,⟨(R u98 Z1963 98),Z6424,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R Z3023 u51 51) u57 57),Z4179⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5636,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2243 48),Z6854,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3321⟩,⟨⟨Z405,Z4992,Z405,Z405⟩,⟨(R u96 Z1547 96),Z5788,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2433 112),Z7079,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3561⟩,⟨⟨(R u11 Z736 11),Z5197,(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1770,Z6098,Z1770,Z1770⟩,⟨(R u55 Z2791 55),(R (R Z7552 u54 54) u118 118),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3864⟩,⟨⟨Z1014,Z5359,Z1014,Z1014⟩,⟨(R u48 Z2048 48),Z6590,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3050,Z4263⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4816,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u25 (R u11 Z1363 11) 25),Z5681,(R u25 (R u11 Z1363 11) 25),(R u25 (R u11 Z1363 11) 25)⟩,⟨(R u112 Z2286 112),(R (R Z6896 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3363⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5059,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R u32 Z1582 32),Z5848,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2478 112),Z7152,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651⟩,⟨⟨Z777,Z5242,Z777,Z777⟩,⟨(R Z1814 u97 97),Z6162,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7618 u54 54) u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3979⟩,⟨⟨Z1037,Z5395,Z1037,Z1037⟩,⟨(R (R Z2108 u9 9) u57 57),Z6662,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3104,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4627,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u55 Z1167 55),Z5541,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u98 Z2176 98),(R (R Z6726 u54 54) u118 118),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3158⟩,⟨⟨(R Z322 u3 3),Z4909,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),Z5712,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2352 48),(R (R Z6966 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3424⟩,⟨⟨(R Z640 u9 9),Z5125,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),Z5970,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7455,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3764⟩,⟨⟨(R Z931 u81 81),Z5271,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6366,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2993,Z7822,Z2993,Z2993⟩,Z4111⟩⟩,⟨⟨⟨Z177,Z4733,Z177,Z177⟩,⟨(R u96 Z1229 96),Z5586,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2223,Z6799,Z2223,Z2223⟩,Z3264⟩,⟨⟨Z353,Z4939,Z353,Z353⟩,⟨(R u85 Z1501 85),Z5752,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2401,Z7024,Z2401,Z2401⟩,Z3500⟩,⟨⟨(R u10 Z677 10),Z5164,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u98 Z1753 98),Z6046,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2672,(R (R Z7496 u54 54) u118 118),Z2672,Z2672⟩,Z3849⟩,⟨⟨Z981,Z5330,Z981,Z981⟩,⟨(R u101 Z2004 101),(R (R Z6432 u54 54) u118 118),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3032,Z4199⟩⟩,⟨⟨⟨Z247,Z4771,Z247,Z247⟩,⟨(R u25 (R u10 Z1315 10) 25),Z5649,(R u25 (R u10 Z1315 10) 25),(R u25 (R u10 Z1315 10) 25)⟩,⟨(R u48 Z2255 48),(R (R Z6869 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3326⟩,⟨⟨(R u10 Z472 10),Z4999,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1557 96),Z5816,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2437 112),(R (R Z7090 u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨(R u11 Z741 11),Z5213,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨(R (R Z1791 u3 3) u51 51),Z6118,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u55 Z2801 55),(R (R Z7560 u54 54) u118 118),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3870⟩,⟨⟨Z1018,Z5365,Z1018,Z1018⟩,⟨(R u112 Z2064 112),Z6598,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3074,Z4287⟩⟩,⟨⟨⟨Z290,Z4843,Z290,Z290⟩,⟨(R u25 (R u11 Z1376 11) 25),Z5686,(R u25 (R u11 Z1376 11) 25),(R u25 (R u11 Z1376 11) 25)⟩,⟨(R Z2316 u37 37),Z6933,(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3378⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5064,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1602 96),Z5856,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2482 112),(R (R Z7158 u54 54) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5252,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z6298,Z1828,Z1828⟩,⟨Z2946,Z7630,Z2946,Z2946⟩,Z3999⟩,⟨⟨Z1041,Z5407,Z1041,Z1041⟩,⟨Z2115,Z6672,Z2115,Z2115⟩,Z3109,Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,Z5453,Z1095,Z1095⟩,⟨Z2128,(R (R Z6686 u54 54) u118 118),Z2128,Z2128⟩,Z3120⟩,⟨⟨(R Z296 u69 69),Z4862,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1408 u89 89),Z5696,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u101 Z2332 101),Z6944,(R u101 Z2332 101),(R u101 Z2332 101)⟩,Z3394⟩,⟨⟨Z618,Z5070,Z618,Z618⟩,⟨(R u96 Z1607 96),Z5862,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2500 49),Z7170,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3704⟩,⟨⟨Z883,Z5257,Z883,Z883⟩,⟨(R u98 Z1847 98),Z6324,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7782 u54 54) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4035⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4663,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u85 Z1188 85),Z5562,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u11 Z2198 11),(R (R Z6743 u54 54) u118 118),(R u11 Z2198 11),(R u11 Z2198 11)⟩,(R Z3205 u118 118)⟩,⟨⟨Z333,Z4924,Z333,Z333⟩,⟨(R u96 Z1450 96),Z5729,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2364 48),Z7003,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3446⟩,⟨⟨Z656,Z5135,Z656,Z656⟩,⟨(R u96 Z1654 96),Z6002,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2616 113),Z7468,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3773⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5293,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1946 u34 34) u37 37),(R (R Z6384 u54 54) u118 118),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z2998,Z7842,Z2998,Z2998⟩,Z4131⟩⟩,⟨⟨⟨Z187,Z4745,Z187,Z187⟩,⟨(R u96 Z1241 96),Z5610,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z379,Z4979,Z379,Z379⟩,⟨(R u32 Z1520 32),Z5767,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2410 48),Z7035,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3510⟩,⟨⟨(R Z718 u74 74),Z5184,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u98 Z1758 98),Z6076,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2677,(R (R Z7534 u54 54) u118 118),Z2677,Z2677⟩,Z3857⟩,⟨⟨(R Z988 u81 81),Z5339,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u101 Z2018 101),Z6448,(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z3043,Z4227⟩⟩,⟨⟨⟨Z256,Z4778,Z256,Z256⟩,⟨(R (R Z1354 u74 74) u89 89),Z5659,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z6876 u54 54) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3335⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5028,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1574 32),Z5826,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2471 48),(R (R Z7102 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619⟩,⟨⟨Z766,Z5230,Z766,Z766⟩,⟨Z1800,Z6144,Z1800,Z1800⟩,⟨Z2885,(R (R Z7600 u54 54) u118 118),Z2885,Z2885⟩,Z3878⟩,⟨⟨Z1025,Z5376,Z1025,Z1025⟩,⟨(R u112 Z2073 112),(R (R Z6636 u54 54) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3081,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4491,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1122 85),Z5507,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2134 u97 97),Z6710,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3141⟩,⟨⟨Z302,Z4900,Z302,Z302⟩,⟨(R (R Z1412 u75 75) u89 89),Z5701,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u101 Z2339 101),Z6952,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3412⟩,⟨⟨Z626,Z5090,Z626,Z626⟩,⟨(R u32 Z1642 32),Z5870,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2512 113),Z7409,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3756⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5261,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u98 Z1856 98),(R (R Z6332 u54 54) u118 118),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2982,(R (R Z7788 u54 54) u118 118),Z2982,Z2982⟩,Z4051⟩⟩,⟨⟨⟨Z160,Z4699,Z160,Z160⟩,⟨(R u32 Z1209 32),Z5573,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u11 Z2205 11),Z6786,(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u55 Z3228 55)⟩,⟨⟨Z345,Z4928,Z345,Z345⟩,⟨(R u96 Z1457 96),Z5742,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2378 112),Z7008,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3465⟩,⟨⟨(R Z665 u69 69),Z5143,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1658 96),(R (R Z6010 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,Z7477,Z2645,Z2645⟩,Z3822⟩,⟨⟨Z967,Z5302,Z967,Z967⟩,⟨(R u101 (R u98 Z1955 98) 101),Z6414,(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,Z3009,Z4155⟩⟩,⟨⟨⟨Z191,Z4754,Z191,Z191⟩,⟨(R u96 Z1247 96),Z5629,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2240 u75 75),Z6850,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3317⟩,⟨⟨Z401,Z4987,Z401,Z401⟩,⟨(R u32 Z1534 32),Z5784,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2430 112),Z7075,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3555⟩,⟨⟨(R Z723 u74 74),Z5192,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6084 u54 54) u118 118),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z7547 u54 54) u118 118),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3861⟩,⟨⟨Z999,Z5353,Z999,Z999⟩,⟨(R u48 Z2044 48),Z6580,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3047,Z4247⟩⟩,⟨⟨⟨Z267,Z4787,Z267,Z267⟩,⟨(R (R Z1358 u74 74) u89 89),Z5669,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u112 Z2280 112),Z6892,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3351⟩,⟨⟨(R u11 Z522 11),Z5053,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u32 Z1578 32),Z5835,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),Z7142,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3645⟩,⟨⟨(R Z773 u75 75),Z5239,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1810,(R (R Z6152 u54 54) u118 118),Z1810,Z1810⟩,⟨(R Z2892 u118 118),(R (R Z7613 u54 54) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3885⟩,⟨⟨Z1030,Z5391,Z1030,Z1030⟩,⟨Z2084,Z6652,Z2084,Z2084⟩,Z3099,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4575,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1129 85),Z5529,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u98 Z2164 98),Z6722,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z3155 u117 117)⟩,⟨⟨Z310,Z4904,Z310,Z310⟩,⟨(R u32 Z1426 32),Z5705,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2349 48),Z6957,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3418⟩,⟨⟨Z633,Z5117,Z633,Z633⟩,⟨(R u96 Z1646 96),Z5954,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2552 113),Z7421,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3761⟩,⟨⟨Z923,Z5265,Z923,Z923⟩,⟨(R u98 Z1860 98),Z6344,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2989,(R (R Z7818 u54 54) u118 118),Z2989,Z2989⟩,Z4095⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4723,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z5583,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2210,Z6791,Z2210,Z2210⟩,Z3260⟩,⟨⟨(R Z349 u69 69),Z4935,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u25 Z1485 25),Z5746,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u112 Z2388 112),Z7020,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3495⟩,⟨⟨(R Z670 u69 69),Z5147,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u98 Z1750 98),Z6030,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2664,Z7487,Z2664,Z2664⟩,Z3830⟩,⟨⟨Z972,Z5306,Z972,Z972⟩,⟨Z1977,Z6426,Z1977,Z1977⟩,(R (R Z3025 u51 51) u57 57),Z4183⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4763,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5637,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2247 48),Z6863,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3323⟩,⟨⟨(R u65 Z450 65),Z4996,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1548 96),Z5813,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2434 112),Z7082,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3591⟩,⟨⟨Z738,Z5198,Z738,Z738⟩,⟨(R Z1787 u3 3),Z6100,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u55 Z2795 55),Z7555,(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3866⟩,⟨⟨Z1015,Z5360,Z1015,Z1015⟩,⟨(R u48 Z2050 48),Z6592,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3051,Z4267⟩⟩,⟨⟨⟨Z285,Z4822,Z285,Z285⟩,⟨(R u25 (R u11 Z1372 11) 25),Z5683,(R u25 (R u11 Z1372 11) 25),(R u25 (R u11 Z1372 11) 25)⟩,⟨(R u112 Z2287 112),Z6898,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3372⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5060,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R u96 Z1599 96),Z5849,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2479 112),(R (R Z7153 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5244,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1815 u97 97),Z6164,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2930 113),(R (R Z7624 u54 54) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3983⟩,⟨⟨Z1038,Z5396,Z1038,Z1038⟩,⟨(R (R Z2109 u9 9) u57 57),Z6664,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3105,Z4407⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1175 85),Z5543,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u98 Z2179 98),Z6729,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R Z3180 u54 54)⟩,⟨⟨(R Z323 u3 3),Z4910,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1440 96),Z5713,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2360 48),Z6968,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3427⟩,⟨⟨(R Z643 u9 9),Z5127,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1650 96),Z5974,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2603 113),(R (R Z7456 u54 54) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3765⟩,⟨⟨(R Z932 u81 81),Z5272,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6374,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2994,(R (R Z7824 u54 54) u118 118),Z2994,Z2994⟩,Z4115⟩⟩,⟨⟨⟨Z179,Z4734,Z179,Z179⟩,⟨(R u96 Z1232 96),Z5592,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2226,(R (R Z6801 u54 54) u118 118),Z2226,Z2226⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z354,Z4940,Z354,Z354⟩,⟨(R u85 Z1506 85),Z5760,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2402 48),Z7025,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3501⟩,⟨⟨(R u10 Z678 10),Z5173,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u98 Z1754 98),Z6048,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2673,Z7498,Z2673,Z2673⟩,Z3852⟩,⟨⟨(R Z983 u81 81),Z5332,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u101 Z2007 101),Z6438,(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3035,Z4203⟩⟩,⟨⟨⟨Z249,Z4772,Z249,Z249⟩,⟨(R u25 Z1316 25),Z5651,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u48 Z2259 48),Z6871,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3327⟩,⟨⟨(R u10 Z475 10),Z5000,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1558 96),Z5820,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2457 48),Z7092,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3615⟩,⟨⟨(R u11 Z742 11),Z5222,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1796,Z6120,Z1796,Z1796⟩,⟨(R u55 Z2802 55),Z7565,(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3873⟩,⟨⟨Z1019,Z5368,Z1019,Z1019⟩,⟨(R u112 Z2065 112),Z6600,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3075,Z4299⟩⟩,⟨⟨⟨Z292,Z4846,Z292,Z292⟩,⟨(R u11 Z1380 11),Z5692,(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨(R u101 Z2326 101),Z6937,(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3380⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5066,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1603 96),Z5857,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2483 112),Z7161,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3697⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5253,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1839 u34 34),Z6300,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2958,Z7631,Z2958,Z2958⟩,Z4011⟩,⟨⟨(R u85 Z1070 85),Z5413,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2116,(R (R Z6678 u54 54) u118 118),Z2116,Z2116⟩,Z3113,Z4435⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1116 u21 21),Z5480,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z2130 u97 97),(R (R Z6688 u54 54) u118 118),(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3121⟩,⟨⟨(R Z298 u69 69),Z4875,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5697,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u101 Z2335 101),Z6945,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3395⟩,⟨⟨Z620,Z5071,Z620,Z620⟩,⟨(R u96 Z1608 96),Z5865,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z7398,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3706⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5258,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u98 Z1848 98),Z6326,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7784,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4039⟩⟩,⟨⟨⟨Z141,Z4667,Z141,Z141⟩,⟨Z1191,Z5563,Z1191,Z1191⟩,⟨(R u11 Z2202 11),Z6746,(R u11 Z2202 11),(R u11 Z2202 11)⟩,(R Z3208 u118 118)⟩,⟨⟨Z336,Z4925,Z336,Z336⟩,⟨(R u96 Z1451 96),Z5733,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2375 112),(R (R Z7004 u54 54) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3452⟩,⟨⟨Z657,Z5137,Z657,Z657⟩,⟨(R u96 Z1655 96),Z6004,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2617 113),(R (R Z7469 u54 54) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3774⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5298,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1948 u37 37) u54 54),Z6390,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z2999,Z4139⟩⟩,⟨⟨⟨Z188,Z4746,Z188,Z188⟩,⟨(R u96 Z1242 96),Z5614,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2237 u75 75),(R (R Z6813 u54 54) u118 118),(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z380,Z4981,Z380,Z380⟩,⟨(R u32 Z1522 32),Z5775,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2411 48),Z7068,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3528⟩,⟨⟨(R Z719 u74 74),Z5185,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6078,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨Z2678,Z7537,Z2678,Z2678⟩,Z3858⟩,⟨⟨Z989,Z5348,Z989,Z989⟩,⟨Z2021,Z6574,Z2021,Z2021⟩,Z3044,Z4231⟩⟩,⟨⟨⟨Z261,Z4779,Z261,Z261⟩,⟨(R Z1355 u89 89),Z5661,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2274 112),(R (R Z6877 u54 54) u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3337⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5030,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1575 32),Z5827,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2472 112),Z7105,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620⟩,⟨⟨Z770,Z5231,Z770,Z770⟩,⟨Z1801,Z6146,Z1801,Z1801⟩,⟨(R (R Z2887 u118 118) u119 119),Z7602,(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,Z3879⟩,⟨⟨Z1027,Z5378,Z1027,Z1027⟩,⟨(R u112 Z2074 112),Z6646,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3082,Z4327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4503,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1124 85),Z5508,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2135 u97 97),Z6712,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3150⟩,⟨⟨Z304,Z4901,Z304,Z304⟩,⟨(R u32 Z1414 32),Z5702,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2340,Z6953,Z2340,Z2340⟩,Z3413⟩,⟨⟨Z627,Z5096,Z627,Z627⟩,⟨(R u96 Z1643 96),Z5871,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z7410,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3758⟩,⟨⟨Z920,Z5262,Z920,Z920⟩,⟨(R u98 Z1857 98),Z6338,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2984,(R (R Z7789 u54 54) u118 118),Z2984,Z2984⟩,Z4067⟩⟩,⟨⟨⟨Z161,Z4711,Z161,Z161⟩,⟨(R u32 Z1212 32),Z5574,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u11 Z2207 11),Z6787,(R u11 Z2207 11),(R u11 Z2207 11)⟩,Z3234⟩,⟨⟨Z346,Z4931,Z346,Z346⟩,⟨(R u96 Z1458 96),Z5743,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2385 112),Z7016,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3488⟩,⟨⟨(R Z666 u69 69),Z5144,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6012 u54 54) u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2646,(R (R Z7480 u54 54) u118 118),Z2646,Z2646⟩,Z3823⟩,⟨⟨Z968,Z5303,Z968,Z968⟩,⟨(R u101 (R u98 Z1957 98) 101),Z6416,(R u101 (R u98 Z1957 98) 101),(R u101 (R u98 Z1957 98) 101)⟩,Z3018,Z4167⟩⟩,⟨⟨⟨Z192,Z4756,Z192,Z192⟩,⟨(R u25 Z1255 25),Z5630,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R Z2241 u75 75),(R (R Z6851 u54 54) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3319⟩,⟨⟨Z403,Z4989,Z403,Z403⟩,⟨(R u32 Z1535 32),Z5785,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2431 112),Z7076,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3559⟩,⟨⟨Z724,Z5195,Z724,Z724⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6090,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u55 Z2789 55),Z7550,(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3862⟩,⟨⟨Z1005,Z5355,Z1005,Z1005⟩,⟨(R u48 Z2045 48),(R (R Z6582 u54 54) u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3048,Z4251⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4793,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1359 u74 74),Z5671,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2281 112),Z6894,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3352⟩,⟨⟨(R u11 Z531 11),Z5056,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1579 32),Z5836,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2476 112),Z7143,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647⟩,⟨⟨Z774,Z5240,Z774,Z774⟩,⟨(R Z1812 u97 97),Z6158,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2921 113),Z7616,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3886⟩,⟨⟨Z1031,Z5393,Z1031,Z1031⟩,⟨(R Z2105 u9 9),(R (R Z6654 u54 54) u118 118),(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z3101,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4579,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1147 u118 118),Z5537,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u98 Z2167 98),Z6724,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R Z3156 u117 117)⟩,⟨⟨Z315,Z4905,Z315,Z315⟩,⟨(R u32 Z1430 32),Z5706,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2350 48),Z6958,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3420⟩,⟨⟨Z634,Z5122,Z634,Z634⟩,⟨(R u96 Z1647 96),Z5956,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7422,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3762⟩,⟨⟨Z926,Z5266,Z926,Z926⟩,⟨Z1869,Z6348,Z1869,Z1869⟩,⟨Z2990,Z7820,Z2990,Z2990⟩,Z4103⟩⟩,⟨⟨⟨Z173,Z4727,Z173,Z173⟩,⟨(R u32 Z1219 32),Z5584,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2217,Z6793,Z2217,Z2217⟩,(R Z3261 u119 119)⟩,⟨⟨(R Z350 u69 69),Z4936,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1490 u21 21),Z5747,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2389 112),Z7021,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3496⟩,⟨⟨Z671,Z5148,Z671,Z671⟩,⟨(R u98 Z1751 98),Z6032,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2669,Z7492,Z2669,Z2669⟩,Z3842⟩,⟨⟨Z979,Z5309,Z979,Z979⟩,⟨(R u55 Z1994 55),Z6428,(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3028,Z4187⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4768,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5647,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R u48 Z2248 48),(R (R Z6864 u54 54) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3324⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z4997,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1549 96),Z5814,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2435 112),Z7086,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3595⟩,⟨⟨Z739,Z5202,Z739,Z739⟩,⟨(R (R Z1788 u3 3) u51 51),Z6110,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u55 Z2796 55),(R (R Z7558 u54 54) u118 118),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3868⟩,⟨⟨Z1016,Z5362,Z1016,Z1016⟩,⟨(R u112 Z2058 112),Z6594,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3052,Z4275⟩⟩,⟨⟨⟨Z288,Z4839,Z288,Z288⟩,⟨(R u25 (R u11 Z1374 11) 25),Z5684,(R u25 (R u11 Z1374 11) 25),(R u25 (R u11 Z1374 11) 25)⟩,⟨Z2295,Z6899,Z2295,Z2295⟩,Z3375⟩,⟨⟨Z565,Z5061,Z565,Z565⟩,⟨(R u96 Z1600 96),Z5852,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2480 112),Z7156,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5247,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1817 u97 97),Z6168,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2933 113),(R (R Z7625 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3987⟩,⟨⟨Z1039,Z5404,Z1039,Z1039⟩,⟨Z2110,Z6666,Z2110,Z2110⟩,Z3107,Z4411⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1177 85),Z5547,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2185 u74 74),Z6734,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3181⟩,⟨⟨(R Z326 u3 3),Z4915,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1444 96),Z5714,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2361 48),Z6969,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3428⟩,⟨⟨(R Z644 u9 9),Z5132,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1651 96),Z5978,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2604 113),Z7458,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3767⟩,⟨⟨(R Z933 u81 81),Z5286,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6378,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2995,(R (R Z7825 u54 54) u118 118),Z2995,Z2995⟩,Z4119⟩⟩,⟨⟨⟨Z183,Z4735,Z183,Z183⟩,⟨(R u96 Z1235 96),Z5597,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2227,Z6804,Z2227,Z2227⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z374,Z4942,Z374,Z374⟩,⟨(R u85 Z1507 85),Z5764,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2404 48),(R (R Z7028 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3503⟩,⟨⟨(R u10 Z689 10),Z5181,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u98 Z1755 98),Z6050,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2674,Z7499,Z2674,Z2674⟩,Z3854⟩,⟨⟨(R Z984 u81 81),Z5334,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2010,Z6440,Z2010,Z2010⟩,Z3037,Z4207⟩⟩,⟨⟨⟨Z250,Z4773,Z250,Z250⟩,⟨(R u25 (R u10 Z1317 10) 25),Z5652,(R u25 (R u10 Z1317 10) 25),(R u25 (R u10 Z1317 10) 25)⟩,⟨(R u48 Z2260 48),Z6872,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3328⟩,⟨⟨(R u10 Z478 10),Z5001,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1559 96),Z5821,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2461 48),Z7093,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3616⟩,⟨⟨(R u11 Z743 11),Z5223,(R u11 Z743 11),(R u11 Z743 11)⟩,⟨Z1797,Z6134,Z1797,Z1797⟩,⟨(R u55 Z2807 55),Z7566,(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3874⟩,⟨⟨Z1021,Z5369,Z1021,Z1021⟩,⟨(R u112 Z2067 112),Z6630,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3077,Z4303⟩⟩,⟨⟨⟨Z293,Z4848,Z293,Z293⟩,⟨Z1395,Z5693,Z1395,Z1395⟩,⟨Z2327,Z6939,Z2327,Z2327⟩,Z3384⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5067,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1604 96),Z5859,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2484 112),(R (R Z7164 u54 54) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3699⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5254,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1844 u34 34),Z6314,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2959,(R (R Z7777 u54 54) u118 118),Z2959,Z2959⟩,Z4019⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5414,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2119,(R (R Z6680 u54 54) u118 118),Z2119,Z2119⟩,Z3114,Z4439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27595 ok27595)
