import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38335 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3187075) (lf 945838392368316438) (lf 548875)) (node (lf 1417261) (lf 1080976071694614604) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 88520216551438) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16577650871) (lf 9395535884) (lf 16577650871) (lf 16577650871))) (node (node (lf 9961593105864873598986) (lf 878297595049787416) (lf 135247849472036) (lf 9961593105864873598986)) (node (lf 33538661834789) (lf 7896044212248988041232) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 1107967980363235350) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578824383) (lf 9224065669270903930894) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 963857191877664914) (lf 963877533244899358) (lf 1098993765584617510) (lf 963857191877664914)) (node (lf 137451705696443) (lf 6863008536317934354460) (lf 137451705696443) (lf 137451705696443)) (node (lf 6376087639) (lf 7231763262812585050120) (lf 6376087639) (lf 6376087639)) (node (lf 3408159) (lf 882790193923571732) (lf 3408159) (lf 3408159))) (node (node (lf 86441664369572614550798350) (lf 1135002771931029550) (lf 9076870048736472842308) (lf 86441664369572614550798350)) (node (lf 1548449) (lf 8043708244528061857822) (lf 1548449) (lf 1548449)) (node (lf 13429788193594314407980) (lf 1125974681821003784) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359055) (lf 130849266565140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10201727113) (lf 3473791) (lf 84669643391002) (lf 10201727113)) (node (lf 103365905588364) (lf 1144030864524427348) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432081) (lf 1044923633363648520) (lf 14027432081) (lf 14027432081)) (node (lf 135255501242552) (lf 1125976880844259340) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 82208726765350394861289480) (lf 1134990677303123992) (lf 14093533220) (lf 82208726765350394861289480)) (node (lf 31339772796951) (lf 6641539518842936737816) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 108856349081633) (lf 135804116164807) (lf 135804116164807)) (node (lf 3285391) (lf 1098956382188912654) (lf 3285391) (lf 3285391))) (node (node (lf 119307280507017) (lf 837761900606865448) (lf 1098986069003108402) (lf 119307280507017)) (node (lf 12685107373) (lf 9298140883638609985564) (lf 12685107373) (lf 12685107373)) (node (lf 1056857) (lf 1107960283042840584) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 137447141048340) (lf 3326247) (lf 3326247))) (node (node (lf 1319071) (lf 963869287243235380) (lf 1071965570348187718) (lf 1319071)) (node (lf 1459212463857246274) (lf 810742495758942252) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 140203773255855) (lf 134149546344456) (lf 140203773255855) (lf 140203773255855)) (node (lf 3391835) (lf 82465922514966) (lf 3391835) (lf 3391835)))) (node (node (node (lf 24740152582155) (lf 878288798419763216) (lf 108861986488346) (lf 24740152582155)) (node (lf 1071961176731410574) (lf 5829855753602429288464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8929188018558074372242) (lf 78073982926862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139105067163867) (lf 1044912086612508684) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 7674566190327676371080) (lf 878304192388087836) (lf 135247849947172) (lf 7674566190327676371080)) (node (lf 135252682399894) (lf 6862999526919656341528) (lf 135252682399894) (lf 135252682399894)) (node (lf 14564384981) (lf 13288874054) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 8781541969884674048014) (lf 3244303) (lf 3244303))) (node (node (lf 102815008792731) (lf 783720904101576748) (lf 16778215474) (lf 102815008792731)) (node (lf 4228309023) (lf 8043555122140730982430) (lf 4228309023) (lf 4228309023)) (node (lf 1925283) (lf 8559982879317617229832) (lf 1925283) (lf 1925283)) (node (lf 3227955) (lf 130849266090004) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174565) (lf 981884785264377910) (lf 135255500439656) (lf 31338833174565)) (node (lf 40136939708425) (lf 8855392013067104190508) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507124760752) (lf 7231763265011608305676) (lf 132507124760752) (lf 132507124760752)) (node (lf 3309923) (lf 1071939182068547606) (lf 3309923) (lf 3309923)))) (node (node (node (lf 918820095555379338) (lf 954870333050617872) (lf 107756703236132) (lf 918820095555379338)) (node (lf 16174686383) (lf 6862900443329807499280) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 107756703195156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 114852675792889672658419804) (lf 1098956382188765198) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47830836387863) (lf 774708756708950046) (lf 1044942872669356070) (lf 47830836387863)) (node (lf 1515689) (lf 7895918118056491204636) (lf 1515689) (lf 1515689)) (node (lf 138003407855771) (lf 1098993768604794962) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326231) (lf 9003083042754686468110) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 1144008874291871788) (lf 115461874925636) (lf 15944730714125)) (node (lf 516153) (lf 7600878300367170224158) (lf 516153) (lf 516153)) (node (lf 1925227) (lf 9127116808) (lf 1925227) (lf 1925227)) (node (lf 3195205) (lf 14093533204) (lf 3195205) (lf 3195205))) (node (node (lf 1044936280432255112) (lf 112161125400648) (lf 1099005860212736104) (lf 1044936280432255112)) (node (lf 13960323268) (lf 963870381587365942) (lf 13960323268) (lf 13960323268)) (node (lf 16980549845) (lf 1107962482066096140) (lf 16980549845) (lf 16980549845)) (node (lf 3457393) (lf 9224254824853300346902) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1597579) (lf 3309947) (lf 9003056025554968707094) (lf 1597579)) (node (lf 3020201997) (lf 954876381639639118) (lf 3020201997) (lf 3020201997)) (node (lf 5436465225) (lf 725157614459142152) (lf 5436465225) (lf 5436465225)) (node (lf 16577896665) (lf 1098955282677268492) (lf 16577896665) (lf 16577896665))) (node (node (lf 96217938927759) (lf 837759151089598488) (lf 945863679390810148) (lf 96217938927759)) (node (lf 64324987412517) (lf 5829873772398985314328) (lf 64324987412517) (lf 64324987412517)) (node (lf 52232641372183) (lf 891801247240732698) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204511707326) (lf 891790796242845710) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1253401) (lf 1134996726899245086) (lf 1099005860212703270) (lf 1253401)) (node (lf 1548349) (lf 7896044218846057807900) (lf 1548349) (lf 1548349)) (node (lf 6376054863) (lf 9224011622776840503304) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 84669643309076) (lf 3522847) (lf 3522847))) (node (node (lf 105014032031887) (lf 837768497676632116) (lf 127556637229126) (lf 105014032031887)) (node (lf 855787295642878112) (lf 9371927861033094037534) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 69826572574799) (lf 8781532959386884407304) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195219) (lf 1108019656671526932) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1138699) (lf 95668450910254) (lf 1125984577425555482) (lf 1138699)) (node (lf 4228243495) (lf 1080981571400237142) (lf 4228243495) (lf 4228243495)) (node (lf 50033618231379) (lf 76974471151628) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 9002893890470824935436) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 82209907429036952849055752) (lf 878288799225069596) (lf 16375513124) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 8043492068447412797464) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270019068102) (lf 108856349179937) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3350935) (lf 78072573739022) (lf 3350935) (lf 3350935))) (node (node (lf 7969822190145161576584) (lf 918826688061136936) (lf 1044943972181000242) (lf 7969822190145161576584)) (node (lf 12685058205) (lf 756691603649003550) (lf 12685058205) (lf 12685058205)) (node (lf 1777873) (lf 675614714251886600) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 115454224154644) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 1080962877555081268) (lf 9224444002425929318470) (lf 29140078370853)) (node (lf 125358554259650) (lf 7896017206044386557996) (lf 125358554259650) (lf 125358554259650)) (node (lf 1144045712696787118) (lf 1044909887589253128) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3318163) (lf 10066624534) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42334217707533) (lf 774708755769425936) (lf 115459056353306) (lf 42334217707533)) (node (lf 3288719401) (lf 7526956208386795044880) (lf 3288719401) (lf 3288719401)) (node (lf 48933972369477) (lf 891790796242821134) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204578660539) (lf 1107962482066817036) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10403111059) (lf 927831143905607708) (lf 1126034055449444388) (lf 10403111059)) (node (lf 3825655833) (lf 954846689523990552) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 108862456561734) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 115458251046926) (lf 3408145) (lf 3408145))) (node (node (lf 102814874558603) (lf 837764099630121004) (lf 1108000964973576242) (lf 102814874558603)) (node (lf 8523341855) (lf 6862972508620426952734) (lf 8523341855) (lf 8523341855)) (node (lf 1089999767986520226) (lf 891787497707962376) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3424565) (lf 13153894420) (lf 3424565) (lf 3424565))) (node (node (lf 57727112241161) (lf 1144014371850010678) (lf 16509747308) (lf 57727112241161)) (node (lf 57729259986953) (lf 9297996778346138517550) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846332147) (lf 9076437672385918910476) (lf 16846332147) (lf 16846332147)) (node (lf 3342697) (lf 10066739222) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1171471) (lf 1080953530431176720) (lf 127550328455204) (lf 1171471)) (node (lf 11879653521) (lf 7895918111459421437968) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 115459526115348) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980590836) (lf 675618011847245838) (lf 16980590836) (lf 16980590836))) (node (node (lf 1252047977422454807) (lf 878297595452440606) (lf 13288128550) (lf 1252047977422454807)) (node (lf 4094124059) (lf 9371657643955939688476) (lf 4094124059) (lf 4094124059)) (node (lf 16779010202) (lf 630578717038575624) (lf 16779010202) (lf 16779010202)) (node (lf 3473689) (lf 82465788182548) (lf 3473689) (lf 3473689))) (node (node (lf 85837127663781805736280076) (lf 95668450951214) (lf 134153572876356) (lf 85837127663781805736280076)) (node (lf 499745) (lf 7600896314765679738910) (lf 499745) (lf 499745)) (node (lf 8255299691) (lf 1071931485487153160) (lf 8255299691) (lf 8255299691)) (node (lf 3162439) (lf 16375513108) (lf 3162439) (lf 3162439))) (node (node (lf 3959791627) (lf 116561319460936) (lf 9224471042715391262824) (lf 3959791627)) (node (lf 114362968211596) (lf 1080966172667084858) (lf 114362968211596) (lf 114362968211596)) (node (lf 139104664461525) (lf 7748308127873434304524) (lf 139104664461525) (lf 139104664461525)) (node (lf 3178869) (lf 891795196839772182) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1122313) (lf 3441021) (lf 9076870023447705403414) (lf 1122313)) (node (lf 59927477723173) (lf 1080977171206242382) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436448785) (lf 74775448141832) (lf 5436448785) (lf 5436448785)) (node (lf 16577667257) (lf 1044912086343532556) (lf 16577667257) (lf 16577667257))) (node (node (lf 783713206245908618) (lf 918823944382414872) (lf 13288128548) (lf 783713206245908618)) (node (lf 12617973941) (lf 702645109585575960) (lf 12617973941) (lf 12617973941)) (node (lf 103367511432038939215151126) (lf 108856349065249) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056881) (lf 1071934784022020110) (lf 1056881) (lf 1056881))) (node (node (lf 31337759301641) (lf 774711499381112872) (lf 1108019656671526950) (lf 31337759301641)) (node (lf 8389107771) (lf 9371783744745506291740) (lf 8389107771) (lf 8389107771)) (node (lf 6375989279) (lf 74769340989448) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 107756703219732) (lf 3260709) (lf 3260709))) (node (node (lf 855771900802187414) (lf 918833290969448500) (lf 135253218738246) (lf 855771900802187414)) (node (lf 680003) (lf 7822230227550390878248) (lf 680003) (lf 680003)) (node (lf 69826438094895) (lf 8560181037701221892104) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 693636809342795798) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1812062219) (lf 138549404860483) (lf 84669643505690) (lf 1812062219)) (node (lf 61026049777679) (lf 1144031966183538774) (lf 61026049777679) (lf 61026049777679)) (node (lf 120410953392339) (lf 891789696731193356) (lf 120410953392339) (lf 120410953392339)) (node (lf 13946306041455445884986) (lf 8781541968785162420236) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 97316511015049) (lf 774704902311346204) (lf 1071972167417741348) (lf 97316511015049)) (node (lf 93696104730989123407855638) (lf 7822176175558769311768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108003719927611542) (lf 1056818) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178761) (lf 107761669537806) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 954870334661230632) (lf 1107994367903711282) (lf 50029859676187)) (node (lf 16980091037) (lf 6420241643651337650206) (lf 16980091037) (lf 16980091037)) (node (lf 876611) (lf 8559964864919107715080) (lf 876611) (lf 876611)) (node (lf 3260715) (lf 135247849373716) (lf 3260715) (lf 3260715))) (node (node (lf 160532187676709) (lf 1144013272338382900) (lf 14093746258) (lf 160532187676709)) (node (lf 1468220762355195970) (lf 9371756731943835041836) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 111225898279995991730552880) (lf 9224416946743304585224) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3473761) (lf 1071939182068531222) (lf 3473761) (lf 3473761)))) (node (node (node (lf 86321394720907) (lf 819744752043212816) (lf 134150754304026) (lf 86321394720907)) (node (lf 3288702993) (lf 6420169578360718196752) (lf 3288702993) (lf 3288702993)) (node (lf 51132995624981) (lf 1044923633766301710) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372081034554964132026) (lf 9224443970540092112908) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 29139004497941) (lf 963859940924637212) (lf 115454224252966) (lf 29139004497941)) (node (lf 12416639157) (lf 6420178592157042720796) (lf 12416639157) (lf 12416639157)) (node (lf 67626206978075) (lf 14093918290) (lf 67626206978075) (lf 67626206978075)) (node (lf 3522833) (lf 134149948997646) (lf 3522833) (lf 3522833))) (node (node (lf 120409073901723) (lf 918841537910636588) (lf 1108016358136594482) (lf 120409073901723)) (node (lf 17114325179) (lf 8043564129339985739806) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 74774038741000) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1098986069003108372) (lf 3375425) (lf 3375425))) (node (node (lf 89464347826477860678582280) (lf 954865386523361338) (lf 137454926381166) (lf 89464347826477860678582280)) (node (lf 99135754527527676485877768) (lf 7822239241346715402292) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846315731) (lf 76968364245004) (lf 16846315731) (lf 16846315731)) (node (lf 3244399) (lf 1098960780235522070) (lf 3244399) (lf 3244399)))) (node (node (node (lf 43433863553039) (lf 878287699444989976) (lf 135247849373732) (lf 43433863553039)) (node (lf 32439284441139) (lf 6420241635954756255760) (lf 32439284441139) (lf 32439284441139)) (node (lf 134154915848402) (lf 882787994900373526) (lf 134154915848402) (lf 134154915848402)) (node (lf 2089087) (lf 7305586271203111387150) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301523) (lf 837759151492251678) (lf 1107994367903711270) (lf 87421443301523)) (node (lf 3959840795) (lf 6862963500321660567580) (lf 3959840795) (lf 3959840795)) (node (lf 8389369947) (lf 8559919828922833928200) (lf 8389369947) (lf 8389369947)) (node (lf 3293467) (lf 891795194289242132) (lf 3293467) (lf 3293467))) (node (node (lf 103364831715482) (lf 954858789453594670) (lf 9002956971651933814852) (lf 103364831715482)) (node (lf 401441) (lf 8855274911780210950174) (lf 401441) (lf 401441)) (node (lf 16779165931) (lf 891787497708077064) (lf 16779165931) (lf 16779165931)) (node (lf 3342663) (lf 115455969345556) (lf 3342663) (lf 3342663))) (node (node (lf 7181131823) (lf 138549404860488) (lf 9076897093423981297774) (lf 7181131823)) (node (lf 100949364644900102929432590) (lf 8855419042361449857082) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826975031351) (lf 693631311784656908) (lf 69826975031351) (lf 69826975031351)) (node (lf 3342709) (lf 115458787917846) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 40134926082057) (lf 3359103) (lf 9224480004834669281302) (lf 40134926082057)) (node (lf 12617908397) (lf 963886879429279828) (lf 12617908397) (lf 12617908397)) (node (lf 14027448525) (lf 10805641224) (lf 14027448525) (lf 14027448525)) (node (lf 15638143161) (lf 9395650572) (lf 15638143161) (lf 15638143161))) (node (node (lf 927837191354310794) (lf 963859940656201752) (lf 1071965570347876388) (lf 927837191354310794)) (node (lf 16376103093) (lf 8043483061248158040088) (lf 16376103093) (lf 16376103093)) (node (lf 119311441748119) (lf 115459526115364) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 9529769998) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210772) (lf 810740296400142376) (lf 13153894450) (lf 84628054252200188107210772)) (node (lf 4094009373) (lf 9298077833243826683932) (lf 4094009373) (lf 4094009373)) (node (lf 1056863) (lf 9126969352) (lf 1056863) (lf 1056863)) (node (lf 3211559) (lf 127550328438804) (lf 3211559) (lf 3211559))) (node (node (lf 270367) (lf 927840484519862324) (lf 8781695123058330501190) (lf 270367)) (node (lf 1613893) (lf 1144006672785145896) (lf 1613893) (lf 1613893)) (node (lf 132507192090799) (lf 115457848393736) (lf 132507192090799) (lf 132507192090799)) (node (lf 3359063) (lf 693636813235109910) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10403029131) (lf 878285499884830736) (lf 8560172040397571784730) (lf 10403029131)) (node (lf 104465417232526) (lf 1135039055815114819) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410953375891) (lf 675618011645919246) (lf 120410953375891) (lf 120410953375891)) (node (lf 140204713140459) (lf 134149814779916) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 114908697043081) (lf 810737553593761820) (lf 1099005860212703268) (lf 114908697043081)) (node (lf 135252682408119) (lf 7600833261072361553944) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401625) (lf 13154656324) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 9224254820455253835790) (lf 3178765) (lf 3178765))) (node (node (lf 10404224882845128286218) (lf 1080956277062393896) (lf 884786) (lf 10404224882845128286218)) (node (lf 4228341807) (lf 7527046288075924013086) (lf 4228341807) (lf 4228341807)) (node (lf 1876163) (lf 9224047651573859532808) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 409620) (lf 3359023) (lf 3359023))) (node (node (lf 161631833489447) (lf 927841589735833654) (lf 137453047332946) (lf 161631833489447)) (node (lf 14362927298) (lf 918828887084433452) (lf 14362927298) (lf 14362927298)) (node (lf 132507191877809) (lf 9224470989938833129480) (lf 132507191877809) (lf 132507191877809)) (node (lf 3162467) (lf 891795194289373206) (lf 3162467) (lf 3162467)))) (node (node (node (lf 112710479126669) (lf 918823943845543952) (lf 945840591391571994) (lf 112710479126669)) (node (lf 7583703057) (lf 6198817656675055681552) (lf 7583703057) (lf 7583703057)) (node (lf 48933972254741) (lf 1098966829294845966) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727732084845) (lf 78068681179150) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1243039680132481045) (lf 1134996726765027356) (lf 134148203626534) (lf 1243039680132481045)) (node (lf 12416622761) (lf 711654507863588892) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694811) (lf 15973228654) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326229) (lf 8781695092272004923406) (lf 3326229) (lf 3326229))) (node (node (lf 8043618172539944263818) (lf 963864889196724268) (lf 891820485607211076) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 7896017198347805163550) (lf 12819226783) (lf 12819226783)) (node (lf 197919140020264) (lf 1125974681820889096) (lf 197919140020264) (lf 197919140020264)) (node (lf 3506497) (lf 1071965570347876372) (lf 3506497) (lf 3506497))) (node (node (lf 101166882300040) (lf 1080966176089964602) (lf 9003056058540317540434) (lf 101166882300040)) (node (lf 59929625468997) (lf 9297996781644673400884) (lf 59929625468997) (lf 59929625468997)) (node (lf 1675407238955171892) (lf 9395404812) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3342703) (lf 7748515298953851863062) (lf 3342703) (lf 3342703)))) (node (node (node (lf 43433863667727) (lf 878294296514854936) (lf 115454224252964) (lf 43433863667727)) (node (lf 168229171806259) (lf 8043555114444149587984) (lf 168229171806259) (lf 168229171806259)) (node (lf 48934106587159) (lf 88520753250326) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138711704186097745982) (lf 693632410356760590) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 118209782161559) (lf 918823944785068062) (lf 15972810790) (lf 118209782161559)) (node (lf 94905178124558541550665754) (lf 7527055294175667142684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241820701) (lf 5534662808028219293704) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 82470620020756) (lf 3473693) (lf 3473693))) (node (node (lf 17044242358287) (lf 981891932828155950) (lf 1098986069003436100) (lf 17044242358287)) (node (lf 1564849) (lf 963857187447832606) (lf 1564849) (lf 1564849)) (node (lf 68727060930637) (lf 74774038855688) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539273) (lf 1126015363751493652) (lf 3539273) (lf 3539273))) (node (node (lf 1342130966965370924) (lf 954875282128011340) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 131405532684431) (lf 1135019264605519944) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684415537855774774) (lf 9224065668171392303116) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 3277175) (lf 134150485868566) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 17314627594) (lf 3219847) (lf 9002956946363166375958) (lf 17314627594)) (node (lf 3288703013) (lf 1135019267223158860) (lf 3288703013) (lf 3288703013)) (node (lf 130855776862350) (lf 10805583892) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204310192311) (lf 1044912086343516172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87420906365067) (lf 810737553325326360) (lf 137447141163044) (lf 87420906365067)) (node (lf 33538661834773) (lf 8043618164838932889616) (lf 33538661834773) (lf 33538661834773)) (node (lf 47834326425623) (lf 1125988427595989014) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310388927) (lf 78067876003854) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 963870386017198226) (lf 981874339568369694) (lf 1108000964973576230) (lf 963870386017198226)) (node (lf 1126004373065261210) (lf 8043600157037493141532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087631) (lf 78074452492296) (lf 6376087631) (lf 6376087631)) (node (lf 3440927) (lf 10334978068) (lf 3440927) (lf 3440927))) (node (node (lf 86441664369572614550765582) (lf 1135014320159031342) (lf 9224444001326417690692) (lf 86441664369572614550765582)) (node (lf 1515697) (lf 8043744273325080887326) (lf 1515697) (lf 1515697)) (node (lf 13429734148749316948012) (lf 107761266884616) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3440975) (lf 134148204101652) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11275468937) (lf 3506559) (lf 1071941381091786778) (lf 11275468937)) (node (lf 1433647) (lf 981902377450422358) (lf 1433647) (lf 1433647)) (node (lf 16174948497) (lf 1125988426656464904) (lf 16174948497) (lf 16174948497)) (node (lf 134155989614776) (lf 107761535320076) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 82209907356971112272592904) (lf 1144003925751349272) (lf 15570108452) (lf 82209907356971112272592904)) (node (lf 34638307680295) (lf 6862900447727854010392) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211661586583) (lf 115459526115366) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 9529868302) (lf 3293443) (lf 3293443))) (node (node (lf 828750302635278472) (lf 92369916067880) (lf 1126007667169984562) (lf 828750302635278472)) (node (lf 12685107357) (lf 9371927859933582409756) (lf 12685107357) (lf 12685107357)) (node (lf 729121) (lf 1125974681820758024) (lf 729121) (lf 729121)) (node (lf 3375401) (lf 3355754516) (lf 3375401) (lf 3375401))) (node (node (lf 1319069) (lf 963869282075697204) (lf 1126008766681940038) (lf 1319069)) (node (lf 1026937276964839618) (lf 7527082324569524437036) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1144046262788374734) (lf 135249057988616) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3440987) (lf 82466727821334) (lf 3440987) (lf 3440987)))) (node (node (node (lf 24740957888523) (lf 756694357259911184) (lf 7748524308352129875994) (lf 24740957888523)) (node (lf 130854635823246) (lf 6346364587667236257808) (lf 130854635823246) (lf 130854635823246)) (node (lf 8929206032956583854226) (lf 88520215904270) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139105067032763) (lf 9003056020057410568204) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 7674638256168252850316) (lf 89620667236380) (lf 137447141638180) (lf 7674638256168252850316)) (node (lf 1515577) (lf 7600878297068635340824) (lf 1515577) (lf 1515577)) (node (lf 1777879) (lf 13288611910) (lf 1777879) (lf 1777879)) (node (lf 3260687) (lf 9002902898769591320590) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 810742501865848876) (lf 115455969345586) (lf 120407194837147)) (node (lf 8523341879) (lf 8855211861385427648542) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 74769341120520) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 134148203626516) (lf 3277107) (lf 3277107))) (node (node (lf 22542605918217) (lf 981891933365026870) (lf 137454523727976) (lf 22542605918217)) (node (lf 57729796874311) (lf 8855419034664868462636) (lf 57729796874311) (lf 57729796874311)) (node (lf 1085498367650955440) (lf 78074720927756) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3342691) (lf 1107967979624382486) (lf 3342691) (lf 3342691)))) (node (node (node (lf 918828891648401546) (lf 963859940119330832) (lf 108856349081636) (lf 918828891648401546)) (node (lf 11879686313) (lf 711647910793822224) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 107760797122580) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658288700) (lf 1107963581577723918) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47832447000599) (lf 878296495940796446) (lf 1071964470836232230) (lf 47832447000599)) (node (lf 1515673) (lf 8043492070646436053020) (lf 1515673) (lf 1515673)) (node (lf 16779010258) (lf 1108000967859552338) (lf 16779010258) (lf 16779010258)) (node (lf 3375385) (lf 9076870019049658892302) (lf 3375385) (lf 3375385))) (node (node (lf 51129237020685) (lf 810743601377476654) (lf 127556503011396) (lf 51129237020685)) (node (lf 516129) (lf 8043600158137004769310) (lf 516129) (lf 516129)) (node (lf 7449976939) (lf 945830694041731080) (lf 7449976939) (lf 7449976939)) (node (lf 3260741) (lf 15570108436) (lf 3260741) (lf 3260741))) (node (node (lf 3959808045) (lf 112163272884296) (lf 1108013059601694824) (lf 3959808045)) (node (lf 114362968211596) (lf 7896134305132256542774) (lf 114362968211596) (lf 114362968211596)) (node (lf 16980549813) (lf 1125976880844013580) (lf 16980549813) (lf 16980549813)) (node (lf 3482023) (lf 108861718052886) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335443) (lf 3375485) (lf 9076843001849941131286) (lf 1335443)) (node (lf 7315234853) (lf 963883580894396494) (lf 7315234853) (lf 7315234853)) (node (lf 7583965263) (lf 74775447896072) (lf 7583965263) (lf 7583965263)) (node (lf 16577896633) (lf 1125976880844144652) (lf 16577896633) (lf 16577896633))) (node (node (lf 113810124972175) (lf 878304192119652376) (lf 1044942872669356068) (lf 113810124972175)) (node (lf 64324987412501) (lf 6346382606463792283672) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 10805788698) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204243271870) (lf 9529753614) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 13745439023113) (lf 1134993975838007326) (lf 130849266565158) (lf 13745439023113)) (node (lf 4094124085) (lf 8043618171436002656284) (lf 4094124085) (lf 4094124085)) (node (lf 8523604055) (lf 675614712372822024) (lf 8523604055) (lf 8523604055)) (node (lf 3178789) (lf 1071941381091704852) (lf 3178789) (lf 3178789))) (node (node (lf 105014031999119) (lf 98966985834548) (lf 13288439878) (lf 105014031999119)) (node (lf 1597507) (lf 6641602578033813061672) (lf 1597507) (lf 1597507)) (node (lf 69826572574767) (lf 9002893888271801679880) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277139) (lf 1126034055449444372) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1006739467) (lf 100066497421366) (lf 882790193923768346) (lf 1006739467)) (node (lf 3154436111) (lf 1135024764781297750) (lf 3154436111) (lf 3154436111)) (node (lf 1522263958689046594) (lf 725164211797442572) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 68727731871803) (lf 9224254819355742208012) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 79724190736521) (lf 756694358065217564) (lf 16509747236) (lf 79724190736521)) (node (lf 65424633258007) (lf 6346436649659320827928) (lf 65424633258007) (lf 65424633258007)) (node (lf 972895731106496662) (lf 108862456250418) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3482023) (lf 1071934784022134798) (lf 3482023) (lf 3482023))) (node (node (lf 972878685320454280) (lf 918841537642201128) (lf 108858899480626) (lf 972878685320454280)) (node (lf 16980091061) (lf 7600815249972386922526) (lf 16980091061) (lf 16980091061)) (node (lf 1777825) (lf 7231799291609604079624) (lf 1777825) (lf 1777825)) (node (lf 3162411) (lf 127550328455188) (lf 3162411) (lf 3162411))) (node (node (lf 1315079681447624741) (lf 1080962874132160564) (lf 9076897071433748742214) (lf 1315079681447624741)) (node (lf 1630279) (lf 8043591158634331406380) (lf 1630279) (lf 1630279)) (node (lf 1974385) (lf 8781695088973470040072) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 945838390623109142) (lf 3375457) (lf 3375457)))) (node (node (node (lf 42334217805837) (lf 783715955024183312) (lf 127553684439066) (lf 42334217805837)) (node (lf 3288719377) (lf 7895891089861657165840) (lf 3288719377) (lf 3288719377)) (node (lf 64327403610195) (lf 9529729038) (lf 64327403610195) (lf 64327403610195)) (node (lf 9372081034555501134042) (lf 1125976880844734476) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14161207443) (lf 927827290380328988) (lf 107756703334438) (lf 14161207443)) (node (lf 3825639465) (lf 7896134288639582126104) (lf 3825639465) (lf 3825639465)) (node (lf 1777817) (lf 1098987171535028294) (lf 1777817) (lf 1777817)) (node (lf 3440913) (lf 127552879132686) (lf 3440913) (lf 3440913))) (node (node (lf 120407060603019) (lf 94568939323436) (lf 127550597431346) (lf 120407060603019)) (node (lf 12819325111) (lf 783713201413275678) (lf 12819325111) (lf 12819325111)) (node (lf 16443580645) (lf 9127100424) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 945863679390810132) (lf 3359031) (lf 3359031))) (node (node (lf 26940786647049) (lf 102265520717882) (lf 16778215532) (lf 26940786647049)) (node (lf 57729259970569) (lf 9371783754641110941742) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443662547) (lf 9224011624975863758860) (lf 16443662547) (lf 16443662547)) (node (lf 3178861) (lf 945838390623223830) (lf 3178861) (lf 3178861)))) (node (node (node (lf 17043571204107) (lf 1134996725959720976) (lf 7248068644) (lf 17043571204107)) (node (lf 16174686377) (lf 8043492064049366286352) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 115457378631700) (lf 134704738771141) (lf 134704738771141)) (node (lf 139105000128700) (lf 675618011981463566) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1252047979033067543) (lf 810737553727979550) (lf 945864778902454310) (lf 1252047979033067543)) (node (lf 8254890043) (lf 6641584557038233780252) (lf 8254890043) (lf 8254890043)) (node (lf 137453652033690) (lf 630578717172793352) (lf 137453652033690) (lf 137453652033690)) (node (lf 3490073) (lf 82465922400276) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736230924) (lf 918829992434565166) (lf 135253084520516) (lf 85837127663781805736230924)) (node (lf 466993) (lf 7822257243650597011486) (lf 466993) (lf 466993)) (node (lf 909419) (lf 1107960283042988040) (lf 909419) (lf 909419)) (node (lf 3211591) (lf 16509747220) (lf 3211591) (lf 3211591))) (node (node (lf 7181131821) (lf 117658683621448) (lf 1108019656671527020) (lf 7181131821)) (node (lf 1695823) (lf 1144016568389795898) (lf 1695823) (lf 1695823)) (node (lf 139104664330421) (lf 675616917167456268) (lf 139104664330421) (lf 139104664330421)) (node (lf 3228021) (lf 9002902903167637831702) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 22541666230281) (lf 3473789) (lf 9224443976037650251798) (lf 22541666230281)) (node (lf 59926403915789) (lf 1135020366734786638) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965257) (lf 891801246032773128) (lf 7583965257) (lf 7583965257)) (node (lf 16443580633) (lf 76973062012940) (lf 16443580633) (lf 16443580633))) (node (node (lf 927828394321764490) (lf 927831143637172248) (lf 945864778902454308) (lf 927828394321764490)) (node (lf 134153036562613) (lf 7526974227183351070744) (lf 134153036562613) (lf 134153036562613)) (node (lf 103367511432038939215052822) (lf 108862456250404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3162371) (lf 78068681326606) (lf 3162371) (lf 3162371))) (node (node (lf 48929945346057) (lf 783718705078321192) (lf 1126034055449444390) (lf 48929945346057)) (node (lf 4094074925) (lf 954848888547246108) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 74770146295816) (lf 8523603999) (lf 8523603999)) (node (lf 3309861) (lf 108856349065236) (lf 3309861) (lf 3309861))) (node (node (lf 855771900802187406) (lf 918833285130903604) (lf 137452242026566) (lf 855771900802187406)) (node (lf 1614019) (lf 8043618178033072422952) (lf 1614019) (lf 1614019)) (node (lf 13503521126143666798638) (lf 891787500258377736) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3391829) (lf 7305604289999667413014) (lf 3391829) (lf 3391829)))) (node (node (node (lf 122891) (lf 139648916504643) (lf 1098962979258777626) (lf 122891)) (node (lf 91277957943850287122137102) (lf 1135026961187029059) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133605092925651) (lf 10805673996) (lf 133605092925651) (lf 133605092925651)) (node (lf 13946297033705294348346) (lf 115458116829196) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 114908697059465) (lf 783715955829489692) (lf 1098993765584617508) (lf 114908697059465)) (node (lf 135802102669463) (lf 6641602569237720039448) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 135247849472033) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 8560172033800502018062) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442059) (lf 963862690173468712) (lf 1126008766681628722) (lf 50029725442059)) (node (lf 9298010295745849426076) (lf 6641602572536254922782) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 23757406274) (lf 675614718144200712) (lf 23757406274) (lf 23757406274)) (node (lf 3309867) (lf 137447141064724) (lf 3309867) (lf 3309867))) (node (node (lf 1315079681447624741) (lf 837769597188259894) (lf 130855977467986) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 837764093523214380) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 111225898279994892218925104) (lf 1125974681821478920) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3490145) (lf 1098960780235407382) (lf 3490145) (lf 3490145)))) (node (node (node (lf 95117487743115) (lf 837759150552727568) (lf 135250265948186) (lf 95117487743115)) (node (lf 7583703085) (lf 6862891436130552741904) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 1071934784021995534) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298289549712696230074) (lf 9224470992137856385036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46731190542357) (lf 963856087936163868) (lf 127550328553510) (lf 46731190542357)) (node (lf 12416639145) (lf 6641539521041959993372) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195859) (lf 15570108449) (lf 67626341195859) (lf 67626341195859)) (node (lf 3178773) (lf 135249460641806) (lf 3178773) (lf 3178773))) (node (node (lf 6862900449933387776138) (lf 927836092177694764) (lf 1108019656671526962) (lf 6862900449933387776138)) (node (lf 12819292335) (lf 6862999530218191224862) (lf 12819292335) (lf 12819292335)) (node (lf 62129453998121) (lf 1071931485487136776) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408193) (lf 1126007667169984532) (lf 3408193) (lf 3408193))) (node (node (lf 89464347826477860678565896) (lf 963872585778118714) (lf 135256305746036) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 8043600170231632674868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007157) (lf 76969169551372) (lf 2007157) (lf 2007157)) (node (lf 3260783) (lf 1107967979624480790) (lf 3260783) (lf 3260783)))) (node (node (node (lf 25840603750411) (lf 734173610880778264) (lf 107756703334436) (lf 25840603750411)) (node (lf 1378133375436881971) (lf 6641602564839673528336) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134154915848388) (lf 891795194289332246) (lf 134154915848388) (lf 134154915848388)) (node (lf 69827243729007) (lf 82472901722126) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 100615582834835) (lf 837756396606275614) (lf 1126008766681628710) (lf 100615582834835)) (node (lf 8254873651) (lf 7527046286976412385308) (lf 8254873651) (lf 8254873651)) (node (lf 6241869853) (lf 630578721870413832) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 10066509844) (lf 3375389) (lf 3375389))) (node (node (lf 846764701413228684) (lf 963865988708352046) (lf 1044942872938086468) (lf 846764701413228684)) (node (lf 96718788214909369626001440) (lf 9297996769550045495326) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 68726792478797) (lf 9127215112) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424585) (lf 1071972167417741332) (lf 3424585) (lf 3424585))) (node (node (lf 7181033483) (lf 138546787188803) (lf 9224471046013926146158) (lf 7181033483)) (node (lf 131405666967751) (lf 9298140900131284402234) (lf 131405666967751) (lf 131405666967751)) (node (lf 205617131085910) (lf 84671790792716) (lf 205617131085910) (lf 205617131085910)) (node (lf 3162487) (lf 127553416003606) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1188989886728962057) (lf 3383707) (lf 891797393312612378) (lf 1188989886728962057)) (node (lf 11812577420) (lf 1080980469741125716) (lf 11812577420) (lf 11812577420)) (node (lf 16174948559) (lf 9127862280) (lf 16174948559) (lf 16174948559)) (node (lf 135256306680024) (lf 76973062111244) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1187857) (lf 981874339165716504) (lf 1098987168514752548) (lf 1187857)) (node (lf 134153036562613) (lf 6198817661073102192664) (lf 134153036562613) (lf 134153036562613)) (node (lf 135804250415303) (lf 7248052257) (lf 135804250415303) (lf 135804250415303)) (node (lf 3227907) (lf 1044913185855160334) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252200188107210760) (lf 878300894658461736) (lf 1044942872669356082) (lf 84628054252200188107210760)) (node (lf 8389107757) (lf 8043735265026314502172) (lf 8389107757) (lf 8389107757)) (node (lf 778273) (lf 1044909887320129544) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 7248052244) (lf 3227943) (lf 3227943))) (node (node (lf 270365) (lf 954862087988478004) (lf 9003056051943247773766) (lf 270365)) (node (lf 46734412161093) (lf 7527055302971760164908) (lf 46734412161093) (lf 46734412161093)) (node (lf 140203907735759) (lf 127552476479496) (lf 140203907735759) (lf 140203907735759)) (node (lf 3424599) (lf 8781343815899115896854) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10403045515) (lf 734172510832263184) (lf 9002893898167406329882) (lf 10403045515)) (node (lf 130854635831471) (lf 1144046257687216240) (lf 130854635831471) (lf 130854635831471)) (node (lf 133605361344659) (lf 693632416597884942) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204713140443) (lf 135249326424076) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 114910844559501) (lf 819744752848519196) (lf 1108013059601661988) (lf 114910844559501)) (node (lf 1107989974287310998) (lf 7822194189957278826520) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973385289) (lf 945863679390810145) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 108861181181966) (lf 3293453) (lf 3293453))) (node (node (lf 10404369013426501148682) (lf 1134999476013858856) (lf 15972810802) (lf 10404369013426501148682)) (node (lf 4228341791) (lf 7600833264370896437278) (lf 4228341791) (lf 4228341791)) (node (lf 1876131) (lf 7231817306008113594376) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 115454224252948) (lf 3457327) (lf 3457327))) (node (node (lf 161631833538599) (lf 954863187500105782) (lf 15570141288) (lf 161631833538599)) (node (lf 44535120453701) (lf 981879282807144492) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789224625) (lf 639588115316588556) (lf 132506789224625) (lf 132506789224625)) (node (lf 3195235) (lf 10066640918) (lf 3195235) (lf 3195235)))) (node (node (node (lf 112711552868493) (lf 918841536031588368) (lf 9003056027753991962650) (lf 112711552868493)) (node (lf 11879702701) (lf 6346391609265000529936) (lf 11879702701) (lf 11879702701)) (node (lf 64327672045589) (lf 1098956383061966862) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727732019261) (lf 891790796242714638) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1243039680132513813) (lf 1134992876326379548) (lf 135247849472038) (lf 1243039680132513813)) (node (lf 12416622745) (lf 7526983236581629083676) (lf 12416622745) (lf 12416622745)) (node (lf 12765696389844770185298) (lf 16375881844) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3211543) (lf 9224416950041839468558) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 981879287706239020) (lf 8781541999571487998020) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 8043591150937750011934) (lf 17114325167) (lf 17114325167)) (node (lf 16175145189) (lf 74770146443272) (lf 16175145189) (lf 16175145189)) (node (lf 3522881) (lf 1098987168514752532) (lf 3522881) (lf 3522881))) (node (node (lf 127555698294953) (lf 1080966172667043898) (lf 1098993765584830546) (lf 127555698294953)) (node (lf 59928551661581) (lf 954862082686779444) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980549875) (lf 76973061865484) (lf 16980549875) (lf 16980549875)) (node (lf 3375473) (lf 8560172038198548529174) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9961448981879765196810) (lf 774708756306296856) (lf 127550328553508) (lf 9961448981879765196810)) (node (lf 1482805) (lf 8855211853688846254096) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1071945232067444758) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457138711701987074490430) (lf 693632410490978318) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 100615985488019) (lf 927831144039825438) (lf 16375513126) (lf 100615985488019)) (node (lf 138001394393243) (lf 7600842270470639566876) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 639585916293333000) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 1071939182068416532) (lf 3490077) (lf 3490077))) (node (node (lf 34636696870935) (lf 1080959579020197934) (lf 1107993268392394820) (lf 34636696870935)) (node (lf 1564833) (lf 981871586225750046) (lf 1564833) (lf 1564833)) (node (lf 68727060930605) (lf 1071931485487251464) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440973) (lf 127550597431316) (lf 3440973) (lf 3440973))) (node (node (lf 1342130966160048138) (lf 954875284275494988) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 130855844044998) (lf 1080977167783411784) (lf 130855844044998) (lf 130855844044998)) (node (lf 16577880279) (lf 76969169682444) (lf 16577880279) (lf 16577880279)) (node (lf 3309943) (lf 135249997512726) (lf 3309943) (lf 3309943)))))) (node (node (node (node (node (lf 1204363) (lf 3244411) (lf 9076743922658138800150) (lf 1204363)) (node (lf 3288702989) (lf 1135019264605519939) (lf 3288702989) (lf 3288702989)) (node (lf 1712209) (lf 137449759055994) (lf 1712209) (lf 1712209)) (node (lf 1144050111280234678) (lf 76973061996556) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 96216999387275) (lf 810731500307120152) (lf 891820483057057828) (lf 96216999387275)) (node (lf 64325524299827) (lf 927820693310603280) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426781003799) (lf 84664811528218) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204511772910) (lf 78068681310222) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 963870386419859607) (lf 981891931754414110) (lf 127550597431334) (lf 963870386419859607)) (node (lf 137451571470490) (lf 837755297430192156) (lf 137451571470490) (lf 137451571470490)) (node (lf 8523604059) (lf 8559928836122088685576) (lf 8523604059) (lf 8523604059)) (node (lf 3473695) (lf 945840589646282772) (lf 3473695) (lf 3473695))) (node (node (lf 87421577519247) (lf 1144009973803499566) (lf 9076897070334237114436) (lf 87421577519247)) (node (lf 1515681) (lf 8855419026968287068190) (lf 1515681) (lf 1515681)) (node (lf 13429788191944845393964) (lf 8560172030501967134728) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3457359) (lf 1099009158747635732) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11275534473) (lf 3539327) (lf 10335076378) (lf 11275534473)) (node (lf 3288719399) (lf 981902379597906006) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360118928) (lf 639588115115261964) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056315) (lf 882782500026875916) (lf 2056315) (lf 2056315))) (node (node (lf 82209907429036952849072140) (lf 734173611149213724) (lf 884772) (lf 82209907429036952849072140)) (node (lf 34638307680279) (lf 7600770210677578252312) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804116164759) (lf 127550328455201) (lf 135804116164759) (lf 135804116164759)) (node (lf 3318163) (lf 945833992576712718) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134344) (lf 107213658587176) (lf 13288128562) (lf 972865490711134344)) (node (lf 16980091067) (lf 6420223629252828135454) (lf 16980091067) (lf 16980091067)) (node (lf 663585) (lf 675614713312362504) (lf 663585) (lf 663585)) (node (lf 3424553) (lf 107756703236116) (lf 3424553) (lf 3424553))) (node (node (lf 1319065) (lf 963877534721294388) (lf 9003083073541012045894) (lf 1319065)) (node (lf 116561924366530) (lf 7600869300864496861228) (lf 116561924366530) (lf 116561924366530)) (node (lf 1144046262788374702) (lf 137448081276936) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3490139) (lf 882787994900398102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 24740957921293) (lf 756683906732064784) (lf 8560181047596826542106) (lf 24740957921293)) (node (lf 1450033) (lf 6420151563962208682000) (lf 1450033) (lf 1450033)) (node (lf 8929206034056095482002) (lf 78073983025166) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204578791643) (lf 1071933684510982156) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 7674638256168252850312) (lf 85766739353628) (lf 1099009158747635748) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 7896026202248525037592) (lf 3825655861) (lf 3825655861)) (node (lf 14564384921) (lf 1044943976006484038) (lf 14564384921) (lf 14564384921)) (node (lf 3293455) (lf 9076689875064563744782) (lf 3293455) (lf 3293455))) (node (node (lf 102814874558611) (lf 878300894926897196) (lf 1071972167417741362) (lf 102814874558611)) (node (lf 4228243487) (lf 9297933719155262193694) (lf 4228243487) (lf 4228243487)) (node (lf 1990819) (lf 74770146426888) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 135247849472020) (lf 3309875) (lf 3309875))) (node (node (lf 57727112241189) (lf 1080963977066709046) (lf 15972810860) (lf 57727112241189)) (node (lf 44535120453641) (lf 7896044228741662457902) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506722107568) (lf 639588120148426764) (lf 132506722107568) (lf 132506722107568)) (node (lf 3178857) (lf 1125982378402299926) (lf 3178857) (lf 3178857)))) (node (node (node (lf 918828892453707914) (lf 963877532305375248) (lf 311332) (lf 918828892453707914)) (node (lf 11879686289) (lf 7526983229984559317008) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 270356) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672121417788) (lf 1125977980355641358) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 1098986069003108390) (lf 47832447049751)) (node (lf 1531963) (lf 8855148809891132719132) (lf 1531963) (lf 1531963)) (node (lf 14698561690) (lf 1126035157578367094) (lf 14698561690) (lf 14698561690)) (node (lf 3408153) (lf 9224443971639603740686) (lf 3408153) (lf 3408153))) (node (node (lf 85835946946058649289785356) (lf 819750800632234030) (lf 13154222148) (lf 85835946946058649289785356)) (node (lf 1056831) (lf 837756396941819934) (lf 1056831) (lf 1056831)) (node (lf 8255283307) (lf 1044909887320277000) (lf 8255283307) (lf 8255283307)) (node (lf 3293509) (lf 884756) (lf 3293509) (lf 3293509))) (node (node (lf 3154485259) (lf 113260637044808) (lf 9003083092232709718120) (lf 3154485259)) (node (lf 13960323212) (lf 927843783054786618) (lf 13960323212) (lf 13960323212)) (node (lf 16443547861) (lf 7305586270103599759372) (lf 16443547861) (lf 16443547861)) (node (lf 3506545) (lf 7748524306153106620438) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1098960780235997206) (lf 1597587)) (node (lf 4094009357) (lf 963883583041880142) (lf 4094009357) (lf 4094009357)) (node (lf 5436465169) (lf 74769206878216) (lf 5436465169) (lf 5436465169)) (node (lf 16577798361) (lf 76969169698828) (lf 16577798361) (lf 16577798361))) (node (node (lf 113811198713999) (lf 89620398800920) (lf 1071964470836232228) (lf 113811198713999)) (node (lf 64324987297813) (lf 6420169582758764707864) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151174) (lf 2550431777) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056895) (lf 1044913185855143950) (lf 1056895) (lf 1056895))) (node (node (lf 31337759301653) (lf 1144003926154002462) (lf 1108016358136594470) (lf 31337759301653)) (node (lf 4094124077) (lf 8855274910680699322396) (lf 4094124077) (lf 4094124077)) (node (lf 6376054815) (lf 693629111150739464) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 2550431764) (lf 3195173) (lf 3195173))) (node (node (lf 7010483411371519295630) (lf 98960878886964) (lf 130855172161606) (lf 7010483411371519295630)) (node (lf 565315) (lf 8855211866882985787432) (lf 565315) (lf 565315)) (node (lf 62129856700463) (lf 9076680864566774104072) (lf 62129856700463) (lf 62129856700463)) (node (lf 3293523) (lf 693636808403271702) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1812045835) (lf 102265520676922) (lf 891797393312727066) (lf 1812045835)) (node (lf 7449468967) (lf 1135024762163740739) (lf 7449468967) (lf 7449468967)) (node (lf 1522266157712302146) (lf 76968230133772) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 69827243630683) (lf 108861046964236) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 97316511015053) (lf 878294296783290396) (lf 16778215460) (lf 97316511015053)) (node (lf 34638307581975) (lf 6420223625954293252120) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 409633) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3514795) (lf 1098956382189010958) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 927833893154439208) (lf 1071965570347876402) (lf 1269787)) (node (lf 12684992669) (lf 7895963155152276619294) (lf 12684992669) (lf 12684992669)) (node (lf 1712289) (lf 7305586267904576503816) (lf 1712289) (lf 1712289)) (node (lf 3195179) (lf 130849265991700) (lf 3195179) (lf 3195179))) (node (node (lf 160531650773029) (lf 1135006073083625524) (lf 9224471024023693590598) (lf 160531650773029)) (node (lf 47834058006599) (lf 8855247897879028072492) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856946281) (lf 9003056017858387312648) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408225) (lf 1044917583901655062) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9887797121270329483274) (lf 878297594512916496) (lf 10335649818) (lf 9887797121270329483274)) (node (lf 7583703087) (lf 8043465042451602014224) (lf 7583703087) (lf 7583703087)) (node (lf 51132995625029) (lf 10805690382) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372081034555501134010) (lf 9003083041655174840332) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14161240211) (lf 954852741669879836) (lf 108856349179942) (lf 14161240211)) (node (lf 3825639449) (lf 6198817663272125448220) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 14093533217) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 9530343438) (lf 3457297) (lf 3457297))) (node (node (lf 120409073885339) (lf 107213927022636) (lf 1099005860212703282) (lf 120409073885339)) (node (lf 12819325103) (lf 7527055295275178770462) (lf 12819325103) (lf 12819325103)) (node (lf 15638241477) (lf 945830694041714696) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 1044942872669356052) (lf 3391803) (lf 3391803))) (node (node (lf 57727649128485) (lf 918836589504331834) (lf 134156391448686) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 927837185985019950) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846348531) (lf 675616911396077580) (lf 16846348531) (lf 16846348531)) (node (lf 3244397) (lf 82470620250134) (lf 3244397) (lf 3244397)))) (node (node (node (lf 25840603766799) (lf 1134986279256612880) (lf 130849265991716) (lf 25840603766799)) (node (lf 16174686353) (lf 9297870661063897497616) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070630109380) (lf 135247849332756) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16980590780) (lf 675618012786769934) (lf 16980590780) (lf 16980590780))) (node (node (lf 10256777044239291973655) (lf 810734798842003486) (lf 1044943972181000230) (lf 10256777044239291973655)) (node (lf 4228341811) (lf 8043537106642709839900) (lf 4228341811) (lf 4228341811)) (node (lf 6241869909) (lf 630578717978099720) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 82466727706644) (lf 3522841) (lf 3522841))) (node (node (lf 103914386186381) (lf 927837191689322542) (lf 137452107808836) (lf 103914386186381)) (node (lf 466977) (lf 7896044219945569435678) (lf 466977) (lf 466977)) (node (lf 1007723) (lf 1125974681820905480) (lf 1007723) (lf 1007723)) (node (lf 3260743) (lf 16778215444) (lf 3260743) (lf 3260743))) (node (node (lf 7181017099) (lf 119857706909768) (lf 1126034055449444460) (lf 7181017099)) (node (lf 61028197523471) (lf 8043735281518988918842) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298262528114529304756) (lf 9076473701182937939980) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3277173) (lf 9076689879462610255894) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 40133852274697) (lf 3506557) (lf 9076897045045469675542) (lf 40133852274697)) (node (lf 90673421238059478307602444) (lf 1135020364117164099) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 891787501667663880) (lf 5436416017) (lf 5436416017)) (node (lf 16443580601) (lf 1071933684510408716) (lf 16443580601) (lf 16443580601))) (node (node (lf 927837190414786698) (lf 954852741401444376) (lf 1044943972181000228) (lf 927837190414786698)) (node (lf 134153036562613) (lf 7600761203478323494936) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748167) (lf 294945) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 882783596853903374) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 878297596123529256) (lf 1126035154961088550) (lf 48932092846101)) (node (lf 4094074909) (lf 981870486714122268) (lf 4094074909) (lf 4094074909)) (node (lf 778333) (lf 882780298318872584) (lf 778333) (lf 778333)) (node (lf 3326245) (lf 294932) (lf 3326245) (lf 3326245))) (node (node (lf 855771900802154638) (lf 918841538447507508) (lf 945864780647383110) (lf 855771900802154638)) (node (lf 1630403) (lf 963862685005971496) (lf 1630403) (lf 1630403)) (node (lf 13503584177088541343790) (lf 8781541966586139164680) (lf 13503584177088541343790) (lf 13503584177088541343790)) (node (lf 3424597) (lf 84672461881366) (lf 3424597) (lf 3424597)))) (node (node (node (lf 221195) (lf 734170311808974864) (lf 7305793443383040573466) (lf 221195)) (node (lf 131403519221903) (lf 1144034163059310682) (lf 131403519221903) (lf 131403519221903)) (node (lf 118211795902611) (lf 76973061971980) (lf 118211795902611) (lf 118211795902611)) (node (lf 13946306040904549089338) (lf 127552744914956) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 114910844559503) (lf 783712101566103580) (lf 1126015363751493668) (lf 114910844559503)) (node (lf 135802505322647) (lf 774702703623634968) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973401685) (lf 891820483057057825) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 8781532962685419290638) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 981877088682983464) (lf 14093533234) (lf 50031738724379)) (node (lf 1564735) (lf 6862963501421172195358) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 8781325793804024987656) (lf 1925349) (lf 1925349)) (node (lf 3326251) (lf 107756703334420) (lf 3326251) (lf 3326251))) (node (node (lf 30239724216359) (lf 100066497462326) (lf 134154512400466) (lf 30239724216359)) (node (lf 117661570228418) (lf 8043618180232095678508) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507192074449) (lf 9224443968341068857352) (lf 132507192074449) (lf 132507192074449)) (node (lf 3514795) (lf 1107967979624366102) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112709673787531) (lf 89619861930000) (lf 137449289236506) (lf 112709673787531)) (node (lf 3288670225) (lf 7600761199080276983824) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 1071945231530573838) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372076526007534436538) (lf 675618010907705358) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 46732801155093) (lf 981870486714081308) (lf 7248166950) (lf 46732801155093)) (node (lf 12416639129) (lf 6715326497336932417564) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 15570313320) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 137448483930126) (lf 3277077) (lf 3277077))) (node (node (lf 8043492070650799079562) (lf 954857689941966892) (lf 108864805060676) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 810734799177547806) (lf 12819292319) (lf 12819292319)) (node (lf 197919610052680) (lf 1098953083654012936) (lf 197919610052680) (lf 197919610052680)) (node (lf 3440961) (lf 13288128532) (lf 3440961) (lf 3440961))) (node (node (lf 128104984289417) (lf 981886984287633466) (lf 137455329034356) (lf 128104984289417)) (node (lf 1679437) (lf 7896044232040197341236) (lf 1679437) (lf 1679437)) (node (lf 68727329169461) (lf 882782497342128140) (lf 68727329169461) (lf 68727329169461)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43432789794827) (lf 878288798956634136) (lf 108856349179940) (lf 43432789794827)) (node (lf 168228903354419) (lf 6862963493724590800912) (lf 168228903354419) (lf 168228903354419)) (node (lf 1761367) (lf 10805755926) (lf 1761367) (lf 1761367)) (node (lf 69826975227999) (lf 7748308128972945932302) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 100615985504407) (lf 878304192522305566) (lf 14093533222) (lf 100615985504407)) (node (lf 67623924949019) (lf 9297933718055750565916) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241820749) (lf 9076428662987640897544) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 945838390622994452) (lf 3391773) (lf 3391773))) (node (node (lf 103364831715468) (lf 963877534318641198) (lf 8781695121958818873412) (lf 103364831715468)) (node (lf 1564861) (lf 9371783745845017919518) (lf 1564861) (lf 1564861)) (node (lf 68726792478765) (lf 945830694041829384) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457353) (lf 1098993765584617492) (lf 3457353) (lf 3457353))) (node (node (lf 7181131787) (lf 139648916504648) (lf 9224480053213180903534) (lf 7181131787)) (node (lf 114912858267791) (lf 9371927876426256826426) (lf 114912858267791) (lf 114912858267791)) (node (lf 205617131085878) (lf 8559982881516640485388) (lf 205617131085878) (lf 205617131085878)) (node (lf 3211639) (lf 10067214358) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 92919001391241) (lf 3408255) (lf 10335059994) (lf 92919001391241)) (node (lf 103365905588364) (lf 1135023665269669972) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027448465) (lf 945844441561317384) (lf 14027448465) (lf 14027448465)) (node (lf 135256306679992) (lf 1098955282677383180) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 9346855575561) (lf 1080953530968047640) (lf 1107994367903711268) (lf 9346855575561)) (node (lf 1499191) (lf 6346391613663047041048) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 135247849357345) (lf 119311441649815) (lf 119311441649815)) (node (lf 3252619) (lf 78072573640718) (lf 3252619) (lf 3252619))) (node (node (lf 84628054252200188107194376) (lf 819747502097350696) (lf 107759387836466) (lf 84628054252200188107194376)) (node (lf 8389107741) (lf 9298113862040845713436) (lf 8389107741) (lf 8389107741)) (node (lf 761945) (lf 74774038609928) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 130849265975316) (lf 3260711) (lf 3260711))) (node (node (lf 270361) (lf 954862082686738484) (lf 9076843028238220197958) (lf 270361)) (node (lf 1459208065542299714) (lf 7600842279266732589100) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 140203907735727) (lf 9127690248) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539287) (lf 9076491721079005593622) (lf 3539287) (lf 3539287)))) (node (node (node (lf 84671925944459) (lf 702640711203520528) (lf 9076680874462378754074) (lf 84671925944459)) (node (lf 130853696299150) (lf 1144052854756982908) (lf 130853696299150) (lf 130853696299150)) (node (lf 8929206034056162730178) (lf 78073982910478) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140204713140411) (lf 137448349712396) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 114910844559497) (lf 837759151358033948) (lf 130849266565156) (lf 114910844559497)) (node (lf 135252279746710) (lf 7895981166252251250712) (lf 135252279746710) (lf 135252279746710)) (node (lf 5973385241) (lf 107759387836449) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 7748524301755060109326) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 1134999473396146216) (lf 16375513138) (lf 87421711769747)) (node (lf 8523341883) (lf 7822194193255813709854) (lf 8523341883) (lf 8523341883)) (node (lf 1990891) (lf 7305604282303086018568) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 127550328553492) (lf 3162419) (lf 3162419))) (node (node (lf 1384489) (lf 963870386754863158) (lf 130857453863016) (lf 1384489)) (node (lf 48933166964805) (lf 1080958476085690412) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507124957392) (lf 639588115450806284) (lf 132507124957392) (lf 132507124957392)) (node (lf 3228003) (lf 945838390623125526) (lf 3228003) (lf 3228003)))) (node (node (node (lf 112711552966797) (lf 927831143100301328) (lf 9076870025646728658970) (lf 112711552966797)) (node (lf 11879702697) (lf 6420178585559972954128) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 1125988427059118094) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366109) (lf 9529622542) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 1144003926019784732) (lf 13153894438) (lf 1237015)) (node (lf 1515701) (lf 7600770212876601507868) (lf 1515701) (lf 1515701)) (node (lf 104576584825608357357961242) (lf 16510099574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 1071934784022609934) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 1080958479508570156) (lf 9002902928456405270596) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 6863008537417445982238) (lf 17114325151) (lf 17114325151)) (node (lf 16175145129) (lf 882780298319020040) (lf 16175145129) (lf 16175145129)) (node (lf 3547567) (lf 1107994367903711252) (lf 3547567) (lf 3547567))) (node (node (lf 127555161366664) (lf 1135009371618508858) (lf 9076870056433054236754) (lf 127555161366664)) (node (lf 12249052440094493409292) (lf 981883680853655604) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104664576213) (lf 1071933684510261260) (lf 139104664576213) (lf 139104664576213)) (node (lf 3408241) (lf 9002893895968383074326) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9961593097067841052682) (lf 878296495538143256) (lf 7248166948) (lf 9961593097067841052682)) (node (lf 31339638579237) (lf 783705504831881232) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470535) (lf 1098966829831716886) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204578889967) (lf 84671925010446) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 118209782210711) (lf 954852741804097566) (lf 16509747238) (lf 118209782210711)) (node (lf 138001528610971) (lf 6862999529118679597084) (lf 138001528610971) (lf 138001528610971)) (node (lf 6241755165) (lf 639585916427550728) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 1098960780235292692) (lf 3522845) (lf 3522845))) (node (node (lf 86440483642843358226989070) (lf 1080971124630487086) (lf 1126007667170312260) (lf 86440483642843358226989070)) (node (lf 1548473) (lf 7600977379558972555294) (lf 1548473) (lf 1548473)) (node (lf 62129722466349) (lf 1098953083654127624) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457357) (lf 1071984262045827092) (lf 3457357) (lf 3457357))) (node (node (lf 1342130966965354506) (lf 963882481382768716) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 114363102445710) (lf 1144027563506122824) (lf 114363102445710) (lf 114363102445710)) (node (lf 17114783959) (lf 882782497342259212) (lf 17114783959) (lf 17114783959)) (node (lf 3342711) (lf 137449020801046) (lf 3342711) (lf 3342711)))))) (node (node (node (node (node (lf 1335435) (lf 3277179) (lf 9224317875248083648534) (lf 1335435)) (node (lf 4094009381) (lf 1144026466477916236) (lf 4094009381) (lf 4094009381)) (node (lf 5436465229) (lf 630578723279699976) (lf 5436465229) (lf 5436465229)) (node (lf 16577896681) (lf 1071933684510392332) (lf 16577896681) (lf 16577896681))) (node (node (lf 113809185431691) (lf 819744752580083736) (lf 13153894436) (lf 113809185431691)) (node (lf 29140480991253) (lf 7600977371862391160848) (lf 29140480991253) (lf 29140480991253)) (node (lf 65427317907527) (lf 891797393312587802) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204511772862) (lf 882783596853886990) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 963870386419851410) (lf 1080953531370700830) (lf 1071984262045827110) (lf 963870386419851410)) (node (lf 137451705688218) (lf 7822257242551085383708) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087583) (lf 8781289765007005958152) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 1044919782924828692) (lf 3490079) (lf 3490079))) (node (node (lf 105014032031895) (lf 819754099167117364) (lf 115462009143366) (lf 105014032031895)) (node (lf 1450145) (lf 9298140884738121613342) (lf 1450145) (lf 1450145)) (node (lf 1957999) (lf 882780301003620360) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 1108016358136594452) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92369178460297) (lf 89620398759960) (lf 1107970178647638042) (lf 92369178460297)) (node (lf 3288719375) (lf 1080981569252753494) (lf 3288719375) (lf 3288719375)) (node (lf 1728595) (lf 725157614727577612) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 8781532961585907662860) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 82209907429036952849072136) (lf 711654507528044572) (lf 15972810788) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 7895918115857467949080) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 130849265991713) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 1044913185855258638) (lf 3326211) (lf 3326211))) (node (node (lf 972878685320454294) (lf 918826693899681832) (lf 945864778902454322) (lf 972878685320454294)) (node (lf 12685058221) (lf 6862945487022662680606) (lf 12685058221) (lf 12685058221)) (node (lf 106390194915959185433296928) (lf 675614713446580232) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506473) (lf 311316) (lf 3506473) (lf 3506473))) (node (node (lf 1319057) (lf 981883685752750132) (lf 9076870049835984470086) (lf 1319057)) (node (lf 125358017388738) (lf 7822230229749414133804) (lf 125358017388738) (lf 125358017388738)) (node (lf 1080995317913600174) (lf 8560235080896750436360) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539291) (lf 891795194289356822) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42333143965709) (lf 878294295977984016) (lf 9224263834251578359834) (lf 42333143965709)) (node (lf 3288719405) (lf 6862873421732043227152) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 882783596853862414) (lf 1744981) (lf 1744981)) (node (lf 140204578791611) (lf 1098955282677858316) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 7674638256168252833928) (lf 918823944650850332) (lf 1108016358136594468) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 8043618169236979400728) (lf 3825655849) (lf 3825655849)) (node (lf 1777877) (lf 108858899480609) (lf 1777877) (lf 1777877)) (node (lf 3375377) (lf 9224263827654508593166) (lf 3375377) (lf 3375377))) (node (node (lf 120407060603027) (lf 819749701120606252) (lf 1098993765584617522) (lf 120407060603027)) (node (lf 8523341871) (lf 6641611579735509680158) (lf 8523341871) (lf 8523341871)) (node (lf 1597603) (lf 882780298319003656) (lf 1597603) (lf 1597603)) (node (lf 3326259) (lf 137447141163028) (lf 3326259) (lf 3326259))) (node (node (lf 57727649128487) (lf 1135007172595253302) (lf 16375513196) (lf 57727649128487)) (node (lf 57730333745223) (lf 8043618181331607306286) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577896691) (lf 8781289767206029213708) (lf 16577896691) (lf 16577896691)) (node (lf 3309929) (lf 891795194289471510) (lf 3309929) (lf 3309929)))) (node (node (node (lf 918828892453732493) (lf 981874338628845584) (lf 115454224154660) (lf 918828892453732493)) (node (lf 16174686381) (lf 7822131135164449013776) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 1318932) (lf 134704738771155) (lf 134704738771155)) (node (lf 139105067245757) (lf 5682272792713718054926) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1252030385236410391) (lf 783713201077731358) (lf 1107993268392067110) (lf 1252030385236410391)) (node (lf 4094124083) (lf 9297870667660967264284) (lf 4094124083) (lf 4094124083)) (node (lf 137453652033690) (lf 630578715964833800) (lf 137453652033690) (lf 137453652033690)) (node (lf 3424537) (lf 693636807732150292) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280084) (lf 837765199141748782) (lf 130855037943876) (lf 85837127663781805736280084)) (node (lf 499761) (lf 7527109338470707314718) (lf 499761) (lf 499761)) (node (lf 893035) (lf 74774038757384) (lf 893035) (lf 893035)) (node (lf 3342661) (lf 15972810772) (lf 3342661) (lf 3342661))) (node (node (lf 7181033517) (lf 116559171977288) (lf 9224444021117626990696) (lf 7181033517)) (node (lf 13758922892) (lf 981886979388538938) (lf 13758922892) (lf 13758922892)) (node (lf 16443416757) (lf 82472767504396) (lf 16443416757) (lf 16443416757)) (node (lf 3539313) (lf 8560181045397803286550) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 106663500726410) (lf 3416479) (lf 9003083047152732979222) (lf 106663500726410)) (node (lf 7315234829) (lf 981897979403911246) (lf 7315234829) (lf 7315234829)) (node (lf 5436448841) (lf 74769341095944) (lf 5436448841) (lf 5436448841)) (node (lf 16577798329) (lf 9395552268) (lf 16577798329) (lf 16577798329))) (node (node (lf 113811198828687) (lf 107212584845336) (lf 1098986069003108388) (lf 113811198828687)) (node (lf 93091568025198314593337364) (lf 6862891440528599253016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 3355738145) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056893) (lf 78072573624334) (lf 1056893) (lf 1056893))) (node (node (lf 48929945346069) (lf 774711505823563816) (lf 1126030756914511910) (lf 48929945346069)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 8523604047) (lf 74769206771720) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 3355738132) (lf 3227941) (lf 3227941))) (node (node (lf 720663361889681550) (lf 107214463893556) (lf 134153707094086) (lf 720663361889681550)) (node (lf 581699) (lf 783718698971414568) (lf 581699) (lf 581699)) (node (lf 61030076637231) (lf 108860778528776) (lf 61030076637231) (lf 61030076637231)) (node (lf 3342675) (lf 693636808537489430) (lf 3342675) (lf 3342675)))) (node (node (node (lf 106507) (lf 131952334995523) (lf 10335174682) (lf 106507)) (node (lf 7449468943) (lf 1144031964036055126) (lf 7449468943) (lf 7449468943)) (node (lf 1522266157846519874) (lf 882782501436162060) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 69827243499579) (lf 891789699281633292) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 114908697059469) (lf 774708756574732316) (lf 115455969345572) (lf 114908697059469)) (node (lf 65424633159703) (lf 6641584554839210524696) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108004270018969750) (lf 1318962) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3547567) (lf 7305793436785970806798) (lf 3547567) (lf 3547567))) (node (node (lf 32437673631771) (lf 954855490918711336) (lf 1098987168514752562) (lf 32437673631771)) (node (lf 16980091053) (lf 8043537107742221467678) (lf 16980091053) (lf 16980091053)) (node (lf 14497218720) (lf 82472499068936) (lf 14497218720) (lf 14497218720)) (node (lf 3244331) (lf 134148203528212) (lf 3244331) (lf 3244331))) (node (node (lf 160532187643941) (lf 1135006070465912884) (lf 127557442535506) (lf 160532187643941)) (node (lf 1468216364308684866) (lf 9297969755648862617644) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 111225898279995991998988336) (lf 9076842994153359736840) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3440993) (lf 82470620135446) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9887797121271134789642) (lf 810737552788455440) (lf 130852219371546) (lf 9887797121271134789642)) (node (lf 3288703017) (lf 5829873768000938803216) (lf 3288703017) (lf 3288703017)) (node (lf 64327672045651) (lf 9530515470) (lf 64327672045651) (lf 64327672045651)) (node (lf 9372081034555501002938) (lf 9076870017950147264524) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 115459056910483) (lf 954870333855924252) (lf 409638) (lf 115459056910483)) (node (lf 3825541145) (lf 6346391615862070296604) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978131) (lf 14094180434) (lf 67626206978131) (lf 67626206978131)) (node (lf 3490065) (lf 130851414065166) (lf 3490065) (lf 3490065))) (node (node (lf 102815008776331) (lf 918828892922937388) (lf 134148204101682) (lf 102815008776331)) (node (lf 12819325087) (lf 7822203200455068467230) (lf 12819325087) (lf 12819325087)) (node (lf 16443547845) (lf 1044909887320260616) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 107759387836436) (lf 3350935) (lf 3350935))) (node (node (lf 57727112224777) (lf 927843788759089210) (lf 135255903092846) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 819754093060210740) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577880275) (lf 76968230027276) (lf 16577880275) (lf 16577880275)) (node (lf 3211631) (lf 1071939182068645910) (lf 3211631) (lf 3211631)))) (node (node (node (lf 43432789811215) (lf 734172511369134104) (lf 134148203528228) (lf 43432789811215)) (node (lf 8855234388183685070992) (lf 6420223621556246741008) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 118761551708356) (lf 82465788272662) (lf 118761551708356) (lf 118761551708356)) (node (lf 16980541628) (lf 7231799294908138962958) (lf 16980541628) (lf 16980541628))) (node (node (lf 1252047979033116695) (lf 819744752982736926) (lf 1071965570347876390) (lf 1252047979033116695)) (node (lf 4228341787) (lf 6641602571436743295004) (lf 4228341787) (lf 4228341787)) (node (lf 6241869901) (lf 76974940848136) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 882787994900283412) (lf 3277083) (lf 3277083))) (node (node (lf 87971467575436) (lf 927848737299611694) (lf 945863681135755332) (lf 87971467575436)) (node (lf 1056825) (lf 8043618172535514284062) (lf 1056825) (lf 1056825)) (node (lf 16846282987) (lf 882780298319118344) (lf 16846282987) (lf 16846282987)) (node (lf 3293511) (lf 1044950569250865172) (lf 3293511) (lf 3293511))) (node (node (lf 3959808011) (lf 131952334995528) (lf 1126035154961088620) (lf 3959808011)) (node (lf 12322920488879407095822) (lf 8043744288718243676218) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 2023543) (lf 693631310845132812) (lf 2023543) (lf 2023543)) (node (lf 3309941) (lf 9224263832052555104278) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 40134926016521) (lf 3539325) (lf 9224470997635414523926) (lf 40134926016521)) (node (lf 103365905588364) (lf 1144027565989544014) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965201) (lf 9127075848) (lf 7583965201) (lf 7583965201)) (node (lf 16443449529) (lf 882782497342373900) (lf 16443449529) (lf 16443449529))) (node (node (lf 927837191354318991) (lf 954870333587488792) (lf 108858899480612) (lf 927837191354318991)) (node (lf 16376070325) (lf 7895909108658213191704) (lf 16376070325) (lf 16376070325)) (node (lf 135804250415315) (lf 1318948) (lf 135804250415315) (lf 135804250415315)) (node (lf 3195139) (lf 891790796242862094) (lf 3195139) (lf 3195139))) (node (node (lf 84628054144109948558278664) (lf 810740302842593320) (lf 891820483057057842) (lf 84628054144109948558278664)) (node (lf 8389107765) (lf 7822338307344378200092) (lf 8389107765) (lf 8389107765)) (node (lf 778321) (lf 891787497707831304) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 115454224138260) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 927840490224205876) (lf 9002956972751445442630) (lf 1318945)) (node (lf 1728707) (lf 1080956277062434856) (lf 1728707) (lf 1728707)) (node (lf 13503584176538449985582) (lf 9076689871766028861448) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3473749) (lf 8559982887014198624278) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9597722763) (lf 684626312694005776) (lf 107762474844186) (lf 9597722763)) (node (lf 131404458745999) (lf 1135039058432458864) (lf 131404458745999) (lf 131404458745999)) (node (lf 120410819158163) (lf 88520215658510) (lf 120410819158163) (lf 120410819158163)) (node (lf 140204713140467) (lf 9396125708) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 97316510998665) (lf 878297595318222876) (lf 1071984262045827108) (lf 97316510998665)) (node (lf 104465954168982) (lf 7527046284777389129752) (lf 104465954168982) (lf 104465954168982)) (node (lf 5973401673) (lf 13153894433) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 9076680867865308987406) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 1080956280485314600) (lf 15570108466) (lf 50031738740763)) (node (lf 4228341815) (lf 774706002158518302) (lf 4228341815) (lf 4228341815)) (node (lf 1990885) (lf 9076473698983914684424) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 108856349179924) (lf 3391789) (lf 3391789))) (node (node (lf 161631296618535) (lf 918834390481076278) (lf 135254024044626) (lf 161631296618535)) (node (lf 13826056386) (lf 8855274919476792344620) (lf 13826056386) (lf 13826056386)) (node (lf 132507192074417) (lf 9076897037348888281096) (lf 132507192074417) (lf 132507192074417)) (node (lf 3539297) (lf 82466727837718) (lf 3539297) (lf 3539297)))) (node (node (node (lf 95118293082253) (lf 107212047974416) (lf 8560235090792355086362) (lf 95118293082253)) (node (lf 7583703081) (lf 8043483056850111528976) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158293) (lf 1071934785297694734) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 78067875872782) (lf 2072701) (lf 2072701))) (node (node (lf 46732801187861) (lf 1080953531236483100) (lf 130849266090022) (lf 46732801187861)) (node (lf 1515703) (lf 6862900449926877265948) (lf 1515703) (lf 1515703)) (node (lf 67626341195803) (lf 1319020) (lf 67626341195803) (lf 67626341195803)) (node (lf 3293461) (lf 1044913186124136462) (lf 3293461) (lf 3293461))) (node (node (lf 8043618172539944263826) (lf 954870334929666092) (lf 7748524331441874059332) (lf 8043618172539944263826)) (node (lf 17114325175) (lf 7600869293167915466782) (lf 17114325175) (lf 17114325175)) (node (lf 1621357445551554600) (lf 1107960283042971656) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3473729) (lf 1044943972181000212) (lf 3473729) (lf 3473729))) (node (node (lf 128105521160329) (lf 981891933633462330) (lf 137455463252086) (lf 128105521160329)) (node (lf 59928820162629) (lf 8043618184630142189620) (lf 59928820162629) (lf 59928820162629)) (node (lf 204517015191604) (lf 891789696731086860) (lf 204517015191604) (lf 204517015191604)) (node (lf 3309935) (lf 107762206408726) (lf 3309935) (lf 3309935)))) (node (node (node (lf 43433863536651) (lf 756694357796782104) (lf 409636) (lf 43433863536651)) (node (lf 168229171789875) (lf 7600833256674315042832) (lf 168229171789875) (lf 168229171789875)) (node (lf 48934106587207) (lf 1044923634303172630) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186634616894) (lf 8781325797102559870990) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 118208171548823) (lf 89620801454110) (lf 884774) (lf 118208171548823)) (node (lf 8254873627) (lf 6862972507520915324956) (lf 8254873627) (lf 8254873627)) (node (lf 8389369941) (lf 9224002615577585745928) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 1044917583901540372) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 981880387217866798) (lf 9224416979728653418564) (lf 1302559)) (node (lf 1564857) (lf 927828389891997726) (lf 1564857) (lf 1564857)) (node (lf 59930564993069) (lf 1044909887320375304) (lf 59930564993069) (lf 59930564993069)) (node (lf 3490121) (lf 1108000964973576212) (lf 3490121) (lf 3490121))) (node (node (lf 1342104577880981514) (lf 927853684363739212) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 131405666967695) (lf 1080976068271767624) (lf 131405666967695) (lf 131405666967695)) (node (lf 205616661053494) (lf 693631315676971020) (lf 205616661053494) (lf 205616661053494)) (node (lf 3252619) (lf 130851950936086) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 92369178460297) (lf 3441023) (lf 945840589646364698) (lf 92369178460297)) (node (lf 12617883788) (lf 1135023662652096579) (lf 12617883788) (lf 12617883788)) (node (lf 16174948557) (lf 1044909887320236040) (lf 16174948557) (lf 16174948557)) (node (lf 135256306548920) (lf 1107962482066341900) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 44533509398537) (lf 1134996726496591896) (lf 1126008766681628708) (lf 44533509398537)) (node (lf 31339772796967) (lf 6420178589958019465240) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415255) (lf 107756703236129) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260675) (lf 1071934784022036494) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 878301994170105896) (lf 1071964470836232242) (lf 101715094462601)) (node (lf 12685107381) (lf 8855419025868775440412) (lf 12685107381) (lf 12685107381)) (node (lf 761889) (lf 1098953083653881864) (lf 761889) (lf 761889)) (node (lf 3309863) (lf 134148203511828) (lf 3309863) (lf 3309863))) (node (node (lf 270353) (lf 954870335466537012) (lf 9224416980828165046342) (lf 270353)) (node (lf 1459212463588810818) (lf 6862999537914772619308) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 132507191861423) (lf 130851011411976) (lf 132507191861423) (lf 132507191861423)) (node (lf 3359067) (lf 9224065673668950442006) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 734173610343907344) (lf 9224254827052323602458) (lf 1155085)) (node (lf 1071961176731410574) (lf 5756068777307456864272) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 88520215805966) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105067229403) (lf 945832894810177548) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 6493974569610265067656) (lf 837755297094647836) (lf 134148204101668) (lf 6493974569610265067656)) (node (lf 1107989974287310998) (lf 8043555118842196099096) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 5973286937) (lf 13288128545) (lf 5973286937) (lf 5973286937)) (node (lf 3211535) (lf 8560181040999756775438) (lf 3211535) (lf 3211535))) (node (node (lf 87421711769739) (lf 1144006675268616232) (lf 16509747250) (lf 87421711769739)) (node (lf 4228309039) (lf 7895981169550786134046) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 84671522357256) (lf 1925315) (lf 1925315)) (node (lf 3195187) (lf 7248166932) (lf 3195187) (lf 3195187))) (node (node (lf 26940786663461) (lf 963877534855512118) (lf 134155988795496) (lf 26940786663461)) (node (lf 57729259987013) (lf 8043708252224643252268) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507124957360) (lf 639588116256112652) (lf 132507124957360) (lf 132507124957360)) (node (lf 3260771) (lf 1044917583901671446) (lf 3260771) (lf 3260771)))) (node (node (node (lf 774704907479523466) (lf 954852740864573456) (lf 3355754532) (lf 774704907479523466)) (node (lf 11879702673) (lf 6641539514444890226704) (lf 11879702673) (lf 11879702673)) (node (lf 102762089264516544363790356) (lf 84671052595220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329366077) (lf 1071934784021889038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 30238650343447) (lf 756694358199435294) (lf 945863679390810150) (lf 30238650343447)) (node (lf 12416524441) (lf 7822131141761518780444) (lf 12416524441) (lf 12416524441)) (node (lf 12765696389844770185242) (lf 16778535034) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3293463) (lf 1125977980356362254) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 9224263857341322543172) (lf 1286173)) (node (lf 9371806279240076607646) (lf 819741998432305182) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 131957033566376) (lf 891787497707978760) (lf 131957033566376) (lf 131957033566376)) (node (lf 3178821) (lf 1126008766681628692) (lf 3178821) (lf 3178821))) (node (node (lf 127555698237576) (lf 1144016570873266234) (lf 9076897078030818508882) (lf 127555698237576)) (node (lf 114912724033677) (lf 8043618185729653817398) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980549861) (lf 1098955282677137420) (lf 16980549861) (lf 16980549861)) (node (lf 3441009) (lf 9076680872263355498518) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9961593105863934074890) (lf 783715955561054232) (lf 134148203626532) (lf 9961593105863934074890)) (node (lf 64325255864371) (lf 7527055287578597376016) (lf 64325255864371) (lf 64325255864371)) (node (lf 52232641470487) (lf 1107967979624341526) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204578889919) (lf 8781343811501069385742) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 819742003801809042) (lf 963859941058854942) (lf 16778215462) (lf 819742003801809042)) (node (lf 104466222637210) (lf 8043591149838238384156) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389369885) (lf 639585917232857096) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 1107967979624251412) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614550798358) (lf 1135002774548742190) (lf 9003083072441500418116) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 7896134291938117009438) (lf 1548465) (lf 1548465)) (node (lf 68726792233005) (lf 1107960283043086344) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539277) (lf 1099005860212703252) (lf 3539277) (lf 3539277))) (node (node (lf 1342130966965370890) (lf 981896879892283468) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 130855844044942) (lf 9298113888429124780108) (lf 130855844044942) (lf 130855844044942)) (node (lf 17114783927) (lf 891789696731217932) (lf 17114783927) (lf 17114783927)) (node (lf 3449251) (lf 8560235088593331830806) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p38335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c15d5213838a06aa1d7d213075d06ae14481aa8d8b1ea4362469b80621a6a3fcc7d50ff1201e3ea8806a40b481493c5339871e0ecc906872ca66f0e3c1d752d183621c2e29992d10e154cd627480cd09c54cce2b19240950f0e3c543527b871e49ec0dd52738fee1f42903c8010e1606b2402d207100906ce0e281b2a42b03240c28106a41f0e3c90a4bfda4b606e25fdc2f32599165e339859697f3061404c47cf90061f3a543d27303751f0e3e1853294ff29fc543807914c92fde037807116a12f36299920f075d2ee65e68bfd0b162fea542cbf9177215ec5fb46c196ee2a1234dc1790102000c34d86c0a60f066c06982cf02391bb698386eca6630054128804525e917762ee85e90a914cbe1968174a65b1a4412b85530b654cae211826d01894ca6198866ca64f10641fe45b18d2216c2992c1a501ee0652991c2dd0bc6187a0bac1a302e94c86132821ca63f0c74332531d8a3e1454070931102fe1b8e37f86e2a63715341d3531981f20b5498553178aba008a366c5270d9a060a98ac4bb07360f32989c19b061e04d40b353118972038408c416b833e011c27e816aa61f066c18c804502d54c36144828d1e6d4c2e26281268e431c840dc530987ca0e92983c75d0ef14bae06984f925d54c163f286cf8f6a1b3a981c259082e0292980c03925bd4bfe2e392fd8a9615225fac4a302012e261ca83a696eb205437dc7b50df52c8e2e385489623153c2a447098e122c8c588813715d11c265c48b7502622fd2357c6af0e114a1e94385b2971304d40978b88a5f7066c08e86f502cd4b6e01d92daa5d7067497552f981924bde01c800e8dcf1ffc37347558eaa0dca97ac19d023a02a437387ff0d951d2e40d874aa5e74aac0b446eb8f6a1baa978c0f902514bbe29380a50d561ec2366c6ff0f551aae35586cca5db1f6c37fc81b0dfd4bae08e86f502d54ba639f87f590061fd2973d25704e94b96029800ea50b4b540d746d18d5e1b4239bd20f0a650856129857b063608542d992850e6d4b8e3af83a0a5c31ee429946f58dea203c37247e18d561f8296fc0cd001d1dd63f18774a5bb1dcc3ff87de8e531abc39452db8192003a96cd2290ed14b5e12c84170b652036407880ca5ab1c4c3b2c7a90ec94b4e35786ec8ebf14cc3af92d190021ee2967c03b02b91e2e217869f80061e2c3ea869e8d6320043585271a4b606ea390c72124e20ec2966c2a724dd4b2e25183b4a5930334963c03b001d4b1614681b0829f0d3c0a7819295eb13cc280814895e32bc4188830d15e92bc6578831b161d0526955816a828b05240a2800ea58700e40314171834605c23d9c5270f66118a95fc527257e19da960c527251a4afe40c87aaa57b068c29752bb872e12aa95cc1a306464ade1a58388a56b4abc27252b387064ac61bb823882b317242a4415782b200140ab4e0d85560abc70647538ea60dca901c533240607ea957c43f088217442744b7796ee01c40378b4a96ef2ddc0368bcc87530e4c1d452a3a5460dca798c2a71e614ab601c805ea4a71abc3db46dba4a61b6a955c5270dea203c3d65299a5320592954c1a300ba05ca3d9c7ad0f27203c3c946ad8d5a1ecc29352a7858a17c4952c373251a4a8e3a8881990362062950c8030db54a7e2a683a8a53b109c06747498ffe1d2294dc5cd0a91048e0d28122831b06840c652998df60dcc3568758a52f0d2c17f47318faa1cc2094c1a50251499e2b390a48e33499c38c52958fee1b0233dc68d0a1619ea949c67d0c094a462b78548876b0e541da528f8d1a143c33d528d8d1a19ea945c80f0de94a2634885b1250f0dcc3f087e30ead160634786910b014a1640787dca5071fdc402479990361e623c6c7db0f03206c3c046a58f1a176435287ee8f9720043e55281a4b606da3ddc7bb0a6549fe073927d8e3a1b763ea86dca4f749b41d7476f8f521dba93cc033045607fa39ad23d0e2d1aa63548734a4ef1a8c39952758d521c82939c721076649c635487708d7f200c35f526f8d3206ea925c2a92496490a936c76f0f521c7a350c7430d4249ae34f8002a4d30e4424083b3085e1dae3b5926790061e22397c3a10d2b1d7c34a86938d26000a34ec72f035a1a7438747158d521c52932c56b241510b61c8842ca4c706c491e872aa4c348a43c35219805a486290dc003243606c2369c8010da5497e3d4878c8f7f14cc21687bf24bb1f543c5525b8a661c6440187baa4b30e44217827924af1e343d48744a4ab08c40dd525390061cfa928c1c50371493e15492338a6648cc13c46998e321a6439f8278a49b058406d524b837649268fd873ea48f1cfc922c6990e3206e2921c2a904f149063df8532a47f1cf491ec8010e1548ee91c92330a6548e614482768d73200435c5237851648d6299827724671efc918c7d50e851a6e3fb869aa45f48140fe522d8e5a1a6438c81b6a4571a6c001522990021d7a913c2f104f1489601b80ab0129488e0dd9211a4221c62910c5330f821a8e35286a30005487e0d7921d8006486e38588010d2548660b0804ea42f00dc00752158766484e3b592118d321a5e34b8002a41f1eec906c8030ed5482e299920303fd48263fb872ea40f1a743dec7bd0a65481629992038e5e48063fb87bca3ff06ec8fec72d23f7200c38c51f9806a08b42b581fea3ef104c12b85530b61) (ReplayFast.packedGroup 6 0x1dae3b583b2979b0efc5e6543b8ad65082a1cc1e70e2606b2a1bc231036d50d601886a28ebf1d7c1cf5433926e24fc2c58912a86326142c4897aa85f08b40db469d8d3a07f2a16c80d0eb14b5e96b930526051fe611681ba8beb17d43fc9240a857495c2165429835a4916922870ca84f48440dc46b78d6e1dc2901c22d240550963f08820a8471e144105421805e07ea3dcc2090f71507e2d0868aa83b0b5c310436b833e1eb43d586ab0dce029c1b5811ca8370d640c954198a9e11ac1d454178ba213840668442a82b47fc8fc541386a60b5415c539985e24e6263bcc7707115046331880d0ea5503e15481b8a81b0d3c17f540b855e06e2a04c475088e1102a03c475280b138406693b2a8070dfc1c18294a8030c7c17f53ff855609e29fec5c506fe19ba980c39726014b261cb92c8a7f70fc43c685b0a7f3114c2ec53f7855209d29fac41f0b894fce2548100a7e3114c79753ef8992049a9f6c2670b814fae3fc871ca7d31084011465f8cbe13c43ad53e781660f926a0c3c11a811af624286bca5474a8c33c53e58b4e09b404a404d841e01329f1c42b27c311d41dc53df88ea0eca9eec4a307714f6e20c83a2a7b3174422084950a5d4f5e90e81aca7ab195432583250cdd4f4e16b861ea78b4f1403053d187e60eda96ad2d503594f3e3988276858326f415ec2c106ee0af29e6c2f124854f2e0de9280a7930efc1ce53c780c2096c9e2c32d04314f0e1789236a78311a41d453b58a9e4ed29dfc2a91a514ef62af82e10c3d4eee329866f06ea1a2a9dcc54f074d4ede91e93a2a76b11a41d153b38ba211129d8c0ad00bd1a5634a839ca75f107c2e053ad883617029d5c56f16214af695e8154a753096c10c53a788ae10aa97ec5c925f91b163628732a74b0aac9c346bd855e03ba328c6bd0ecd193e12f823a8a7b194429e864ea747070c0d653a1845e480a9cfc419074d4e7615781baa7374a84077539985521d0a9cbc70706e54e5611581baa7271e143d6480385ca200a39bc73707614e4694f938f898214ba9c6c55f05c24e2e261861ea7130e4c2a68548a70f0a2413a538585724e0e16a8100a703111c1d4537f83864a029b3d36707514df611581faa6f7082c0d85379877e0ec29bbc0ab00454dd6195866ea6e70f241d84d3d879634f29b8c2fd26c54a6694c85328ed71dac215536f8dba49aa9b6c6a326d71d1413a5369830a02429b3c44708554d963f085b085fb0bec17e53638b9215bc32a86530d02199c1c4536184ea0354215535f851609d217ec2fd07114d761988174a6b71ec439e535984164d429abc3c107614d5622984571e214d4e84784551e3d4d460e781aca69f06f40d6534da4be1c4a9a5c32f0cdd4d261439314a68f115c14592e7a5ce10aa998c45515e94c7e144931584ea4c4691f81b0a4a70bc4929530980720e4c0074b11872617245885307850e486a975c7bb0fea17da957c6ad10454a9e1c88002a533497c2154af5885649841d046db84ea1b6c075481b872a4be2407c3912441200e2668654900309c40d847ff86864a9a0a4c19b02911fde0cd92988fdb066c57a47e9882a4cc23f1c39326111f561cb92ae8f9b12f497542158d1e08523e2c4bd260d1ed620793148f53067498847a58d1e4c7a3aec2d3056d0e861c683a082d3066c0b441678336059a0b2c19b02c919de34686768cf31a3433c40a1833e0282051c19f01450e7e1c6839e873b0e341ce43b1871e0ec2054c19f015102960cf80a48b671a442d9411d833a047208bc19d022d04660ce81188237067408d46638d1e198a330c68f0cc1199634786648b5f1a442d746fd8eba1bf23bbc7b50f491d3e3da87768e0f1ed438340038e9e000a3a3c74f0e8d1b863a786e08db31d3c36c46bd8e9e1af235bc74f0d6d1bc63d486f08dbf1ea436f46d78f521b5a35dc7a90d751ad63d486b48f0b1f8c3c2477d8fc61df239dc7e30e751e6e3ff879a8f2b1ffc3ca47738ffe1dca3d0c80f0f411d36407874c8f3f206c3cf47c18faa1fb2377c7d50ddd1b563ea86d48f6f1fdc3e646b390061aca3d8c8010fd11ebe40087c48a671f0429945278f6e149a3d6c7b10a4d1eae3d785268eb31eb429347578f56149a1b9c75906e51a9e3ab837280071a9c001442b872210aa217c391085d4d161c9921682ff06640bf4181833206020bec19902f9029e0cf80a687670e3c1d941838332060a996c41326594c2e0d2930aa607067c981531389e64c4a96bc69125ad053e0d0814ea53f0e4c94f40c7834e031a060c1a7018102fe0d380be818b069c06243a787260e9a061c1a7018505be0d1816e82e7068c0b94195834206520c8c1a103210e961c983a488830e5c220443f872e10fa21ec397087947de34891f687470e4c1d143b9872a0ee21dbc395076d110e1cb8442888b0e5c222412b834a04aa092c1a50249049e0d28126831f06840c741938342064a995c1a726554c6e1c9931aa633069498c52a9865a4aa2392c7ff0e49494e13c873103f91d6e1b9852724a61d6a3dcc533240e1ee23a8c75106e54d0e1b9875d0eb51d0e13c81ff0e631cc43a15341830a024a99fc3f90769480601b80ab00c52fe60648185259d1f4601d8bf8848714cc90087d0847b08f41bc8242a67b08c41f6869a8b2f15a42cb4721871e1c8239cc81b0e714cee906870c8577)) (q (ReplayFast.packedGroup 6 0xac6188868f0342068c571833b034e295c554809f032e14b41c381a50bde17fc2fe8b03020a037c1648c830cfa170458f825905e21d443a582b0813f0dec3128bc70d0e17fc2fe809f05ee06840d281050702189433681a7032e068c296838716de2a0c5f98b0b158e2fbc5ef868f09fe0c7407284b90a1a0b241a08c790cb231f430385c517e2096420b875a813f18941bd86870bde1a241c0866d0342065c0d284d109b2135caaf9549161e1a3c04f813116d22d745b684b90f3b1eac32dc79b0921027e34781a1034a04140d3819703462b5c5298b011612037c16483410972124463c879d0f32196c96987510eae027c08d555f8342068c09b81350c562b9a587c1a103462c3a5b4c1a70342298420b840d16e2166c5b455498342068c0d28a8f02622a8a5e5c12f09fe2e1a554c1a103460694554812f15312f1e1c086250cda069c0d081a30a5a0e1c3848bcb2abe2a0c5e3954904b209545f89565172555260d18b0b070218943368bf309fe0c740d08b6f0a260d240d28ac7034e2a0c34681972a922f9c20a84bf0eb555260d08b6f0a260d240d28ac7034e2a0c346852b070a065c16782c9059a2e4c5ef8bd72ace2fc420b95690c4255242f7860117da4a345f784b5255d55a62a885b117ce1f9425f86acaacf14b41c395658aba17125e3c3810c4a19b40d081a30e122f2caaf852d070e161c2e08bf10b162f1c1c3837b0475558e05395618d561a9a5e5c1a1034618bc3148bcaaabf06840d18627161f2c3c5b9555d87020e1c10c555b845a4e629a9d35526a5556610481aca6fb00cc9be55578336066456c4ca5833a066424180e88e6f0e3c1df8736983f13240954c0f994a307c0e28c0e994b070c0e78ca4aaab08bc2b58592aaa71a1c290868aaaa303f40c8554f896e1424293554d804a0312aa5c05d02e9552616e85e70c45551e0188002aa8b082ca905543806a000a931d26303f95506962828d0a6654fe2ba85d8aa7b0c9c14846c58d8a07faa9dc41b0b851b5693586d52462036ca9cc13504ed54de10d894eaa6b15ac299553388ca4a7aa98c455085954be36a8710a5c70e3497147bf87221efaa95d52b2a3d54b62a6855eaa570e041c380290346069c10c805ea8cb0e140d0837b034a03fca328100aa5319f42d1552788de17b2552c1a1034a2a940718b7eaa4b120c1539346aa4700cc6265521a62209da9dbc0cd29064eda5fac1a1034a032c5fa551f805e30caa8ec1192a371b9c3aa55198a260d240c05517863a198aa8ac6a104f1544e914923d073e03540d7551187d6024a609c3cb077e304aa76c41d29d9543e1c686a2aa1b13642174a4b80760614064944c843f29a406f8a4a8437086c1bf821eaa170024134825d0129542612c84170b61541e1cb839507fa14a4254550580da0d140c15503882213d43d55501871a4552a7fc34f032553f626083b8a4c349841cf54fb8846008aa7cc4c30c3553de241842aa9eb106c2de54f39d4644ec1f69124a9e30d740c954ef8cda17b2a76c25f011a030aa75c6490d0d507e1ad941ea9d314f432a85c90cdd539e1ab8686a9cb168ca71c5a904c21712a70d42d0cc5446e89483c12235537e2538102a9bb10641ff54db8c0a130c31154d98216006aa6bc17502ad535622a8f0ea9a70c8c0a68170a9a30d5407e8194a99f098c1908388a99b1e3c21554cb8066000a9dbc30102a52b2e0e181b7276e1c5a553c1a7034206945658a4b00de2a9aa64c41b0b3e09842e154c7877e155c99b876f0f8d531607783b30dc21dc2a29c56d28a5530e084829d020553061539426a97f00dc0559201297b0184a5dc32d02e152e630093d2a96f130c3105411898210c425645218ade4bf228ec51d0a42148c314833d282152d606584a50b9e1102a59c0d109720462a58c337058a1d4aa57c4ff009615fc0b48b750cc952b607a8126a9570d5c3018686a843159ca1054a9865e19b2a53c4cb05c604aaa52c4cb024d16662cc85c0a94719b42b794a1a5fa19baa4fd31b08e52e4637a811895d7132c3114aaf955e2e440698aea860f15bc336430586b6168a14cc30506ea0c1a14bc29906fa0a5aa4ec12128f906ae10581aa9797518c5c34b0f82622c3a5e4c02b0d452f1e5e48bcb0c4e2f1aa4dc5d9085a526692f87eea92f4d3421654958e8e09daa49d285073d52461c69220a91f24ec49b857b121d4afe2898349257d52361a48678a9170a2ca2f5489853a521e23a9346a90b206433c5483819a13840aa4b35959e2d0409a8b34a90310c4272547f8a82151432581510c9951f60558020a8f705a4a3cd30328ef1aac37c54758b624c140535473841606b2a38c2a704e951be0b88060a8db1aa40fe546ba43a4e8aa34c03b2681519e1c687c2a8cb129c15c546397e604bc590546189461112385c70b035d090e1218596a8bf4904a2ed23104e9516e2a981aca5ab4b541cf407f806601faa2cc17704460262a2bd25b24a92fae1c7922097d348f40d846c58d8a02025aecb6d16ba038c5514be597d22f942c48beaa8ab005497a545385e648ca9e5d3cb0045514615592eaa89f11c41d4544d82ea054a979c19b0632012c979544b82fe1abc29354498f624b82a23c2a9150d51160e281b6a887049c0105277a4ee5082a20c28d035d50fe21884e2a85750ac13b543d838a06b439ac735036d) (q (ReplayFast.packedGroup 6 0x1ab427884ed15ce2b7c336866f0c72177232bc2b10b3204dc09a85e30a3a294c0d181a70342293c1b08ae5082e1a4404f852b070a065c1c085510cae19f43368ae709e20c443ac880d0cc6174c31146578aa214ac1c286208a3b294c0d182b10b3204dc0d381a1026a293c1b08ae5082e096434881a51512027c1c0851d0cde2b9c27883110cae1c2419e88c1034206940d18a890a56065c3ab875b10320b2433b8ad50bde4f4a32bc1a30562166409b81a1026a0e043378ae7062213c452981a7149e0d8457284170d22027c0cb83870bc61d644068aed0cc9178e0d181a11152069454488a50972195a28eca5303460ac42cc8137034e068409a8a4f06c22b9420b82590d2222a40d28a89114a027c0cb85d30bc62b9c27883110cc6205435684bd09722b7c57085e70cea2b4c38482cd0a39178e2f1838114a6068c1588599026e069c0d08135149e0d8457282590d220694544809f032e14b41c3837b15a60c2c1668a830e120cf41b993430d9e209433c858b15a208fc0349303007e0f9410e8adb00922cd2541c1a303420e0433685c91152229431c85df0a91294e2cc82b1026e04d40d081a30a0a1c2445488a50a02195e33a8ae086c30ac42cc8135026e06840d1852d070e17041b085050a061c242cd8adc86c30ac42cc8137026a294c32b81a1034622a4452852d070e17042e2836115ce0c44278868f034e293c0d28a89013e14ac1c281970d5a205433185d315b20054ab3861f004e308c33e853c94a706840d281a31512230625f8ad88caf16640d082b1026e04d40d181a7149e105456c45998cae06842cc88f111ea0ac40d18a5315062304280850516da19d438446578342166447888f5013e068c1c0852d070e1a44346868f180a2dc43848b730b8a195c3374a83834216641589549097e2d92529c1a1034e298420a8b6491830ac40d081a30b322b5c27981a714c255240cb86ad0eb2149c40a928b0f261b4496988c116e2559c5938b6504aa0b3c57148c1856206840d1859915ae04cc27981a714c2552404f82591182174c5298b53059a2b8c5b24a53870a0e0414d48c18342069c53081a315ae23cc1c0951716e619bc2f085e316d62d4c166831515c62bfa2ccc2b12a92068c1c081310b3219bc2f085e3160e2bf406a8c668b330ac409885992a92027c29e81a70346294c2688c23002a2c1232fc3810ade53a22ccc1a703460ac40988a53118222f404f852b070a068429683870b322c342e085c51606166c57b809700da317433e85210c3d16660d182b10262230445e9549013e14ac1c281a106f6069432f8b150cea2c0408280df190619f42cc465f85622a0c1bd868b034e068c0988a53082e096434888c1117a141caa483850342065c1c08387034a2c5433a8b01020a2c2406f82c918f212e463d85ad18ee181c3378c7d0cbe2c3a541c1a3056204c446088bd03420d241a08709162a2c0252bc51329190d861c094a28563295c15889d513ae069456381a31616069c54181a116de027c2958385032e0e045548361059e0b241668b9317be2f5cab38b1517e21c2420b8513163e19bc30f94630bde2f9c27f84bf257d2c7e0d28ac703462c2c0d08b6f032e174c2f385e317da518c27c84bd29c1295e15889d513ae06845b7809f03460e0429683870d221a343478c0517e21c24a318639294217121b0c2b1163e2aa41b081a5158e068c58581a71506065c1b98a5717cd088601f8220963f27544eb81a116de068c1a483410e122c545ef4aa983460ac458581a116de0e0418a831d17ae2c6ca314a578dd61b3c25f8ae286c3069c541825504b22e4cab38bf08563068455482b1025e0d8425f8b7a8ceb14ac1c2837b0bfa166631084d7aaa6187a1b0c1a1056204bc48181a714d624141878aa9013e065c0d18361165e004c12a82cf09ae1c242cc8b850d22105c33a8337162a2d8a33ac2cf04aa004c1b9874b0d9e295a2ccc1a7034229ac0cb852d070e17042cd8b031702025c5a8840d17ee0ce4600956289af2aa416781a7034204bc535825500260c3c0cb852d070e1a3419e874b26860dcc0b088250d9e02a428b84170cf22e142c385c086c30684158812f1206069c53589051552027c0cb81a30702135c2cc836105920b345b18b5b2ace2e1420b8b150e1219d42f786011706142c33b88230d5a2f2c58dc5e30cdd19d60d081a3025e24144818b150e12069c5358417061e14ac1c28197264618849e98bcb170e14f42a885d319ca198c40988150fc21ab433a9508962b14ac1c2837b0bfe1884aa993d28b330bbc2cc4b038a5a0e1c2ce85c08b330ac409784d7034e0684535809f032e068c1c0852d070e2c0c125825916a22e142cc85c10b0e167c2ce8b7b17021c24a7484150a1e19b433c8bcb255d2c0e158812f03422aa40d38a6b032e135c18787550dce0dcc3678ae316f52bfe069816b0d2a118a576c57b04322cd2571c015082a047452bc1610151135e0d086912ace2e12158caa9034e06840cb81a307022b8c52b833b05622c8433785e30bc22bfc58d830b059a035425e8c030e962bb4ab38b1f04b21d5437384d702391d2e00982552a36047232bc37b0c724bfcaa942b18cae2aa4158853d013e068c0d38a5709a2308c26bc015162913460d381a500410ac632b852b070a0dec158868b0d0e187c2b785c90ca5) (ReplayFast.packedGroup 6 0xb4351407d80fa4a543de5249a50e4924ac355bb899251f2adcc74504ed56de14594b0ab6b07a40015471851651c2966c22b259956ce2b381fcab63070c922d2452b4d4cf61c7933cab5f122c07755ad8e2a569aad5c45d0ae556a6117869aab4f0a1c0d755a5854e568e0e195a1a48a06baacfc0332441567694a8080aafb0facabe559b8e8a52c2accc38f0f8d1b5601a86d4a86b0e3ca1a55978ace4f0a099c0db02661a8a672c56719c945e62b3820b245d448e8bc854b22e540fe81f82f12245551617882872a8956561438c76ab27115caa05591850e4deaac3c1c52b0d495e92b842ea967159ca59539ba7361cfa7a6cf4d1ea215347bf4f4d8a96153c7a6558f8156007aac6c0ab00bd562e2298f7eab130bc40fe5587854e06e292cc4cd24b154be08480ea81d303a407782c90239526e18787cc9e133c240648ef89e0f042406c4ef79dee032478353518a963dea82fc3bf1a9d31ee83d81c920bd1a9622986a497d30a1c63d87868f8f159c1438ce48f7f54bc06c4761851603622bac42d0f7e526c3c3857517d11b5600186d50f1e10b235ac10b051a115c0e780d92a5e51022abcf611b323fc48d791612362073c1e494d90d661ad438687610f8e4d442ab839cab0702acac1558587824cdaac1d47d15ff2bfc01153c7815600149e39200ab03557c00f557f841600d490e92c495b3164c56c9444a6b348749ac557584be0e22a2dc0052ae9160ea2d8582aafb088c91254e38a6a19f4a718b5ca9b30f240e794d8aaf7120c1d95579806a3c2aabbc03519052f7e002828d17bd55d60559225012655ce1ac8190aae31a7ca7b556f88ae2f5a96cc455077e0e7c96c956aaadb0efc91e92290f5e06b49e485578afa155aab5c483076155a62b39567aa861f0aab2c03516e1558e1328218aabf008c091555b898211baaa9c17100bd554620c83e0aa9f099c1368062864f0c9c10c554b841600d490d55498346069c02f553f898211ca930d4f707824982a94c20b1d99545e21083e08c6719643194585836216143db870e8ebf0e343af4ce5a5c231ee91e937a8aef339463d8576aa07495c2155501aa8653ae2b587c297df00d45f7522f806a0bc491754e985e25512a70c3e100c952e629b94b8a97b0c8c0b854b9892a53f422054b385e248eaa58c2f104ed52be13a94ad81c603625eac52908e52b065ea8b5301c22b02736c6a104ed399e73682f11ccd5296030832d00c5528e2398440a9430d640ca549984be0312a30d4611cc20a1c7565493835e5176a2e8710a91b0d6c34454778cde4a5c32654638f82175aa30c289051a39629add35b0bb11a96144842b0d4a1e1c91e9229036215fc1d04edfa4523b7c1d0544785c2188a9b1c56b26c5508624a83b8a7a752f4031539987820e7a949d29307714d8e2b38edca647131c30d52f385124fda971c49908814afe2b38ecca57b14ec29c800ea55f0e349579280a53307141c69299255e079c0f993d6a55f1f0c910871503ca06b294cc1c5288a4a0438f87170d4648f40f681aca52711d45eb47198e3210aa943c28928e1480e25383b89dbf0a3491e87b1258a15fc9fc4c79851206ba3b1c2a728bd15ce67285730aef0e843b387630e2a1f04a9f81b08ae715dc2b981b118f21762672c38d24821f0c97187c10e2a17642bf81b099072dc43e14c7d89061cda63dc5770ae606c49fc8c798f821c4263bc2f32a89317601a82f118471a8491c4c05838a0efca494c0385e615b491d4c0185e248e25fbc3c10386524a5f9d4990bad2fc617a84d928552fbe2b6922097db15b42b38ede97cf098411c4bdf81b64b140af820100c92f5e1c892988d2b0e3434a47ff8d1a1ffa231c4bd08c523060cf88c08563067c15846c580661b125e5c4c9293d2f1e0cc92be976713f49794b93806a4e625c3c03925792b1e19b8ac6970b00d4aad4b838812553a5c0c19f2a052dee18594b0809b00bc0264b73813e4d8a3f4c4bf0fd12bb620c8aec95c709645714aa9849a2aa25b8c38f00052dbe2b7929a96d30b34a594b63863652ba2d7c4170b5d077e27f951683bb077c1c181dc96bb15bca944b5b819651825a8c2d529592cbe10794209643173494947a589fe1e923aec3530eb92c7e1aa9550962b0cb4aa54b0f86ba1a1a586c35d03292c2e1c7950095d70b8c5754b09898652e2583c2e329492c161a894ea96070f2c1cf4b01801e00840648aff85be049a57ec41d01852bde18f829a95db14a41d383a50a9e11c2573c37907060ada571c417014a4c142d74adf89160ec256cd2730e352b5612d823895a709342d84ac786160b143534aa98b1a16c2541c25d14a70d4c11c46e587060dfc148446381a6047423187930dc91d2e317874a9183096420b92868e970cf433b4709a49a1b4c34946a585121a9421546758ad6480a32fc7bd24124df232bc5cf094211122d7c2590b5d178e33985f88bbb0e4c1f04599a8ee02a228ec01517650d86278862b09bd0ac6167874a82af1204a23409f8342068c0ab8c8b0a560e140d381a103460e0404f82b10b3204dc09a8a4f06c22b9412c841714a614742c385dd0e12197c19e866d0cf22b9c40e882109e20c4440687e10cc616c42e985510c45177628e858714a6068c1588599026e069c0d08135149e0d8457284170d2222a445281970702178c32b95090fca)))) (q (q (ReplayFast.packedGroup 6 0x48bc7b2557f8d4a3b322cac6710b2948a6ab292290d4a11547b242438ad2090aab2c6a50266462a352c5670d4a55fcab25599805e3862abfc133245e4492027c213005a0f6c0b0804f07413afe76085ad1d7d48a61c6957e8f970e34a654583a4520e743e5923d0b05565e10593a0ab27000c9f155658d4a3ce2a59c38d0e5d52be1798278a6f71bbc09d408187d60202998d33107421d9c36c8747295d448e17891f89ef71214a2846a59ef6114c09986a505164deca59874504ea0a9c8919064a6f74dec8484f7b871a04cc7bd84552aca424491a83b7214e0fe4745957fa9964f8e3c793e2aacb3dec22a937aa96711549ebd25f27c54dee143820b2b224d2438986d724be0364071842aa527330c5d952358ac648be22a92928d4b3c5409986a508ea0ee47aa512385121c4c9bd5033854e495280fc22b24dd3ffe116926e9f1b082c6f94f7bab5e3c541c685670f8649d4ac38f269dbf126c1dc4cb1871a567a34ac4e50ca906ae2a791c6826706ac89c8133035641da174c26d04d6008a099c2e9026606ac0e6cfc9019644d2099c1cd0a9e0ba40d5869519620e3c099913c996306ac79c4695835615de7e480c9205d12261a7819085d306ac1c782e91e7207342a7957f035644f2174c1cd0a9e06ac174447ba06603348a342e9871e44f42aa8fff1e7107360d581cd05d24462177c1c527ad0ba617481ab1f92032c89a8f3908a60a342bb42e983563f2489e80cb0192152c89a8f39205e44dc22a83bf073e55943b341cd9ef606ac0e6838f04160ba42aa803524360a3479c42e988a6574c3c38edf1e7107360d5838f196232b489e85670416152c89b83bf1f1a00d4aa186a30d26486c34a87710e6655b416583d907ae0ec40fe81cd091211ec17782e90eb52b662d68ad89fff570492f95928aab155489a4faba27a152c89b4f8d8356155489a913d0a963ce496c91369ef706ac88c4555819a40ba0d5c1ab0aaa42923bdc77b019a032c7c6477ba03e03247d5455583561dec2aa838f1e2a565cac445558aaa153c0d590a899cb0f54900477b835642940d585550a9e1dec1c78f152b2e42a23bdc77b03561f223bdc1ab0aaa153c24190a90ace2f5c22b8f148aab06ac2aa9086835733943bd81ab071e3fd40648c5d20993396672854f0ef6471a672c77b0aaa4592150c56705411edead687c28ef748bc1448ce48b033d3c2a68f7a87871dcc3bd42eda246153c2a691e0835706ac1c783c305da3174359444fa366033482743c3878606ac176952521ed0bb61e181ab0aaa57acaee82ec88970bcc2b69234878706ac7b242eda1f6153c86e42a184164f220d5c38f0f8e48bc144838f1ffe159c10594b324761f0c92087bd0f76517caf682ed05ce1b8438a925d0f6e4834150848317ae32940d5842f0b0255acabd844f0896073428183c30eb54a7609680dd2539516e337864ca7930bc46f9873124713ffe7ff854d1ec548beacc922e99cb0e3c672522f9ffe41662a78f689fff15547a447978eea1e5a2abc557237e15348b445578a96153c8b145558aaa155c85245558ace415c2aa85570f933ea4064901c8aab0e3ca2d8fff006a0bc4935923120b23ffc1c795430f921d9c2b3922f2b560efc9e4857d0aa956ae2ab95e69fff3ffc2ab9589a142033480e545b8ace0e3cab3945aa9b31ce4119545b9ffe57b282bc03517d53ffe2b3855709063c5439bc45517ad155eaf787370aae516ca6c4f979ffe03340658f969fff415c0648ffea9b33fd406591b0a8b7159c10595910e1e48246f993c7a78e03340658f94a78f41240648ff0a66f14243ce4df3806a56222abc0dd2bde0a1c1c785370aae37cc096803505e2550c62e80cf0d4649ac3b887672bd61d1437783bf04e60ec41cf847501ca111c09d84cd087937ce2ab87370d67413406691b08aaf0e3caf782872bbe1cdc2b3820b2b2248bc90d870d0e2600cc90686b30eca155caf095e5019a56aa2abc0dd073215441df94d927924cdc1ea83eb0aae03346f98e7d28b634fa2abc5571c663b249e39224abc3578406695e2abdf1cdc7b28567041657b4917c38f245d57b67b080cd1e0542be0d881eb04ed1cde39b84552b320a1c857838f1fea032436a904ca15f55c4a7b87870f1e48f43a381b103d209da39bc7371eca0e3c8bc95e88e6f3d9424185670d4a1cdcad75001877e55aa77ccf7101963be27ccd001019a032c7cc4fafa15e032c7d74f05a15e03348104ee7abda3c140658ee6abdb04b40668f04a6a34d447c155eba376152c8e355e99e06032477955e7a152152c85155abab563c0aaf2d5ab1ec1578e8d7854b23695786828854b209556be7b4854b1ec5416614582768ca305e4ad7404f8ca2013a800d00101924162aefc02f0412486a8edd16f0a9e476a782cef501923c129efc3eb27bd5776ac381c50e2e48f4ad34f6f9eea152c7b755db851a33927d2cfa50a9e3eca2bac67d0ca904ce146959308ae15d436b8132abb3575479a55938fde1c4cac955d7851a453aaeac2092589574e22994f68e1300b41468708aae30e3cab855d1805e2faaae7c6d30e7957360bc80ee900b09a457e463389b20bd42b288050c65572e22a84531f05562e22a958a8eef1ddc40a55c984ce1712ae3c2f104125482ae2d2d3102d570e1438ddeab83115ca7b55bfa3ee074439487e6ab7b) (q (ReplayFast.packedGroup 6 0xe34abb91cb8ace472ab19c481085558b6b1695f322663d7c84f828729d2468ab16c0350ada5242b0bc56d2325582e26c9192abe7109c227810d227156f60fa81f324dd0436086961ea18306f42af506b871a56f2400cffb0192414a086c80108aa41acb0b838d2be6037415380cf025a0434b0d90c0821b0a9c242842b0f121e3c95091fb0fea1d1c00186bd01d64e740dc85f927ee4ffc0cc833b021a01cc124868d2a320a0c9cb55f3871a582c86087c91e8a1d1c9e650c1889e4302ab3c38d23f14f8e16982b8a74b0d743454801871a160c227906b2c662004af993a5054e514c9f195031f014f8e7b681591ed12006b19906b2be60aa4b168583071a003400595670a920bc4a2993e3100157ceb0b8f6aaa0715acaf953a5890a114ca8193a4ac230094010826903b541aeb08844f071a582c8354159801a002c0ac56358b56164ab19c44f1e3558c6918856b248148be2b5922e8e5f00bc397501f85e2407a5c2c56b170949561549254ac5f484492a501f8552407ab16c44f1e1158ae2b591ceac5315ac7b356279fea03248265625821603aab11d02501923eeab10c4e5013d585eb0b961f889e46c2736c2f31cd9585e2c1800d0016585c2b085490b9a113c8e5561d854e586e14382750e8e3d12b0cc02f1b85585e9179610ac2b15b48dc51cb8ada472a9f1c45324721d1c9f15613845e07fab07c2a72c1d58462278f64ac1f0bcc7ff560d8f32124ab05c2871e8a56d638a8747036256d413b4bf1850e11545f852058ada4812a4ad4951e8948161799204ab270a2c5f852358e8e0bcc13b5027837a569a3dfc7bf035d113e2b395af089d1f1e116820b006a07ea227c44f084e1f1c2aa47638556409a2e3c2a70556440a227d593226a564cb0585c7246a0e34143960d089e158c3b190f4a8bb5174ad3560d8b8e582c91a95930b0600340058287041631dc9a491b905562dbc8db5593ab26171ab05c5770f8f171c91a838d0f8d582638a95908b8f171c79c56078512517a7bbcf7701963bfab01c03102f2580c9354faf8ace082c01a925290033da42e48f6c8b8f3ebc2e3838d1e4e57a42b3924f0f86488493a81ef2739171e4008f6b246a002c2c1800d0a92171c2e68f6d1ed258161448c7690033c9c2b09235071a082c40083b70cbe3d9c1fc8e5c900308b43de87bb25c248248fd923d03f220040dd537b806205e49bd926a9f5f3ebc91a4719a73a121438c56038dba03bab00c2f31ab157fe7fb80c9209d57f67f980c9209557be242950327fd05662b78158a46b3c5491a95ef071a429c1db83f92bfa3a2a91ad2351e2957f6a658f44abf74a340c195f98d5e2092afbc00d001644fc5b7913aa46b48d4af7c5672bdd57d61fc83b6abe71eec15795f1a3f61fe2814c2f3205157bead79588abd70d4434555e785ba52daab3c5612acd409e7ce82a7204d505617882a7045a5052af2c2a724454a9e25384a1019d3ebe1c691788b0704cc2c18faf1ea9160e0998faf254e160c821c0c92081160e09985832bc93e4e7c980c90196410a7c9cf93019a3f92af2cfaf1fc54a9e09992a71f5e4492953cfaf02664a9c8c5557f8516426aab4c73d0f62175a953d545026642447d7cfaf1e724a9c7d785830aed4a9e01a957f254d4f1e253933ea54f4f1cab44b0388aa2c0c9538766abc7071494c557f88aa55faab4cfaf0b063f227e6cfcd019240c29e3c0cb226a3ebe2c18faf2bd255a414393c72bc33d143a382770e2a06c40f5922eaba70d6c2d08688aad33ebc2c187c8a78f3ebc2c193c69f5f55a47b2956905e23ebc7a2874704ee0a1c8524faf8b0655a47d7828705e200d41c68e6cab5f0e34ab35569871a55a2ac9c567245d54567b980cb1df5489e17282789e8b11549f14ce5854e4db2352c2af1e89160ead785830d4a04cc1c68ce52126033480d907523f300d41788f05854e5452672c5830d4a489cad78ce5054e160c352838d0d461d147828ce52b5e0e3435185830d4a159c85095890e8a1ccc17893cd24f247e48558e8b2b26429a672c5830d4a3394913c0352b113396672858320f93c169138f048d3708ac34d55af8b064192ad6c56b2389565e0bc82f12b2d56ae2b59490ab2f08bc2b586c4a6a304cc8484ce58ace524256cc20b03f51c262b395968d67158c56c45838b061acc9a887090d663ce25efc20119c91c2601a845d071a1c2422e828d071a1a8c349872f0e261b4c1ea944101b22f7c0de81090216009467653518d4a1554359c6b30b060e3462e46b3a6a21a94359559389424cfa9a8c5831ede160cad580cd054240927d5c10b01b13dbe1538e5784164c7a2c1c58322723dbc01a8fab071a395c10582ee9f57160c8674e579f56160e7b78583006a0a9c1c686a30e3e1d14ac3959326a20a1c17882728b0743dc7b795ad2a8a395c01a85672b5e04b41c693590b0634641ea83db297e3762ad6d5ad21ed570625083b4ab5b00c4ac9c38d0d461ccc7c6c5671f194a6690894368e570fd429745839f1a082c2c1872a9edf1a94ad68f6f0aaa564caee8f029edf56b435285550d4a0a9c7b7828704ea1cfc8fd95872bc13dbe06686a525323dbaad6d5ab019a4092ad5c6a521e9564e35295e0aaff0e34ac94b019602008aab2c3790431496e1159444a453496c9ca46a5aaca48a4abf86a5076e0fe48e2856b0d4a) (ReplayFast.packedGroup 6 0x67c0cc816f015629040488b6505aa03cc3ae955e96cb067c0cc883f1082003a5a5cb6503c62d2a5a7cb6b03c62d3a5a6cb4d03c62d9a52cc20b041e30b2473c43d006e05ba21ed64714b20074a5d816f00a202dc473843d16930dd40b84b3191c2238c00748f391e223d4007443d85aa4ae40cb8199053a0e241948b3103ca078c47888f311ea2c9c21e8b5296630b540cc88e111c6003c07982b691cf29640b780b7297606640b883750652239c11c8b3091cf29640b79647016e05c41ba82d525720664473823903d22d22473d64714b200740b780b700a2066414e8375047223a459288e511ce2d1c21ec00f035203cc3188c6e857710fc21e85cf057529660cf819914b24a5c5304c8586460bfa52cd4bb0332067c52d81e314ba2a0c52c81710652321452f5647833a067c0cc8a412c8e0cb402b8172ac8f067c0cc819d14822a7494b8aa303c62a7c1a98c8f84be08e2642c1a9190a0bc464756438156590ab22c01f05a64dbab21c355032559060d48c9aaa27108ca89563f873610a465d52df872e4b7ab1ec32905214dbe196838904c64dbab1dc141252f0c8c94b536f84ca007a318d36f0c6158e61948174a5e30b549785593868a060295bc2d1256d4f3e17893cf1be51f4e1c886a28bef1fd424082a90bed19ce22b95928b2f165c33987d28e5f0f6c397473583861cd40d75539aa7210b29f8d0372203458426c916ca1cb407485684d92141437e87b90dd07b6383a403d0f521fe136481247d38c6a201c3e94f299e52437c87284571e493ca688093f11e51440622e8455220158de0c88090ac6b0c2cb14562d8846170ab14c2cb0ea1589e1bf8170aa2709b406146b18d62070ca89801aac47172c22155f386a609841c455ef825603faabbcb6f16420b5c2a68622aad7172c2348440aacf280ca9b857b1401550630b84cb02060404a7bc3550571533614c8301069e0552a56c31f05214ef64c58997075a26829c7d38f07514a1629d93bc873b4a141ce53f992f625042bd897ea743082ca1e539b805658ba998c22d1d55134e371818083e30a9c0f895bd09a51c861e081c30e4118ce1c886328fff142c3ff47c78ace1f1a97ec38f0d45118e27c84628f170e443c548c18d2223021d7c38f075d2f1e3468bc69553102c55452e98a9e4f0294ec7ef2a8149c6116856b24e14a0e16d8292a1e708ac01995e4a18315ac9d041f1a4423c140f895e4a0870bcc8795001872a485a652c2ab25d12416111920a8f4f11547b1421d84c60cbc10e4737871a559c01a92210d5f159c87b46a186420bfa226d2091f190eee0bc89048087113402185770d5e010c22686a1077611544009623090210ac3c7874720864fda357c44d008657a21ddc583001a002c1dd86af25351b56b1a83648d5f010c22695e90ac2519c38a96272b221f22350d5f3089a010c3a0447f9fce0324822444d889a11fc22a8f3888ff11fc01a844d0776160ca48856b2bee2dc424094cc88ff57cc892844d889a00d49339490889b11341438455071a1b52226c38d1e2a45e47b24449806a1a849e64365a3f643040db40e9871a5402021c44908aa03a423f836507761584a7b8789241a400489b925f0f1e4bf4021907688933ce41b2c47f09061124226845529ee55c43c4878724ba1fd491e94ad06ca42aa226cf2708fe03a424183bb054e113422986af25063c52357c00d00163d8c7b485212c51113615395bd2ae11126005800d0b060eec0748561253503a623f84830e6e03a21b2c2ab0bed03a623f8483253a0eec312838d17ae49042999221089a112436e925d0ede3294217957b2ad6140c20483c109be1e9c3cf92d30d5e1d5c074836500ea0602269c2a70f76488491991fb03de06ea23fd5f3224a57cc848962d09a60a1c23f92938e261d1485744d389a657cc84844d3ac5a11541c6828709a511fe22a828726624a74af986d70eca497c06c80db073e10ac087840f08fe038c949934880871fbc38a86d908aa4a741dd8625071a4b14146954127f2036c18d84ff0cca205437d81690086000a97ec00b001a4bf489e52e9a7364ffa7afc5ed04f609d497485f6877755dc1dd8f5f246f3ff406490549ebf0eec8a08f5f246e1154ab894f724ba1e1c91e94ad077642b2a56c38d050e49040f681b0a5070efc0e28720a46f0eec7b64f5fabe60eec84f838d2be60eec7af8455050e585c269d2e117ae517c36994ac877755dc269857705e615b426983bb2aee519c3a3827720870a1c3e44bb3a03603247d34741a0863f8a269c3bb08aa134c2418741246d134eaf792370776134c22a84830e8315845eb44d3abe6134c84846318332067407344d3a46e15841dd84552aee0a1c99882f304ee50ac3a2873d0e82134c36b8765247a4a0c06c80db073e06c43188bb2a46f48dc1dd856d08aa57bc2418bd6abdf57cc89252378776115491b84830ada2f5a91bc3bb08aa55dcaf982f32c6e48dcaf79190a46f0bcc2b695f30b060034005838d164648dc84d563788aa57cc143933104ee50ac3a2873d09a61b5c3b2923d01b2036c1cf8cc303622ece087840f17650eeeabb95e91e7258b4241856d2aee0e3417994530a661ef43e18bd7054a1dbc36f925f2506532c22684492ad6329421783c10776134c318852725a61abc0c080e88c631a343478630ac5b57cc7aa5577ac5a))) (q (ReplayFast.packedGroup 6 0x51456e813d01f617fc57441458336066445288a9033e293c043c087001e03cc583413f8aa2171209ec77300a2066c0cc8ad100a601ecaab80690a4a148c1b1851b0022164407d85ef251a20843c283f102730eb43008ae081f703e41e885510996507207cc2d5075a2b8407c930a81db066c0cc8ad1114a22a40cf8a4f00d21494291837106da0d8c28d855301da074411685b10fb61f9440c87810e9e0f4407d800f010e0fbc56e40fb845a229c16a80f301f62ba433c928d0ada17bc15f8c83069607bc56b40fb86ae17fc15f40ed8aa61c9c392874f0fbe0f4455491f707562b742c383fa80f7014c028852506e2066c0cf8199002201ec07d8a4f2aae0074a898acd15ca154c0768add15fa53b41328ad1159e04e439287df23ee16cc117820f184904e61b8836d03a2074c1158209184903b62a9819f0332066c52785250a4603b4574835702722aa48fb8ad10b0e097c11f413986ae0b543f2874f07a20eb457080f90c060afa076c5530332066c45385250a460dc41b6819d053a162407385b10ada1f943f3874f0e520f440e883ad24821f0c57086dd24ea03e407693951871039e292837106c6146c2c485b100fb509433c407b80a6020c02980510336067c0cc8a4f2aae007405c80b7159a01ec2a885530b8a2b9203dc19b00a20664029819f149e007405b955700f6004403e8a5315a208ac625407d8336066456685250a460dc41b681d10e461c9c39288190e721d3c3ef83d10756100c0cd8199159a229c1f5837106c6146c0cf858723ee2b942cf859b15a22ba41198679006615b403e407b80f6066c0cc805100a6020c98c8ae080f711d41da80510336066407d955715ba0eb4624819f00a206640cd813d00662294454829d00f61b0c36e86ef01ce4be46438ca905e204e2073c19d0332039c639413d8456328207dc05301070d5402cc0f50329014e028819d03360664544835500b206540288059033606740cc8a8929a22a5c437819f147e21c407d800f01062a2c132805315fa2a541da81451521020e0ce819b00a221bc4388199151203ec02c800f004a2a0c54681e3029e2a3a02cc19b033a01440cf8a3f00b22a2c055884080b3066c0ce8051033e28fc055821a80a301640288083027a05ba041c05100b20d54445813f010605cc0c282b6810704fc43a877700a20c8c47188750eee01640ce808901061d7209fc8750eee014402c819d033e534409f837f0646294c43e8afd076a2104168413f80b2222c43a877700a20d540ce8197110205cc1c4813f0c61238e0ce819f1082290a318c43d0c62097c12e801e91171ddc1698024910305040b9475d887a18c6318875d001d21f65228a4303c6291a43ac05104351dde02c83550eed210652c8c9b041230d2028c05906aa01443bbc2d506d303d415b405180b20d540ce819f00a202ac01b8839106a003c07d813d0321014602c8355032e0da405b8051071205b4b21405180b20da405b963b00a2015c1aa819d2c8604f421e8777001e08e43184777a5661d7643d81e310fd18c643e81e3110110f6444888b001d0da602c8355033a065c0cf9645003e290c5418a4503c6291c0a0819285a3067455c8abd156a05161d68cbe80b3067402c8199033e29041b48057153a10f40b6887510e6065c0a28aa303c62a7c0a382d118ca32b455082871929147e196932086d306640ce805910ea21cc21e83690a3e2a7452c877706460ca45518aa103c62a7c3188a8325b61d723bbc43d00b206640ce887510e6051402c8199033a0da428f8a9d14b2067c52081971546078c54f814705a20b4c5508631ac822a6a28fc32d042d0da60cf8199033a0164520826504be2a7454f81e3154610f40cc819d00b221d44398144828f0d4caba405980b24d741b48059087a147c0a3931905aa0664264812702ea03cc1bf832d16622cfc5a28b370076030ca898afd08422d0c59d83b5167215e41d68cc6828f147c1b48059087a051c94f83a90577153c5754147a6320b540cc817506ea0cb447088e3028e0aec318842107d118c60cc8b3f166e2ce45a0963f1679147e16a963d06d2007402c931903321ddc191863116aa2d645a981e3168e53b45ab83b50a3d1dde02c81748c630c8c52c81990c625904593463194b2078cb20819916522c9459694ed076a2cac28fc3ad18620824648436980b24c6416a843d033e0664534863114ba05d41bf832306620ca453083690992049c0cc819f06a6210441f92db04710da60cc819f14be29b4420883f025a147c1b48a670baa051c535862b11ce052e3bb8662828f052c0a3800e91cf147c28d862b08521372318c059033e06640ba832d0646296c0f18a6080b310f416a931911ce2d940cf819900b220fc42092f9028a557c530875d03c6297202cc43d05aa4c644738b6502da065c0cc80ab016e016495c838906a618c447a81e311d118c60cc8b4b169a00e416a829d0c622d3c264812701e64be44798b6783c62392318c199088e0e6c1d28c4716ce239497c93010c612d9e1158c9e8c6331c465d8c47072200cc3184b658072067c0cc8a5b11c2238c59f805925f24c040078b371672051c9f78b41167a0e94b1f48e7887a00e498c82d5033e066402e805714ca20fc4208a6925f2049c2648a63074a4b7c533839b18e232ec24183b9196910f6473843d033a) (q (ReplayFast.packedGroup 6 0x87a04fc09f03a10e062509404813f06940d380212a46557404b821f019a138452887e7013d087e3c58cce83a321d4aae81a5034e008404b8739019a294462687e7013e087c61981d12a91087e0d281a70042306452887e7013a290c1048c96813f025c29581a70342068c29681a5170e2a645268abf008a30ca04bc09f052a313404b8cdd07021b0464580310d2e4a84aa387710a5a0ff404b852b004e12bc6608a51034e06840d2865109162b7c10f8aa7002a008460c4295806e291a04fc3810d8201341c383d10d461c4c04f846905290e1e1e8809f088e0e041c38cc087a300d43944387812e294442083810d8249ac92e842b199d027e1c388e3013d0e1e04b852b004e0e04257804d07264ad427283870a9e04cc6648cab1912324c1508cca870f013429683e5086d0e061c0837b07a2025c1c2852b0c42013401383b928224a7a181c5672b59025e04b804d0a9a14ac1c2854f0c45025e361804d07520e041bd82ff013e0c0c0138385056e069c0d0852d070e5204590823b07720fec04b8027009a54ac36086a30e8a0e141bd82b714a211a4a408725187e30dc621947118b110de21b83a28e4b1f6c29683ff14a2069439287df01ca03845614729805e30aa026c52d07c2013235cc22b245a4df231ac525032e011c120c04b1485065e0d381a3034a14945458049147d013665c8635032e01341ed8cd6832f00fca8f404d8ef2065c528804d2aba149435c80e101be322c1c681a1034600eca418ccf048232ba35cc8090e5114960d181a511022a4a026cc4d2aba0e3491592090d261ae466b820f0a4a013403687289103069c0d28ab7008a2922404c1a70342068c4048adb008a2992404c1a70342068c0258049149d1de631a955d0346319c66b816107b6083c5794729834e06840d18b39159e011c52d4635834e068caae80671865180e10493c8832f065c39c420d9082483a0cbc38106f60c0404f81a103461de418181530a4607446198caf2aba337c4408c4d0ada0bcc528809f2a5613340cb852d0d461ccc3a2880903fa07fca5793ff04ee18d4102820d044608bc3ff86030e52337425083fc94ab08ac4a04a51804e31d2523d55d2a912916aae92ac9483034456446e38dc605f247ac3eb241d23a60e181ae91cf172c22048a9871e222e90881b68f432e3c537801515591dde03c920e8e53069c0d08bc516da01b454047278fa61c7a301c1a70342068c3bb8a7f0c062e6c0228af88c0701b40388b7c83c31e8493c4027995e07840138bf51981148e01d872883c354ac1c78027019606840d280ff053a078226fc2390b511346143945c852b30cc6338cdb2baa325a0f0c6a30e8a09d46338287192d009e01381e119c231a41458381070a0a5429584711946134464c8c1d070a068c1c381a50386076455741e18e4e07844458c6684831e2c35184cd0e8a489c04f41e199b6009e47383ab0d860324474873911ce0eac36181a1034a032407f81010c0609041c281a70a5a0e1c1bd81a50a6a14e429d854f0a9617140ed80270a464b6c11c83fd0b4a0782120c1a1034a1b0c06480ff053a239c1c782411946134460e8c99038654aca1342418342069406480ff0202180c23a829d075614b44548007001200e401d8b6f07fa0f940d381a50c0e00841d3852303c314b41c385c3070a07841bd824109be30fc62a8c0918a22ee40e48b970b122e62473c72711cd23a629581a1034a4fca473d4651981238e1c0837b05fd22a60d081a302a605541729258911706840d280ff29120402440c38d19711dde0d381a10eee2204445804b14b601e4538488b834e06840d18a5100f2293a440c1a1034601240378047159d1dde44080470eed22060d381a314ee012c52a4779800a1de243ac30300761de2438c87117c203845af487181c6037c5bc48418906122c67147e79832042c63347df8a5a0ff40d087db154e2f8c06f8b7e8a47148c65c47db99820fb466c47a1a3fa4e523bcc3030e521ce23bbc1a103462bec0368adc8e9f0e3432f430387020dec181473987020dec18084e3013d1b0e1c0837b0d851ca60d081a307020dec9db4303860613a404f472787020dec06486c28e4b06845528b608e4707642af46ef845650f2361c2ff2c411b061c78cc08c6309c40dd44df834e068426f45b1845606da292c56703f5148e6098c210782331226fcb7709be29f403c8a6289bf069c0d086c087a30bfc04f437185be4c2a1b6c4c902490da615f812686c71884a5b82d1898e110215fc4c50992110211fc269018d074e5a4819283a300e4274414f86ee0dd4148414586aa040c0c7413f8a1e1a3412c8589254904f60818190827318f434340fb8c7a2c3a079c2db024d02c623793b908e1021e820960b230d0216277807b8eb2014e3d084de80a3014c16a805106aa0da2028c07b00a601440cd819f0332293c45488a5010e0214058800e81db0eb41e840b181e60d4c16a82b6810f066c028819900a6067c527801d159a01ec05980b12aae00440768ae5027e021a07cc3ad07e1021e0cc819b00a2014c03d819f149e229445480f9010e2b7207cc13d0f0601440cd819915a2014c0cf8a4f003a2b3403d955700d21494291837106da146c00880fb0ef21ca40e8822d01f20fc207dc3d1027203ea09ec19903360144008805300f6555c29285230ee6) (ReplayFast.packedGroup 6 0x2ce66a29075079241ea59acb35129226cc4e581a9003235146ab82a91a852cd659a8ad7003209c44a581a918f52cd63ad81a9128e09c4547cd5b038a35da3add6011a890c3e57082e105ba0b5c1be8171061e230c45c88ab117622f4457801904e206a46a2430f833a18545708a0905c20b7416b82e305860c3c54780d101a6261c48b89971312262c4a1899b049e0cdc25f84090bc226b434784ff0eb52a3e59b8a8f166a245c4c4898b003234341788d12966f14ec9e04b3580162cd459892b3011203fc59c81a9123a248459b88de9673251c4a488e1166f09c406f812f1f212cd659a81a9128e25244a581b504e200646ad4b35921e078c4904b31922606a44a04a098c2e282421081a0965b0a9c1548efe95af247400c89b494132b8430586150c2e174c005853b05c20b7416b82e305860df41d383b7016212a40818a09110e220c4468891112a2264449839b075a2b5c7ea82a7222d28261db853b074e002c0818a0915fa2ca6579898a95fb2be459580191abe35c468b8d492bba3642504c3b70a760e9c9de8af314122b940ba805715fa2c9c5948b2b923a038c4994b29803206a46a68a8f1a8e4b646a74b2792a60eb44ac4af3936a248c4f589e701c62b7406a8af3151d2c964a580d503522a3a57ecb25075a24b457e8952964b24cc4ac8afd803206a4692487189622bec57c887095f72bec4de80df11fd2bee07080e311dd2be67ea8fe7079634b2438c4b110e2248c4f58add1f4e070c6964af38386342a574c2711dd9282657983ad125a27dc5748a0895e724cc50c89fd15d300641cd846295cb230c46883ad1191233606a80d111992b8617082e300492b7e01f821702ea21ec025886e95bb3ee47e184811f792b6e43b81b510fd2b5e8308f25050e432a568c88329362622187c30f06320c545cf4aaf85a62aba567c26b098a0b7c0d085b503b52b360bf95f90ced2b2634882570ea12b0e2868513145d2afe005800705320d3435e4abd854e259255ccbe70b452ade1dc849d0481053e372814f04752ad616a8aaf86ae0ae2556c9bd075a26d2553c25d04712a961db8aa387e60682550c00b0202504c0834a9f838622a254ec20924ed2a6e00a898a9533104427d80a50cca20343644a9781ae03544374a95883a0182538ca7112852a4e005800713aa04c44794a8f9e1a3c446878f19079607244914a8d84c607620a2c14503252a2e1928300951341f485f828b1e352a064ef859112cd1fb63f68dee94ff3c6c1078dce94fb4d4c84490b308ba3c5a53dc2f114f30bcc82a4a7796ea059a53ac59b0d1129c64aa80d7115d29be7b48287227929b629d8007074601947128e4708ba376a535c321042d29a61438f6494cf00740ec4a6594ca0a1c146914c94cb3dfc1448f3c94c7035408e4a61865e099c10c4a5f9e9e572c7b84a5d94ba0a1caeb4a5d9e7e0a247c14a5b800e0c8410d956300c1296600380651c352946030821a880f101c1f74a4f935a035c50e4a4d84b608ea524c32102b5291eb1882768fdb00fc10787ec948b2dd40ef4a438016001c18f94cc947f28fc71082f11bf128fe17b82f31be1278e1058e0091c70bc470d48818e5638da420c9cd140e18a443a820f108121d64048209218521061058e0a9013392c1798e1a8fdb40843f3c209041637da3efc955009627e23edc9f901a622423bcc045008e253a39cc01102350216281840701091cae10490a48e5323642bf88c68dd30d3ca0046c59dfa3cbc1538f428a3b35946d782a91aed01462a88051181e32340e48c0c847f08fc06880d3098e2e9a11fc4b30a521ba4008823f17861b1434880c5018e00fc0a4850d0a122d040458bbe847f00442598529033a140411f87ed0a4e00fc37e80c72626147453a423f802214a43488bb7177a04d42638019002a2f045c68a7b18be10a411f803918d603340ad46e98966067437485010e52149c348836f176e04d497d47298dfa4b4c989811d059a2e7a374c4b3033a2ed45d58bbb17860b3434892fb023a04b409786e925a62cd43558b8303262efc034808b14f21c9612c80a68d8b2eec00a8a788d874e7c0d046c1830a040235ec15506460c02328c1bb24fa03ba31ac56928ad179639f878926c115d624081330e8a497c9b3452f866205c2295c52b1a8a35541458d0e8a5b34fc6ce8d4b1b420a846b9452b8a5635f41468d128a570a241438d1e8a4b17342b785748a470e9c21bc41906f50f462748444871315341d383df03a10e1e11586c4870b06dc93683b2828f27844f18548804f009c0a3437b804e4e3a17ec0272be50ace01392b6852b009c9b74241804e1caa10fc027299d0836013937083a3009c9c841a7804e4f620d2c02705f9068e01383888343009c29741978bca131c57586230566040a04fc6bd28b24e7204bc4a10771013608082d50255009e04b81a3034e2914013852d07c9009e61981a5034e008460c955d004e06940d3802114a202743f381a7034a14941208196804f06940d38021004e309c6048a51034e0694aae8c37021618d2013c097007606840d18027009a0552013c0970a4614b4266809f0756025c01d81a70342024c1fd83eb14a254ac013852b070a0dec39c84ab056e2c84106404d809a025c066852b0a5a02c43f1409f813e4f84660409f83a2025c0d081a3013e0a5401d951f2906))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c18b89dc96cb146c16e82e316f10a9628d82dd05c60a945b28b79910600644c542a585c60b84012851b0a760b7459c898b054a108c4d4855f0aa6366a152c2e305ba0b840128b391106262c25f899705ae261c29484050a36052c161838306ee213c5bc8255256608ec034858716ee029c30d8b250d8e1b2c36785ef10321b9c3f2811b23ee0a944d4928f0b3a26c25bcc84f132e001c4b18095036a01c467e4b6d87060ddc959823b00d2161ca3a4b6596ca0b8c16b82e10a362dac294814b06fa0ddc5bb861b061e09c45b64b778a7616d42af4b6d96da006450489cb08462d741804b6d8016001c446843d002e0c0441a842316b92d9617182d705c2146c5b5838306ee08ec5b28b6d16ea2ddc5bc887f111a163400b889d084620d25bcc019141225a4211858d13dd2dde449801913c92dd688381cf20d92db617182e10a360e0c1bb823b05ae2dac5b2853b000e157c2118a09012a224c43f883500e23a625b5cad7110d2d9656d81b5003225a25b0c22d12c92d7e2a085b50b4d2d662a085b50b452d5e012852a8a370b8417180250a352d567fc8fa905123f2228dc51b05ba0b8448b8b39829614aa307c843003e24b443b891d0016001c07f88df0126037c0378cf88a370b8417182dd122e0b5c1be83770a362d5459c860f10ee2c14496819d123a1514005853b076e248c25f80151086108c2108937124e0e9c3488b3b04e2248417f8301025a189404289350c920544270860501fe12aa59cc2e105c621dc5aa851b029614ec30d855f1246108c59c4b558a36068257ecfc709023f2a30bc78507dd146e00882e105c621dc005853b05ae130c263861902062cac49183b907522bf41e083c91fb5072e7e98fb5051240520a5c2e105c6185c0a581cb10ee146c0d08b05883a1856421860b802a248a28dc14b0c2e068420e81cb05c2052c570837d0706106c20c82190443249c49b8843000e018c48780490afa33ca0e5c14b15c2182c30a861705ba0b5c17182c306fa0e0c28d81a1080a107420d81cb14122d545048b2510a226d44e28255097e154c6a781a9050e251c11092f495bf0a1c6a749ed85560a9c6b549a793da34c228ec9a70a3a27b669281c51a4d269e18785191f4222460e78fbe8a33070c28c451b930e220c0d0841d083628244c589a90aa614720e5c14b083210741718adf1121052e30586170a8a14ec17082dd06ee052c0e5892d0a1e1424281893f1266146c49a41cb8c2e052c30585450a760b741bb81cb132e143c2848503136226844d3851b8d0e18ec2f68431076e12a20e5c37705860b8c16b82dd05c2174c30a860b15c2052c0e5851b160a143c4f64b0596aa26e24f6c14b0a06142416b82e10c2a182c30b837705860b8c16e85d315c2072c28d83b716aa151429d89c1139226f434384a90c76226e21885ec8a37006418789e50a1e140c56b89f513da09c458289ca8a33072415490ba861f31ec0e181cf21a5072e28d85190a2a002c0038887110621dc449850f0a06228c44d8687160a18ec312843d113e09c419b830b164a198c63d881703964d0a0a5c2e105c6052c43b82dd11060c3c41a82d7110e2b84305861516a62d565478b2496a7005c4464b4f9e1a072478c4adf85c60b8443b82dd1106001c1be838307aa2d3c2f0889515be086443d8063035205d454b8dce969f20d41be8383113e2d3c10c887a969f0f540038201035201242bf80631c0921064a7884114052d1e4e089a704e227525a0c1c51a952a3e54782a9168e355a547cd43050e34420a5c30f15c2182c30a861705c20b7416b83b702962cdc54789b5124628245a0851d169607146a24a8f951e006459cc01510852a3e1db8b4116962ce46bf8d711aea2a3c24084a912652d2e5a58b4f168e0a1c48e81c51a352d3e6878d491aae353415484810bee17925a5c987122e147415481c51aad2d061db8d5b1abe350c688828709524ef20a5c3b7061e2b84305861505c20b7416b814b16822d2c48e8843002a2d1428e8b4f050e2d1c6884b4f9ade0efc6b84b47850e0aa46904b41930e245c5048b47168a2d345a08d64969b07146ae83bf1abd2d2e5048b47168a0a1c68d8b49838a34425a2cd4920be351a0a5cae10c2a0b8416e82d7136a248c4c58a090296272c1388b25951e35120a5c2dd13160b844918ae10c2a185c1be838306ee0bfc180814b0bc2279c10c8b2482971894096898b0ba6151429d85ed13e211bc18b842709c227b4278814b09b92d0e4968923075a24ca504c01300322152187cae10c16185430b82e105ae0b8c5048b37061e22344438877168617845a281a0968f2ce459d8a8e968b227c2118421113a22442bc855323c6452c15491049687223444a81a10846108444e88910aa60e6c8708d850386422a187c37d070608641874b35862a0592568c4bd097e279a3adc917131622e44cd801915a10c3e50486170c2a2b8459b83b70c161514005854105c20b7416b82e306fa0ddc3ad830f05fe501427094170bc2192c0d084af0d16108c07f81852566169a187c37706fa0b5c16e82e10c2a182c5708a09076e2cdc3ad85450a820c3c27094170bc2194a3adc301166a261c48b8989131600643ad8a8f167e07145a0c2a91b5d2cfe1798d6c966b2cd448e8923124209c459ecb3b1ade35c41df8d769677446c1e483cb222d) (ReplayFast.packedGroup 6 0x249a0416b8d961aac37387ad06de046a0a4c2e10345045e0cd84ff285a1e9208ac4bb07361eca078c5e10c45019e197832b06620df4577819b022e10142948115174e13e41b4806714e6108c20e8421175a2e845d28ba30d220e6c07887ed024e04ac1cc8011003a1eb45c587750aa60f4a078c32f0656045c0338a73174204545d3842117460e6c2118bad0d220c241928b9f06622bbc1b484f9080a066c07885270f561bf43ca81672626117c0968bab084e1392078c32f0656045c0338a73083a05ac5d2406786560cbc5d0837506120df4198832b065e0c945cf8117022a03c40338aef174e13e420281491772059c37c877d047e2e9420c8ba3008e0e6c1ee423f86560cbc0b5c943128a0df41ba816a82930dd4184837d06620cac1978325173e045c08a80f100ce2bbc4a1894500d205245d2816b8a1e14245d884d71751052620c841b17462eb4023947902d5019e5778369174e13e4294806702562acc0a48c0b002a2e820a4c529080a066c29386fd02ce2ee45d08069177e0daa033caef174e13e4202819b0022019c5d686910f5a149c35586fd0e4a05240b3406781362e9c577841f17420e945d180670736011c6ea40f181360dd4184837d173e2bbc1b48ba709f214a4202819b0fda049c095801101e22eb420d841f17420e945d28ba300ce0e6c1cc8047185e08fc29340f18fda0df4294812b0022049c06e8309173e0da45d384f9080a066c34880f1008e2e8c20c8ba1174a0e643ab87ad0dfe1e643ba8abb166603dc5d483ad079a115424743998a1214445d480f7166503c612c8ba709f210144a280a90d924a2c0b4812d025e04d45998bab01ee03c495a4369974e12ec5d0411586620cbc1958aef022e04545d6841f174613f42118a73008e2e842948405064a2e7c1be830906ea2efc11f877f06d20e641ee436986d2045a11fc6fd0da205a4051814980d22ee208ac1170a521014198832f06562bbc0cd837d0d2205245d584f3047e108420c8a7317422e942818115175212dc1d687ab0ee62efc1e6839906d317845ea4115865e0c941958b9f06622bbc0a48bab091a4c4c08b823f08322e94281842114e613cc3488529080a066c4a1894506fa0c241ba85e11776135c23885ef0bf62ec421a84a5067a16241b4813f25820454559448d865e0cac0a48bab022e08fc20c8ba50a0614a44a18325173e25141be83750de620645dd84d70bde1d2c5d8423f822e14a41be85e10c4614a4a4f41498d221784334837d022e14a45dd85ef0bc2188c2028331065e0cac577819b12860c945cf86250c76190431f8bb127120cf42368ba1084e10c45d484b70a1619dc40f88230f361ab424684fd075a2e8c20c8ba4822f0cac197833115de045c27c8ba7023b131c0d0411783420cbc195811717622e8408e8bad08260cc4577832506120dfc1ba84c309962ea4559823f0c761a1c3048668822f068426381a1065e0cac5d0811d175a104c31c833115de0c945cf830906fe0dd4259819b0986132c5d48ab30fda142c3d5852702921b9c37e803f02ce04b40978b330322037408b8011002a031c5394bc189360fea31bc63b17861a1a08ec37f0b8a0dfc2ad8639065e0cac5d08943128a15745c5863717622f042a485c10ade2f0c08e8bc58c2606825e1c6070cd12f06197832b128a250c31b8bb10aba2e2c31c8ba10bb604745dbc60d03410476197832b06622bbc0cd837d06124e2c30f8b57175212cc2638ab30fda142c5d38019059e1f3408e803f0dce2edc3d5463786fe156c1ba8637034118e6195832f128625141bf83750d221a345d68bb10342156c5e086378c1a1a1c31b86390a912f061bf85c48ab7156c2e24bbf802200540958ab2977304b45dc4bbd867606025ddc5e10c3d2ee6097819316652ede197832b06fe1014207841317462eb49fa929f07d12aee5cf833b025e05fc06e8b068fdb1fb455980d3174d1fb606b80d115751f9e3f387ec976b01b412580a69737037c164811a8f3b10a4280879c97330b8c0914b8197021dcc3da4b8f869e0652473ce5b1d5e115422e8ebd11ce3b0a5b6c03724020cb40304b5789960b8c30f4b538be219da07cc50901f12bce2fe938a89af17f426184d682730d4409c4725882e1c92531ca63212e083c6ff4a63841608247174619859a298a308c4c50341146e070811a89af135ca5b4519863e0d340d142dd88ca0682152c5352719052e17082d705c60a944438ad705ba0b5c152898705c6052c1708b56854b0a9428d814b0a760b8416e82e30a320684202841d083600942af851d0a56213c4d486110aa6262a308c2551aca2db40da89628a3b28245a988348a33146c0a58545001614ec17082d705c6184426184c70c32040c01283a908821474579830f0a32042c59cc2ab1e612bce4f68b24854b146c00582d705c60a945798b8f16722b8459281a10c22130c4f68103134d2ce617182e1004a2ce25cbc3830b892ce616b82dd130e2bcc59c4b8f854a18640d04b8d8a56261a5b2cb65277e34da5c3c257049e25725c1c96d1422162c50b4b7fa9e609c45404b7d941e2d1ca79475d8016001c3ae4b6593da0abc6bf4adb95b6221a579c2a503422d94008851b02961514005853b05c20b5c17186110986131c30c83b502060ea4220851900322bca28cc30f110e225428c8f2896f3)) (q (ReplayFast.packedGroup 6 0x13dc27c8b1890af211c58b84ff17fd211e27a84fb09fa2c7241cc2fb0c99118e1ca808b07f90b5e044941a808f011c06bc26b172d011e44b81a109962c6c0128ae9098e0e4c1f095c90012018c42b935d008e035c231886105ad118e01283970726216c46788390ba6246c4958a7d050e313216bc2d70c3a174c41c891b108e21e445682cd08c5216e41c891b108e247c43c88ad058a118e00a846290730e4c1ca861910722d346c24839802e006441c48578012018c0118393072a4d7402380d7126225441cd8b45002e216a06bc023131e2534492885701ae004c44746ad833e1ab2236c5e108d9254649889510352267c1cd899492a3255c1cd8950926324c41cd892a93d3073c5a648cf87260e5459e489784da1712430c60927f9011e01288cf13d2225c4fd899f1262218400c804698930a1c1468fd096531a349604b1b822a2ba61958b1a94bf279c56b89548dfb26c44cb88eb0272258a183cb31035223844b0895302730d1437e4115860e052c3758a610a76045409c81a10986131c265888310f621dc1dc83a9111a009456b41398342052c3758a610016130c2638b29122e24bc52f80d50c12550409c82bd12422cac574891c96530424012853b098e0ea426183b90b7a279c4aa899b15af06a430c45bd8212009429d84c70752130c1dc800b0a8a11040a585bd0c3a550415e8ad700322ca256bc2bd16922c944d380d513da261a2dec109004a14ec26383a90016151426184410bfe18240818c4915223ca44d38987054e2c9208ac30702961bac2a2800b0a7604542de81090eaa0684263860908820ee41d4802514be2a44295899b131629f45a68d852b16369a548c53b075200645dc89e694bf14ec1d4800b0a8a1104530890f122e24bc53e80d50416297a451ca0916911d5626181a08c2b0344069899a8c1f042430a860e8b7b16f43a4c4cb034116f6183814b0dd6220c43b85c504da007c2de851d0a551bae13581da8b7b0454147c60903410456530814b0a8a002c6288c55296e188430e8363096655042e982bd15220faca648b13022a22644418887114621ec43f85f10626091c14787ff193a32cc1438c6c851f161c2de4115857a0ee429d83a914c2067408a89bb12aa28644cd8a2112e2038c189824715ba08b43ff4115833a0af41dc8a61022a28bc4ac89bd134225cc18982c901aa091c3aa86390e920a3a08ac19d057a29842d58c6b01c6251c4b2898713920c4c1238347059a0354346850b06e6045437589b7097a4fd41358ad698d7067415e8add18d6251c4b2898713920c4c1238347059a0354346951c98d731a406a89b112c617c40da8fdf2016531c7f64c69965a3bb2589c2bd13ea279c4c589b5111a27ac06a80e30be23bfa548c54129ca16f230cca41168a0f2c1e09094897b12f430c4a419a8e422c0e4906081af06a468780d71626035454840d781ae29025a4cd1b1692343a633c37f02e931966748cf1038a33aa62fc3a907c1045620784f502291d5634683470ea9316634692a2956312ec25f8ab098ab17849914c5189960b8c3104b9785c2076a5bac3bf1a5521f674381c31a011e862ef8b751ad1177e0e181c51b55156e3d08019002e21f2183c55b06fe19bc5cb83070bbe2dbc2de455b972e0c1c2ad8b6f0b8531361cd8f351ea23d2c1449354989329f453281c51e51311e78b8f7505123cea33dc3430cf530e670495c31c392e5e2e2837f0cd9176e4f18e36860f30e45cb861d0bb615242e285bd06fe0c1a621c68d067a5214b1a4c3f8d1a142c2f892c09873177c2ad83830c3930de321866c986b0d2433b4a45948a05a2619c529095530c620f81a0985f49342ec86d90fe130b61fa83b498570efc4914c27838a5682612c4692c4530861c78532983b0d44344459984a2166244dc5cb0c86226a60cc6e50565304e002805f2a2e0192607c39126652d4e20e8b528ffb15bc5ae85a904c2294a370c6e10ff9303624a81a098134a84a974bf5806e4ec25f3c2af0ca12f8e3e893df24292f862e8839725212f0e29483fc977f05dc23a810696f70c2c1388b7b0e9a0be25dccf29038629f25dac24f06260dca08cc2c901c604625d8c34d043d0ace18f82b2975b142425c819d08120eb45d5c7570f32123a37ac0d1062a2da437a8166975310640d046c38a9a0ee494f83b709821b0a5d3c3950a911a7e34f842a974b0a2cab493f6974709d4ae78faa97430dd41bf8238972300ccb094b8b8f0e497c91e929c96a70234a4c4b398512082498a4b3384ba4ac40ec4aef845a50ea35bc269017d006e35b801a95772aec1df8d40957734f4822472185521c82559c2130b0929ce0aa8b8f02b52516a0390ac873b0f040e1839c8fdb51242eb47b38f5a3fec25191908f5b12842528fe28f5702cc04947a586ba06423cac50b16a51e3613582d303451dfe06984f91722059a2ccd30f008a16623bec67d0ade16923bac415176903e620480f88e97022c58646fd8a2601e42c895fa8c830b7c0ec463f88164fea1f8c40b0b1a2aa43c683f082d313fc18e81688c732cb459c8eea8bf70d6c34344d7aa324bb4a84448d855249121e9c3d31de23d6c7898f3724923d5a1e9d12507a63fa47f582a11f4d0f4e84895dd23110e66a9682e127160ee21b7c34b043d0dae1cb84e2808f011c0688ce686d354249828724847f) (q (ReplayFast.packedGroup 6 0x37408084cb042a2ea44fc85150566199428b89f11456242450984b7075a225c61a4665914a23441598ae5118630d425b88968a2b053464242b38a2a0aca28bc9f90a8215140058605029619341a582b70202132c10a8ba90bde189427f86650567145c285850f056627aa332c5410a8a1934302834b0016052c15b8101099608545d484ff063a066c4fc868d01ba17bc3128a3d0b6e0d2461a881d1046203438381df0cca060c2e980690c461ff409682ff0d420dfc034853b14a64ebc9fc855f027201b40ec801d10b928f647f88fb0eae23da4fcc5410a8a192c0058605029619341a582b70202132c10a8ba901ba17bc517890d147a285c28681990d1e2b5c17f832313f11d5e25b83ad08121d5a56bc68f1752285c0a689f9834223744fa840509fe12dc1d68757ac1a1d5a10ac5450c0a052c2a0864d06960adc06e864b0bde1894330821506fe0bfc096814d159a27e42db896111ba2d8c51e4acd91f2281c2dbcac306922b3210ac54102961514326864b042a16da2bfc57d0afe28da544ca5d15110ef649b89ef12ba2b5c4d442158a8a18142a0864d069608542c3823b0296002c15b8101099606841de81db0b7e529c505841d0045282e5c194310b22163451d42b3941623ec1598a16877b52d400581010c0e2f2a159c4b7178d08562a0814b0a8a1934302834b00160adc08084cb042a0acca5a83bd1796188a60cc5b519110ef62a085450c9a18141a5864b09c20bfc1bf800b02960adc08084cb034203742f7860703b6529c1de823b078e008a1eccedd1b8e0f6c75a43c7883a279447b89f5027225a21ded4fb19110ace159853b074d0ace2a085450c9a18141a5814b056e002c08084cb0a760acc60c9526856715042a2864d0c0a0d2c0a582b70c96002c08084cb0c46323415982fb09c90ace265814b0c4614ec0d18c910abd085600585450c0a052c2a0864d06960adc08084cb01ba192c2f7862507b2174c1e38215056623e45618c868567174c330800705660bfc096814d00ca13ec1de8c8313f323844848b6311490ace29d8545063e02c42f6421587b20f1c2a286070ba60acc2a0814b0c9a192c302834b0cc2002c15b8101099617bc003862509c252d40d082ff0bce534c202837f061201942df81db18f60ef427d8c8311c2242446f88a511d6241c02581a90aa608521ecc53b074e15040a585450c9a18141a5800b056e0404265847300161514302814b0a8219341a582b70202132c31182b30a760e9c3258661053a17bc0038625088232342af895119224ae40ec8065108e007464983d91402104c4fc4c93a23e42348bf8b391c4d0f661cd83d914420d1c4b84c918996052c31181d5294d32362db85bb034116de0d284e4856715040a585450c9a18141a5800b056e04042658c8d0b6e0aca646c14b0a82151432686050696002c15b810109960f1c31185b78b6e3224645c5b5034132263be8b5d04722cf61fb81a08b6f14ec2db855f04ba1df21e3c14b0a821514326864b0c0a0d2c33082b701ba17bc30383c68cc31a840a68a5a878f174c1dc853b074e15042a2864b0c9a18943308ac3190e2cf425b8a2b12b215fc8ac83c722e5321e5038a030692295c40e8823101a1c1c0ef817f118e04b46424b3d9906534c27d46618a760e9c470890911fe243447c857f096e142c65e86608567002c2a2860502961504326834b056e040426586230ba60ee42f780070c4a2cf40d181db25720acc184832100ca31ec27d83bd19062384452890914c6012c2bf83bf1c81320e207819915862f1c4b08a3d0afe19821dec3b9077a12dc531895889f713ec27e88d898f723e450389271322253c0cc8ac306920b2c1278c58967b002c2a2860502961504326834b056e040426581a10b721df412f825d0046529a549c3db13c6319400b884893f327e447c8b3d140d215e5498135025e240a1ecc40f0736286442f88fd1436288425b819f0a1a30d442b882107b21f842d74c758122100a639c01103ba2e6428e8b0510ed31c630c8c71039e070c8704c71968a3612637c35b069a19325a2cb4d168931b61a78151032531ae2c680711cbd31560da858d1d3d0fc61d683f0989b0d2c15c4bff86ba02625ecc509101a21e25e2c51d134d2ebe1558f5e969f3ac40218ec8969333f46b483ed1abd247e5a4891f169d2e7e46b8ae5118622cc464858d0aa6466259ec4bb178d2ca60bb847515f60394443475991ba22cc09c88c88cc31a3c20784fb0eb220343304879833e12dc43c45c3978a170a58ec485055e26f22d9c253082616ca520c019148236140e28d5c96373e7c33e8f9a96334d6c13b4b17a62248e257ccdbb041e3a3a2cbc5690b2d2b6661c828b0512373a4fdc5ff29cd267e2e78444932b525c96242db85b64fba4c7c5532b7d255e01b80ab2c6d254612e83530475048e16f8122929b184c3068398926300cc56c459387da50dc118871b24e6164a495c02917d5249604995730129247e0e181cf1e55246e859828b20f1216e778885b1dfd223e4478efd1fba1154801488f911e3bd422e8fd8919f073c53248ad9f663e8c1458ee8912f207c3cd8492911f115c2298eee820b041408180c9032519ee2f8867a86230c445d7830d17b10c4618d831706222e7a43cc4150eb121861d68af890b7120477a48578a162ca2423c84710ae) (ReplayFast.packedGroup 6 0x21cc57d84b90592046408d8fc31f6a070c14388df11d60b64a564051804e243402888fd04fa0a3c15988ff0c4a0af447783430f2a20942f8868d05b623ac1b782bd11de0b1463f8fc31f6a0a049a18225040606fc47288e111be0b7c5d8436f91fe0af447785f1054e41c4183c2870c710ace47f82bd11de17c489f428f91fe1894486802704fa0af447783430f2a20942f8805111fa1a342a2800b000e150432688f3051e2bec43982db11d60c2c16282711966436c8409343048a080c0df88e111be2984320801d120e096441f428f8016001c47982bd11de3f4c13888eb0bd60a5a13ec05111fa009c2a2800b0a82041c08082d5099231345dd864c842b29842d24051921a23fc0138545001615042238441042a014432a8903085209f415e9383189909f647f800b020e23bc2f8914922060a9c8024215921a23fc01385450016150432689090296313408388ef0be208542e985d515ee23aa10ac4470a8a14ec10a94ad0bd908568a99111057a405415388ee80a3243400580070c8623cc47f8027029608542f8805111dd085657488eb0016001c32188f30a8a111c22088ff004e085408388ef04e23f4c8a48483077244c210ac00b000e190c479814b004e014615e82b915420dd41bc88e50432078c47040278a8a002c29d80070c4a17bc302814b042a2ba4013805111fe2434475850b0d1a09f422088fd096a0a3c32188f3067a0ea433b881f10461b9c15984cb0c1a1824080887314fa3ca457384bd0386076c46f42b39752068447c8405083a13d4356883e851f12d4486850b0a8a1504312865512060c941a582ff09da10a415b812d09ba037432d87a284fb009c10a84c70bc214ec5d4813983420e9c5ea4051804e08540a585450c0a17bc2a3800b0c4a01441a982b701ba0404265828f027209f45d482b314424ad409685b68567002c08084cb029617845e580f084fb17bc2a2860502960854028800b06a60adc08084cb051e04e406e85410c4a19544cf832505fe04b42db827c851f10140d041398a8a18140a5805106a60adc06e8199042a17bc2a086250272195419282ff05fa04b42db8a2f146a28ec25a84ed0d221e7209cc00b0a8a111c2208605029601441a982b70202132c06e8ac30332009c10a85ef0c4a190c5d481a10836139409685b7159a28bc4ef8a3b09ea12d419d869128950146013821502961514302800b000e01441ba837f0cce0adc08084cb15d606841dc841d183231d2028c215004e014400383b90272024420e828f0cde0852028c0510ef909f651085e108e104e6201802681cf0e6c63840518836011c303866e804f0854574814b0a8a18142f7800b000e150431283b500a21954192834b05fe0adc09680dd0202132c0d080270b52026407386fd03322b0c2db8a17130a53cc1a2807902fe1bfc3838139127e0b2c13e8a6112c20c1c61e8bb484fb0b2c50b898500f20d142a085a91416145c1408e90827315042d4834b034609141b7878d12c2282c1898c5705663a42073c007013215042d4834b056e03740d183b5120623fc48688fb11d6140447280e729e60d1c2c888df06de1e3413488e1120e20fc189819f00e204fc13e8e90804f001c01382fd01262d7411e40e791f624342028245000e15042d4809911ca0d1c2c8867710421aac3f080e7107e01c40538e9103863a7a073c26d078e47dc4834051842a2ba42a286050bde002c00385410c4a190c028833506f20d4c2d4809901ce23cc47f890d11f623ac472850b0cee164441087e10272237c1248c4318a608ac65341398296076c2a8855d1552241a073c5410b52052c56180e703b2076c00885510aba282c1f88c35103e208441187730fc21c1c09c896d13ca28442098ad2827304e44b98969096e1024076413982722aa44ec43f1958628bc50b898513ea28ec03c83f081cf2b0c0cc85410b522ba4073883313be285c4d8893f130a092403c86652c6a1bfc5de812d025e14bc46e4665987a310462b81a903de19d2073c1990d1a30d441188190e0e039c12b80790b2204e47488e9f1d5626244908281037e0ace13e875084af258c489881d04ae093c4bd8a61128104e603c8591177a0bc475540e7939e265c496896d049258d2028c2150c862ba40a585450c0a17bc31282b701ba0acc02881991586039c332868d069230d441188190e0e060c03487fd047a1d6437e83310346091440e8139139e58d4496481d92ce58d4489466593be26c446e893f06760c2c19882cb0a2e298417e84928a2f285c0cc8b5d14762b2437f818300d201e411e898481cf014410a814b0c4a039c4ef88dd0662068c131825d092725840f1898481cf2b0c2a2860502960adc06e85ef0b6e0d2461a812d10461c1c0c18069150614bc3ac4051842a2ba40a585450c0a17bc00580070c4a23cc47f890d114a23ec475833d0a160cc433b81a31032014446f826304ba2d9c4704051848a1a3419e9635033e0144073883f04da241a159c5450c0a052c15b80dd042a190c2f78625056628bc48689df142e27d4286833b025e0eb425b817f09261e6c38142b38566207428b89cb0cca23da40ec8ff13a6199609785b68a2f002c00384b70a2e23cc47d833d075a225c33b4517896e16dc61a812f103e273c3cd83ad092508560a585450c0a17bc00585410c4a1934325834b056e)))) (q (q (ReplayFast.packedGroup 6 0xcee15e800711de26cc19d89b9283e10744b28851012201b4733433b91de0cec2478e6700f21ab2247c8ef0a1a01a40c189b50e0612dc1d6879b091d190e2f782bd078e0ee40288027000e16dc2f588ef0c86196c240866513721bf404980af14c6086c4a346fd9ce208ac356c06f12ca21441ad8c8e8ccb0af4003941f083a2594048822b1ce1196e2db82bd000e3f944da83ad1372507c20e8965012208ac73a464390560ee43218050878f1d241e34643963a122c0f891268b6f2b742db8485091643aa2dbc5b7236d190624191908bd70aa41578afc8b6f120c878451784d20762278d00505523f2a26dc22d1ced124e00384f0878f0f1c2498bb700a21324005810709b60682278c23b047a097c04944db8a8a002c263929f0c260ee4220885b052e223c4cd8c491159124e02883c70992002c08385450a76052c24981a10c12131c22083a92c22223c0ee83f1125d124e0a584c90016041c2a2853b06c618841dc84c715ba0ea4b0881dd07e2124c4918b3b1a51124e0ee83f1123a21dc4918b65055221c41e08fde87e3269c24983f089932ca457d8872878f052c1e3449383862242230c8e501c221fa1f8c9a71f4207247d643c7804e0d5c0a74307860e07240e78e82862f08ac1179106860f3a340e18e9a85970b2c9988e92859708ac11790d684fb001c13e4051804e002c0288227820e0d5c08082d5029f17fc15c4119829e08ea028c8ff004e052c113867f056e26f408c805084fb02cc048414f817a097401140518296009c113867f056e26f433e88ff00a2274c19d814f1f463edc7e7822d12e608ec526825d04be09844ac893310c6289c1058207058e0714460414f844e052c013867f056e26f402889d311fe09c44d0814f025e58f4468414f80a2274c113814b004e19fc15b89bd04e2268433e800b000e18947dd963d02a62c6c116814f12e5089e0a5805113a6002c00382bd137a089c13e827113420bc4029963d02a509f67e48227857a0c1a08cc0df04f9014e7c782a91f3901460a58053004e18f4515805102322bec44c85d315ee26842ea93ef1431014647f802706a2192451182cb0a0e18f451584f10c4a052c15b89bd068252b44d08317058a1a3c0cc86631016205c37f934303020914034822700a10c1e57d827c80a723fc01383510c92288c165863d1456046402989bc859704b409882ff06462342029c3410a0e13c4312805284af312477641198bfe0af2029c17f00a61c02028c1a3174225ca020c44717ad009e2a2800b0a82009c08c804100a2095c15e89bd05520aac0a582cb13422ba4326864b05ca2bdc26685e708823ef492b827685970af44de82ab05520c1a028c04102320144561802704ae0af41e383f10be2124c16585d30992190c2f089c1137612d421484ed09b61e4423080d5160e221a26dc6250f3e136a264c2bd07e217c4249827b0596174c0a585450a761504312864b0bda271c263812729a62ca444388bb03be57145b444938be2052ca56898687e30af40a585450016272415482ab060e26c457b85e708820ee456e4307860e3e821e3c02704ae0af402085450a82193457483c71392277c13889b0878f046401382570a8215141dc864d15d2014400585f1059617842208b07057a26ec4c38b29110e035442d42cb82960af42a2800b0a762d5c30f8b29098e0ea4220888f1375095e02080511586009c2a2800b0a82189406e8aa1020e040416a8c4d0572193419a837506f2086462883c705962ba412b898885970f1c0cc827b04ae259c4a4824706260fc452b8c5910460b2c38389212a0a076400e885287e3259c2c38a810b16273c9d689d884af1a342a8819905e205fc38286ff0e0e1aac3f088230cf20fc412b894103b200742ae801112d2212c4bd85b304a2105410780a887e3161c0f185910b16254c9d6895c878f124c4ef436f86de0a1c1448f5a86df55fc7894215988e246c1438c468083009c028819915860464020821506de2a840058101020e0a7416a8c4d05720dd41bc85410a8a1934240838f001618942658ae9177611048a1821920f24344105856712c225244a08943045a08946218bfc86df122c7e4421587724492020c119004e1514005854100820dbc5508107020225cc16a8c4d0c9a274c1dc90cd03c608b44ac821522590dbe15e89bd07720b067e382af2199010602880270016010416082f989960402160c2bd137a132c44c80df1f910106160802715423f2401382c115420af44de80412566014406f812711310b060208a2f0232014456180270c4a25cc160807305f10b061a48e93045a295c41187070306037415782c085f301443bb897280830dbc0348051145e0d2456185450a82189401a95190e021c14383874d0d56208c33c8587078e010411d834d18de274c57482f906162682020c25f04b609844318959144e010498143c780a228bc1a48ac30c4a01a4a8c8707104619e42c38007013202444b9858b144e09b49d6436f800e0dbc47a809886df04640138aa1057a26f486782db855e3f22159c4230b45046608c8027227d0a3e01a880e8503039417889d28233009c005805102320a740838ffb01be039413ecb07113104660138119239242ac10593148233009c85582871ed50146013862511fe243413e82bd11de0d0c2f88795103e1b9c14782b300a2) (q (ReplayFast.packedGroup 6 0x1f9e10d8779134e257c4ee857f11c61f9a4d3c21b0ef213ec18e881f12ba25244d3857911c5207e128857f15311be610d884b10a6078c424412f804e05a41dc80fb0cfa100c0478007083a1064030821b11fa1894096818511ea1be4097881e934f257445788338ef251ea40fc625000e018410d8833029607745cc81d90c0e500c40f8a890a564fe44c7c1e31207212400a887a8df3107420c853b0abe008c639822082d303ec0a588fd0bde009c1ae816908420f1c586810501ba1bdc49b8933124e24b449188ab0d22142427d819b0ead1bde1348a66878f0ee405a80b3015e076410d889682d30ee4013835d01f619f44848007012a53c40968027000e0ee41ae80fb0cfa23f4484809529e250140a58529080a1894481801100460f1c0d181db06121544303829708e20ccc4c7821b007e059437b86f90ee61aac0b4886310ba2154076c4b701d905a60548259049625ea0b2c16502d2293a4c7c83b1192235c45980710b1a0da21e3c02302960ee42948007048a075413186e50c46017c1e385d3033e207447f868f121a291427f81df008a20344ac88799296142443c490d915e2b945314909847608f4526825d17ea225a481c14b004e0d742948007012a2c34095810491ff28ac4af87a313e123f607d867d004e0d7429480070836108c4488095161a052c2ff810504fa04aa47ac5450a7615044a5814711862d8c4f84815800e108c20d8095083e14ec1d3854107721514aa7826704d616ec3d594fb112e22944a5814713ca20544b448a5802e18645a68d9a912f24cc487892d0f46248a448c261047521c604a8b0c81f7052c07d486b809215f45714861925a03e4491485b8282194a41fc95d0af2257a40bc423107d2056024807113c637123d5c8631092217442a87a3875a298a3c6c2df00420772113c00b0206218c4288843106a038c1f840fb804e4e942c3835d0c4a0ae43c685b5107e1bec2e980fb29e201a41fb867f0346199c21285510772101429d855f03b2004411392a902de0ca4191803f078e0da40518a27142227bc363878101f10f1e431885110d221ac42e885310aa212442783ad0af609c48954227878e089c434883b10d6217442a8691033613fc0ef8509096e50b2113c36911ae28dc50889ef09fe077c3478bd8841b20ec522886a81f7009c9d2878d06ba16d441f853b0a8203ec20c85a70abe097411c8185044d03ee01393a50f1a0d742da883f000e03ec10681a30e530cb4528420d84c62dda07dc027274a1e3437d835d0b6a20fc96180fb0286319c1064205936e28044e68817132103ee01393a50f1a1bec2e9835d01f6081237dc5b50a524a12102c00700ca16d4a02812d004e20fc2a885870772101431283c70f5608141b388c7107622bc39487a286cf29140ef877910264d944344205825a16d42a885870a521894122836703460694199861f0bce211c3318813102a1f8437d885b02d21de4102884890b7235ca84883a907f150420e879b0112169a07dc00b000e03ec31d815a8f5728dc4358a030f56257a3d1ca6300921e8a419c9dd139a22f45b18948903f26b44c8894316c622e240ec9b91422273c4cb88178d22202e19b8b7a8fbb008c095479584b206d416387948f5701242be8a630f4739242408e3e8f37150420e8c8f0b4d1e5600b898e8f1b14a4310477585465582203c40709de4e4a3a6c01106d11bb61fb80070a82025421185a68cff0fdc0038235016a02521e3ca2710c628aca8488d10fba20340ef42278a76157c0ec812f960e0082028c1df09fe29da013c051025e089c01382bd1ff62c1c2644119800e09740ec87ab0471009e0a58227078e0ee402880270cfe19f42ff81190e9a1dd4376878d0f23097411d478d8d5a100a376c4930d5a1bb447d896d14221a44126878d10ba01b426dc4db1cd51e364dc896d067e066413489e503b2068c25b8011003a0c244498b9b0592546a376c4930d5a1014739877704d207640ed81a3002200742a883090f1a01e44b2896910fe12dc07686ed17351e3647788e5120e21cc19f824d0b1a067416492888eef1ddc4728071107d1dde03c806f10951dd611383c700a20ee401385ff02321d343ba8b0700491dd629d8b990eea108420e855f074e0fc4491886112591dd629d855f178a21dc42189230c1e005420c8d311a5a0e9c5ba474d8836108c13e8b990dfa183c28e8d2e8c1f183c43b46fd82961dd213ec423029653ec98b86ea8233009c2ff867d0cfe052c11383c7077201442648b990022046413e86fd003a1d343bac55d0dd51d363a688e511ee20fc483840311f616341d680711d811d360728965138a26d4428806d0eea1b1c3c0874d080626e23a6c58d01f11bf613e8011080a1bf4a7d874d01ca25944e28023136a107425b8553137203b496e8aa88eb33a640e28e908e9b23bc47281b5120e14ec47b855f0aa60c5c74d47018d02068c05e80228dfb247407288de8d5b001c048841d0131089e013800b044d1996024865b802e3192321c4f309de231a19dc58d00e23b3a160cb9f115504be013800b0bde04bc0838ab5020104be2f783c707720144013854500160af43218427280a4ecc220864906761324245865b0cca0b0481688ef136604bc45d4665855623bc4d988bb025e410232dc17106fa4fba19dc5ef06763eec247c2a91f91) (ReplayFast.packedGroup 6 0x251c2f88e4f0fc216244068952809712f4025894e90b715142a0881d02e6199c191864c907f14ec003806300c20cb440fc21904c6157a408c085004e001c408821b00c20cb40b8881d8a8a15040a181410ca920462128027010a204c1dc8403004e052c1aa82b701ea008429d8541057202142a281851022181c2af81d906fe51da408c02103ba2042409c14b0a52151429d85410b4a168c1fb8359083a08e456a819504ba157c01186210c0a03d4408c7b50eaf1074011875710ed2036047823c901727d44f787e78b1625a23f0c96112ba162c4a047dda2a2431c8d38f870fb70a1c9de479186b2193a07dc3590f21021607d85ff01091ed628e87a39b362d046b045df9aa6177c6b4475788321be658282208d1f226444687a310f5199611e891f108624dc4898c6b12590cde0058007066d1376593894a866f18ec31e815a83bf22bc4a180d110f5066e49b857d121d045e2bf8a88809712f402588ae810b009c1ae85290016001c0a581170c7618f4042815b29e204f40ef802706ba002c00381170c7618f4042815b027a2ba40a588fd0a52189426e819b065e1d5c0d1419b866e199420c88c910ba28444e789b9141e265c0cd82510d2204d4405433792ba251c45789491092250c4ad869104b20cdc0cd813516f51996003805f097a176a26ec02706ba002c00381170c7618f4042815b027a53c407d814b0cfa14a41f58095047609743ee44bd897a011433244bd9076012446344798bb6083c395433b94fe08241058dda810b045c31d80fb15d218f40a588fd0cfa009c1ae83b90c4a0cc40d1824508f208f4a788403025a2df426e8691097a099427d86f929e62c543478779033e0814042833b12e612d44b8477990a209c4429468f9342213c4c8899b096a067c04244bd877203ec33e88fd022e18f4574847909ba100c01394f1025a0d7411e814b0662068c1228625097a09a427d86f90ef219bc303868f109e4ef44b180711d7d1de631288fd022e18f42a280fb15d2052c013835d0662068c122863b077219f423c840329e204b40058445047a2df425e82690df213ec34789a1277a266c21491948df321740cf881c8d1f14ec1d4823d001653cc37c8271137a21444da89650d1e26ea37cc53b0752002c42989d312ce272c4e8868f80e20eb447344dd880628444e289d9135209c4a7944bd82960d7419881a304de02ec0ba447981f6052c013835d022e0cc40d182450c762ba431e88fd0cfa0ee420280070c4a01a405a852f025a061427d8175160e00fc337860708f2106402e83df012a008412e8227077a067c05286cb0d561b9c27f891f0a3a2c9426e93bd14be12f41438619111913766ca8d930b5a364223cc0b500d209140a583b9080a001c0318a4d04c60a5404a822718e6067c05382050d8e1aac368879f09fe0fc40738b25168e140427784dd090611e460a852689ff24dc48e8921122e1a4456344fb8bc219ba073c53b074627f44f580e7143108361e081c321d9045e07d867d004e0d7408b812f29e2083427d80af02dd13ee00384fb00c605ba27dc0070832025423bd6270475083601394bb025f15142a0814310b5045e07d814b11fa19f42f7802706ba0ee4294800b0a76001c3128117037a04bc23b8a4d043600fc030841d015e157c5cf8b0d0c46066c06e85d3041a28ac51b8a03142627c434884fb0df111de312802701f619f447e8117025e06f429d800700ca11dc20e855f09fe198c3bc866580962162331c1bd004614ec2af86490afe2a1432d88588aff15fc41f46499c2638140e18cf289ff06f4011800700ca20ec45788c70cca230a025c7790096212223bc625004e03ec33e88fd022e04bc0038065037a052c1dc8529001614ec212855f02d22434311831d09fe174c331881110261dcc3f0820d0c92004405994f1025a501447a80b10fbe1a3c5008477129d1a3e5b18b270f691926312800b004e03ec0a5867d11fa045c09784250772001c0328169121a14a40de853b0abe188c2e9820d074e0d7448f812b02c204f447a940518e202c43ed839b0fbd11de025857b265a2782106c35d0a52291409694f1027a077e059812a825f06f40a583b90a52101429d8007083210842af80230c46174c0978b8700be1eac48681690d1e13fc0ef8813101a1aac1068045015204ac28e420d92b221e44a9412f837a14ec2af835d000e293410d8095173e00fca78812d148a083451b8a1313e2271c4bf858d0f29045e003812f0c9203ec0a588fd0cfa17bc013835d077214a4312811708321084484809529e22c3408281a501ba11dc02f875784c61f7223bc3b9043624343d5819b02d21a3c27f847712b2254c4a586f98a121d5a23bc0450bb505a610d88ff1425045e0058545088a052c1dc8405000e296c03286f902d2216450089fd1406231c4ff95370d2215ec3bc850114c638fc23b811682d3052c00380650df20ee40b487e7080601a4047881f115e2364128857f00920c6c54c481f8ef2207c4ae895f04b215e418e8a98903f09442bf83191c8a384c54c822d12fd1f9e0a5800700ca109437cc35d077210741e38897161a041400e86b682d320ec424804b0bb504be47e80fb0cfa0ee401380070c4a05a420c841d00c2100c034808f025e1be44e6896b03c654da37cc00700c2086c37c87e7115e2bc446c8049103d))) (q (ReplayFast.packedGroup 6 0x21dc59586f482cb0dfc0a5814f00b206842658051004e06240638169066e086ca3e81d9000e14ec26383a907c20184044803f2a7a0c240c282b700d20ed4a02812d0b8a4fb45db85870f4214ec2a285ed043a18540b286f30f020ccc4de8a2b143226842ea86c486671f344dc80f91369087646887cd11750146013805102d30cc409740518a7601640d084c707520f8417d8309018e132c1da812d000e189419b8065066605a4347890d052e174c522805101a61f7a063c53b00b2068426383a90996009c0a781890296061415b83b5280a15140038541103a1814a3f8ae910720dfc1978667064a18741f08065018e15742d1823b14160872063c3b5000e01943478025112e031c1678a91009614ac3ad483980b206840a581a310222ba426384cb0cde184cb0887fc9023001c132825b01291ff60ee83b517ea225c347881112191f762a285410cce20e2133c5450a82298413381a50c991e762f58ded054e387a23bc0070a8208d49f2414f80b2068426584770296009c1ae800b161a053c081455b89da1e7223bc0590342052c01385470a8a20742ad86050c121ff4265860d098e584414b87dd022a4cac23b47dd83ba08f41da8a0b0582170c48f8f2d0fb6397a2e1c4dd0c2a220a2adc8cd004e2074a0280590342052c2a2854129ee233c0ca8b8f06ea0de41ac864d0996156c02c811c8ab7068446782910a8216a41da853b000e0ea43ee8b131416298437e85c307c25534012883f00ca012c67a822d0ab5233e005889e919b009c40e940500b206840a585450a8217bc46681510c9a53dc0d084cb0bde0ed400585410206065457484c706f20d641e385a909ba233c5058f2d1df62c747b948cf8342131c26e853b0752002c081800714c21bf42e183e12a9a311c41f806500962c746e648cd8bde002c003815b14e6313444fc4cb020522562a085a3047a0c0c5058f2d1cbe3d0415481e08c171474421860b10ed224e00c8619119e220a42fcb3b061e248a41fcf2913a225540f18970902b2254497801310bd204630a891e8fb708ac48946f590ee24cc48b86f511551f361da85b70bd6038c7f68fb51fa61f6c63447a191322b6c2db457b913a21ec2bd889e8cc3066c49344dd952e233444a43c79342261c042c5eb0b6d01660a583c70846016401087a1083e001c20d80850772009c0ec84dd0cc22984031868f10b6225c504804b19dd198626e85d3078e1e8421180590042076420f8541000e106c04283b9004e1514312864d0c9611dc1a785150cc22d64030804b121a1a3c0b488971412291432488a319da33a406894e889bb0f1c3d0842300b200840ec841f0a760e9c2a080850a52151c2a2800b09ba193432581a508e64ad226ec4230042107c29d83a708360ee40038a610cde4dd4031830906621a3c44b804b121a0b3c50487cd17aa14ac4cd4059878e1e84211841b010a14a40138545000e052c26e88110cde0dd457585b50476025402c86050c3d204626e83c70846106c042802708ee2d6457544dd82960f1c3d085410836108c04280270a8e151400584dd0c9a192c23b81a516b24ad437594fb183d13760a583c70f420214013866709b91e86130881489bb150420d81a306b216a42df855d0a5253ec09544778a8a1504326834f09b90f1e04283b90a52009c005853b0296204c23b8421083a1e441d38a0b078e2ba43d0855f0dee09a40ec80b301720514a02881d08da087610e890d0d1e18547b3468f8d1e224a3d0c3c7010a009c40984770f221074505814b077214a42a286210c4618143338355056e03d40d1961104ca02ec13485df112d0f1e0428027102611dc3c8841d1416052c2a2853b0a8219343258c6d078e02cc37cc1bd0ccb157c2efc7a10bbe41b40e490b688ef009c0428813029614a42a280070a8211dc2a886210c0a0d5415b80f50cca2044326864b09ba145433080610096584433181dd0df221da408c665004e0214294814b08ee154431185450c4218141aa82b710260ee407886671022061420184249023021401385470a8a002c2a0940d256a1952332c027010a14a40a584770aa2188c2a286210c0a0d5415b80f510260ee429d8007083258440ee84dd15d203c433383a90346204412d8b15012a0b043328615111a20d443b80171689204629d83a90aa2077400383bd04de08f40c295530a5e225c486891f0aa6185444644dd8a8a001c2a0864d0c960544636940d012a12f61bf823a88ef12f420c8027010a204c0a5853b000e137423b805f0c7e1eac526855f141646f23d5c5450a82087c131864d065e068a31fc3752ac911de20c8085004e001c40e8477012a074a23bc027010a2074409835908ed137625e8419004e0214409814b077214a42a2853b04361eac26e863f06b203ec2af8023112e1884311860510b60adc48680f5008a14744b0895d12a616246d5463f804e0ee40428813097a106426e821b0f56001c04a863f008a243440e817306ea064a31fca0b12c225644ae8953129625042858259164e01c431f44dd8436204407d8a0b1c62236426e4811843614ec2af8023112e380c67881c31c2112f601380851026052c294854510221814310861f107e216c25e48d99c0e082c72244bd8436012c2ed84bc918f15f4503858b12d521e67248e131c360aa45b044bd8a8a18144b0895912ba) (q (ReplayFast.packedGroup 6 0x9c29d827b0982068420f83a708e6009c2a080070982068420d94810a8a1784329864b069e53fc168859d012909ee199833b0059077e068837f281a009c1bc8193005a15142a084c3034219fc168864d0cde1784054c333067500b610d80a901a2008407e8947129621244578903097e00b413d829703be034c2f3895483bf34346898d0f29d23472016c8af03be250c68e8d0d19ce34446898d0f18160c542b3802d054609c4158869c8153034407e8887066e223441a841510de0084056804506ce13ec43b851d058e02a227dc2d90dca07621b3c83510de01141008021110616f428e887706ce13760a581d886cf0dfc12e940d0eb9034601080fd025a052c10e80d1110e20d44378883058a0c541b3820104a201142de851d10ee1bf40ec81dd04ba22741bf855110fe1a4419f87f711820ccc27d857a86cf034419bc21b10f5034610e80270986008407e80d1066e51fc1b384ff0bc20ccc26e44ff8296008429d862309fe2984546855e89ff00844a58943120614aa26ec60704360774451890e86cf009c261814b025a03f45dd941715a2086c2568947128622bc4aa80dd05920c543bf4337804e130c0d08405029604b42a2853b0c4a17f41ae8af305a20cdc31085d30b0e2a942f6855116ee16d42548a8d03b211a4457895f048a0f9c1b3421d804e130c0a5829715d20a442f3947f06ea505c0b3c5fd05a22a9425440d189860684202814b004202b4068898b130e22e4427821d05920114054cc07015103460a5812d0042149406888c3008a2152068c4c3034208040258419083e0c4c1668405015a13fc25f80d1002a011426e84f9151e232446b82a3055217f409f88dc81a30c4c096883b10d2217406886910a2e1de40a8886709e6140c95581668a4b0c4c16680210b3213fc2de8019002a210c41d81d901a2091429245bd89ba33a41438ce68b330c4c16689b51186215406882510a4b30a428b8dd105461fda28bcdd304123c3a27fc88710a222ec4c380d10fd113e66a1820919d513766a2820919d902a618c8251008a02a4675877519d911de1268259109510464a9895d0b1225821dec21b1b8e236452a8e14866713742e188b885a317f434542c18092278c324429586b208ea07ec02701fa09be30082bc82cb001c210805f07cd039e1fa83b6818f122434a40598342151400582d0804f01640d0854500160b44013404786de44bc9869074804f0ee40138165008e052c02c81a1018e039c005813c84cf2b7c592421d8022006400a89170a2e213a102c94303c6262209ec35d099617fc09e4165804e052c02c81a1018e039c2a2853b0c0a03d4263860d0c120ea4b08829703ba04544c5899b122e220c7948a7d123e29040e2845508ba476208ac1dd052e14ec1d4852b10be0dbc08a89e7112624ba08aca7d177229941e4892281cf002ca7b889e818f009c02387a50a8a06442a084890caa0dd432680590342151c00584e5256a119c3374051937225942c889c8808f0164023805107720fea028c027018e20741ae814b022a061415b806900a20cb40d1826304b60994122812f14c22c540a09405025a01640d0853b0c4a4cfc59084cb098e2ba414a80ad0abe08141138175082200fc05286ab09fe039c28e85b7164a2d2c56d4115808e01640a740c780b2068426383b9008e016401380c7030a0ff2063c14b00a20454a9e805903420ee4023812d004e15140b2818901160adc0108a8d043a18145db8609018e220c4cd85bd122d031e26e80c7123e2cac43b421d80a2052c08a8047004e0ee40b2808b00422a340c4853b043a18742af82670b361a2a10ec051029604540238027077205940458021151a062415b80692a7a01640d0812d0a8a14ec30985ed044e086c19b832f007e2c4c0d18415048a029436486cb25161b9c10e84dd123e2cd4455421d9106266c45c891715361f12028c04700b2009c0288185029f0ee41fe40c789ba14ac48f8815115613e437a40518772052c013816503120adc023805900a22c841fd4051822a001c0288047004e0594045805f280a01640d0814b001614eca7b84c7075208740ad82fb0522031c1f4804a818f0084003805f018e053c13783c709ba18e46e9421d8a7601640d08047004e01440b2808b098e0ea40a594f7022a0084003805f07d6501426683e30096031c0a7821d1c1a09be45d8947136a26ec428841501a613e400a8598843b37a49348de482cb011c02c83fc829f031c6f68cf50216378208ac0590e91014602c81a109960142063c899110e1e742db40ad833e031a028c027103a05a409781410286011c1dc80ad15d2009c1ae80590a8e05d4a3e80510b3604545db868a80a3009c1ae814b034601640d0805103ba184c33740c7833a20d2056c14b00b2009c0058401161a1494a7b810280a3022c047826e808f01640d0814b004e14ec1da814f00d206240c282b70996131c1d480c700a2068c122847710221a2c5db86092c220a5c0ee8165028204bc0ba8047007e02b41de822726061ed40cf86ab09fd059602c81a10996052c2638027029e06240638051034611dc3458609052e2edcb0888110ff90146063853b00b2068426383a90996009c0a781890296061415b83b5025a001c2a0837f02d20cdc028953d07c2086c423806128fa02240ec81650b4e157c16085c3123e) (ReplayFast.packedGroup 6 0x14ec003837f06fa0c7c1918065077a012c0619513017e14a409c84ff01fe00742af862289ff4c2c27f41398a5214ec09c44ff86663d047968efb259a397a1f1c2a905563f02132c8ef137201e44b2405da9e60b2c4b6405b8436017402d802701721d5202dc21b00ba016c5a98265015e0cbe3aa802684cb0cbc11e405b8436017402d853b074e0994100802d004e11d42a085152656031427f84fb0abe10741db85a70a2e25a44bd89130c32154c63885df041a0f8a28bc22f0bbe24b403c88de8a2b00b401386ad0ea913fe02d853b074e099410085412656031420e83b70b4e06b424d89691d3213ec489855f016a07245a244fb82962a3224dc3b706ce11b424483c1045a3a52244c22d1d2d11b64f7858d13c906b66838e911d3e3ad476081c3035a4cec9ab4367845a33f202ec0270986017219bc63f14990cbe2a2854115aa31bc3408a610b4503c61168e82815308b4750405d80ba298429d80a9065e207a054c05d065e02a41318218815318fc0548a4d00ba2984100833701e200b401180ba81e300b40038091004606842ef841906ce03c4183822f1096005c4b440f18a760e9c003809107c6052c078846d120e21a450089ef1476286c2898b450d1a12ec1d58b8088db154c3f389f487c702d46b28d850ad61d3a1b3c2d1004d02a602e832f14c2086c01680070a8218fc19d8ad50b4e169405481a1083251ba19dcb3d01250cde02e832f14c2086c01f8843275224dc20b8259005a237c312891300da029436388190dfe0cdc31e863b124224d428381372b250cdea198a57127d0ac674d822d1db1017610d80070342017420f954f278902ee0038093047a177c05d8307016a33ec0e28cfc80bb068410d803f005a009c2a2853b000e1504312863f0562017420c809315aa169c0a582d10c9a1eac50586a10046157c09685df0c4624ec45585d314890ac610d863f004e001c03082b105a20c9e2a285410c96145432642b1805a001c10d8061065a086412d8263070618fc0d08027001615042d385a50efa0fcc38082b903a757bc257416989360682097c37b07c503f63bb88fb10ba01b44b640c191e2214c036896681771ddc117896c816b0c1c68240a9805a002c003863d0c760572016c0a9005a009c05a80bb025e05a427080fd005a02d4013812f015202ec0b480c10a520edc27084ab030e323ca8984a916ba03dc0a184210a760e9ca3f8a0b15d211b419b41698a82544c0c782d7032653c4272948101ee169c1ba8377141612940b7829106663c2c7a082f106cd02ee05a812f005a001c19381a1084202ec032814303a502ee05a80bb0c7e064a05dc02d0152009c19381a1076e02ec09784e10956061c0b4832f0296068a0b4c027025e138407e947e815302d4097802d004e10740d080a9031e126427240a9804e00b405a841d018214ec1bd81a1025e001c2a0814307fe2f0c24e874b015252842d28a6129c104be0b48027005a02d4097841d03420ac440e874b093a2f0a0b4c027005a02d4097841d03420ac4005800714e612741fe40c183421314060412f856200b4013816928fe0d7409781a1102e0b42097c02d016a0ac40b4947f06ba323c013800b000e04bc53980f70a8a15043298529093e1a2c2d3932b04da009427d81a482d302d419d802d06ba009c99282b10912108c995826d004a05a427dc1d70b891226013833b06ba00b405a8c8f0a82169c168433b8a820ac42a28655064e068401680b5069e323c0139325064a207419d866e8827052c0d24367912a3e1a19dc4230a82282c2d48ae90bc20cde1998f668183030c060826900490c9e2618026856302d42a28541032653c41a78654816b009c26180b4843b09b42e040b5805a022404580270a8a14ec2a081a10842108c05a80af0166039c37683a716160874505814b04f6076442d855f0562068c1a78189031619345cc8ae90bc20cccabc8f411e5a3bec48f94c08563009c2a2853b0a82199c3ee864d0c960c7c44d84e4843b00b401381a101121bb41ae82d082d3002c00381a3034a05a40ad402d804e00b407b8371004e13140efc023024902a6a3f80a882cf17f425740a98a8a15043d284890c9900b601385450a8200b405483290296130c10e8ae903421ba4326835d05a253c433f81a281a336f46df82a91b9102a6016802701a22074054941701fb0d742618166815300b405483310cde178405440d1805a14bc054c02d0042009c2a28541025e02a426081a1029652f4326835d29e20b442fe867f0c4207645bb40a9804e151429d85410bda05c4a5e837d15e61932016c02101fa009c2a2853b000e00b401f806100be02a40ef83270bda034420f875481a30ac4122826301a10c9e01385450a76150426081a107be107caad84310296192c54685fd062b157c31041df8152001c016805f007e03f4530832f2696086412282630bc2034629d855f00420ccc48f8877123a24dc491884315620b2420994548153001c016805f0dca0c9a016c02d15d2009c068802d0dd2008427d85450a8219341ae94f10152130c16881a10b3a1bb2054c53b0abe17f4af3402d805a077c05442b1804209ee29d814b09860c520efc27b03be0084013853b09820ac40a583158e46188a158c02704f6077c06880210a8a14ec2a0814b0bc207642af94b70bfa5204325427b81a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c23a8aa50c0e0cbe5dd8ae902ea012c19783851c1d1456178920a865f298c5388dd686570bfc01681a10a82168c2d4800705662d6495986ea85ff00b4013800b0d0219f455781a105fe0974a0f82390232039c16f80ff095d0bfe0d0854105fe169c5af84230f1a1baa17fc02d004e0684356805b0cfa2abc340800b000e107420c83f300c612a425780ff05be0bfc0d1832b0096176c4a3894100da0342195c045064605bc2708b7285ff002c0168aaf01fe009c16f812b03aa52da168c94310f603544aa4139833206744394045804e011426182fe808b04e41688045005a009c2618327800e15040d082b306260c9a159c3f705660cea189c34d154d0bfe1688045005a009c340867d0626068209cc0270656130c1688045005a009c0d0813906ea0dfc1be82ff1832076a195c02d05a2011401386810cfa1d54189c2ff07062bca17fc52927c6002c17f82df01fe2a9425742ff8df6076a168c2d1065d0bee4a0831312c50b4617f838306f20b44022802d001614a427f95ef05f50bfe022802705fe1314195837506fa068409584ff804653ec209c0b30f350cae01382ff098a052c0d181a1008a1a042a08139069a0c9e2d28319883616a217fc2d10296002c01680ff004e130c17dc045004e151455281a1095e2ddc33e94da85a32c240134045804e2c2402242c3932e16444b141398a8a1504a2d40bf8a26060a022c027008a016c0038139017e018c136c41d0ea9080e00580ff11d6261c4cd888301be223a05fc625004e016c0228139017e09b411e806929da012c29d83a7052e080ca9f82c3133629b44f18a7085872b6461c828d1bf5080e14b804b0a760e9c6e98ddf1bba373c6ea856b15b20e349208943109e262c45c89910f820c64105820307362a642ec426d817e009c022813900b600b43aa841d08361ab402583bd040a25044bd896b0afa2a2427f4205845e08b46de40bf804e081405f814b03b22bcc1bc837f0cde0c9a132c25d03b20ddc11d40bf840a15142a0826503aa02fc0138205008a1d5420e802105be106c1328529250a00b400380912616009c253840280db2384036884884cb081401380450eaa107401082df18ce076a129c941109601244b542478046009420e8610840b009c022853b0296130c31181a10836157a05fc0bf047506965e081a08273009c02284190ea9011601685450a82011424980bf86ea19bc637404580b600b40038099017e04b409c81a5040a2504472896d12ca212c0cc83410a22103412881810e0a1bfc35580a5008a22cc12382c312c60c4c162875118b631141448c3c848f002c07f821d84120872102c1a5027202fc0968007005a026402d80f10152081417d82532506265c4758943109e1444123840d2b261c1435582090149094e003809901e20b2c0549363001603fc1324205800e026407880a90016054c1368205058603fc12942c386524a0a0d2c139000e00b404c805b004e06941db805d05a20b0c07842d192ca14544b342c3876e02a41368e9926c6002c29d81b5054e136c07f84c5034210841d38b0b0e1509ee1168eb484db251c0f189b2834b052c0d2426584a620aca2f4253800e026416584db054e3a6210ece831d0a03c455e8e6881530b2c14480a8834b04e405f812d000e00b404c805b15ee0694134826d043a094c05480f1051226a44cb898718aa245a078c0f11d2102a60548ee084a72504472896d12ca258c489897b03320d0428882c506262b2437f8180843b3a141658b3112c504e6003802d013204e41db805c827300b4132813904e20b4209cc02d04ca03f405f80070132016c10e88e512da259c1a0832b04a60bfc13d82c3058a2bdc09c425380b62504122824f04a60694489897b2656075cb16432b805a23944b680751052499217fc94106260b4213dc02d11ca14440cc80270c4a316417f8984843b00b413280bf045e087413d832b11be06d487c432b805a03f4134841284f700b413280bf00b601e44a98413045e03f41349403125a04e40da81a920d9087619588f0817f00b413d80bf01fa108c10e432b80f2273a05fc007005a026402d8517017e001c016809900b615ec1958525128223944b689650a220d040cc830d05e239ec73c8c3b03020a7c10193968a4b0bc41168e7a865720b44b389cf0b1e08b4750923b1d0509ee05f8007005a026402d827b0a4a0cac2bdce7f1d223b84178828904ee20b44a489672462079c9204525800e00b404c805b0a2f3a14165894104163aa2195c32b0a2e254c0f1896c8a2f145c4ae81e312f5145e2c689650a2b09c427fc29712c50cae4ec89670b1a273a13dc0bf005a009c29d80fd04f6052c2618af30c460d7c2af826903450b4614b813884f7009c05f85450a820dd413d832b05a2193213dc37d06fe009c05f802d01fa0edc132800701321514005853b0a8204e42618af304f6188c3268a0b0caa157ca408331003a03fc02e827109fd02fe016805b004e02fc28b8515000e0264a5e80652a2603f40258dc28a2f02fc013853b0a2e06842608c5e8a2f107c28aca0b05ff0d4416840bf817e001c0168099004e3b3c07e84210ea904e64b1899700f223aa05fc007005a026405f866f000e00b404c8541017e0bfc1bb8af706a20b9401385450c961394a4094bd09fe12949c540bf85ca016c01680270016) (ReplayFast.packedGroup 6 0x4d24b038f4c8bab362c1508d868b8b170c2c190890b06152c8478133210a0ee423a93471e21170e2c191628b5f00cc932451f9e920a1c843427b8a3e09ec74a451f845608bc871425184a2012454c40b1886202c202bc0570a3d01f603e85ae84b7096c12f95528b7b03ac93e81ba8b670bcc32c8b188b330ee42c8c37b15da0eda2adc02f153905ae0ce816a896b12d42ad458d872655da09fc19f027d15ee01990c081e30e447bd40a9815203c202ec40300b9140e20d875680a70bfc02943618a060d82292c45717490bfe06e876283a30bfc0e8451b8ace24c228bc457132913e625c851a817f0d2405f44ab883e0f8224dc56b172111e62638bba86c7032436042ff8a9a4e7a160c325186d0886389929c841b032408041d38436098c9e2401b8792072400d937283370e34397417d87221a7a0b9c2ab21cd034601a904a816b1814619875480db0a1c748405b8842317a016c35906a603fa013c027098600b2022cc71041a1862016c05b005a001c05a806d008a03440d0842300c611e4073416593ee23e4037885881cf23844a9806f109103466188045834201b40738b5d016a01a4016817d256615042d1868105720114013800b076e13fc0e9406d816a01a4036804500b6009c23a80070342107420d841900c6008c068823d122625044b5897b109615f4024864881a314ec20c83a70836157c20e8023000e018c1f583f301a2243c4a5884912ba253c63880170aa62a4c6d440d18a76157c011800700c6298c068853b0abe008c00380631246210c1108385013a0f2470840d194c614ec1d380d113c20b0442a40d198e218641e083bf041233c205ac06d008a016c29d800701a2068420e841b0832018c011855f074e02d41f983f702c902d629d841b0abe10740118173047a244c4bd89690aa602d20b9c53b08320e9c20d855f083a008c1208173121e252c452884882e7008c003806314c605cc19789371246210c49382210792012496b41738a76157c011800700c619840b982c10afa21a20b9c53b074e15142a08147114a2162068c0d102e6039e036804500b600b429d80070342039c21080230abe024c05d823d1225039e29d800705fe026404980e7092602cc057855f06b6066c48784110bbd066e0cd892d142227dc2be832f8e5619220cdc53b0abe0e9c0cd89271402281c2c485de833714ec2af8881033615f44f189ef07b631c217fc23d0a2e25020b9c0d100da011402d802d000e068421194fb083e024c11e81ac81a303446188045004e14ec0b940d1808a009c29d80d102e72d742af814b296d0346003802d01a20cec21181a081a301140d0805b0a82001c2c3802d080a0bfc5ae85a30b4e1a049598ba1191e0ae4031832711c2254c4a385110c2e03441a08705009606040968172864f0c9c57c42ff800e14eca7d84230b6a0edc1d3806302cb059417f83278412082c6e242ff921e252c05a8307168906b60038063122625044b582c1109501b6022805b005a14ec0038541044601b41938099035a169c0d094fb0846107c1db83a700c60bfa0d6c1ad03410cae5058ece835b001c0168223064e026403680f1008a016c01384750a7606b420f84210abe008c05d9529121d06b6078853b000e0cac03180b908460edc1d3849b1dba082c0d6432b8a760e9c1ec432780da088c022805b005a14ec00381a10d5a107420c8063074e0f6429d8419074e1074011805b000e018c01686ad07e60bfe0b28ecd00b6082c4878d0303863a620b2ce8715f23a2467d83c1129501b6111804500b600b40038165034205f420e841b08322ddc031877d005a016c0368023045613e4628860a82fb15042d3842301f90596117806a814b3b3c035c22b21f10116016832704460684356805b05fe14ec0038045083a106403183a707b201b411788d90412083c85e404580d600b4193822303421ab402d82ff076e15ec022832f0afa0cac11180fd00f2108447c4045805a016c17f8327034201ac2bd8223008a03f4117842113ee15f4115910a808b00b402d82ff064e0684035857b04461ab4022842113ee15f474e822d1db9011617f802d064e088c0d086ad01e223ec1a283b7004e011402d806b0af6149412685ab080a109442e816507ce00fc05286c70d9e1bfc3f2817d06c627942a8820b0b650d8e2a2800b03ba1e340108371094a0d8a0bec4a90956181c06e878d02fa076c09696268a4b088c0d086ad0a760e9c21085248af7088c35688e112a601e42c68ece80d700b4193822303421ab402d82ff0a76001c2bd806b0836108c1d380fd00c60f660789529129e0f642c7c22d1d3101ae11186ad037a001c483895d105e28042c7841d00c601ac434458f942201e4195457b84461ab4a6e841f08422574292c0fd065754a4078432780b60c9c4a082ff005a0684356832b0842108c20e851792d625ec4b683b70afa0cbe197918b07da4712197d5291d1d0cae35688e512820caca6e80fd2a523a2a195c84b105225040de800700c625ac035c04911b201244f18dc51c2601ac94c432785fe06f4022805b005a009c23a8545000e150411e825d04ca08ec1ba837718de076c0d080e70166024c1f586071752018c19742ff837a00b42a280070a820bfc19583eb064e068432682b3083a106c20c85a50446097495981db00b6001c03180450cce)) (q (ReplayFast.packedGroup 6 0x33c15090930a9e426c082856701e242741e98f130516115c28b85b3213d0f4e08880cf0266153c14e909b1e260dbc9af873d0f621752150c0cf0266048c83180cf0266048c08880cd2036153c2a680dd07a5048e09195f501ba0a84066818f0222153c14b8427019e42a4ac48e8b1e2a0a2c018817911da339483242a1819e04442a782a120ca42a478a82a70c210fe614e85168543033c8504211819e04442a790a882470444067854f024608448368f1d218a408c15380cd0c2242c2108c1050ac6033c088854f20ca42a4ac482a70722522c78a4123806a048a0d9c0cf214d048e06790a7020a158ca0a81110a9e0a5c2a680cf020a41bc7869069051617149104105a14a033e0828133019e4492082c0cf0222153c2a68123020a452c8a790311e7e3f340669143026a1ad46bc413583660ee2082c0cf1e72082c09180cf0222153c108847b258a1c4c38a82a1020a53ac8a295f5026a1a8a150c1110a9e153406683b9254e0fe2108c0cf04220e44aed41b388ea06ca09ac0331d45048e150812d0222153c29680cf1e72048c2268035019e04442a7854d072204d49ac914c82471134088854f052e0a8401a80cf0a9a44dc89e9135039a073c14680cb02164d64442812312311136067913885db1314a3e87e28543033c89c812d02220ee4953854f08ea0a84067854d05da3ab472c81b31d4a0fe624a861a85db159c10581110a9e0a5c067854d2bea186479c9137227a44ec14685ad13564b42150c0cf22720444067854d226e082c37790ce842304442a7913c8367115c14693a703561e1c0de86d31e0e00920d5d441269a4e9a082c3912269033e08281b30b86033c9248289035604cc105856705424b441c88f92820b170c06781b30512071417682a9249206ac088854f0a9a041430c82110e2a0c0c3e18297135616b48e792031fed08460d985c3038a31e406741058b86033c0d981c52492041410895a71de508460d980cf0b86492414481c505da0aa40828ffb02224f440d5854d0e1a1c448fd9231288a48e4178822b18ee39cc91b83f929c504162e180cf03660a240e282ed05520a740d581110a9e153406580c9020a414c8db8f6b089a0844ad341058a6e129c9e3860515d61a0c08241b38b86033c0d582a10365113622b8391171506ce06781110a9a04cc0d9847f1dee3e5c22693e1274d1136088854d1dee2fa40d541b3819e3dbc0d540cf835604442a7854d0266033c884919b0366416c06490091efe299415382750e7e134495081bd038636b41dc802508ea54ba0d9c1110a9e153453294e8819f170c088854f019e179caee905101923fe2067c1ab019e06cc22681110a9e04cc8cb80cb1fd51136088854f0772113432682a91f5d19368ef80cb202911362509203200506ce0d59587089a1c6a067c427025a033c1c881c5035604442a7813303663ebc14e82a90c9a3d6c8d587b70ac615948d28b21235919360d581c5077206ce0d982a909a2179a0d9c475072204442a781330a6e14d40d9836f1eb646ac3db95a70ac615943898711234a46b492f92310cfa10bc4018276836704442a784a723a506ae0d586530caa19342e1828924920714347869503661a7c13b923b0e7e47ec0f394448d3f0bc47844695a49207143478f090e2248c4600468f8512115cad3867fa8c61c42329c1110a9a170c8dd86530222153c2a685830cfd1956088854f0a9a160c1c885c30caa19fe8f091db01963e0caee900c8cab0e443268653a492071477c8f992b4e48fcadb464d822215348dd463b83a6008a30ec4c500411866a7a83b68c2b0ddca6d45e7a0b204422ebc0010f8607d60fa81ed2a4106ae0d581108b87170c79345c5822215341db94f5135616b487c45c3850e04442a790fb0b8a1fc42e190f50bab115c2eb45c5ac1243da2e1d0f7050e0334a7490248b030aa417644bb838a12ea28bc457164211d45f993a689db159c8b244bba43a569a0fec7272889044608881fc88bf0e44a8041118b8a044430c4439a2461cc4adb41118b06044421c90368223160c06491191e923f5c08890dd2bba186209ac567026910e62c1843922c2032c7eb81112bba437221cc583072245e48b241fd8b06446209ac457051a00d410592c50a2e1c4c38786d72412036c09a81fc879f0aa40e282eda48e4e1a127c2a92b45084638892310e261b5c22b817baa72036a088c5c30a96160c09982ed019a1864088915922ba0a8481a4113ac4a3d22088c5c305da18642a580cd0b060ee423a84a1079e12ec08882ab207a0a848bd41118b860bb430c85830a960ee423a84a1079e12ec144843508720a5c0668427270e1cfc95085d50b0234547808c6318c203ac077931f29260444089801902f6093c108875317ba2f6c3c984ed08bd17569c3873f2542152c2c196250baa34ea25dcd8b230a3d4408582ab050e1b6a1e7c2ed077210d421c84a10b8618642a58297084e03742c182bd02e61854008858302660a245e88bd3179e179c25d84ed08be1e5c1e74173854e05ca2f3c3b908ea4e1c2f384d08c33160c84342ed85da0a9c2c190dc8b8b160c7a442ed8b86152c2c185c505da45bc72b917085db17142c1813305d918562a58583026645747a883b9050e134423a82750bcf06f439f8c0900490bb62f382ed22b23d3c308d4870771179e1c885670416) (q (ReplayFast.packedGroup 6 0xe261c68d8307120772089c11300220772089c38d071e044c1c491548b0719a48c78f550cb214f608588a082270e340e8838909463f5c8b581bd08ea4374157940b0e3e1b7c08942a1871a160c1c783910d86461a0e8c391071e461c1db838d0b060744150853d29f116461c8838f076e461a150c2a10a7b0e441c79187071a160c2a78590854303bc1c78391230e46c48dc91b50cb246bc15091b30c3216b43348a3885430e3c1c8918727a205a2077c38d0a3e160c09b86c30722147c09b80ef23620e448d790f50a6242840e295f51d92082c35c410584564e82077c10505420e3428f858301de14f42a6938b07060b842e0855e854304140b48136820b147c1c890f5026e03bc2948633094e04148d985f304623b2412082a0820b17341c68583004e0e2c33e856f0a324e241f995f50b4616a42dc81048be70e4428f91b3026e18cc253838d0a3e160c2948391236203bc15083eb21421acc2f991ae8c6714a41c6851f0b0604dc077853d0be7153423886e88a7b03bca7c451f826e1254552851f026e12540d084a1026e03bc1db841b054a53e228fc0ef0ba204dc250851f09c214f42188137092a06842f4c6c9074914f61c69167206e45ac1c69119170a437228fd3d52bd64eea09bc13701de0e3c2f48f5521220e3c8c7918b051a147c10580668a3f14f4172851e8bd317241c7838d22aa10c407783a90a9a53e42e4838f0bd238b41c691550862125c23fc47f034117a62e484e1071e42448c58213007e410436d8f548b930e441c79186826f0e441c78137230d155e06783a8826f17f433880ef071a0e3c23a9155231e464409b854d212217cc3f9923d1eaa0e3c8c494410a6b071487441378bfa009c09b941709c213040d0853517c257ac34593a506ea535a09bc38f0ba20e348aa85fd01de009c2e484c10862068429a81370aae4e942b785e88a6b0e3c1c6853522a904de1c790411eaa17f4077838d22aa009c716816f02c2235409b88bf0c8e17a69c4861a8b930e3c1c683a922a9155e1c7838d22aa13040d0852f0a6b0f7c1d3452f871e41047aa8e2d02de0584453406780ce19ba28fc0010a62082c93140ef81de147c2b785fd0a5d147e28f838f071a1ad48aa452f871e147c29791890d8a0e348aa8469282e41048c580ef231a1a2caf585ad06f216fc89282f113b514be28f838f0d8a0e348aa80ef0b92009c9c486450c0e309426180cb095d147e36280ef0ce2009c1c6847509461284297854b17c24ba428f452f81de1b1425084a30ce2009c1c684750a5e1a2c9d5916b22ca3f5c84386ab0bf21fcc91e91192b223d22297c6c509420ddca5b451fa2d63f5c86e9167045a18ca077c6c50b9214bc29a80ef282e13842f4864a81df0e3437a90370ba614bc8438557019e1b1458584a122d6128c7eb851f004e11d435580ef20023ac234fcf4909a24462077c17901de1b7438e925121b914be362851f004e4c04297838d0dea40dc3628b0b094245ac2518fd708ea1bec75881790d3e446237dc38d0dea1b1428f85c9004e44641c68b0b094245ac2518fd708ea2ebc21a90008a5f14bc1c686f5206e1b1458584a122d6128c7eb851f08ea44645858027071a0aac37d82011826400475881790d3d1bee000853124a51bd697486c48a3f1b14974851e8de7153c1d446e9a7b60eda36dc16f04360584458451f8d8a0e348b28b0b094612848b58fd71c460e34843821322320aac28f93148d8b0e441c79187071a1b14a0c85828b1b0abc2c646c58d8a4ee40d086c988320eda362c38d0b051b060e2848c8d6b009c58846ab871a0aac88c46a1872238cc6cc809d1d911a7e1788ca48d2b2adc1db468fa7022f5a24ec49d034119ce58680b48cab4a0497081e5240d137e34384de8ca740fc17b82f32055193617992cc8c670abc9ce93eb0bf1187e146891a8c2b33fc1158d5a8c23083c1058dfc8bcf0a1caef45d5845a47fc57745c581562db22e1c61f16ae130c081414984c605222c6c179045619422c1c39122c1126e1f69339093505f6240845702f907862b682a905e607822b1c17917cd14b624180ee8a4b0e34ada4519804e2dba28bc20928d511fe1ef83a488f703dc0c8444d896e30fa21cc9151226003a1fcc2df003a04a21e9c39525750a861db8c3284230b6428c417f8a2205fa0d9c87725ca2aaa099c509075a12dc5d54123897e12e45ca41118066339203bc0330456222a03ac02f244101ce1c780730ca203bca6286dd00ee49aa039c38f00e61dc41d9807900ea488a039d27516e201cc0dd41058a6e294c30a823881e3138c0ae40cf8222153406790a3019e41dc08882a101e2033c2a781b30ef6084408290b30872419a082c105036608442d68563019e03c4088877b0542153c14b854d0266048c30c8583019622b47d289ab2785084609980f1019e42c40658fb0836704cc08282110ac606ca108c2a104220e4492087c107a504ce08285670266113408880cf01e23e9c065909317660a842a7909b20ea19cc84f836f20c60e44292948b07f24272226c0cf20ee0a840788105019e04442a7800b1f521f248549065019642843198525215a42ac76f84a70b190a860678f1481e303c406790768247033c9a840f18266048c08880cf0542424c2a7909b020a03c484c8c0f0f823c4c1e9c28b0ba903c609981230222) (ReplayFast.packedGroup 6 0x3bc0b0cb8905760092077c36d02c2027407781130812034c1c891b121ea36640e48939125215e42be893d29522442204c391235d0e2e10981a086db034c089838b074611a41b643e7813a0ee21c5c54f02260db61dc809729f1084e232855729720e8a0b0c1610226073c30c404d809a041a0e7d421154905be394821882c7340c1158d6082c30e448d983912bea04ce764822b21e9044e069854d07460edc1dc94fd013a54b420d81a081a7044c1c880d3071e0ee48c340d38722044c0e780d3013a1d541ef841f084254b401191af1b321a84087884482270db41c79125071e058407791932316073c08980cd026630948c7838f2c0a42420b0c38f23160e3c0e78113019a04cc612918f224a3d54145843f088e50142684133871e44941c781cf02664ba48c74133871e044c2709193039e0f54298813323161d5432c83df212238b41448ab28267174c0b7811301a64c9c1c78cc3197e03340b084410b9e46441558f55051604ca0b0c5d302de0e3c08984e12326034c9938cc3039e0e4422382dd1eaa0f7c145918b0cd238b40b086590fde27cc5168a150dae1d8406d80e302c62eb20b7c16f039e0e3c8c5875507be4244716821326923d520b7c38f039e044c066956b231e3d549af828b0e7a1ec421b8161871e044c2709193088e0e2c2ec413387220a5c4cc89a3131a2674204845b0265044e0b083e7039e05bc16e8112871719648c5416f839e0f9c0b0838b05ba155c95a416186da0e3c0e783df1c5a108420c904101a63aec7aa816f02c2232c41e806f00e214bca0d88b487cf0e3c1b681cf013a0f9c3aa436d839e0ee4250809d0eaa107ca9692e929f1073e1c6838f22aa1b241f040d381a610641f080d308321d541b6843305ba10d40e7843b08821f542a292c888770db41c5800b019e10ec9489334886b2ea4069443381a60db420c8ba928420fea1b6c0d308320e441c791870eaa0ee2069c59101a610cc21a836d08ca11fc1ef81a089a316cc8c9447f871e4494234918f1fc638b41c7847f054e43a223fc38f167242421b6c36d01a6155c21bc4410a6e0ea221ac36d076910ce1b683b501a60db41c780cb2ad6463c8928cc3197e03741c58391086610141ef8421231638b4a3490410faa111c7aa816f02c20a2c46588d3118a30bc32e81328867032c0d0846508821f542a292c686db0db424c81a106da128c069809d071e0f9e21080231b1e4ba4219436d871e0db41db8fe286db0edc069836d07ce10d459b92c8886b0e3c8c580ef2326463c32c866910624b221b6c09d01de11a41b693e90ea90f9e1f380ef0eaa14a427484430b9e12ba1f3c4350aad034e1c6838f22aa4464ae0916b086e128c1f38fd7006e0aac06992c92a2e249221bc38d071e0ed48aa4433871e03bc8c9809d2316463c334865910da27cc00b893c87bb068426184c70fa90f0e3b9878287130e2417882f722650e2681682f3208d0bb60458020854b365c0858f5c83a30a9c5d141cf88ca044e2ab843e821f073c85040d3857a20aa04ec09d071a07440898b0a813b074404e8497098211fa04ec0d3071e074404e82a505da3f8c6c7810f01de4ba41c7918b0b06464a176c241076d034e04e81d101de0e2c1c784a30196464c8c580d308d2463c3348f550cb220c49a28e2d25b641040b783c281a702740e880cb01a60f349a240d3871e0744251918b01de464c08782ed231e19a432c88a1143e3d5406980d511b658e44d742eda5d20742152c10f013a0a941c484c105d90e2604e810f03420a960598020821f074426282df054a0e24095810f0be50f3629d83a8871307441b884a5071e0a941c48e2d079a11fa1c4c4a306e10a96084809d03a203bc1c68475161645b425184a11fae45acafa91670d56178c37080ea813b074404e8b0b071a044e250916b09463f5c0de86ab0d3e421a04ec1d1086e125425181a106e20274010841d076d027621b81d109a2128c1b880ef08d219a4219838902261adc04e83dd0b821734319853d0216209c1524633914200544f945cd81de36946ce865910620a96a7c854d174e157415245c190da20dc29e810b1b4a19646ce453d9fea19647fe409d9da2368471c853d013a20da1eecf651eda376468c8e5d0cb20f72268c437022613422c2c6e9034114f67fc8da102163da2268c5e90fc510de1c4843708ff4a7c37994f8886f0e3c0898e2d07120f321eec09d10d90f360e8846929f215341c7918b01de464c0e88469231e19647aa8531074e0f548488213051a16121c4c1d101de0e3c25084a5092e464c8c58ebb079a11a48c781a10cd219641ee83a7086e108450a886d00de01c41c4890a87bb1534a2343cd83a2125c94f86f3288d0f0e0b088da82270744077838d071e044c25084a5092e1eb48aa92e9021e0db423f4389a94226021b6c38f1b1e462c8c9918f0cb20db4334853d1ea9043e1c781d10942462c0779193092e0e348aa92e9231e19643d684a5007e00441c48431034219a47aa8371080a0f7c51988a1140a27cc08784ef079a0f0c1ee4389871e0e348aa92e9253e511a089c1d1071e044c1c485c10b9a424426884990be74ba40d083df263653e2268c38f232206f47f1838f1eaa449415584d08b9b125425181a101720dc401045c183a206f41c68b0b22d6459484384a31fae4374157820b2851)))) (q (q (ReplayFast.packedGroup 6 0x5c605280c1047a053c1f9841d044601f41f58161004e0a641cd8315054e26cc5438388829f1d540a780a4818301f4052800b018205fc1c68171028a12741fe417f814a009c2a2800b07a230341fe4171818202940b08027053205c4153817f07220ff40d08495071d0e460138299014a03040b88161054e05fc2a2800b07a20e3a0bfc9b302fe0af2070c9d301c223ca0bfc3fd02d20ee20b8c027053210dc4b3822b1ce50306052807d02c2009c2a2800b0a521074060817108c205fc55189fb062a059c1e8838b07190c5601080270532002c00384371a5e064e21e89cb002a214a0bfc171014a07ec013800b080605fc32b868482e30304052841b083a07ec0b080270532151400585410b4a100c0bf8b5b0cae0af40b880531366259423c843a82ff0e3406080a5083a009c14c817102fe259c11684d082e30584013829905e210fa060c07d014a1074010841b0a52002c29d854129e2063c0c985a506ee0de41aa840303b2537c18a407d814a150403e94f12836063c07b83b90722100c20d85a480fb05c473e807d004e0a6428f80a50a22030228fc17102fd11e6179822b1d0101f60b8817f00f910ee0b08027205101f611e8587014a167c01395d3174207ec14c800b000e23cc4ea89df13b2141c1a4851f08f21444429807d0c4e10ea28fc027053202944e684190721144620e839088f3009c2bc843b8cda27720b8c0a502c2009c14c82f103f60e4420e843b10ae22f423c80c1174205c223cc0270532058417880a503f60e4420e841b13b210644e6843b087e161c42b88bd10a621aca5d8948887f08f44b380c1060d10ee052839108361504a78941b031e169407b83b908050e460d083fd098a0ee20bfc02714f20582052c3a30149049e01385450016139c15f81a0814b009c274800b000e009c14c839111e6273c052851f024e04c44b3807902fe0c1e14d8ece82ff13140d0853b0a82169c5678b5f083e2484a7d8307074e0edc4e58b451a0904c601385fd0bf5049e052851f098a009c14c89d5139e002c003839111e614444ef843f069208f495982fd0b0e26cc0bf88230e0e04c4093417f804e0a644ea81610a8a002c33c928d0c4e17bc15489dd100e11e4221413181ba2e841a48027053205fc098843a8a3f009c14c89cf13a6002c2a2844513aa0ed404383ad875a272a1c8c18f004e0a640fd89d5014a0e44a7889df0a8a03dc07a89d30c0a26cc2f8905323ae13648db43918a8a002c0c780f70889029601382990a820e44230847f0b520e8c4e7896715020292268c22b1d9d11fe0058541047a00b455c4461804e002ca78810108b752ac07f42fd8a8208f45d092b305fa168a21fc0270532273c2a089670b522a0403c8ece8723009c14c800b000e0e441d1843d087e13a44ea443f804e0a644e7800b000e063c479843f12ce01e4266845b1366037c739445b804e0a644e7800b000e063c479896700f215142228541295616a45408ece887f13340058007004e0a640c788f317420e6c4d980df1f2a215c21dc171117910de0b082f102c2009c1798f9e886b009c179901287cf11844b943a382c2009c53d439b95ce294a1c8c18f071a009c27581610532002c003838f13aa23cc1c8839b09b23fc43268ec887373b540bc8ffc87230e340b08f95259a39f21c7c001071a058401382f105e63e7c8798e80871b009c27581610532201c4ea82f120510e2e57d82a709922b121b7ca0b01fa341a1b6caad13710b46168822303c61d744e880d513110aee4b58971073625a2150c96d12e60eb44b4421389b227520fdc02709d1058600081610ada1f0caa1902e828b05140804161804e450204fc485000a483495091fb07660fac04f41378ad6043e000922081a7082435c40678fa2193ca344001871a043c88c838d021e4374033853100020e3408780d30e860e3c8aa82a9054e45ac099d2031fad034e1c6810f01a60bc4179903722da147ca02410f81a60e3c298810f0266111c234918f02c2462c0fd85d90cb2464c09b94052082084c9e791248427043c1c78213231507ee087838f2316019c00085310fd648240fd8213841642420b0c10f071e034c0998469008d043e1b680d387220a848d791b100ce42849d090f4813b358c6d381c51a99019e109810f071e058415d80d3224a019c1b7809d276a0a5a1b7c10f071e4244077c2871ea90276109810f013a0aec07780d3071e26ac2d691890a9a0e8a033c161021e027415d80d3071e11a414b836f132626ac2bc857d00ce26ba109c10f071e462a0b0c5c9021f0aec06983a707ce0aec04e952d01a6043c109854f01de058430d84a1185a0a6a0b0c0d305760e2c087c2bb013a0f9ca9680d302c20aec04e83e72a5a03bc1c88435235e36640878938886b0e448d785ad23610a6e117858e813b0a6c04e83b908690a6e15d80ef0b0e034c1d3854f0a9a16fc1bf8383086e0e3c87491892122463c0e28f5505360a3448c44378576034c1d380ef0b0e153430c443581de0e3c11690e88867108c04a42bb871a03bc11690dc81df0e34077916705763ac411590dc85770e341c795f522a903be077838f21220e3c1c8918702663d5422380d3276a463c98d9189051a0aec204c67f28810aee1c785348267034c1d24113804e2f82077c36d01de0e448d9933f026503be08980d3013a) (q (ReplayFast.packedGroup 6 0x167404489d904b2214a074c01f004e0a6407485ff13bd04ee286819903061c0c37f86e70ea20a0c3d440e9853a007c30080270a8a002c1e8807d00264cfc013829913a6027427389d5010e201c0dd871d246203a40d083f7075a273a074c01f02c2009c14c84c70c122744214821504e50276338801f002601f401382990016001c2a082230dda16940fd81a113aa130c37e83dd0996131c306860913a62484012843d13a22a44214809c803f009c14c801f0276009c14c801f161e004c2a080e912ce16940a481b50dfa24820a4c01301d201f4376800b07ba0e32074c01f01d2052ca7b40e9804e0a6400f807d011e273c0448b0f13be004c2c38069000e26cc49280e90342272c26189d30cf6508c07c40e9804e0a6400f8b0f13be0d0c03e808f139e0224429840d033e143c00985410b461a342c38069083e272c4e681fb13aa13bc203844d097e274c07b8888803f009c14c801f13be17ec0138299003e277c005800711e6004c03e816112ce026404886ad0b3606840fd94e70d0e276425989d513660ddc1bc824d0a0e02fc17f80df0502131444440bf804e0a644d98967068a004c2c3807d00d20584005800703061c0c38286e70e7608cc14f81b512421bdc0ec87390879007e0058027053201f400f80bf13660af407486ad03421d5417c40e9804e0a6400f80bf13660d4c0b540bf800e009c14c8671002601f42a085f113a6130c029c2b30341007e000800b000e009c14c88f30692144c009858700fa01a40b0928d10461c1c05f818101ba0af44d980df054e0a044449115098a00d42b6890502fd004e03e80270532002c07489d30292014c4e783b500261a144ef801f066e26cc08385f1075a3fb200fc0270532004c34289df01d2274c00f85f10277052ca7b89b2803f00040bb8013004e1a140298299139e01f40b0801f0316064482e91f5218e00d42b694910a6648ec8c086f123e22cdc09d84d923b906464ef8a810b1222444ec401f8026009c342829900a6273c0a4901103220d6454040138bde009c14c8053139e03a403e80690a8a002c003810113be181419b8355071603d421e81a505ae254444888531242007c00941a5804e0a6403e80530202277c07489d3139e1424034896715020d1c9468821024f1e1407c89ca8203009c0038689291a2ffa029c0e900fa009c2a2800b0202014c30295d30d120d741dc86ad0342132c2638441029d014e013829901d2274c08089b30d0a277c2f8850b0d1a01f403489cb096e014c0d081fb024e101420e841b083227544b3885313b227340d2819f04b213bc9774053804e0a644d9814901d205842a2800b0996131c081844100a6406480284e70425049e07480270a8a002c1e88315071904060808355024e05ae0a582b8824f009c14c80e913a6001c0058101071603d421e84b900fa023c4b383550d12277c1a3850b0116214c125814900d217bc4e58415002a029c363816b10321e6433b8491084e133c27389d482030a740a48027053203a44e9807d00d205842a2800b000e23cc28681010d12277c1a480bf0e0e208c09385ef251a0f447ff838c824f002c9c282bc8203009c14c80e913a6002c00388f30a1a052403e80690a8a0cd41ba837706f20d5c1a9818312ce1ab437f870710460b5415e8101024e11144ea84cb00fa009c120838d010e0c54116848123650b564ef868d13a614340cc80270bde4a342c589d92a761bf43038921052619ac124898916f258a20a4c027053203a44e9807d02c2151400580dd02920a9c4d9838b01c20cdc16a81fb07a20adc4ea84cb06a609044b38087045a120c8d9438b86aa0e260a582b6866f001c04c83530925052601380e90a8a002c1e8838c81d3009c14c80e912ce01f429d948d13be130c0d08149139e0cdc21180b313b209942c4866512410cde01382990292273c0748967291a277c03e80690016001c492809310a6062c07d80f711220094490843d00272764009858906d215442ef4149898606842028027053203a44b3948d13be1a3403e80690016001c20e841b0832203427489cb10a627644e688f313aa13bc28981491112069498186c70dfe052c05f80dd261506964e68049066e25220a4c19f097e005429386d10e4903a603e8007044603a458f80990d5a052415e8ab707f50526074807d0446001c58f80990d5a0692074c22300fa009c14c80e9111213140a4817f08f606841ae838882ff1ab40d04149804e0a6407488891366088c03e8161000e0a9c0da817f124203dc16f86f7012103a6013829913660cfc03e8161001604240ce82c901d203fc0c5868913be1a3426181a1071213a415481b513aa24842828315094a43941168225251a20949a18309040e05244a44315845a473a074c027053226cc0b0800b000e0c5406f82a7055623cc3d2838d071206842608497079a014c88680e921cd0e26013829913be088c87c8a810b16273c20d89d8862b05840bf8fc1062a3e840b082871dd50c560008a4682ff08b4000802720262fbc7cd40e18016001c070843c82e3131c304888f13a1053e29d84c70296183430483a92c220a5c060c1150405029657d84c9113101f603e800b0182506c052817f02010296052807d029e107401080c11666182c6b0941b02c20e6c18a817108ea0e2a0bfd2b3001600b407f86010571) (ReplayFast.packedGroup 6 0x2946948d391a4e481467c41e38a8a2c340efc1a10c0a184c0b08297171906960c880e1083600940cc860b01360ee429d816b034a084c0b0891d136a068426383a9168906963058025178a349c3ed8cf88323038420d80250332182c04d83b90a760af409e81a1029618342638609056e05ac1d482970a560d540fd8ac1122e258c0f181a481c300940cc860b01360ee4013853b0abe05ac0a581df0a52106431083a703f6084c09e82b706aa0f9c070861503222cfa109c5450c0a2c3405241fb8c1600945e28d2d185634aa0efc0250332182c29d855f02d6026c1dc80270a8a002c2a081a10802131c2d28441161a27ec0a781610315066604d83b9083a0ff204dc09b0ea906460008615045607c467c416b804e34146b28d771b621934698409b82d614ec00385290836106420e855f0046077c305809b00c2086c0c8409b82d6107429d8523013614a420d841903be182c011855f0026009c005800703325294961820103f618fc0ca8ad5060205740588163057507ee6808d851aba1bbc6a341a5964a0004013891f034a07ec15381c528a635620fdc00119fa350c0199306834b00046828d6504ce04420ccc16b083a14ec294841b03be182c011855f265e06463d1850282d70dc40b541818afe559a0bfc0271c96386c6e28e130c9a37aa0b5c09b0026009c00580070986068420c841d004213ec031814b03b20de41bf81950602513206ac2d10eba25c406a8962822f004c005800702a60d7c0c0409d92d221fc00a884a813709bc3aa809b029614a420e9442813705ac0a5809b044601a429d85230026009c0038b99098617f40d0824102fe0fdc20d8419083a062404e81dd03b22a34303837f00c60a4c33583011082045c4278311135a15fc4c489b1128618a4128409d8a76157c30581830316358429d855f0306088c0da809d124650cc1df8d88831726d448e85531389060e0138d651aee36c4698960f1b5505ae0b5875482c32d940b08d5a830305b40d14149804e138a08dc91f124224740a4811a82d714a41fa84ae82c32d944f68d2682932cb43528c688237046c0138b3f05e63f140858f3282373edc6ad810b1e45026e0a489690136046c5cc887f02d6052c0b0416b92d2002c29d80070872006426181a1083625ec2af85531ac9058601381d906f20dfc13483011096259c00a8b3f1ab504f6093834b056d046e0a4896900d2004c096801102360bb443f88e5097e037c137896481bf0d0406f86e31735046e26281a1083a04f204dc09b08ea0fac1c281bd048e11d41f5809b070a2a1c0a48969173221fc1368019097e067416380690026009c00380911096062420a8255014e1b2c36786e702360a9c1568d8118220dcc18482eb0602259a0a4c09b08ea0fac29d808d02922a1c1c281bd00462e6428e84c30342106c2af8b25054e0fc20a4c08d02922e64072860b1ac1039612e84dc8137026c07280e9004e138c874812f892a0902074c08f0026002c07492ce81cb026c4b4812f04de25945cc887f01ca3ee46af80df002a2394045884a825f026c013812f098a0584120896720864332097c09b0a760bb4a3e86ad02fe0dec260853b025e0aec86e409b8136039626182408137039404d814912ce0584012802128fa09a4535816994c62502093c027024d05860348013025a009c26281a102fe106c20c841d031205440a0897b0046212c18089771166190c16f821f061220ca0a4c08d004204f61b8802281cb14ec137875507ee106c20c83f5083a0e9c09e826517320394305809c827b25a44b2884b013a2e6400a887e824f0ddc1be830081d3009c0478abe813709bc04d40bf89c64b3a04dc2e5013602fc26281a1083a0004013961727962e6205fc2e5013602fc29d84c303420fdc20d8419083a0e9c07282a722490396010853b12ca26d4443885104ca005448e855f168a364205fc0271f8e0bcc7f7409d9ae20a9c696409b8026009c005824107ea12540b484e3098a0af4967808f01160bb44b4887f12ca212c00a8b64811308242ea407d926e24fc2c4892c80270e8c0094053858626c200fc007083610ca009c07d004e0a6400580070026007c02980890dda068404d89d90b3602643d2849f0279026e01382990a8a03a4009807d01121bb40d084c7096626cc4b381610016001c2a085ab049a169c0fd89d508860e3415381b51242026c429808b04d223cc283814b017d026e013829901d226cc0b0801300fa02242a2801f00a61bb40d084c7001607ec221838d054e275434889d10d0617bc003809b033e105cb1b84b5093e274a044c01f0026014c3418027053203a44d9858700fa01a40b085450016167411a89d90d2202740a581a3061203940a4808910a6067c093816b12420b1c35382a303f611141c6416b83b607642a8874c824f009c14c807d0026014c04e85a1139e274c284859d13b2102c2c380690c2d039601382990026014c2d089cf013a274c28480e91366161c03e80690016001c479834101ca060c0938704813b014c2fe801e80a7009c14c80e91366007c2f780130b0e01f42a2800b000e15044ef86050d1a02741a1814b12ce08d411b81a30612014c044847b011e214c21e89cf0b464a3c37e8921015a0b2441282552685014e0748545003e1814261801300fa001c2a080528293004c03e80270532))) (q (ReplayFast.packedGroup 6 0x2a2a024c027009219b2036c06d1cbd026e3908eb480b300541db816106da34b2024c0490bc22ba40a580130016001c198832502a6068426184cb0c12184c199954129ee58440ee891f023621da024c0270cd1005601380590092068400a8668809302c402480ad00b22ba40a580270832107404d8021009619a433685e106fe0ccc0ec860b19cd005600a800b09861824aa0405980b202c6024814b002a004c0058541043618fc04d81a109860ee41b1820d0206100456a94f70bfe1834ae485a4813702b400384191529016604d80ad0092052c00a8013025a002c0d084b30986131c1dc820d02060164a7b860d0c1258440ee8115052e262c4418943135a22e44cd891706660b3c00c831b09ee4bea04dc0ad0092052c00a83eb0026009c005841b083210749618021009606043318e4b1012384c281856d0136076410680ff06f218049f140ad8162012405684c30342107401084190836052c009853b06fe05b4196833103b206042af8049083a00840ee860b0a06359c6a881c51b5102c602480ad0986068420e80210832106c29d8523029600540138545000e05d4148806309f6157c3108623094a11bca7740ad8296012400a8013041a002c08194f70bfe0d8c1dc83fd0806106c4094049800e005406f80f70026002c024815502a6132c0d08419083a296c160804b000e068420c841d00c2106c29d85230159012626580df0342107420c841b002a03dc0098545001614ec00380e902ba048c0b6832d06620ca40c080b10bda038454480488247132c0d0841d0832052c003817500c618ec09540458a8216941e583c123320114a1941178a82169429d855f1246202c2ef40e98996037c0d0841b002a03dc29d85230296004c01385450a820c8c0a6829106022afc1a885a50d5a100c90184a32716556ca7740df8996068400a94a70996052c00980270a8a002c29d80070836106420e83a70046037c99481d3258658e40ba818106ea0dfc1918b9701c2012454485ed0c0e11bc15c84450286041a024c84f128601244c840e1804e381470d88091bb60a1c4c440df802a529c0038419083a0184011853b074e106c00980270016150410d804b015a19b4334837506fe0c945cb815302b6181c0c280f50c6e2e842d283bd10f208143f088c712f502b6000821b004e06046ed8a591c0a392c71282870ada14943e1409b82ee06141c38dc4811f1af40ae408d86f20dfc180408b804e0c7c180408580024a0200acb07010a052c00a841d04d2076c046808b06a202b2045c08d0136052c042801504d2076c20e808b0342023c5c780e8811f026c0a58085002a09a40ed81d901160bb4074408d8296021400a826903b6076420e808b0342037c30682bd011a023c07040e98c1a0af4052853b098e184c1d4829701d103861348195100a08e408b408d857a0dd406f8015083a06840a5808504d2076c045809b077214ec37e84c70c260ea414980e1011a528405280e98406223c0e58a19137617c451040e1802615041af85a50312100206fc0150116004c013800b000e1d2c07840ad804e2edc34340158296022c042809b0026009c2a2800b000e00840ee80e503b20de41bf8ae7060200543028bb70d121bb40ca80f0802b052c042802103b20de4013837f06022b9c135824503ba154454680e501361a1c05686e5002902b6010800b000e037c0b0809d032600840b080ad0616263c4fa89eb13de162c3ff40df815a25944da88871366272442889c5082a0b3419c830b0b164a2200ac021130e262c441884f002a0582047c013004e002c00382ed01e1022e000808b010a06f404d8027000e052c37e80590832107401081d9151a0dfc031866d030235e46b38d3319e600bca60408b813615140428027000e0044072814b0dfa01640ec8a8d083210741bc837f15ce018c33681810116181434486ed04263fd2045c0270a8219b4003806303021a1c2d28175009621e47224085811e0214070809b0116052c02c82b706a61ab2045c08501c2022c009408f810a04f4070801300160524967808b83120e22042c0e100d2009404d83b9002604b4047841d0116029407483f110ee247446f812301be021402c814f0341021604d893312460ee409c8059010904e680583c91fd903a604d80e1011e022c0528139011a107403480250772004c0968027176e03a45b5805902d616dc56d84f10bd60b2425c8c811fda3f4c80c8fb508fa0a8c17981c31246244c46f83c5044a1b3409d931d099e1144a15416b9266226400c89ea81d302946968d2715b6349c009812d02c234dc48e8965137a23bc24382cf0452134c27c408f81c2009404d83eb004e151429d80070c16023c2af816b0122029411195d301d2167c6948d390c0a133469a82f30b2e34da0b5c41b0026009c2a2818914ea077a047c60b01c201a4012809b0026009c2a28007044e023c048818902d6181453a86890b0e1bb40d08609052e14ac4c389171316258c3ca89a882d7182c0568025004e0584587891d12ca26d44e48887164a092416784150d1a0d1c05386cf06e60c2418082e71365023e07080250136009c2a295d3011e532430280a502c2062c69840e1804a026c01385450a76066430580e1047a574c1cd859f0c0a157c0b0818b02d5038600080250332182c04d802701c2106c0c881a503c6) (q (ReplayFast.packedGroup 6 0x182c421892d087201c4683406d802a02940099469047a016c505804d011601b411e80270042341c6b48d7b1b6a052c11582f303b202344b340e186ee0de401081d880b7009c344835d00b501b60528015002651a411e8a0b01c23aac013806c81c30054052801328d208f4505804d01c208ac08a40e1847a0272045c04d0c16013401280a5002a004ca34823d0116061c02d836e811708f400a80270d12282c6838d691aa635ec6da82f30456259c598808b12c5029600a80270a82168c026800b014a27ec08140a5802a15042d381310b45016e0268013004e002c22d820c809b012400a8541014a013408f805b083e108401180e10b46169c1ad811881c3012402d8421014a00540038093047a03f420f80e080b714ec1d380a5009a047c02d801c81c30cac0528013004e002c00386850d12307415a815d020e1294271401d802a150402484250166007406285a30b4e0d6c27f40c58a76157c00a80b104f6031450889e5125a154c18b82b0818b02c429d855f002a0edc04d80e11246237c1df80790189038600a83b701c223dc23680790eb103861df8553018a01e448340b1847a14ec2af8015076e25b44bd89691226154c04dcecb237a0fb48c4405b800e005402480130a7653ec21183a70dd6024c2da823d03a603f496180b0809b029402485290026009c0058007009a016c04d84a509c6038204dc049083e03a4211852925e2026c2da8c508137001c00a80930a760e9c1db8475004e08f402e868501fa3a2c04d8015076e08f402e853b074e014418382bb1d320aa475b40e9804e50fc02485290026002c00380e080b7029402485290026002c003805b01c30574093812a80b7016c070823d009a11d40528015004e14ec27192cb0862129402e83a90d0a282c07480fd1d16026e74f8d071d82026c77140e98a76052c62886f70abd03860528049002a004c3e894690926016405783751495016e02680a5002a004c013800b000e15042d185a706b61a1c25284e300b5013605280490a52002c02640c589123b02052d4a7002a03dc1da8013030e03d40c280490a8a14ec08f80c50c0a03a411c80a503460384628827d1416157c0de811502363b0475582a906d9046e00a83b5023642647ac848d2259046e00a822b05410456000802721ae3cb474f906d221e00cc1438e6c81c300541da8049004e001c0708a0b0b5653ec211841f037a1baca52931b2396045411780fb054243c208ac21b002a0ed476283d9054103ee10d822f0b2605a2070c001004e0382074c5450c0a037c62840e1a21a47d4771920522a1037e02480bd01ab075401140c5802a012401385410d1209f42d3823904ba13fa061c2a9054e3fea036c06d1d15030609081a081630c9c1ec894080931d2402440a5802a004c0138541030e137a036c06d1dca31dc76e405b957e057202cc08d002a0d3414a84928093012400a80130296046c05880590dfa02340ec81db076e016ca3e8a6b0342130c2638613253e18341b1812315ee0fa4626818115120f1c8f5405b8eaa016c00a80590dfa150405883130b4e052c04681db0236004c1a8834f0696282c10680a50342184c807405b816202340a5805903b2008406180270a76001c180821f0646019408e805a811b009c04640598162046c0a58049002a004c29d8007076e00940d084c3098e048c1d480c501aa083404c813d00b218243068af70181035606280250026009c1a68abf011605340a440c5804a004c013814102a2290c0a440598016068426180b10296313408184c70246009400a83b7171e029402c860b02d62dac06285b704be2b6c37287cc8163046c09d80b10342002c009800702ba056c0a58015004e150426380212c22009402b86130c1a1bf458785a301f603540a740b1800e150400a811b029602c437e81d903ba2a341db825d04d2169c04a805d0342131c309860d01aa03a2058c1a10016004c003813b02ba056c08d80490a8a130c2228161029658f429d84c7075200541db84c3004e15142f680df01c22c3c15e8b13022a011c295836d01620f040b99120822b0af429d83a9002a0edc4cd8883078e4ef4152888e81c300541db84c70986183409c8115123e220c4c489a101c603820b0c00b0a8a130c2228015076e131c009800702ba052c013854117f2040c4fd94f705fa182430685a9052e037c08a80530bbd053e5058f848293151429d85ed0666052406f8f2f03863c7a0a4c5450a7617b41998d1e8277009c0d084c70246138a09cc53b098e0ea4013860902e2405c1798fd08237047408d85d30092009c0918297027226b409d8f790cb23dc209dc5d3052e01244d6899b08a6052432c8f3f0ba60a5c4cd845302760526013853b07523d4a09dc001180600040138f2108963c3a09cc11b1e2a0a2479c411b8ba601240138297023a046c50e899b05160a3484186591511046e2e9811d02460a5c22e84570c3e046c091c54500161d54220411b8342005429d84c3076e0ea49de915681c3046c0708027024656c41798db8824700541da8fd1225e451c6be84830216226208dc02720fe0bcc86440e1804e0382074c0271e5e3e2c73081e11f11035614b80d481c3444c17990d881bf0a5c00a83b5122e2d0c02340b1802a0db49de88ad04ae312431c40ad804e001c0058013015a4ca40a940ad804e) (ReplayFast.packedGroup 6 0x12c0a980b30329005e00080490a76001c00b80510846107c2da85b9074e0164031805d00ca01b41ed90df210e458c308802f05dd01b6032805d00920144211841f002e16e402c820f129d019602480510846001c20f80170b72016403185b503ba151429d854100ca2164493865b028d019602e804900a2108c003841f002e16e402c80630b6a077429d83a7002a0edc4f1894b121e2a4c638405d809201442118007083e005c2dc805900c6009c00a91cb0b6a077429d83a7076e0172028c017002a15042d380e5002a150400b85a30b4e0d6c02480270a76014440b84210f362ddc1db83a7015e086c8e580ad0302017602e8923121e36743958a630782389202ec001003a009c02e8649005e156c90582f321850146024804d0a520494028405d861e2c92028c0150a82005c2d3804d00a252841cd860b00ba183a028c60b00a2017600a8541002e168c00e804d004e14ec2af83f1164a01746d88bfb1ac9017600a83b7009a0124294802700ba059c4fd889d138a038c513405d802a0edc02680490a52009c2a9816713f622344da80e313d50146024801700d200542a085a30b0e01342948405126e210c12c860b014e1b1c3c083b710c2059c49940178a76005c028855f00a2005c032855104ca029400e897b009a0054009812d004e001c070884b012a065434488e501fa282c26b898480a3005c0328071003a012400a8013004e001c2d58423083e16ec02d91cb12da025404e805d00a22d2402c81ad258625040de80fb064d0166003816e802f007402480150a76001c0ee80590846107c1db83a700b625b4425891312d2025400b8b450135016e0248423002a004c003823d11220624049405983ba007402680490a52005400980270016001c02d806d0bbe10e4421892d126e08f402c948d01260624490893f052a293419e838315ce243c094891d061a21dc164813f0c160f8c6bd406d83ba007400a80270016001c0368439291a01f2036c05b03ba01340248529002a009c2a280bb07e201ac14a8059291a0e0c5738129076e182c0c18b250316188431182a7016a350c59f8b3713d22f92035c04d002a001c4388a0a80b7077400e8049002a004c013800b000e10840588101015e086c02d8a0b00fa10443c8805902a64ca40c0832e80b701240ee801d084202c4057821b023100760248015000e088c00e86ed003e040404a80af14161084059821b00b601ac0ee811480d7007402480070446005404a80b30dda040400f806501a5016e00e8049000e088c00a80950166007c3768101141614ec37c401d8446012400a801d16be0b2c02d806d00a201ac032804d002a022c05280fd01c20652052c26909b9022e024853b0abe108c3054071802a0eda036c22f00d700541118049003a2d7c1834065809a2e6202dc0150446012400e8b5f0026001c0328423083e53ec010931b037a074c08492c300b608bc1ec4065802a00741db804904462d7c0268529004e14ec2af81bd00ca10841fc80d301721a140b389fb0436084c26d822f0115019600e853b0092157c0de8015076e088c5af804d0a52009c010810900b6282c11784890d0a1a240b3860706ea4a0c05493bc80b700541118049003a2d7c165804d004e016c07e8177171e01ac21a806505e6443a035c015139e01c44294065802a088c024801d16be0b2c153927f0371016e00a8223009200745af82cb009a009c26d8e9f1dca0a9c17980458d3206e200ec223002a150402280570b4e007202bc049084653ec01082df0dd50076022804d009214a400e842100a72bfc010401d808a014c00e814b2c21014e00a82cb044601345868a0b00d6014c26d401d808a14ec1d3801c80a700040f88e9e808b058c0ee804d009201142108056808b00541db822302c6016c02981dd009a14ec1d380c504f62c34022811680b7077402680490846015e5cc860a80a7077402680490a5200542a085a7084604943054051809a009c6838d691b6a193469a404d8092015c211804d00420054009946900a216d40ee860b00b6058c029405b80a20054009804900ae108ca34804d0b3a11fa029c04900ae108c026802100a216d40ee860b0f46244a028c007002a012402b841f0026108ca34804d004208f403280510c16014c48987b50b7605bc0d64053845e0d9a028c065002a004c0248057084651a41db823d00ba016c026802104d6076416982d9024e0144029827116fe273a032c0570dfa012402b8423009a00843058d9e80af01340248529080a005400985470016029402d806d0842034c08d87d1141601941008057043602e40ee85df022e02c40d988ab124e24dc496893f097e067427e86910a1e0d1c0a586210bde4b02032c015014a016c08d8a0b00261f44026806d01a6001c0248421004e03a403280b9265207742ef948f016201ac76e411b80da02940268015001608f43c8833701fd03a6024806d009a029402d80d3084203a401281198bbe045648786610e562362074c06d009a029402d80d304d2052c0ed40d3802a0124210853b0abe06f4134814b03b202cc05c823d1416086c767808b804e472c11e83bd0116060457493290cd21784199811501a63c72045d0bd01a6442a036c0a500b6013400a801328d208f4505806d011614ec01084fb0abd022e11e80150016001c01081dd0bbe))))) (q (q (q (ReplayFast.packedGroup 6 0x8961558182829b0e4c2a7814c844347ec906867d0ade06e40db829d04462c849ef85a8843b1c5406242178416031435495b2842b020cadc421384160052102c2051d0108361438274840b042c6fc4203812a02ba0fdc0bd247a51ca0c9c22d03250006000865483e300042f341e380022f320efc0010f7101d6000807483bb0004a3541d9800212ea03bc00100ed0756000921e839700042fa41b3800248a20d6c0010f6d0696000937e833f000428b4111800204420cec00128a1066600092ea832b000428a419380024992003c007275506460008634831700042ad418380024db20c0c001241505fe00392f682eb0004611417180022f220b7c001089105ae003900082d300049bd4167800257920b2c00119c9058e003929a82c300049cd4153800253aa0a7c0011e0905360038b22829700048fc41498002540a0a3c0010cbd04fe00095e2827b00048bc413b8002481209cc0012c0504c600095a8825f0004aa5412b800215ea094c00105dd049e000869a824b000438441238002486a08ec0012bbd046e0008c5c82330004aa14117800e2c0208ac0010441042e003921682030004a9a40fd800e148207dc00725f103e600094ca81e7000412140ed800e4b22074c0072711039e003930881cb001c96d40e380021a5a070c0010d25037e000922a81a7000493540c580021f0a05ec00125c102ee00087bc8163000429940af80021eea001c001000502b6003881a8153000496840a7800e4bfa052c0072689003e003800e813b0004919409b8002493a04ac7cf0da9023638f939c81170ee429183b680b31ba40d3405780ae0162041c0010d4501c6000923a8097012c1dc406d855201b202dc1c5002d007e240868e803b0004acf400b800240bc812901d0016412c0e28f03050e1edcad3871303ea1a8a005d01d003a4094005929f0d86111c820902f00b64144144801f1f2a120c15392e6803f4074817805b20a20a24005801f003a4a7c223854d084e01c40de84091e0501c60128121289d016e303805a80cb00040f840278906006a00fc001205e407478182871a7e40940e187b7243e07cc39a401da04a007c81b901d004e410400e800b205e3c0c143845500e2181c8254027a06e002c021902f1e060a1c22a961d2c363d147ca829d0db23c1ca6f401fa03a007c81b9053204a40bc154800b20821204781828708aa4b9a00fd037203a414c812902f0552002cb0d8f02802f00045fe400ba092002c0658f9500ca4092005d0252092007c0139041203a016c81785cf0882111c00b904b1e060a1c03890372ad641440e29249184e002ca618f9480e330148124017800e007c824805b0b9e1104223902f203a181c8288289002e40dc9c4856100d5005e781805b0c0e414400b901c80cb00040f8902e80b7414c80e9025205e0aa40008f03050e09d49b6873f23f606ec13a873d247a07940d840498002517a00fd0250092412c02d902f203a071400f405b80e2409200dc10b003501268128065206e40bc003800100b64144038854d20924134036904f17c241542b2804880e34124038902e80fb08b439a407185520a9c82984a51f2901b6000927080d700043f64065a04a407402d801d803a414202ed357267623a202dc05b0c0e414a02dc0070002152c82485cb072e15242b08475205e0aa49754059a76a50845d483b480af12542a784690b090146000962e809b0004a29404b825e0eda013c027205d0126a458f02804f41241dc84a3204a00040f88f94803f4914781401d9e06005e22e828d0ae6413200ac0010ce9004e11780010b5d002e14387be800f005c024800708420084026852915fd001e0248015000e109400a80070a82002c2d385a306b6005c20980488017001c00a800b002e00740268049084a02e4059821b02fe08f44f18940800f001c0058017003a0134024842329f6015c2da805b03a6007c031894113c605fa005c01d009200fc00980270016108c2da805b0436094a013c0170092004c06f80710aa200440268529080a00540038541083e10840138069012a024c14a85870b46059c028836910aa2174025886280a3005c02485510022101400a89ef1422289c025c0f9078603b2013c049083e005c00980df002a150402880170092004c2108021083e037c2a8803f003a01342948015004e15044bd85a700960cd41ba8217128203cc4b182fb00b2282c03589fb01fa087202cc01d1096067c23b801700220124202801506d24a2407e82c501062592025c0150092107c2a085a708420074425897b002e00440268027032a1a2407e8a0b06d1004e00b801d009a012400a8027000e150402b800b0842008401182df03b60de4046825d12ce02542d381950d1203f45058eab05e63b92005c059002e007402480150a82002c4b58013017a02cc0284013807e54dc10d80150026009c003804b2652280c02e80930282050c4e689ff0c5621d202ed537003a25ac0268015294205941934059807e086c1ea800b000e005400b8011002604b4013805900964ca4395895f12a621244ae805d00d2024c392814102861b1c4a4895b0f3e0d8202ec01d128200540268ecd2942039a02cc54107aa002c00a8017003a012405e80b30e562504028c23d060a08e2005c03f002e01340248013004e002c003821b030219b4994832506ea) (ReplayFast.packedGroup 6 0x46da164d5f5224909f6005803506065242126c11b231d001e003800b006a0bc409e87d30e8a29a413b41dd83ba079c54f417d806a09f2027c289162d001e00580510566013c2a68393006a117c89d80070a3205f2027c03516e21d9c79c911908aa4e646b9824d009e3862159c05105661b0c89242b39e724464892922f053f57d489d429782d6388a140cf49014a3762139c5671ec9093622a87d329661c4c1ea829f2401013e0279138830702ac2408af50ed64ddc1ea83eb2a1648045b6821882b3159c1644039a2aa00e47114077855217dc00b95bd01c501460ac818300ee014400583931d9a097c0328029056639ca0e0cffb01f638ea0c1c051001601dc0ac8eb1049a3b241cb81c11b8603ec0c1424d989e312c3128e5d03ef0a1c22a852500f64a4ca3341c183e239720c1c0651ce5059e14395e082c701ec389415980ee0144005815902c608ac01980830e66146c0b391b1072e03ec7fa41638066020c3a287330e3e1c4c11581630b6206ec85781a904e207da03dc76524be0e841cf842b00f610b20b2c2cb1ea9056603b8159050e00cc15880830e26176c0d8407b8a0213bc25b840f00f5058e019880e82b3376415880768223041489c40818726003a01cc039059501de75182472271014602880770101037e067800d1ece3d8c28c81c51ed605642c08f688103033c006808101be3b2c0e281111d9e146476981590b023b42088cecb038a161c72e93630359037e067800d00620a041268519032d020614b8ea280ef014403b80810196033c08980df019e044c06585d1084e0034a1a873302c609cc0884163839a4cf489d40818196033c040811301bf3a8c73994151d9d020606781130196109c018808301be1c7c39992950102060c16690331fc61ecc1dc4081806244940e68081227501de028816500ee2d3c76480cf001a3a8c72e8287037e3b4c0b18561051d06fe2ba93f682cb0594028417b8ac2058a0b2c11502ca3ac43618eba82cb045431280310106000c07087450f1e1b4c0b286c3230e449494f844702f63d520b2c03101061fec3a2871f22c2455465b9119077211d43c581c109aa3f5c0df84a722d502061db81790462020208ac0432c3e461a028c051022a39747398ea3050e00d40b242c7a8124de208ac2c7072e014408a8e5d1d963a8c16281d8822b014416383971cba3a8c08a82c58052003a08ac28701060a4c7698607296a3b4422381151d990afe15482f10139060e07191fb0bde49540c140598ba203a42a680970ade01642348465073206842dd93ad076d0a562b7867d06321df2140c03104a9099e9049122840f3fdcac391bc832f038c8fd8197038a503c0ec8f6a832f3d8c14a91c0822300c4069923102224cf41409287030603f48e94183a39e0a547b34127850e060a088cef3052a3fea028c267058e049c01880e30222014412682070442065c0e28ff30456059a0cbc3970a3212940cb94b4840f00c407191fb0456407ca2291c0822300c406f92090ba20e5c09682c5057e081c14381110a9603f4139c2730599044608d81111ff10afe2e882d1094a181ca5182bf02890b1601880d32462014480f82c501fa473a16bc2090bb5099e01880df2412099c89c42d59fe604147fa42d1a63654cc1cb800f03420f7c01e42078062037c9048206852f00c40418296824f0b1c01880df24120b449ee83b707d6099c09342d1806208ac06f92090a36462a167cff3079e3fe2164d18b0d864592163c2c71d4604f4766414d829a0b24590829d04ea0a1c7b142c9a2c611d43d3842a849b09348de42c780ee0b1a139d4350fae00c407183ed046209449078365053a11d42d585950c0905f689f913d02fa3ce203bd4350e8a1ccc018826700ee44e413982f1035209da163c2c9058e3b22164c2c705910a5e115871f0e660a5a164c24723610b1e1638ecd257e00d410587d30e6637cc75142c7858e00c43e987330e3e099c92d91ba858f0b2416342cd84ce4712165c395001d0b261ca80310fa61ccc13391392246046c8e280fd238d049e0938ff4858f00c43e9873304ce462a162d3cd0236474a0dfc2a924aa503c92193f70bf206fc62142c3a26a07c47b042adaa623762103c2671ec905ee143817a83830a9c09c413187d604c2039c483054e01ca09fc20b0ace00040ee407f83ca06da028c56b028e0fb4105856b045a00cc0a382ad01f201dc071813f00a2081c1a087d903821afcaaa88c100fd0b062b380c48153159c05442bb854e120c54342b38192003a158c02f041205c4115871f0e6606ec0fb827102450ab6019822b2b3a037a152d0850e6e3e9a151c56b07da126c5df838685430724132429f84024d3c9bb4297a88a146c8a541fd8906483cabe81fc852b0a1c149c2a9030509a6116826884e70bc4139428ba70258ca141c3ed04622e7200fc56b003d0a06245858c84fb0bc4aac820904e709e40da81f684df130c1dc426d82420512135c0350fa61c7ca1742698ad6062a133c22b0a350996116856b0109097e2b3810e8253082409441fb8ace07ea12cc0f902a5095e01a825585e2064a129c56b045a0692128c03100a109360e2807682c30aa40b04249806a043a123c5670416051a122c3c12b0a1ac43b4424381061cca120c2a9036508ce1168166802b082400a4229819e4af2113c2f30301)) (q (ReplayFast.packedGroup 6 0x14403d807d015204bc01c80fd00160334064809e81fb033c00682f1006a064c08b403980fa01ec001803900060034067807d015204bc03d8089022a03f2097c113023714648db411585e2033c00681af022e032c2b5941500e23fe207ec12d011202a403e807b0006033c08a824d0196044c0cf92a7077102a603e807b000605bc01cc00b019a032401c407d80f6022400180cf001a0144213804300fa02a4361811b0016032407e809f0a32474c40095251ed5027e04f815e8237003406782f1006a117c08b851902ea474a08bd1cd239e05ec03840a9a2d20a248b2808d841602a203ec07b0112000c03e86c3011a03f42ba81bf25e629ba07ec0650e8102363618043011a029e2ba93cc811b463c178815900e101f6154804322d20a24276804880f7022400180cf001a023403e807b0aaa3ce489e828d025e44e203ec519227d01ee03d808900a201f4213809fa6364a7c23885292b760f9203dc0890006033c02881670aaa3ce489a8113227a446401a828d08ba01f408d807a811b000c06785ef014e1b0c04f808d2249027e00180a70d860144892929f088e58cc3c4878f013e04642bb40a78bde000c0678007030602360468113226902260ab80a701124a7c23481c08113055c00f8003055202240b7800b2bda033492281c31b31022600f82a9014e06940ab8003001a03f40028051253e06ac234846b001646cc08b8089015638ca053c003003e055c0d28163014e002c06681c18c0e46da053c00d01fa06bc065819f014e158482b41afa36615ac82b416382de002caf680cd050e058c8b041aba79a00d497e8744834b055c00181a50d86461c0668244834b055c00f8003001a03f408a80cb019a002c3038303057e067e8e794151ff5055e001800d01fa06bc0ab86071b4658ac18a81a482af06bc001801f033e06ac2ba93cd0016032403f8156835f000c00f819f0356003407e929f088e11ac0d78607001a0014028962b062a062c71d828f0156045c00541af837e0aa4b1982870f1257c47b341ab8086003407e91670ad6459405d80bd015e482491e91fb0f8e56443fc82a72bd1067e303800d01fa067c361929f231a4644223822d170a1c643a0419f8086109c00680fd22aa459c8b583b9170a002c064826f0959007e001801f0aaa003407e913b006a084c89c408d8aaa44ec01a81cd227e08b497e808c83074464892844f2271045608a9160803f060c0b382b30006003407e860700fe033c6cf801f1b45060e0b38003001a0014028931b253e11ac0c180c9022e560c9f3418382ce4a7c22382b30016181c89f963302321e3a0b3c003000f010c88c4003800e014401d80810005057e03e815f02ae070c92282a704a63fda0afcd1904a63d9a03ecf391ae644f489d828d00f9000e003800302be01420b1c0db0525057ea0b8447072e042c072807b00ca3bcc0f88de680f7446403d8e1882af0194697413f8c0e130c25640038006014400380d98076020203fc0e105990176017819e8007000c03f80d922c204fc6cc8f6119a23334143824f00ba46c209fcd9900a2070c7b091872b4e1c348fd942f2bea46ca06cd13500ff000c03f800700a2360c7a481c32232491414e82a705523f5c8b5921508ea06ac04ac60722d101fe0018007012a04b4312807f01b203840ee880e81c3070c00081f303da2b2a06ccd191836305c0fb407f9e7211546b981c307821ac496a871700fe038204ac003000e04b4312809501b2059c68c8f65038604fa06ccd8f1eaa330c65f81c308aa058cad3409580a244946b981c32272082c9d1870d23f657d4a17913a807301947f8400380a2036400191611ec238cc89a828701b63d8414380388007001c02880d90006388c7a4911902fe0a1c29c80ab007601947eb8185047e02441f58223007207d4057809506ca167c8b3403985920752001c00700a2000c06c803908aa055c143828d1c3244f40bf8607030644fa0abc15701b65244041812303d656e20abc4551c3251f49bb8109037a1efa08dc12317be52ca01cc0d90076376479c803902fe02ac0328ef3030a08fc04883eb0446055c7b580db0512181c7b440db8a4a175a06cc2c301b23d240f8911881b300bc01c81f108aa01ee0cd9138807309cc40740038c4a00ec08d816500720a1c001918702d638ca01cce1902d64492001c039007604b40b2807b01b2000a03dc45501b605ac6618fe3224a32fc153807b26d5036e7168e192c3a379a06cc455007606140d781b10e261b5c92f80db01b2057c084815528fa133415641af825a07a40f281af02d6330c8928cbf04ee01ec3a241af81ba38b470c83952406492c0e0400388aa048c00194b304020f549008f451c59046e08e826902360a1c14f912482373d54afa8f6680b306bc38986d71e0e51f2003c11b0016001c02c854d022600d416c40598236001c02c824580163d5489295452315046e003827d0016046c028405d838609141439245073a2fdc02e82a707ae13d422c933682370e5c0858035072e020c38987330e8a0b6407e811b04be44e208dc11b02fa38e216cc30317d50b46220847526ad0b360ee810e859306f49bb40078016001c01a913501061ccc7c691b08487090c6f9427d84fa002c028803501061ccc8918f8d231657d48e2427da2320144164827c85974cfc3d98ff1278e) (q (ReplayFast.packedGroup 6 0xae00a802b00a20054039802b803e00549ee805700560b3c7e4402b80ae0abc01580032386450492491d48073025c855401fa0ca007c04b90fc803f005400f80cd0196002c018803900f6037c86780831f7501ee89d8f6700f63fda01cc01f019a00e2028c3b900fa1254645401f803e00549ee80570252433c87f90fb05e615b4038401f8b0e049400a805101ce15a400f90ce81cf04ac07382091c79014600a84e1282e30942238051219d04960058125007243fc00a93dd02530ee406f8475060644ec0ce8ff68073161c00580310071049e1578bed002d049601881198ada043a08ac2a7009900560e7801481e738f48e58074813b407c855402b8ada06ca00fc0330249005600a801f214e41dc7008e8b20ca025c0b090aa803f007c04e801500563a6476782691b8500ae00a801f01e600ac87c809703c2473a015c097005606449ee80c2805715a4707802b024903ce87f91d11c7a025c0b091d6815b0b140874015803e005404ed0cf228244ec7518231012e44fc079809d07d64b2c7e4409d855e064200ac01f013a045474c8e731daa3b3c0568569012e002c0628ed305ea005208ac097022a0462092d0f90536089a08cd0ff23a2475c7fe82a9015a0944005409d803e027474c8ed52c1e3b3a04ec01f0139045e1438f26813b027408ac56d0039027603290fe8107020c3a2822527fe0a1c17a8f6c80270bcc009406b9c0241940178232803f007c06680cb0016044408d809d09420ed4098806a813b046c065809d02233ea40018fba813b0eac06580cd0016045c0c183b500d60facacb406ba2ce113c8e2401f803e0e0400592030232046c32b84cd02d202741789076803f4f7400f405180a243e487d856b00d5007e08d8115282e501424a847302220494867801f20ed044608d8125226e433c0889076824b0c0c08d809d21560904832409d8236014487c809d21ed046e74c80511d150456005811927c2045208ccfa900a23eea08bc475022a1ecc7e4901f1f75045609c811521fa0aac86741158006429c8558fa90462158a089cfbb05aa3ea2080c2a9009903a6179809a81c70e6494f85b505b901ae144806a81bf044c9e880cf05ba069a06ec0cf0b31034e1bf825a81a3097410840a7883a118a04ec0330249022601a819480e7025c039407d929a2a9203dc2ab024d01de2b880e880e70edca6e83ff08364ed41cc40278552012404e81990396005c142827f067a142c0e38c588037000c8508043210e033c00d85992121006e00180270f9200d4001800d019e428402190870036009c3e480a72156146412a90a6804f000c850801b0086421c067802701164242013c0dd00063c54021908700e6009c7458d4b0aae01ec2238e01005e55c200dc00320ed00563a39242800f111c7834003800e000c00a91af072e04540288f63003603340f8815e8037045414380150006002c06880832b35005604480df01a617441cb807d00ee014400a81c5006a04645f588a902521dc40f3801b0501022603e80891de5037e044807d01a63bcc02885d1022a3d545ad84a3012e138499f8f6b00162e147b340d381a601f604480510006001c08a81c50d82569c38680df01c601f48fd920d248a0764a22829d006a088c0058be30f665012071d1fb1ff6081c11082cb1fc501f67f891b700fa46ca06fc71502a501f611093c7230d01de04481c5022a001c03b8ee701be15ac0b7807c81bf3b9c17880350d3a082c77c40778112071408a82872b4e1c3c3889209246201dc06694b1001501de08a80071fe2032400593cd224601da069c0071ec10226032811480ef033c006811b236501660858e16803707141df82c725a90056072800a800f001c00a8003003601940e280cf001a0164143848d035a569c388923104ee15ac17888010a3257fa02cd5e901be027c12a401b800e0054001801b054e3d8c14382750e7a48f4ac891ba803757f47b1803505e20a1c10a400780b2071400a80511e72001c03b8483003604a46b98e19013e07f203bc043019e44642bb811904d61e3c14595f6800f00540678427000e16648924059800644da00ac01500b2071404f8083115250e4087405980b204541c9800300a202040af80290076020c00587130e661d140be4015822a016400a839300a20204085802903b2022200ac059000601448c480a51c6a00bc00a4059822a01940b1811500a2034c0e2809f00b2045c03b826501c645ac110916680b3027c0e28059101e22a40419438813f071400081ed03e650f202cc115038a07ec001805100b2462c04f8b0304ca065c77993c71ecd027e6978d19091a480c04f4059822a014402c816b1bce37640e2848d240638ea02cc1c51c5a00dc0b2828708aa0162069c163022a000c028862522c638d466a8cd31fe6059c0af80d3006a07dc7b140d38a7e000c8c4807f1b36014404180e301a6524438987450202483492e90af237a055c14491c1029a46fa0b3c39502bd058e0948003022a07c47b1415f821638d2094c02f02510566055958082af12041d983eb28fa4ddc08f950b03b504be01a800a822f0a5c8aa4115800644dc0e281fb2271005600a95f5237903f69eb8712815307140ef409fa32205ac71d4089838a376413981de80fb033c0068f770a32545203dd5bb2b0500e6181810e8007022400180cf001a) (ReplayFast.packedGroup 6 0x1fca488d730002015c0da81688097070c1e093a325aa1c34223920d05a100ae00e8ea322324494015804b023602a2025c04b226902a688c9125018a2dc4014808080af0b2400b404b809605bc02b4083838602ea01dc03b0b9606140418059834202cc19d4057872e015c89080c50e2a0164aec907280af0e5c83b800301b2042c0a4800b1c320824054817126360f5405880570d760bdc90c8f4682e32fac894416fa5d244620b5ccb11d4505a68fd82c9036d059e01b958c82cb00dc055823701220624aa94163ab322faa0b0c03b01220614ac04149825e03b40a4415f805e388a022c2a70089055e019802f1b81054e0178b70829f00bc71c414d9db60bcc753414b854e3ed20a4c0332c3104a60948e8a827f061c0d140898112431209cc033030104d6143852482470a2409181b103ea0872098c56d02610236144808c826739cc39b8eb080ab15b402a413185e6085a095c0391ae504a6933801c824f03946f1412580ce4262025c0cd0095046e00580c91f9203f624180fd17ad044e2948052821b010c84340fd888e155a072d6090581038e179856d01b9037e01a824281bb00bc1048056819f46a4aca8f58817707ec88e40ad809a3de2044c587011101ee065807a8113027404a80390112096474540899a96025404490a305424192044c56b21420ee434a8475027e022478a409d802a02560339090811703341cb810a811355bc854406b8242127c1b1406780d6019c853907701963ea4044941520c90226066800a80d701ac853408388ce4b8a035c06701063ea40358e8b20ee0fb404a406ba0ee0e5c085806a810741dc0418e8b045e0fb42b580670112022a041d0770106002c12b90648107019c1cb80e480eb08b49254067a14e4284041806700ea421c2b5809d1f46120ca6a8bd6813b04dc0148033005e3ea424190651d16380411682a70ca202ac15d81772a21020e041812f00ea56ac84340838106019c2b595ab005200cc0178e8b1c0206140558229012602441f5822303c6428c1019064810701d48434067a14e019c850800b025e1f4c399906501c641da033c075210e42846a583c100a23a2c0338fa901064982033c075210e352c1e090a100ce352c1e0809c80cf11d424092152156419414e82b5045a49ec1f58066813b0ec43b6925d010610aa01ec3c1007901d603a90a680f712944cf4075a0ee01ec213906500ea3ea4153960f282a1fe4856800b2b121c7427092311e2a30949af90a8812b565c045c00b0066004c4a2920e80f74284832822d00ea3ea424182a70b7a1fe48fd85e51e2901d683283930756429403a80fb01ca380410d8e8b080608f4107828280eb037c0054073805e380202ad235018901461f68033075d00f622a875e80730054028913500e601540289077007a002c1ca817f00723862039c0cf0086022c88c403980a2000c01c820904d244ecafa81471d4501568678051802a014402a807301ba00f4005839502fe003c700803b00ea3a2a039c05500a2005400191cb01ba0e540564055a0ca014402a808b0a9e04a2028c073210e00f40058051012a0054086839502fe380478a84550336429203ac22b02e21ccc59790a480e700f40058051012a00541ca8073021a05fc03d809d01760ee425380fd0ada0bcc03a8287292901d603a8dd881fb000c7b6961d1ff902ee71d8ed304d257d48e7409d80060aa4026961b1ed901ee00182b1027638f2039c051007a002c04a807300f645aa039c051007a002c0398095802a0e548b090a1021a000c0bf91b92c2a38cc1798269005e46cc0a795f51fe20ee476484a7048246da03dcf4900f6458c1dc8475094e3f5c1539347012901ee7a495dd026501ce7a4828700a2000c8b682a927ee1cfc3a283b90fea497c23a85f9085e18bc316809a80a3015401e800b002a0e5486e9065021a05fc70782091e4e014422a80fd0361015600a90f4807b02ec01e807b20ee00542cc854f227a04d479c4041803642b201ec127017601ec00a803d2bea166418195f5019e153c1dc80b1018a029423a925f0d525434071800300e500f6093807b01761b0c0968015072a02742cc920307720edc0678475001e00f402a844708561e249508041257e044c15395cc808304b4020409d824e04948e58003013a046a020c395008104a687d81351e4d049e09395f506060922093c6af024b02ec03d812d002a0e542cc804187720edc0678475001e00f402080558bd20e941ff80550c3a2a8a05dc0bb005700ac12440bb81760922073d2670006472a071d123214d037e09782548177499c03d84ed0ace3d947a282870e2a1d1c8574097a7ae020e22a8f1480fb026c17a91b880f7005403e801521ea01ec89a90a1002a000c8dc82f5013600541d5814b02760b2c764407d8ace46c203dc015236615ac00a91b3226a43d413380ba80e742b48ea86031c79015ea3680c480a3045c832404b825e043a01cc56d228100ae2b39138804f00bc6f340158096005200fc56d044d005600a86c3003e3a2c765811b1d32025c0e28ed327ba049c739401f805600e400a85ef003e015c071801500e6007e015801f20ee009c0f090ac804f007c01590772146325400a862527ba044402b90a900a2161c933802680a30524853402b803e005404b802b227e1b0c04b91c127ba015c7fd924923a5)))) (q (q (ReplayFast.packedGroup 6 0xaf42db8975014e01a40558062814f0e541cb85b709623eec74c8179031e2402050c00d28fa541c0a24053872a02cc0298095010e161c00e83970a860e54004803f002202a4034809126d2062402b82b700c602d433e80f080c70e5c1ca84b10b6e21944df824b01420cfca6c86c680c3169420d83fc80bf008c16f802080a700341ca800900be029c030815d02b605b40698bc307fa1064011802100a6018c16f8263027d034e006805f001201840ad816d010e02540ae80a707ee06242ee806300ae068c131816080c3029c04a80870726002406383f70122050c1f08060818f029c054c395001202a205dc12b0045029e1ca80b280bf039c00e82e500be02ac09c8e9880bf0254043805f001214fc05d816d014e018c06385a506a2008c01082df043d031e004954f0431029e1c9955080bf04b41ca80090a7e00fc053834f02a20504426805f00c225e445b8321083213cc18083fd00d2031c2d2897d0c7a51ec18e8982818f0e4c25540bb872a00240308091264d02561ca8095016702e405583fc812b0e54004809501530ff401184190255025604383f7046a08dc05980570345021e1ca8087080602541c9811a812b0e5420180ab00120fec2948419297e4da40294087803a0e540548e99047a021c04a896e81530024055922501260d6411d80d328d202a204ac29b21f1021e87483ed21f1020e403806a80fb045c867406b9d323eec0c683ba80b3047c1cb800d072a00c608184c3095100760738083003a0e4c1ca80bb00b201f400e8031072e0e4c271806b00160a6417889d72202039cad7406b80d605ea02cc059000601f400e8031072a01ac0bd809480b3000c1ca8095003a00c4a4e80e700fa016414e800b025e0bc43a18223052a068202cc00300fa007401883950012021c0ba849f28fa03dc02c40879642025203ec01d015600c41cb839528fa047c09080c702260614254807d000605f484890ab09020aa44df407d81ce0e5c005808700fa46da043c14b0016021c7b591d717e242aa043c39709d60e5415489bf13861204043414b872e0e4c1ca908722aa45848b58003090213ac9f88a2482270e5c00683950952041a063c1950571030e006811f05a6040a00ec12901ce03140418393003a3ac409a8e5c802f039c00b408f816e008a042c0e7010900c6570803080af0b84171958e8063039c1cb8395006212c415e808f01863fec0639149054e015a063c3952322039c24189bf054e020a061c39700620af41ca84b10186031c7f18481091e26fa063c0e7011e0e5c01884f100ad030e1cb8395055e26fc245848500ca449a047c3970062023c15e83950962030c4df8395018e044c0a584811fc5052e1cb8e7502c6401a089c397072a122c2429186818f0e5c7fd91b7072a1902061c0c305b644fa047c0e700620604001808f0016031c4ab822301be04bc17887431726052a063c08f0016000c0c08393072a037c06380670549031e05583970a86002429f82370d02031c048408f830202ac00183950012023c0c48091046e0252047c1810156044c0c0808f01670e4c1f085c4811f0604001808f0166068a047c393072a48040b3816d02b202540b281a32a160fdc1f04031872e0e4c2a183950012065c018808f025202ac912809103120adc05a80f10cfa02ea078c00d00120dac078408f8062065c1cb800d0a860e540048003011e02ac912809103120adc1b580b501e3066c34483f70726068c0ac826307c24802047c00300620e5c0068009011e0adc1a5835501e1023e0018031072e00342a18395001219cc0cc836b011d05561cb800d001205b4271815483330e5c2a183950ce6000c018800d001203c41a880b48063065c0998181006104ce1cb8543072a00240558957012206543d280b48063037c1cb84eb001600c414c82f1033a275a05fc397001a02fc0cc4031872600c40998ea2833b039c1cb8393292244020cbc197033308f40cc8239016e0974ac04199872e150c1ca83530d0602d20cbc223072e00340cb8199017f06740cf81a5031202fa0d2c0a90475067e1a684bd060106761cb800d001208d411b84e30346066e0b68a4902cd06661cb8543072a000c0cc80670cfa08dc15b80b483330e54848419781ce0e4c1ca800b01be04bc17881ff0e5a1ccc0cb8003054a000c8fd83970a860e540dd8067053a19f405a419780160e5c1c984eb0532275ca879100832b00241a983550121055e0ab81828327039ca4840af81ce02ba017c02f02fd064607380bc8163039c058413d9d4604f4094418781ce24aa06fc0e7010500ae073820b01be00aa0c1c0e717d500d601a817e8303000c094417f81ce043a0bed0f500064282073c0e70d5d032e065849904d905ee0558037030a0cea0bac003012905c60e281c31b6105be00191d702324702020c2f300810526842800322bd03a62b680e9029105ae84a8003233d05a685c800323d1046604f811882c707840a4c56d010504ae0e98062817700dc05580bb02364da491283fb083252fa08dc11b26ed02ee05580bb244a044c1fd40bb815202ea08dc25d017702ac01b823b06ea0d6410c80932aa24802059c26302b102a61c1825d02b1020e83b8083005604ac0e192ae810700ac01c80a920ee020c6b740a9805641dc361810f013e44da015d125005641dc0b58163015e) (q (ReplayFast.packedGroup 6 0x111c0138035050e00fc02a91f323ce4ba46029182806b009c033800300fe00bc7be81191b6a00847284027804e008c0338183006200d400080db005e49d4354813503520a2402180811e1601d404586071c99020611687f904e2015a03ac003239e03a48e840438046019c013818301b60a24018813524ea00340018ed10c0e398c15480e90ff23b92013c0230086019c01392e9000e01d4179805f029e060a03ac00301e5009e033800322da010c013806705e600d402f808700ea181c81d808b1c5101d6179805f00fe362403a80a08087009c0338023001a010c680827b10fa000454f404380064ba47689461007e01fc02a8d22804f008c040802500ce000c013827b0106032c32980430b9e1294303802c808749bc14e82a91d6e010c8c040838102009c012800902ad0206010802702be060a013c187008100960118025004d01e60018f8b03b205a2013c02700f234bc011807f1f5101e600a8fe280d700040bf4027802a3f8c01392e902222d5402a8ffc804f008c0138129030201ac7f080171cdd009e0108031004e2dc2035c1930066036c1438e5480cb0bcc7254059802a023a025c2a901350076835806a800b001400e4049800a012a01dc0050075011600280d8808700141514041800a020201cc005040900b600294a280430014010400f800a003a012c06501bd006e0c08e648033000c0b840178276037a003c0a5000b008c00b80950122001caee8005003200b4213801b022a427a003c091002e001400380190092425200cc017004a028c00c8039000e366a012c019000e428a00cc039002e024404a95dd003207246a54019812a02440168045002e57742138040802f00640488095054e005a00cc005000e247c00c81c500723d5a00cc00500723c4a002c02301060012003c023000e016401680431e9100160488095054e029c0dd81b9016206f41118095005a120c04882a7008600143b786df076255ec29680eb07d605dc03c8109003202640128d00814f47ec0574059800e024404a82a701360162051c091050e569404a4059821a00b2003c0950aae111c02c86c301220a9c7aa9091041a0a1c3a2873d03a21b5c91e8d8f204e001a02cc09500b200b2041c095010600b2050cdb725d23632016c0a1019a00b2050c02301be02840118095054e05f405640a1812a008c153809b012a008c0be81152169001e94f8007004901261438095054e012204ac095019200b204acff51f7602547d480031ffa5654779409b850e012204ac0df1f6d024e3e5803080b3120c02c409181be008a047c0df2199021e07380dc8107039c07e407d81ce574202dc0e700b501c6073875e8003039c000406f81ce06b2035c0e71841018e073818a80c3039c0a3404981ce012202fc0e700e101660738bd680af039c0fc405381ce026a01fc0e700e202f4087923d03d24b12004c00901f500f6073803c8063039c062402d825e05fa011d0f720ca3c9c07290ce80430024085401d8012003a006c03302fd00261c98543001214fc0438053001a0084034801d0b52168c1308a530c0a130c25581a1017202ea00ec02100d20034043801d0d0619f401180b715c2068c0188023005a02e40604031961a05541cb800b09d6020a016c025010e14fc029802d0b4e1574043853f00a600b406b85a68047021c29f8053005a169c006868307260024174805f0046068c0ed94a50b6a0f82016c087001a1a0c0108069006208e2010c00d00a6021c00e8e99015600b4a348091005a014c00480ab012600fc07a8020807f14fc04380530b4602ac0169469244a08dc0048093001a150c302847b00ae4c5c375958e805b021c0299225046e00240558093001a0e5c2a1839500ae0adc05a867d017e1e92006c053010e161c00e839707260e5401f8011005a01a40559225001a3eec25882bd0b6e28344df8865081a028c363878100b228c42ce8a2906d2018486682ab21e1018607390cf0b8e31f40b940598a1e0fba006c08700a600b49128237046a14fca3e8121023e068c2e2800d1862168a006c02d010e014c912947d023e048400480ab01262d44a34800d161e170c11b82350346199c1cb83930a8614e4272846f26ee2dcc06885ec805b00b403580b9004500b6030802d00c6076c169805880d701840d081210049018e02980870726002429f80310b4e553c2dc83e080630974047402d805a02dc06a402d805a014c043853f0062169c1ad82388063018404385b5018201841cb800d072a01ac018802d001a018403182b929a2030c012406b801a00b4030806301fe0ae40eb802480c70d741ab80fe80c300b400e83971d32014c1ca84b10b6e2c34506890100f201bc4ba886506b602dc11c402d803a014c043853f0b52168c5d0826114a608e41bb839702520e54148802d096216dc03e89a4805b0d641cb800d072a00b408381210951014e029806300c2014c03580a102422cf4043406b80c2014c04a8087003a031c1fb809100d6127c0d0409180160e5c33e84eb0532201c4eb82f1219d01ae00480ab0122150c30280f528f9018e1ca800907fa107420c93d280c32b84029800b012a021c00e839500c604cc5e1806107a601aa030c3950a7e0adc1ab806080d70e5c2a18b210c0a13ac403868300d5018e029800b012a021c2c3801d072e0e5401f80110962) (ReplayFast.packedGroup 5 0x3aec123918a801f38b40108d8e8013008c00e8013001e037c01a8009001a00fc00d40098012003c0068ed0801300342e592e90046007400a801301be00d4012820b001e060409e8eb91d0200bc0248dcb0012342200ac01d001e008c0c08013002a007c01a8ec6803f008c0098247003b003c02840138252003e0078015005e38b4013802f003a007c10580230006037c012800f00d2004c00a8397005a172c01a8e2b009200ac67b803b007100d610580df05e604c402682c100021aa4019c1b500ad00b6017801d003e082c011800301be003c0169605029e04c2016c1231ca5009e0178023003e000c06f801d001e4ba456c8c77024d007e017801d001e00546ff82c100e62dc200ec00f002a0074702807d212d0076011800f01be009c104801d005a0a2400f4027801e38da00ec0270046037c01280030026005402e803322fa36cc8d1801d0076002a019c0e301bd00b606f80031c8e038c8f6402780464ba452e800f05ae471c00fc0df0006013c08e8064801f00dc1cb800e8027004c00f80270121007e00a801f234243bc06f81250006033a00fc015003e008c06f806d2321007e01985cf002601dc02c80250b9e1294a5a84c7003e00b2019c0150065007e3038013803e00548c58015003e004c9748059006a02740468023000646b201ac05925d2005402340138122007c00a90e90026000c04e4013802a004c00f803500a601d201ac02500f603b4274403382ea008a009c0130302008a009c01f002a004c8ad80931d81004e00f8033002a004c75d4033802a457c0498ec6803f008c00f805b01be08b40338035010a000c02f8031038a03e40a6401f80ce008c02d804301be08b401a803300c2004c00f809f1d650186001917d22ee041475c403381be4ba47688033002e01e202dc05b25d201848f2802301be022408c809f00f101860338061032248f410592c51e5a3df490980de80c3442c06f8067007e3e0202dc04322ea438c06f8067006a018a021c04300ce082c03f805b004600d40308eca80ff44dc02dc04300ce008c0e2956d0321014601880f91d99010e033807f077e010c86a910b00a2016c74c407fa296441401a800d1dad014e029804302d5014e179811900a6467203ad063213e040484e40718062064c93a852503de18c2031c1c5010a064413d87af077e1562023c04700a9016e0118035804e00d4033800300c60aa402d80e92385018e0b780668087027c0bf4035804e00d4011806701da0094a5a84470086095c00a822d00c604dc04f90391bea01c40108aba80874ba400380ed005e000c51f805f1c8604647294035804a52d401180670006))) (q (ReplayFast.packedGroup 3 0xc4354874702fe003c03880db001209e2007c0290082388a006c0230122001c001817f001a000400781c3007e348a007c0070046000c00081c30032181c6dc400d8122001c011817f00170bcc018800100aa01343548009835200ca001c0230006001e0048129000e01cc0bf400980160024850400ba10e003c005800d2149003e04b80b0801b0b0409481531c02008478a803d1a95002e011800b2122363c04881c300de3d52005c023001e037c094800b002200c409a800c8023052400b8eae801b003472d400f8122008c0108e2d2122000c071919280170044009800f008a0244005909101de571a009c1290046) (q (ReplayFast.packedGroup 1 0x8c001800d01c2348a006c091000e000c00680e523de0244003804b00450036006800f000b05fc0148004801f001c011806b001302440038023005e) (ReplayFast.packedGroup 0 0x2fe024400380230016001c0118003000200140044003800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38335 : (runProg 6 (evenMask 217) (s38335,get4 s38335 0) p38335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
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
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [63] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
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
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h66 h67 h74 h82 h83 h85 h89 h100 h101 h110 h111 h115 h118 h124
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s38335 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3866,(R Z7378 u118 118),(R u1 Z14 1)⟩,⟨Z1095,Z4606,Z1095,Z1095⟩,⟨(R Z2028 u111 111),Z5883,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u124 Z3035 124),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z326 u3 3),Z4068,(R (R Z7520 u82 82) u89 89),(R Z326 u3 3)⟩,⟨Z1312,Z4853,Z1312,Z1312⟩,⟨Z2203,Z6287,Z2203,Z2203⟩,⟨Z3252,Z7081,Z3252,Z3252⟩⟩,⟨⟨(R Z560 u67 67),Z4232,(R Z7615 u83 83),(R Z560 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5127,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2402 48),Z6738,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3462,(R Z7192 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z748,Z4415,Z7764,Z748⟩,⟨(R u96 Z1650 96),Z5287,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2756 u50 50),(R Z6838 u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3680,(R (R Z7283 u74 74) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3884,(R (R Z7406 u82 82) u118 118),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1147 u82 82) u118 118),Z4670,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u112 Z2071 112),Z6006,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z6991 u89 89),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z374,Z4115,(R (R (R Z7539 u37 37) u82 82) u101 101),Z374⟩,⟨Z1363,Z4924,Z1363,Z1363⟩,⟨Z2229,(R Z6413 u83 83),Z2229,Z2229⟩,⟨Z3324,(R Z7104 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z600,Z4270,(R Z7694 u89 89),Z600⟩,⟨(R u96 Z1547 96),Z5185,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2466 48),(R Z6762 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,(R (R Z7214 u74 74) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4446,(R Z7787 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z5433 u100 100),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2833,(R (R Z6860 u37 37) u101 101),Z2833,Z2833⟩,⟨Z3735,(R (R Z7307 u82 82) u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z250,Z3984,(R (R Z7453 u37 37) u101 101),Z250⟩,⟨(R Z1199 u83 83),Z4734,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2133,(R Z6119 u83 83),Z2133,Z2133⟩,⟨Z3139,(R Z7022 u118 118),Z3139,Z3139⟩⟩,⟨⟨Z401,Z4148,(R (R Z7559 u82 82) u118 118),Z401⟩,⟨(R (R Z1412 u83 83) u89 89),Z4980,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z6570 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,Z7141,Z3385,Z3385⟩⟩,⟨⟨Z647,Z4314,(R (R (R Z7711 u37 37) u89 89) u101 101),Z647⟩,⟨(R u32 Z1578 32),Z5217,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2517 113),Z6787,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3557,(R (R Z7244 u74 74) u89 89),Z3557,Z3557⟩⟩,⟨⟨Z991,Z4494,(R (R Z7806 u37 37) u101 101),Z991⟩,⟨Z1822,Z5490,Z1822,Z1822⟩,⟨(R (R Z2890 u118 118) u128 128),Z6891,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩,⟨Z3773,(R Z7328 u83 83),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4024,(R (R Z7491 u82 82) u83 83),(R Z295 u66 66)⟩,⟨(R u96 Z1236 96),Z4773,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2159,(R Z6193 u74 74),Z2159,Z2159⟩,⟨Z3179,(R Z7050 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z519,Z4194,(R Z7591 u83 83),Z519⟩,⟨(R u124 (R u96 Z1457 96) 124),Z5067,(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2340,Z6642,Z2340,Z2340⟩,⟨Z3430,Z7167,Z3430,Z3430⟩⟩,⟨⟨Z676,Z4366,(R (R Z7741 u37 37) u101 101),Z676⟩,⟨(R u32 Z1628 32),Z5250,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2681,(R (R (R Z6810 u37 37) u83 83) u101 101),Z2681,Z2681⟩,⟨Z3633,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3633,Z3633⟩⟩,⟨⟨(R Z1040 u83 83),(R Z4554 u100 100),(R Z7834 u118 118),(R Z1040 u83 83)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R Z5666 u100 100),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨(R u124 Z2984 124),(R Z6915 u74 74),(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z3829,Z7361,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3871,Z7385,(R u65 Z30 65)⟩,⟨(R u21 Z1101 21),Z4622,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u124 Z3081 124),(R Z6956 u82 82),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z334,Z4078,(R Z7524 u82 82),Z334⟩,⟨Z1316,Z4904,Z1316,Z1316⟩,⟨Z2207,Z6314,Z2207,Z2207⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7086 u82 82),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨Z565,Z4246,(R Z7620 u83 83),Z565⟩,⟨Z1519,Z5142,Z1519,Z1519⟩,⟨(R u48 Z2406 48),Z6747,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R (R Z7197 u74 74) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z764,Z4426,(R (R Z7770 u37 37) u101 101),Z764⟩,⟨(R (R u96 Z1658 96) u128 128),Z5306,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2795,Z6844,Z2795,Z2795⟩,⟨Z3699,(R Z7290 u74 74),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z194,Z3919,(R Z7422 u83 83),Z194⟩,⟨(R u21 Z1159 21),Z4680,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2084,(R Z6035 u74 74),Z2084,Z2084⟩,⟨Z3109,Z6998,Z3109,Z3109⟩⟩,⟨⟨Z379,Z4124,(R (R (R Z7543 u37 37) u82 82) u101 101),Z379⟩,⟨Z1375,Z4932,Z1375,Z1375⟩,⟨(R Z2236 u111 111),(R Z6497 u89 89),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3328,(R (R Z7123 u89 89) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z616,Z4279,(R Z7699 u89 89),Z616⟩,⟨(R u96 Z1557 96),(R Z5198 u100 100),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2481 112),(R Z6768 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3515,(R (R Z7220 u74 74) u83 83),Z3515,Z3515⟩⟩,⟨⟨Z894,Z4454,Z7793,Z894⟩,⟨(R (R Z1762 u66 66) u100 100),Z5437,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R Z2839 u115 115),(R Z6869 u118 118),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3756,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z263,Z3990,(R (R Z7461 u37 37) u101 101),Z263⟩,⟨(R u32 Z1206 32),Z4742,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2138,Z6133,Z2138,Z2138⟩,⟨Z3147,(R Z7029 u118 118),Z3147,Z3147⟩⟩,⟨⟨(R u65 Z443 65),Z4158,(R Z7565 u82 82),(R u65 Z443 65)⟩,⟨(R u32 Z1419 32),(R Z5014 u100 100),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R Z6582 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3393,(R (R Z7145 u37 37) u101 101),Z3393,Z3393⟩⟩,⟨⟨Z652,Z4326,(R Z7716 u89 89),Z652⟩,⟨(R u32 Z1582 32),Z5224,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6797 u82 82),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3566,(R (R (R Z7249 u37 37) u74 74) u101 101),Z3566,Z3566⟩⟩,⟨⟨Z999,Z4510,(R (R (R Z7810 u37 37) u101 101) u118 118),Z999⟩,⟨Z1828,Z5540,Z1828,Z1828⟩,⟨(R u113 Z2924 113),Z6899,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3800,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z300,Z4034,(R (R Z7495 u82 82) u83 83),Z300⟩,⟨(R u96 Z1244 96),Z4778,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,(R Z6206 u74 74),Z2170,Z2170⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),(R Z7054 u82 82),(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4200,(R (R (R Z7597 u37 37) u83 83) u101 101),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1474 21),Z5072,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R Z6717 u82 82),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3436,(R (R Z7174 u74 74) u82 82),Z3436,Z3436⟩⟩,⟨⟨Z695,(R Z4382 u100 100),(R (R Z7745 u37 37) u101 101),Z695⟩,⟨(R u32 Z1634 32),Z5260,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 Z2692 49),(R Z6814 u83 83),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3642,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3642,Z3642⟩⟩,⟨⟨(R u21 Z1050 21),(R Z4564 u100 100),Z7841,(R u21 Z1050 21)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5713 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2989,Z6925,Z2989,Z2989⟩,⟨Z3842,(R Z7365 u118 118),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3876,Z7393,Z141⟩,⟨Z1113,Z4634,Z1113,Z1113⟩,⟨(R u48 Z2045 48),(R Z5987 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u124 Z3088 124),(R Z6965 u83 83),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z347 u67 67),Z4086,(R (R (R Z7531 u37 37) u82 82) u101 101),(R Z347 u67 67)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z4911 u100 100),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2212,(R Z6365 u82 82),Z2212,Z2212⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7091 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z573,Z4255,(R Z7630 u83 83),Z573⟩,⟨(R u32 Z1523 32),Z5147,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2410 48),(R (R Z6751 u74 74) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3493,(R (R Z7205 u74 74) u82 82),Z3493,Z3493⟩⟩,⟨⟨(R Z773 u111 111),Z4434,(R (R Z7774 u37 37) u101 101),(R Z773 u111 111)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5345,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2807,Z6850,Z2807,Z2807⟩,⟨Z3707,(R Z7296 u89 89),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3967,(R (R Z7439 u89 89) u118 118),(R u1 Z205 1)⟩,⟨Z1167,Z4692,Z1167,Z1167⟩,⟨Z2110,Z6065,Z2110,Z2110⟩,⟨(R Z3127 u57 57),Z7005,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z385,Z4131,(R Z7548 u82 82),Z385⟩,⟨Z1383,Z4945,Z1383,Z1383⟩,⟨(R Z2241 u111 111),(R (R (R Z6503 u37 37) u89 89) u101 101),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3351,(R (R Z7129 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z622,Z4288,(R Z7703 u89 89),Z622⟩,⟨(R u96 Z1561 96),Z5208,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u49 Z2500 49),Z6773,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3522,(R (R Z7225 u74 74) u83 83),Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4466,(R (R (R Z7798 u37 37) u101 101) u118 118),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5442,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2865,Z6873,Z2865,Z2865⟩,⟨Z3761,(R Z7316 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z275,Z4002,(R (R Z7465 u37 37) u101 101),Z275⟩,⟨(R u32 Z1215 32),Z4754,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2143,Z6146,Z2143,Z2143⟩,⟨Z3155,Z7033,Z3155,Z3155⟩⟩,⟨⟨Z471,Z4166,(R (R Z7581 u83 83) u89 89),Z471⟩,⟨(R u96 Z1440 96),Z5059,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2305,(R (R Z6603 u37 37) u101 101),Z2305,Z2305⟩,⟨Z3399,(R (R Z7149 u37 37) u101 101),Z3399,Z3399⟩⟩,⟨⟨Z660,Z4336,(R Z7728 u89 89),Z660⟩,⟨(R u96 Z1602 96),Z5230,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2628,(R (R Z6801 u82 82) u118 118),Z2628,Z2628⟩,⟨Z3614,(R Z7254 u74 74),Z3614,Z3614⟩⟩,⟨⟨Z1014,Z4526,(R (R Z7814 u37 37) u101 101),Z1014⟩,⟨Z1843,Z5591,Z1843,Z1843⟩,⟨(R u113 Z2936 113),(R (R Z6904 u74 74) u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3821,(R Z7350 u89 89),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z310,Z4052,(R (R Z7499 u82 82) u83 83),Z310⟩,⟨Z1255,Z4799,Z1255,Z1255⟩,⟨(R (R Z2185 u74 74) u110 110),Z6253,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3211,Z7059,Z3211,Z3211⟩⟩,⟨⟨Z539,Z4210,(R Z7603 u83 83),Z539⟩,⟨(R u21 Z1483 21),Z5091,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2351 48),Z6725,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3447,(R Z7179 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4394,Z7751,(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1639 32),Z5264,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R Z6830 u89 89),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,⟨Z3651,(R (R Z7273 u74 74) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u21 Z1057 21),(R Z4582 u100 100),Z7849,(R u21 Z1057 21)⟩,⟨Z2002,Z5743,Z2002,Z2002⟩,⟨Z3018,(R Z6935 u89 89),Z3018,Z3018⟩,⟨Z3849,(R (R Z7370 u37 37) u101 101),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3880,Z7397,Z161⟩,⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4650,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2058 112),(R (R Z5998 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u124 Z3098 124),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z352 u67 67),Z4098,(R Z7535 u82 82),(R Z352 u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4916,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2219,(R Z6374 u82 82),Z2219,Z2219⟩,⟨Z3320,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3320,Z3320⟩⟩,⟨⟨Z588,Z4263,(R (R (R Z7689 u37 37) u89 89) u101 101),Z588⟩,⟨(R u32 Z1533 32),Z5163,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2459 48),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3500,(R (R Z7209 u74 74) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4439,Z7783,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,(R Z5381 u100 100),Z1712,Z1712⟩,⟨Z2817,(R (R Z6856 u37 37) u101 101),Z2817,Z2817⟩,⟨Z3716,(R Z7302 u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3976,Z7447,(R u65 Z225 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4715,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2122,Z6105,Z2122,Z2122⟩,⟨Z3133,(R (R Z7013 u37 37) u101 101),Z3133,Z3133⟩⟩,⟨⟨Z392,Z4138,(R Z7554 u82 82),Z392⟩,⟨(R (R Z1408 u83 83) u89 89),Z4958,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u48 Z2249 48),(R (R Z6538 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,Z7136,Z3372,Z3372⟩⟩,⟨⟨(R Z639 u9 9),Z4299,(R (R (R (R Z7707 u37 37) u89 89) u101 101) u118 118),(R Z639 u9 9)⟩,⟨(R u32 Z1574 32),Z5213,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2509 113),Z6778,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4482,(R (R Z7802 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R Z5464 u100 100),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨Z2876,Z6882,Z2876,Z2876⟩,⟨Z3765,(R Z7323 u83 83),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z288,Z4014,(R Z7469 u118 118),Z288⟩,⟨(R u32 Z1221 32),Z4768,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2151,Z6158,Z2151,Z2151⟩,⟨Z3163,(R (R Z7042 u74 74) u89 89),Z3163,Z3163⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4182,(R (R Z7585 u83 83) u89 89),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),(R Z5063 u100 100),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2314,(R (R Z6614 u37 37) u101 101),Z2314,Z2314⟩,⟨Z3420,Z7159,Z3420,Z3420⟩⟩,⟨⟨Z668,Z4346,(R Z7736 u118 118),Z668⟩,⟨(R u96 Z1606 96),Z5241,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u60 60),(R Z6805 u82 82),(R (R (R Z2652 u50 50) u51 51) u60 60),(R (R (R Z2652 u50 50) u51 51) u60 60)⟩,⟨Z3618,(R Z7261 u74 74),Z3618,Z3618⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4538,Z7820,(R (R Z1036 u82 82) u83 83)⟩,⟨Z1941,Z5606,Z1941,Z1941⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z6909 u37 37) u74 74) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3825,Z7355,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z320,Z4060,(R (R Z7515 u82 82) u89 89),Z320⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4808,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2193,(R Z6274 u118 118),Z2193,Z2193⟩,⟨Z3235,(R Z7068 u82 82),Z3235,Z3235⟩⟩,⟨⟨Z548,Z4218,(R (R (R Z7608 u37 37) u83 83) u101 101),Z548⟩,⟨Z1489,Z5106,Z1489,Z1489⟩,⟨(R u48 Z2361 48),Z6732,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,(R (R Z7183 u74 74) u118 118),Z3455,Z3455⟩⟩,⟨⟨Z735,Z4404,(R Z7760 u118 118),Z735⟩,⟨(R u96 Z1645 96),(R Z5271 u100 100),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2748,(R (R Z6834 u89 89) u118 118),Z2748,Z2748⟩,⟨Z3660,(R Z7277 u74 74),Z3660,Z3660⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4594,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2022,(R Z5759 u100 100),Z2022,Z2022⟩,⟨(R (R Z3025 u51 51) u57 57),Z6945,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z3855,(R (R Z7374 u37 37) u101 101),Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3868,Z7380,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1096 21),Z4614,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z5887 u74 74),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3044,(R Z6953 u82 82),Z3044,Z3044⟩⟩,⟨⟨Z328,Z4070,(R (R Z7521 u82 82) u89 89),Z328⟩,⟨Z1313,Z4854,Z1313,Z1313⟩,⟨Z2204,Z6290,Z2204,Z2204⟩,⟨Z3255,(R (R Z7082 u82 82) u83 83),Z3255,Z3255⟩⟩,⟨⟨(R Z562 u67 67),Z4234,(R Z7616 u83 83),(R Z562 u67 67)⟩,⟨(R Z1516 u85 85),Z5133,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2403 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3463,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3463,Z3463⟩⟩,⟨⟨Z749,Z4416,Z7765,Z749⟩,⟨(R u96 Z1652 96),Z5298,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2757 u50 50),(R (R Z6840 u37 37) u101 101),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3683,(R (R Z7284 u74 74) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3885,(R Z7407 u82 82),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1148,Z4674,Z1148,Z1148⟩,⟨(R u112 Z2076 112),Z6026,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6993 u37 37) u101 101),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z375,Z4118,(R (R (R Z7540 u37 37) u82 82) u101 101),Z375⟩,⟨Z1371,Z4926,Z1371,Z1371⟩,⟨Z2230,(R Z6422 u83 83),Z2230,Z2230⟩,⟨Z3325,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3325,Z3325⟩⟩,⟨⟨(R Z612 u74 74),(R Z4274 u100 100),(R Z7696 u89 89),(R Z612 u74 74)⟩,⟨(R u96 Z1548 96),Z5186,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2467 48),(R Z6763 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3508,(R (R (R Z7216 u74 74) u83 83) u89 89),Z3508,Z3508⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4447,(R Z7790 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u100 100),Z5434,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2834 u115 115),(R (R Z6861 u37 37) u101 101),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3737,(R (R Z7309 u82 82) u89 89),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z255,Z3986,Z7454,Z255⟩,⟨(R (R Z1200 u83 83) u85 85),Z4736,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2134,(R Z6126 u89 89),Z2134,Z2134⟩,⟨Z3141,Z7024,Z3141,Z3141⟩⟩,⟨⟨Z403,(R Z4150 u100 100),(R (R Z7560 u82 82) u118 118),Z403⟩,⟨Z1413,Z4994,Z1413,Z1413⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R Z6571 u37 37) u101 101),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3386,Z7142,Z3386,Z3386⟩⟩,⟨⟨Z648,Z4318,(R (R Z7713 u89 89) u118 118),Z648⟩,⟨(R u32 Z1579 32),Z5218,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2518 113),(R (R Z6793 u82 82) u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,(R (R Z7245 u74 74) u89 89),Z3559,Z3559⟩⟩,⟨⟨Z992,Z4496,(R (R Z7807 u37 37) u101 101),Z992⟩,⟨Z1824,Z5499,Z1824,Z1824⟩,⟨(R Z2891 u128 128),(R (R Z6893 u37 37) u101 101),(R Z2891 u128 128),(R Z2891 u128 128)⟩,⟨Z3774,(R Z7330 u83 83),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4026,(R (R Z7492 u82 82) u83 83),(R Z296 u66 66)⟩,⟨(R u96 Z1238 96),(R Z4774 u100 100),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2162,(R Z6195 u74 74),Z2162,Z2162⟩,⟨Z3181,(R Z7051 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z522,Z4196,(R Z7593 u83 83),Z522⟩,⟨(R u124 (R u96 Z1458 96) 124),Z5068,(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),Z6646,(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3432,Z7168,Z3432,Z3432⟩⟩,⟨⟨Z689,Z4370,(R (R Z7742 u37 37) u101 101),Z689⟩,⟨(R u32 Z1630 32),Z5253,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u49 Z2682 49),(R Z6811 u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3637,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4556 u100 100),(R Z7835 u118 118),(R u21 Z1044 21)⟩,⟨(R (R Z1972 u101 101) u110 110),Z5681,(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨(R u124 Z2985 124),(R Z6916 u74 74),(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z3830,(R (R Z7362 u37 37) u101 101),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3873,Z7386,(R u65 Z31 65)⟩,⟨(R u21 Z1102 21),Z4626,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u48 Z2038 48),(R Z5963 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z3082 124),(R Z6958 u82 82),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z335,Z4080,(R Z7525 u82 82),Z335⟩,⟨Z1317,Z4906,Z1317,Z1317⟩,⟨Z2209,(R (R Z6318 u37 37) u101 101),Z2209,Z2209⟩,⟨(R (R Z3262 u111 111) u128 128),(R (R (R Z7087 u37 37) u82 82) u101 101),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z567,Z4247,(R (R Z7623 u83 83) u118 118),Z567⟩,⟨(R u32 Z1520 32),Z5143,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2407 48),(R Z6748 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3488,(R Z7198 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z767,(R Z4430 u100 100),(R (R (R Z7771 u37 37) u101 101) u118 118),Z767⟩,⟨Z1659,Z5314,Z1659,Z1659⟩,⟨Z2796,Z6845,Z2796,Z2796⟩,⟨Z3703,(R Z7291 u74 74),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3927,(R Z7434 u89 89),(R u1 Z195 1)⟩,⟨(R u21 Z1160 21),Z4686,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6042,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3115,Z7000,Z3115,Z3115⟩⟩,⟨⟨Z380,Z4126,(R (R (R Z7544 u37 37) u82 82) u101 101),Z380⟩,⟨Z1376,Z4937,Z1376,Z1376⟩,⟨(R Z2237 u111 111),(R Z6498 u89 89),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3335,(R Z7124 u89 89),Z3335,Z3335⟩⟩,⟨⟨(R Z617 u74 74),Z4280,(R (R Z7700 u89 89) u118 118),(R Z617 u74 74)⟩,⟨(R u96 Z1558 96),Z5200,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2483 112),Z6769,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3517,(R (R Z7221 u74 74) u83 83),Z3517,Z3517⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4455,Z7794,(R (R Z905 u17 17) u50 50)⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨Z2840,Z6870,Z2840,Z2840⟩,⟨Z3758,(R Z7313 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z267,Z3994,(R (R Z7462 u37 37) u101 101),Z267⟩,⟨(R u32 Z1209 32),Z4745,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2139,(R (R Z6137 u37 37) u101 101),Z2139,Z2139⟩,⟨Z3152,(R Z7030 u118 118),Z3152,Z3152⟩⟩,⟨⟨(R u65 Z447 65),Z4159,(R (R Z7578 u83 83) u89 89),(R u65 Z447 65)⟩,⟨(R u32 Z1424 32),Z5030,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),Z6590,(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,⟨Z3394,(R (R Z7146 u37 37) u101 101),Z3394,Z3394⟩⟩,⟨⟨Z653,(R Z4330 u100 100),(R (R Z7718 u89 89) u118 118),Z653⟩,⟨(R u96 Z1599 96),(R Z5225 u100 100),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2550 113),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R Z7250 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z1001,(R Z4514 u100 100),(R (R (R Z7811 u37 37) u101 101) u118 118),Z1001⟩,⟨Z1834,Z5541,Z1834,Z1834⟩,⟨(R u113 Z2927 113),Z6900,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3810,(R Z7346 u89 89),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z302,Z4042,(R (R (R Z7496 u82 82) u83 83) u118 118),Z302⟩,⟨(R u96 Z1245 96),Z4779,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,(R Z6207 u74 74),Z2176,Z2176⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7055 u83 83),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4202,(R Z7598 u83 83),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1475 21),Z5075,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R (R Z2346 u101 101) u110 110),(R Z6718 u83 83),(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3437,(R (R Z7175 u74 74) u83 83),Z3437,Z3437⟩⟩,⟨⟨Z697,Z4386,(R (R Z7746 u37 37) u101 101),Z697⟩,⟨(R u32 Z1636 32),Z5261,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6816 u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3644,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3644,Z3644⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4566 u100 100),(R Z7846 u118 118),(R u21 Z1051 21)⟩,⟨Z1977,(R Z5716 u100 100),Z1977,Z1977⟩,⟨Z2991,(R Z6927 u118 118),Z2991,Z2991⟩,⟨Z3845,Z7367,Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3877,Z7394,Z158⟩,⟨Z1114,Z4642,Z1114,Z1114⟩,⟨(R u48 Z2047 48),Z5994,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u124 Z3092 124),(R (R Z6966 u83 83) u118 118),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z348 u67 67),Z4090,(R Z7532 u82 82),(R Z348 u67 67)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4912,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2214,(R Z6366 u82 82),Z2214,Z2214⟩,⟨Z3317,(R (R Z7096 u83 83) u89 89),Z3317,Z3317⟩⟩,⟨⟨Z574,Z4258,(R Z7631 u83 83),Z574⟩,⟨(R u32 Z1530 32),(R Z5150 u100 100),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2411 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3495,(R (R Z7206 u74 74) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R Z774 u111 111),Z4435,(R (R Z7775 u37 37) u101 101),(R Z774 u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2810 u51 51),(R Z6851 u118 118),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3708,Z7298,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3971,(R Z7441 u89 89),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1173,Z4703,Z1173,Z1173⟩,⟨Z2112,(R (R Z6070 u37 37) u101 101),Z2112,Z2112⟩,⟨(R Z3130 u57 57),(R (R Z7009 u37 37) u101 101),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z386,Z4134,(R Z7549 u82 82),Z386⟩,⟨Z1396,Z4953,Z1396,Z1396⟩,⟨Z2242,(R Z6525 u89 89),Z2242,Z2242⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩,⟨⟨Z627,Z4290,(R Z7704 u89 89),Z627⟩,⟨Z1570,Z5209,Z1570,Z1570⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6774 u118 118),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3524,(R (R Z7226 u74 74) u83 83),Z3524,Z3524⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4470,(R (R Z7799 u37 37) u101 101),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z5454 u100 100),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2866,(R Z6877 u118 118),Z2866,Z2866⟩,⟨Z3762,(R Z7317 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z276,Z4006,(R (R Z7466 u37 37) u101 101),Z276⟩,⟨(R u32 Z1216 32),Z4757,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,Z6153,Z2144,Z2144⟩,⟨Z3156,Z7035,Z3156,Z3156⟩⟩,⟨⟨Z472,Z4167,(R (R Z7582 u83 83) u89 89),Z472⟩,⟨(R u96 Z1444 96),Z5060,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2307,(R (R Z6605 u37 37) u101 101),Z2307,Z2307⟩,⟨Z3412,(R (R Z7150 u37 37) u101 101),Z3412,Z3412⟩⟩,⟨⟨Z665,Z4338,(R Z7730 u89 89),Z665⟩,⟨(R u96 Z1603 96),Z5236,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2647,(R Z6802 u82 82),Z2647,Z2647⟩,⟨Z3615,(R Z7256 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z1015,Z4530,(R (R Z7815 u37 37) u101 101),Z1015⟩,⟨Z1844,Z5593,Z1844,Z1844⟩,⟨Z2946,(R (R Z6906 u74 74) u89 89),Z2946,Z2946⟩,⟨Z3822,(R Z7351 u89 89),Z3822,Z3822⟩⟩⟩,⟨⟨⟨Z314,Z4054,(R (R Z7512 u82 82) u89 89),Z314⟩,⟨(R (R Z1275 u9 9) u17 17),Z4800,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6257,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3222,(R (R Z7060 u37 37) u101 101),Z3222,Z3222⟩⟩,⟨⟨Z541,Z4211,(R Z7604 u83 83),Z541⟩,⟨(R u21 Z1484 21),Z5093,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2352 48),(R Z6726 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R Z721 u110 110),Z4398,(R Z7754 u118 118),(R Z721 u110 110)⟩,⟨(R u32 Z1642 32),Z5266,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2742,(R (R (R Z6831 u37 37) u89 89) u101 101),Z2742,Z2742⟩,⟨Z3654,(R Z7274 u74 74),Z3654,Z3654⟩⟩,⟨⟨(R u21 Z1058 21),(R Z4583 u100 100),Z7850,(R u21 Z1058 21)⟩,⟨Z2009,Z5745,Z2009,Z2009⟩,⟨(R (R (R Z3020 u51 51) u57 57) u60 60),(R (R Z6938 u37 37) u101 101),(R (R (R Z3020 u51 51) u57 57) u60 60),(R (R (R Z3020 u51 51) u57 57) u60 60)⟩,⟨Z3850,(R (R Z7371 u37 37) u101 101),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3881,(R Z7402 u82 82),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4658,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2064 112),(R (R Z5999 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6987 u89 89) u118 118),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z353,Z4102,(R Z7536 u82 82),Z353⟩,⟨(R (R Z1359 u74 74) u82 82),Z4921,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2223,(R (R Z6381 u82 82) u118 118),Z2223,Z2223⟩,⟨Z3321,(R Z7101 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z590,Z4264,(R Z7691 u89 89),Z590⟩,⟨(R u32 Z1534 32),Z5173,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2460 48),(R Z6758 u74 74),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4442,Z7784,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5422,Z1723,Z1723⟩,⟨Z2821,(R (R Z6857 u37 37) u101 101),Z2821,Z2821⟩,⟨Z3719,Z7303,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3978,Z7450,(R u65 Z231 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4718,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2128,Z6111,Z2128,Z2128⟩,⟨Z3134,(R (R Z7014 u37 37) u101 101),Z3134,Z3134⟩⟩,⟨⟨Z395,Z4142,(R Z7555 u82 82),Z395⟩,⟨(R Z1409 u89 89),Z4959,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2253 48),Z6541,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3378,(R (R Z7137 u37 37) u101 101),Z3378,Z3378⟩⟩,⟨⟨(R Z644 u9 9),Z4306,(R (R (R Z7708 u37 37) u89 89) u101 101),(R Z644 u9 9)⟩,⟨(R u32 Z1575 32),Z5214,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2510 113),Z6783,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R (R Z7241 u74 74) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4486,(R (R (R Z7803 u37 37) u101 101) u118 118),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1819,(R Z5468 u100 100),Z1819,Z1819⟩,⟨Z2885,(R Z6887 u82 82),Z2885,Z2885⟩,⟨Z3767,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z289,Z4016,Z7476,Z289⟩,⟨(R u96 Z1229 96),Z4769,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2155,Z6159,Z2155,Z2155⟩,⟨Z3167,(R Z7044 u74 74),Z3167,Z3167⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4183,(R (R Z7586 u83 83) u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z5064,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2316 u37 37),(R (R Z6618 u37 37) u101 101),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3424,Z7162,Z3424,Z3424⟩⟩,⟨⟨Z669,Z4350,Z7737,Z669⟩,⟨(R u96 Z1607 96),Z5242,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u124 Z2665 124),(R (R Z6807 u83 83) u89 89),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3619,(R Z7262 u74 74),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4539,(R Z7824 u118 118),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1943,(R Z5610 u100 100),Z1943,Z1943⟩,⟨(R u124 Z2973 124),(R (R Z6912 u74 74) u118 118),(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z3826,Z7356,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4062,(R (R Z7516 u82 82) u89 89),(R Z321 u3 3)⟩,⟨Z1307,Z4809,Z1307,Z1307⟩,⟨Z2198,Z6278,Z2198,Z2198⟩,⟨Z3236,(R Z7069 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z550,Z4222,(R (R (R Z7609 u37 37) u83 83) u101 101),Z550⟩,⟨Z1502,Z5107,Z1502,Z1502⟩,⟨(R u48 Z2362 48),(R Z6734 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R Z7184 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z736,Z4406,(R Z7761 u118 118),Z736⟩,⟨(R u96 Z1646 96),(R Z5272 u100 100),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2749,(R Z6835 u89 89),Z2749,Z2749⟩,⟨Z3674,(R (R Z7278 u74 74) u118 118),Z3674,Z3674⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4596,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R (R Z2024 u101 101) u111 111),(R Z5764 u100 100),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R u124 Z3028 124),(R (R Z6948 u82 82) u89 89),(R u124 Z3028 124),(R u124 Z3028 124)⟩,⟨Z3856,(R (R Z7375 u37 37) u101 101),Z3856,Z3856⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3869,Z7381,(R u65 Z28 65)⟩,⟨(R u21 Z1098 21),Z4615,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2030,Z5951,Z2030,Z2030⟩,⟨(R Z3051 u115 115),(R (R Z6954 u82 82) u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z329,Z4071,(R Z7522 u82 82),Z329⟩,⟨Z1314,(R Z4860 u100 100),Z1314,Z1314⟩,⟨Z2205,(R Z6293 u82 82),Z2205,Z2205⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7084 u82 82) u89 89),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R Z563 u67 67),Z4236,(R (R Z7618 u83 83) u118 118),(R Z563 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5138 u100 100),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2404 48),Z6742,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3464,(R Z7195 u74 74),Z3464,Z3464⟩⟩,⟨⟨Z761,Z4418,Z7766,Z761⟩,⟨(R u96 Z1653 96),Z5303,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2759 u50 50),Z6842,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3684,(R Z7287 u74 74),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3886,(R (R (R Z7415 u37 37) u83 83) u101 101),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u21 Z1149 21),Z4676,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2079 u100 100),Z6029,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3105,(R Z6996 u118 118),Z3105,Z3105⟩⟩,⟨⟨Z377,Z4122,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z377⟩,⟨Z1372,Z4929,Z1372,Z1372⟩,⟨Z2231,(R Z6425 u83 83),Z2231,Z2231⟩,⟨Z3326,(R Z7121 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z613 u74 74),(R Z4276 u100 100),(R (R (R Z7697 u37 37) u89 89) u101 101),(R Z613 u74 74)⟩,⟨(R u96 Z1549 96),Z5194,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2469 48),(R Z6765 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R (R Z7217 u74 74) u83 83),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4448,Z7791,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1760 u66 66) u100 100),Z5435,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R Z2835 u115 115),(R (R Z6862 u37 37) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3739,(R Z7310 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z261,Z3987,Z7455,Z261⟩,⟨Z1201,Z4737,Z1201,Z1201⟩,⟨Z2135,(R Z6127 u89 89),Z2135,Z2135⟩,⟨Z3145,(R Z7027 u118 118),Z3145,Z3145⟩⟩,⟨⟨Z404,(R Z4151 u100 100),(R Z7561 u82 82),Z404⟩,⟨(R u32 Z1414 32),Z4996,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2275 112),Z6578,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3388,Z7143,Z3388,Z3388⟩⟩,⟨⟨Z650,Z4320,(R Z7714 u89 89),Z650⟩,⟨(R u32 Z1580 32),Z5220,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2519 113),(R (R Z6795 u82 82) u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,(R (R Z7246 u74 74) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z993,Z4498,(R (R (R Z7808 u37 37) u101 101) u118 118),Z993⟩,⟨Z1825,Z5536,Z1825,Z1825⟩,⟨(R (R Z2892 u118 118) u128 128),(R Z6896 u118 118),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩,⟨Z3793,(R Z7331 u83 83),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4028,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),(R Z298 u66 66)⟩,⟨(R u96 Z1241 96),Z4775,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,(R (R (R Z6201 u37 37) u74 74) u101 101),Z2164,Z2164⟩,⟨Z3182,(R Z7052 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z531,Z4198,(R Z7594 u83 83),Z531⟩,⟨Z1466,Z5069,Z1466,Z1466⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),Z6710,(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3433,Z7169,Z3433,Z3433⟩⟩,⟨⟨Z692,Z4374,(R (R (R Z7743 u37 37) u101 101) u118 118),Z692⟩,⟨(R u32 Z1631 32),(R Z5258 u100 100),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u49 Z2686 49),(R Z6812 u83 83),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3639,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1045 21),(R Z4558 u100 100),Z7837,(R u21 Z1045 21)⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),(R Z5709 u100 100),(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨(R u124 Z2986 124),Z6923,(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z3831,Z7363,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R Z7389 u118 118),(R u65 Z32 65)⟩,⟨(R u21 Z1103 21),Z4628,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u48 Z2039 48),(R Z5973 u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 Z3086 124),(R (R Z6960 u83 83) u89 89),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z336,(R Z4082 u100 100),(R Z7527 u82 82),Z336⟩,⟨Z1327,Z4907,Z1327,Z1327⟩,⟨Z2210,(R (R Z6349 u82 82) u83 83),Z2210,Z2210⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7089 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z568,Z4250,(R Z7628 u83 83),Z568⟩,⟨(R u32 Z1521 32),Z5144,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2408 48),(R Z6749 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3489,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3489,Z3489⟩⟩,⟨⟨Z771,(R Z4431 u100 100),(R (R Z7772 u37 37) u101 101),Z771⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5323,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2797,Z6846,Z2797,Z2797⟩,⟨Z3704,(R Z7293 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3931,(R Z7435 u89 89),(R u1 Z199 1)⟩,⟨(R u21 Z1161 21),Z4687,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6045 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3119,(R (R Z7001 u37 37) u101 101),Z3119,Z3119⟩⟩,⟨⟨Z382,Z4128,(R (R (R Z7545 u37 37) u82 82) u101 101),Z382⟩,⟨Z1377,Z4938,Z1377,Z1377⟩,⟨(R Z2238 u111 111),(R (R (R Z6501 u37 37) u89 89) u101 101),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3337,(R Z7125 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z618,Z4282,(R Z7701 u89 89),Z618⟩,⟨(R u96 Z1559 96),Z5202,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2485 112),Z6770,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3519,(R (R Z7223 u74 74) u83 83),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4462,Z7795,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1770,Z5439,Z1770,Z1770⟩,⟨Z2841,Z6871,Z2841,Z2841⟩,⟨Z3759,(R Z7314 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3996,(R (R (R Z7463 u37 37) u101 101) u118 118),(R Z270 u2 2)⟩,⟨(R u32 Z1210 32),Z4746,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2141,(R (R Z6138 u37 37) u101 101),Z2141,Z2141⟩,⟨Z3153,Z7031,Z3153,Z3153⟩⟩,⟨⟨(R u65 Z450 65),Z4162,(R (R Z7579 u83 83) u89 89),(R u65 Z450 65)⟩,⟨(R u32 Z1425 32),Z5057,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R (R Z6601 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3395,(R (R (R Z7147 u37 37) u101 101) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z654,(R Z4332 u100 100),(R Z7720 u89 89),Z654⟩,⟨(R u96 Z1600 96),Z5226,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2551 113),(R Z6799 u82 82),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,(R Z7251 u74 74),Z3591,Z3591⟩⟩,⟨⟨Z1002,Z4518,(R (R Z7812 u37 37) u101 101),Z1002⟩,⟨Z1840,(R Z5543 u100 100),Z1840,Z1840⟩,⟨(R u113 Z2930 113),(R Z6901 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3813,(R (R Z7348 u89 89) u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z308,Z4043,(R (R Z7497 u82 82) u83 83),Z308⟩,⟨(R u96 Z1247 96),Z4782,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2183 u110 110),(R Z6225 u74 74),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),(R Z7057 u89 89),(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R Z537 u3 3),Z4203,(R Z7599 u83 83),(R Z537 u3 3)⟩,⟨(R u21 Z1477 21),Z5083,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2349 48),(R Z6720 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,(R (R Z7177 u74 74) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z705,Z4390,(R (R Z7747 u37 37) u101 101),Z705⟩,⟨(R u32 Z1637 32),Z5262,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6817 u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3647,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3647,Z3647⟩⟩,⟨⟨(R u21 Z1052 21),(R Z4570 u100 100),(R Z7847 u118 118),(R u21 Z1052 21)⟩,⟨Z1996,Z5733,Z1996,Z1996⟩,⟨Z2997,Z6930,Z2997,Z2997⟩,⟨Z3847,Z7368,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3878,Z7395,Z159⟩,⟨Z1121,Z4643,Z1121,Z1121⟩,⟨(R u48 Z2048 48),Z5995,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u124 Z3093 124),(R Z6967 u83 83),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z349 u67 67),Z4094,(R Z7533 u82 82),(R Z349 u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z4913,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2217,(R (R (R Z6369 u37 37) u82 82) u101 101),Z2217,Z2217⟩,⟨Z3318,(R Z7097 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z581,Z4260,(R Z7632 u83 83),Z581⟩,⟨(R u32 Z1531 32),(R Z5152 u100 100),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2456 48),(R Z6754 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3496,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z3496,Z3496⟩⟩,⟨⟨(R Z775 u111 111),Z4436,(R Z7777 u118 118),(R Z775 u111 111)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5376 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2812 u51 51),Z6852,(R Z2812 u51 51),(R Z2812 u51 51)⟩,⟨Z3710,(R (R Z7299 u37 37) u101 101),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3974,Z7444,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1184,Z4706,Z1184,Z1184⟩,⟨Z2113,(R Z6081 u118 118),Z2113,Z2113⟩,⟨(R Z3131 u57 57),(R (R Z7010 u37 37) u101 101),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z389,Z4135,(R Z7551 u82 82),Z389⟩,⟨Z1405,(R Z4956 u100 100),Z1405,Z1405⟩,⟨(R u48 Z2243 48),Z6533,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩,⟨⟨Z628,Z4294,(R (R (R Z7705 u37 37) u89 89) u101 101),Z628⟩,⟨Z1572,Z5211,Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z6775,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3525,(R (R Z7238 u74 74) u89 89),Z3525,Z3525⟩⟩,⟨⟨Z941,(R Z4474 u100 100),(R (R Z7800 u37 37) u101 101),Z941⟩,⟨(R (R Z1812 u100 100) u115 115),Z5459,(R (R Z1812 u100 100) u115 115),(R (R Z1812 u100 100) u115 115)⟩,⟨Z2872,Z6880,Z2872,Z2872⟩,⟨Z3763,(R Z7318 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z277,(R Z4010 u100 100),(R (R Z7467 u37 37) u101 101),Z277⟩,⟨(R u32 Z1218 32),Z4760,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2145,Z6154,Z2145,Z2145⟩,⟨Z3157,(R Z7037 u74 74),Z3157,Z3157⟩⟩,⟨⟨Z475,Z4171,(R (R (R Z7583 u83 83) u89 89) u118 118),Z475⟩,⟨(R u96 Z1445 96),Z5061,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2308,(R (R Z6607 u37 37) u101 101),Z2308,Z2308⟩,⟨Z3417,(R (R Z7151 u37 37) u101 101),Z3417,Z3417⟩⟩,⟨⟨Z666,Z4342,(R (R Z7733 u37 37) u101 101),Z666⟩,⟨(R u96 Z1604 96),(R Z5237 u100 100),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u60 60),(R Z6803 u82 82),(R (R (R Z2649 u50 50) u51 51) u60 60),(R (R (R Z2649 u50 50) u51 51) u60 60)⟩,⟨Z3616,(R (R (R Z7257 u37 37) u74 74) u101 101),Z3616,Z3616⟩⟩,⟨⟨Z1034,Z4534,(R (R Z7816 u37 37) u101 101),Z1034⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨Z2965,(R Z6907 u74 74),Z2965,Z2965⟩,⟨Z3823,Z7353,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z315,Z4056,(R (R Z7513 u82 82) u89 89),Z315⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4802,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2189,(R (R Z6262 u37 37) u101 101),Z2189,Z2189⟩,⟨Z3228,Z7061,Z3228,Z3228⟩⟩,⟨⟨Z544,Z4212,(R (R (R Z7605 u37 37) u83 83) u101 101),Z544⟩,⟨Z1485,Z5100,Z1485,Z1485⟩,⟨(R u48 Z2359 48),Z6729,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,(R Z7181 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4400,Z7755,(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1643 96),Z5267,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2743,(R Z6832 u89 89),Z2743,Z2743⟩,⟨Z3656,(R Z7275 u74 74),Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1062 21),(R Z4586 u100 100),Z7851,(R u21 Z1062 21)⟩,⟨Z2010,Z5746,Z2010,Z2010⟩,⟨(R (R (R Z3021 u51 51) u57 57) u60 60),Z6940,(R (R (R Z3021 u51 51) u57 57) u60 60),(R (R (R Z3021 u51 51) u57 57) u60 60)⟩,⟨Z3852,(R (R (R Z7372 u37 37) u101 101) u118 118),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3882,(R (R (R Z7403 u37 37) u82 82) u101 101),Z184⟩,⟨(R (R Z1145 u85 85) u118 118),Z4666,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2065 112),Z6002,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6989 u89 89),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z354,Z4106,(R Z7537 u82 82),Z354⟩,⟨Z1360,Z4922,Z1360,Z1360⟩,⟨Z2224,(R Z6393 u82 82),Z2224,Z2224⟩,⟨Z3322,(R (R Z7102 u83 83) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z591,Z4266,(R (R Z7692 u89 89) u118 118),Z591⟩,⟨(R u32 Z1535 32),Z5176,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2461 48),(R (R Z6759 u74 74) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R (R Z7211 u74 74) u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4443,Z7785,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5423,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2822,(R (R (R Z6858 u37 37) u101 101) u118 118),Z2822,Z2822⟩,⟨Z3724,Z7305,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3979,Z7451,(R (R Z244 u85 85) u101 101)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4730,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2130,(R Z6115 u82 82),Z2130,Z2130⟩,⟨Z3135,(R (R Z7015 u37 37) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z398,Z4146,(R (R Z7557 u82 82) u118 118),Z398⟩,⟨(R (R Z1410 u83 83) u89 89),Z4960,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R u48 Z2255 48),(R Z6549 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,Z7138,Z3380,Z3380⟩⟩,⟨⟨Z645,Z4307,(R (R (R Z7709 u37 37) u89 89) u101 101),Z645⟩,⟨(R u32 Z1576 32),Z5215,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2515 113),Z6784,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3553,(R (R Z7242 u74 74) u89 89),Z3553,Z3553⟩⟩,⟨⟨Z989,Z4490,(R (R Z7804 u37 37) u101 101),Z989⟩,⟨Z1820,(R Z5469 u100 100),Z1820,Z1820⟩,⟨(R (R Z2887 u118 118) u128 128),(R Z6888 u83 83),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩,⟨Z3769,(R Z7325 u83 83),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z293,Z4018,Z7484,Z293⟩,⟨(R u96 Z1232 96),Z4770,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2156,Z6166,Z2156,Z2156⟩,⟨Z3175,(R (R (R Z7045 u37 37) u74 74) u101 101),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4186,(R (R (R Z7589 u37 37) u83 83) u101 101),Z512⟩,⟨(R u124 (R u96 Z1452 96) 124),Z5065,(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2318,(R (R Z6622 u37 37) u101 101),Z2318,Z2318⟩,⟨Z3427,(R Z7163 u118 118),Z3427,Z3427⟩⟩,⟨⟨Z670,Z4354,Z7738,Z670⟩,⟨(R u96 Z1608 96),Z5247,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u124 Z2672 124),(R Z6808 u83 83),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3620,(R Z7263 u74 74),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4546,Z7828,(R (R Z1038 u82 82) u83 83)⟩,⟨(R Z1946 u37 37),(R Z5612 u100 100),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2978,(R Z6913 u74 74),Z2978,Z2978⟩,⟨Z3827,Z7359,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4064,(R (R (R Z7517 u82 82) u89 89) u118 118),(R Z322 u3 3)⟩,⟨Z1309,(R Z4816 u100 100),Z1309,Z1309⟩,⟨Z2200,Z6282,Z2200,Z2200⟩,⟨Z3248,(R (R Z7074 u37 37) u101 101),Z3248,Z3248⟩⟩,⟨⟨Z557,Z4226,(R (R (R Z7610 u37 37) u83 83) u101 101),Z557⟩,⟨Z1508,Z5116,Z1508,Z1508⟩,⟨(R u48 Z2363 48),(R Z6735 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3458,(R Z7185 u74 74),Z3458,Z3458⟩⟩,⟨⟨Z745,Z4408,(R Z7762 u118 118),Z745⟩,⟨(R u96 Z1648 96),Z5277,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2750,(R Z6836 u89 89),Z2750,Z2750⟩,⟨Z3675,(R Z7279 u74 74),Z3675,Z3675⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4598,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R (R Z2025 u101 101) u111 111),(R Z5767 u100 100),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R u124 Z3031 124),(R Z6949 u82 82),(R u124 Z3031 124),(R u124 Z3031 124)⟩,⟨Z3857,(R (R Z7376 u37 37) u101 101),Z3857,Z3857⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3870,Z7382,(R u65 Z29 65)⟩,⟨(R u21 Z1100 21),Z4618,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u48 Z2032 48),Z5955,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u124 Z3080 124),(R Z6955 u82 82),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z330,Z4074,(R (R (R Z7523 u37 37) u82 82) u101 101),Z330⟩,⟨Z1315,Z4868,Z1315,Z1315⟩,⟨Z2206,Z6313,Z2206,Z2206⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7085 u82 82),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨(R Z564 u67 67),Z4238,(R Z7619 u83 83),(R Z564 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5141,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2405 48),Z6744,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z7196 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z762,Z4422,(R (R Z7769 u37 37) u101 101),Z762⟩,⟨(R u96 Z1655 96),Z5305,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2787,(R Z6843 u118 118),Z2787,Z2787⟩,⟨Z3697,(R Z7288 u74 74),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3899,(R Z7421 u83 83),(R (R Z192 u67 67) u100 100)⟩,⟨(R u21 Z1151 21),Z4678,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3108,Z6997,Z3108,Z3108⟩⟩,⟨⟨Z378,Z4123,(R (R (R Z7542 u37 37) u82 82) u101 101),Z378⟩,⟨Z1374,Z4931,Z1374,Z1374⟩,⟨Z2235,(R Z6433 u83 83),Z2235,Z2235⟩,⟨Z3327,(R Z7122 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z614 u74 74),Z4278,(R Z7698 u89 89),(R Z614 u74 74)⟩,⟨(R u96 Z1556 96),Z5197,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2471 48),(R Z6766 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3514,(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),Z3514,Z3514⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4450,Z7792,(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1761 u66 66) u100 100),Z5436,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2836 u115 115),Z6863,(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3741,(R Z7311 u82 82),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z262,Z3988,Z7460,Z262⟩,⟨(R u32 Z1203 32),Z4740,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,Z6129,Z2136,Z2136⟩,⟨Z3146,(R Z7028 u118 118),Z3146,Z3146⟩⟩,⟨⟨Z405,Z4154,(R Z7562 u82 82),Z405⟩,⟨(R u32 Z1418 32),Z5007,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z6581 u118 118),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3392,Z7144,Z3392,Z3392⟩⟩,⟨⟨Z651,Z4322,(R Z7715 u89 89),Z651⟩,⟨(R u32 Z1581 32),Z5222,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2520 113),(R Z6796 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3561,(R (R Z7247 u74 74) u89 89),Z3561,Z3561⟩⟩,⟨⟨Z996,Z4506,(R (R (R Z7809 u37 37) u101 101) u118 118),Z996⟩,⟨Z1826,Z5537,Z1826,Z1826⟩,⟨(R u113 Z2921 113),Z6897,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3799,(R Z7344 u89 89),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4030,(R (R Z7494 u82 82) u83 83),(R Z299 u66 66)⟩,⟨(R u96 Z1242 96),Z4777,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2165,Z2165⟩,⟨Z3191,Z7053,Z3191,Z3191⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4199,(R Z7595 u83 83),(R (R Z533 u3 3) u9 9)⟩,⟨(R u21 Z1471 21),Z5071,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6714 u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3434,(R Z7173 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z694,Z4378,(R (R Z7744 u37 37) u101 101),Z694⟩,⟨(R u32 Z1633 32),Z5259,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z6813 u83 83) u118 118),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3641,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R u21 Z1046 21),(R Z4562 u100 100),Z7839,(R u21 Z1046 21)⟩,⟨(R (R (R Z1975 u101 101) u110 110) u118 118),(R Z5712 u100 100),(R (R (R Z1975 u101 101) u110 110) u118 118),(R (R (R Z1975 u101 101) u110 110) u118 118)⟩,⟨(R u124 Z2988 124),(R (R Z6924 u37 37) u101 101),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z3832,Z7364,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3875,Z7392,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u21 Z1105 21),Z4630,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u48 Z2041 48),(R Z5977 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u124 Z3087 124),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z346,(R Z4084 u100 100),(R Z7528 u82 82),Z346⟩,⟨Z1330,Z4910,Z1330,Z1330⟩,⟨Z2211,(R (R Z6357 u82 82) u89 89),Z2211,Z2211⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7090 u82 82) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z569,Z4254,(R Z7629 u83 83),Z569⟩,⟨(R u32 Z1522 32),Z5146,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2409 48),(R (R Z6750 u74 74) u82 82),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3491,Z3491⟩⟩,⟨⟨(R Z772 u111 111),(R Z4432 u100 100),(R (R Z7773 u37 37) u101 101),(R Z772 u111 111)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5330 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2803,(R (R Z6848 u37 37) u101 101),Z2803,Z2803⟩,⟨Z3706,(R Z7294 u83 83),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3959,(R (R (R Z7436 u37 37) u89 89) u101 101),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1164 21),Z4690,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6063,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3121,(R Z7004 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z383,Z4130,(R (R Z7547 u82 82) u118 118),Z383⟩,⟨Z1380,Z4939,Z1380,Z1380⟩,⟨(R Z2240 u111 111),(R (R (R Z6502 u37 37) u89 89) u101 101),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3339,Z7128,Z3339,Z3339⟩⟩,⟨⟨Z621,Z4286,(R Z7702 u89 89),Z621⟩,⟨(R u96 Z1560 96),Z5203,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R Z6771 u37 37) u101 101),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,⟨Z3521,(R (R Z7224 u74 74) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4463,(R (R Z7797 u37 37) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5441,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2864,Z6872,Z2864,Z2864⟩,⟨Z3760,(R (R Z7315 u82 82) u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3998,(R (R Z7464 u37 37) u101 101),(R Z272 u2 2)⟩,⟨(R u32 Z1212 32),Z4751,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2142,(R (R Z6139 u37 37) u101 101),Z2142,Z2142⟩,⟨Z3154,Z7032,Z3154,Z3154⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4164,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1430 32),Z5058,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2301,(R (R Z6602 u37 37) u101 101),Z2301,Z2301⟩,⟨Z3397,(R (R Z7148 u37 37) u101 101),Z3397,Z3397⟩⟩,⟨⟨Z658,Z4334,(R (R Z7724 u89 89) u118 118),Z658⟩,⟨(R u96 Z1601 96),Z5228,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2556 113),(R Z6800 u82 82),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3613,(R (R Z7252 u74 74) u118 118),Z3613,Z3613⟩⟩,⟨⟨Z1005,Z4522,(R (R Z7813 u37 37) u101 101),Z1005⟩,⟨Z1842,(R Z5588 u100 100),Z1842,Z1842⟩,⟨(R u113 Z2933 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3820,(R Z7349 u89 89),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z309,Z4050,(R (R Z7498 u82 82) u83 83),Z309⟩,⟨Z1250,Z4785,Z1250,Z1250⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6237 u82 82),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7058,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4206,(R Z7601 u83 83),(R (R Z538 u3 3) u9 9)⟩,⟨(R u21 Z1480 21),Z5089,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2350 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3446,(R Z7178 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4392,(R Z7749 u118 118),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1638 32),Z5263,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2718 113),(R Z6829 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3649,(R Z7272 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R u21 Z1056 21),(R Z4574 u100 100),(R Z7848 u118 118),(R u21 Z1056 21)⟩,⟨(R Z2001 u37 37),Z5738,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2999,(R Z6932 u82 82),Z2999,Z2999⟩,⟨Z3848,Z7369,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3879,Z7396,Z160⟩,⟨(R (R Z1142 u82 82) u85 85),Z4646,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z5997 u37 37) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 Z3094 124),(R Z6982 u89 89),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z351 u67 67),Z4096,(R (R Z7534 u82 82) u118 118),(R Z351 u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4915,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2218,(R (R (R Z6370 u37 37) u82 82) u101 101),Z2218,Z2218⟩,⟨Z3319,(R Z7098 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z587,Z4262,(R Z7688 u89 89),Z587⟩,⟨(R u32 Z1532 32),Z5158,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2458 48),(R Z6755 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,(R (R Z7208 u74 74) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z777,Z4438,Z7779,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5378 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2813 u51 51),Z6854,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3712,Z7301,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3975,(R (R Z7445 u37 37) u101 101),(R u65 Z221 65)⟩,⟨Z1194,Z4714,Z1194,Z1194⟩,⟨Z2116,(R Z6102 u74 74),Z2116,Z2116⟩,⟨Z3132,(R (R (R Z7011 u37 37) u101 101) u118 118),Z3132,Z3132⟩⟩,⟨⟨Z391,Z4136,(R Z7553 u82 82),Z391⟩,⟨(R (R Z1407 u83 83) u89 89),Z4957,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u48 Z2247 48),(R (R Z6537 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3359,Z7135,Z3359,Z3359⟩⟩,⟨⟨Z634,Z4298,(R (R (R Z7706 u37 37) u89 89) u101 101),Z634⟩,⟨(R u32 Z1573 32),(R Z5212 u100 100),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2508 113),Z6777,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,(R (R Z7239 u74 74) u89 89),Z3528,Z3528⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4478,(R (R Z7801 u37 37) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),Z5460,(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2873,Z6881,Z2873,Z2873⟩,⟨Z3764,(R (R Z7321 u83 83) u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z287,(R Z4012 u100 100),Z7468,Z287⟩,⟨(R u32 Z1219 32),Z4763,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2146,Z6155,Z2146,Z2146⟩,⟨Z3158,(R (R Z7040 u74 74) u83 83),Z3158,Z3158⟩⟩,⟨⟨Z478,Z4174,(R (R Z7584 u83 83) u89 89),Z478⟩,⟨(R u124 (R u96 Z1446 96) 124),Z5062,(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2311,(R (R (R Z6610 u37 37) u101 101) u118 118),Z2311,Z2311⟩,⟨Z3418,(R Z7158 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z667,Z4344,Z7734,Z667⟩,⟨(R u96 Z1605 96),Z5239,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6804 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3617,(R Z7259 u74 74),Z3617,Z3617⟩⟩,⟨⟨Z1035,Z4536,(R (R Z7817 u37 37) u101 101),Z1035⟩,⟨Z1936,Z5603,Z1936,Z1936⟩,⟨(R (R (R Z2970 u50 50) u57 57) u60 60),(R Z6908 u74 74),(R (R (R Z2970 u50 50) u57 57) u60 60),(R (R (R Z2970 u50 50) u57 57) u60 60)⟩,⟨Z3824,(R (R Z7354 u37 37) u101 101),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z316,Z4058,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z316⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4805,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2191,Z6270,Z2191,Z2191⟩,⟨Z3234,Z7064,Z3234,Z3234⟩⟩,⟨⟨Z545,(R Z4214 u100 100),(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z545⟩,⟨(R u21 Z1486 21),Z5104,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2360 48),Z6730,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,(R Z7182 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z724,Z4402,Z7758,Z724⟩,⟨(R u96 Z1644 96),(R Z5269 u100 100),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2744,(R Z6833 u89 89),Z2744,Z2744⟩,⟨Z3658,(R Z7276 u74 74),Z3658,Z3658⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4590,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2013,(R Z5757 u100 100),Z2013,Z2013⟩,⟨(R (R (R Z3023 u51 51) u57 57) u60 60),(R Z6941 u118 118),(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R (R Z3023 u51 51) u57 57) u60 60)⟩,⟨Z3854,(R (R Z7373 u37 37) u101 101),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3883,(R Z7404 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4667,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u112 Z2070 112),Z6005,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6990 u89 89),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z372,Z4114,(R Z7538 u82 82),Z372⟩,⟨Z1362,Z4923,Z1362,Z1362⟩,⟨Z2225,(R Z6409 u83 83),Z2225,Z2225⟩,⟨Z3323,(R Z7103 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4268,(R Z7693 u89 89),Z599⟩,⟨(R u96 Z1546 96),Z5183,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2464 48),(R Z6761 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3505,(R (R Z7212 u74 74) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4444,Z7786,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5432,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2823,(R (R Z6859 u37 37) u101 101),Z2823,Z2823⟩,⟨Z3733,Z7306,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,Z3982,Z7452,Z247⟩,⟨(R Z1198 u85 85),Z4733,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2131,(R Z6118 u83 83),Z2131,Z2131⟩,⟨Z3137,(R Z7017 u118 118),Z3137,Z3137⟩⟩,⟨⟨Z400,Z4147,(R (R Z7558 u82 82) u118 118),Z400⟩,⟨(R Z1411 u83 83),Z4961,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u48 Z2260 48),(R (R Z6569 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3384,Z7139,Z3384,Z3384⟩⟩,⟨⟨Z646,Z4310,(R (R (R Z7710 u37 37) u89 89) u101 101),Z646⟩,⟨(R u32 Z1577 32),Z5216,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2516 113),(R (R Z6785 u37 37) u101 101),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3555,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z990,Z4492,(R (R Z7805 u37 37) u101 101),Z990⟩,⟨Z1821,Z5483,Z1821,Z1821⟩,⟨(R (R Z2888 u118 118) u128 128),(R Z6890 u89 89),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩,⟨Z3771,(R Z7326 u83 83),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4022,(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z294 u66 66)⟩,⟨(R u96 Z1235 96),Z4771,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2158,(R Z6175 u74 74),Z2158,Z2158⟩,⟨Z3176,(R Z7049 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z518,Z4190,(R Z7590 u83 83),Z518⟩,⟨(R u96 Z1456 96),Z5066,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2319 u37 37),(R (R Z6626 u37 37) u101 101),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3428,(R Z7166 u118 118),Z3428,Z3428⟩⟩,⟨⟨Z671,Z4362,Z7740,Z671⟩,⟨Z1624,(R Z5248 u100 100),Z1624,Z1624⟩,⟨(R (R Z2677 u100 100) u115 115),(R Z6809 u83 83),(R (R Z2677 u100 100) u115 115),(R (R Z2677 u100 100) u115 115)⟩,⟨Z3632,(R Z7264 u74 74),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4550,Z7830,(R (R Z1039 u82 82) u83 83)⟩,⟨Z1963,Z5658,Z1963,Z1963⟩,⟨(R u124 Z2983 124),(R Z6914 u74 74),(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z3828,Z7360,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4066,(R (R Z7519 u82 82) u89 89),(R Z323 u3 3)⟩,⟨Z1311,Z4817,Z1311,Z1311⟩,⟨Z2202,Z6285,Z2202,Z2202⟩,⟨Z3250,Z7078,Z3250,Z3250⟩⟩,⟨⟨(R Z559 u67 67),Z4230,(R (R (R Z7611 u37 37) u83 83) u101 101),(R Z559 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5122,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2364 48),(R Z6737 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,(R Z7186 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z747,Z4414,Z7763,Z747⟩,⟨(R u96 Z1649 96),Z5286,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2754,(R Z6837 u89 89),Z2754,Z2754⟩,⟨Z3679,(R Z7280 u74 74),Z3679,Z3679⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4602,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R (R Z2027 u101 101) u111 111),Z5800,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R u124 Z3032 124),(R Z6950 u82 82),(R u124 Z3032 124),(R u124 Z3032 124)⟩,⟨Z3861,Z7377,Z3861,Z3861⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38335 ok38335)
