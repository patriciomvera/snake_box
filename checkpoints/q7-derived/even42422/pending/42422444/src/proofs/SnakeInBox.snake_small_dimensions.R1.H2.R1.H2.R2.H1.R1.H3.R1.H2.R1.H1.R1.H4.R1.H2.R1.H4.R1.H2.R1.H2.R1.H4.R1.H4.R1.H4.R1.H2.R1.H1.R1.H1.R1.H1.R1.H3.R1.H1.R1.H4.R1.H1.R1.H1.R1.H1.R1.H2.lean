import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s25863 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 963859941058854942) (lf 1204363) (lf 1204363)) (node (lf 11879653521) (lf 10805583892) (lf 11879653521) (lf 11879653521)) (node (lf 16174948497) (lf 1062958370958917652) (lf 16174948497) (lf 16174948497)) (lf 9298289549712696230074)) (node (node (lf 10035389090458612408334) (lf 1144014371850010678) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 67623924949019) (lf 1098986069003108385) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 9076743922658138800150) (lf 5973401625) (lf 5973401625)) (lf 3440927)) (node (node (lf 102814874558611) (lf 9297870661063897497616) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564861) (lf 9224281840953506480140) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 13153894436) (lf 663585) (lf 663585)) (lf 3375445)) (node (node (lf 161631296618535) (lf 6862945487022662680606) (lf 161631296618535) (lf 161631296618535)) (node (lf 1486246157188972619) (lf 129751902421006) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132507057856689) (lf 1098987168514752562) (lf 132507057856689) (lf 132507057856689)) (lf 774708755769425936))) (node (node (node (lf 13423149200) (lf 981877088682983464) (lf 13423149200) (lf 13423149200)) (node (lf 64324987412501) (lf 10804936724) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 15570108436) (lf 64327135158341) (lf 64327135158341)) (lf 139104597409980)) (node (node (lf 1946361877) (lf 1080973872671359048) (lf 1946361877) (lf 1946361877)) (node (lf 4094074909) (lf 78074720927756) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905995) (lf 909811792090546202) (lf 52232909905995) (lf 52232909905995)) (lf 3326251)) (node (node (lf 15944730714125) (lf 6862900447727854010392) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 1044913185855012878) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577798375) (lf 1108000964973576228) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 163834346553390) (lf 6641611579735509680158) (lf 163834346553390) (lf 163834346553390)) (node (lf 114912724082885) (lf 84664945688596) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980549845) (lf 1108019656671526962) (lf 16980549845) (lf 16980549845)) (lf 734173610880778264))) (node (node (node (lf 95117487743115) (lf 810743601377476654) (lf 95117487743115) (lf 95117487743115)) (node (lf 65425170161703) (lf 84664811528218) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106587207) (lf 909809593067274262) (lf 48934106587207) (lf 48934106587207)) (lf 3285391)) (node (node (lf 100615582834835) (lf 981901277938794580) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 693631310845132812) (lf 1564735) (lf 1564735)) (node (lf 137453651968154) (lf 7748524308352129875994) (lf 137453651968154) (lf 137453651968154)) (lf 3375425)) (node (node (lf 52228882915351) (lf 8043492070646436053020) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 9076491716680959082510) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 137447141163046) (lf 893035) (lf 893035)) (lf 3457393)) (node (node (lf 1062952877965025420) (lf 8043600158137004769310) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 52232104534087) (lf 135247849357332) (lf 52232104534087) (lf 52232104534087)) (node (lf 17114783927) (lf 9224317901636362715206) (lf 17114783927) (lf 17114783927)) (lf 878288799225069596))) (node (node (node (lf 1216014783430770703) (lf 927840490224205876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639157) (lf 108856349081633) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 945838390623223830) (lf 135804250415315) (lf 135804250415315)) (lf 3408153)) (node (node (lf 12416393367) (lf 6346364587667236257808) (lf 12416393367) (lf 12416393367)) (node (lf 12819292319) (lf 1062926485121449996) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 134148203528228) (lf 6376054863) (lf 6376054863)) (lf 3195211)) (node (node (lf 855771900802154638) (lf 7379535384781250838556) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 13490512069) (lf 1125977980355788814) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639725) (lf 1126015363751493670) (lf 139104127639725) (lf 139104127639725)) (lf 3473789)) (node (node (lf 3288719401) (lf 8043618178033072422952) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 127550328553492) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 129757942218856) (lf 2056315) (lf 2056315)) (lf 1144003926019784732)))) (node (node (node (node (lf 106663500726410) (lf 1135014319085289502) (lf 106663500726410) (lf 106663500726410)) (node (lf 32439284441139) (lf 76968230133772) (lf 32439284441139) (lf 32439284441139)) (node (lf 1522266157846528083) (lf 945866977925742612) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 68727732084797)) (node (node (lf 114908697059469) (lf 954865386523361338) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001528610971) (lf 1062958370958917665) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 137449020801046) (lf 14564384981) (lf 14564384981)) (lf 3178789)) (node (node (lf 120409073885339) (lf 6346382606463792283672) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548473) (lf 129751768203276) (lf 1548473) (lf 1548473)) (node (lf 1712289) (lf 1062958370958917668) (lf 1712289) (lf 1712289)) (lf 3359063)) (node (node (lf 26940786663461) (lf 8043537107742221467678) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634058123378647646346) (lf 82465788182548) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132506722107568) (lf 13556596786) (lf 132506722107568) (lf 132506722107568)) (lf 837759150552727568))) (node (node (node (lf 10403029131) (lf 810742501865848876) (lf 10403029131) (lf 10403029131)) (node (lf 12617973941) (lf 115454224113684) (lf 12617973941) (lf 12617973941)) (node (lf 102762089264516544363790356) (lf 16509747220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14093889002893577273406)) (node (node (lf 5704458261) (lf 954875282128011340) (lf 5704458261) (lf 5704458261)) (node (lf 8389107741) (lf 76968364245004) (lf 8389107741) (lf 8389107741)) (node (lf 50033349713947) (lf 1125984577425555482) (lf 50033349713947) (lf 50033349713947)) (lf 3195187)) (node (node (lf 51129237069837) (lf 8043618169236979400728) (lf 51129237069837) (lf 51129237069837)) (node (lf 117111747322053) (lf 1125977980355641358) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129453998121) (lf 1099008059235991588) (lf 62129453998121) (lf 62129453998121)) (lf 3228003)) (node (node (lf 4094009381) (lf 7527055295275178770462) (lf 4094009381) (lf 4094009381)) (node (lf 112713566560397) (lf 945840589646282772) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135041812513849524) (lf 108864805060676) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 783715955561054232))) (node (node (node (lf 112711552966797) (lf 918829992434565166) (lf 112711552966797) (lf 112711552966797)) (node (lf 104465954168982) (lf 10335035418) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426915254295) (lf 1107967979624366102) (lf 65426915254295) (lf 65426915254295)) (lf 3547567)) (node (node (lf 100615985488019) (lf 981902377450422358) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 9224065668171392303116) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 9076707896060143026202) (lf 8389369947) (lf 8389369947)) (lf 3506497)) (node (node (lf 86440483642843358226989070) (lf 6862945485923151052828) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1035945575865442498) (lf 882783596853886990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846266603) (lf 1098986069003108390) (lf 16846266603) (lf 16846266603)) (lf 3178869)) (node (node (lf 3288719399) (lf 7896044219945569435678) (lf 3288719399) (lf 3288719399)) (node (lf 114912858300559) (lf 108856349081620) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204310323415) (lf 115462277578826) (lf 140204310323415) (lf 140204310323415)) (lf 810737553593761820))) (node (node (node (lf 113810124972175) (lf 1080962877555081268) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622761) (lf 107762944606258) (lf 12416622761) (lf 12416622761)) (node (lf 135804250415255) (lf 1098960780235522070) (lf 135804250415255) (lf 135804250415255)) (lf 3244315)) (node (node (lf 32437673631771) (lf 6862891436130552741904) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325151) (lf 1044912086343630860) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 108856349179940) (lf 6375989279) (lf 6375989279)) (lf 3342667)) (node (node (lf 270361) (lf 9297996768450533867548) (lf 270361) (lf 270361)) (node (lf 128107132035269) (lf 1098956382189010958) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057627309) (lf 16509747238) (lf 132507057627309) (lf 132507057627309)) (lf 3383707)) (node (node (lf 3288702993) (lf 8043618184630142189620) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 135247849472020) (lf 7583965257) (lf 7583965257)) (node (lf 69827243499579) (lf 137455463252086) (lf 69827243499579) (lf 69827243499579)) (lf 878296495940796446)))) (node (node (node (node (lf 303125) (lf 810740302842593320) (lf 303125) (lf 303125)) (node (lf 168229171806259) (lf 675618011645919246) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953392339) (lf 1098989367538040852) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672121417788)) (node (node (lf 14026940557) (lf 1080966176089964602) (lf 14026940557) (lf 14026940557)) (node (lf 137451571470490) (lf 1098993765584617505) (lf 137451571470490) (lf 137451571470490)) (node (lf 14564368585) (lf 84665751076890) (lf 14564368585) (lf 14564368585)) (lf 3326247)) (node (node (lf 120409073901723) (lf 7526974227183351070744) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 675618010907705358) (lf 1515681) (lf 1515681)) (node (lf 1990887) (lf 1044946171204288548) (lf 1990887) (lf 1990887)) (lf 3440987)) (node (node (lf 10920940896786848227364) (lf 7379472335485979164702) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 59928551710789) (lf 891795194289242132) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 14093533234) (lf 16443662547) (lf 16443662547)) (lf 954852740864573456))) (node (node (node (lf 13624369291) (lf 918828892922937388) (lf 13624369291) (lf 13624369291)) (node (lf 16376103093) (lf 82472029437974) (lf 16376103093) (lf 16376103093)) (node (lf 134704738771155) (lf 693636809342795798) (lf 134704738771155) (lf 134704738771155)) (lf 140204511772862)) (node (node (lf 1237015) (lf 1135019267223158860) (lf 1237015) (lf 1237015)) (node (lf 16980091067) (lf 909804095509004300) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357895706) (lf 1062934181702942746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391797)) (node (node (lf 85837127663781805736230924) (lf 6641539521041959993372) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 116561924366530) (lf 7231799294908138962958) (lf 116561924366530) (lf 116561924366530)) (node (lf 128108608430249) (lf 16778215460) (lf 128108608430249) (lf 128108608430249)) (lf 3178857)) (node (node (lf 7315234829) (lf 9297942726354516951070) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323533) (lf 2550431764) (lf 130306155323533) (lf 130306155323533)) (node (lf 205617131085878) (lf 8707908145663846449220) (lf 205617131085878) (lf 205617131085878)) (lf 837759151089598488))) (node (node (node (lf 918828892453707914) (lf 981880387217866798) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1107989974287310998) (lf 8657453092) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 891795194289373206) (lf 65426781003799) (lf 65426781003799)) (lf 3408145)) (node (node (lf 963870386017198226) (lf 1080983768276009050) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4228243487) (lf 891789696731217932) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 134150754304026) (lf 6241820701) (lf 6241820701)) (lf 3227975)) (node (node (lf 87421577519247) (lf 8043555121041219354652) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259987013) (lf 1098956382188896270) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 1107994367903711270) (lf 68727060930637) (lf 68727060930637)) (lf 3449251)) (node (node (lf 104465417232526) (lf 9371783745845017919518) (lf 104465417232526) (lf 104465417232526)) (node (lf 936862535504150670) (lf 311316) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577896681) (lf 9224434997425697816650) (lf 16577896681) (lf 16577896681)) (lf 918823944650850332))) (node (node (node (lf 783713206245908618) (lf 900819991971561526) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515689) (lf 135247849472033) (lf 1515689) (lf 1515689)) (node (lf 135804116066455) (lf 9002893895968383074326) (lf 135804116066455) (lf 135804116066455)) (lf 3375389)) (node (node (lf 1270046982769180699) (lf 6420178585559972954128) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 499769) (lf 7453367388276404027404) (lf 499769) (lf 499769)) (node (lf 778321) (lf 409636) (lf 778321) (lf 778321)) (lf 3490125)) (node (node (lf 1319065) (lf 9298077833243826683932) (lf 1319065) (lf 1319065)) (node (lf 15638012101) (lf 7748524301755060109326) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218401956012) (lf 945863679390810162) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506559)) (node (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 945863679390810132) (lf 14027448521) (lf 14027448521)) (lf 140204713140443) (lf 819744752982736926)))) (node (node (node (node (lf 13490135185) (lf 918826693899681832) (lf 13490135185) (lf 13490135185)) (node (lf 33538661834789) (lf 10805690382) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206032956583854226) (lf 14093533204) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139105067180221)) (node (node (lf 10403111059) (lf 918844288233209928) (lf 10403111059) (lf 10403111059)) (node (lf 4094124077) (lf 639588114242846732) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 1062934181702828058) (lf 14564270233) (lf 14564270233)) (lf 3195179)) (node (node (lf 8043618172539944263818) (lf 6198817661073102192664) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630403) (lf 882783596853755918) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1126010965704917028) (lf 1925283) (lf 1925283)) (lf 3408225)) (node (node (lf 3959808045) (lf 7895981169550786134046) (lf 3959808045) (lf 3959808045)) (node (lf 59928551661581) (lf 10066509844) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1126029657402867762) (lf 2007157) (lf 2007157)) (lf 1134996725959720976))) (node (node (node (lf 42334217707533) (lf 981879287706239020) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 10805755926) (lf 65424767508519) (lf 65424767508519)) (node (lf 118761551708356) (lf 9076491721079005593622) (lf 118761551708356) (lf 118761551708356)) (lf 1056893)) (node (node (lf 47832447049751) (lf 1080977171206242382) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 9395404812) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 7748515301152875118618) (lf 138003407790235) (lf 138003407790235)) (lf 3391803)) (node (node (lf 846764701413228684) (lf 7526983236581629083676) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 179225630408775) (lf 9076473702282449567758) (lf 179225630408775) (lf 179225630408775)) (node (lf 15638012073) (lf 115454224252966) (lf 15638012073) (lf 15638012073)) (lf 3285391)) (node (node (lf 130304812884109) (lf 7600869293167915466782) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 111055640756244) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577880279) (lf 7748542346939895201862) (lf 16577880279) (lf 16577880279)) (lf 927831143637172248))) (node (node (node (lf 43432789811215) (lf 819754099167117364) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 1318948) (lf 3825655833) (lf 3825655833)) (node (lf 103366625961301253300994070) (lf 1107967979624382486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3522833)) (node (node (lf 10330428900450345598996) (lf 1144046257687216240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819325103) (lf 9395535884) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 108856349081636) (lf 6376087639) (lf 6376087639)) (lf 3424585)) (node (node (lf 7010483411371519295630) (lf 6862999529118679597084) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12101532535098593321028) (lf 1044913185855160334) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 13429788193594314407980) (lf 1126010965704917030) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375485)) (node (node (lf 104465417232526) (lf 8043744273325080887326) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 107756703334420) (lf 1712209) (lf 1712209)) (node (lf 135256306679992) (lf 9224480033421971603530) (lf 135256306679992) (lf 135256306679992)) (lf 981874339434151964))) (node (node (node (lf 927837191354310794) (lf 963870386754863158) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341811) (lf 1044942874347372612) (lf 4228341811) (lf 4228341811)) (node (lf 1108003719927611542) (lf 111060741341206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3490077)) (node (node (lf 87421711769747) (lf 7526983229984559317008) (lf 87421711769747) (lf 87421711769747)) (node (lf 466977) (lf 8707754992490189996044) (lf 466977) (lf 466977)) (node (lf 761889) (lf 909834881834975268) (lf 761889) (lf 761889)) (lf 3195219)) (node (node (lf 3557105701) (lf 8855419025868775440412) (lf 3557105701) (lf 3557105701)) (node (lf 1663051) (lf 111060204470286) (lf 1663051) (lf 1663051)) (node (lf 13577380161132188794928) (lf 909835981346619442) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 734172510832263184)) (node (node (lf 16174686383) (lf 9298140900131284402234) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 1126007667169984532) (lf 16174948557) (lf 16174948557)) (lf 9372081034555501134042) (lf 900827138461597726))))) (node (node (node (node (node (lf 1335435) (lf 981874339568369694) (lf 1335435) (lf 1335435)) (node (lf 16174686377) (lf 134151224172660) (lf 16174686377) (lf 16174686377)) (node (lf 8855378520966094717072) (lf 13288128532) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9372076526007534436538)) (node (node (lf 10035389090458612408332) (lf 900822190994817082) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8254873627) (lf 1107993268392067105) (lf 8254873627) (lf 8254873627)) (node (lf 5973385289) (lf 9076861016248450646038) (lf 5973385289) (lf 5973385289)) (lf 3473695)) (node (node (lf 120407060603027) (lf 6715398548333900709904) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564857) (lf 8707809035685718540300) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 1107993268392067108) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391829)) (node (node (lf 161631833489447) (lf 7379454321087469649950) (lf 161631833489447) (lf 161631833489447)) (node (lf 120410416455883) (lf 134149948997646) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789224625) (lf 1107994367903711282) (lf 132506789224625) (lf 132506789224625)) (lf 783715955024183312))) (node (node (node (lf 13423149208) (lf 1080956280485314600) (lf 13423149208) (lf 13423149208)) (node (lf 33538661720085) (lf 107756703195156) (lf 33538661720085) (lf 33538661720085)) (node (lf 46734814781461) (lf 15838576660) (lf 46734814781461) (lf 46734814781461)) (lf 2089087)) (node (node (lf 29139004497941) (lf 1135017068199903304) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 675616911396077580) (lf 8389107765) (lf 8389107765)) (node (lf 52232909905947) (lf 945840589646381082) (lf 52232909905947) (lf 52232909905947)) (lf 3391789)) (node (node (lf 33537051025429) (lf 8043492068447412797464) (lf 33537051025429) (lf 33537051025429)) (node (lf 5167980613) (lf 1062927584632930318) (lf 5167980613) (lf 5167980613)) (node (lf 15638257863) (lf 1126015363751493668) (lf 15638257863) (lf 15638257863)) (lf 3539297)) (node (node (lf 1417261) (lf 6715398556030482104350) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 84665750994964) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549813) (lf 7453376426261984362564) (lf 16980549813) (lf 16980549813)) (lf 878288798956634136))) (node (node (node (lf 112709673787531) (lf 819750800632234030) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633159703) (lf 88521021112346) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254355) (lf 945838390623109142) (lf 65426915254355) (lf 65426915254355)) (lf 3350935)) (node (node (lf 100615985504407) (lf 1080980469741125716) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 693631311784656908) (lf 4228341815) (lf 4228341815)) (node (lf 1126020317460381850) (lf 108861986488346) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408193)) (node (node (lf 34636696870927) (lf 8855148809891132719132) (lf 34636696870927) (lf 34636696870927)) (node (lf 963883583378350274) (lf 9224065669270903930894) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8255266891) (lf 909834881834975270) (lf 8255266891) (lf 8255266891)) (lf 3482023)) (node (node (lf 129754989961356) (lf 7379535385880762466334) (lf 129754989961356) (lf 129754989961356)) (node (lf 43435743043599) (lf 137447141048340) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781943) (lf 127556637229126) (lf 16577781943) (lf 16577781943)) (lf 756694358065217564))) (node (node (node (lf 87420906365067) (lf 954862087988478004) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639145) (lf 115459526115366) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 1044917583901769750) (lf 119311441748119) (lf 119311441748119)) (lf 3424537)) (node (node (lf 14563877015) (lf 6420151563962208682000) (lf 14563877015) (lf 14563877015)) (node (lf 17114325175) (lf 9395552268) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 135247849373732) (lf 8523604055) (lf 8523604055)) (lf 3244363)) (node (node (lf 1318945) (lf 7822257242551085383708) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 1044913185855258638) (lf 14027399367) (lf 14027399367)) (node (lf 130307900154029) (lf 15570108454) (lf 130307900154029) (lf 130307900154029)) (lf 3506557)) (node (node (lf 3288719377) (lf 8043618180232095678508) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 129749620244500) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 137454792163436) (lf 69827377979483) (lf 69827377979483)) (lf 756694358199435294)))) (node (node (node (node (lf 172045) (lf 1144003926154002462) (lf 172045) (lf 172045)) (node (lf 1378133375436881971) (lf 88520081686540) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 185823237144659) (lf 1044946171204288532) (lf 185823237144659) (lf 185823237144659)) (lf 114852675792889672658419804)) (node (node (lf 14026940559) (lf 963872585778118714) (lf 14026940559) (lf 14026940559)) (node (lf 104466222637210) (lf 13288874054) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 9076897045045469675542) (lf 14564384969) (lf 14564384969)) (lf 3211559)) (node (node (lf 102815008776339) (lf 6420169582758764707864) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548465) (lf 9003074034455920082956) (lf 1548465) (lf 1548465)) (node (lf 14497218720) (lf 13288128548) (lf 14497218720) (lf 14497218720)) (lf 3424599)) (node (node (lf 57727112241189) (lf 9297915704756752678942) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478159274122) (lf 82465922400276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1085497268139327664) (lf 1107996566926999602) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 900809545336029200))) (node (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 134153036562613) (lf 1318932) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400632852) (lf 1126034055449444372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14093889002893308837950)) (node (node (lf 46732801155093) (lf 963882481382768716) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107381) (lf 76969169551372) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694811) (lf 882790193923768346) (lf 67626072694811) (lf 67626072694811)) (lf 3227955)) (node (node (lf 85835946946058649289785356) (lf 6198817663272125448220) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 954875284611965122) (lf 5682272792713718054926) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 197919610052648) (lf 1126029657402867748) (lf 197919610052648) (lf 197919610052648)) (lf 3260771)) (node (node (lf 3020201997) (lf 7600842271570151194654) (lf 3020201997) (lf 3020201997)) (node (lf 130305886871693) (lf 1044919782924828692) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 8707773037675025088580) (lf 2023543) (lf 2023543)) (lf 878297595049787416))) (node (node (node (lf 774704907479523466) (lf 927837191689322542) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135252682408119) (lf 10805788698) (lf 135252682408119) (lf 135252682408119)) (node (lf 65427317907539) (lf 1125982378402283542) (lf 65427317907539) (lf 65427317907539)) (lf 3260687)) (node (node (lf 118209782210711) (lf 1080981569252753494) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 76968364376076) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 115459056353306) (lf 6241869853) (lf 6241869853)) (lf 3522881)) (node (node (lf 86441664369572614550798358) (lf 8043537106642709839900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 909805195020763150) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1107993268392067110) (lf 15906726091) (lf 15906726091)) (lf 3211639)) (node (node (lf 3288719375) (lf 8043618172535514284062) (lf 3288719375) (lf 3288719375)) (node (lf 114912858267791) (lf 111055640772628) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310323383) (lf 9076743951245441122378) (lf 140204310323383) (lf 140204310323383)) (lf 819744752848519196))) (node (node (node (lf 113811198713999) (lf 1135006073083625524) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416622745) (lf 108856349179937) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164807) (lf 1107967979624480790) (lf 135804116164807) (lf 135804116164807)) (lf 3277083)) (node (node (lf 50029859676187) (lf 8043483056850111528976) (lf 50029859676187) (lf 50029859676187)) (node (lf 9371806279240076607646) (lf 1062926485121548300) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 111055640870948) (lf 8523603999) (lf 8523603999)) (lf 3391821)) (node (node (lf 270353) (lf 9371783744745506291740) (lf 270353) (lf 270353)) (node (lf 14027399365) (lf 7305793436785970806798) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 16778215462) (lf 139104127393965) (lf 139104127393965)) (lf 3408255)) (node (node (lf 7583703085) (lf 8043618185729653817398) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 137447141163028) (lf 5436416017) (lf 5436416017)) (lf 13946306040904549089338) (lf 783715955963707422)))) (node (node (node (node (lf 565269) (lf 819747502097350696) (lf 565269) (lf 565269)) (node (lf 1482805) (lf 78073982910478) (lf 1482805) (lf 1482805)) (node (lf 8929206034056162730178) (lf 1126010965704917012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 114852675792886373586534460)) (node (node (lf 114910844559501) (lf 1135009371618508858) (lf 114910844559501) (lf 114910844559501)) (node (lf 137451705688218) (lf 1126015363751493665) (lf 137451705688218) (lf 137451705688218)) (node (lf 1777877) (lf 891797393312612378) (lf 1777877) (lf 1777877)) (lf 3424553)) (node (node (lf 6862900449933387776138) (lf 7600761203478323494936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1450145) (lf 78067741655054) (lf 1450145) (lf 1450145)) (node (lf 1892547) (lf 1062960569982205988) (lf 1892547) (lf 1892547)) (lf 3490139)) (node (node (lf 15637815465) (lf 7527046288075924013086) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 909809593067159572) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846348531) (lf 1108000964973576242) (lf 16846348531) (lf 16846348531)) (lf 963859940119330832))) (node (node (node (lf 1155085) (lf 927836092177694764) (lf 1155085) (lf 1155085)) (node (lf 134153036562613) (lf 882787994900373526) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319301) (lf 7231817313704694988822) (lf 134704470319301) (lf 134704470319301)) (lf 17114808510)) (node (node (lf 30238650343447) (lf 1144026466477916236) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 945832893064839180) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 10335174682) (lf 138003407855819) (lf 138003407855819)) (lf 3359031)) (node (node (lf 103914386186381) (lf 6715326497336932417564) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 7305586271203111387150) (lf 1630279) (lf 1630279)) (node (lf 16175145161) (lf 107756703334438) (lf 16175145161) (lf 16175145161)) (lf 3211625)) (node (node (lf 59926403915789) (lf 6715425577628246376478) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 3355738132) (lf 130305886822541) (lf 130305886822541)) (node (lf 205616661053494) (lf 127556503011396) (lf 205616661053494) (lf 205616661053494)) (lf 878304192119652376))) (node (node (node (lf 918828892453732493) (lf 1080959579020197934) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135252682399894) (lf 107762944606244) (lf 135252682399894) (lf 135252682399894)) (node (lf 65427317907527) (lf 909809593067290646) (lf 65427317907527) (lf 65427317907527)) (lf 3440913)) (node (node (lf 963870386419859607) (lf 1135026963804553306) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341871) (lf 909804095509135372) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 135250265948186) (lf 8389369933) (lf 8389369933)) (lf 3293511)) (node (node (lf 105014032031895) (lf 9297933718055750565916) (lf 105014032031895) (lf 105014032031895)) (node (lf 57730333745223) (lf 1107963581577854990) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930605) (lf 945866977925742630) (lf 68727060930605) (lf 68727060930605)) (lf 3187075)) (node (node (lf 12752126127) (lf 8043681222930297585694) (lf 12752126127) (lf 12752126127)) (node (lf 114363102478478) (lf 134148203528212) (lf 114363102478478) (lf 114363102478478)) (node (lf 16577896665) (lf 134153975529546) (lf 16577896665) (lf 16577896665)) (lf 927831143905607708))) (node (node (node (lf 927828394321764490) (lf 918834390481076278) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515673) (lf 137449758998578) (lf 1515673) (lf 1515673)) (node (lf 1108004270019068102) (lf 9224254824853300346902) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3391773)) (node (node (lf 1270064574955225115) (lf 6641539514444890226704) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 499761) (lf 8707745985290935238668) (lf 499761) (lf 499761)) (node (lf 778273) (lf 135247849472036) (lf 778273) (lf 778273)) (lf 3359055)) (node (node (lf 1319057) (lf 8043708243428550230044) (lf 1319057) (lf 1319057)) (node (lf 15638077641) (lf 108861181181966) (lf 15638077641) (lf 15638077641)) (node (lf 1135037413930401964) (lf 1044942872669356082) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539327)) (node (node (lf 11879702701) (lf 8043735281518988918842) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 1044942872669356052) (lf 16174948559) (lf 16174948559)) (lf 140204713140411) (lf 837759151492251678)))) (node (node (node (node (lf 13490266265) (lf 927833893154439208) (lf 13490266265) (lf 13490266265)) (node (lf 64325524299827) (lf 9530515470) (lf 64325524299827) (lf 64325524299827)) (node (lf 8929206034056095482002) (lf 1098993765584617492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105000128748)) (node (node (lf 14161207443) (lf 927851485340483656) (lf 14161207443) (lf 14161207443)) (node (lf 4094124061) (lf 639588115316588556) (lf 4094124061) (lf 4094124061)) (node (lf 1777817) (lf 10335059994) (lf 1777817) (lf 1777817)) (lf 3244331)) (node (node (lf 8043618171440365453450) (lf 6346391613663047041048) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663171) (lf 891790796242714638) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1062964968028782628) (lf 1990819) (lf 1990819)) (lf 3440993)) (node (node (lf 7181033517) (lf 8043555122140730982430) (lf 7181033517) (lf 7181033517)) (node (lf 100344827939109294114947140) (lf 1098960780235292692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727329169461) (lf 16375513138) (lf 68727329169461) (lf 68727329169461)) (lf 1144003925214478352))) (node (node (node (lf 5167620109) (lf 1080958479508570156) (lf 5167620109) (lf 5167620109)) (node (lf 30239992635415) (lf 1107967979624341526) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915848402) (lf 82465922514966) (lf 134154915848402) (lf 134154915848402)) (lf 1056881)) (node (node (lf 1252030385236410391) (lf 1135020366734786638) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16980091053) (lf 1098955282677137420) (lf 16980091053) (lf 16980091053)) (node (lf 137453652033738) (lf 107762474844186) (lf 137453652033738) (lf 137453652033738)) (lf 3506491)) (node (node (lf 103364831715468) (lf 7600770212876601507868) (lf 103364831715468) (lf 103364831715468)) (node (lf 179226167279687) (lf 9224047654872394416142) (lf 179226167279687) (lf 179226167279687)) (node (lf 1080992019110232232) (lf 129749620244518) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3375473)) (node (node (lf 103365905588364) (lf 7896017198347805163550) (lf 103365905588364) (lf 103365905588364)) (node (lf 1062962225558880396) (lf 115454224138260) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880247) (lf 8707773038774536716358) (lf 16577880247) (lf 16577880247)) (lf 954852741401444376))) (node (node (node (lf 43433863553039) (lf 837768497676632116) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 134148203511841) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 882787994900512790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543)) (node (node (lf 84628054252200188107210772) (lf 1144052854756982908) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 1098955282677268492) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 111055640772644) (lf 6376087631) (lf 6376087631)) (lf 3490121)) (node (node (lf 720663361889681550) (lf 8043591149838238384156) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 114912455614661) (lf 9529769998) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429734148749316948012) (lf 14093533222) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3391869)) (node (node (lf 12752117902) (lf 8855419026968287068190) (lf 12752117902) (lf 12752117902)) (node (lf 5436465229) (lf 108856349179924) (lf 5436465229) (lf 5436465229)) (node (lf 135256306548920) (lf 135254024044626) (lf 135256306548920) (lf 135256306548920)) (lf 981891931620196380))) (node (node (node (lf 1187857) (lf 981884785264377910) (lf 1187857) (lf 1187857)) (node (lf 4228341787) (lf 1062957271447273505) (lf 4228341787) (lf 4228341787)) (node (lf 1777753) (lf 9076707893861119770646) (lf 1777753) (lf 1777753)) (lf 3522845)) (node (node (lf 87421711769739) (lf 7822131135164449013776) (lf 87421711769739) (lf 87421711769739)) (node (lf 1056825) (lf 108861046964236) (lf 1056825) (lf 1056825)) (node (lf 1056857) (lf 945863679390810148) (lf 1056857) (lf 1056857)) (lf 3227987)) (node (node (lf 3557138469) (lf 9298140883638609985564) (lf 3557138469) (lf 3557138469)) (node (lf 50033081294923) (lf 115458251046926) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161131920359472) (lf 1044943972181000242) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 734173610343907344)) (node (node (lf 11879686313) (lf 9371927876426256826426) (lf 11879686313) (lf 11879686313)) (node (lf 14027432081) (lf 909835981346619412) (lf 14027432081) (lf 14027432081)) (lf 9372081034555501134010) (lf 918823944785068062))))) (node (node (node (node (node (lf 1335443) (lf 1080953531370700830) (lf 1335443) (lf 1335443)) (node (lf 16174686353) (lf 137449759055994) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1098987168514752532) (lf 1728595) (lf 1728595)) (lf 2072701)) (node (node (lf 9731956877) (lf 918836589504331834) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665754) (lf 909835981346619425) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 134150485868566) (lf 5973385241) (lf 5973385241)) (lf 3490079)) (node (node (lf 102814874558603) (lf 8043618164838932889616) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564849) (lf 115458116829196) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1126007667169984548) (lf 1777873) (lf 1777873)) (lf 3424597)) (node (node (lf 161631833538599) (lf 7600815249972386922526) (lf 161631833538599) (lf 161631833538599)) (node (lf 8634058124478226456770) (lf 135249460641806) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506990739632) (lf 1126008766681628722) (lf 132506990739632) (lf 132506990739632)) (lf 810737552788455440))) (node (node (node (lf 109962438312080) (lf 1144006675268616232) (lf 109962438312080) (lf 109962438312080)) (node (lf 64324987297813) (lf 107762944606228) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158293) (lf 1099008059235991572) (lf 64327135158293) (lf 64327135158293)) (lf 14093889002893577470014)) (node (node (lf 46731190542357) (lf 1144024267454660680) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 693631310173995020) (lf 4094009373) (lf 4094009373)) (node (lf 52232909840411) (lf 10335076378) (lf 52232909840411) (lf 52232909840411)) (lf 3506477)) (node (node (lf 51129237069845) (lf 9297870665461944008728) (lf 51129237069845) (lf 51129237069845)) (node (lf 5704851525) (lf 9529622542) (lf 5704851525) (lf 5704851525)) (node (lf 16577781959) (lf 15570108452) (lf 16577781959) (lf 16577781959)) (lf 3162467)) (node (node (lf 3288703013) (lf 6862972508620426952734) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 891797393312530452) (lf 114912724082829) (lf 114912724082829)) (node (lf 16443416757) (lf 7748524331441874059332) (lf 16443416757) (lf 16443416757)) (lf 774708756306296856))) (node (node (node (lf 95118293082253) (lf 837765199141748782) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855638) (lf 88521021210650) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 10066624534) (lf 65426915254343) (lf 65426915254343)) (lf 3482023)) (node (node (lf 118208171548823) (lf 1135023665269669972) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 8707556834106585333772) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 9224263834251578359834) (lf 6241869909) (lf 6241869909)) (lf 3440961)) (node (node (lf 52228882915343) (lf 9297870667660967264284) (lf 52228882915343) (lf 52228882915343)) (node (lf 1035941177416278210) (lf 78067876003854) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1007723) (lf 945863679390810150) (lf 1007723) (lf 1007723)) (lf 3506545)) (node (node (lf 1062952877965025420) (lf 7527109338470707314718) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322848423588720590862) (lf 3355754516) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16577650871) (lf 129755660517446) (lf 16577650871) (lf 16577650871)) (lf 774708756574732316))) (node (node (node (lf 113809185431691) (lf 963869287243235380) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639129) (lf 311329) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415303) (lf 1062931982679687190) (lf 135804250415303) (lf 135804250415303)) (lf 3490073)) (node (node (lf 972878685320454294) (lf 6862873421732043227152) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819226783) (lf 1107962482066243596) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 137447141064740) (lf 6376054815) (lf 6376054815)) (lf 3260747)) (node (node (lf 270367) (lf 8043618171436002656284) (lf 270367) (lf 270367)) (node (lf 14564270279) (lf 1062927584633176078) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091597) (lf 15838576678) (lf 139104396091597) (lf 139104396091597)) (lf 3539325)) (node (node (lf 7583703087) (lf 9298140892434703007788) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 409620) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979451) (lf 9076897092324469669996) (lf 69827377979451) (lf 69827377979451)) (lf 878294296917508126)))) (node (node (node (node (lf 303117) (lf 774711505823563816) (lf 303117) (lf 303117)) (node (lf 168228903354419) (lf 891789696731193356) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505580115) (lf 1062960569982205972) (lf 185823505580115) (lf 185823505580115)) (lf 114852675792889672658419772)) (node (node (lf 114910844559503) (lf 981886984287633466) (lf 114910844559503) (lf 114910844559503)) (node (lf 137451705696443) (lf 945866983227408458) (lf 137451705696443) (lf 137451705696443)) (node (lf 1777879) (lf 9224470997635414523926) (lf 1777879) (lf 1777879)) (lf 3260711)) (node (node (lf 102815008776331) (lf 6862891440528599253016) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548449) (lf 9224434963340837355532) (lf 1548449) (lf 1548449)) (node (lf 2900074) (lf 1098987168514752548) (lf 2900074) (lf 2900074)) (lf 3359067)) (node (node (lf 57727649128487) (lf 6420241643651337650206) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 82466727706644) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 1126010965704917042) (lf 16577896691) (lf 16577896691)) (lf 918823943845543952))) (node (node (node (lf 10403045515) (lf 837764099630121004) (lf 10403045515) (lf 10403045515)) (node (lf 134153036562613) (lf 134148203487252) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726248130400518164) (lf 1126035154961088532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140204578889919)) (node (node (lf 46732801187861) (lf 981896879892283468) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107373) (lf 882782497342128140) (lf 12685107373) (lf 12685107373)) (node (lf 67626072629275) (lf 891797393312727066) (lf 67626072629275) (lf 67626072629275)) (lf 3277107)) (node (node (lf 85837127663781805736280084) (lf 6346391615862070296604) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112163609419970) (lf 675618011981463566) (lf 112163609419970) (lf 112163609419970)) (node (lf 1621357445551554600) (lf 16375513124) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309923)) (node (node (lf 7315234853) (lf 7822203200455068467230) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323589) (lf 10334978068) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975031351) (lf 115461874925636) (lf 69826975031351) (lf 69826975031351)) (lf 810737553325326360))) (node (node (node (lf 918820095555379338) (lf 954858789453594670) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974287310998) (lf 3355738145) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003847) (lf 82466727837718) (lf 65426781003847) (lf 65426781003847)) (lf 3293455)) (node (node (lf 819742003801809042) (lf 1135024764781297750) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309023) (lf 76969169682444) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 127553684439066) (lf 6241820749) (lf 6241820749)) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 6641602571436743295004) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 44535120453701) (lf 1062927584633061390) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 945864778902454310) (lf 16846250187) (lf 16846250187)) (lf 3252619)) (node (node (lf 4228243495) (lf 8855274911780210950174) (lf 4228243495) (lf 4228243495)) (node (lf 113813078204559) (lf 115454224154644) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310192311) (lf 127556905664586) (lf 140204310192311) (lf 140204310192311)) (lf 837759151358033948))) (node (node (node (lf 96217938911371) (lf 1144013272338382900) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515701) (lf 108862456250418) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 7748515298953851863062) (lf 118211661586583) (lf 118211661586583)) (lf 3293467)) (node (node (lf 50031738724379) (lf 6198817656675055681552) (lf 50031738724379) (lf 50031738724379)) (node (lf 516153) (lf 1098955282677383180) (lf 516153) (lf 516153)) (node (lf 778333) (lf 115454224252964) (lf 778333) (lf 778333)) (lf 3440973)) (node (node (lf 1319071) (lf 7822338307344378200092) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 8707745986390446866446) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135039063399416012) (lf 1108019656671526950) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3441023)) (node (node (lf 3288670225) (lf 8043681238323460374586) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 891820483057057812) (lf 7583965201) (lf 7583965201)) (lf 140204713140467) (lf 878297595452440606)))) (node (node (node (node (lf 565285) (lf 837761900606865448) (lf 565285) (lf 565285)) (node (lf 31339638579237) (lf 891790796242821134) (lf 31339638579237) (lf 31339638579237)) (node (lf 8043744303020015894674) (lf 1044950569250865172) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 139105067245805)) (node (node (lf 14027202705) (lf 1144016570873266234) (lf 14027202705) (lf 14027202705)) (node (lf 1548349) (lf 16510099574) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 909811792090529818) (lf 14564368537) (lf 14564368537)) (lf 3506473)) (node (node (lf 8043492070650799079562) (lf 7895909108658213191704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295642878112) (lf 78067875872782) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1892515) (lf 13556596772) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 15637881001) (lf 7600833264370896437278) (lf 15637881001) (lf 15637881001)) (node (lf 59928551710733) (lf 945838390622994452) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 1126015363751493682) (lf 16577880275) (lf 16577880275)) (lf 981874338628845584))) (node (node (node (lf 24740957921293) (lf 954857689941966892) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499191) (lf 882787998994300950) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 8707556839604143472662) (lf 134704738771141) (lf 134704738771141)) (lf 17114775742)) (node (node (lf 47830836387863) (lf 963883580894396494) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 1044912086343385100) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 1098962979258777626) (lf 120410684874907) (lf 120410684874907)) (lf 3424567)) (node (node (lf 87971467575436) (lf 6862900449926877265948) (lf 87971467575436) (lf 87971467575436)) (node (lf 47834058006599) (lf 7748308128972945932302) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175145129) (lf 108856349179942) (lf 16175145129) (lf 16175145129)) (lf 3178861)) (node (node (lf 90673421238059478307602444) (lf 6862999530218191224862) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062963875027697860) (lf 107756703219732) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1684415537855774774) (lf 9076843027138708570180) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 900809545872900120))) (node (node (node (lf 1171471) (lf 1135002774548742190) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 108856349065249) (lf 1515577) (lf 1515577)) (node (lf 65427317907479) (lf 945838390623125526) (lf 65427317907479) (lf 65427317907479)) (lf 3457297)) (node (node (lf 963870386419851410) (lf 1144034163059310682) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 945832893064970252) (lf 8523341855) (lf 8523341855)) (node (lf 6241755165) (lf 137449289236506) (lf 6241755165) (lf 6241755165)) (lf 3342663)) (node (node (lf 105014032031887) (lf 7600842270470639566876) (lf 105014032031887) (lf 105014032031887)) (node (lf 12101460473106039095364) (lf 1125977980355772430) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129722466349) (lf 13556596774) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)) (node (node (lf 11812593806) (lf 8043699237328807100446) (lf 11812593806) (lf 11812593806)) (node (lf 114363102445710) (lf 135247849373716) (lf 114363102445710) (lf 114363102445710)) (node (lf 16577798361) (lf 135253487173706) (lf 16577798361) (lf 16577798361)) (lf 954852741669879836))) (node (node (node (lf 927837190414786698) (lf 927841589735833654) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1531963) (lf 891820483057057825) (lf 1531963) (lf 1531963)) (node (lf 972895731106496662) (lf 7748524306153106620438) (lf 972895731106496662) (lf 972895731106496662)) (lf 3440925)) (node (node (lf 1270064576834273307) (lf 6862900443329807499280) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 499745) (lf 107761535320076) (lf 499745) (lf 499745)) (node (lf 761945) (lf 137447141163044) (lf 761945) (lf 761945)) (lf 3440975)) (node (node (lf 29140078370853) (lf 8043735265026314502172) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638143177) (lf 9002902898769591320590) (lf 15638143177) (lf 15638143177)) (node (lf 1135039063399170220) (lf 13153894450) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 734170311808974864)) (node (node (lf 11879702697) (lf 8043744288718243676218) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 13153894420) (lf 14027448465) (lf 14027448465)) (lf 139105067032763) (lf 878304192522305566)))) (node (node (node (node (lf 11275534480) (lf 954855490918711336) (lf 11275534480) (lf 11275534480)) (node (lf 29140480991253) (lf 88521021014036) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1126015363751493652) (lf 1744981) (lf 1744981)) (lf 139105000128700)) (node (node (lf 14161240211) (lf 954873083104755784) (lf 14161240211) (lf 14161240211)) (node (lf 8389107771) (lf 639588116256112652) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1125984577425539098) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 6420178589958019465240) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1728707) (lf 909805195020632078) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 14093533220) (lf 1597603) (lf 1597603)) (lf 3473761)) (node (node (lf 163834346455084) (lf 8855211861385427648542) (lf 163834346455084) (lf 163834346455084)) (node (lf 100344827939109294114947084) (lf 1107967979624251412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 204517015191604) (lf 16509747250) (lf 204517015191604) (lf 204517015191604)) (lf 734172511369134104))) (node (node (node (lf 42334217805837) (lf 1135001675037114412) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258023) (lf 1107967980363235350) (lf 65424633258023) (lf 65424633258023)) (node (lf 134154915848388) (lf 82466727821334) (lf 134154915848388) (lf 134154915848388)) (lf 3219847)) (node (node (lf 1252047979033067543) (lf 1144027565989544014) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16980091037) (lf 1125976880844013580) (lf 16980091037) (lf 16980091037)) (node (lf 120410617757850) (lf 9224254827052323602458) (lf 120410617757850) (lf 120410617757850)) (lf 3522875)) (node (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 179226167328839) (lf 693632411296284686) (lf 179226167328839) (lf 179226167328839)) (node (lf 1925227) (lf 409638) (lf 1925227) (lf 1925227)) (lf 3408241)) (node (node (lf 129754989985965) (lf 8043591150937750011934) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062963875027648652) (lf 129749620129812) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114783975) (lf 9224281872839343685702) (lf 17114783975) (lf 17114783975)) (lf 963859940656201752))) (node (node (node (lf 43433863667727) (lf 900818892459933748) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639449) (lf 137447141048353) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 891795194289471510) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3277079)) (node (node (lf 10330573028833030774806) (lf 5756068777307456864272) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325179) (lf 76969169698828) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 115454224154660) (lf 8523604059) (lf 8523604059)) (lf 3539273)) (node (node (lf 855771900802187414) (lf 6863008536317934354460) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 119310502125765) (lf 1098956382188912654) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788191944845393964) (lf 1098993765584617510) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3416479)) (node (node (lf 1450033) (lf 9298140884738121613342) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 111055640870932) (lf 5436465225) (lf 5436465225)) (node (lf 135255501242552) (lf 137453047332946) (lf 135255501242552) (lf 135255501242552)) (lf 1080953531236483100))) (node (node (node (lf 10035389081661512728588) (lf 1080963977066709046) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3959840795) (lf 13153894433) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 8560235088593331830806) (lf 5973401685) (lf 5973401685)) (lf 3359007)) (node (node (lf 102815008792731) (lf 7895918111459421437968) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 8707773006888699510796) (lf 401441) (lf 401441)) (node (lf 729121) (lf 1044942872669356068) (lf 729121) (lf 729121)) (lf 3277139)) (node (node (lf 1315079681447624741) (lf 9371927859933582409756) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1486246156383649867) (lf 9224317870850037137422) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 111225898279994892218925104) (lf 1062958370958917682) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 878288798419763216)) (node (node (lf 11879686289) (lf 9298113888429124780108) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 945864778902454292) (lf 16174948553) (lf 16174948553)) (lf 9372081034555501002938) (lf 927831144039825438))))) (node (node (node (node (node (lf 1597587) (lf 1134996726899245086) (lf 1597587) (lf 1597587)) (node (lf 8855234388183685070992) (lf 639588115115261964) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 50033618231379) (lf 1126008766681628692) (lf 50033618231379) (lf 50033618231379)) (lf 68727732084845)) (node (node (lf 97316511015053) (lf 927843788759089210) (lf 97316511015053) (lf 97316511015053)) (node (lf 138001394393243) (lf 945864784204152902) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 135249997512726) (lf 5973286937) (lf 5973286937)) (lf 3522847)) (node (node (lf 120407060603019) (lf 5829873772398985314328) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564833) (lf 127552744914956) (lf 1564833) (lf 1564833)) (node (lf 1777825) (lf 945864778902454308) (lf 1777825) (lf 1777825)) (lf 3539285)) (node (node (lf 1384489) (lf 7895963155152276619294) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 137448483930126) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506990543024) (lf 945866977925742642) (lf 132506990543024) (lf 132506990543024)) (lf 819744752043212816))) (node (node (node (lf 9597722763) (lf 783720904101576748) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 111061479538708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 16375513108) (lf 64327135043605) (lf 64327135043605)) (lf 115457138711704186634616894)) (node (node (lf 3556974613) (lf 927853684363739212) (lf 3556974613) (lf 3556974613)) (node (lf 8389107757) (lf 76968230027276) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694859) (lf 1107970178647638042) (lf 67626072694859) (lf 67626072694859)) (lf 3162419)) (node (node (lf 33537051025421) (lf 7600842268271616311320) (lf 33537051025421) (lf 33537051025421)) (node (lf 5704884293) (lf 1098956382188765198) (lf 5704884293) (lf 5704884293)) (node (lf 1908841) (lf 15838576676) (lf 1908841) (lf 1908841)) (lf 3195235)) (node (node (lf 7315267629) (lf 7379481342685233922078) (lf 7315267629) (lf 7315267629)) (node (lf 130305886871749) (lf 909811792090447892) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664330421) (lf 8707755023276515573828) (lf 139104664330421) (lf 139104664330421)) (lf 878296495538143256))) (node (node (node (lf 112710479126669) (lf 900815593925050414) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322647) (lf 891797393312587802) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106488855) (lf 1098960780235407382) (lf 48934106488855) (lf 48934106488855)) (lf 3514795)) (node (node (lf 118209782161559) (lf 1144030864524427348) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 84671790792716) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 111061009776666) (lf 6241869901) (lf 6241869901)) (lf 3473729)) (node (node (lf 52231030431771) (lf 9371657643955939688476) (lf 52231030431771) (lf 52231030431771)) (node (lf 1035945575462789314) (lf 78068681310222) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876619) (lf 13153894438) (lf 876619) (lf 876619)) (lf 3539313)) (node (node (lf 1433647) (lf 7822257243650597011486) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 107756703236116) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310421719) (lf 135253218738246) (lf 140204310421719) (lf 140204310421719)) (lf 783715955829489692))) (node (node (node (lf 96217938927759) (lf 981883685752750132) (lf 96217938927759) (lf 96217938927759)) (node (lf 1515703) (lf 1318950) (lf 1515703) (lf 1515703)) (node (lf 119311441649815) (lf 10066739222) (lf 119311441649815) (lf 119311441649815)) (lf 3522841)) (node (node (lf 1269787) (lf 5829873768000938803216) (lf 1269787) (lf 1269787)) (node (lf 17114325167) (lf 909804095509250060) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 107756703334436) (lf 8523604047) (lf 8523604047)) (lf 3293515)) (node (node (lf 270365) (lf 8855274910680699322396) (lf 270365) (lf 270365)) (node (lf 15638012103) (lf 9529868302) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091565) (lf 16375513126) (lf 139104396091565) (lf 139104396091565)) (lf 3359103)) (node (node (lf 3288703017) (lf 7600878309163263246382) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 134148203626516) (lf 5436448785) (lf 5436448785)) (node (lf 68727731871803) (lf 135256305746036) (lf 68727731871803) (lf 68727731871803)) (lf 774708756708950046)))) (node (node (node (node (lf 565261) (lf 783718705078321192) (lf 565261) (lf 565261)) (node (lf 168229171789875) (lf 10805673996) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505596499) (lf 13556596756) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792889672658288700)) (node (node (lf 11879456909) (lf 981891933633462330) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261210) (lf 13557309514) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 9224480004834669281302) (lf 14564384921) (lf 14564384921)) (lf 3309863)) (node (node (lf 120407194820747) (lf 7379400274593406222360) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515697) (lf 135249326424076) (lf 1515697) (lf 1515697)) (node (lf 1925351) (lf 945866977925742628) (lf 1925351) (lf 1925351)) (lf 3391835)) (node (node (lf 10920940896786848227366) (lf 6862963501421172195358) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 59928820162635) (lf 882787994900283412) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846332147) (lf 1062964968028782642) (lf 16846332147) (lf 16846332147)) (lf 927831143100301328))) (node (node (node (lf 13624270987) (lf 900814494413422636) (lf 13624270987) (lf 13624270987)) (node (lf 16376070325) (lf 137449758998548) (lf 16376070325) (lf 16376070325)) (node (lf 119311307530437) (lf 693636808537489430) (lf 119311307530437) (lf 119311307530437)) (lf 17114808566)) (node (node (lf 5704687637) (lf 1080976071694614604) (lf 5704687637) (lf 5704687637)) (node (lf 12685107357) (lf 891789696731086860) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 909811792090644506) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309875)) (node (node (lf 85837127663781805736280076) (lf 6420178592157042720796) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561655931074) (lf 675618012786769934) (lf 116561655931074) (lf 116561655931074)) (node (lf 197919140020264) (lf 16509747236) (lf 197919140020264) (lf 197919140020264)) (lf 3342691)) (node (node (lf 7315365933) (lf 8043564129339985739806) (lf 7315365933) (lf 7315365933)) (node (lf 114912724033677) (lf 1125984577425457172) (lf 114912724033677) (lf 114912724033677)) (node (lf 205617131085910) (lf 9224317900536851087428) (lf 205617131085910) (lf 205617131085910)) (lf 819744752580083736))) (node (node (node (lf 918828891648401546) (lf 963865988708352046) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135252279746710) (lf 10804936740) (lf 135252279746710) (lf 135252279746710)) (node (lf 47834326425623) (lf 882787994900414486) (lf 47834326425623) (lf 47834326425623)) (lf 3375377)) (node (node (lf 963857191877664914) (lf 1144031964036055126) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8523341879) (lf 882782497342259212) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 9224434971037418749978) (lf 8389369941) (lf 8389369941)) (lf 3211591)) (node (node (lf 86441664369572614550765582) (lf 6862963500321660567580) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 48933166964805) (lf 9529753614) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 13288128550) (lf 1941613) (lf 1941613)) (lf 3277175)) (node (node (lf 3154436111) (lf 9297996769550045495326) (lf 3154436111) (lf 3154436111)) (node (lf 114363102478534) (lf 129749620146196) (lf 114363102478534) (lf 114363102478534)) (node (lf 9372058511608756486326) (lf 129755928952906) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 900809546141335580))) (node (node (node (lf 113811198828687) (lf 837769597188259894) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416524441) (lf 134151224066098) (lf 12416524441) (lf 12416524441)) (node (lf 135804116164759) (lf 107762206408726) (lf 135804116164759) (lf 135804116164759)) (lf 3326235)) (node (node (lf 50031738740763) (lf 6346391609265000529936) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 1125976880844259340) (lf 516129) (lf 516129)) (node (lf 778329) (lf 129749620244516) (lf 778329) (lf 778329)) (lf 3457357)) (node (node (lf 1319069) (lf 8043699236229295472668) (lf 1319069) (lf 1319069)) (node (lf 14564270277) (lf 107761669537806) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399415980) (lf 909834881834975282) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473791)) (node (node (lf 7583703081) (lf 8043699252721969889338) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 909834881834975252) (lf 14027448525) (lf 14027448525)) (lf 140204713140459) (lf 810737553727979550)))) (node (node (node (node (lf 11342651537) (lf 900812295390167080) (lf 11342651537) (lf 11342651537)) (node (lf 64325255864371) (lf 9529729038) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929188018558074372242) (lf 1062964968028782612) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 139105067245757)) (node (node (lf 7674638256168252850316) (lf 918844286085726280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124085) (lf 16778535034) (lf 4094124085) (lf 4094124085)) (node (lf 1777865) (lf 945840589646364698) (lf 1777865) (lf 1777865)) (lf 3522857)) (node (node (lf 8043618172539944263826) (lf 8043483061248158040088) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1614019) (lf 78068681179150) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1107996566926999588) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 127555698294953) (lf 7822194193255813709854) (lf 127555698294953) (lf 127555698294953)) (node (lf 59929625468997) (lf 1044917583901540372) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 1099008059235991602) (lf 16846315731) (lf 16846315731)) (lf 1080953530431176720))) (node (node (node (lf 42333143965709) (lf 963864889196724268) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339772796967) (lf 891795194289332246) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 84672461881366) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1056895)) (node (node (lf 47832447000599) (lf 981897979403911246) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091061) (lf 1062926485121302540) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 1107970178647736346) (lf 138003407855771) (lf 138003407855771)) (lf 3359035)) (node (node (lf 103364831715482) (lf 7379409283991684235292) (lf 103364831715482) (lf 103364831715482)) (node (lf 1468220762757857351) (lf 82472901722126) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 132506789159081) (lf 111055640870950) (lf 132506789159081) (lf 132506789159081)) (lf 3244397)) (node (node (lf 130304007577741) (lf 7379508364282998194206) (lf 130304007577741) (lf 130304007577741)) (node (lf 936861435992506508) (lf 108856349065236) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114783987) (lf 135253084520516) (lf 17114783987) (lf 17114783987)) (lf 918823944382414872))) (node (node (node (lf 25840603766799) (lf 1144009973803499566) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 129749620129825) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 10066640918) (lf 65426780905495) (lf 65426780905495)) (lf 3490065)) (node (node (lf 1253401) (lf 1135039058432458864) (lf 1253401) (lf 1253401)) (node (lf 12819325111) (lf 1062926485121433612) (lf 12819325111) (lf 12819325111)) (node (lf 8389369885) (lf 107756703236132) (lf 8389369885) (lf 8389369885)) (lf 3375433)) (node (node (lf 105014031999119) (lf 8043564128240474112028) (lf 105014031999119) (lf 105014031999119)) (node (lf 12101532535098593321030) (lf 78068681326606) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 68726792233005) (lf 1107996566926999590) (lf 68726792233005) (lf 68726792233005)) (lf 3277179)) (node (node (lf 104465417232526) (lf 8043735266125826129950) (lf 104465417232526) (lf 104465417232526)) (node (lf 113813011087502) (lf 137447141064724) (lf 113813011087502) (lf 113813011087502)) (node (lf 16443580633) (lf 137452510462026) (lf 16443580633) (lf 16443580633)) (lf 963859940924637212))) (node (node (node (lf 927837191354318991) (lf 954863187500105782) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67624059232283) (lf 945863679390810145) (lf 67624059232283) (lf 67624059232283)) (node (lf 1108004270018969750) (lf 108861718052886) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3473693)) (node (node (lf 1270064576834289691) (lf 7379409277394614468624) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 466993) (lf 7453376395475658784780) (lf 466993) (lf 466993)) (node (lf 761937) (lf 891820483057057828) (lf 761937) (lf 761937)) (lf 3457359)) (node (node (lf 3020234789) (lf 9298113862040845713436) (lf 3020234789) (lf 3020234789)) (node (lf 8560262142083443769540) (lf 8707773007988211138574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1974385) (lf 1126007667169984562) (lf 1974385) (lf 1974385)) (lf 878285499884830736)) (node (node (lf 11879702673) (lf 8855419042361449857082) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 1107993268392067092) (lf 14027432137) (lf 14027432137)) (lf 140204578660539) (lf 900809546275553310)))) (node (node (node (node (lf 13423018128) (lf 963862690173468712) (lf 13423018128) (lf 13423018128)) (node (lf 64324987412517) (lf 2416189460) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 1062977062656868372) (lf 51132995625029) (lf 51132995625029)) (lf 139105000063164)) (node (node (lf 115459056910483) (lf 963880282359513160) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094074925) (lf 8707502790911056789516) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978131) (lf 84665751093274) (lf 67626206978131) (lf 67626206978131)) (lf 3309867)) (node (node (lf 1286173) (lf 6641539518842936737816) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 945833992576466958) (lf 1613893) (lf 1613893)) (node (lf 1089999768120737954) (lf 1098993765584617508) (lf 1089999768120737954) (lf 1089999768120737954)) (lf 3490145)) (node (node (lf 163834346553388) (lf 9297933719155262193694) (lf 163834346553388) (lf 163834346553388)) (node (lf 100344827939109294114897932) (lf 84664811470868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1675407238955171892) (lf 16778215474) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 878287699444989976))) (node (node (node (lf 86321394720907) (lf 1144008874291871788) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424633258007) (lf 1125988427595989014) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 882787994900398102) (lf 1761367) (lf 1761367)) (lf 3252619)) (node (node (lf 10256777044239291973655) (lf 963886879429279828) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 9298010295745849426076) (lf 8707538819708075819020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 137453652033690) (lf 7453376403172240179226) (lf 137453652033690) (lf 137453652033690)) (lf 3350935)) (node (node (lf 17044242358287) (lf 7895918118056491204636) (lf 17044242358287) (lf 17044242358287)) (node (lf 127007486189767) (lf 84671925010446) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 135247849472038) (lf 7315742795) (lf 7315742795)) (lf 3441009)) (node (node (lf 129754184654988) (lf 6863008537417445982238) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695823) (lf 294932) (lf 1695823) (lf 1695823)) (node (lf 17114783959) (lf 8707809067571555745862) (lf 17114783959) (lf 17114783959)) (lf 734173611149213724))) (node (node (node (lf 1215997190170869775) (lf 918833290969448500) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825541145) (lf 10804936742) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748167) (lf 909809593067388950) (lf 119311441748167) (lf 119311441748167)) (lf 3293463)) (node (node (lf 10330573028833030774804) (lf 5829855753602429288464) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292335) (lf 909804095509151756) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 311332) (lf 6376087583) (lf 6376087583)) (lf 3162443)) (node (node (lf 855771900802187406) (lf 8043600157037493141532) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128106595147973) (lf 1107963581577871374) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873069) (lf 1108000964973576230) (lf 132507057873069) (lf 132507057873069)) (lf 3441021)) (node (node (lf 3288719405) (lf 9371927861033094037534) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 115454224252948) (lf 7583965263) (lf 7583965263)) (node (lf 134155989614776) (lf 9224480037820018114642) (lf 134155989614776) (lf 134155989614776)) (lf 1134996726765027356))) (node (node (node (lf 82209907429036952849072140) (lf 1135007172595253302) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8254873651) (lf 13154656324) (lf 8254873651) (lf 8254873651)) (node (lf 5973401673) (lf 9002956946363166375958) (lf 5973401673) (lf 5973401673)) (lf 3408159)) (node (node (lf 120407194837147) (lf 8043492064049366286352) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 111060070252556) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056849) (lf 1062957271447273508) (lf 1056849) (lf 1056849)) (lf 3293523)) (node (node (lf 30239724216359) (lf 6420223629252828135454) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486246157188956235) (lf 127552879132686) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132507057856721) (lf 13288128562) (lf 132507057856721) (lf 132507057856721)) (lf 756694357259911184)) (node (node (lf 16174686381) (lf 88520082333708) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 1044943972181000212) (lf 14027399313) (lf 14027399313)) (lf 9372081034554964132026) (lf 954852741804097566))))))
set_option maxRecDepth 524288 in
private def p25863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb439487250eaa1c543a687530d9e1a2c399874b0dce1bfc34d8689033e2ba40bf817d002a00445f0829706aa103c25084a9050a1af436687730a5616bc31d862886ab112c22684430a5e14ac1f483550dae1da437986b7078a0a14254838095d3073c0e38e2d03062d8c0c38015001a35cc5748027010a01d47658021077e35ec1a583389e1f1b0417f4f0d847a1caa785c2ff0d9a1b2a784c23d1e0f062c77d46ad8422068434ec69d0d59196e11e872b0cb63472782c15100e5196e28687270eaa1a2c11e8e2b0cb606640c24f03804e0214027465b9c5609f413a823d0a1a1ca43a6869b0e5a1c5437f86e70e4e1d5432d872b033a071c0e78b4f19363c0c24e8ea5188a114405e840b01522efa781c40f070211441df81db18893a9604c81511d491cae28687270e561d5439c868b0d5a060c0bc820c9def021403841db805a3bda0eac1d5060a076a780c09b04991b8637083809c330a0470c464d8e2a193277fc45706791d3e39c874e8eaf1ce43ab4efd8a8612b41c04efb9c6a060a77cc51500113bde0a880789deb393c0c2472f8e5e1432289c51306593bce0e78df293cb278c2f289e49de312b42a18e068dbb059c052825f01bd199e36e86669ddf18ec0f785290af93bb615e861e9dd70fdc285457b8c7615ea774c3ff012d3b9e13685a30bb504ee0b7813a9dcb0aa43084ee3818e099476b4ee189160fc42854edf8a6614d4010439f86420f8c1cf46558a0619540a74edd89060c841aa4edb82ce0a9401a81309db3087c1128bda9daf123c07246918d22060a76ac3a90056013236ec6cd0db93b4e04e8ebe9da31d1432bc7210cad3b3e0f883ed00fd16362c685210a3d14c6298851e9d6f135c75b89fb0c253b3623680ce9d930c641b0832c93f71d8c33cc7210cf125f61b0802292d727ec4be896b01de251a4fdcec913a203ac4fd468786520ef2324c6490d0d197632e857c9d970d840104ec981da03a44ef4ec78506067a762c31906c20cba756c02d1d593b0e0b484d701463ada75ac1691d693b0604c8ebf80520022331c7510cc53af606480088d8b1b1417f4ebb82d2037c04186630ea2194a359c7690d653a0e741812e8ccb1c843324eb983ca15f275bc2a90261195633e87168c8b191432a467d8ed219f275ac0df0cc204c2759c7550e9537f62058e3104191cf61b8832c8cb3192432c46a39bfa14320dac1eb0aa60a9c0da857d0e7a1a8a6f8c7250a1919ce2868df106f91986339875d0cc11d0632287409d631b643a8873e9d5f0d6418f843c8d2f192434b4ead81320022755c1f107da15f23adc75d0eb53aa632486669d4f02740044ea5805a0472751cdf90df5393671a81848d231a44726833a9d4308ec31e4e9f813a00b4004495385b604340af494f8a6a177a1a4c349053a0a644a94349929e0a9c4b4410586320d22080c1050202002238fc029009d04de0b78136885b140c38f842c9d37140c74d86269d3b140c7308e9b8ece1c5a0ecc2df03ea076274cc16f055e3a5e16b83149d233a4425e4e95861e0c0c0e84119892210ea08bc1190002045a746c31707e23a34285838309220cc2361c6c305fd37ce2868df303393a4e0e781809d1b0fc4746850a9d23105420b859709813a3e18b832e9cfb39f417f4e8d86ba0f42745c23b17a93a26014804a9d0f09fc1084e858c921c8a717ce2f0cb53a0e28186730eba1c62740c16f009204e238fc7190e071d7438146478c8e1c7c28146a5854e134c2ab81b5073e1a94378c7210de139fe17f8e611cfb1b043b3c7690ecd39ee3aa865a9a47348c2548d188d631d743584e79892e177273bc6fb0cd31d343344e758a9215ca739c5390bbd39c62c9851e9cdf0acc0fd831482b305b40ac4e6d8a92147a735c2d705151be637c865a8d3b1ce434e4e698a8e0672705c54706fa382c0cf4e678a82067a732c6e30df518ae31b84e30c55398e3b486b69cc318dc3154e5f8c72135c17f81310d8639763ae86728d1b18ec2bd865d85fe1d043a186c68c8308ec32045598c7218ec2ac464181761974320868d03051cf63ae873c8e131da4384473b8e76396e3b486f28e6b1d4c39a4e05839e38140ce4e599c6a060272bc7270a19395639c865c8da71c5436946a1839e0682321c6430d41394e2a383811c160682728c6430d21393e348833d1c9b190c36a4e4b88da0352722c3c31c8918f631e81849c93113419e840f1c8f1b3c37cc7550df1391629f863e8dc71d343714e4386360ea41984e41824203d271fc23d089a38ca71ec20f1c62103271dc7150dfd38e62cd86fd8a1a103439587390df938de13e8e149c6b143434587550e4d38ce20782111c631bfc38a86ae9c5f1d543544e2d8316060a715c23d1c2b143470a82109c53060c31ec68b0c7a1aa41084e279bda1aa2712c23d0421388e395850c9c431d4c3444e1f9c36387670a850c9c37087c1074df19be21b8a70cc2211c2f14341078e158e56384e39c86ac9beb37d40cf4e11804e01d2707c38d1c0d18fe31f83809c1b38241c04e0b8d3e382638a86e69c0f18fc1bf4e058d3218f434581808c7f18fc3714e03867a1b866fd86e09c03009c04280749bff009c0044dfd8e4e37ee3aa86ce9bf31d3434d463f8c7e37de394850c9beb14346f9c69b1be31d343944def8d3237b63aa868a9bd70fa40f785290af5) (q (ReplayFast.packedGroup 6 0x156e217850a88ef12742ae41a7834e34721a0ccdf015f005405743298786391419e849d087e3b2a057c1a706821cd405781ad0b561c6c6fb850d1bf21b8c37986d3033a071c0e7800d06522bd45b78da91c020efc19e83811dfe10fc24e8c6f01363b2a1aac0a301bd0ca60d6859709420e341bf855b06aa12742bb850f08ee0ca42178433184314ec13885da8e670e3419840af9b5a06b46fb8df9033a071c3718d5b039e2dec0068371160a02bc3998e008e6b1cd438d4c0380222e6223bc4190826026c23b8e8e8e6b00446108f0917c91b7e0088c0288ef122c23b455d8b2e0c7476b435f80222f321a0cea506be143c2888523068237dc6fc86e30de60d540578db286bf3a940d681a71d9e3aac2cb845f08da0d7c6a38c6f04861cac6ba435f8b560d7c1a283bf015e0df436f8e210e6a15742ad86050aee14ec0c3827102fa176c10984330b513aae6d6835f068a37dc1df8eaa9d9f37dc3718db31d6f0d8475b4eab8dc63aaa752cecf0a1e14442918df71bf21b8c37983551d4a36ca767c34706ce3b3a76bcecb000a147a767c34706c236ce6ba8d471e1236ca765c59708353ae61b38344810f021c0254e6583622b32661c3f90b0d31de1f9858694a33994206464d843a384c10745b58c9a1a7a0edc3711d1d069e0ed81a706e915661b3834686eb34040e6c013177d069e52881db0bc206b472b850d1bee3acc7048df90de606740cf8559039a072413a837506fe157424e84a90c0a0a7428b8623034e16d411e8239050a398c00a8a7d1e1d069e528850d1c120dd41be83bf03b6101421f844d002a36a40d3852302090dd60d68a511bee37e40ce81cf038e143470481db080a153c1c6839507222bd45b78027010a01d4038804f009a0efc15c8381037a12a418781fb1976069c010801d02a20dd40724a5199be076c2ff473d80222f1a2ffc0151a8d076e0ed87368bfb190c0ce45b386b60d1228bc5ff0a2e17f20edc1db1d7216cc685472387ea0f3a2d9c44d0a1a38ec207844d1cae37ec19e83c3169e143471d872319360efc6fb8df91d66127439e8c45048616ca0edc4050a1a38ec0ed81a706e229420edc1ad1d7237dc6fc819d039e071c2868e09080a11342288b7318ee069c250838d06fa0dfc1df84a903b6330a75cc50d1c1210140d3852306be3ade1a283bf1d5702bc1be41a78a9e0de42f081a69d4b0e347644355835a0d52742c361068d3a060098bb09cdf090c0c24e5f8d0a0bfa726c1cf0309391e747841d0e6138be7478e2d8912142a66cc48d0bb51c963928cd89c0706f441f4df3849609940674a5194a23a3a6f5c1b1072a0d561aa849d06fd35ee0e7819c86ab067c2ae827506a935ce71d8e09179312a4297840d071a107419847318e6214325b1c3c31c060df2574c32d06620d2c20e833b1c8e102a528c41d0815254e143828906291da615e813a8ebb1b9c35347558e460e0421f83bf02091d4e2548345068e0efc21f83811cca1c8a3a8c01118411d2e008874a8e9b0aec310474b802a2fca3a4ce571d6616ca3a1c6470ee11cf60ed8ea5038e09d40d0473983620e542ae47378e36337a399c3bf06f91cc671d840a8e5b0df41a580af871a0cb2054c0af0152083471780bc8e530c64760472786c2007a392c01117911c8e254840e8e430f0c19e471d8af21d04367471b80222f4238cc1671d6d1c5e0b38e5e836b18e40da46dd890a1b7238ac3e31db90e7e266839e8e2718e4772470f8c763ae2134c2691cdd1b361318248825f059c097412d82ce04b2095c167025504c60b381308c4f18dc31346298c6e18a2312c6370c4901f60b5807c8c1b18e4306408382d6020a03fc16b00fd15f631d857c81bf05a406f40db82d2036a06cc16901b103760b480dc8c1f18e430746138c72184a305c6390c15184631c86108af318ec2bc467b8d9a19ea36dc7210e251afe39086da8d0b1c84342466f8d7e19ba336c7150cd9197e38a865e8def1d0c37b46ef8e861bba385c7510e151c163a887048db31d4436c46b58ea21ad2386c75d0e1d1bae3ae86ea8d731d7435c46ff8ed21c32335c7390cd51bce3a687368dcf1d4c3a446d78ea61cc2286c72d0a19140e39185028d9f1c7428146cb8e36140a364c7190a051b1e38b850285ff1b2417f46c18d8e0bfa35ec3171bfd052e0b2814a829b05940a6414982ca0522040c16b0101053e0b2814e8d6f0fa4777469b82e63ba2349c1711dad1a2e0b58ece8d1318ec755465b82da254a196c3170659025e0b98096826b05bc09a413982de04e21c3c31b070d05860b6816082bb05b40ae4331862e0cc220bc31d082d105618e841488270c74209452f8a8e0dfa295c63b1bd50cae18b832a868f0c641a3434386320d0a1a2c3190689106618e841888370c7420d438586360e121c5c31b071503960b880e487130c6c1c4415b82da056a0afc16d02bd128618b873c889705c4771444385723a021c7c7510d250d56302860084830bfc2818e850d95069e0d3824119d600445ee42419e1a34520d3c65b034e33bc0088be2834f069c0d7cced00222f7a0d3c355034e06b46f941a7949a2944286872d0e521c543a686e70dfe1a6c0ce81a1034e06bc726824104720bfc36086cb0ed21b3435b8723050a12a4207840d06fe112c22184cd071e140a1aac1cd039e33c40d6850d0e4e) (ReplayFast.packedGroup 6 0x16944ba4fd382e605c47e8853900393f460b98171003d1ace1838635053a18e40b6816f12820b1c0b988eb1246058c28483130b5617044af80b304b2161c4bc81f104fa3c3c35982448e870c1c2f086330e853f3e3658fcd8e16116a7e5c17302da23d40f889cc92d305b40b789689b6705b40b78171121a03ac49049f58d16048406d49e581d2135c4ee492382da05bc0b8892301d2245a3a1c30d0bc2187c0b9816d02de14244b58fc50bc624143a181e903e227946d989f68e8705bc4b2830d0bc2187c4fc84d7055205b44e584eb05aa05c44948173120a18dc0b1850906261d0c78587731cc216ac4fa89f70b1614cc4f683eb090e09024fac1631e161d1c0b989050a0e0c447c985270bb91d0e0b689cb09d60b540b8892902e6241431b85070622058c12f825904ba27844f589e91f9227dc1f68fcb0bba3efc2d585c513e639844fa847d0e853f2e29385390af627b43a284870c8d3f2628483130a6a162a7e3c313060e074a72fc0b304b2397c0a74fc582da05bc2f485e51e95178e0b6816f0bc625a64b489ce8387070c5c44fc382ce05ac0b288e7003224da065c0cb02b93f06024813a9f7f09b42d285de9f7b10d42854fbb874e0e227dcc34707e204127dbc2b304513ed615d81f303753ece2c985490c053ec61c483ef07153ebe2a4858f0c2a18027d6c3f30b113eae0df8830865f3a3c1fb832e9f530fbc2cb8ecb1c5a106279bc31102da0c1c0b880cd1e6e033a7d3c4390b513e96227823b1c653e8e0b9816d079a01ca7d0c34b003d3b360b6817101363b327cfc12d029619f43384f9d8cc61b127cdc4eb05aa05327ccc2a90c1d3e5e0b98171030e00927c1c3f51f05070e589813f173d06fe0df830b03853e56011801d09160ffc2854f9383e20fb42bd4f9180ae0b440a74f8f895610327c6c49109120d1a7c5c02f079a0e1a7c4cf7b0b1210040104f8796ce36241e18d7e9f0b0ba40af4f8383ee01ac04b4f8185ce18d27bfc5170c06163c310432f8a16122c244832e9efb0d147ba81048dd33c6c307466f8cde1ba27bdc3fd0b113de61f783d29eef12cc7654f7589163baa7b9c2af021204da7b8c35d0a153dbe17080cb02c13db60fd82ad06291d3e2a2874e9ed712cc1c44f03804e0214781804d1cdb0ae409b45c38a2616ec2e18e6c9ed317142894f67891a177276ec4f509f613f42f282c91db93d9604d846f0b2a105a739c2711ce53d8e051848101b53d8616182570d853d7e26b875b1cba1844141812e9ebb135c01e8557025e27ec3084f09874e3c227adc2bb0ad6187a7acc48b093203427abc49b01c93d56250843c8cc3198406d4f538936177a7a8c4b30b2e0e2400084189e9f0ecc196429398c2108462d429184fe0a0c5d1423185220c04149422f84620c241174f4d80620a2a7a5cf3513b925a607589689e9309fc70b4e9b89d60b5474d4f4785aa18a27a2c7670c5125be4b789d501d227ba057c53f015d3d0e496899b01da263a7a0c41109793cfe28c851b0bf204442fd4f3d810a007a79dc12f0d16191433b420d8476083279cc13700993c160168f049e6f11c41254f3593f203a44bd46ad84fe1ab22dac46d083501860d085b500c13cce4e489bf016e24824e8c5e313a13cc601583a9070d3cbe29f86729e5b08fc3a44f2b8b56189a794c13b02253a0e0b382a5007a3a0a793c14b0c92140a791c1e31e453c963738df09e47053404086450d053c860c581809e3f039400f45fd832e00821bec5470bfa0df278ecead03ad3c6e3ad86c89e331a24768868a9c1b383434f474f84fe38522d8c5b10e9e388a78bce1d04193c5613f85451c553c4e3a0876e9e23152c01583ab070d3c262a5838684cf099c2ee4eff812e08040114eef85ca057a774c597096e027420c4ee585be3b8e132824a9dbb183c76bc75b0d853b4e02d80809d9f34f40e78b669d6f0b6c1454eb380262f92755c1cf1a8d3a965bf8d63839e358a74fc4b7013a3b2a73ec23f0421391618e8ed29c6f0c7474f4e25878a1cec2bd4e11847a0832700c42117a537ae24a80e49b6707fc2c34dad9bee143437186d3034d36a61fd80209ae72dbc637c01316491d56226833a8e7339f4314410b82160022396cdf70a1a1b8c71d837d08160efc21f83428de735cc286469d895237dc28686e31c761d522fec5fd0dd116be2cb841708be142a2aec2df03ad144e13385da88ef11dc026438181362e5a0d3c3c3034d0d0600a833780222fc2194c0111829094e34e820e849f21e40e6c2530606093a0d3c72d0671061613e8e24815f02bc0e680af034e34042cb83410a1a1b4c6fb86f30dc637e428980af1a160cdc1948185169e143c28a86bd1bd62b6219bc09d0136326c622838119e1061605785131a16395c759850d0da637dc37986e31bf20ca45a781850a321af456c81b1072a1ce40cf837f0c0a09d424e85171d96188c21f85ae830b02bc1a085131a1614343698329169e29642cb8e571bda37dc37986e31bf237ac56c8cf1047a06140e3833718de157419643378b2e0d2c19b833b077e10fc70884170112156a637c419065612741c6852e88ef0ae40de4381848638da0d3c0af034d0cde1a58337070210fc23b4513815e073405785128e6b10cc7474513834e165c6fb8df90dc61bcc6808a591d6e143c6f58ad906c2144c747855d875e))) (q (ReplayFast.packedGroup 6 0x75a251c1f10af10ee60f883ed0e390b162a5802b07560e22126c3070c65090637f8670838b173412641478992179c2584145894e381a0a0c1410bce17944ef414193a2272a08bc16d02de045c525412982da05bc08b8a4b02da05bc162812901de03b40b88907060e05040a286350b92172c069893f126602dc51c41458282143c3a1830d1efe2a5a0a0c743061a051c310814102de0b1409480ef02da03b41868621128a0a74264814502e6239c359894307da07c431d874302c6142418386350c6607142c986010d921b3c2a6875b0c8a18442a889391fa60ee20e2c16f02da05c448384811fc224fa0a3c14502de0b1409480ef02e605b407688e70d66250c1f681f10c7605c4483874302c616640a3894509920a7430787630c8e1214240893d127e16947f0893112d6097476e41478b4605140b782c5025203bc0b9816d01da239c359894303e218ec0b889070e86058c498829704ba051c4b582c90e71051e0b7816d061a187c2c787c10f7e17bc28f4145858a04a4077816f02da03b43e087bf060e136426e84a50946136c49f896b127618d431985c90b8e05142a6851e828b14241e7846b151904a6120816d02520b140b781c5028e051426c84dd13923f844b5424182da04a43f987f50e8605bc1868509062618ec31b8639140a27344b589cf0b161634310414782da04a40b78935058a36cc2838311090a120424389c71392270c7f0896b028e3f2c12086250bba177c7df85c50b4226d44df89690546028c12e82cf0e2d18960a38fcb02da27340e2817311ea149c04186570e8a15ea2c3c1d3134909060b6817311ea05bc49a8509006600dc34389c4828f14241898146838b05b40b988f50a120c4c1f683eb139a270c0a3c5330b150516162816d02de04a449a84cb02e623d46d981630a120c4c32385030ec619647548145139a162c7e485331302270c0f6825f1fad0516162816d02de04a449a84cb02e623d46d98743061a07c40a285990c4225a438985531e8605b40b988f51fa60c3418981c4828b05b40b78935061a3e644e786210b42168c4e389b504ba3f7a094c2c51b6605cc0b6816302de0c3407584df11d204a44b586370d66259c1f681450c3e18847bf85990a9a16842d1896312b2131424280ab0d92289c38184a90855051609487430283145c54b4129858a05bc0758db302da05c41aa8fe112ba034c0598a38824b13ac7a340db82820fb40f8824105fe049409486570cca1a2c09f80da828307c40a3814502820bfc32b866513e90b162c382c502e224a40b7896502e624140b689cb0e86141c1888163061a26bc312825f04b209744f089eb13d23f241aa89f712d60fb427586e90c42176c7398f350b5627b426b84871d351ba60b8892902de25940b689cb02c616642d285a313e63cd426884850dd1161e1628509062618ec2c389f68c4b0b147f389af0c4a05c4494816f12ca05cc482816d13961d0c283831102c60c3418982ff0d86195c3328fdb0eb627b47f289e10dba27cc7ec86210bbe3cd429984d70e2627dc1f685530106278c01981c49fcb0b147f389af0c4a05cc48287431f923f941f689f69fcf05b44e5816f05aa0b344b5835513d526be0b782c512ca05b44e5830d05420aa44f489af1e693f960b8892902de25940b9890502da272c283816305fe1b0c332875b1fb627b47398fd913e6134424280a50482050406d4fdb8cca195c2438fd69fb316642d08f3509ae183a312c173120a07b40f889e11f9227da162c74302e605b40b1816f12461894074829b11fe0b1427784fb09ea1214240848713ae27644e98fd91fc225ac3628fe31e1607b40f889891fb6276a7f1c50702da097c12e8989137a169473946c58a0e0c440b687730eca189c2d585db0b3216843624fe1860e3f762df86349fb305b40b782c3059227044bdc35512d50b160b6862501d205cc47f829b1246058c0b782c5131225ec4b586b313b618ec1f68a0105860d544e04a0184be07b417f8fd90cae28024bdc92304be05cc0b680e911fe07b414d81630a120c4c31b82c91fb20bfc090865701060fb47ee42c582da1894074817311fe248c3a1816302de0c344bd82c505da096412e89c1137a3f244ed83ed06aa25ac28985ab0b8a276427186270ee2191c4f289af8b461882289c16d01d205cc47f829b0a0e0c4477385dd0a2627944ee85270b32183c3b087411f250d5618385c10c690b1631280e902da0d541628fc7135d0d5631280e902e605b447f850906260d540f88fdd8b0e276a362c60f13b90d5631280e902da0d544de892302e623fc0b1897b05361b1433182ff0cae3f5c4e98fdb13b63c2c3b2830d1fba18842d38fdf13ad0d560b1862501d225ec14d86c50cc60d544914fdf814a037a7eec62501d21d0c0b6816f061a0c4c4f289dd0e26154c0de8f429fb7142418985370b153f5e1f580df14030484041497b82da18ec7e489da8c4b248c0b9816d02c605bc186894111d60b1c312897b0c42168c2d0895b12ea0a5c12e80ab090a28047ec894b1f9225e40f88fd69fb307b47ebcf9d01bd3f4e01980828b1b0c1c2f7858d0c691ace28483130b0d189614e863902da05bc4a082c702e623ac49187430a0e0c440b1850906261acc4b58fd30b1617742ef89790b5616640f886250ed61dcc3ad8f0b0c1e0974267895b1fab) (q (ReplayFast.packedGroup 6 0x5cc47581290a0e0c440b180810cae049c2ed81311dce3ebc4ad8a05052e0bfa093c16f02e6014c47581230102195c06d816f00a625940b68941058e1f643ed812902c604c413d82ff05320a5c4a8895b0ac2049c2db822c84f705bc02987d90fb6045c094816d0c6e28144b585490bda08b62de851e826305c40b78053122e096412e895f12b60d5409340db824605bc0298965022e05b44a082c702e623ac09884ed01b608b44b5827b0102193c15287671e550a9606d816f00a625942e4829d0252153c28383110ca21d6c30685990bb509ee116851702da05bc08b813101b6014c2e484cf12ea134c4b7894102e623ac09485070a12015409f8059147e25cc1ea83d31d9a0e9c21c422d82de05b4029894102e623ac11680571f8e255a116c05302de1724098816d09da259414e863912820b1c0b8891702c6397c1aa895e8263172409880db8bc20c1c0b6816f022e172402980db12c904c60b7805312ca0a7431c812302da25041638171122e045c094854f0a0e0c440b186110eb21d8c3b287671e16096412e895f12b60d544b584eb0c4e191c2d584851faa176a091c16f00a625940b68941058e05c448b817311d6045c094854f02c60c4c27f84f707ce0fb41f0896f0dd225cc2b485650b920d2409186110eca3c2c12f894b0a6a3eb2091c11702da05bc18385e101b71794319896a80a7045c06d813100a609ec091405382e605b408b80db01d223fc094816f0c7618e437489dd0aca159c4ea8053006e27fa098c17302da045c06d80e911fe04a40b7830703d207c47a186e90abe159c09886330c6a164c300413182e605b408b80db01d223fc0f886e9025205bc0f48f430ace172428b814104fa29ca091c16d022e036c074829b1246058c0b7830d024613bc27a8481090a121c4ec89d713a63f847f1896b1e161b142f08fc50b421872091c16d022e036c07489230252153c0b7812304b209744e089bd06aa25ac09385c913ca3f1438987630eb21d9c09884e313b2171431285130dd104c60b9816d022e036c07488ff02c6191c1f686270dd216ac31241278252141c1868ee70b463ecc30e412382e605b408b80db01d223fc14d892302c61b0436182ff0e823f6c0918a01022e036c074816d1312274c094854f0a120c4c2bc86e90a6e1622091c17302da045c06d80e911fe0a6c094854f02de0f9c1f6896f0dd215942b485c91e8600d47af40db8262049c0918173120a05c408b81290a9e141c18881631fce036c50185df0a4e19744fb894f0b99036e08b8fe70262049c0918173120a05c4494816d139604a42a7816302de3ebc126896b0c6e1acc4fb81f101b63c2c27a84850eca27cc30985a113f104c6093812302e624140b8892902da272c08b81290a9e058c0b782fb04b209742e389e906aa25ac27581310b4616942e489f309ae121405286130e321d8c01a80370c8e278c4b783ed0ad227da098c171125209642e3825f13c20bdc446888f0252141c188830d129e170c4fb861d054a1722093c1711252223444781290a0e0c342cc813113f2187409382590b86171a093c30d0b3205c44948311024e028c116412782e6241409389e303d2048c08b816305e613ec27a8edb0cf23f9c17f42f382e6241409389e3006a07a40b8892905e613dc75d42f382e624140b88929024e278c01a81231d6904c62cc8173120a049c4f181e9054a27dc28383110bbe253c2998f9713c1049e2cc8173120a141c188812703da07c44f0894f13ed049e09885c909ae05cc482816d139604a42a78509054a27dc2b489ef07ce00dc17986450dde01fc1ce805500b2049a179c173120a04a409885c9054a27dc2b489ef006e05c44948311061a19dc761822d845a27a2152c4d70c72048c0b9890502e224a40b689cb022e04a42a785070622058c0b783ed0bbe3f9c29386890e8a1d1c3a086571e161a1c12c89e10b8e39cc1aa89ed12d6121c27586ce8263048c0b9890502e224a409485670ad627dc4f7803709aa0a9433b813105e6028c4f442f386220c3411642a582e624141f681f10252153c3a08578824f0de41e989f08247045c09482f105e60a9409382a102460aa44f189e913f2159c4fb8173120a0fb40b889290252153c28380831d76195c242874513e615f42938fbe8cbb07c41f6865c84ef05b408b81291f5e09dc2f780eb099636cc2cc85a10b46271c4da8485014a097435845ef822e09dc6d981291f5e16642a7816d02de09344b585ef0b42168c4b18959098a121412e80ab0d6328bc255842b0e0e3aa406f45ef82da05bc49a82d509be05cc4748507062205c44b485e30992182c3ac87610ece1d0431385ab0bba149c34485ef12cd09de0948faf0b32045c2a78507062205cc0b6816f02e203b407788e7049a25ac2f484dd059209dc4a2829d0c1a1d643b087670e82189c2d585dd0a4e1a242f7894284ef05b40b8816f120e16842d1893d126202ac517422782da05bc08b81291f5e09344b58941058e248c2cc816304ee3f1414085a10b4625d44ad825d01561b0c35882268dd305b40b7897901d2276a359c5cb0c491a1e12f8083024e3c2a312c507062217740b981710bdf14d42e6c5330049172e28483130ba216222e4c11702da05bc7a545c7822e05b40b789eb137e03ac4ae458d87663b222c5c59508d6106a252c313060e) (ReplayFast.packedGroup 6 0x1a9e35386e70b3925d600a897493cb306404d8b9893c7088478b43b18762142a4f0c1ad03391c1e23581048cf719ec38349d18a822742337c3cb0a1514be297866f01ed253e4a78210845b08b401049df860a06f24eec1cf1e41276e25c838893b311944ebc365068d27567c583cd05da3df24e9c1cf0c7927460d688ea939b14fc39849cb98b6026c6b849c9897a180a4e0c0151add259e00989668e430b6c0ae46e187861b8439049bf99f6026c61f49bd9882026464a49af8dde1b3a4d2cb8f01362fc21c0c381182918962a386248ddb0d6436c86ec92f7302404d8b9292f3302404e8ba692eb2e2404d8bba8e0b1c142154973802a256a4b5c0d712d525be0088ab292d70d2c0114969801a00445554965801a25924b3cacf12c300344b0496580222ab24b1c2251b2d25860058bb492bf0804111495d803a1a6c011495b801e004c55346db8db61d8a4accea90ec9255e55180991549254610e8aba841b0834713888e929f03dc33686ae9297124424a8f3c8c2708843094949839e3a8249bc93719cd251600a8e80866f0cdc67d494189720e2a49cc015126f00445ec4935893a38e2499c541035a09f46fa4931997a09f46bb488f8316223a494ce31081d248e2a08624920b2e3404c8ba291d709f40cf48e981322e7a447c23b03051f6e5cb809917551f66622809919351d7600a8bee8e8702143a146e9837a1ba23a1cf3d044f089c010471d83ee0c5238cc6050bf11c5e172815c8e270054389414382862d22389c01116311c0e072849900411be624484388dd304dc02546dd80561a1c28583c7070d1b360ff8205009d1b160b7817300951b0e244843c8d830aac11546b39c62102a358c091009d1a261b980208d0f0e94285466586c6007a32ec2af026d189613e8e1e8c47151c5bc461384fa083a2f7cfb10a1517b6282843c8bd7134c32345e3965e09f459545cd809a0ae402745cb85ca05822e4c21f1705170e2e18b27043a2da22e3c2e70c6506e60dc81b70629170e10f8225162d167e3ae859e8b7b12a413e8e3c8b7712a41bf45b98df202f22dbc21f1c21129625984a51f520e2a106c21f041916d623883468b2709fc2a28e1e8b0f08442f582350c46173a2b4c4bf00a5047e08f81a300a10ee60b583b88acb12547aa456382ca3a6a2b0c4d51d050cbe18b832e8abf0a5c7b0451786b63dc2289c2a90e3104c61f78130824707c409144ff84ba3d8a27dc2a71eb9128e1f684a289eb135c7cc44ef8a963eea265c09b0b6912962a68f6a873b15347a8435589ae1c4a17bc2df0d99036616e80d881970b8406542f385723f02176c02f1f450a962918eb885330ba4318427b85d2058213bc4971ce5097e1398f52849b12347b4423384e63d5a116c009003e0264113c26f01c9088e1fa80968287004c5894141874e3b22098c3f1065904a6182830f0491049e266839c82470fb403f8ed10945045e0f2857a81b70c3c185822881b317dc319405380a6045c094854f0a0e0c440b9816d02c605bc0b880d901d6132c07688f51242048c0938e730bbe253c4e1852701b627347e584870c761a243a28fdb0c8e096426e897b0b8d049e0918053022e036407580ed0a120c4c0938fcb0a6a1622093c59901b2045c02980ed01d605b413b89690552132c094854f0c261d843a087590ece05bc7d7824d12d6178c26e812302e623d42838311024e0bb431385ab0bba149c29a80db0afa2732093c59901b2045c02980ed01d605b413b89690552132c094854f0c261d940b78faf049a25ac31b816d02c60c4c1838f0b05a6161a091c053022e0364075816d01da05c449084cb0252153c0b78981024616647d7824d04ee25ac4b485e30552184c3af86630dba271c2d289b5014628ba091c11700a60364076817102da03ac0b988f503da1fd43f981290a9e141c188816f0bb6177c29080db0246020c01a80371e8627142b585630a3e25a42db85bb0b72164c0a08f3301a628fa091c16d02e623d418885070bbe036c2938171124207b432986570cc61b643a286dd0afa271c4e685331386121c75740db87da0fac4e685331385036602981170252153c283831102e605bc2f785df01b6048c6d988e901b2049c1f683eb12ce14cc4b0412782e605bc474894903da049c04040d982e605bc474894903da097c0b689350622141c2ef85270a9e058c186813f028604c44b3863b0d1219743a287470cca1a5c06c8191044608cc4ac413182e605c42e6412782e605bc474894903da0c4428385df0a4e05c432b87450afa17344b341238622141c02985ef0bbe149c08b817302da05bc0b880ef1256048c2e68942824705b40b8816f022e014c077890702e6239c0f6825f0252153c1f686890e8a1d1c32b8697010600340c840db822e014c18885070bde177c29381290a9e036c739812702e605bc6d988e912ce048c4b041278622141c02985ef0bbe149c08b81290a9e05cc0b6816f02e203bc4738907128624dc091c1f107da1a2424387450cae1afc041800f06b1036e0298507062217bc4a74053822e141c188817302de014c4b288eb01b607b40f8894b0dd2253c29a85cb0bb9036e0b7805301b601540b6894102e623ac02b84a512ad036e06d816f00a6259408b816d061a048c2f0861d049a25ac31b82268247036c091816f00a625940b68941058e)))) (q (q (ReplayFast.packedGroup 6 0x1e8c3d08100882707ec0dd42f585be1c72083c4150ed2041c00c841503ae0bd4209844b04ca059424a80e50276030418582b9131a26644cf8991005a025c540822307f626742ba89950686264c2a883351511104e27c82f5020e006420a81d71d1e112c132816502760c0415c82af0fce1fa44cc899f132e263c081841313361c0c51184070bce0fec1de8a0115251df60fe81ba8e0705944cc89911326266c516899689f3105465142f584ca35840838019002e1054225826503ae059427c82af05ea26dc4dd89b5033226847c189b906861c0a27cc41502750bd64768165055e0bd440388091316273c0818175143e295c526822104fe296c7d78a5c85eb0abc0b282f5130205d450f800b14110bd6157830111da039c27c82f505de066436d86110eb2398c142877d02ea287c52b8a5d0442152452d824b0b1e17042fd477d82ca260c4bf89871f060d0c4c28703866a28340d58a548db7059413f85e7149a05d43f187e502062622083c415089609940eb816b02ca23f438188f102760c2c15782bd056a23d4083849501ca05940b582df0efa1dec78e410782ca05ac47989010efa1dec07384f905ea23ec2cd810311fe179c3f686db0c1d040e083810300111fb627c84f30bce101c2574703882a05ac0b2813b05720abc477819911e910560eb82650896105447b816b02ca1fb43bd877d1d82040438188f505ee066447847ed83ae0994225841511ee04cc0b181650032023c0238e99062a0b7c47c87f503321fb247cc165134e26a4014826511f226b424a80e501823b0435289c383321faa47cc41d06420cac53e48f7805205ac0b288ef0fce1fa44cc8019008e3b0472280091322264c0818deb1336265c1958a2c882b075c014844b04ca05ac0b28049008a23e43bd877d11fa3b040728499092a23dc1958a2911f60c845198a7708a2113c5418a750a4a0d1a0ebc41503ae05a40b58165026a021446f80711386099406082f70e05270e0b581650ef61df400447f98fee1fe400449a7938606644d349ad938e06644d649a9935206644e248ed835a06c4504441583ae009c09a41d79cee23b400c80171cda04d4019803f011e011c0eb841513630c0409b498d8fce1fa400446a58fe61fd4004441584ca3a6428082fd02c6059418a82bd056a1a940cc89c5138626044e7841513691a9613281650fce1fa400480c10491075e4768135011e39b40b2813706020ad435281d713191a9609b8e7711da005c09a8047011e00cc00c850105fa059418082bd03ae26a44d3897f134226c420ac17506461a92209c4150826165478048ed82d605944768d2311e923b6736816502d623bc0cc88f103b223b409b82b5148223ca73bc16902d6059446f8e770572011409c4e7782d605940b488df1236348c49081991cee2472753c1f703ad29060ba8a4104fa2932750c2af05153a5e0b481651d2e066448e4e9782d605940b488df1cef07dc2ae4a91810a2a42700c01d04c632a2548c2e11d7a0562079c4a901e52a062008e76945b0c842038a7694530c747534a23944629dc51484271521288e5168a23084a2a02516c421084628b26b0c2b5045132a615c831503f632a26aec0fd1a470abc7354ca983fa0072651c2b50275325e168814c84c3098474b425384fa094c4754025812a064c1b98024992b328c64e8c97094e3252651cd23095a12ac6874ca19ad632942568d54944f289c6b08ca3095a354a513ca270956129c6504a27944e32a26a4c38309813516652813f18ad2f1e6ae8d451a9210945e34d5d9aba38045e64d5d884e108c6ae4e9b82ba01c2740c2971d013a0e20085889d03096c7874e7d861604da73bc205012d39d62c884189ce70b7c0fc83149ce315c42b682bb0c39397e24485ee9c830fd41a24e3991623eac2a988ae9c630b841254e27855608a242ec85d10c20cd44324df5836620ba610c5151841378e1d4832c9bb3073c6ad4dd190a6209c2a98854877318ec1dc45638c6e158a6dec5471b9d12962a684a4865f0cbc19845138c72144a6d9c5451d8d28be2a08a2e947f150451f49d98a4a27624b0c00f12c1367e1ef811693b700c44ed4941806225022acc5230ab116d629285b49a1b0c6c0178d0c9b2f09ac1154d77839a210a6b8c3191bfd2aa60098aa893e30c6c4f841c183f60aec0e04d59855a0a2a686cef913a9339e2548dd8997b00546974c93879a041263cc6151ce9310630a856e9403163c5004c158a8e303a4edc54d13b525062a68940975705940b480ba974b2e9404c8b90974f004c5e143278a8e12a419386fc973f12ac6de4b978c2a15b2193c3271c0d2da62a18d9e940318545004a9780262a5a5a4c26304952cae1748634940328042d44aa58046007c1008196954708fc2288dfc952f00545df4a8d9cee3902528c27d14a10d961b2834294e718542d44a51847a274a525c4bd00a528fe2a28de2945f15142a38dd08b7712a452885ba8ad31c2422e428f860e0c341478568944f12a46ac4a059912150c63c4a038a8e31e2500c493087127ae11f89ea93ff315c04c8ca493f3087c78b49f7983202745d649f58a9a0e2a359c4510d6639f24f9ce61029e1926324877293e3153473842ed85da3dd47c546ad839e1ab24f7c27f195127b616e86348dbb153436e49eb987208ec65349e98022324a373c2211a19) (q (ReplayFast.packedGroup 6 0xa3e14782ef02da05c404c80cd019e10fc11a815914cd0a3e147831102e60c4c0b8801d003e0dc40cb428f851e05b40b8833906ae0d64066435782e205b41478339019e10fc066823505de0c34183828b00a612741ab81591c6609f4521433985de0ccc1bb838f0a420ce21c7c507062205b4183817108e6092c06943778a0e0bbc19981730a1205c41bb801e8673001419c42ef85de2a2a1acc311060e092a0c7c28f02da05bc1868307031e0a34018811286af05b40b880cd019e08d421f847114c62a1c0acc17302e2056400e433993e2088a0cec1cf1cb105660b98171030e3e84348407785de068c03b8547151d01de03b8325151605640b98171033a1a646fd8fa106710c9654583c3151d0bf66f78e4c80ef05cc0b68509079e0c4c18381d300ee286217cc0990229088e04d822285df05cc0b88a2b00261c9c53f426793ce240c02c89a283230c341838190831f12ec0c74223861a0c1c04c819083af38340ce41c582c6294c0088a2483230a2c525418f80a60c34183828c82c7005452c4159839e299a087c26f0d2504360178078821717747b381018926105a07dc48f092a105a07cc33106ed03c6141827f1921031e4d8815e81830b84068815a817f139c31b81f11cfd02ee068815c811f09ac072406d865a10e2032c065197e2e7c6dc406580ca37042568cc080cb12a42538cc480830dec26386c90e1a12c2015c04104ca00ac170815880c70cd41ab405f85be074a01fc335078900ae0b28167007e0104015816b11ce1efc3e0805f00ca24ea02fc0630dea00fc0b38165008200ac7e180550a0213cc02f83c480c705940b3803f008200ac7e1850109fa1b64047893b00da018c2e08946811f059c0b287bf0f8205ac473806580ca0024060823280db1b6401f816702ca01040158fc300aa140427e82ef09e6018c2d58e610ede1bdc1e283350b8a24fa031c05f06ae149c24d826680bf099419a893f018e1a4a015c041007e059c0b58165005603e44738fc3002e2a0449589430a52017c49d82231f0607f4497892d00c60e3c39f852a80c70bf417c818f0322073c0d58a0680bf14a40b5816502ce239c28084fd00be251c17180631b3e3a9c497406385c609943a286bf06ae0cd449f80c70389017e294816502ce140427e82fd05f205a411a805f0af615143a287470d7e1a5c1ab818f066a388c397893f1caa394406380bf1c9a284202fc50105fa0bbc279857b1e2618a2015c0410192010401f816702d605944738fc3002e0244047892b0056149c2948589128500ae0b3803f02ca01040b588e7002e023c7e1805f0056157449781cf142d00ae0b3816512561efc3e082650a0213f417e82f9031e1a5435f835906ae0ccc1eb802b001203046f583251279017e02f816702ca00fc02080c9089624fa02fc43f00c6010401f816702ca03e47e1893b066a28540b5803f02ca059c03687bf0f8208d402f864b1caa19ac05d8ec1148e29ac13e80f0817705a40b280bb146d03e602080c985c2030c0b040638082099401f8343020a0d2c2928fc305c2030c1284041807e05a40b38165120e0b84031804102c101b60e78a60808300fc031816702d205944838f6f122a0b843ce816b11ba1e7c064800900da24240fe8041012e088c34d83fb12260d0c487815f12220cd4018810f150a0dec48b406d82d2059c01f879d0f3e059448380c900c600240b588dd00da0ffc07c8097061607dc4858199121a043473540f982ce05a401f879d0f3e0594483806305c23b040af406d82d2059c01f879d0f3e059448380c900c6002401181d91216066432d890c80c7059c0b4803f0f3a05ac46e8165120e1e7c0318ebd02ce05a401f8165120e0b84124816702d200fc0b588dd02ca241c033890b00da24240cc890d00c61e743cf8309021639aa036c16702d205ac01f88dd010a01b4184857480db059c0b4803f02ca241c1708248807f040401f806d01f204d2036c03f02020b843d180fb00da04e40a8824880db03ec36d8415020205a40b582af02c61ddc3ba870300da00220b1c6db082a1c7408040fb8db6105408082e102d2058c18582af0aba057c07d82f682c704043d186db082a00fc170816902c61e9c09c831501f6041c0eb81f703ea00723d1c6db082a00fc080830f0612098c4ae87a30f4f03f409c47a3803a1c76033806302d20bde08381d783ae0bdc004470391c623840cc88e48db7105401f810105c2058c15c8ca90aeb0c3c0dd441582020b8420a403f82020b8401f841584ca05660618248807f0404170816902d600fc04280270eee1dd400480c901f20572081c1f503a500fe08082e102c6040c047803f062a04cc0af403f8202040c0478d5d007e0114170816902b203e40838415001207440eb44159d2a0bda0acc08f05c205a40ac80c90aba041c0eb8a9105ef1e940cc87a883af1e9c0cc87aa820f1ec43d9800882070404170816902c605ac700801d11c2076447181991aba2392080c169020e05940b588df0206011448d808503ae1e8c3d081011d2e2482081c16502d2041c3d187a103ae105427c891b11da04ec15782bd056a2484492891f0332247417b891902ea295c50f81030db6293452e82211f5e296a17bc1d91d5a0bda27cc2b9037510560b5816502d2041c46f81fd03ee246c48e81991242075c0b28169020e) (ReplayFast.packedGroup 6 0xbfe0f3829f05fd26a624c84950a0a3a3c1db49a785b20c421acc6330c6a0f541e9846506b10986155826093470fbc0e249a1892e176a4cfc55903b60a942448575038926761d48ec88d4f08843538e1093370ecc250499986020c2c0e84997823a0454157813a87573c441d5833902620cc44cac4910389264e385876c93230dcc00f498f822a249c08d498d86160c3c115498b87863cba279c4f3083126267dc81c4930f0ba40ae492189c624824c2c20304c60642330c0a509a2198409644f780ae0b4427684f71e45260e1f5893c807f0f7401f473b89d601744f943df87be38921e2c3df1b3e1cec1e2498189ae0aa4097497f859a13a40a748fd91fa24545c5463185ce18c24b1c56d1f6a15c2329c2d706210bee7c98ed10b89037632986450cc61b3c17d80dc92bb09c40c843e58c6e0f9474e495582ce135c78d83548a6f080c29b8f7a86db0db474749538b42177a4a6c41100d9251e2ea81c492870b1c0a6493f8b42176a343c687158206c464c493d80ae078c040493b816624be12c80dc925b101c26c8fce925713a432a456181d213942b0492785b605820b1cb1b16d6108c2138b7102c62dd2492c49b04e6176a490c5ad0c4d247e1f28578807f138401f491d8b7e33622e2c3ed0b89097612e8d0903622b4212ec1ad03562be206fc25d01bd246e24781c489df3c24277826706711d5621781c48d471a8c3aa4919892e245e1f881c4921709c4139890b1222071248ac23f1d15244e6b3821f1a79219e28c8003071622dc4338f8685ef001400182f6922300741ff8022921f016c5ad490d90fa3c643c3490b84e209cc24b8022921331742268c60920f31ac624821f1915240e44d83ff0f1d219e43d886704122232480c37b028d23fe4078175104d23f611d823d173923ee4198335106d02de05b88790166200205bc0b5016e1fc247cc7cf0fae0cd43e948f78156028c3ea48f5952e2fb2479cc5118b2113462a48f1905601143e5427984f213ac13e827f0c93052c324862691df18ec0f78f0e91db139427588ce91cf0354472c0cf05ae3b8a2c8c005000608c416c859091bf146c00288de91c70994171824a91c321e419a887091bf1244245841691bb00140678ee501a92266624801117390f9e1f384d300fe18443ad86509013073c09147f58006005c13780e3032e07140fd83ef009d1e7605680ab0f391e8e3d188288fdb2a5c5da40c18182057a3f4ccef1a5208845de429985320ba4237815c8fcb2ef40d88aa681e303c467a827d19391dde00181bf055a1dda3e0c27d04fe1ece0088bae8f57089455543958a9e06cc1ca8faa8f4f12b43cf47a3906a02b43e2479f850622323bbc04d03fa06f23bac69f0cda03d23a3c003066201445798b0b084e2ada39fc1fb0e3b0ab40dd40df8156037a2b3c2bb0ace07fc0de47058e0a08744b1470597c6087c612470397d6087c61546f590d602b446246dd908202b442646db83e6074a365c1ab15c11b164fd84f48d7f1afc577827d15911afe141827f15851a660d68acf07222b4a34bc27d15d51a5634881ab1a551a46586827f15d51a1e0d581ad158919be41a803d115100de01a80371061199628c8665037d19ae26c840708fa1c1436546658ada07fc0dd404189b60f6c020465b835633fc1c98d128c972bcc00a8ad68bdf14544eb45c583e202022d7c151019d164608a82af051915ee15e81368aeb0fbc1b4832c8ab70cb41f783068a63130420d45218b22145e21985008a17073c03045098a2a0d8c72086648a0f15344ea45018626105a0c0ce4f03010bd644b88990a3d014e02982f489fb014c73944f380a6397a252c0530bdd10560298e2c84c3014c13043b180a632a21c7c05307610dde029866e86b3014c36e435780a6129219fc0530d0d06e602981b8865f014c7de432580a63e5218ac0531ee90c4e029832e8623014c7b6430d80a6145a183c0531c5d0bf602985ae85f3014c4a942ef80a63baa134c0531dc1099e0298e8c8447014c13441c580a6142a0c8c053062905ce1ad817187420cb20b7c0531c5a0d0a0b6c1ff1ef50286029836108da0d0c1a380a11d1e0fbc2ad40a1867e0cb203bc5411b79014e17781c502de05cc76a80770d8a009c50c8a67038a0644177817302de3b5403b86c51d12009c111816d0a120c4c183817103a2014c1e981cf04ce0c944d5892712aa04fc0508a1c84cf0714128c52508d63a12029c313060e0bbc0e2816f02e63b5403b86c5004e074411180530622142412883d3039e099c1218a94832307140b7817305de3b5403b8e8903210bbe515800b141d0a3e0e788268447014c51c419182e605bc76a819082fb062c0be41638b22105a0acc1ab1c15014e0298223051e297c79b815914d9014e0b1805302da05bc186830705160d5c17c426782e605b4133418f85fa1a820b1c1630132063c03b828f149e05cc0b78e89001a282a0c7c4b50972063a0b1c28f02e605bc177819106b23b540b18a6886b30a3c50582ef097e0d640d58a4e86b30a3c527828f141606442a6831b061a0c4c0dd828f148a0c440b7830d144208a4090894d0f8a0894537858f062205cc1898171003a3f442988196851f0a3c177c09b062205b41838171019a0bbc0674357861a0c1c7a64339874e0cb2177c46f049505660b68171019a033c11a843f02b1))) (q (q (ReplayFast.packedGroup 6 0x15746618dd10a76029402b80170f1d192640087fd0d8e1fda2c1c5150a32146c2fc80050b9e242c2fd82d70492033c24d81b5134602c42d588cf1016236c45e84e502ca18e4324828b055e160a363c47f066a0f742b446498c72268c45e81090b070bbc0e287e1114a0f6426b847f066a15a62b486c689471fec459843d91da0b5432443b98aaa155c46b43998e0a1fa213bc3f50041098645a87fd117a11fc2b141b58a321454485851b0bf617e42e782d70d9215cc0028249019e126c05880030bc206d413b8261096e3d9414582af00a20e642b285de8733146428d85fb0a2a173c16b85f9096e0a2c185800512160924067849b038a3d9405885ab00061744219819703a60d3c010807112320e5c1cc87eb0f060164425439986a6015c02d87fc872f2e04550839916dd0d4e3bd879b014a240a1a7c07b07ea0ffc48187f7114a0294423426184c20cb428a85190a3617ec2e782d71216092400280cf09360a1e1b581c484c3145428c851b0bf6173c16b890b04920014067849b050e09847d342878a2a146428d85fb0b9e0b5c48582490bf21b240da8573000a033c24d80030bbe10dc2c1834f055e0a1c1a9853b140212f21a9c539002e0ee21a7c49b1216177c28a819114d207141b9853a84ef242c28d85190a2a0bd43fd8831116223b41538a670b3209dc360889c836b1454002851b0b9e242c28c85fb05ae0924067849b016217e42d585e1072e16641a981b5069e1fec4768a66869f166428c86c90ae6000c21e828b01ce042402888a9069e25c43f3880709f61efa21ec34b0a360aac03685a8836b0e5c1a9851b0ba2166428c8515121617ec2fc85cf05ae1b242b980050492033c24d85ab0006178425b8f65038a0a2c2d28f7307b20c2c14a80510b0a065c44e834f115225c43f388070fc61efc3f78805007a05d429481b4872f14541a5832d0a32242c28d85fb0b9e0b5c0028249019e126c21e8515000a146c2e7890b0a3217ec16b8249019e126c2ef834b065a17e436485730b56000c2f084170b0614ec02f8a691d3201444b6801714d60e5c45783e9094529ae4b28d00872f0c841cb88c705a62132534c49b1216064c2ef458394d2160c0e24a698006146417c8c77070e12f2527c48308fe22fa1a9c5151216146428d85fb0bf2173c16b86c9049202c42d585d106a51b266ac82ad021219940dc877686a7166428a834b068e0cb428c851b0bf217ec2f08c790d9223b45338a4f08fe233441b85571b4e0d4c6d84a67916622c416a81250ed61dc43ad868509ea052c3e880e71d41293e4b88f7311511b261a5832d0fce201c400880b0ff6155c23f84e314f61b224b8c3e302ca23b42b1883f11b6155c364434f8a2a0d2c1a3834f08fe097441b48a989a613543ef489d8ff622cc40c885f1062059447682d504b6079c39c44a391521fec52788b2872f0f8c19088bf0f221ffc46188c708fe05ac2728a0712e21dbc1cb874109450ee644b882f113a1e2c3fb87cf113e228426884e508fa15541dc4a638c520494271880094c30b9c16c85fa94bf061c0104a5d85b604440af4a5b80b62c9252cc17f16b50f1619a83c494af0b5c1254a5585d201e2529c7dd11f21f3c2948dc2949f120c2b14a4d827a10fc05b80b90f5d27f63f087c7014a1f4a1dbc505076d1b2631c83e309a61b243ad860a8b1f05ac23f89fc84db163c1368fb71325292e16b8248944b114412188789327152463c86150ade0fe42c7826d038a175c24d8497144918ae2d689930c55291e0f583e90af91c1e2928706870b15342598384948b2a6c0d88b4c948709f42cfc21f0b3e386a520c3a7067212441984a3992a2088410f8aa6946f165420d4a3389562a347c7426b84d637aa4a2c9450e7b1cf466b4027804e021474d405f83ea017a0b6c615065a31e40b6856c8e2f01cc38b80748a4300042904a219a3e08846764977972225dc5ce442394422e6c638842318fd28865108b95084e31b2516cc47187a08845c44a2b8eda1c2c22e4a21884a10845c740d381a6034404c815e873713341cd462b8b5a18aa4fec3eb0d9125de2268b9487370f8c1cd497189c628824b6c97712da133c268897092db25dc4b684d713f925de26684d309aa25da1cdc3210735191e0b586469453168421b4a259432008a511c21d044a31a2510c6371d39168e15b85a2943f21b443087ef014a210239dc8ff02ea1f9c41f8833014b0b4439d40a38146029443145898b12287624d81c48b13242c50c8589040a007250cc203032d037e24280de942b0c2c09d47398c6e1ce2139c49b04e61772138c271032d1bbe26684830d9e1bbc1cf4a1197be2f9c2108bd8941f2eec60d821f17bd18ae167862a9327264c22d495195b625445764a0d95fa06b45694a0b8c6e0b247a28e80935f0f8c511839f099a26ba504c5f50c3d168e13685a30455281e16a86268d8b1b144c04a0192320e1a4fdc50508e927ce1fc81c493e30e840e2458f8b1e29ca4f3c4331ce92756017832f07923c222cecf250b39273e0268e6d009d098606d8260938f0fc41ff8072938b0f241c349bb81c60342079c16702ca03ca4dcc3fb1d9126de28a83471f723d640e249b58a8a3d224d8c3fb0ae1021e0138086935b151c70a41a78da638240d349ab8a4a11ac20b86b99f723e340e2455f852e08242af86b90509) (ReplayFast.packedGroup 6 0xb7c12480cf0936078409380b10a3217843018a3705620a2c073843d017d07861ec81c4824f145428d85cf121602b416f8249016205940da85ab0a321784093860305620a2c27e80e7087a233c46a88d908fa131431d892c824f001428d841d082e14542e7890b015a0b7c12480cf093602c44768165007606d42d585e10bea268c0e283f3022e12f4073843d0946233c44a88d9099a11f4163863b1e4d045e1e481d4815b23b401d8515036a168c485851b0b9e16ac00280030bc2045c1808295057a0ac412480b1019e126c48c81c513460d1c1ec83f500e20f5c7bb806d05fe225443687e1118e0b1c07484d1015a3e7a08bc8ed036a1454485851b0b9e16ac00280030bc2045c09385f505ae0a2c124819101ce045405881dd087a215c41282d1130a08040a588d90f361a0c02b83ed0c8a01fc0198768824f045c28a81b5007623b40b285ab0a36001400185190bc2180c48c834703c207144d183d907e60fd4196807107ae0de47bb84b9145209840f685270ba218842a7857103f606ec0198247140e1dac3b786eb0c8a1d041a78127109a24f43c8434f915e1c3c424424791b2229445988c70c761bba0f6c03b0a3607141f983d91346145448c890b0b9e16ac00285e103da02c40678247032207ec3fa813905fe233c44a88d9107e22cc46387e108fa18ec2b042ff887a0bfc44480e90fa90bfe17f856308fa293c44f42ff89a213343e8426191da059440a8825103e205c40e882310320b1c23f84cd07c907b61fa890b025217f20f0c51512320d1c485851b0b9e001428c850508f6126c2ea84930ba60f3c0678589082e3a3c31083830252153c2b881970376209440b881d103200cc31b89ae822f00ec48c818704ee061c48c81c50936008a05fc8c70b4210ea024c56b009206fa029c34707a900ee28a81b50b46242c28d85cf0b56001400185190bc2041401d860307160ac416b828b0492039c05880cf093607140298079017e287c0b288ed087a22f442b8f8705a201740a5867d0d0a045c412825b03c2159c41f873b14260bfa0f0c25b117a215c02e82d108ba08645a7411785ae06440ee8653107e0a7c50d84e7169d02fe00180790a32145416b8249016206441c581051006200440587fd0fde13643f581171f0e0b4c3f18653130a08043f388050ef60a7c0b5805b017e08545a740538006014c03981d4822f1ff440583d903ba1fac16986270ede19143a081171da61dea08bc205069e14ac402403b8a2a06d42d1851b0b9e16ac00280030bc217d401d82c1060a0b7c03c81170d4a200440587fd0fde1fac27186270ede1d040f687e303c2282c50b81cf14c907b648581970a4e14d46cf8804822f242c47681ed032e149c29c8535078a281c3b6876f0ee21b643a0868504c2212c44d88b907d2045a130c261109e211c23f83dd00c509861308d9f11210f1647688cf117a215c45288d900ba0f120f6c8ed02ca168c0f68895117a21b4412885703c2017450d8e810cfa250c07380e90af61f820f6c1650c6e281c3b887670d0a07b40f7805d04c22d3c5ad8b6710b6205410c818909cf085478741ef9082203c27881ef03ce214c2b3882684c301744a1827d16cd07b644388611036212c0f08e80807706d42fa85150b46242c28d85cf0b56178412480b1007607b40b288ed04c2139c31b82d5140e1dc43b38685029e01540ea89fd143e0af40c881dd09e202944438e81103513c64228e81101d139e44a886d0fc220941638297057a096c22e856709fa0a6a22ec8bd02ca2364477867d029e015402e81d510ad09860f681b51216178413088950fc20af40c881fb03ea0a6e41f819910ad098647685150a36173c4858249016216ac21e82d5140e039c3b88685029e01540ec857b13f907b628a81b50b46242c28d85cf0b56001400185e10d4a200440587bf0fde0b2427182bd0c4e06443b381ed0fc607ec0fa89c30fcd07b60ee8637059200ac740403b800a145428d85cf1216092406780b1036a17d42d580030bc2098401d858309c60a6c0f685ab0bc20b5450380e90ee2221c34280a5029e211402a81d4853717842d580b10b06138c1308005019e000c21e81ed8d4a0b24313876f0c8a1ff4001801b00321f8c3bd807307c207b40ea808100b61faa01dc5ab036a17d428a851b0b9e242c12480b10bc2098400280cf0936202c2fa889501d20b1c14d85150a36173c48582490162233c272814b0cfe397417788b309aa00ec097426184c2233c4058895117a229427282c701d20cd423f814b08ba1c2c340426184c2160c273888309e21fda2c1c801111613c6074843c89cf0014001847f09ce1a943fe82c9066a28ac31344e788fe10f450380e90eda221c385833508b906d628a890b0a36173c2d580050a3217842fd85f905ae092405880cf093606d44d1858309da0bbc13084f109ce228c4668807117611fc19a8a2b140d13c63df87d704c223e43e78a0708fe28aa276c1091d410986276826089cf160c28a85190a3600142e7890b0bf60b5c12480cf093606d44d185ab0bc2135c177864904c313c427184e704c2227a324c5150a32146c2fd85cf05ae00144858249019e126c0da89a305de135c15481670b0618dc05885ab0bc2192421e82d5140e1dac3b8875b0d0a13d4308814f0b32177c073828b1ab20c2c02a854f0a2a)) (q (ReplayFast.packedGroup 6 0x113400285e1093624942d1893f0c2a105c6c781bd19da34e40d68541107e20b441388290392282c77d424788ae086661e8011171906d60f680df007614540da8219068e24640824219839a31741198a4c836b00140da41ed824e00ec00281ed043206d606781b51afd086628a81cd10f208541a3890b0ab239e210acc5d048634d2108c515068e125c12341ed81be049c01d800503da3ddc108821511ba0354067884f04ca295c125888b06020c140e28199106e06f40dd8f1107923b3a10ac1cd10f2242c2ed82150b32233c0028f7705aa18dc476851b0a3202cc61e8c61043210742d085a50bf617e4466886504ea127425c840918621bec3348df9001a00440bd80f51cce144a10ccc4d000a3ddc6308c3d02ca22fc136848518ca06b42a088371cae1cbc35181bf1bf6190c1a58de3067a35ec62d83dd083e1952108c211039a21e4249849b092e22fc3de889f1d1e02cc62d829306a231a42eb8c628423001410c41ed919e037c01d800503da084410cc0e3019d084623d82d50c6e059428d8005039a21e4249849b092e105c45f87bd113e3a3c0598c5b18be3184190841f069a151c5b1892b0ce507b60f681d50421085607287bc842307b4467812701be23b401d85e104220b545ab81250ee21a140a780b10486093a108c0df03da213c199805d07ae22d20f7ce8f076907b6093803b038a000c4e3889f03c20efc03983fb065a22ac1918d7483c3000c4e3889f116a0cf41f783f50daa0cb445580711ca20c8c0e388dd18b639bc69941278076049c679801117d106d628a81e0824f00ec09381b483c30d1c24c8246836b07845e08013036a340a0f0c01500222fdc0dac3311d1e0dbc177412781be23b428d80050a32178409381b50bf6078406a888110f2281c3b887730ece1a144378279149a09ac42c829705aa18dc0b2827d1f3601546f5825504de3a5478581cb03dd078628c851b036a17ec01d8005039a033c1328495127d06d601d800511ce09d409380df11da059401d85e1039a220443c863705aa281c3b887730d0a06d4526826b10b207847cd89d300aa338c653821504320a2478581dd0396074442141e1824e00ec0e680df10f22934135885903c2338c10e8bd483c3037c09f803b039a220416a88ed02ca178431e81c70392073410886a91bda060c001825b02f21ce45a9829505420a7c038882b11e21df20dac8ed039a220450387710d0a0b5462c843d029e039c02a81cf036a210a093c0df02ca00ec0028235059a03540f688cf0172316411b81e1059e039c156883f05b2241c093886c85b331240d681a5147a17842cc82ff11b60a9c76b860c855b316400182ad1ab20c1416c81bb10ae073c77b8b3885ff312415886150516320c18281ad1c050b3e13a841d11da30e40a58e9f0cfe32043ad82cf0b32168428d85190bc217e446d810909ea1f82167cc490a36146464589071c7a167c24e871883c3146c28c85fb112a08240f0886c83db107428d85190bc20b3c624843d03da17ec3028a430b42322a167c0b3017208ec3de8ce304d6098443241ed91da281c3b88685059a3164624843d029e039c02a81cf024e06d41308840836b0b644cc828a824f0aac14583030451037e01d85e11002202c09381cd0fe20b3c490876d0cc6037c3d080b7090224ba06fc03b1016037c3ff812703da06d440085e1039a1fc416789210ee616b431b826b0fde0bfc0e687f104ae28ec62c8c4904323c2c0e481a503121fac3f387e304de269a17fc801039a1fc42d6823b19c6098610e88fc836b09d440085e1039a1fc416789210ee216b431b84e3000a29c463580b70f4212541238d83089e111c0da8e9f1eee3b2c0e28cb71b1612742fa83d90a5e17ac40341ed90021784405803b024e07343f882cf12421dcc2d680df0ffe18dc28d8005000614642fd86a503da02dc3d0826b0fde0a5c12b820914e234fc6798f0b034a06243f387e30ace005c40281f10ef5091e28a898883db001400186a5039a1fc463582090fde07862d3822e824f037c3ff803b0a36001428c80d5019e099424a8a57127e17ea06fc80b100200ec28d80050a32107420b812701be180c4018407036a23940e641b59002001406a87f10b5a364c6af823b1901049e40588010076146c00285190bf6201c4858a5701aa1fc42d681270b32166c36087ee824f107428d81271c4e16a2093cda11ada0734645823b0fe1037e4058005000617d435288010076242c09385ad01be1fc2093c5a30fde001400185f50d4a146c20e8417100200ec09380d50fe208246358d93016e113c3d08d830ab209ca093c005000617d4352890b0076037e0e6824b11ba033c18083050fd6249430a81bd015b06643f3403b8a36001400185150bc216ac2e7890b036a168c01d80ad1002202c3f784e30c6e049c3ff847d03c217d435282c90c4e1db43b8866303da126c06f87a083db268c0e287fb07b20fd426686470ef5078623e880b09c6146c28c85e10c06200c15882d705161314203824901ce12bc0588fcd0e21049e01d81b5092616844d18919038a02fe19685ec815b00ec0da85151216146c2e785ab0a3a00142f080ad05be092405880cf0936078409380bf1346071408b81ed118e3a44073843c83db0014067849b121616842b28952817f16ac28a851b0b9e242c0da80ad000a) (ReplayFast.packedGroup 6 0x17841f783d70ff63ec42f885f7100e1a942698551053a18443b08741123d02e61ec80030a32059427280b9108621f443887870c7611fc02b89830c9e191472d86cf007e21d41f783d710e63ec426985f110fd08de0d283d9046e091c12780b9108621f4130802110e20fd423f852910ea018c7588d9e84c30ffc3c3805705f6096e5ad818b169d093e3f887eb02fe093c1ff83f10ef6243c3fe424f900a14543fb853b0a52358c5ac424788020ff40104237902602e43f14189807600140c4421580b62de2109c0570ca903a601d80050b5603a406a88e3019d03a62d58515036a3ee41ec80df0076146c00281cd0426101474f8f771d96105c24e85f10bee08dc0e5845708aa1124123824f042a32b43f8886f01d21f2a127c5e1047e1fc443f886f0c721f2c0748955015e32fa123c137061237aa11bc5ab07b2178411b824718a2314c6178a31189a11142298547015e143413e866d1126255407a4247847a319a122c51907de0fcc2b64237839a000c3f8886f046e21d47c083f510861e1c038823980ae178a11bc7f1058e08dc2f1805d048908de3f884e5000601544e3814f10e21a0423f83350e161162109c5ab039a14540da8fb901be00ec0018519042207dc3f88213046e113411c8875048e01cc03c83fb080202244b1825d037e20aa123cb33039e091602c88430f0e0b9c7534239839a000c7c083f5108601c40e78b32846f08440e6800318ea08dc438833510ea3e041fa884300e2073c59a42378fe2000c4e383ff07e208dc59a42138fe214540da8fb901be000c51284571a0e00546d28213065a271c1ff83f116e208de3c3805910e9084e1d083ad1b7202bc6df41b5943a06d2108c8f3042235442278d5e8423114422b8d4c83ef08f4121890883c3000c0fb41b5836a07844a380df0396001406a8211038907de0e981d503ee01ca108c51b000a145424b849306da175c1a3841712ee08bc2118863144628b20f0c90b038a077e24b8aa48397293405b87a0836b242c01d82e3000a092406780e30389069600181a481bf00ec00280df0313035417180cf04ca052e2e0824a81d706240e940df900200ec48580eb0c5a092443c814b01bd069604580708313025400181d503ea271c01040df98ce03ac485803b0c5a092443c80df111620041048865031203a46b087d68313037c44580eb121600ec316824910f208244328005000635840898c3681d7242c06f888b000a000c0e68879036a03ac104886504fa049c6b0811281d7037c01d80eb0be206d444588cd053a18e4108849d039a21e44858801058e059428c8c6b187a313462e82390396039c07487d703c2077c33e8f0f03ba06940c48837103e110c15c81bd032e14d42b641e1839e3e0442741df98d6073443c88010a360014597897f1c9207840e2810118c1072e24e82c70bc230c414284b90d76317c34285470dc205220dac1cd03bd052e059814a81d7073443c888b1002001400188c9023a03ac0da80ef13d506d60e688791116200400280031192047407580ef024f30bc11e8c3881d7222c40080050006232408e80ef196e30c41218c9e81bf242c093803b0be6233406f81b5016e1ef42cc86c110ca166c6f588be81bf200401d82dd0bee232407584df0be6233426485e11216092443c82cd1c4e219415182570c72059430787590eca19f4785814d03ba01540e580de83bf02dc0a5c2330f79049e400803b05ba17dc46480eb0be623340da81df10f21664093814a81d7039c075828b055e1f5a0a5c2cd09be13242f0814b0cfe1a043ad870d0d6a183c30584b105e202bc12241df807620040da8879024e077c117886483bf30f45118b8c836b17040e64127859a17dc46485f305ba178462b8237024e08bc4328c85043e3112093c4df119a132413a8599024e2194155828b01ce052c107867f0d561d6c6fc860f0c160a9c73341278b32233431c81650546183c48587590eca19f4785814f03ba072402a80df83222664427403b8a36001428c803b024e06d406f81df039a21e411e823f1216084c43285a30bf617e413a86c1093a169420b8c551252083a109c1cd10f208fc11e825a81bf06d409380df11da00ec0ef81cd049e098416a85ad04f2091c2cc82130bea168443d887708fa101c26282930e0210ac05582330f5d0a4e2f08f448427073413085ad04f2084c12385991216146c28c85e10bf216a443f849301ca3dcc52687af0f9613d44ac84fe84f316b44858e2710b109860e6890b0a360014440823d047e096c43686c10b4a105c10888f284b7098461d424f8076077c0e681b50a3614642fd85a3049e220444a820910d9093e093803b03be146428d82110bf6168c06f80050b5a091c2d084170466073443b8859149a1ebc0558976848f242c0e6851b000a24942ed89a1149a124c7478417084621da0efc1b501be23b401d851b000a14642f080b111ba0354067826514ae092c2fd82c106020c141238615037a093c0ef85a304f2216a0efc24f02ca09e4422882d03be0a7c09287390ee2096c34288151f22005c3c4427984fa052c34287710c51093e14d8894848f00ec0028925019d07b60f6821d043e30120f6c6e7176d06d609380df11da059401d800503da06d412388dd01aa033c11a826514ae092c1808305049d09ae1b583ad0659093e28c851b0bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x242c28285a112a628a4310857506d20eb4201406380760ba4031806d1f0a04ac149808902690a4e0018293009e04d2149c00307de01d40dace7d03a504ae01d8e6d00db146c28c80ff0535018e28a829d121603ac2d5803b1f72141400185e100c6061c09582d900da06fc019804d07fe0fd4044853b14a609ec2ef81670162166417388cd11ae22c445d88a30c7622a4150406d80c601b41f883f514bd036e01b878c80f70ee4149406d8bc200ec075851500c60b64001805102563ee428c838700da0ffc03d80db0ef21f143e987df04ba00e41538a0d07860afa06dc00300f6014401b82f5000601ec01b805101b6155c0bb8ad681b71464001838700f601442f08781107620cc06d85510bee2bf41bd8838806f00dc01e878080db178401d80eb0a2a018c16c800300a204ac0c3890b1f721414201853b036a0bc42ef82a909ae1664307875f0ec21b643a082e701163e140738e9f059e01b4337834d115e0d24418434d89f623ec38a4349807a154c35b889685cf1b14073808b1f090b660c380d28257061c28c856d01a70fdc6d44063921603ac01d82e90a32018c069856d0ade0fdc1fd83110041034e28c800300c617dc7d88515053a242c07585ab00760ba47dc85e101a60fbc1fb83fb05ce01d47c2827b01ce0be405881dd0256012c163c1fb004104ae28a8fb907b206fc178826102ce06d431c84d7025620dc419882f05431384363412b84ba00d40958a0c836b06fc16c88ba825700d44c086770cf219143b1807f06aa0f0c2a988b881a7001428d841b0a2a3ee41ec80030eee0144069812b0f1a22bc45588b10fa222b47d5863b0aa600dc26c825d160611044aa412b8006014406985191f62001428d841b0a2a3ee40da82a107ae015409587c50fbe07a41dc8039054e0f9a095c037025620ec41e81f10aa20aa41f342a18006014406985191f62100c00d881b0f862034410837b006e283200dc90b000a000c29c8197003607d406882a081a70ba428a8fb907fe0fd404582c704f6005c06941b58f2e1e643bc87950f02154401e8a0d09f612a4581406381d600ec17480030a32178403183ff07e20fdc2b6804d00f6036c3bf81030369036e28c856d037e036c3e283b900722c2206dc5190ada06fc01b80db05eb20f4095c3b91611036e28c856d037e04ac02a81d51f0a039c27d883300b6209a03dc5190ada000c02681bf0f1a22bc45887d11f56154c01b8b0880c7146c28c860101d614547dc803b0006178403183ef07ea091402680db00aa01bc03d82f5110a21240cc8faa85eb000c02681bf036a0bd43e283490fbe00e415f42f5837e00dc095883d11260ee434b8686825706fc01b88a905520afc41d882d0256154434b42bf83d20ee41f341b5837e1e0c3c481990f0101ee01d80630a2a3ee428d85190c02036c1fa815100f504ae41d87c5006e3cea06dcf8509720f5a031c29d01d616ac01d82e900c60fec045827b01a602c400b8823103e206440d88170f8618ec27088a902ce1b1a031c5151f7200ec17480eb05ce000c03a8f8501ce00ec00185151f720ba414e80eb05ce01d47c28e9f121614141ec85e10042036c0c88197052a149c2e8822f08760afc17a81b50a9e06fc019812b0cea19dc36c864505fe1e4c3c7878b08fe018a17fc08303e2078c429412b8256260437a42f58ef21f4c3ee87c700b60bea0dac00300ea06d43cc88bb10aa1bd452d41b58c720d5426b87610ec61d6c3a08679025a1b7438788cb0f2e22e417a88a081b7008448585151f721414001851903ba064c0fd80db0bbe15bc02581b50b3205ac07482d90c720bc436284d709ea00d43ad8837105e0bd6270858e85e31f1447c825c85cf14640e981d50db607d4043856f058d0b66466883d0472228a167c51b0a32145441782f50f9e13ec45142038406091a163c81f101a206c11c8816855b1004151c3fd003d07e60fc81d2854301d413d429d965600ea14dc0fd0c010a5e137801e852720ec2a8883c84c31e4c3c0878f0f1608e619a825c836b14642b787930f0e1e5c3cc878f0f121e2c3c08785066a154c1048d7c81bf21cc457888501be217a0c4c83b107220c441a863b098e19aa074c8751172221c43080df8c7602e6161855e80f708cc00f403b81be03a40c4803b039a226411981ca8077242c0c48515036a3ee406f803b0c5a170405c80eb04c201ec08183f507e20fbc1ec8005000614642f081a507ae3ec44ed85f10bee15b411c88050ff6201c352855118ca09f461a4239853608e4149829710890a4e27281650bc6015c423884910aa11fc14e82928473224411c8852853713940b2878d0f161e643c4847f053a1e5c149c4d30c76154478d861080f707840d282930ffa212c45c863b03ca01ec3c7829780ae2cda03dc87510960b2c0b2807b0402240c0c8847f002e0a543dc893b04b23e72149c1e1034a0f6459b828507fe08040cb8191002e149c14a829300ba210c42387a908fe018c333893a85271fc43f588050f420b2c0f2816904b21a32142c2850fd6016c3bd428580ba01643c14261831206d41198910846f242c13040eb8802242c1238edf143102e601d85c10c5a242c28a81b51f72037c0e580eb034a08dc00d80170172098629a8a18817302e43f587f70ef6201413087fd066a09e602d8b7284c3078c00280030a32) (q (ReplayFast.packedGroup 6 0xf52043c01b038a242c01d814b02aa126c24b80870c6a251c552406d857a01b2043c01b038a125c2498e8f093600ec0a581551216054412489410a2a041428d8003042a173c79f85a3010e0aec30c83b500a2031c01140878036071424b84931d1e242c28c819102ce021c1db82a10c2a15c42c085d88543125c24d862103fb175c5524167800607f40f980748297006c0e2803b02ce09ec071803b02ce09ec174890b000a052c0684207843e2efa0b3c01b038a242c0b3849b03bf17540ef40a381be028c3d64167840e00ec00d81c5121638c415081610602059a153c4930389059e0e28229092e14540828166854300144dd42078076085474f801b038a242c28d85190b56081c08885fb1c62071424d85ab0a2a041400280d10b460a76249804101be2f445cc8a251831081e2d580050006046c4c78a571375063e03b8bd1164a2f9411e818e8407309c6cd81f7843a34b20e0cf3d0275037e3ce88f70f75024e697801118510106432885903ee0842012ca3912a21eac566401b8036080c01285850a6a091a012c01b004a010413782468083006c2bf8a19048d00d628d85190bf60b6c0494025855a006e00d85151f72141401d80050a3200941ff83fb07ea0cb401a85a3008214ec00b8201011602440608e9f042a28a406385710c3206ea063c51900060e1c19681c105e20dd406380a31846303c1ca8ab8818f037c3dc4041803600ec01283ff12161454282851b0bba173c1708040806b006c01d80250a3614642fd85f901162972012c03b0036242c282851b0a2a009429385dd0b9e0b8412480c3006a024c1f88aa4806b031c01d801b0a0a242c01285270bbe00d428a851b0bba173c170824901863ee42d189530c2e064414e815113b607541eb8206853b006c01d851d0a360014001851902be3adc30189c51d210a6e10a857a840f000c03a815f122208540fd804b024300dc55c82930f45031e01d801b0a0a242c01285270a2a146c2ee85cf05c2092406183f71549024e28d80030a3217ec2fc811114ba3adc03a830b03a500d628c8239018e3102012c03b0036242c28a85050a3614640498035018e15bc30a86190bb6177c2e782e10492030c0128190818f146c28c856b0bf617e416d81111ab100d604983f707de0e3400d890b0a2a3ee40018035074a031c02581a301b606d436d853b00ea04820dac51b0a320c440fd85fb05760642090cb7f1b9a370c1e18d6306f9036e18089de818f0fbc00d803b0006085406d8075018d036e01d801b042a0b940da403581260fdc01d80350206008201ac03b0a2a3ee400d809307de0fdc06d81bf04c2000c03a8121006a0bc410a81390602057a090c83f106e20ec419882f104e138c0f888fb00b60f7a06dc1bf15f60a4c06d40938076006c48585050a36145409085cf0bba176c11c8207037e09e401b809305272b640d68b088127145428d85cf107e20dc41585ad161d00de0498037106109e628d8519042a04e430b82af0bf5081e0018515009e013415c8215037a0c140fd81f302be14ec1f880748243242c01d82e10492030c0908206847314645cb42078076006c17082070db6242c28280030a32100c03a815f042a01340df856d0c2a08ce1b985de842b146c28c80ff01fa180a103c5190006081c1c384030ae2013c1b98dcd1bc234941ca8b06840f00ec48582e10492030c090418980de07520b3cd9d1a5e371c614821d10b9040e172810280370a742e0801a82430fc400f40eb87e203a61fa801e81bf1ef43da82390f4902e600280030171036e47d882e817317c42f9811a80c70dac1964037812600dc3e2404996ee2db41c98a9e808309240618aa4803700ec002800300c617c42f9801b02363e14045803b05d2001400180630be217cc00d811b1f0a146c20d85a3121603ac2f0804100921b6c15d807503220fc416340498a32000c7d880db00920fbc3e9878f1172221c43a88b710c2059c0f4863b01da02e206dc83b10561f144168781105220e431d81f10586059c076855e809314642b880030096001408d86870126283402484a9160602260d68ad4809322b444688d10aaa1a5a020c03b05d2001400180630be217cc00d811b1f0a14647d8851b0836168c48580eb0a0a0f641df807503a61b6c0fa830b010e0224010837307ee0dac2ef89930b3201240204093812600d406d40938ef200e43e840498d0e012404681b10242196c3e8408d80262bd2024c7e5035606b455b4041906e1f143d181670311006e28c800300c617c47d880050a36106c28a85a30be6242c075803b05d23ee42f082bd0322077404681d51f0a0f5c0738867025618ec00d81fd011203a47c380490126058c0b580df00820dec10a884f08fa21320b1c78704121e22049c8650f0a217c431847d02d6010200dc5151f7203ac03185f30a36168c28c80030be23ec404683d700763e1407382e903aa242c15e819103ba001420d85e10126080400d808901d2058c3c2885d04f22102074c78f02d603a20b1ce8f03aa00147c38207041221e43c388711086058c43b42079d1e00143c4888b108a220c444816380b60cd40b1412b87ae22e443e889110d208247c3409392160ba415e8191040e024c09d408d921600ec1748063057a0644046857b02a204ec119812b07ee007a095c08d1216000c1d8804e8113) (ReplayFast.packedGroup 6 0x1854126890b123a153c0c78003038a0fbc02681b90b46061c1df8527006600d421f851b0a32048c02a81a506ee0f2410a890d038e269c301849d024a244c11c81811afd08e610f82091ca6374a092cd1519e208247294123806a075417582890cb9036e0368527036a0aec2b38035000601cc0ea823316b62d9c09180db037a1d3418785d104962e1411e878705f621f2091c035000601cc0ea8233036a159c5b38b4f00da149c0c780330a9e18545c1821f045e0852036c06d03f609c2036c1b500da0c0c06d86150bbd01b600d8021062a048c15981c50006063c36d81b50ace0aec010801d00da0d2c01a80710066006c2f083d906d60b0c163844b0bda093c11c81bd061e1a4c05881250c9e0bfc3c189030f0e05fc1428b5a858f000c77489ce82c71e1448181631f0d0b0e010836307b20d2c00e800300e227ec239844b016216ac12781250c9e0bfc1a98782824b1d9c33e8125110222f4142897e80db000c03681c507ee3ce2159c2b30035048e0da82bb0ace063c019877f058607cc09181bc8587208c1f681f1006a1f8c2f0880f00ae01fc32787670cfa0b0c2f985f1102a208426f80ef192d0b0e0928824824706d42b380350fc6063c019854f0c2a048c40786db0606177a091c8230efe015c09142b384d200820dac18f000607140da83f90d9a0ff402682b9037a15fc15982971f110ace0da818f000607141fc804d05721b340de857f032e3e220dac18f00360acc06d82c3055a242c7ee81b500410b0e0c782b301b6006c001804d1fba0afe28d85190bf213b42fd42b38a320e3c2b642ad862a006a13cc3ef07aa07fe23281c4831f09e40c782ef03fe00840df818f0ad6006c28d85190e7e07ec2fd81bb06023f720ffc1ff031d0a76177801f03ff0fec0e2418f837e006c0c7856703fe199438e84f906020c2415986db053a10040e28415091e0cc405182a0853b146428d85fb0c0200d400d800300e20a741c38245038a0f542328634853b00d400180050226006c25e863508c211bc0e28693054509ee6b98233850a1ff43c780571095063e0df85190ada08cc00d818f038a097e247848b003d07b63f9878900ae21120e0cb3f17062de43128b4e831f06fc11c85190ada0aec0dd81fb0466006c010832506e6097a05cc95b1a0101b601a8005000617cc2f8811c806b006c28c803503820a7454080b907f601b40afc1bf046615b2036c519006a006c0e0829d01720fec540857103da00d40e0801b00da09ec14e815f0172141428a83ff068a12dc23a81531d4e031407f851900060fec1c3832d1e7e052c2d18a2901460dd460783951845057e28c800301720fec1c3815b02be12f47a080c506020c0c23781350452028c5d68be504fa063a14ec035053709e414e427b838200d400d83f5038a09ec0ad828f88ce0f5213dc03503820fd403684b907a509b624681c481730714247828e80db09b400d806d03da3cfa036c26d053602e4036813b00360a6c01a81c104f62cac234829d8122071214dc519006a146c3018279038a024401a81c105b63a9c20083ff07f60cb428c82330ae225840a5418f831e30a2147c09704020c9213cc48d003509b60e0851b0a32057c7c282db0c0508ce15d877c8383006c24681c081bf037c5088834838300d404581c4806b006c01a81c1018a043c010407d80fa3c6432888a1118622bc375839e842b1e1478c886882e312240b841c1806a007a0b8c4111e8205c421b416787e60fe41c341218036146430a826d18f215bc24489f281bf2aac0d58bb2811b07940f88782806b023428c8003003609a424581c507ee0e1c1fe8035009a013c15c80df01b606f40b3815f1fba085206fc90b0036146c28c82390372336448e82db02a611bc4e440359216006c24581c507ee0ff401a8239046500d606f801b04d2122c0e283f7037e0704185828f006a188413c85a102410a3e0e083051fba006a0e0c01b038207b61748fdc838306fc00d848b038a0fdc1348003017600d403a814b006e085415e8138829706fc5508293051e2b8a06fc01b0a32146c48585a304520c0415580c79fba17ea051c0df01461f22046c00300360234134830502c201d4081830f0d260c92046c01b091607141fb82690a36000c28c80bb00ea056c13d8161124e08541808603009a12dc0dd89fb006e0d6c0468ab881770b940e9404b80060fec02583ba810f14541e58344807707b46c08ed919d1006e01d81c1010e242c00d81c5018e052c00280ba83bf20a40cc885a81770ba424d85c10175070601d890b00360714063814b0a3614542e780c303bd05762ea8aa48297001471889ba818f00140a58f77018e146428d803b010e261c3908603093a14540ae82e10b9e17ec00d81c503820ab414d829c855b0ab4669429d8b460a72156cd691b8e321c6ed827d1f490a7628a851b0b9e126c14e42a1952e2fd20e0cd9d18ce36445128d3c829700ec04389870a36146439086030036071428e800509263a42063c5190a3600ec04389870e42180c0ad801b038a147400285151f1a141c74840878076031c0a8801b010e0f5400d85ef0389031e00d81c50a2a275c00d81c5092e00ec06381c1010e01a40a5801e8383021c00d800500060f4425c898e8297006c50e40c78036071424d801b038a125c01d806d010e14541a381c10036))) (q (q (ReplayFast.packedGroup 6 0x8cc0278b4f03d20e5c4184181838e06940018805107622bc10a826907ea0cb402781810f2d085645c805d03d5079e1b1834482cf071c0d28f7907f20fec0fb883a814b02b40368121038a021c01a801b000a000c28a835702ce0fe44d183f7100a22e41a2847308ea16ac05880a50b7e23620b3c1c7034a000c28c838704d20fd41f9832d009e20143cb88af00ae0e5a043c0ad00da00d400d80050006146404381e706ae0714090821502ce214a10ac1c50006209c10a884b04d2268c1fa832d10921e0c02785550072192a10ac1c50fd6000c28c8515077e0e1c1fb83fb068a1e0c11984750162007c2e2844b0c9e210c33e897e83cf01b40438827015a00d428a81c5024206940f383ff07f610041fa884910a6212c1a28555040b08146e283c31b9d08160f48b4c83cf069441381e71ef207de11981eb969e07a60d68b8083cf1e0c4138003009e2124031818180721a643254087830e02b40368035003610fc28d80030a3207540fa81d306020c0c53081970c2a07144e38087011601cc1df81170ba2268c027893f0b4604ec01b81e703022b9457080af15bd079e12e87a3155d077e008896683bb20a43d280ab106907060b281690f4105d6413829f108102b6056824d003504de11081f681df077c42040c789d6053a056c06d000602b406380ef009e01441fa817507a6276c00d81370af60c041ac82be82eb006c056806d0006031c077804f07ea071424782691e79049600280cd0fde216443187ad0166108a035c06b03a903be00d806d015a031c07781251f0600dc134832d0a3208bc0ba86c30146123c0e281c107e6045c43185710e8e217c34c87a2838328e44a88225159905d601b8ab8824b03bc00d80ad018e01b401a826d0a320fd41f981a5006e15c40a540ef824a031c056806d0036146c28c826d07e615c40ba8193038203bc0e941c1803604940568269018e09b41fa801f04de0fcc0ba8505184200d400180710d26006c23883d713b604d20dcc1cf19bd06563f380570f0105d6092801b015a09a413683f5003e09bc50a819682e3209c3c180391091049600d80ad04d2008419283f5123503be180862114c1011e023801e818f006c05683ef04d902b603680350036146c0018519015a07540f0807306022984310826d017f10044d840ad80da00d40018079017e039c06380ef015a209c3f5884b10861e0c16684e907c207a40a686830c8a01fc0d58b4e815b031c05f8941006a01b40568275000601e40ba8b4e815b000c03c8b4f024a2e0c0028113032a077c0dc82f7019a2cdc0b880b3015906e615a8d9681df031c05f8941000600d403c806d0036145407781b5068a048c0dc81c1169d06e642181b9108907060ca8b5b036a001411d8b37019a123c0e283fb065a1c4a0cac82b033221ba077c90b01dd05d65c18171800601e476786231c3d04962e48ece81df031c05f80e7000600d403c806d0d820be4100820501de04945c18b4f043e216452c8810824b209c3f5884b10862104407885302ca0b342748257053e23bc33e814c81df2d1c76788ff1081031e05f8941000600d403c801b0a2a08cc063819b0245031e01a8125018e08240b840c7806a049411980bf00da031c3f5884b108a0b340ca817501de095412b86c103ad0656036882703ba079c0f582f9101e214c0ca8e8282eb209c14f817081df00d43f584e902ca006c2f0873910ae16fc4f640c7806a049411980bf1282006c28a80c702ea1ff407787e302fe35541e18d4f033706d41a240ef806a08cc10080ee82eb00d409280bf00da017441980ef046608044c6881b03ae05fc0ba8cde81df242c17c40c781de1fca05fc0350036031c05f8233080209b2077c05d110d02fe06380bf000600d403c806d0036001428a819b168e3b3c59e88270fd6211407781ad035621445b28a9d1e22048c7a084bd068a0ff417e419b817e000c01a807900da066a063c0bf000600d403c806d018e07040cdcb3f169e2e0c13e821f041e20b44228e130336388a0e0c003006a01e45b341b9841208bc42040c7817e00d400d8515046606d4063890b091a24742ef82eb0a7608040c84171845e075a063c01b017e146c28c830102e20adc06341718612145400d80bf006a08cc0da8345024a000c03c851b000a14640eb848d123a177c0e285fb0c0614ec1fd8171057a005c1c380cd024608240dc40bf800600d403c801b017e070424681c507f60e8c1198b81167e2d9c5a789231705070605f8515042a0d14001803500f2006c09181c1049f08cc11cc3fb04d9075e420886100ba1fba05fc215000600d403c806d0a3202fc11c86210ae219740288a8103ad08e6001803500f2085428c8387017e0a2c18186c105ba09d400d851b0bf212f47a0865d037211bc66c40bf84ea01b401a801b000a000c28c851506160c2415882ab055e15cc028814b006e025c5408505017e06e406680170a76177a0dcc69303710856036803504720c2c15782ad042908e600d803500da0a2c182848b026e0bbc10a41b9814606e210ac00300f2014434d81d7846600dc55041b997ca2f445cc8949164906d624583ff0389063e11e823f18ad04963f8887500ba210a036c18f053601b2091cf871d9e212a036c01b04be01b206dc54703ad01b600d81b50ace01b428a80db04d20aec29d81fb037a) (ReplayFast.packedGroup 6 0x43c28c838705320434141824f16790da600d84bf082235242e38269109221341908846869308ac00d84bf021e146c00280030a32105c0d9838706920d761f88994869306cc1ac8293065a089600a82d08367006c28a822b097e001428d84170d72051c1ac810f0706060411282e7067e0d741a486bf037e06cc47d422580361454002851b082e1ae40a38431045e089442e435d80360b9c19f83490d7e06fc6fa435b9096213c19a88468457006c118835b111a0d64087851900060e24149835310723d6c46985e5045623521adc10f050a0a4c65984ab1b2108ae11584a486a7006c0d581ad0d7e0b141a4422b821e0a1400d862f0c660c0418182e305d2125c24985d3093608ac747822502490cf6255888c850b146c00280030a3213cc20d410f8526006c118851b000a043c19e828506aa0d4c298835b0f4e32b21adc51b000a1064244801b0b160ddc3178ecf03aa215c42885e910890d5600d84c0850b0cf400d828509820d7219ec10f0036146c00283530a6209a42608355083212240e283ef065a2704087851b000a006c1a9853104d2130420c8489038a0fbc1968355087e0efc149833d0da21b8c77e801519550a1600d84c3046232bc1ad828511190d7600d82310a36001469b8d7906b6132c2c58c5f039a362c121886e86b70a4c1418cae8523221c45e85e51175043e759810f1ae908961ac8293050608941484359803603c2112c225196900ee117801b0462051c01d885a86af00445f243558526006c1188c910f4e33aa087c01b0a360014001851509820d4c28089e7083610bc20a85b306d60cb41fc83fb0042007c137810f018a11bc0398c21032e07d4091435380361304149823106a632bc142879e86a70d4c648801117450d4e149801b04621e9a149c01b052633d21a7c51b000a03ec231834d8182033a1a4c34904fe09f466743499b320a0c658425f84be2fb20f9c1ab1c0906f60f981d3060206f2195c281041d0c562a58e7085fb0f240e242a985520bf2183c40100e90bfe04d8e4a855310bc1ae832a848306f42e681be80cf019c7774147828e09f41418d84828f32b413f8cc4825f01a400f40ed855213240768147048204ba17ec173038902260448b030356346a044c1b10111066e017819b0e2d0bb62a6817305da05bc76242f993e20e1448b832c85eb00bc4e242f18cf604b2177c4cb08da144408242e78746071216cc93105a30a0c13f8caa859f09fc4a442cd844a2882163c3a714820cc44ea843a858710ec74742bf83f6257215bc17b1c2d06760c5819c8567151411e86ac829b13a40a642ad9c8626546f142ab9762002c565429f9a02267c692429b93c62c4a149c01117d50a2e0088bc4851300445e54285850a36542568d86850b12a42558d8c84ef00443ed42758242008212fc01119ed09760088bf681a708ec0694255871a16ea10ac01117f1082e7558b6e83d33a141b08131860e04c42d940dd82d20372091c3d70245049e0f48126840b138c31541f789b624020f7c4850cc107ae21286a682df0f340b741e9816227aa0f3c54113c107960198394818f0b5406341b5813216ba0cac2b11411060624882ee82cf0264067414984fa082a090c1bf03f611da069c23f1a9502b62e789fb04d901ae1fd81ee806b01ac00f401b8036123401a40a584fa1dd40d04059914e1fec02c878c80971f9c41980590f0100d6025801b006a09a4036c277038900d60a480a5009602b40368035038a0484069800302ce022c03941678a32000c1c3851503aa209c425884910a615540f382048293012c12381c4821729140d581ad153d02960e28003006a071c05280790216012c056806d0242034c0018519070e1ac403f40a58216071c056806d006a006c21f8005000614640e28121034a0fd41f7804f1d9e2d3c03f8357094a276c24e80a48217073c0dc80ad00da00d40e281211aca06b43f3819500ba0fd441940878372073c6b28d551a9e06b41e188328097021c0e380ad00da00d400d843f000a000c28c81c502420694767804b06ae129424e84b902162d3c052cb8116f6029459f410b800a000c1ab8ecf003610fc0dc81cf1bb232946b280a5881e3a8c4e8404b806a021c0e381c5034a02b403681210006012c1fa83ef009e01fc0ca8293035606c4693407f838e01fa025c035010e071c0e281a5015a01b4090801b0006012c0da83f70466013c03fcb4f17022de41ca814a8097029401a8087038e07140d280ad00da048400d843f0a2a0d140b3804b040a15540f581c7046601741fd87fa8097006c21f803500da02b404381c5024202940b381c7009608cc1fd88a70aaa073c6b2404b803610fc01a806d015a021c0e28121014a059c0e381a500960fec45385551701012e01a8087038e07140d28b4f0ffa0b4428a8345003602b40368121014a10fc0b3818103ca15dc1ec84030f1e012c1dd803300fe193c32b867d0e8a0524085889b0a4e06b4523410b8a36001414b801f021e11bc085414988e611d42e880b1052e05240cb80e71cf906060e381c5034a0cb41fd81f682cf14541a28077038e06943f3882f106601745bc8b8116e6059c1fd878103022dbc7478735083a1cc45bd418186a20bea0b3c32d10620e445b740a5806a021c0e381c5034a02b403681210036000c0528167030214dc1f98401065a)) (q (ReplayFast.packedGroup 6 0x2d43d880c10d16193c33e890b018e02c434940c1910a1464019803912c606f441640b582d6121c28186590b8902b602381c7015a032c24680cc815b006c11880ad0f62123c05a80c1038903360d281c4816b006c11880ad0f6221bc0e38047021a000c11d817f00a62054062801700e102b600d823110de0b2c0e38047021a001406b816904b202b406681570c66225431b848d038a02d406084c1047a05fc446881509ba02cc2378c95039239843b98f0b052a06a415f882c8167006c6ea8de9095a334a056c01b046221bc08680050006014c059823b047e1a9405680c1038a122423083131a96005467140c1803608c40e38047016a1304650888c816b000c28c82f507920fec03a40ad930e011c28d80050a3214540878d0d015a11e2052c51b000a145a029cc031889011e00d8231000a000c029818102b602d408386a5008e21bc05981d5108a2cdc0e78d44808f02d400d8231030206ac42281cd008e0294134888301d6000c28c827907120cb444284bf0822082c1908888816b029421f818101d6011c1df810d0036070c13e80ed022e08ec77a8147078e07fc0ea8d76814b06040758053008e043400d82310a36001400180c1038207b42028285082e12746a4835d065a02d4083888b0d4a221407d8883090213941f1832318e630cc6278b31146a15140e780a514a213547e740b581d6011c002851b03da105c1ae801b050a352419680530182000c16c822b016a1fec19187f8816b006c02380eb050a352419682d90302070c02980b50f6e0c8c3da422b800a03ac023851b03da105c1ae801b050a352419682d911560c8c44f40ed821a006c13e80ec81f7001400180fb020d07b602381ed01d608941ea42058926174c21188888397242c48c815c816f02dc0e587bc83db011c28a8919068d06060298005069a011c134805301d2011c14781c481f7222c05a86a481d7011c07583d281db081408b40eb80a603ac023405381da3bbc029822b194a006c11881cf03022112076c1d503da014c023810d0036146c002822b049e045c10287eb01da03ec14281c51a920fc419688490472211a076c01b01e20de40018519044a09841c4835310a2209c26f8f5b088621543e3800d01d9093e00d8231108a073c652422b80a62cfa0f6c053167e075400d82310302011c0f683f50455081613f81cf1685045e086801b13dd014e00d8231021a09f4029804706aa223411583f507e622441f883ef065a221408b87890036075442281ed04162de41c98391095a20245b04117808e014c002815b019203144db83d680a7043413e8047003608c428d800500a6101407d8285038a35241f88117065a2214441884504160c844448411111611fc102810d04fa006c11880470a36001402980fb038a0fc41428d49065a045c422820b07ea07b46374053808e145411281c5091e12640294205821a09f400d82311f0a056c06488950162081211cc32305b108ae28a81c507a2123c24c8346844b006c0018519097e3ec2023c181008e006c11880030a32221c115838707160754422824f04c20e941d182390449098600d851b000a12fc07d81c48473068c28a8105000614641c383a507f60e8c1fb823904c1093e48d848f05ce0e941fd81bf0f1220b411cc05b021508ae1aa801b04620014001822b0d4a075411c422b82b6006c1188355111a011c1158f85112a221c28d8515018a030c082888b0b9e21bc03285ad0526093c6738dde85272d041e18cc8849f1e9c2558dca8457146c002815b018a106a023c01b0462011c0ea8181108a0d544468ca1003608c40e7822a8473006c1188887108a0174115cb3f16f21e9c5c34205840a21ba0e1c10d0367006c13f8c88835704a42ae4181821a006c13e827f0f6603c2087c01b098604341188a27111a09f44f740478036000c28c838b008e12fa080c01b16e62e1c5bd8b3716b609fc7d240478a32000c1c3829d0a360014087851b000a011c080413591c221d2023c22f0a32000c1c5834f02b6237c1c3841108c206040518047026906060e6822f0036043447e87f110b2070c3a787028077145446f83450a32000c1c5810d003608c40028883020e221c0c0822f0076216c19a888b0822118444481cd015623f443741818a360014087c431091a105a086c10d1d9e06ac115801b097e043c0c082fd000a146c08041818356001428d822b003604340e384bf082e043c28c8d0d0462000c1c38075036606041fd8883110e222c0e28335086200ea0eec1dd038e066417b88890156216a0d5c10f0456043428c848d038a06ac17a8ece8357071c0018383047201d4767410d821e006c11880030a3204341278293070e1234173833f03550a4e00d8231021a093c422810f022e09b2127c01b04620434422822b021e146c002824f003608c4086810f000614641c3829305333acc6ba429387520e9c0d5c1bf105a06ac7328cee835706b40d58aea844b06fc416410d821e000c28c8225021a06cc1c3410d844a0434115810f0526006c28d80051a9212fc20b829910ae179442a84930b42071430d83f306290a6600d822b021e001428d824f897e105c1ae8117038a03ec01a4225803608ac1ac82930a3612fc00284110a020892086c01b069204342df8630821b0a4c28d822b003612fc00283490822140416883690006) (ReplayFast.packedGroup 6 0xc28c802b018a07141f983ef07ea00e4026811300ae09142b882b100c9015e00180350056031400e800500720454089849b038a0fbc1fa8777032a00dc00181c507de0fd402683f30ab6029201cc49b005607141fa83ef07e600d4062801d0a3600140018519015a047402b813305720af415a8079129a15c42d480b5073200e202bc49b038a0fd41f7800300ae04ec13a804e80af04ec28c849b005607141f983ef0ae2068c03d854f000a007401a80c5000602b408e849d07ea0f6448583bf006606dc01081970a4e015c3c587910f2e1e3424180b300be071c06d4057803605ac02b85c700fa07c42be80c19da2020a03ec8c311b2228440288af0c6e13ac377405780fa02cc402805710a502b624d802b038a0fd41f783f307b200d4062855b121602c400e801b0a36000c28c82af021208a414684a50b220b0416e81a507ae16d42368cd91ece149c37c813b0b5200cc30f854f0166230c46c88a111a2201442987970906131431b84dd02ca084a015c49b038a00d424d890b003a006c28d800500060fcc1f783f5065a0084056802b1dda048438f8ca3027601e4180830b055e09c405a8039073216a42e884390496106c07f80d480731e14414803910bd02d600d8ad715d61a4455b821d10b500ae05683f500420fbc1f983d9006a02c400e80e70036001428c854f048a15c403d82bd0ed2187415f80330fea174416081530a4e237406a82e3005602cc46588d911422014429879708fe18dc271805709ee1952059c08d0afa1d1432b86f101061e2c3c8839f0f1902b61fa802107de0fcc0018519009a02b412285710576104a056c03500060fbc1fa804d065a0fcc00e801b000a06fc01b80a50c3e0ac408981511332052a052c1bf00f2192a03dc3ef07e6006c28c82450b4239c2036c2d70519019e182830b0519019638e8305051900d648c803480bf0e6c19086ec806b00d424d806d006a287401a826f0a0a039201ac03500be0b74040405f806a019c02f8023003e08040cb83f500f60714032892701550196033805f0046007c100819700f602b201ac05f0046007c100819707ea01ec03381c5014a17540e6803500ca02b609780ab8baa073405b84930bae3a3c11780ac80cb08040b0895f03a2019201ac0a5003e0fd428a8067068e00740e68035015502b60928423120e22fc43b85ad118d02ae175815507a9029600f83f5038a006c0e5862e8103006c319405f80ce008c0408515068e017c1ea408187ea0a5a02fc03d06120074002800300bd01ee00280670a36106c00e84b50a2a0d1c391801e80f314642b8807b1c7101c600d8b0d15d62a7c57082cf157d01be0ee82f7109a02ac4204065803a0014001811305d60192033c26d121614141fa8f1e80cb04cc0c8405f825e3cf47944047807a292a01fc45f06ed00f600d830306120a3200ec01b003a03c43e0810c8077000c1f98306803b011c00d8231000a02b4445803b007a00743178895007e01e443780d50b5a321a01fc01b046200743178895015a222c01f85ad121638c4437403f827a007400d810d19a637a46978545002a143470f8db70cda379c05280f70956376a00ec5ab007a02b4023851b0a2a01942e780790182030c01f806700be007201fc01b0462011c01e8065112a02b4445888709c20154001884500ea0b4c730876f0dee00fc44183ff00d3125c0e240658036000c31985c714a900f605680470036146c28a803d00ca173c2e3863305d206940e2849b0395019600d8231015a222c01e886f0c5e22542d6804700d20bf40324069803608c4437803b015a043428d80050936124c0688417024e323c64084bf0679019600d823106aa02cc446403d808e00f403482e10182030c0328b490039019600d8231015a222c0018005007a030406181070902011c037884505c218cc44a82d309c601a43c481e3007601542d5891911060fac040864f01ba1d9c384862708b6101424f84bf111900f601d801b046202b4445804700aa001400186a509ca0194319889505aa031c3428771007a00146f981cc80cb006c11880ad1116001400186a509ca00ec02380550a360b0417182df029e22540d286850ee201c40e680cf04c2106c44680e3008e006c17e837700ca02cc2268a63199612b46e44071912a222c272803d8b56398201dc01b046202b44458047021a146c0028003016202d411d886f025200ec06080fb00f209941df83550a620924446849b06020b7c64a837700e20194042844f037604e45828dc9105a1f3401e815881830b84485824880f3000c06580788077006c00185190076030425f838a81970b7c0f040c18162006c118810d016a08ec43780ad008e0bf4485849b04920b8407d403b816202b4023851b000a105c06580050a36106c02380030a3200ea05ac0b1015a011c28d80050006146405a80c10836033401dc3870e2e0fec0e282610075033605680050a3602c405a80c1082e011c065c49305f9030602380ad003608c444580050a3234341088225038a124c2e9849711123a3c5e340b5803602b428d80050a62043a056c047091a0714045801b046202d40568845008e000c38b80730206031419240b5891a07141ec801b046202b442285c7112a18dc0238055000a000c17e826907ea0fcc1f781890982220c3c48891110a1a9444684c709d6)))) (q (q (ReplayFast.packedGroup 6 0xe341c38049007a06fc201856d12c60d8c15d8075024606ec182804d025205844228843046606cc11d8b5a80930e340028003005614641c3803300460074073801b0ae2016c201803706d63bb432d883d10661e0441d804900aa01cc2e280fd01fe193c41688390dfe07da024c035104e000c0158519071a0e1c00b80490b96012a02dc519071a15c4002800300560e1c01a802307fe022c196865b03aa209a002c033002e008c00e801b000a000c2a781bf00f2187c77682b1060200dc089808b02c1015e00182408073008c200802b003a000c0ea81f902aa01ca01ac0230056000c0e38035011601d201ac02300ae0dcc01a8401048e007c0c380d70056071c767801700360174119813d124e016c0d9805f0071016e015888700b61e2202fc6411d9d0176767801700362cdc5ad8b87047609fc7144057806a014601183fd0802091c00f826f143100d600b80230a0a00d41fb83fb008f089c00f40358056008c01a840306d6082c6378015037100d60158023000614641c3851507fe02441a2803d017e021c03f4017804600d42008017054500d60118017122200d400b8047040209c2023c0030056146401183fb070e14541ff853b030e022c04881d5007a02fc0a5804717022d3c0f28b78808f006c001802b0a320e1c51781d50296011c03c85a31dda186c2d080a30e6e07cc5df40479a4e07cc6b2403d80460fec28c815e806b005c011802b003a3c1401a89910033007c001802b0a32008c1fb838706960f6448885090032088c0fd8121032e153c184803d04c606ec0958163006607c40608578806b00ac00e8f0503aa005c011801b0a32007c1fb871f0ae2052c01b8eed00f20034693401980460c0c1828991032d005e011801707f6011c015800300e607541198d730046005c1fb83fb004200ac001804700e6007400d80051d1e09ac1d083af037e265c25d84110e6a035411781d904662d3c08585c31051005e0118063008e038401a80030056008c00b89c70032075413d4017800600ac28c83870046100c04580170a2a14ec01580570416014445c889b103614a4752405180ae145429d802b068a014402f88170fc60d4402e8b7280bf1454015834500be1fdc02e825a80bf0d442948b7300ba201202bc1d50a2a14ec01583451096214c423880f0a5201465bf8dcd0786370a01ac003005614641c38023003a091c2008a1900e615fc0ea812104661c7c01a4047805614540628105003a054c06181510046146c04085cf008e0744049827306e61cdc0288b7316ce08f409a40518056145408280510dbe342a028c02b039e0d6a023c51b0a2a173c1398045804602540c98688808308f411d8c7a806b042c03f88268047287401a802b003a14644858057008a008c11b804d032e14e415280471e7a1c740e2856f091a124c2eb836d0baa06d403286c1077a295c03c839900823792023c26d0046242c022804d032e14e40238023008a242c026819700ae007416d82d702ce02dc0e285d71909011e022804d1216008c00f8097005608dc28c8035003a006c001828d06220abc2b78051008e04441c582a700d5011e28a801d0036146c002800302ce045402380d9016e173c6438c8918ae319c1598b36809b006c033402380d2008a022c05700be0714002801d0006047408d890b092e124c00f8aa5004601142eb8103009a309a02fc05700be007407f81c50926125c4858aa50bae08bc0518c2680bf09b400e81671216017c00d81c50c66125c249806501562a9202fc01d00060014089802b0602017c03980850275017e00e826d02ce015c00d805f05c6071405b849300ca18bc24b84931d1e006c2e98205191a09fc634405f84da00ac28a810503aa0c0402b890b006a00ac28d805f0452075c10182a70b51017e5b3849d003a017c25a81c5091a059c080405f85d600ac160849d006a0074073801b000a000c5ad8b8716e62de413f829107821a9444a814d0d0a1dc473085ab1c7e07345bd81670822019202bc2a700be166401a801d01ce006c032822f00f621ac3d68863090a133c03e8c1d179a2f7c303860904fe305c42d806f00da1f2409686710e12029402b8259047607ba052c02b10c2242c126804714ae219405885ab09c2116a036c22f003a006c07e82af00da0492037c22f10d6218c267801d01ce0c7c037842905e21f2203ec599045e00d443588630056000c21080a50c0e01f45f18bd91e1215141988bdd071a051203ec599045e218c210807d014b242c00d8bf91d1e125c0ed85de80fb164c00d8bc3136a2eca03dc06500be00d403d8bbf043e2f640348e8e80f716645078421118a005400d8bc30a8a24d400d8bc30056000c28c838b1182129c5dc405f8b3208bc153805f0f76029c431406f921614647478331092e0bcc2ef85330add017e2cc82a700ca08bc2138425059a017c032c51b000a09b420b405f838a00ac28a8497091a0d14747885d1b49015e42c887f0b3621da022c2b9008a1df2026c22f00dd00e613f8d6a806b00d448581c5092e126c0fe40358b4600ac00e801b0a360014001861d0c360c0418582bd05620aec08d81c5092e123424d8493082e3a3c05184bb1e22037c0e980ef040e309a015c039123200ac4858035003a00140e2848d02ce03440ae8e3080732464074802b893600d400e801b000a) (q (ReplayFast.packedGroup 6 0x3c0c1d980a48067004400680150052005c03480751812015c04e803280af01a400b802906ae0054006801100ea00cc00a800d0022302404d897b17de2ac41068c111e06015c1d7836f038901d603a83568057012455a402980520d5c059800704761d440c5802a805300a40498075016500a604980b30052001c05b8276812702cc014893900222414046c5470de501962a48064805300a404a8093002e02dc04640958126001c03480ab0e9601d60c580748127005c49c8317009225a2046c04f004700b40684007811a004400683570166008c00b8547016e013c003823b0e55001e003800112ae02140ed83711296012a046c011002a0d5c0598023016e013c04c8b8f00e708ec2a3872a80370d9c00d4023802e008c01680d100f1008e008800d002a008c034804f002e01cc18e8597011a1404219803300922aec3128aaa811b005c00a800d0022008c039831d00922ab2039c011001a0d0418b80491565006e291801a8047013c01480b7004500a6008800d002a01a40198016804701a40278017002a00340118547005224e2019cbef006e2ac2014c1db011a1282011cd6f006e2b9a00bc069015a013c01480170046030c04c8547002238d40624023802e01a4056804f0052026404e8015001a004454c8b1f16222c7458c80bf03b6113c05d841d1399005e03480ad009e00a404e807300460054008801717e2035c5ef40178132024c0678011002a00cc00b80c9018d008e0398069015a013c014809d002a00440118bf112f2267c250899b17fa0e344c58c1680470264049899f019e005e0088bfb002e008a049c011002a0252014c01100522c9203ac54700b639646f88efb04120664710817c805301d403480ad009e024c06580d5005202d406bc3170022033c0228c0918162e4c7748433041a304205ac011001a02d455840d5819601a4056804f005201c42a38541011e0c5c0088045004730340118b92811f003457f4029802201a4056804f011e033c014408f802200340678ab0805300a40474093802201a404980cb181e02d60e78547034e02d2065c011002a01a404ac0710a8e2fba049c00d002a01a406580710a8e150404a80928197003400a8069015a013c06580cf8a8e01c60e780708197368c0678af0817f267c58d408f811e2fea03ac011162e01a4056804f127200440068bdd1556151c014808f17b601d406580be80eb151c4cd81a700ea2f8a03dc31700f5034618b8008819f00a404740cd97262fec6058bef041a007460840cb834e1a3a056c069015a004405b8be4814b029460f40c9956216345f740c7802e3032062cb11162e223c59040c380222c72060cb271642083458840bf93ba2f8202cc53f00b102ee5918023162102de2a3827d00b502d6347869f1d2605dc734407180e23962059c069015b004460740ab80221d72052c53f0e55028e2a383670a461d4a04ac99f13362bda049cdbb133e36aa048cec9011a3b12047c3190011023620e8254811716dc2b4408784ce378a03dc099001101a6043806900f601f2043c07b06e901f603e8ad8810715040d88ef2810310740ed407f9536002c589407d80162efa03dc07300d201e600a801117e901d60e7869f03cd01ce0068011157101c60bb8ef280df0f34176830d068501b600a896480d70ea417a82ac80d300646f14017835a005a033c00d12dd01961d9816c80c709fc02d405f847e27e202ec2d900b71cbc32182b7033d01460288ac680b31bf420e8e0f0661015e74784350e8501460248b3e809f326c0088bac8007000c75f404d800635c2025c003045901260018dfe808b000c760403f8006391201ec0031c6d00ee0018eac8073000c394403780061af2004c003001100d6001851e8057151c77d401b80360d1a011c44f07662ba2010c52503d1007e2928131068d00762198ec4803700fc1a2401986de0a1a00bc5411de5001624a8491003d000e011800307ee0fec00f80170a0a089a001c021000a008c015801b0006146400c81d5011601cc17280bb0db60c2c02785710c3e01e45844019806e00840028035002e008c28283d90056000c42980390f0601d404680830cae1d1400e80190af203942a7830f00ad007601180210056100c1b5800300ea00d44248519070e001400b804f0ae2007201cc0210a3200140118091011600f405f814a806f0084001802b0a320e1c0028035002e008c1b984a108060244045803d017e01c40ea88270d322122010c003005614641c38005006a005c01183fd0802091c028857f00720cb4090803b1092013c00ec8270d3201c2002c035004600cc00e8021000a10042bf8039037e05c2010c023003a0114015800307f6008403a80bb00e500860ea8023003a0dcc1fd801f07f201142938033006a005c282885300420b0418081bb011e21040ba80350f0605ac046802307b200ac17d868d0466095c0648842804300ac01183f907f600d43c18853002e058411982fa803b00d400b80230056006c0018051000a0fdc1fd801f004209bc0cb8305009a07d4422807502c208cc5b3827f170d00160248033006a008c28c80051092258c00e808b03a900760198fab037e00ac00e801b000600dc77688b1009601cc07e80ff110a22b42f3869480973eac01a8849002e00ac2e58059021501260198035002e008c01580030a32) (ReplayFast.packedGroup 6 0x6a015c3190006023a014c00f1aa5006e00f841d1aae006c5518c52804b00740128a9719f10096055801d804a011c00e4025805200742a38025001e0d8418c8017009a00ec02280991d1e010c07182c3065e09ac0448ef316f5009600e8029002e0134012800f133e151c015804b04761cbc72880388097310c63e819d166900e6726874f16f90096007802b00720c641b08e8f1d9200b4012838d001e19cc1df834309120cbc1614005800a012a026c00f199500a600e836100523a3c196841d071a151c39640478a8e0d841968e8f083a013201fc361086a011c1fd803e809b0e3439640258a0a0fec025401d952e251400e8025063201cc2a3804500be09fc02d8051187d007665d8017802e00746c4402f800e01e200ec055003a005c017802106c201346ea807704d63a3c197805d1ba501361b08e8f1a2a001c20e86fd095601e200ec04d002e007202ec1eb181d013600b8d15002e013402a800700e9015600b8d54809b2a5c026801719f1013600a80e7009a001c02e404d802a005c6a1402f802e003c6e44017809a005c017404d805e0d84007804d065a0e347788ddc809b003c026402f80aa00bc75940559aea00be0178327005e028c2a3869d0a4a1cf425483330dfa37dc286863f1c0e13343348e3b077e0f6c079840f087e11f42708343069601547118e1314f233f46da80110b6e10b202acd0108fa395c6f68df10dae388c70980110316223c296863b011610b2026c02b1ab500be54b802e8073150c6ee402f801e0cda014c00f1ab5009668080071a8d003e012800f0142026c026400f804a003c38389d906ed00765ee80131add006e0308cda801f003c00d8024801f007400780a5005201fc69e8c671b3a090c77d818704e625f2014c01d005234f200ec025007a00e400780a5003a01fc0178c871bd2014611d874e805f063c028401d801e00e4003801d1a5e02940c7802f0bc201946638a49199a01546684065800e17840c286a91cf62eac68a8d2d00aa349201cc025007a003c6b48ca5031e09f401c802500de26b46aa400f801e0a62017c23d186e1d3c13e8c891c5600bc50140558a8e019201cc74f1ad5003e012803d0072029c01280550632063c054800f00fe01463a78e2b04fa3352007c007080a3404009800f00a209f460a8e2a80a327dc02840a9994a355413e89ac805f009401783cd096627d2053c0a70a1e009401783cd070e1c5c1fd81c508be0d92053c025079a066c649407f8a8e01d2026c04d00e501d62a28dd6804b01d4052807f004a345203fc07500fe02960b983610eaa3a3a03fc075133e01fc03a802501420c7c1998011019a2f7203fc07f00ea029415483a90555029603f802519b501fe03a807f05520ea40068ae281271514031407f804a0a2203cc011182501d603c837480c308745e54039997a36da012c02508d614944ec8988804b009401acbe5002233c2012c025006a00e4050806100223112030cb89000e2e2a01cc035007202841b08ec5085e011c4dc80a1007f025c18782011bd625f201cc025006a02840e6801d007e08bc0ad804f007208ec11f89150022338a01cc0390a8e018400380a680c32c540088b44807304fc4d98039000e02a201cc0390022088467040399762087c5e94035806a3acc6ba8035806a25cc5358035807e00940278945000e050c01a801314a22f0201aca510165009618c80250a4a11ac2ca82510126041401a83bf0a7a02742ca804f007224dc052805f842a341201cc01500263acc0528bc2804b00940508d73004a028402f80730072013c2a38299039e09f431e81a1046a1a7c17f866d027a03dc030849d077e0bba039c1df12e62584556405f81422512012c02500be2cbc59d8b391e2a2cb202fc02500e600744cf805f00ea00fc027854700fe2d1c5aa8b511c322c4a03fc01101822c5a03ac99f003a01fc00880c112d1017e5b08b5f168a2d5c5ae854300bd01ce0128143004a1c4a036c00f15510096012821900da01cc62582b3189101ce1bc8a0500223c345ce406d980630ea012c02500da33c40368b6900e101b603982cf1a61009669e802519ca01f40578ce2804b01b40088025185a0de40068011157a0d847a78a2f00e90096008800d004a35a4057c23f015e00fc02740258a860074762841d157600942ce406d80da02d45d38d04816b02e401f804f015e08fc697406d802a00445fc801500da00fc02780d3015f04fc14080ae8167097468140af895a253a021c31906c23b24393800907f6010c77f40a9826e2efa053c29b16a102962568efd05021b9470987570b0d025621782f8812716544d540918a9205b203ac23f1e2e08745eb4065847a3c5c70a87490b623bec10d82170592138c0c6873880b304fc1e1850a80af001c0348d15000e2efc54b80071a0200a4032800700ae08f402c804f01323114228803280af015c00380211a5d019602b8a97000e2eec67d800b15aa00847648d21076602bc68d4057800e2efc003802b0052015c1ba87d900b312a402c852700fa349c0328d2d026e10942de4057805600a40038bbf0476001c019844f1a1500ce0548dfd0816029c2dc402b800e3472014c00719e1005e2a38090800f01a400380110066302c0198011001a0d5c0148007002e0ca418e802b065200440068015013a0e045f98ab50476))) (q (q (ReplayFast.packedGroup 5 0x2e00b80390516007a000c01f002e00e400585ff0002390c2a6841d00362f140168d408037014c00b8039003e17fc04d801b013200ba005c01f002e00e44a2803900a6026c00d8043001634ec5e7821d0049002e01c893300162f12016c2830956103451986fb15ba19a46fc83a90059002e0058adc803f007c00b4039807202b400f403980a6026402c88e9000e00e45d74017952e097c02f805d006a005c0468bfa80bf017401a80530136005c47a8bb7003624cc6004017802e009a02ec053013227a45d2405b80262ea202cc011003d015e020832a80ab08740234045889e0112018cc570032356a00bc0170061002600b800880a3005c783404f802e3cb2026c01700e1012e00b805a8093005c4754047802e3c5a022c0170e61010e0d686ca8033005c00c4041802e387201fc0171df500f600b8e568077005c2864025802e094a00ec0070065005e00e801700d2001c2a38d14802f01fc51f80330a8a005c01283ab005500962a28214802f005400b401d928a00742a08d650a8e35542a28d6b02820e9c2508024803b151c6aa85411aca15146b5801d0966351c162806c8073024c01a402f80222f3c4998ba0804708ec017400580460012000c06b000100ce019800f1a3900ce00f8d0b006634541ba899d00f900ce0238374804b09ac19c8a41074e009408c80f88003000479883a9010e0e22018ce2304fa1932007c00f004d00261078e3d0d5e10747048008805f113c019402d80020a0c6d9811f01e900ae0068011157900a600f8d06804f007c6854025874e0242011c3611d8a05cc0b7400580620c6c0b9807b06c22674747832d000a00fc04b82c3040212544be401f86ea01a468a85470046007c000809d013633c40278c4504fa337c11d80590c7a2d3c0e3807d010a009c7818301060a0ecc374401f804601a46788d15003e013c13e80d10a4234b468a8547062e2efc03e861300921aac5a78df90d42337a00fc03d003d008e0348d150a8e34740118c450033113c00c8e46804734740348d150a8e008c05886f30fb1008e68e80691a2a151c01186f31935008e011801f969e151c6d6401d874e02541ce401b80020b1c27740178a8a34c2004c73306fd000e0018d89002e011c00440178006003c6c840098532000e00b801d001e00941b0899f003600a46878d1100063a3c00f8057137a107468b8d1904fe1aca001c361002e331c18c800300122b4c0168b4b0106344c135832d008626a40e24029803600941b08017003a331c00380750052026400f80410e9e00ba014c3190006003400380631601006e00e8cdb004a0d8400b801d198e00a40158e8f0132) (ReplayFast.packedGroup 4 0x3c202800101620024001809e800b003c20280010162002404f8007000a2efc0c5800317fd00260048035000208ec0028a97001601445f9400b8fda002601a8009043a0dd2004c0090069001e0058001001e1014058803112890016003800f00020064003899f000a1c92003c945000b001c00282a0801700d4000823b0016060c01d81870002003c227803504761b4c32f833b12d602f2005cded007900160028007006a000411d852700aa2a5c14f8cf6800f00cc01a8001001602044cf80410002004c003803504763a1a009c001008a003a003cbb7000e301a002c035001e008c0004003800a000a007c0350026003c00b80010476006c00f81490d521aac6f68df9030605dc024401f847605ec0bc80491bde060a00dc9f7002200ca00bc0130e36003a009c1af18320004009823b00aa3472009c35f19b9002e11d80548013000411d80468003002400080530132026c005805b1971002e00b80090002014c04d800b139626944df8007043a015c6d7400b8002004c4ba400980120004029809b001600a200bc00100a6026c6ad400b802200044f240098006014c000809b133a019c68e4001800201a40014001802e00e44ff801f002e00e40008d550016006c34f80088037382471d8bc91289002613e84a9007201244a2817b0011)) (q (ReplayFast.packedGroup 2 0xc0008bf8800f00d400389b5006600140154007806600d40028007043a002413f8abc801300d40258032800f00340194005803a1cda000c001006d000e00e8b288003000c4a28005004200040018d68800300040078451009e00d2002c0071a9e000e00280110006009a002c005006a000411d803e8007) (ReplayFast.packedGroup 0 0x380350e6e00cc00a804b002209fc0268737000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25863 : (runProg 6 (evenMask 217) (s25863,get4 s25863 0) p25863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h55 h57 h67 h68 h74 h82 h83 h85 h89 h110 h111 h114 h119 h124
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u68 Z141 68)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u112 (R u96 Z3309 96) 112) 124)
  have good : Claims4 f s25863 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1244 96),(R Z5887 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2076 112),(R Z7260 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3156⟩,⟨⟨(R Z378 u4 4),Z4510,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1485,Z6557,Z1485,Z1485⟩,⟨(R u48 Z2249 48),Z7381,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3463⟩,⟨⟨Z650,Z4782,Z650,Z650⟩,⟨(R u96 Z1643 96),Z7015,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),(R (R (R Z7527 u55 55) u82 82) u119 119),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3707⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5197,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7163 u55 55) u119 119),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2879,(R Z7702 u89 89),Z2879,Z2879⟩,Z3990⟩⟩,⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4294,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1317,(R (R Z6190 u74 74) u89 89),Z1317,Z1317⟩,⟨Z2144,(R (R (R Z7279 u55 55) u74 74) u119 119),Z2144,Z2144⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u2 Z470 2),Z4574,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u32 Z1531 32),(R (R Z6897 u55 55) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2306,(R Z7415 u83 83),Z2306,Z2306⟩,Z3525⟩,⟨⟨Z676,Z4926,Z676,Z676⟩,⟨Z1723,(R Z7047 u74 74),Z1723,Z1723⟩,⟨(R u113 Z2603 113),(R Z7550 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5222,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨Z1951,(R (R Z7189 u74 74) u83 83),Z1951,Z1951⟩,⟨(R u124 Z2984 124),(R Z7730 u89 89),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4054⟩⟩,⟨⟨⟨Z276,Z4370,Z276,Z276⟩,⟨Z1378,(R Z6293 u82 82),Z1378,Z1378⟩,⟨Z2191,(R Z7312 u82 82),Z2191,Z2191⟩,Z3324⟩,⟨⟨Z541,Z4654,Z541,Z541⟩,⟨Z1572,(R Z6932 u82 82),Z1572,Z1572⟩,⟨(R (R Z2345 u110 110) u111 111),Z7454,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3614⟩,⟨⟨Z737,Z5068,Z737,Z737⟩,⟨Z1799,Z7080,Z1799,Z1799⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R Z7587 u83 83) u89 89),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3829⟩,⟨⟨(R Z1145 u85 85),Z5253,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1988,(R (R Z7213 u74 74) u82 82),Z1988,Z1988⟩,⟨(R u124 Z3032 124),Z7781,(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4124⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4438,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),(R Z6413 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,(R Z7346 u89 89),Z2218,Z2218⟩,Z3433⟩,⟨⟨(R u68 Z599 68),Z4736,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u96 Z1604 96),(R Z6966 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R (R Z7498 u82 82) u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3663⟩,⟨⟨(R Z775 u111 111),Z5138,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u68 Z1848 68),(R Z7106 u83 83),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2769,(R Z7617 u83 83),Z2769,Z2769⟩,Z3877⟩,⟨⟨(R u32 Z1206 32),Z5368,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R (R Z7242 u74 74) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3105,(R (R Z7833 u55 55) u119 119),Z3105,Z3105⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z4248,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1255,(R Z6045 u82 82),Z1255,Z1255⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7265 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3165⟩,⟨⟨Z383,Z4526,Z383,Z383⟩,⟨Z1508,Z6581,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R (R Z7394 u55 55) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3488⟩,⟨⟨Z654,Z4906,Z654,Z654⟩,⟨(R u96 Z1648 96),(R (R Z7027 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2485 112),(R Z7534 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3716⟩,⟨⟨Z990,Z5203,Z990,Z990⟩,⟨Z1922,(R (R Z7174 u74 74) u82 82),Z1922,Z1922⟩,⟨(R (R Z2891 u119 119) u128 128),(R (R (R Z7708 u55 55) u89 89) u119 119),(R (R Z2891 u119 119) u128 128),(R (R Z2891 u119 119) u128 128)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4318,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6205 u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2158,(R (R (R Z7288 u55 55) u74 74) u119 119),Z2158,Z2158⟩,(R Z3235 u55 55)⟩,⟨⟨(R u2 Z474 2),Z4594,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R u32 Z1535 32),(R (R Z6904 u74 74) u83 83),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2313,(R Z7422 u83 83),Z2313,Z2313⟩,Z3555⟩,⟨⟨Z680,Z5007,Z680,Z680⟩,⟨Z1749,(R Z7052 u74 74),Z1749,Z1749⟩,⟨Z2647,(R Z7558 u82 82),Z2647,Z2647⟩,Z3769⟩,⟨⟨(R u21 Z1100 21),Z5226,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1957,(R Z7195 u74 74),Z1957,Z1957⟩,⟨(R Z2997 u114 114),(R (R Z7737 u55 55) u119 119),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4066⟩⟩,⟨⟨⟨Z293,Z4386,Z293,Z293⟩,⟨(R (R Z1407 u83 83) u89 89),(R (R Z6333 u55 55) u119 119),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2199,(R Z7318 u82 82),Z2199,Z2199⟩,Z3339⟩,⟨⟨Z550,Z4674,Z550,Z550⟩,⟨(R u32 Z1576 32),Z6945,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z7466,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3618⟩,⟨⟨Z745,Z5077,Z745,Z745⟩,⟨(R Z1817 u67 67),(R Z7085 u82 82),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2712 113),(R Z7594 u83 83),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3842⟩,⟨⟨(R u21 Z1149 21),Z5262,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2007,(R (R Z7218 u74 74) u83 83),Z2007,Z2007⟩,⟨Z3042,(R (R Z7799 u55 55) u119 119),Z3042,Z3042⟩,Z4138⟩⟩,⟨⟨⟨Z335,Z4454,Z335,Z335⟩,⟨(R u96 Z1450 96),(R Z6494 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2225,(R Z7350 u89 89),Z2225,Z2225⟩,Z3445⟩,⟨⟨Z621,Z4757,Z621,Z621⟩,⟨(R u96 Z1608 96),(R Z6986 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),(R (R Z7513 u82 82) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3670⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5146,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1856,(R Z7125 u89 89),Z1856,Z1856⟩,⟨Z2776,(R (R (R Z7628 u55 55) u83 83) u119 119),Z2776,Z2776⟩,Z3881⟩,⟨⟨(R u32 Z1215 32),Z5603,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3121,(R (R Z7851 u55 55) u119 119),Z3121,Z3121⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4262,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6105,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R Z7269 u74 74),Z2110,Z2110⟩,Z3182⟩,⟨⟨(R u68 Z392 68),Z4538,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R (R Z1517 u85 85) u89 89),Z6641,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z7400 u82 82) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3506⟩,⟨⟨Z660,Z4912,Z660,Z660⟩,⟨(R u96 Z1653 96),(R Z7037 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2512 113),(R Z7540 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3737⟩,⟨⟨(R Z1015 u4 4),Z5212,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1930,(R Z7179 u74 74),Z1930,Z1930⟩,⟨(R u113 Z2927 113),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4022⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4334,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6243 u83 83),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2165,(R Z7296 u89 89),Z2165,Z2165⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z512,Z4614,Z512,Z512⟩,⟨(R u96 Z1549 96),(R Z6909 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2319,(R Z7439 u89 89),Z2319,Z2319⟩,Z3564⟩,⟨⟨Z697,Z5060,Z697,Z697⟩,⟨(R (R Z1763 u66 66) u114 114),Z7058,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨Z2664,(R (R (R Z7563 u55 55) u82 82) u119 119),Z2664,Z2664⟩,Z3793⟩,⟨⟨(R u21 Z1105 21),Z5233,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1966,(R (R (R Z7202 u74 74) u82 82) u83 83),Z1966,Z1966⟩,⟨(R (R (R Z3021 u51 51) u57 57) u60 60),Z7754,(R (R (R Z3021 u51 51) u57 57) u60 60),(R (R (R Z3021 u51 51) u57 57) u60 60)⟩,Z4078⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4402,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1411 u83 83),(R (R Z6359 u82 82) u89 89),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2205,(R Z7323 u83 83),Z2205,Z2205⟩,Z3393⟩,⟨⟨(R Z562 u67 67),Z4694,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6950 u82 82),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2361 48),(R (R Z7483 u55 55) u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3645⟩,⟨⟨Z761,Z5097,Z761,Z761⟩,⟨Z1821,(R Z7092 u82 82),Z1821,Z1821⟩,⟨Z2748,(R Z7603 u83 83),Z2748,Z2748⟩,Z3861⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5267,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2025 u111 111),(R (R (R (R Z7223 u55 55) u74 74) u83 83) u119 119),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u124 Z3080 124),Z7811,(R u124 Z3080 124),(R u124 Z3080 124)⟩,Z4154⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4474,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u124 (R u96 Z1457 96) 124),(R Z6525 u89 89),(R u124 (R u96 Z1457 96) 124),(R u124 (R u96 Z1457 96) 124)⟩,⟨Z2235,Z7359,Z2235,Z2235⟩,Z3451⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4770,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1632 32),Z6993,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3677⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5163,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u68 Z1860 68),Z7138,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2783 u114 114),(R Z7690 u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3885⟩,⟨⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R Z7250 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3134,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4278,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1312,(R (R Z6154 u55 55) u119 119),Z1312,Z1312⟩,⟨Z2134,(R (R (R Z7274 u55 55) u74 74) u119 119),Z2134,Z2134⟩,Z3193⟩,⟨⟨(R u65 Z443 65),Z4556,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1521 32),(R Z6884 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),(R Z7406 u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3519⟩,⟨⟨Z668,Z4921,Z668,Z668⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7043 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7545 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3759⟩,⟨⟨(R u21 Z1044 21),Z5216,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1943,(R (R (R Z7184 u55 55) u74 74) u119 119),Z1943,Z1943⟩,⟨Z2946,(R Z7726 u89 89),Z2946,Z2946⟩,Z4042⟩⟩,⟨⟨⟨Z263,Z4350,Z263,Z263⟩,⟨Z1369,(R (R Z6278 u55 55) u119 119),Z1369,Z1369⟩,⟨(R (R Z2184 u74 74) u110 110),Z7305,(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z531,Z4634,Z531,Z531⟩,⟨(R u96 Z1559 96),(R (R (R Z6913 u55 55) u74 74) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,Z7446,Z2341,Z2341⟩,Z3591⟩,⟨⟨(R Z721 u110 110),Z5064,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7066,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u124 Z2674 124),(R (R Z7581 u83 83) u89 89),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3823⟩,⟨⟨Z1141,Z5239,Z1141,Z1141⟩,⟨(R Z1974 u110 110),(R (R Z7207 u74 74) u82 82),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z3028 124),Z7769,(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4090⟩⟩,⟨⟨⟨Z309,Z4422,Z309,Z309⟩,⟨(R u32 Z1419 32),(R (R (R Z6386 u55 55) u82 82) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2211,(R Z7330 u83 83),Z2211,Z2211⟩,Z3399⟩,⟨⟨(R Z586 u4 4),Z4718,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u96 Z1600 96),(R (R (R Z6955 u55 55) u82 82) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),(R (R Z7492 u82 82) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3654⟩,⟨⟨Z771,Z5116,Z771,Z771⟩,⟨(R Z1844 u4 4),(R Z7101 u83 83),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R Z2756 u50 50),(R Z7611 u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3873⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5298,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2030,(R (R Z7238 u74 74) u89 89),Z2030,Z2030⟩,⟨(R (R u124 Z3100 124) u128 128),Z7817,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩,Z4170⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4490,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1477 21),Z6547,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R Z2241 u111 111),(R (R Z7373 u55 55) u119 119),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3456⟩,⟨⟨Z645,Z4775,Z645,Z645⟩,⟨(R u32 Z1637 32),Z7004,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),(R Z7523 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3699⟩,⟨⟨(R u2 Z897 2),Z5183,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨Z1871,(R (R Z7148 u55 55) u119 119),Z1871,Z1871⟩,⟨(R Z2864 u55 55),(R Z7697 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3978⟩,⟨⟨(R u96 Z1236 96),Z5745,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R Z7256 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3152,Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4234,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1245 96),Z5943,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2079,(R (R (R Z7261 u55 55) u74 74) u119 119),Z2079,Z2079⟩,Z3157⟩,⟨⟨(R Z379 u4 4),Z4514,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u21 Z1486 21),Z6561,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2253 48),Z7390,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3464⟩,⟨⟨Z651,Z4814,Z651,Z651⟩,⟨(R u96 Z1644 96),Z7017,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R Z7529 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3708⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5198,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1899,(R (R Z7167 u55 55) u119 119),Z1899,Z1899⟩,⟨Z2885,(R Z7703 u89 89),Z2885,Z2885⟩,Z3994⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4298,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1324,(R Z6193 u74 74),Z1324,Z1324⟩,⟨Z2145,(R (R (R Z7283 u55 55) u74 74) u119 119),Z2145,Z2145⟩,Z3211⟩,⟨⟨Z471,Z4582,Z471,Z471⟩,⟨(R u32 Z1532 32),(R Z6901 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2308,(R Z7416 u83 83),Z2308,Z2308⟩,Z3528⟩,⟨⟨Z677,Z4932,Z677,Z677⟩,⟨(R u2 Z1725 2),(R Z7048 u74 74),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u113 Z2604 113),(R Z7551 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩,⟨⟨Z1095,Z5223,Z1095,Z1095⟩,⟨Z1953,(R (R Z7191 u74 74) u89 89),Z1953,Z1953⟩,⟨(R u124 Z2985 124),Z7733,(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4056⟩⟩,⟨⟨⟨Z277,Z4374,Z277,Z277⟩,⟨Z1380,(R Z6298 u83 83),Z1380,Z1380⟩,⟨Z2192,(R Z7313 u82 82),Z2192,Z2192⟩,Z3328⟩,⟨⟨Z544,Z4658,Z544,Z544⟩,⟨(R u32 Z1573 32),(R Z6935 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2346 u110 110),(R (R Z7457 u55 55) u119 119),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3615⟩,⟨⟨Z738,Z5069,Z738,Z738⟩,⟨(R Z1813 u67 67),Z7081,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u49 Z2698 49),(R Z7589 u83 83),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3830⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z5258,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1990,(R (R Z7214 u74 74) u82 82),Z1990,Z1990⟩,⟨(R u124 Z3034 124),(R (R Z7783 u55 55) u119 119),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4126⟩⟩,⟨⟨⟨Z328,Z4442,Z328,Z328⟩,⟨(R u96 Z1444 96),(R Z6422 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,(R Z7347 u89 89),Z2219,Z2219⟩,Z3434⟩,⟨⟨(R u68 Z600 68),Z4737,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u96 Z1605 96),(R (R (R Z6967 u55 55) u83 83) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),(R (R Z7499 u82 82) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3665⟩,⟨⟨Z777,Z5141,Z777,Z777⟩,⟨(R u68 Z1851 68),(R Z7122 u89 89),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2770,(R (R (R Z7619 u55 55) u83 83) u119 119),Z2770,Z2770⟩,Z3878⟩,⟨⟨(R u32 Z1209 32),Z5459,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),(R (R Z7243 u74 74) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,(R (R Z7845 u55 55) u119 119),Z3108,Z3108⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4250,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6058 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7266 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3179⟩,⟨⟨(R u68 Z386 68),Z4530,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6586 u55 55) u119 119),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2273 112),Z7395,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3500⟩,⟨⟨Z656,Z4907,Z656,Z656⟩,⟨(R u96 Z1649 96),Z7028,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R (R Z7535 u55 55) u82 82) u119 119),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2487 u110 110) u111 111) 112) u128 128)⟩,Z3719⟩,⟨⟨Z993,Z5206,Z993,Z993⟩,⟨Z1923,(R (R Z7175 u74 74) u83 83),Z1923,Z1923⟩,⟨(R Z2892 u128 128),(R Z7710 u89 89),(R Z2892 u128 128),(R Z2892 u128 128)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z6218 u55 55) u74 74) u119 119),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2159,(R Z7291 u74 74),Z2159,Z2159⟩,(R Z3236 u55 55)⟩,⟨⟨Z475,Z4598,Z475,Z475⟩,⟨(R u96 Z1546 96),(R (R Z6906 u74 74) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2314,(R Z7434 u89 89),Z2314,Z2314⟩,Z3557⟩,⟨⟨Z692,Z5057,Z692,Z692⟩,⟨(R Z1759 u114 114),Z7053,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u60 60),(R Z7560 u82 82),(R (R (R Z2650 u50 50) u51 51) u60 60),(R (R (R Z2650 u50 50) u51 51) u60 60)⟩,Z3771⟩,⟨⟨(R u21 Z1101 21),Z5227,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1960,(R Z7196 u74 74),Z1960,Z1960⟩,⟨Z2999,Z7743,Z2999,Z2999⟩,Z4068⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4390,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z6334 u55 55) u119 119),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2201,(R Z7319 u82 82),Z2201,Z2201⟩,Z3386⟩,⟨⟨Z557,Z4678,Z557,Z557⟩,⟨(R u32 Z1577 32),(R (R Z6946 u82 82) u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),(R (R Z7470 u55 55) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3619⟩,⟨⟨Z747,Z5083,Z747,Z747⟩,⟨Z1818,(R Z7087 u82 82),Z1818,Z1818⟩,⟨(R u113 Z2713 113),(R Z7595 u83 83),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3852⟩,⟨⟨(R u21 Z1151 21),Z5263,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2010,(R (R Z7219 u74 74) u83 83),Z2010,Z2010⟩,⟨Z3043,Z7801,Z3043,Z3043⟩,Z4142⟩⟩,⟨⟨⟨Z336,Z4462,Z336,Z336⟩,⟨(R u96 Z1451 96),(R Z6497 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2229,(R Z7351 u89 89),Z2229,Z2229⟩,Z3446⟩,⟨⟨Z622,Z4763,Z622,Z622⟩,⟨Z1624,(R Z6987 u89 89),Z1624,Z1624⟩,⟨(R u48 Z2411 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5147,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u68 Z1857 68),Z7128,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2780,(R (R (R Z7629 u55 55) u83 83) u119 119),Z2780,Z2780⟩,Z3882⟩,⟨⟨(R u32 Z1216 32),Z5658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3131 u57 57),Z4198⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4266,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨Z1307,(R Z6115 u82 82),Z1307,Z1307⟩,⟨Z2130,(R Z7271 u74 74),Z2130,Z2130⟩,Z3184⟩,⟨⟨Z395,Z4546,Z395,Z395⟩,⟨(R (R Z1518 u85 85) u89 89),Z6649,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u124 (R u112 Z2280 112) 124),(R Z7402 u82 82),(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,Z3510⟩,⟨⟨Z665,Z4913,Z665,Z665⟩,⟨(R u96 Z1655 96),(R (R Z7039 u74 74) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2513 113),(R Z7541 u82 82),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3739⟩,⟨⟨(R u68 Z1034 68),Z5213,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1931,(R Z7180 u74 74),Z1931,Z1931⟩,⟨(R u113 Z2930 113),(R Z7716 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4026⟩⟩,⟨⟨⟨Z247,Z4338,Z247,Z247⟩,⟨(R (R Z1359 u74 74) u82 82),Z6253,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2170,Z7297,Z2170,Z2170⟩,(R (R (R Z3261 u111 111) u119 119) u128 128)⟩,⟨⟨Z518,Z4618,Z518,Z518⟩,⟨(R u96 Z1556 96),(R Z6910 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,(R (R (R Z7440 u55 55) u89 89) u119 119),Z2338,Z2338⟩,Z3572⟩,⟨⟨Z705,Z5061,Z705,Z705⟩,⟨Z1765,Z7059,Z1765,Z1765⟩,⟨(R u124 Z2671 124),(R (R Z7578 u83 83) u89 89),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3794⟩,⟨⟨Z1114,Z5235,Z1114,Z1114⟩,⟨Z1969,(R (R (R Z7204 u74 74) u82 82) u89 89),Z1969,Z1969⟩,⟨(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R Z7755 u55 55) u119 119),(R (R (R Z3023 u51 51) u57 57) u60 60),(R (R (R Z3023 u51 51) u57 57) u60 60)⟩,Z4080⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4406,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6362 u82 82),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2206,(R Z7324 u83 83),Z2206,Z2206⟩,Z3394⟩,⟨⟨(R Z563 u67 67),Z4702,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1581 32),(R Z6951 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2362 48),(R (R Z7484 u55 55) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3649⟩,⟨⟨Z762,Z5100,Z762,Z762⟩,⟨Z1826,(R Z7093 u82 82),Z1826,Z1826⟩,⟨Z2749,(R Z7605 u83 83),Z2749,Z2749⟩,Z3866⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5272,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2027 u111 111) u119 119),(R (R Z7224 u74 74) u83 83),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨(R u124 Z3081 124),(R (R Z7812 u55 55) u119 119),(R u124 Z3081 124),(R u124 Z3081 124)⟩,Z4158⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4478,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u124 (R u96 Z1458 96) 124),(R Z6530 u89 89),(R u124 (R u96 Z1458 96) 124),(R u124 (R u96 Z1458 96) 124)⟩,⟨(R Z2236 u111 111),Z7361,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3452⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4771,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1633 32),Z6996,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2460 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3680⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5167,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u68 Z1863 68),(R (R Z7141 u55 55) u119 119),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2785 u114 114),(R Z7691 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3886⟩,⟨⟨(R u96 Z1229 96),Z5733,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z7251 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3135,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4282,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1314,(R (R Z6155 u55 55) u119 119),Z1314,Z1314⟩,⟨Z2135,(R Z7275 u74 74),Z2135,Z2135⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4558,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1522 32),(R Z6887 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u124 (R u112 Z2287 112) 124),(R (R (R Z7407 u55 55) u82 82) u119 119),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3521⟩,⟨⟨Z669,Z4922,Z669,Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7044 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7547 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3760⟩,⟨⟨(R u21 Z1046 21),Z5217,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1945,(R Z7185 u74 74),Z1945,Z1945⟩,⟨Z2965,(R (R (R Z7727 u55 55) u89 89) u119 119),Z2965,Z2965⟩,Z4046⟩⟩,⟨⟨⟨(R u2 Z265 2),Z4354,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1374,Z6285,Z1374,Z1374⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7307 u82 82) u83 83),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4642,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1560 96),(R Z6914 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7449 u55 55) u119 119),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3595⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z5065,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7067,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z2677 u114 114),(R (R Z7583 u83 83) u89 89),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3826⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z5241,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1975 u110 110),(R (R Z7208 u74 74) u82 82),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z3029 124),Z7771,(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4094⟩⟩,⟨⟨⟨Z310,Z4426,Z310,Z310⟩,⟨(R u32 Z1424 32),(R Z6389 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2212,(R Z7343 u89 89),Z2212,Z2212⟩,Z3424⟩,⟨⟨Z588,Z4730,Z588,Z588⟩,⟨(R u96 Z1601 96),(R Z6956 u82 82),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),(R (R Z7493 u82 82) u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3658⟩,⟨⟨(R Z772 u111 111),Z5122,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1845,(R (R (R Z7103 u55 55) u83 83) u119 119),Z1845,Z1845⟩,⟨(R Z2757 u50 50),(R (R (R Z7614 u55 55) u83 83) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3874⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5303,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2032 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z7828 u55 55) u119 119),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,Z4172⟩⟩,⟨⟨⟨Z353,Z4494,Z353,Z353⟩,⟨(R u21 Z1480 21),Z6549,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2242,Z7375,Z2242,Z2242⟩,Z3458⟩,⟨⟨Z646,Z4777,Z646,Z646⟩,⟨(R u32 Z1638 32),(R (R Z7005 u55 55) u119 119),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2466 48),(R Z7524 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3701⟩,⟨⟨(R u2 Z900 2),Z5185,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨Z1873,(R (R Z7154 u55 55) u119 119),Z1873,Z1873⟩,⟨(R Z2865 u55 55),(R Z7699 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3982⟩,⟨⟨(R u96 Z1238 96),Z5746,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2071 112),(R Z7257 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3153,Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4238,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1247 96),Z5951,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2083,(R Z7262 u74 74),Z2083,Z2083⟩,Z3158⟩,⟨⟨(R u68 Z380 68),Z4518,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1489,Z6569,Z1489,Z1489⟩,⟨(R u48 Z2255 48),(R (R Z7392 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3465⟩,⟨⟨Z652,Z4854,Z652,Z652⟩,⟨(R u96 Z1645 96),(R (R Z7018 u55 55) u119 119),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),(R Z7530 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3710⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5200,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1918,(R (R Z7168 u55 55) u119 119),Z1918,Z1918⟩,⟨(R (R Z2888 u119 119) u128 128),(R Z7704 u89 89),(R (R Z2888 u119 119) u128 128),(R (R Z2888 u119 119) u128 128)⟩,Z3998⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z4310,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1327,(R Z6194 u74 74),Z1327,Z1327⟩,⟨Z2146,(R Z7284 u74 74),Z2146,Z2146⟩,(R Z3233 u55 55)⟩,⟨⟨Z472,Z4586,Z472,Z472⟩,⟨(R u32 Z1533 32),(R Z6902 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2310,(R (R (R Z7419 u55 55) u83 83) u119 119),Z2310,Z2310⟩,Z3533⟩,⟨⟨Z678,Z4935,Z678,Z678⟩,⟨(R u2 Z1727 2),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u113 Z2615 113),(R (R (R Z7553 u55 55) u82 82) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3765⟩,⟨⟨(R u21 Z1096 21),Z5224,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1954,(R Z7193 u74 74),Z1954,Z1954⟩,⟨(R u124 Z2988 124),Z7734,(R u124 Z2988 124),(R u124 Z2988 124)⟩,Z4062⟩⟩,⟨⟨⟨Z287,Z4378,Z287,Z287⟩,⟨Z1383,(R Z6306 u89 89),Z1383,Z1383⟩,⟨Z2197,(R (R (R Z7316 u55 55) u82 82) u119 119),Z2197,Z2197⟩,Z3335⟩,⟨⟨Z545,Z4666,Z545,Z545⟩,⟨(R u32 Z1574 32),Z6941,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z7460,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3616⟩,⟨⟨Z739,Z5071,Z739,Z739⟩,⟨(R Z1814 u67 67),(R (R Z7082 u82 82) u83 83),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z7590 u83 83),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3831⟩,⟨⟨(R Z1147 u82 82),Z5259,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z2002 u55 55),(R (R (R Z7216 u74 74) u83 83) u89 89),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u124 Z3035 124),(R (R Z7787 u55 55) u119 119),(R u124 Z3035 124),(R u124 Z3035 124)⟩,Z4130⟩⟩,⟨⟨⟨Z330,Z4446,Z330,Z330⟩,⟨(R u96 Z1445 96),(R (R (R Z6433 u55 55) u83 83) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2223,(R Z7348 u89 89),Z2223,Z2223⟩,Z3437⟩,⟨⟨(R Z614 u74 74),Z4740,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),(R Z6969 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),(R (R Z7500 u82 82) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3666⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5143,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u68 Z1853 68),(R Z7123 u89 89),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2774,(R (R (R Z7623 u55 55) u83 83) u119 119),Z2774,Z2774⟩,Z3879⟩,⟨⟨(R u32 Z1210 32),Z5501,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R (R (R (R Z7244 u55 55) u74 74) u89 89) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3109,Z7846,Z3109,Z3109⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4254,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6065,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7267 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3180⟩,⟨⟨Z389,Z4534,Z389,Z389⟩,⟨(R (R Z1514 u85 85) u89 89),Z6602,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u124 (R u112 Z2274 112) 124),Z7396,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3503⟩,⟨⟨Z658,Z4910,Z658,Z658⟩,⟨(R u96 Z1650 96),Z7030,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7536 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3733⟩,⟨⟨Z996,Z5208,Z996,Z996⟩,⟨Z1924,(R (R Z7177 u74 74) u89 89),Z1924,Z1924⟩,⟨(R u113 Z2921 113),(R Z7711 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4326,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6221 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2162,(R Z7292 u74 74),Z2162,Z2162⟩,Z3250⟩,⟨⟨Z478,Z4602,Z478,Z478⟩,⟨(R u96 Z1547 96),(R Z6907 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2315,(R Z7435 u89 89),Z2315,Z2315⟩,Z3559⟩,⟨⟨Z694,Z5058,Z694,Z694⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z7055 u83 83),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7561 u55 55) u82 82) u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R u21 Z1102 21),Z5228,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1962,(R (R (R Z7198 u55 55) u74 74) u119 119),Z1962,Z1962⟩,⟨Z3018,(R (R Z7750 u55 55) u119 119),Z3018,Z3018⟩,Z4070⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4394,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1409 u89 89),(R (R Z6357 u82 82) u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2203,(R (R Z7321 u83 83) u89 89),Z2203,Z2203⟩,Z3388⟩,⟨⟨(R Z559 u67 67),Z4686,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1578 32),(R (R Z6948 u82 82) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2359 48),(R (R Z7475 u55 55) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3620⟩,⟨⟨Z748,Z5089,Z748,Z748⟩,⟨Z1819,(R Z7090 u82 82),Z1819,Z1819⟩,⟨(R u113 Z2724 113),(R Z7598 u83 83),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3854⟩,⟨⟨(R u21 Z1159 21),Z5264,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2016,(R (R Z7220 u74 74) u83 83),Z2016,Z2016⟩,⟨Z3044,(R (R Z7804 u55 55) u119 119),Z3044,Z3044⟩,Z4146⟩⟩,⟨⟨⟨Z340,Z4466,Z340,Z340⟩,⟨(R u124 (R u96 Z1452 96) 124),(R Z6498 u89 89),(R u124 (R u96 Z1452 96) 124),(R u124 (R u96 Z1452 96) 124)⟩,⟨Z2230,Z7355,Z2230,Z2230⟩,Z3447⟩,⟨⟨Z628,Z4768,Z628,Z628⟩,⟨(R u32 Z1628 32),(R Z6989 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),(R (R Z7515 u82 82) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3674⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5158,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1858,Z7132,Z1858,Z1858⟩,⟨(R Z2781 u114 114),(R Z7630 u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3883⟩,⟨⟨(R u32 Z1218 32),Z5712,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z7248 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3132,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4270,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨Z1309,Z6133,Z1309,Z1309⟩,⟨Z2131,(R Z7272 u74 74),Z2131,Z2131⟩,Z3189⟩,⟨⟨(R u68 Z398 68),Z4550,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1519,(R (R Z6694 u55 55) u119 119),Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z7403 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3514⟩,⟨⟨Z666,Z4915,Z666,Z666⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7040 u74 74) u83 83),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u113 Z2514 113),(R (R (R Z7542 u55 55) u82 82) u119 119),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨(R u68 Z1035 68),Z5214,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1934,(R Z7181 u74 74),Z1934,Z1934⟩,⟨(R u113 Z2933 113),(R Z7717 u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4030⟩⟩,⟨⟨⟨Z261,Z4342,Z261,Z261⟩,⟨Z1360,Z6255,Z1360,Z1360⟩,⟨Z2176,Z7302,Z2176,Z2176⟩,(R (R (R Z3262 u111 111) u119 119) u128 128)⟩,⟨⟨Z519,Z4626,Z519,Z519⟩,⟨(R u96 Z1557 96),(R Z6911 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,(R Z7441 u89 89),Z2339,Z2339⟩,Z3575⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z5062,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1770,Z7061,Z1770,Z1770⟩,⟨(R u124 Z2672 124),(R (R Z7579 u83 83) u89 89),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3810⟩,⟨⟨Z1121,Z5236,Z1121,Z1121⟩,⟨(R Z1971 u110 110),(R (R Z7205 u74 74) u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7757,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4082⟩⟩,⟨⟨⟨Z300,Z4414,Z300,Z300⟩,⟨Z1413,(R Z6365 u82 82),Z1413,Z1413⟩,⟨Z2208,(R Z7325 u83 83),Z2208,Z2208⟩,Z3395⟩,⟨⟨(R Z564 u67 67),Z4706,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1582 32),(R Z6952 u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2363 48),(R (R Z7485 u55 55) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3651⟩,⟨⟨Z764,Z5107,Z764,Z764⟩,⟨(R Z1840 u4 4),(R Z7094 u82 82),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2750,(R (R (R Z7608 u55 55) u83 83) u119 119),Z2750,Z2750⟩,Z3868⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5280,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2028 u111 111) u119 119),(R (R Z7225 u74 74) u83 83),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨(R u124 Z3086 124),(R (R Z7813 u55 55) u119 119),(R u124 Z3086 124),(R u124 Z3086 124)⟩,Z4162⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4482,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1466,Z6533,Z1466,Z1466⟩,⟨(R Z2237 u111 111),Z7363,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3454⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4773,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1634 32),(R (R Z6997 u55 55) u119 119),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2461 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3683⟩,⟨⟨Z894,Z5173,Z894,Z894⟩,⟨(R u68 Z1864 68),Z7142,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2786 u114 114),(R (R (R Z7693 u55 55) u89 89) u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3974⟩,⟨⟨(R u96 Z1232 96),Z5738,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R (R (R Z7253 u55 55) u74 74) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3141,Z4212⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4286,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1315,(R Z6174 u74 74),Z1315,Z1315⟩,⟨Z2136,(R Z7277 u74 74),Z2136,Z2136⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4562,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1523 32),(R Z6890 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z7410 u82 82),Z2295,Z2295⟩,Z3522⟩,⟨⟨Z670,Z4923,Z670,Z670⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7045 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R Z7548 u55 55) u82 82) u119 119),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3761⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),Z5218,(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1948,(R Z7186 u74 74),Z1948,Z1948⟩,⟨(R (R (R Z2970 u50 50) u57 57) u60 60),(R (R (R Z7728 u55 55) u89 89) u119 119),(R (R (R Z2970 u50 50) u57 57) u60 60),(R (R (R Z2970 u50 50) u57 57) u60 60)⟩,Z4050⟩⟩,⟨⟨⟨Z267,Z4362,Z267,Z267⟩,⟨Z1375,Z6287,Z1375,Z1375⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z7309 u82 82) u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3320⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4646,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1561 96),(R Z6916 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7452,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3596⟩,⟨⟨Z724,Z5066,Z724,Z724⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7071 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2681,(R (R (R (R Z7584 u55 55) u83 83) u89 89) u119 119),Z2681,Z2681⟩,Z3827⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5242,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R Z1976 u110 110),(R (R Z7210 u74 74) u82 82),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u124 Z3030 124),Z7775,(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4098⟩⟩,⟨⟨⟨Z320,Z4430,Z320,Z320⟩,⟨(R u32 Z1425 32),(R Z6397 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2214,(R Z7344 u89 89),Z2214,Z2214⟩,Z3427⟩,⟨⟨(R Z590 u4 4),Z4733,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1602 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),(R (R Z7494 u82 82) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3660⟩,⟨⟨(R Z773 u111 111),Z5127,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1846,(R Z7104 u83 83),Z1846,Z1846⟩,⟨(R Z2759 u50 50),(R Z7615 u83 83),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3875⟩,⟨⟨Z1201,Z5305,Z1201,Z1201⟩,⟨(R u48 Z2035 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7829 u55 55) u119 119),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩,Z4174⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4498,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u21 Z1483 21),(R (R Z6553 u55 55) u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),Z7377,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3460⟩,⟨⟨Z647,Z4778,Z647,Z647⟩,⟨(R u32 Z1639 32),Z7011,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2467 48),(R Z7525 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3703⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5186,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7157,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2866,(R Z7700 u89 89),Z2866,Z2866⟩,Z3984⟩,⟨⟨(R u96 Z1241 96),Z5800,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2073 112),(R Z7258 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3154,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1250,Z6029,Z1250,Z1250⟩,⟨Z2084,(R Z7264 u74 74),Z2084,Z2084⟩,Z3163⟩,⟨⟨Z382,Z4522,Z382,Z382⟩,⟨Z1502,Z6574,Z1502,Z1502⟩,⟨(R u48 Z2260 48),(R (R Z7393 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3467⟩,⟨⟨Z653,Z4904,Z653,Z653⟩,⟨(R u96 Z1646 96),(R (R Z7023 u55 55) u119 119),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2483 112),(R Z7532 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3715⟩,⟨⟨Z989,Z5202,Z989,Z989⟩,⟨Z1920,(R (R Z7169 u55 55) u119 119),Z1920,Z1920⟩,⟨(R (R Z2890 u119 119) u128 128),(R Z7705 u89 89),(R (R Z2890 u119 119) u128 128),(R (R Z2890 u119 119) u128 128)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4314,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R Z6202 u74 74),Z1330,Z1330⟩,⟨Z2156,(R (R (R Z7287 u55 55) u74 74) u119 119),Z2156,Z2156⟩,Z3234⟩,⟨⟨(R u2 Z473 2),Z4590,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨(R u32 Z1534 32),(R (R Z6903 u74 74) u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2312,(R Z7421 u83 83),Z2312,Z2312⟩,Z3553⟩,⟨⟨Z679,Z4971,Z679,Z679⟩,⟨(R u2 Z1730 2),(R Z7050 u74 74),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨Z2628,(R (R (R Z7557 u55 55) u82 82) u119 119),Z2628,Z2628⟩,Z3767⟩,⟨⟨(R u21 Z1099 21),Z5225,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1956,(R Z7194 u74 74),Z1956,Z1956⟩,⟨Z2991,Z7736,Z2991,Z2991⟩,Z4064⟩⟩,⟨⟨⟨Z288,Z4382,Z288,Z288⟩,⟨Z1405,Z6313,Z1405,Z1405⟩,⟨Z2198,(R Z7317 u82 82),Z2198,Z2198⟩,Z3337⟩,⟨⟨Z548,Z4670,Z548,Z548⟩,⟨(R u32 Z1575 32),(R (R Z6942 u55 55) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),(R (R Z7464 u55 55) u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3617⟩,⟨⟨Z740,Z5072,Z740,Z740⟩,⟨(R Z1815 u67 67),(R (R Z7084 u82 82) u89 89),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 (R u21 Z2700 21) 49),(R (R (R Z7593 u55 55) u83 83) u119 119),(R u49 (R u21 Z2700 21) 49),(R u49 (R u21 Z2700 21) 49)⟩,Z3832⟩,⟨⟨Z1148,Z5261,Z1148,Z1148⟩,⟨Z2004,(R (R Z7217 u74 74) u83 83),Z2004,Z2004⟩,⟨Z3037,(R (R Z7792 u55 55) u119 119),Z3037,Z3037⟩,Z4134⟩⟩,⟨⟨⟨Z334,Z4450,Z334,Z334⟩,⟨(R u124 (R u96 Z1446 96) 124),(R (R (R Z6434 u55 55) u83 83) u119 119),(R u124 (R u96 Z1446 96) 124),(R u124 (R u96 Z1446 96) 124)⟩,⟨Z2224,(R (R (R Z7349 u55 55) u89 89) u119 119),Z2224,Z2224⟩,Z3439⟩,⟨⟨Z618,Z4751,Z618,Z618⟩,⟨(R u96 Z1607 96),(R Z6984 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R (R Z7512 u82 82) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3668⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5144,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u68 Z1854 68),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2775,(R (R (R Z7627 u55 55) u83 83) u119 119),Z2775,Z2775⟩,Z3880⟩,⟨⟨(R u32 Z1212 32),Z5524,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),(R (R Z7245 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3115,(R (R Z7849 u55 55) u119 119),Z3115,Z3115⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4258,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6086 u55 55) u119 119),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7268 u55 55) u74 74) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3181⟩,⟨⟨(R u68 Z391 68),Z4536,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R Z1515 u89 89),(R (R Z6614 u55 55) u119 119),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),Z7397,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3505⟩,⟨⟨Z659,Z4911,Z659,Z659⟩,⟨(R u96 Z1652 96),(R (R Z7032 u55 55) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2511 113),(R Z7539 u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩,⟨⟨(R Z1014 u4 4),Z5211,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1927,(R Z7178 u74 74),Z1927,Z1927⟩,⟨(R u113 Z2924 113),(R Z7713 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4330,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6230 u74 74),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2164,(R Z7294 u83 83),Z2164,Z2164⟩,(R (R (R Z3258 u111 111) u119 119) u128 128)⟩,⟨⟨(R u2 Z479 2),Z4606,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨(R u96 Z1548 96),(R Z6908 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,(R Z7436 u89 89),Z2318,Z2318⟩,Z3560⟩,⟨⟨Z695,Z5059,Z695,Z695⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7057 u89 89),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u60 60),(R (R (R Z7562 u55 55) u82 82) u119 119),(R (R (R Z2652 u50 50) u51 51) u60 60),(R (R (R Z2652 u50 50) u51 51) u60 60)⟩,Z3774⟩,⟨⟨(R u21 Z1104 21),Z5230,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1963,(R Z7201 u74 74),Z1963,Z1963⟩,⟨(R (R (R Z3020 u51 51) u57 57) u60 60),Z7753,(R (R (R Z3020 u51 51) u57 57) u60 60),(R (R (R Z3020 u51 51) u57 57) u60 60)⟩,Z4074⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4398,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6358 u82 82) u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2204,(R Z7322 u83 83),Z2204,Z2204⟩,Z3392⟩,⟨⟨(R Z560 u67 67),Z4690,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1579 32),(R Z6949 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2360 48),Z7482,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3644⟩,⟨⟨Z749,Z5091,Z749,Z749⟩,⟨Z1820,(R (R (R Z7091 u55 55) u82 82) u119 119),Z1820,Z1820⟩,⟨Z2734,(R (R (R Z7601 u55 55) u83 83) u119 119),Z2734,Z2734⟩,Z3855⟩,⟨⟨(R u21 Z1160 21),Z5266,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2024 u111 111) u119 119),(R (R Z7222 u74 74) u83 83),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3051,(R (R Z7808 u55 55) u119 119),Z3051,Z3051⟩,Z4150⟩⟩,⟨⟨⟨Z346,Z4470,Z346,Z346⟩,⟨(R u96 Z1456 96),(R Z6522 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2231,(R (R Z7358 u55 55) u119 119),Z2231,Z2231⟩,Z3449⟩,⟨⟨Z634,Z4769,Z634,Z634⟩,⟨(R u32 Z1630 32),(R Z6991 u89 89),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2457 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3675⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5160,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u68 Z1859 68),(R (R Z7133 u55 55) u119 119),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2782 u114 114),(R Z7689 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3884⟩,⟨⟨(R u32 Z1219 32),Z5720,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R Z7249 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3133,Z4202⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4274,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1311,(R (R Z6153 u55 55) u119 119),Z1311,Z1311⟩,⟨Z2133,(R Z7273 u74 74),Z2133,Z2133⟩,Z3191⟩,⟨⟨Z403,Z4554,Z403,Z403⟩,⟨(R u32 Z1520 32),(R (R Z6698 u55 55) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7404 u82 82),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3515⟩,⟨⟨Z667,Z4916,Z667,Z667⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7042 u74 74) u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7544 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z5215,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1941,(R Z7182 u74 74),Z1941,Z1941⟩,⟨(R u113 Z2936 113),(R Z7724 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4034⟩⟩,⟨⟨⟨Z262,Z4346,Z262,Z262⟩,⟨Z1362,Z6257,Z1362,Z1362⟩,⟨(R Z2183 u110 110),(R (R Z7303 u55 55) u119 119),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z522,Z4630,Z522,Z522⟩,⟨(R u96 Z1558 96),(R Z6912 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,(R Z7442 u89 89),Z2340,Z2340⟩,Z3589⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5063,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1787 u3 3) u33 33),(R (R Z7064 u55 55) u119 119),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2673,(R (R Z7580 u83 83) u89 89),Z2673,Z2673⟩,Z3813⟩,⟨⟨Z1137,Z5237,Z1137,Z1137⟩,⟨(R Z1972 u110 110),(R (R Z7206 u74 74) u82 82),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 Z3026 124),(R (R Z7764 u55 55) u119 119),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4086⟩⟩,⟨⟨⟨Z308,Z4418,Z308,Z308⟩,⟨(R u32 Z1414 32),(R Z6381 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2209,(R (R (R Z7328 u55 55) u83 83) u119 119),Z2209,Z2209⟩,Z3397⟩,⟨⟨Z565,Z4714,Z565,Z565⟩,⟨(R u96 Z1599 96),(R Z6954 u82 82),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2364 48),(R (R Z7491 u82 82) u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3652⟩,⟨⟨Z767,Z5110,Z767,Z767⟩,⟨(R Z1843 u4 4),(R (R Z7096 u83 83) u89 89),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2754,(R Z7610 u83 83),Z2754,Z2754⟩,Z3870⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5293,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2029 u111 111) u119 119),(R (R Z7226 u74 74) u83 83),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u124 Z3092 124),(R (R Z7814 u55 55) u119 119),(R u124 Z3092 124),(R u124 Z3092 124)⟩,Z4166⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4486,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1476,Z6541,Z1476,Z1476⟩,⟨(R Z2240 u111 111),(R (R Z7366 u55 55) u119 119),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3455⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4774,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1636 32),Z7001,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R Z7522 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3684⟩,⟨⟨(R u2 Z895 2),Z5176,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1865,Z7147,Z1865,Z1865⟩,⟨Z2840,(R Z7696 u89 89),Z2840,Z2840⟩,Z3976⟩,⟨⟨(R u96 Z1235 96),Z5743,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R Z7255 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3147,Z4214⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4290,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1316,(R (R Z6177 u74 74) u82 82),Z1316,Z1316⟩,⟨Z2141,(R Z7278 u74 74),Z2141,Z2141⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4566,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1530 32),Z6896,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2301,(R (R Z7412 u83 83) u89 89),Z2301,Z2301⟩,Z3524⟩,⟨⟨Z671,Z4924,Z671,Z671⟩,⟨Z1712,(R Z7046 u74 74),Z1712,Z1712⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z7549 u82 82),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,Z3762⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5220,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1950,(R (R Z7188 u74 74) u82 82),Z1950,Z1950⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7729 u55 55) u89 89) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4052⟩⟩,⟨⟨⟨Z275,Z4366,Z275,Z275⟩,⟨Z1376,Z6290,Z1376,Z1376⟩,⟨Z2189,(R Z7310 u82 82),Z2189,Z2189⟩,Z3322⟩,⟨⟨(R Z537 u3 3),Z4650,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨Z1570,Z6927,Z1570,Z1570⟩,⟨(R (R Z2344 u110 110) u111 111),Z7453,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3613⟩,⟨⟨Z735,Z5067,Z735,Z735⟩,⟨Z1797,(R (R Z7078 u55 55) u119 119),Z1797,Z1797⟩,⟨(R u49 Z2687 49),(R (R Z7586 u83 83) u89 89),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3828⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z5247,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1977,(R (R (R (R Z7211 u55 55) u74 74) u82 82) u119 119),Z1977,Z1977⟩,⟨(R u124 Z3031 124),Z7777,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4122⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4434,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),(R (R Z6406 u83 83) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2217,(R Z7345 u89 89),Z2217,Z2217⟩,Z3428⟩,⟨⟨(R Z591 u4 4),Z4734,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1603 96),(R Z6963 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),(R (R (R (R Z7497 u55 55) u82 82) u83 83) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3661⟩,⟨⟨(R Z774 u111 111),Z5133,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1847,(R Z7105 u83 83),Z1847,Z1847⟩,⟨Z2764,(R Z7616 u83 83),Z2764,Z2764⟩,Z3876⟩,⟨⟨(R u32 Z1203 32),Z5306,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7832,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩,Z4182⟩⟩,⟨⟨⟨Z377,Z4506,Z377,Z377⟩,⟨(R u21 Z1484 21),(R (R Z6554 u55 55) u119 119),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2247 48),Z7380,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3462⟩,⟨⟨Z648,Z4779,Z648,Z648⟩,⟨(R u32 Z1642 32),(R (R Z7012 u55 55) u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2468 48),(R Z7526 u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3704⟩,⟨⟨Z941,Z5194,Z941,Z941⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7159 u55 55) u119 119),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2878,(R (R (R Z7701 u55 55) u89 89) u119 119),Z2878,Z2878⟩,Z3986⟩,⟨⟨(R u96 Z1242 96),Z5879,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2074 112),(R Z7259 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3155,Z4226⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25863 ok25863)
