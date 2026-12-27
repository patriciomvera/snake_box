import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29544 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 702640711203520528) (lf 548875) (lf 548875)) (node (lf 131404458745999) (lf 7822131135164449013776) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 294945) (lf 1728595) (lf 1728595)) (node (lf 136905775456473) (lf 1071984262045827092) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 43433863667727) (lf 981870486714081308) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978075) (lf 8781289765007005958152) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 127550597431332) (lf 1056893) (lf 1056893))) (node (node (lf 972878685320454280) (lf 1116987276527599660) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341879) (lf 9371864818334892130348) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 76973061865484) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 1071965570348187718) (lf 3162407) (lf 3162407))) (node (node (lf 160532187643941) (lf 1116994973108994106) (lf 160532187643941) (lf 160532187643941)) (node (lf 117661570228418) (lf 9298276025712291807322) (lf 117661570228418) (lf 117661570228418)) (node (lf 132507191877809) (lf 107761669537806) (lf 132507191877809) (lf 132507191877809)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 981874338628845584) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 6346391613663047041048) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158341) (lf 130849265991713) (lf 64327135158341) (lf 64327135158341)) (node (lf 13946306041455445884986) (lf 9002893898167406329882) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 82209907429036952849072136) (lf 878304192522305566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1531963) (lf 7600896314765679738910) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 945830694041714696) (lf 6241820749) (lf 6241820749)) (node (lf 3318163) (lf 1071964470836232230) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 981880387217866798) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 9298086850338686091310) (lf 516145) (lf 516145)) (node (lf 1117024664621449384) (lf 1071933684510408716) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3195187) (lf 135255500439656) (lf 3195187) (lf 3195187))) (node (node (lf 57727649128457) (lf 1080977171206242382) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638143113) (lf 141296371859464) (lf 15638143113) (lf 15638143113)) (node (lf 66528305913909) (lf 9002956941965119864846) (lf 66528305913909) (lf 66528305913909)) (lf 3342703))) (node (node (node (lf 1812062219) (lf 810737553325326360) (lf 1812062219) (lf 1812062219)) (node (lf 20535787572) (lf 6715326497336932417564) (lf 20535787572) (lf 20535787572)) (node (lf 65426781003847) (lf 14093918290) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 9076870025646728658970) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269907) (lf 810740296400142376) (lf 1269907) (lf 1269907)) (node (lf 1126004373065261210) (lf 7822230227550390878248) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 8560181037701221892104) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 130849266565158) (lf 3408145) (lf 3408145))) (node (node (lf 85835946946058649289785356) (lf 981883685752750132) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1515697) (lf 9371909859828724056118) (lf 1515697) (lf 1515697)) (node (lf 68727060930605) (lf 9003056020057410568204) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 9003083092232709718120) (lf 3227973) (lf 3227973))) (node (node (lf 3959808011) (lf 1135024764781297750) (lf 3959808011) (lf 3959808011)) (node (lf 13960323212) (lf 1157552657113350158) (lf 13960323212) (lf 13960323212)) (node (lf 9298276040563618513108) (lf 1098962979258581012) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3424633))) (node (node (node (lf 86321394720901) (lf 711654507528044572) (lf 86321394720901) (lf 86321394720901)) (node (lf 16376103093) (lf 6862972507520915324956) (lf 16376103093) (lf 16376103093)) (node (lf 5973401625) (lf 1126027460996972648) (lf 5973401625) (lf 5973401625)) (node (lf 69827243729007) (lf 108858899480612) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 14429708435) (lf 1144006675268616232) (lf 14429708435) (lf 14429708435)) (node (lf 12685107357) (lf 6715425585324827770924) (lf 12685107357) (lf 12685107357)) (node (lf 2105553) (lf 9003083039456151584776) (lf 2105553) (lf 2105553)) (node (lf 3391773) (lf 137452107808836) (lf 3391773) (lf 3391773))) (node (node (lf 10671579279) (lf 981891933365026870) (lf 10671579279) (lf 10671579279)) (node (lf 178125984538690) (lf 8855365009061525962828) (lf 178125984538690) (lf 178125984538690)) (node (lf 140203773485263) (lf 84671925010446) (lf 140203773485263) (lf 140203773485263)) (lf 3277139)) (node (node (lf 103365905588364) (lf 1144052856904466556) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436465229) (lf 10805411860) (lf 5436465229) (lf 5436465229)) (node (lf 1144050661371822294) (lf 13153894420) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 756683906732064784) (lf 1335429) (lf 1335429)) (node (lf 1071961176731410574) (lf 6641602564839673528336) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846519874) (lf 127550328438817) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 136905641107641) (lf 134148204101652) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 87420906365067) (lf 1134996726765027356) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120639529) (lf 9371927859933582409756) (lf 8120639529) (lf 8120639529)) (node (lf 104576584825608357357961242) (lf 9126969352) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 1126027458379579428) (lf 2105597) (lf 2105597))) (node (node (lf 50029725442059) (lf 1144008874291871788) (lf 50029725442059) (lf 50029725442059)) (node (lf 12819325111) (lf 9150666019036560490540) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 693631310845132812) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 9076897071433748742214) (lf 3309863) (lf 3309863))) (node (node (lf 1324087980348211239) (lf 954875282128011340) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13356277897) (lf 9372063014101892137072) (lf 13356277897) (lf 13356277897)) (node (lf 1153054011731607728) (lf 9224254820455253835790) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3195235))) (node (node (node (lf 9731907717) (lf 1134986279256612880) (lf 9731907717) (lf 9731907717)) (node (lf 11879702673) (lf 8043492068447412797464) (lf 11879702673) (lf 11879702673)) (node (lf 64327135043605) (lf 945863684692525124) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204713140443) (lf 8560181047596826542106) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 114908697059469) (lf 963859941058854942) (lf 114908697059469) (lf 114908697059469)) (node (lf 67624059232283) (lf 8855274911780210950174) (lf 67624059232283) (lf 67624059232283)) (node (lf 6241755165) (lf 1107960283042971656) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 14093533222) (lf 3449251) (lf 3449251))) (node (node (lf 102815008776331) (lf 1116988373153112110) (lf 102815008776331) (lf 102815008776331)) (node (lf 499745) (lf 9372080992216517935150) (lf 499745) (lf 499745)) (node (lf 893035) (lf 9224254819355742208012) (lf 893035) (lf 893035)) (node (lf 3326259) (lf 16509747308) (lf 3326259) (lf 3326259))) (node (node (lf 101166882300040) (lf 981901277938794580) (lf 101166882300040) (lf 101166882300040)) (node (lf 1044953874094915720) (lf 76968230133772) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1675407238955171892) (lf 9076842997451894620174) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3457393))) (node (node (node (lf 10403029131) (lf 918823944382414872) (lf 10403029131) (lf 10403029131)) (node (lf 4094074917) (lf 7822131141761518780444) (lf 4094074917) (lf 4094074917)) (node (lf 14564384979) (lf 17248927854) (lf 14564384979) (lf 14564384979)) (node (lf 68727732084797) (lf 127550328455204) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 46731190542357) (lf 918826688061136936) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094124085) (lf 9371783751342576058408) (lf 4094124085) (lf 4094124085)) (node (lf 778273) (lf 127552476479496) (lf 778273) (lf 778273)) (node (lf 3522833) (lf 1108016358136594470) (lf 3522833) (lf 3522833))) (node (node (lf 103914386186381) (lf 1116991674574110772) (lf 103914386186381) (lf 103914386186381)) (node (lf 2105521) (lf 8043708259921224646714) (lf 2105521) (lf 2105521)) (node (lf 13429734148749316948012) (lf 1125976880844734476) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162439) (lf 9224480049914646020200) (lf 3162439) (lf 3162439))) (node (node (lf 1342130966965370924) (lf 1135026963804553306) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12322920488879407095878) (lf 1157555955648282638) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9298262528114529304756) (lf 294932) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 774704902311346204) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309031) (lf 9371765730346996776988) (lf 4228309031) (lf 4228309031)) (node (lf 14564384981) (lf 1126030759531855982) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 1126008766681628708) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 117659959230610) (lf 819749701120606252) (lf 117659959230610) (lf 117659959230610)) (node (lf 16980091061) (lf 7822230229749414133804) (lf 16980091061) (lf 16980091061)) (node (lf 23757406274) (lf 9224470989938833129480) (lf 23757406274) (lf 23757406274)) (node (lf 3359007) (lf 1126007667170312260) (lf 3359007) (lf 3359007))) (node (node (lf 1318945) (lf 1144014371850010678) (lf 1318945) (lf 1318945)) (node (lf 15369609413) (lf 9372026965513663807564) (lf 15369609413) (lf 15369609413)) (node (lf 1144046262788374702) (lf 9529753614) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3424597)) (node (node (lf 12617883788) (lf 6420151563962208682000) (lf 12617883788) (lf 12617883788)) (node (lf 5436448785) (lf 141303753916436) (lf 5436448785) (lf 5436448785)) (node (lf 1144050111280234678) (lf 1126008766681628692) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 810727102260609040) (lf 1335443) (lf 1335443)) (node (lf 3288719405) (lf 9372026932528314974224) (lf 3288719405) (lf 3288719405)) (node (lf 120410953375891) (lf 135247849357345) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445854497302006923448) (lf 891797393312612378) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 783713206245908618) (lf 774708756708950046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639129) (lf 6641602572536254922782) (lf 12416639129) (lf 12416639129)) (node (lf 14698561690) (lf 1107960283042840584) (lf 14698561690) (lf 14698561690)) (node (lf 3187075) (lf 137447141638180) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707979) (lf 837765199141748782) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819292335) (lf 9372080991117006307372) (lf 12819292335) (lf 12819292335)) (node (lf 197920146923560) (lf 891789696731217932) (lf 197920146923560) (lf 197920146923560)) (node (lf 3195179) (lf 14093746258) (lf 3195179) (lf 3195179))) (node (node (lf 1384489) (lf 1080976071694614604) (lf 1384489) (lf 1384489)) (node (lf 14564253833) (lf 141302814277665) (lf 14564253833) (lf 14564253833)) (node (lf 16846332147) (lf 115458251046926) (lf 16846332147) (lf 16846332147)) (lf 3342691))) (node (node (node (lf 10268844169) (lf 734173610880778264) (lf 10268844169) (lf 10268844169)) (node (lf 16174686381) (lf 9371765728147973521432) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 17248600134) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204578791643) (lf 130852219371546) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 97316510998665) (lf 1116979577060089886) (lf 97316510998665) (lf 97316510998665)) (node (lf 1007675) (lf 8855419026968287068190) (lf 1007675) (lf 1007675)) (node (lf 8523604059) (lf 1071931485487153160) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 16375513126) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 819754099167117364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 9371864822732938641460) (lf 1564857) (lf 1564857)) (node (lf 16846282987) (lf 127552744914956) (lf 16846282987) (lf 16846282987)) (node (lf 3375425) (lf 137454926381166) (lf 3375425) (lf 3375425))) (node (node (lf 1044936280432255112) (lf 1117009263874179139) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59928820162629) (lf 76973061971980) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028053) (lf 9003083042754686468110) (lf 139104933028053) (lf 139104933028053)) (lf 3178869))) (node (node (node (lf 42333143965709) (lf 963859940656201752) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171301) (lf 9297870667660967264284) (lf 7852171301) (lf 7852171301)) (node (lf 135804116164807) (lf 17249026170) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 135247849373732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1243039680132513813) (lf 981877088682983464) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 4094074925) (lf 9150666016837537234984) (lf 4094074925) (lf 4094074925)) (node (lf 729169) (lf 135249057988616) (lf 729169) (lf 729169)) (node (lf 3408153) (lf 8781541999571487998020) (lf 3408153) (lf 3408153))) (node (node (lf 103364831715468) (lf 1144013272338382900) (lf 103364831715468) (lf 103364831715468)) (node (lf 565315) (lf 9150566947541339553850) (lf 565315) (lf 565315)) (node (lf 69826572574767) (lf 9224470992137856385036) (lf 69826572574767) (lf 69826572574767)) (node (lf 3342663) (lf 9224471046013926146158) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 1135039055815114819) (lf 1417261) (lf 1417261)) (node (lf 131405666967695) (lf 1157562552718147598) (lf 131405666967695) (lf 131405666967695)) (node (lf 69827109511223) (lf 130849265975316) (lf 69827109511223) (lf 69827109511223)) (lf 3277179))) (node (node (node (lf 7527046286980976582794) (lf 837759151358033948) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16577405111) (lf 7896044218846057807900) (lf 16577405111) (lf 16577405111)) (node (lf 1777877) (lf 630578721870413832) (lf 1777877) (lf 1777877)) (node (lf 140204578824383) (lf 15972810788) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 48929945329673) (lf 927836092177694764) (lf 48929945329673) (lf 48929945329673)) (node (lf 9298010295745849426076) (lf 9150395803058917769260) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876131) (lf 7231763265011608305676) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 127556637229126) (lf 3490079) (lf 3490079))) (node (node (lf 270353) (lf 927843788759089210) (lf 270353) (lf 270353)) (node (lf 117111747289221) (lf 9298239993616737894484) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856946281) (lf 1098956382188896270) (lf 62129856946281) (lf 62129856946281)) (lf 3359067)) (node (node (lf 3288719375) (lf 7822122127965194256400) (lf 3288719375) (lf 3288719375)) (node (lf 16174948559) (lf 10335035418) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393785) (lf 15972810772) (lf 66528440393785) (lf 66528440393785)) (lf 113260637044803)))) (node (node (node (node (lf 13221568645) (lf 927831143100301328) (lf 13221568645) (lf 13221568645)) (node (lf 3288703017) (lf 6420169582758764707864) (lf 3288703017) (lf 3288703017)) (node (lf 8929188018558074372242) (lf 2105382) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827377979483) (lf 10335076378) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 927837191354310794) (lf 810737553727979550) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16711622837) (lf 6862999530218191224862) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 9224065665972369047560) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 1126034055449444388) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769739) (lf 927848737299611694) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325167) (lf 9297996778346138517550) (lf 17114325167) (lf 17114325167)) (node (lf 16712081641) (lf 1071933684510392332) (lf 16712081641) (lf 16712081641)) (node (lf 3326251) (lf 137453047332946) (lf 3326251) (lf 3326251))) (node (node (lf 57727112241189) (lf 1135019264605519939) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638143173) (lf 74769341095944) (lf 15638143173) (lf 15638143173)) (node (lf 16846315731) (lf 134149948997646) (lf 16846315731) (lf 16846315731)) (lf 3178861))) (node (node (node (lf 1138699) (lf 774702703288090648) (lf 1138699) (lf 1138699)) (node (lf 8855234388183685070992) (lf 6198817663272125448220) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154915848402) (lf 141300532609094) (lf 134154915848402) (lf 134154915848402)) (node (lf 9372081034555501134042) (lf 8560235090792355086362) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 6493974569610265067656) (lf 774711499381112872) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138001528610971) (lf 9372026940224896368670) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376054815) (lf 8781532959386884407304) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 127550597431334) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 927840484519862324) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548473) (lf 8043618185729653817398) (lf 1548473) (lf 1548473)) (node (lf 68726792478797) (lf 135249326424076) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506497) (lf 8781695129655400267858) (lf 3506497) (lf 3506497))) (node (node (lf 7181033517) (lf 981902377450422358) (lf 7181033517) (lf 7181033517)) (node (lf 100344827939109294114897932) (lf 78073982926862) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664461525) (lf 945840589646282772) (lf 139104664461525) (lf 139104664461525)) (lf 3162487))) (node (node (node (lf 86321394720907) (lf 1134996726496591896) (lf 86321394720907) (lf 86321394720907)) (node (lf 12617973941) (lf 6641602571436743295004) (lf 12617973941) (lf 12617973941)) (node (lf 1108004270019068102) (lf 1157560358258262098) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153060609606975676) (lf 1098986069003108388) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12282224793) (lf 1116985077504344104) (lf 12282224793) (lf 12282224793)) (node (lf 8389107757) (lf 6641611587432091074604) (lf 8389107757) (lf 8389107757)) (node (lf 106390194915959185433296928) (lf 8781695088973470040072) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522841) (lf 13154222148) (lf 3522841) (lf 3522841))) (node (node (lf 52231030431771) (lf 954863187500105782) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 9372026955618059157562) (lf 1630403) (lf 1630403)) (node (lf 140203907735787) (lf 1071934784021889038) (lf 140203907735787) (lf 140203907735787)) (lf 3359055)) (node (node (lf 7315234853) (lf 1135043453861691459) (lf 7315234853) (lf 7315234853)) (node (lf 130855844044942) (lf 2105364) (lf 130855844044942) (lf 130855844044942)) (node (lf 140204444672215) (lf 115454224154644) (lf 140204444672215) (lf 140204444672215)) (lf 3441021))) (node (node (node (lf 17043571204107) (lf 927831143905607708) (lf 17043571204107) (lf 17043571204107)) (node (lf 3825655861) (lf 9297996768450533867548) (lf 3825655861) (lf 3825655861)) (node (lf 1777817) (lf 7231763262812585050120) (lf 1777817) (lf 1777817)) (node (lf 1153061709118554302) (lf 1044950569250865188) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 84628054252200188107194376) (lf 981879287706239020) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 7600896322462261133356) (lf 4228341791) (lf 4228341791)) (node (lf 1990851) (lf 9076437672385918910476) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 135253218738246) (lf 3227941) (lf 3227941))) (node (node (lf 1319057) (lf 981886979388497978) (lf 1319057) (lf 1319057)) (node (lf 179225630400578) (lf 9372026971011221946454) (lf 179225630400578) (lf 179225630400578)) (node (lf 111225898279995991730552880) (lf 78072573640718) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3375457)) (node (node (lf 7449468943) (lf 6346391609265000529936) (lf 7449468943) (lf 7449468943)) (node (lf 14027432081) (lf 1157552657918656538) (lf 14027432081) (lf 14027432081)) (node (lf 113643749955257345633878072) (lf 115455969345556) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 734170311808974864))))) (node (node (node (node (node (lf 17314627594) (lf 734173610343907344) (lf 17314627594) (lf 17314627594)) (node (lf 104465417232526) (lf 7895918111459421437968) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 1318948) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775456441) (lf 1099005860212703252) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9961448981879765196810) (lf 1080953531236483100) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 3825639449) (lf 8855419025868775440412) (lf 3825639449) (lf 3825639449)) (node (lf 52232909905947) (lf 9224011622776840503304) (lf 52232909905947) (lf 52232909905947)) (node (lf 1056889) (lf 1071984262045827108) (lf 1056889) (lf 1056889))) (node (node (lf 1269787) (lf 1116987273641484332) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 8855364991469339918380) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1071933684510261260) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 1126008766681940038) (lf 3211559) (lf 3211559))) (node (node (lf 160532187676709) (lf 1135009371618508858) (lf 160532187676709) (lf 160532187676709)) (node (lf 14027382981) (lf 9372063002007264231514) (lf 14027382981) (lf 14027382981)) (node (lf 132506789224625) (lf 8560172033800502018062) (lf 132506789224625) (lf 132506789224625)) (lf 3514795))) (node (node (node (lf 145138219352073) (lf 1080953530431176720) (lf 145138219352073) (lf 145138219352073)) (node (lf 7583703057) (lf 6420178589958019465240) (lf 7583703057) (lf 7583703057)) (node (lf 46734814781461) (lf 141303753916454) (lf 46734814781461) (lf 46734814781461)) (node (lf 13946297033705294348346) (lf 9224254827052323602458) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 82209907429036952849055752) (lf 918823944785068062) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 499771) (lf 7822257243650597011486) (lf 499771) (lf 499771)) (node (lf 8389369941) (lf 1044909887320260616) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 1098986069003108390) (lf 3326211) (lf 3326211))) (node (node (lf 102814874558603) (lf 1080959579020197934) (lf 102814874558603) (lf 102814874558603)) (node (lf 516129) (lf 9371873826633658515502) (lf 516129) (lf 516129)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 137454523727976) (lf 3227955) (lf 3227955))) (node (node (lf 89464347826477860678565896) (lf 1117005968225271886) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044953874766020804) (lf 1125988426656464904) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 68727329169461) (lf 1044913186124136462) (lf 68727329169461) (lf 68727329169461)) (lf 3375473))) (node (node (node (lf 122891) (lf 819744752580083736) (lf 122891) (lf 122891)) (node (lf 20535787574) (lf 6862900449926877265948) (lf 20535787574) (lf 20535787574)) (node (lf 12618104422856315822162) (lf 17248698450) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372076526007534436538) (lf 108856349081636) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1728659) (lf 819747502097350696) (lf 1728659) (lf 1728659)) (node (lf 137451571470490) (lf 9371765736944066543656) (lf 137451571470490) (lf 137451571470490)) (node (lf 778329) (lf 9002902895471056437256) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 135247849947174) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736280084) (lf 981891933230809140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515681) (lf 9372026953419035902006) (lf 1515681) (lf 1515681)) (node (lf 62129722466349) (lf 1071933684510982156) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 9076870068527682142312) (lf 3260741) (lf 3260741))) (node (node (lf 7181033483) (lf 1144031964036055126) (lf 7181033483) (lf 7181033483)) (node (lf 114362968211596) (lf 88520216379406) (lf 114362968211596) (lf 114362968211596)) (node (lf 9298276040563618513076) (lf 2550431764) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 878288799225069596) (lf 95118293082253) (lf 95118293082253)) (node (lf 134153036562613) (lf 6862999529118679597084) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901717) (lf 141303619682412) (lf 8120901717) (lf 8120901717)) (node (lf 69827243663423) (lf 1071965570347876388) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 14429905055) (lf 783720904101576748) (lf 14429905055) (lf 14429905055)) (node (lf 16980091067) (lf 6862999537914772619308) (lf 16980091067) (lf 16980091067)) (node (lf 1712289) (lf 9076870015751124008968) (lf 1712289) (lf 1712289)) (node (lf 3440925) (lf 945863681135755332) (lf 3440925) (lf 3440925))) (node (node (lf 12819095707) (lf 1080963977066709046) (lf 12819095707) (lf 12819095707)) (node (lf 178126521409602) (lf 9298086866831360507980) (lf 178126521409602) (lf 178126521409602)) (node (lf 140203773485231) (lf 9224065669270903930894) (lf 140203773485231) (lf 140203773485231)) (lf 3293523)) (node (node (lf 12617908397) (lf 5756068777307456864272) (lf 12617908397) (lf 12617908397)) (node (lf 7583965263) (lf 17247862804) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822262) (lf 13288128532) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 774708755769425936) (lf 1204363) (lf 1204363)) (node (lf 1071961176731410574) (lf 9371720687753653223440) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 120410953392339) (lf 141302814277668) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854497302812360920) (lf 1099009158747635732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 96217938927759) (lf 1134992876326379548) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639513) (lf 9372026939125384740892) (lf 8120639513) (lf 8120639513)) (node (lf 12765696389844770185242) (lf 1044909887320129544) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105593) (lf 130849266565156) (lf 2105593) (lf 2105593))) (node (node (lf 50031738724379) (lf 810743601377476654) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325103) (lf 9298239971626505338924) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642281) (lf 693631315676971020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326247) (lf 9224471024023693590598) (lf 3326247) (lf 3326247))) (node (node (lf 161631296618535) (lf 954875284275494988) (lf 161631296618535) (lf 161631296618535)) (node (lf 15638077639) (lf 9372081028500401651824) (lf 15638077639) (lf 15638077639)) (node (lf 9445818464106941382832) (lf 108861181181966) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3228003))) (node (node (node (lf 92919001325701) (lf 1144003925214478352) (lf 92919001325701) (lf 92919001325701)) (node (lf 16174686383) (lf 6641584554839210524696) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 141300398391364) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204713140411) (lf 115459056353306) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 97316511015049) (lf 981874339568369694) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228341787) (lf 9150422816960100646942) (lf 4228341787) (lf 4228341787)) (node (lf 8389369885) (lf 1125974681820889096) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 15570108454) (lf 3482023) (lf 3482023))) (node (node (lf 120407194820747) (lf 1135002774548742190) (lf 120407194820747) (lf 120407194820747)) (node (lf 401441) (lf 9371765743541136310324) (lf 401441) (lf 401441)) (node (lf 8255299691) (lf 108861046964236) (lf 8255299691) (lf 8255299691)) (node (lf 3391797) (lf 16778215532) (lf 3391797) (lf 3391797))) (node (node (lf 127555698294953) (lf 981901280086278228) (lf 127555698294953) (lf 127555698294953)) (node (lf 1044953874766020744) (lf 141296639705100) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 139104664576213) (lf 9224416950041839468558) (lf 139104664576213) (lf 139104664576213)) (lf 3482023))) (node (node (node (lf 10403045515) (lf 927831143637172248) (lf 10403045515) (lf 10403045515)) (node (lf 4094074901) (lf 7895918118056491204636) (lf 4094074901) (lf 4094074901)) (node (lf 135804250415303) (lf 16375881844) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 7248068644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 46732801155093) (lf 927833893154439208) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094124077) (lf 8855392010868080934952) (lf 4094124077) (lf 4094124077)) (node (lf 761945) (lf 9127690248) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 1126030756914511910) (lf 3277077) (lf 3277077))) (node (node (lf 87971467575436) (lf 1116991671687995444) (lf 87971467575436) (lf 87971467575436)) (node (lf 2105505) (lf 8043735281518988918842) (lf 2105505) (lf 2105505)) (node (lf 1957999) (lf 9003083041655174840332) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 1126034055449444460) (lf 3211591) (lf 3211591))) (node (node (lf 1342130966160048138) (lf 1117024659922944112) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 12322920488879407095822) (lf 1098966829294845966) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9298276040562678857908) (lf 115454224138260) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3187075))) (node (node (node (lf 6346382602072256233604) (lf 783715955829489692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7986470967) (lf 7527109337371195686940) (lf 7986470967) (lf 7986470967)) (node (lf 1777879) (lf 1157562559697469558) (lf 1777879) (lf 1777879)) (node (lf 115457138711704186097745982) (lf 14093533220) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 117659959279768) (lf 837764099630121004) (lf 117659959279768) (lf 117659959279768)) (node (lf 12684992669) (lf 7896017206044386557996) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 9224479997138087886856) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 9076870048736472842308) (lf 3408159) (lf 3408159))) (node (node (lf 270367) (lf 1144014369366499382) (lf 270367) (lf 270367)) (node (lf 13758931077) (lf 9372081008709192351820) (lf 13758931077) (lf 13758931077)) (node (lf 1080995317913600174) (lf 1044913185855143950) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3359063)) (node (node (lf 103365905588364) (lf 6862873421732043227152) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965201) (lf 141304022384660) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 14093533204) (lf 2039929) (lf 2039929)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 819744752043212816) (lf 1597587) (lf 1597587)) (node (lf 3288719401) (lf 9372080975723843518480) (lf 3288719401) (lf 3288719401)) (node (lf 133605361344659) (lf 137447141048353) (lf 133605361344659) (lf 133605361344659)) (node (lf 9445854496202495295672) (lf 10335059994) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 927828394321764490) (lf 878296495940796446) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622839) (lf 6862963501421172195358) (lf 16711622839) (lf 16711622839)) (node (lf 137453652033690) (lf 1125974681820758024) (lf 137453652033690) (lf 137453652033690)) (node (lf 3195139) (lf 1099009158747635748) (lf 3195139) (lf 3195139))) (node (node (lf 10404224882845128286218) (lf 837765192699297838) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12819292319) (lf 7600878309163263246382) (lf 12819292319) (lf 12819292319)) (node (lf 16175145189) (lf 9395535884) (lf 16175145189) (lf 16175145189)) (node (lf 3244331) (lf 130855977467986) (lf 3244331) (lf 3244331))) (node (node (lf 26940786663461) (lf 1117004868713644108) (lf 26940786663461) (lf 26940786663461)) (node (lf 15637995657) (lf 137449759055994) (lf 15637995657) (lf 15637995657)) (node (lf 16443662547) (lf 127552879132686) (lf 16443662547) (lf 16443662547)) (lf 3178857))) (node (node (node (lf 11342585993) (lf 878288798956634136) (lf 11342585993) (lf 11342585993)) (node (lf 11879653521) (lf 8043618169236979400728) (lf 11879653521) (lf 11879653521)) (node (lf 134704470319301) (lf 945864784204152902) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578791611) (lf 134150754304026) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 114908697043081) (lf 1134996726899245086) (lf 114908697043081) (lf 114908697043081)) (node (lf 8254873627) (lf 9150566932148176764958) (lf 8254873627) (lf 8254873627)) (node (lf 6376087583) (lf 1098953083654029320) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 16509747238) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263826) (lf 837768497676632116) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564849) (lf 9298239976024551850036) (lf 1564849) (lf 1564849)) (node (lf 16779165931) (lf 9396125708) (lf 16779165931) (lf 16779165931)) (node (lf 3408193) (lf 135256305746036) (lf 3408193) (lf 3408193))) (node (node (lf 1044936280432255112) (lf 1135023665269669972) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 59929625468997) (lf 141296640294924) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028021) (lf 9076870019049658892302) (lf 139104933028021) (lf 139104933028021)) (lf 3277173))) (node (node (node (lf 42334217707533) (lf 981874339165716504) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852171285) (lf 9371657643955939688476) (lf 7852171285) (lf 7852171285)) (node (lf 14430134471) (lf 1044950573076250706) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792886373586534460) (lf 891820483057057828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10671562899) (lf 981891932425502760) (lf 10671562899) (lf 10671562899)) (node (lf 4094074909) (lf 9298239969427482083368) (lf 4094074909) (lf 4094074909)) (node (lf 1056857) (lf 137448081276936) (lf 1056857) (lf 1056857)) (node (lf 3424537) (lf 9224263857341322543172) (lf 3424537) (lf 3424537))) (node (node (lf 1302559) (lf 837769597188259894) (lf 1302559) (lf 1302559)) (node (lf 581699) (lf 9298140900131284402234) (lf 581699) (lf 581699)) (node (lf 62129856700463) (lf 891790796242714638) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375437) (lf 9224480053213180903534) (lf 3375437) (lf 3375437))) (node (node (lf 3288702989) (lf 1144046257687216240) (lf 3288702989) (lf 3288702989)) (node (lf 131405532684431) (lf 17247272980) (lf 131405532684431) (lf 131405532684431)) (node (lf 66528440148023) (lf 134148203511828) (lf 66528440148023) (lf 66528440148023)) (lf 3375485))) (node (node (node (lf 7527046286980775231620) (lf 837755297094647836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16577454263) (lf 8043618171436002656284) (lf 16577454263) (lf 16577454263)) (node (lf 16711885013) (lf 9224002615577585745928) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388927) (lf 16375513124) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10330428900450345582600) (lf 954857689941966892) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 78074720927756) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 13288439878) (lf 3522847) (lf 3522847))) (node (node (lf 1319071) (lf 954865386523361338) (lf 1319071) (lf 1319071)) (node (lf 8412670172895966150788) (lf 9372026969911710318676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722695729) (lf 882783596853903374) (lf 62129722695729) (lf 62129722695729)) (lf 3391835)) (node (node (lf 4228243495) (lf 8043483056850111528976) (lf 4228243495) (lf 4228243495)) (node (lf 14027448465) (lf 10805788698) (lf 14027448465) (lf 14027448465)) (node (lf 66528306077753) (lf 16375513108) (lf 66528306077753) (lf 66528306077753)) (lf 131952334995523)))) (node (node (node (node (lf 13221601413) (lf 954852740864573456) (lf 13221601413) (lf 13221601413)) (node (lf 3288702993) (lf 6862891440528599253016) (lf 3288702993) (lf 3288702993)) (node (lf 8929206032956583854226) (lf 115459526115366) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827377979451) (lf 1125984577425555482) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 9346855575561) (lf 819744752982736926) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416524441) (lf 6863008537417445982238) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 74769341120520) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 1126035154961088548) (lf 3260675) (lf 3260675))) (node (node (lf 102815008792731) (lf 954858789453594670) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 9371783754641110941742) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803241) (lf 1098955282677268492) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457327) (lf 15570141288) (lf 3457327) (lf 3457327))) (node (node (lf 57727112241161) (lf 1144026466477916236) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564237449) (lf 17248092168) (lf 14564237449) (lf 14564237449)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157)) (lf 3244397))) (node (node (node (lf 1006739467) (lf 878296495538143256) (lf 1006739467) (lf 1006739467)) (node (lf 3959873589) (lf 6346391615862070296604) (lf 3959873589) (lf 3959873589)) (node (lf 134154714497220) (lf 1126008769299300422) (lf 134154714497220) (lf 134154714497220)) (node (lf 9372081034555501134010) (lf 945840591391571994) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7674638256168252850316) (lf 783718705078321192) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 9372080983420424912926) (lf 104466222637210) (lf 104466222637210)) (node (lf 8523604047) (lf 9076680864566774104072) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 1071984262045827110) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9371864823832450269238) (lf 1548465) (lf 1548465)) (node (lf 68726792478765) (lf 137448349712396) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522881) (lf 1098993765584830546) (lf 3522881) (lf 3522881))) (node (node (lf 3959791627) (lf 981902379597906006) (lf 3959791627) (lf 3959791627)) (node (lf 114912724033677) (lf 141296773939214) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664461493) (lf 1044919782924828692) (lf 139104664461493) (lf 139104664461493)) (lf 3252619))) (node (node (node (lf 95117487743115) (lf 1134990677303123992) (lf 95117487743115) (lf 95117487743115)) (node (lf 134153036562613) (lf 6862963500321660567580) (lf 134153036562613) (lf 134153036562613)) (node (lf 1777753) (lf 141302814310504) (lf 1777753) (lf 1777753)) (node (lf 140754468946108) (lf 13288128548) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14429708441) (lf 1116985074618228776) (lf 14429708441) (lf 14429708441)) (node (lf 8389107741) (lf 7600842279266732589100) (lf 8389107741) (lf 8389107741)) (node (lf 1777873) (lf 9076842994153359736840) (lf 1777873) (lf 1777873)) (node (lf 3195163) (lf 130855037943876) (lf 3195163) (lf 3195163))) (node (node (lf 10551960982613844549658) (lf 963870386754863158) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1728707) (lf 9298276008120105762874) (lf 1728707) (lf 1728707)) (node (lf 140203907735759) (lf 1098956382188765198) (lf 140203907735759) (lf 140203907735759)) (lf 3457359)) (node (node (lf 7315234829) (lf 1144050655733727352) (lf 7315234829) (lf 7315234829)) (node (lf 1071971074416623758) (lf 115459526115348) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 140204444672183) (lf 127550328455188) (lf 140204444672183) (lf 140204444672183)) (lf 3473789))) (node (node (node (lf 25840603766799) (lf 954852741669879836) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 9371783744745506291740) (lf 3825655849) (lf 3825655849)) (node (lf 16711884953) (lf 7305550239107557474312) (lf 16711884953) (lf 16711884953)) (node (lf 1153061708850118846) (lf 115455969345572) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12416393353) (lf 981891932693938220) (lf 12416393353) (lf 12416393353)) (node (lf 8523341883) (lf 8043618180232095678508) (lf 8523341883) (lf 8523341883)) (node (lf 1990819) (lf 9224011624975863758860) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 137452242026566) (lf 3260709) (lf 3260709))) (node (node (lf 29140078370853) (lf 981891933633462330) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167271490) (lf 9372081014206750490710) (lf 179226167271490) (lf 179226167271490)) (node (lf 111225898279994892218925104) (lf 1071934784022036494) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3408225)) (node (node (lf 61026049777679) (lf 6420178585559972954128) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974481) (lf 1157555956453589018) (lf 1974481) (lf 1974481)) (node (lf 136905775554793) (lf 1071972167417741332) (lf 136905775554793) (lf 136905775554793)) (lf 684626312694005776))))) (node (node (node (node (node (lf 1138821) (lf 878288798419763216) (lf 1138821) (lf 1138821)) (node (lf 130854635831471) (lf 8043492064049366286352) (lf 130854635831471) (lf 130854635831471)) (node (lf 1522263958689046594) (lf 2105380) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775325369) (lf 1126027458379579412) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9961593105863934074890) (lf 1116982328255512604) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 8120639541) (lf 9150566931048665137180) (lf 8120639541) (lf 8120639541)) (node (lf 67626341195803) (lf 74769206771720) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056881) (lf 1099005860212703268) (lf 1056881) (lf 1056881))) (node (node (lf 32437673631771) (lf 1135001675037114412) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341871) (lf 9298086849239174463532) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 1098955282677137420) (lf 16443547845) (lf 16443547845)) (node (lf 3227943) (lf 9003083073541012045894) (lf 3227943) (lf 3227943))) (node (node (lf 1315079681447624741) (lf 1144016570873266234) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14564253893) (lf 9372081016405773746266) (lf 14564253893) (lf 14564253893)) (node (lf 1153054011731804368) (lf 8781532962685419290638) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539297))) (node (node (node (lf 145138219417609) (lf 1116982327450206224) (lf 145138219417609) (lf 145138219417609)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158293) (lf 137449758998566) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204713140467) (lf 108861986488346) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 79724190736521) (lf 927831144039825438) (lf 79724190736521) (lf 79724190736521)) (node (lf 8254890043) (lf 7896044219945569435678) (lf 8254890043) (lf 8254890043)) (node (lf 6241820701) (lf 1071931485487136776) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 13288128550) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603019) (lf 1080959575597277230) (lf 120407060603019) (lf 120407060603019)) (node (lf 1056831) (lf 9298239972726016966702) (lf 1056831) (lf 1056831)) (node (lf 7449976939) (lf 882782500026875916) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 15972810860) (lf 3277107) (lf 3277107))) (node (node (lf 128104984289417) (lf 1144027565989544014) (lf 128104984289417) (lf 128104984289417)) (node (lf 972891882010476680) (lf 76974471151628) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1675407239156768852) (lf 8781695092272004923406) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3408241))) (node (node (node (lf 221195) (lf 837759151089598488) (lf 221195) (lf 221195)) (node (lf 1482805) (lf 7526983236581629083676) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 17248878696) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 311332) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 837761900606865448) (lf 14161240211) (lf 14161240211)) (node (lf 137451705688218) (lf 8043618178033072422952) (lf 137451705688218) (lf 137451705688218)) (node (lf 778321) (lf 9224263824355973709832) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 137447141638182) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280076) (lf 1080962877555081268) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 68726792233005) (lf 1098955282677858316) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 9224444021117626990696) (lf 3293509) (lf 3293509))) (node (node (lf 7181131787) (lf 1080983768276009050) (lf 7181131787) (lf 7181131787)) (node (lf 1695823) (lf 1071934784021995534) (lf 1695823) (lf 1695823)) (node (lf 9298276040563618382004) (lf 107756703219732) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 756694358065217564) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 9371756723147742019612) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 141303753916524) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227967) (lf 1098987168514752548) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 100066162573458) (lf 810742501865848876) (lf 100066162573458) (lf 100066162573458)) (node (lf 12685058221) (lf 7527082324569524437036) (lf 12685058221) (lf 12685058221)) (node (lf 140751985574048) (lf 9224443968341068857352) (lf 140751985574048) (lf 140751985574048)) (node (lf 3473693) (lf 8781695121958818873412) (lf 3473693) (lf 3473693))) (node (node (lf 12819095695) (lf 1116992774085738550) (lf 12819095695) (lf 12819095695)) (node (lf 1459212463857246274) (lf 9298113888429124780108) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 140203773255855) (lf 78067876003854) (lf 140203773255855) (lf 140203773255855)) (lf 3342675)) (node (node (lf 11812577420) (lf 5829855753602429288464) (lf 11812577420) (lf 11812577420)) (node (lf 5436465169) (lf 130852689133588) (lf 5436465169) (lf 5436465169)) (node (lf 1117028513516011702) (lf 1071965570347876372) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 783715955024183312) (lf 1335435) (lf 1335435)) (node (lf 130854635823246) (lf 9371765723749927010320) (lf 130854635823246) (lf 130854635823246)) (node (lf 118211795902611) (lf 7248052257) (lf 118211795902611) (lf 118211795902611)) (node (lf 9445854497302812360888) (lf 1108019656671526932) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 113810124972175) (lf 1144003926019784732) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639157) (lf 9372080982320913285148) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 1071931485487005704) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 134148204101668) (lf 2105585) (lf 2105585))) (node (node (lf 50029859659787) (lf 819750800632234030) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325087) (lf 9372026947921477763116) (lf 12819325087) (lf 12819325087)) (node (lf 197920146980969) (lf 9224065668171392303116) (lf 197920146980969) (lf 197920146980969)) (node (lf 3522857) (lf 9224480031222948347974) (lf 3522857) (lf 3522857))) (node (node (lf 161631833489447) (lf 963882481382768716) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027382921) (lf 9372081032898448162936) (lf 14027382921) (lf 14027382921)) (node (lf 1153054011328954544) (lf 8781541969884674048014) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3260771))) (node (node (node (lf 10268778629) (lf 734172511369134104) (lf 10268778629) (lf 10268778629)) (node (lf 11879686313) (lf 6641602569237720039448) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 1071964470836232225) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139105067163867) (lf 127553684439066) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 114908697059465) (lf 1080953531370700830) (lf 114908697059465) (lf 114908697059465)) (node (lf 67624193450011) (lf 9297996769550045495326) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376087639) (lf 9127116808) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 884774) (lf 3514795) (lf 3514795))) (node (node (lf 120409073901723) (lf 1144009973803499566) (lf 120409073901723) (lf 120409073901723)) (node (lf 96718788214909369626001440) (lf 8043618184630142189620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 909419) (lf 891789699281633292) (lf 909419) (lf 909419)) (node (lf 3522871) (lf 134156391448686) (lf 3522871) (lf 3522871))) (node (node (lf 127555161366664) (lf 1080980469741125716) (lf 127555161366664) (lf 127555161366664)) (node (lf 1044953874766004360) (lf 10805673996) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 139104664576181) (lf 1071934784022609934) (lf 139104664576181) (lf 139104664576181)) (lf 3506545))) (node (node (node (lf 1155085) (lf 954852741401444376) (lf 1155085) (lf 1155085)) (node (lf 7852236853) (lf 8855148809891132719132) (lf 7852236853) (lf 7852236853)) (node (lf 14564384967) (lf 17248977012) (lf 14564384967) (lf 14564384967)) (node (lf 114852675792889672658419772) (lf 130849265991716) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 46732801187861) (lf 954855490918711336) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124061) (lf 9298140890235679752232) (lf 4094124061) (lf 4094124061)) (node (lf 761937) (lf 130851011411976) (lf 761937) (lf 761937)) (node (lf 3293461) (lf 1126034055449444390) (lf 3293461) (lf 3293461))) (node (node (lf 103364831715482) (lf 1135006073083625524) (lf 103364831715482) (lf 103364831715482)) (node (lf 9445588753034933305504) (lf 8043744288718243676218) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 69826572574827) (lf 9076870017950147264524) (lf 69826572574827) (lf 69826572574827)) (node (lf 3260743) (lf 1126035154961088620) (lf 3260743) (lf 3260743))) (node (node (lf 1342130966965354506) (lf 1117024657037197379) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 100949364644900102929432590) (lf 1107974028549603342) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023543) (lf 127550328438804) (lf 2023543) (lf 2023543)) (lf 3219847))) (node (node (node (lf 7526974222789667537028) (lf 810737553593761820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7986405415) (lf 7600896313666168111132) (lf 7986405415) (lf 7986405415)) (node (lf 16711885015) (lf 5239505895649074839560) (lf 16711885015) (lf 16711885015)) (node (lf 115457138711701987074490430) (lf 15570108452) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 117659959279762) (lf 837764093187670060) (lf 117659959279762) (lf 117659959279762)) (node (lf 16980091053) (lf 8043591158634331406380) (lf 16980091053) (lf 16980091053)) (node (lf 1990885) (lf 639588115316588556) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 9224444001326417690692) (lf 3440927) (lf 3440927))) (node (node (lf 270365) (lf 1144021519950659638) (lf 270365) (lf 270365)) (node (lf 15369674949) (lf 9298239990318203011150) (lf 15369674949) (lf 15369674949)) (node (lf 1144046262788145326) (lf 78072573624334) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3424599)) (node (node (lf 1433647) (lf 5829873768000938803216) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 84664811528218) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 15570108436) (lf 66528440393833) (lf 66528440393833)) (lf 3539327)))) (node (node (node (node (lf 873787397950750852) (lf 837759150552727568) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719377) (lf 5829873772398985314328) (lf 3288719377) (lf 3288719377)) (node (lf 8929206034056162730178) (lf 311329) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 84669643391002) (lf 2056315) (lf 2056315))) (node (node (lf 927837190414786698) (lf 783715955963707422) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416622761) (lf 8043555122140730982430) (lf 12416622761) (lf 12416622761)) (node (lf 16779010202) (lf 84671522357256) (lf 16779010202) (lf 16779010202)) (node (lf 3219847) (lf 1108016358136594468) (lf 3219847) (lf 3219847))) (node (node (lf 10404369013426501148682) (lf 918829992434565166) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325175) (lf 8855256906177794457646) (lf 17114325175) (lf 17114325175)) (node (lf 16712016101) (lf 1044912086343516172) (lf 16712016101) (lf 16712016101)) (node (lf 3260715) (lf 134154512400466) (lf 3260715) (lf 3260715))) (node (node (lf 31338833174565) (lf 1117004865827602499) (lf 31338833174565) (lf 31338833174565)) (node (lf 15638077637) (lf 141296371138568) (lf 15638077637) (lf 15638077637)) (node (lf 16846348531) (lf 9530343438) (lf 16846348531) (lf 16846348531)) (lf 3211625))) (node (node (node (lf 11342651529) (lf 756694357796782104) (lf 11342651529) (lf 11342651529)) (node (lf 16174686377) (lf 9372026936926361485336) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 1157552660871446598) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578660539) (lf 135250265948186) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 114910844559501) (lf 1144003926154002462) (lf 114910844559501) (lf 114910844559501)) (node (lf 8254873627) (lf 9298140884738121613342) (lf 8254873627) (lf 8254873627)) (node (lf 6376054863) (lf 1107960283042988040) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 16778215462) (lf 3211529) (lf 3211529))) (node (node (lf 8043618172539944263818) (lf 918833290969448500) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564833) (lf 9372026952319524274228) (lf 1564833) (lf 1564833)) (node (lf 68727060930667) (lf 130851279847436) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440961) (lf 137455329034356) (lf 3440961) (lf 3440961))) (node (node (lf 3959808045) (lf 1135023662652096579) (lf 3959808045) (lf 3959808045)) (node (lf 59928551661581) (lf 141296773791758) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205973) (lf 9224443971639603740686) (lf 136905641205973) (lf 136905641205973)) (lf 3309941))) (node (node (node (lf 42334217805837) (lf 1080953530968047640) (lf 42334217805837) (lf 42334217805837)) (node (lf 64324987297813) (lf 6641584557038233780252) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 141301337915474) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245757) (lf 13153894436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282175635) (lf 1080956280485314600) (lf 12282175635) (lf 12282175635)) (node (lf 8389107765) (lf 9372026945722454507560) (lf 8389107765) (lf 8389107765)) (node (lf 729121) (lf 8560235080896750436360) (lf 729121) (lf 729121)) (node (lf 3473689) (lf 115461874925636) (lf 3473689) (lf 3473689))) (node (node (lf 34636696870927) (lf 918834390481076278) (lf 34636696870927) (lf 34636696870927)) (node (lf 680003) (lf 9371927876426256826426) (lf 680003) (lf 680003)) (node (lf 69826438094895) (lf 9529622542) (lf 69826438094895) (lf 69826438094895)) (node (lf 3391821) (lf 9224480056511715786868) (lf 3391821) (lf 3391821))) (node (node (lf 4094009381) (lf 1144046259834699888) (lf 4094009381) (lf 4094009381)) (node (lf 130855844044998) (lf 270356) (lf 130855844044998) (lf 130855844044998)) (node (lf 69826975031351) (lf 107756703236116) (lf 69826975031351) (lf 69826975031351)) (lf 3391869))) (node (node (node (lf 7527046286980976582788) (lf 878304192388087836) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135252682408119) (lf 8855274910680699322396) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564368537) (lf 639585916293333000) (lf 14564368537) (lf 14564368537)) (node (lf 1153061709118619886) (lf 16509747236) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10330573028833030774804) (lf 954857684640227372) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341815) (lf 9371756731943835041836) (lf 4228341815) (lf 4228341815)) (node (lf 1925315) (lf 639588120148426764) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 130855172161606) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 963872585778118714) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 9372081013107238862932) (lf 1630279) (lf 1630279)) (node (lf 111225898279995991999184944) (lf 9529769998) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3490139)) (node (node (lf 3154436111) (lf 9371648630159615164432) (lf 3154436111) (lf 3154436111)) (node (lf 1712333) (lf 10335821850) (lf 1712333) (lf 1712333)) (node (lf 113643749955258445950812216) (lf 16509747220) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 138549404860483)))) (node (node (node (node (lf 107761535877253) (lf 954842291477438480) (lf 107761535877253) (lf 107761535877253)) (node (lf 7583703085) (lf 8043483061248158040088) (lf 7583703085) (lf 7583703085)) (node (lf 8929206034056095482002) (lf 127550328455201) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727731871803) (lf 107762474844186) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 44531361882121) (lf 837759151492251678) (lf 44531361882121) (lf 44531361882121)) (node (lf 16711622825) (lf 9371765731446508404766) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 891787497707962376) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 13153894438) (lf 3285391) (lf 3285391))) (node (node (lf 120407194837147) (lf 963865988708352046) (lf 120407194837147) (lf 120407194837147)) (node (lf 516157) (lf 8855355985369596788782) (lf 516157) (lf 516157)) (node (lf 16175145129) (lf 9395552268) (lf 16175145129) (lf 16175145129)) (node (lf 3522863) (lf 130857453863016) (lf 3522863) (lf 3522863))) (node (node (lf 57727649128485) (lf 954876381639639118) (lf 57727649128485) (lf 57727649128485)) (node (lf 15637979273) (lf 945844441561317384) (lf 15637979273) (lf 15637979273)) (node (lf 68727597867093) (lf 137448483930126) (lf 68727597867093) (lf 68727597867093)) (lf 3244399))) (node (node (node (lf 1812045835) (lf 783715955561054232) (lf 1812045835) (lf 1812045835)) (node (lf 168229171806260) (lf 6420178592157042720796) (lf 168229171806260) (lf 168229171806260)) (node (lf 134154915848388) (lf 14093533217) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372081034555501002938) (lf 9003056027753991962650) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7674638256168252850312) (lf 878297596123529256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 6641602578033813061672) (lf 137451705696443) (lf 137451705696443)) (node (lf 6375989279) (lf 9224254817156718952456) (lf 6375989279) (lf 6375989279)) (node (lf 3293455) (lf 1099005860212703270) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 954870335466537012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 9371873831031705026614) (lf 1548449) (lf 1548449)) (node (lf 59930564993069) (lf 945832894810177548) (lf 59930564993069) (lf 59930564993069)) (node (lf 3547567) (lf 9076870056433054236754) (lf 3547567) (lf 3547567))) (node (node (lf 7181131821) (lf 1080981569252753494) (lf 7181131821) (lf 7181131821)) (node (lf 13960323268) (lf 9529729038) (lf 13960323268) (lf 13960323268)) (node (lf 139104664330421) (lf 84669643309076) (lf 139104664330421) (lf 139104664330421)) (lf 3375481))) (node (node (node (lf 112709673787531) (lf 1144003925751349272) (lf 112709673787531) (lf 112709673787531)) (node (lf 134153036562613) (lf 9297933718055750565916) (lf 134153036562613) (lf 134153036562613)) (node (lf 5973401685) (lf 1157559260223012968) (lf 5973401685) (lf 5973401685)) (node (lf 140754468896956) (lf 945864778902454308) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14429905049) (lf 1134999476013858856) (lf 14429905049) (lf 14429905049)) (node (lf 12685107381) (lf 8855220876281263800364) (lf 12685107381) (lf 12685107381)) (node (lf 2105561) (lf 9224416946743304585224) (lf 2105561) (lf 2105561)) (node (lf 3293467) (lf 134153572876356) (lf 3293467) (lf 3293467))) (node (node (lf 86441664369572614550798350) (lf 963877534855512118) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1613893) (lf 9372062984415078187066) (lf 1613893) (lf 1613893)) (node (lf 140203907735727) (lf 1107963581577723918) (lf 140203907735727) (lf 140203907735727)) (lf 3162451)) (node (node (lf 59927477723173) (lf 1144052854756982908) (lf 59927477723173) (lf 59927477723173)) (node (lf 130855776862350) (lf 127550328414228) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905775308983) (lf 130849265991700) (lf 136905775308983) (lf 136905775308983)) (lf 3506557))) (node (node (node (lf 43432789811215) (lf 954870333855924252) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 7822338307344378200092) (lf 3825655833) (lf 3825655833)) (node (lf 1794139) (lf 78074452492296) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 1071972167417741348) (lf 2105473) (lf 2105473))) (node (node (lf 14563877001) (lf 1080958479508570156) (lf 14563877001) (lf 14563877001)) (node (lf 4228309039) (lf 7600977387255553949740) (lf 4228309039) (lf 4228309039)) (node (lf 1597603) (lf 76968230027276) (lf 1597603) (lf 1597603)) (node (lf 3309861) (lf 9076843028238220197958) (lf 3309861) (lf 3309861))) (node (node (lf 1315079681447624741) (lf 1080966176089964602) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1468220762757849154) (lf 9298239996915272777818) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132507192074449) (lf 1098956382188912654) (lf 132507192074449) (lf 132507192074449)) (lf 3440993)) (node (node (lf 91277957943850287122137102) (lf 6641539514444890226704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712273) (lf 1157560354500165658) (lf 1712273) (lf 1712273)) (node (lf 136905775554777) (lf 1098993765584617492) (lf 136905775554777) (lf 136905775554777)) (lf 878285499884830736))))) (node (node (node (node (node (lf 1204357) (lf 756694357259911184) (lf 1204357) (lf 1204357)) (node (lf 130853696299150) (lf 9297870661063897497616) (lf 130853696299150) (lf 130853696299150)) (node (lf 1522266157712302146) (lf 115459526115364) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641238713) (lf 130849266565140) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9961593105864873598986) (lf 1116978477548462108) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3825541145) (lf 9298140883638609985564) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 74769340989448) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105599) (lf 1108013059601661988) (lf 2105599) (lf 2105599))) (node (node (lf 50029859676187) (lf 1135001672419401772) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341855) (lf 9371873825534146887724) (lf 8523341855) (lf 8523341855)) (node (lf 134155989721284) (lf 1125976880844013580) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260711) (lf 9224444002425929318470) (lf 3260711) (lf 3260711))) (node (node (lf 30239724216359) (lf 927853684363739212) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995717) (lf 9298276037806919712880) (lf 15637995717) (lf 15637995717)) (node (lf 1153054011731804336) (lf 9076680867865308987406) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3162467))) (node (node (node (lf 84122371432581) (lf 1134996725959720976) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702697) (lf 6862900447727854010392) (lf 11879702697) (lf 11879702697)) (node (lf 48933972254741) (lf 17248583748) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204713140459) (lf 7748524308352129875994) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 97316511015053) (lf 954852741804097566) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094124059) (lf 8043618172535514284062) (lf 4094124059) (lf 4094124059)) (node (lf 8389369933) (lf 1098953083654012936) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 1071965570347876390) (lf 3416479) (lf 3416479))) (node (node (lf 120409073885339) (lf 1116988376039227438) (lf 120409073885339) (lf 120409073885339)) (node (lf 499761) (lf 9372026949020989390894) (lf 499761) (lf 499761)) (node (lf 8255283307) (lf 9002893890470824935436) (lf 8255283307) (lf 8255283307)) (node (lf 3309875) (lf 16375513196) (lf 3309875) (lf 3309875))) (node (node (lf 128105521160329) (lf 963886879429279828) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476048404616) (lf 141296639574028) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1675405039931916340) (lf 9003056021156922195982) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3441009))) (node (node (node (lf 9597722763) (lf 878304192119652376) (lf 9597722763) (lf 9597722763)) (node (lf 3825639461) (lf 7600770212876601507868) (lf 3825639461) (lf 3825639461)) (node (lf 135804250415315) (lf 2105452) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 115454224154660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29139004497941) (lf 918826693899681832) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 1056863) (lf 115457848393736) (lf 1056863) (lf 1056863)) (node (lf 3490065) (lf 1099009158747635750) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736230924) (lf 1080962874132160564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 13429788193594314407980) (lf 1107962482066817036) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3342661) (lf 9224471042715391262824) (lf 3342661) (lf 3342661))) (node (node (lf 1342104577880981514) (lf 1117012565295038554) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 61028197523471) (lf 1071934785297694734) (lf 61028197523471) (lf 61028197523471)) (node (lf 9150688575524852891828) (lf 108856349065236) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3506553))) (node (node (node (lf 112711552868493) (lf 774708756574732316) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655847) (lf 6863008536317934354460) (lf 3825655847) (lf 3825655847)) (node (lf 8120901657) (lf 137449758998636) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634747998) (lf 1107994367903711268) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 117658348617874) (lf 878300894926897196) (lf 117658348617874) (lf 117658348617874)) (node (lf 12685058205) (lf 7600869300864496861228) (lf 12685058205) (lf 12685058205)) (node (lf 876611) (lf 9076897037348888281096) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 9224416979728653418564) (lf 3490077) (lf 3490077))) (node (node (lf 855771900802187406) (lf 1135007172595253302) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 14295867589) (lf 9298239989218691383372) (lf 14295867589) (lf 14295867589)) (node (lf 1144046262788374734) (lf 882783596853886990) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3391829)) (node (node (lf 103365905588364) (lf 6346364587667236257808) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965261) (lf 141303619682324) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371592886) (lf 1098987168514752532) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 810737552788455440) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 8043618164838932889616) (lf 1450033) (lf 1450033)) (node (lf 120410819158163) (lf 17247862820) (lf 120410819158163) (lf 120410819158163)) (node (lf 9445854497302812229816) (lf 1126034055449444372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 113811198828687) (lf 756694358199435294) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639145) (lf 6862945487022662680606) (lf 12416639145) (lf 12416639145)) (node (lf 16779010258) (lf 1098953083653881864) (lf 16779010258) (lf 16779010258)) (node (lf 3162371) (lf 135247849947172) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 819750794189783086) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 9298276000423524368428) (lf 17114325179) (lf 17114325179)) (node (lf 197919610052648) (lf 76968364376076) (lf 197919610052648) (lf 197919610052648)) (node (lf 3162411) (lf 127557442535506) (lf 3162411) (lf 3162411))) (node (node (lf 161631833538599) (lf 981896879892283468) (lf 161631833538599) (lf 161631833538599)) (node (lf 15638143175) (lf 2105377) (lf 15638143175) (lf 15638143175)) (node (lf 16577896691) (lf 9224263827654508593166) (lf 16577896691) (lf 16577896691)) (lf 3309923))) (node (node (node (lf 92919001391241) (lf 878287699444989976) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686289) (lf 7822194189957278826520) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 13288874054) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067032763) (lf 10335649818) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 114910844559503) (lf 1116982328389730334) (lf 114910844559503) (lf 114910844559503)) (node (lf 483355) (lf 9371783745845017919518) (lf 483355) (lf 483355)) (node (lf 6376087631) (lf 1044909887320277000) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 15972810790) (lf 3547567) (lf 3547567))) (node (node (lf 6862900449933387776138) (lf 1144009971319988270) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564861) (lf 9297996781644673400884) (lf 1564861) (lf 1564861)) (node (lf 1007723) (lf 115458116829196) (lf 1007723) (lf 1007723)) (node (lf 3350935) (lf 135255903092846) (lf 3350935) (lf 3350935))) (node (node (lf 127555698237576) (lf 1117009266760155220) (lf 127555698237576) (lf 127555698237576)) (node (lf 1679437) (lf 17248124940) (lf 1679437) (lf 1679437)) (node (lf 139104933028069) (lf 1125977980356362254) (lf 139104933028069) (lf 139104933028069)) (lf 3539313))) (node (node (node (lf 24740957921293) (lf 954870333587488792) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557072917) (lf 9150296715071022415900) (lf 3557072917) (lf 3557072917)) (node (lf 16577667287) (lf 17248993398) (lf 16577667287) (lf 16577667287)) (node (lf 114852675792889672658288700) (lf 134148203528228) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1243039680132481045) (lf 963862690173468712) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 8389107771) (lf 9371927866530652176424) (lf 8389107771) (lf 8389107771)) (node (lf 761889) (lf 134149546344456) (lf 761889) (lf 761889)) (node (lf 3326229) (lf 108864805060676) (lf 3326229) (lf 3326229))) (node (node (lf 846764701413228684) (lf 1135006070465912884) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1597507) (lf 8855419042361449857082) (lf 1597507) (lf 1597507)) (node (lf 69826572574799) (lf 9224443970540092112908) (lf 69826572574799) (lf 69826572574799)) (node (lf 3293511) (lf 9076897093423981297774) (lf 3293511) (lf 3293511))) (node (node (lf 1342130966965370890) (lf 1135039058432458864) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 114912858267791) (lf 1125988427059118094) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 7248052244) (lf 69827109511255) (lf 69827109511255)) (lf 3244411))) (node (node (node (lf 7527046280383705464964) (lf 819744752848519196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544570728486) (lf 7822257242551085383708) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14564384921) (lf 76974940848136) (lf 14564384921) (lf 14564384921)) (node (lf 140204578889967) (lf 884772) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1253401) (lf 918828892922937388) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 8855247897879028072492) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 639588115450806284) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 115462009143366) (lf 3473695) (lf 3473695))) (node (node (lf 270361) (lf 918836589504331834) (lf 270361) (lf 270361)) (node (lf 14295801989) (lf 9372081009808703979598) (lf 14295801989) (lf 14295801989)) (node (lf 1144045712696787118) (lf 1071934784022020110) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3539287)) (node (node (lf 3288719399) (lf 6862891436130552741904) (lf 3288719399) (lf 3288719399)) (node (lf 1712335) (lf 84671052677146) (lf 1712335) (lf 1712335)) (node (lf 66528440393817) (lf 884756) (lf 66528440393817) (lf 66528440393817)) (lf 95668450910254)))) (node (node (node (node (lf 9463472261) (lf 918823943845543952) (lf 9463472261) (lf 9463472261)) (node (lf 7583703087) (lf 6346382606463792283672) (lf 7583703087) (lf 7583703087)) (node (lf 8043744303020015894674) (lf 1318950) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827377979499) (lf 1098962979258662938) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 927837191354318991) (lf 878297595452440606) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622745) (lf 6862972508620426952734) (lf 12416622745) (lf 12416622745)) (node (lf 137453652033690) (lf 8559982879317617229832) (lf 137453652033690) (lf 137453652033690)) (node (lf 3227907) (lf 1126030756914511908) (lf 3227907) (lf 3227907))) (node (node (lf 87421711769747) (lf 927837191689322542) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819226783) (lf 8043618181331607306286) (lf 12819226783) (lf 12819226783)) (node (lf 15638241449) (lf 76973061996556) (lf 15638241449) (lf 15638241449)) (node (lf 3309867) (lf 135254024044626) (lf 3309867) (lf 3309867))) (node (node (lf 22542605918217) (lf 1135019267223158860) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027366537) (lf 74769206878216) (lf 14027366537) (lf 14027366537)) (node (lf 16577880275) (lf 130851414065166) (lf 16577880275) (lf 16577880275)) (lf 3309929))) (node (node (node (lf 756688309946753156) (lf 774708756306296856) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686353) (lf 9372080980121890029592) (lf 16174686353) (lf 16174686353)) (node (lf 118761551708356) (lf 108862456561734) (lf 118761551708356) (lf 118761551708356)) (node (lf 138004481663163) (lf 137449289236506) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 114910844559497) (lf 774711505823563816) (lf 114910844559497) (lf 114910844559497)) (node (lf 138001394393243) (lf 9371927861033094037534) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 1098993765584617510) (lf 3244301) (lf 3244301))) (node (node (lf 8043618171440365453450) (lf 927840490224205876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105535) (lf 9372080995515052818484) (lf 2105535) (lf 2105535)) (node (lf 62129722712141) (lf 134149814779916) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473729) (lf 137455463252086) (lf 3473729) (lf 3473729))) (node (node (lf 3154485259) (lf 1144030864524427348) (lf 3154485259) (lf 3154485259)) (node (lf 12249052440094493409292) (lf 78073982910478) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136905641074869) (lf 10334978068) (lf 136905641074869) (lf 136905641074869)) (lf 3342709))) (node (node (node (lf 9887797121271134789642) (lf 1116982327987077144) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 93091568025198314593222676) (lf 6862945485923151052828) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650887) (lf 1098993768604794962) (lf 16577650887) (lf 16577650887)) (node (lf 140754468946164) (lf 945863679390810148) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14429659283) (lf 1080956277062393896) (lf 14429659283) (lf 14429659283)) (node (lf 4094009373) (lf 9372080988917983051816) (lf 4094009373) (lf 4094009373)) (node (lf 663585) (lf 1044909887589253128) (lf 663585) (lf 663585)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073))) (node (node (lf 52228882915343) (lf 927841589735833654) (lf 52228882915343) (lf 52228882915343)) (node (lf 1614019) (lf 9298239979323086733370) (lf 1614019) (lf 1614019)) (node (lf 13503521126143666798638) (lf 945833992576466958) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3457357)) (node (node (lf 3020201997) (lf 1135043456478969976) (lf 3020201997) (lf 3020201997)) (node (lf 114363102445710) (lf 1318932) (lf 114363102445710) (lf 114363102445710)) (node (lf 1684415537923154006) (lf 311316) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 3416479))) (node (node (node (lf 1171471) (lf 918823944650850332) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 9150422815860589019164) (lf 1515577) (lf 1515577)) (node (lf 2040025) (lf 639585916427550728) (lf 2040025) (lf 2040025)) (node (lf 1153061709118619838) (lf 16778215460) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10330573028833030774792) (lf 963864889196724268) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341807) (lf 9371765739143089799212) (lf 4228341807) (lf 4228341807)) (node (lf 1925283) (lf 8781289767206029213708) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 134153707094086) (lf 3195173) (lf 3195173))) (node (node (lf 1319065) (lf 981886984287633466) (lf 1319065) (lf 1319065)) (node (lf 1468220762757849154) (lf 9298239994716249522262) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 111225898279995991998988336) (lf 1044913185855160334) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3318163)) (node (node (lf 7449468967) (lf 6198817656675055681552) (lf 7449468967) (lf 7449468967)) (node (lf 16174948557) (lf 17248239642) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445145505848) (lf 16778215444) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 139648916504643)))) (node (node (node (node (lf 1122313) (lf 963859940119330832) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 6198817661073102192664) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 17247862822) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 8560172040397571784730) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 82209907429036952849072140) (lf 837756396606275614) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 7527109338470707314718) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 9127100424) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 945863679390810150) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558611) (lf 963865983540813870) (lf 102814874558611) (lf 102814874558611)) (node (lf 516153) (lf 9150512897748741242926) (lf 516153) (lf 516153)) (node (lf 16712016041) (lf 76973062012940) (lf 16712016041) (lf 16712016041)) (node (lf 3162419) (lf 134155988795496) (lf 3162419) (lf 3162419))) (node (node (lf 57727112224777) (lf 981897979403911246) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638077577) (lf 1044909887320236040) (lf 15638077577) (lf 15638077577)) (node (lf 68727597867061) (lf 8781596013080202592270) (lf 68727597867061) (lf 68727597867061)) (lf 3285391))) (node (node (node (lf 106507) (lf 878297595049787416) (lf 106507) (lf 106507)) (node (lf 20535754804) (lf 6641539521041959993372) (lf 20535754804) (lf 20535754804)) (node (lf 1761367) (lf 14094180434) (lf 1761367) (lf 1761367)) (node (lf 9372081034554964132026) (lf 1107970178648211482) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7674638256168252833928) (lf 810740302842593320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126004373065261210) (lf 7527082322370501181480) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523603999) (lf 108860778528776) (lf 8523603999) (lf 8523603999)) (node (lf 3375377) (lf 1108013059601661990) (lf 3375377) (lf 3375377))) (node (node (lf 51129237069845) (lf 963869287243235380) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 9371900852629469298742) (lf 2105533) (lf 2105533)) (node (lf 68727060930637) (lf 1044912086612508684) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 1071984262045859944) (lf 3178821) (lf 3178821))) (node (node (lf 7181017099) (lf 1117010366271782998) (lf 7181017099) (lf 7181017099)) (node (lf 114362968211596) (lf 17248141326) (lf 114362968211596) (lf 114362968211596)) (node (lf 134705544077493) (lf 1071941381091704852) (lf 134705544077493) (lf 134705544077493)) (lf 3408249))) (node (node (node (lf 112710479093899) (lf 734173611149213724) (lf 112710479093899) (lf 112710479093899)) (node (lf 16376070325) (lf 9371720694350722990108) (lf 16376070325) (lf 16376070325)) (node (lf 8120901719) (lf 1108013059601661985) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1044943972181000228) (lf 2089087) (lf 2089087))) (node (node (lf 12282224787) (lf 1134999473396146216) (lf 12282224787) (lf 12282224787)) (node (lf 12685107373) (lf 9371729710346070769708) (lf 12685107373) (lf 12685107373)) (node (lf 1777825) (lf 1125974681821478920) (lf 1777825) (lf 1777825)) (node (lf 3375389) (lf 135253084520516) (lf 3375389) (lf 3375389))) (node (node (lf 10551960982613844549646) (lf 981884785264377910) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1459212463857246274) (lf 9372080998813587701818) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 132507191861423) (lf 1125977980355641358) (lf 132507191861423) (lf 132507191861423)) (lf 3195219)) (node (node (lf 59926403915789) (lf 1144052852273938499) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 141302814277652) (lf 1712209) (lf 1712209)) (node (lf 140204310192311) (lf 134148203528212) (lf 140204310192311) (lf 140204310192311)) (lf 3539325))) (node (node (node (lf 43433863553039) (lf 963859940924637212) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639543) (lf 9298077833243826683932) (lf 8120639543) (lf 8120639543)) (node (lf 51133398278171) (lf 8559928836122088685576) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 1098993765584617508) (lf 1056895) (lf 1056895))) (node (node (lf 119309428007049) (lf 1080958476085649452) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 8855355984270085161004) (lf 4228309023) (lf 4228309023)) (node (lf 1089999767986520226) (lf 9395404812) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3326245) (lf 9224416980828165046342) (lf 3326245) (lf 3326245))) (node (node (lf 160531650773029) (lf 1080966172667043898) (lf 160531650773029) (lf 160531650773029)) (node (lf 14430101703) (lf 9372026973210245202010) (lf 14430101703) (lf 14430101703)) (node (lf 132507192074417) (lf 7305793436785970806798) (lf 132507192074417) (lf 132507192074417)) (lf 3473761)) (node (node (lf 131403519221903) (lf 6862900443329807499280) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948497) (lf 2550431777) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554745) (lf 1108000964973576212) (lf 136905775554745) (lf 136905775554745)) (lf 734172510832263184))))))
set_option maxRecDepth 524288 in
private def p29544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d42858ac30066283401a8a3120aa4144827905320b22bdc027905ba06a29a282cc349067e07aa829c6890d0e2d1c3468b4306920cfc5d9854103c22bda827c6870d1a2d0c1f5868b168a119c0b7804d1743028c36186a90da603da2bac6870d1a2d0c3448b4709c215d429f8b3b20962e8482783bca0971a1c3458b4509ba0d2c1a2828b20aa410a5d0c6870d162d1459f84630d122d1c2ce868d168615d429f8b3b0a822bdc33e8349067e17e43e086a90d86412c8208a0d04462e82825c6870d162d1459f84630d122d1c2ce867d0bf21f0435486c30d1a2d0c2ba853f1676150457b8349067e41445d0c1eb009a019c5068171209515d6343868b168a1a345a18689168e19f45d08c5b07260e7482885750f4e1aa43e0905520a62cfc2ce84630bf1414e343868b168a2e8482a8c5b07260e746158c3912d6107c829845f06f60d8c82bcf7d0e914156144828b158600d451850539742316c1c9839d0d0e1a345a190510aea1e9c35487c10d162d1433e84dd0bf22cf62cd843c8aeb1a1c3468b430cfa13842bd857507ce0f8c1f5854b16762cf450683c3014a0f6a828c22104462b0c0198a0ca09f1a1c3468b430d122d1c1b38b3b0a7e2e841ce8c5aa09b088c825c3eb01454126534806902a1411e3eb87d4a08b4104506802120870404518504189c20d2c1a48067017d40fe37e87458eee1d12595c26316551f663e187d88db31abc36c4be997d217b45ef503d86c240ee274873f20731f2c3c350379766075c607503586960cfc0a842bf867e0cdc48782be9f1316647c45033809604e2818c161026140be27084dd0036005c1d6502d8316008c38086b38f961aca815c703031d3e2634486870c721234487470b8e163e241bd502988a60e02813c0c500960052812c2550305297634384e494b7296c16782cb14b9296e52d82d914f1408e341845f095a1362810cff90e690e061ac8380a03f3fdc0a34123866e059a08fc123023e005280ec04900dd406e0ba814ca03313647ed8fef0ef11f863f087e30fa5405e0ba82e106120d3280ad0030921404e1a08331040540462c884fea01f08940f3413588e210e2099c135001604ca2c6c68d07f61632806c367077d402e346858ca01316542f150078e660cb27b3c4e91ece072a802c5710aad40061f7900109c9400e20b84190b3212527f8cff1065940061c283d69fff16542f04ffd88be3fda7fdc6af0f093fe635487c09fef136437087d70ef53f967f281409feb1f5c3b347818d5a1e0426c4ff3865a3f6c7f8c7311fdf1f8c3f0472b8fae1caa7f6c51f0c253fae11682e503c13fa62ca84fe9fcf0b9412d4fe58dce0cb435687389fc70c2415d47158f3e1c527f0c5291cdd1aee3dd86ba9fbf19bc2f44fdd8a6213fa336c67f097619b27edc67f0cd93f6634084ab065a051c3998fd78fae1b827eac6850af23f4e19687a90f561cda7e8c7bb0f9d1dae3f1876a8eb31f8c3ac47998f961e627e7c70303151e263c484e89f9b005c1e14fcb9f660de23a7c7770e9d3f2602181f5039d3ea67cb87008e33011c7d446a58d4a1c627e3c6a50e153f0e385837d1f131a943a846db8db61ae63e686b88d2b1a540c7490f866e243c29886890d0e0cfc7c48fc29f4709b47d18f9c9f8b0d4c346868b0a4206441bc818b1f671d3c3bb87088d3b1c9434e869b8d36000a7c4c337121e14c43448687067e12442cc8fb28e971d2c3e6875e921f1a24343833f066e243c7c48fc3857618fa7e0c3651f7f1cfc348868f8d1e000a389c73f0f961c7a34cc71302fe1a6437c46ff8d4a1bfa7dec52d1ec53eee7b481c8880f0d54203470f83063e5c3874fb9868a0cfc12e4f8180063e040c14fb784da11047d84fb586aa167c2ce82411f5e101a3b1c7770ec51e3627484070f1a1d863cf87609f133e24248470389d21c0c3e687889f670aec31d4fb186aa10241218faf8ec61ddc3934fad83f6063a7c4c90f0d121a1c2cc8f890c753eae1368f8f89d23e3c1214fa98036005234ac7030d2a1c841214fa781962f9a7d2c13d01a13e8e0c78f5d0e413e863908f9f8d2a1c0c0c64f9d84da090a7cdc78d09d13e6638f8f978f961bd27cacf931f1e13a27c9c25104813e4612984e904823e3e3c68f8d8f3e1c927c5cf6903993e2619f83370575247e602819918891a5e34b8002921f1a2434384f3121e247c31e4f7d8f961cfa7bbc68b0d0e11442f04f59808e029404a492f86ce0ef248fc491066e0d24102852309e61a2c3438bf7189201140fb8f59123e17842f1845104ca3d5c0c789299eee1c0a48fc68b0d0e313c2748f57125e24a42e78453123d3d663c586990e262fee1578f7c921f0cdc1a482050a4613cc345868705422fec2f18bf71892313c0fb8f590e261a643c584e90d161a1c487892f0ba224a27c3c5230d4313a43c7869f8d421a7c0014f8583023e0e0018f818dea1f2c3474f7f808e00527bec045039d3dee1be8f798e963dde34a86938d26000a5fdcf6d17f53dd63c48f738f9a1d2a5fdc52317f53d8e2748f67039d3d863dd871297f709941508f6317f601147b081ce9ec709941508f6317ed3dc634c8f6f8f1613a27b6c1f718913dae229841c9ed313a47b3c7131ecb1eec3c54f6383ee3d647b0c18f1ebf1c447aec7cd0e053d6e02281f70a5a073a7acc04503ee073a7abc3531861) (ReplayFast.packedGroup 6 0x138439983c115ed1cd60b687348fab118c0b6828b01921cd607c896b02851cce02e8349067e1ccc39a8bb28e670174346868706920cfc02a87328e6b079c59f473383ce2c32396c04b0e7d1b86142816d08ce031c07a46ad82de12ac0638c648d4f2fa45f345e782de2da22bac0c10583012400a42bf865a03dc39a81a18f861b4a091c25914d1038639a832c81af0d2c19f811702990176346868713a627543458b890e5a017400a80c101ae2ae406f80e10a2e2de42f385d317fa308c48782bf18d60acc5ac40d78d121a1c3468b8b067e1cb44ea89d300ba0054060834b029a2a2c16d80d7146a15d42cd868b17120a2c233816f0cfa0d241a2833702461a9c36887330f7e03dc2fc85f5003e14242e681b104ea2b5428b81a11f4d048e34486870d1a2e2c19f872d13aa274c02e801501820d2c0a68a8b05b612ac06b8a350aea166c061816f009a19f437087d5028a193c083861509262dfa02ec68d0d0e0d2c1a48337008e0124160820302462c9c55c807b1422017402d8b01167e1ab460f45758d121a1c3468b8b0d162e2426e834b068a0cfc06180c104ba10e40a68b3516e615d42cf8be68e5b1a1c34680d7146a1a245c5868b171213741a48345067e005c00d81a9205e1484280843d04c62dcc5988b3485831a24343868d17160cfc19b804700922eec48782c1092a2f445ac861d16fd1cae1e9856c8d5b1a343438349066e01dc35646b1a0420cb2356c20303ea2c9a137c6d30f861b0a06bc6ad0d1a1a1c3448b8b0d162e2433e80d32092035c06a80c301822ae45458b790a2e179c22f85d304fe0bfc5fe8c59020e04147da8b590bea0afc3e4826f0d5e1cb2356d04b009a1a3434389d313aa0d2c19f8337002a011c024872b02462a2c55c904f20a6145c06e8b790972414434486870d1a2e2c16d84ab02da19f419f8337028a1b7c37386b10d5a1ba43ee815b0c9e0be430a82c116b1414e34486870d1a2e2c16d84ab02da19f417f9053028a1b7c37386b10d5a1ba43ee815b0c9e12cc30a849516fd414e343868d067e0cdc828c10505762d62827c6870d1a1a245c5868b17120d1419f859b0b3e097459a504b89ba0d2c1a28017020141261a5833f01820532395c34b067e1caa7fbcff70289411627083bea0871f1c820c7830dad3e9e17f832c98cb0b6c0a34c55981e1de261cc6d30f861df2355c6ab0d89303e3f186e88fb31f643b44b6981f225ac0a34b479f5e08fa5a2c68b0d0e115c2f04b418d161a2427884fb0b852cfe34686890d0e2cfc5a08b8a968713cc2e04b418a862c4259fc68d0d0e14fc2a28b0c9663167c7d34b018d0e1a345b4868916d62cc42a0875716012cc66078687167a2cc41278be2967b0d1419f8258967740fc0c04b2b8d5e1b2257bc3490d0e1a245b5868d16d20cfc0f58b010a8240da1bbc37715873dd42744a9d84ca08fa534c68b0d1213742e185c50b2610da532c4e106960d2403a8073008e02f2395c0490299095e12b872b0da128c6270834b069200cc05f4a0d84d23f521b2d03b06c925b63c384e892d71b843eb86d08ecf1aac3d4475786920cfc0f146918d1a1a2c01a85208b97031400a45c58b9613b42e245758196032453245178d0e1a2c5a2868d16861a245a384e109ba15d400f8517167614fc3488b3f0b3a318c35483ad185614042e0859318aa108c5f146a98d161a241a2833f0a0a09642e5469189c215d400f84dd0ece0eac284869106ba1a1c3468b430a2e2cec1f38689168e14fc253868b168a19f41a2833f0d5201341dc87550eae1a9c35587a50fb615ec19386530b36167c59547678d221a1c3468b430d122d1c28b8b3b0a7e15d400f868b168a0d241a2838718b6142c0d88ac28d531a1c28b8b3b0aea007c270834b069202fc8288a0c8d2315d400f84dd09c20e941a58345020210dc061845301d1145e2ba801f0d1a1a2c27084dd0a2e1a441b383ad0a42140421e46918d0e1a345a18517158615d400f8689168e13741a583450d2215048228af68d231a243438b470d162d1459f859d0d1a2d0c28b8ac30a160ebc62d8c630a021a4228bc575003e1a1c4b4896d09c213741a58345067e1aa428b8509075a0d9c1b58b3f17c6040451880c914d2054402f814d0e7f030400a45178d521d9c63183af18b6145c54e86918d0e25ac345868909ba172c2e082450b1e164c6328c55047e1c7c348873f06c230ac1c38c3908b211045a04a9d89c224ba3b3c6870d162d143448b4709ba166c2ce8b3f06ce10f2354c575003e1a1c3468b430d122d1c27084dd0a82412c57b9041141a1d9c1e183ad009a01a42848a69153a2cfc8218b3d0d51410e2ba801f0d0e1a2c5a284dd06960d1423390428d531a243438b4705b612ac3468b4307d6088c0b8868b168a19f41a586a8953b1a243438b4705b612ac3468b4307d6088c0b8868b168a19f41a5859d08c61aa62fc87bf0f821a9c35486e10d861df40a2809f09b2040c0ab807702462a723b3c6870d1a2d0c3448b470a822bdc8258575003e1a2c5a2867d09ba0d2c1a2833f06ba0d9c59f859d08c6128c82785090bf21efc3538767085a040451880c92091413e2ba801f06920d140d945758d0e1a2c5a2868d16860d241a285750a12142c561904f03654146343868d16861a245a3853f1766014482d504f8d0e1a345a1868b168a)) (q (ReplayFast.packedGroup 6 0x1eac36a820b01f1019e03286890d0e27744f08349067e0e2403387190de5019e060805f0d121a1c1a584dd068a0cfc08085cb029a09740338a368daf01943448687067e0cdc02582bb17f20abc5af406580ca1c341c983870c43017c3448687069613741a2833f04c60404310843d166e28dc36b8be68e1b019402f86890d0e1a2c5c6805d09ba0d241a2833f04c61b4c59b850b15ae06cc1c48035076e10f451b86d781962dd2369c05f18ba302c3448687068a0cfc36b46c7868a0cfc34846a796ea1a462d084cc8b97017c5f386890d0e1a2c5c684dd068a0cfc353825d166e16845ba84390347165c7bb40658d121a1c1a584e109ba0d241a28065017a284c0d18101146e082c5d38b9501362ed20d1c0650d121a1c4ee89e106960cdc0d18abb02ce1b1c2ba41a38d121a1c34884e106920d2c03280bd142613741a28101146e068c5da807d0b951b1e27084dd00360e92348c06509ba13841d2801b0d0e1a241a589dd13c20cfc268c57502990f6e02f86890d0e27744f0834b09ba0d1419f8101029a28dc0248015018a04d412e8b7501962cda032c6890d0e1a2c5c6805d003e01942858ad70d5200d40198a37142605bc145846707d60f6c5d041a380be1a243438345067e068a266c263166d0f6e026805d0d0e1a243458b8d00ca142c56b8035146e082c1dbc05f0d121a1c1a2833f17ce098c5e98251166d082e02f86890d0e0d2c1a2833f02a2068e1318067951a031c59b40658d52068c1ce83db0d0e1a240328a1302e2007c03387830d8e028c02686890d0e13841a4833f078607ac5b580531621019e343868900ca284c0d1839d07b61aa402e867d0f5a15e42a5820a80cb068c1ce801f00be1a24343868b171a0d2c2708349017600cc018804d15ae28dc144846700ca019c5ba83b71622018c54684cd05a63ee459b43b78d0e1a245b5805f00ba150c6318c2b0d222f8a033c05f09ba10f2032c6890d0e1a2c5c68467009a017c26e806700ca2c4454682d7076e133606484a50bcd0f6e00f805f0d121a1c3458b8d00ba0d2c27084dd0692134426683eb07ce284c5b580bb006600c40338065009a2b5c51b8b11151a0a2416b85e701920eda0d1c6a900ba1a24343867d09c22f0461a83db034615e41f185ca8347017c62e86a9003e1a24343868b171a0d1419f87a90f5e1eac39e870d0da628dc01a8ad70512068c36bcbdf04c6095459b46d38daa2e4434486870d162e34145846701ed1aa602e86890d0e08841118ad70066284a1edc6890d0e13842a583c707b62dba348c05f0d121a1c26e835d08520eda105c4e106920cdc105462180be1a24343868b171a13741a2833f04c610f459b85a116e9172e1eb8b6e876f10f45ba420b87b6082c344868716de017459485530d121a1c5b7868d165215b403f8bc886e31eb4155c7830d8d048e11183eb013d017e15585090b96166c34486870d162e34346867d06960cfc02f837102a22a341db8a370516119c2fc87c10f861b0c0918a310a41048e0b6801f00ba1a243438349067e284c11183eb02450ede155805f0b961a421b8c2ab00be172c344868706e21a4451b4371809a017c00f82ab0a12166c34486870d162e3402e867d02de0a2c23385f90f821f0c3618371209a284a1b8c68b00be0aac2e5868d00661482091c0a3009e07ac588405f8b960d1419f81230d121a1c3458b8d06960d1426e8101146e119c145859b0556142433e85f90f8e1e0c36b816f01ee1efc3eb875509c20d2419f835d0c42017c1b38b6b06e2054405f8a8d14261b840108051166e2b5c7f5896a86e301741f386890d0e27744f0834b067e01342ba814d151a12a41db405f8d121a1c4f086210cfa166c155850906960d1426e8101146e1a2c5c68a890b960cfc5ba837301922a340a6815100be03041b8462186de1aa2155c6890d0e0d2c19f82ab02a2053402489dd13c240bc39f457389360eda155c6870d120aac59e8b3685571a243438a8d048a0aac51b85cb14d20d2c1a284dd02020064344868b0b8a1a1c546836700622dac50980510eae01d44b542ab8b961a2c34482450b86164453485c505a61a1c5c6828502da277c02e867d08ce031c5ef8beb06ce2dac2548be30ae6149c07a84e90dae1b4c3c587830f861eec39c86e30f9e0cb40a182ab0c41172e34486870b961d5c58845cb8d0e1a242808af7205e2abc4ee89e106960cfc532814d0092172a532caf70a0240bc28284e1077a074434486870d162e3402e8b6b14ca01d42a18c5b0a1600cc56b4af78a0a1a24343834b067e4164822815116222dac4b5805515192b5660581d918b52abe28286890d1613741a2833f086e2aba564c58f1573140427f4ab78956319453d86529517114c073496b92d62c021b8c68b0d120d1419f8a8b002a0dc4557c2590b892a2e1a2833f04b22d02544c16f0516119c07a90430bf129ee3ee86e78f061b9a52fc3512079294e2c784fe946b141427f49d593aa2a2453d810f14a527564ea8aaf020e2d52508c3590186164c7b546f383ce2842357c6af0de5284627083c116022cfc623473396022cfc3994a0b9fa615ea4fac05d0d161a1c5ae850b159127560858105156d1cce3438349067e2ecc0f3873313ea0154505473380a2014c52f405d8d1a1a1c1a5833f00ba1ccc0a88a8a92d72cfc5d9473380ba) (ReplayFast.packedGroup 6 0x8fc0658404966b094c11f4b3187f202f215cc2b906992ca61778150964f1efc823864e96471dfc38f4b1f83b22bf2589c2450b8d2c4621084251b892c3672c84231ba52bf60cf817e95b71d8c37e4ab785da1972544c24f0fc528d62128253168e10123f1c23f0faf3e640c147d5855e2b6a3e6c3570b2228d23e5c7810fd51f0e3498f7306f51eee1aa86a08f6711f432147b182da407a3d5c16d1fc9019e0b780668f3f05b455b479b86b6400a3cac16d1fb11e0e25287d48c43119431047778d062a22105c16f04150f9e34083e68eeb05b4632473d8d163fb22fcc6830bf117de34185f6828b05b40a2414382da050a0a0c16d0281051e0b681468cd319fc334466b8cfe19aa333c67f0ccd0d7e1a8835e86c70d441b1436186a20d822fac6830be91936340864c86f70d4c1bd40a382e2028a04fc171013d15ee342857a81f305bc07c40f582de03d2079c16f01e503de0b780f68c9f1a0432746538d02194a328c6810ca115de34285768e3b1cf438e472f8f061dd2378c7830de1000e39780028e531cbc39446cf8e5e1b3a36ec7770db91b363bb86cc8eb71eac3ad471b8f561c6a3b6c7c30ed91da63e187688ee71f5c3b947558fae1d523b8c7e30ee11e4e3cf87b28d971e7c365478f8f761e6a35bc7bb0d6d1e163e687948d6b1f3435a477f8f961ec23bec7cb0f2513a63c784e889b31e1426c477b8efe13623bcc77d09b11ce63bd84d88e6f1de426c432d8e720cb2351c7370659000e351800295ef1a343438566880b0d54202440986aa102238cc3570e31056e0b5815a82bb05ac0ae40a182e202821bec35306f9057e0b5815e89a305d426845798d1215e2206c1790819048e0b881228697127c1a54add852a3f9a05fc179017d02e60bc80b8817b05e405e40bb82f202ea0a5c1750295053e0ba814e8b171a342c545898d1a16222c3c68d0b0d1616346858486e70d5c1b9441986b6106220bc35b082d10561ad841488370d6c20d441d86b61072080c17702011976344865c8c271a2c309467b8d0e19ea308c68b0c21183e345860e8c1b1a2c306460b8d16182a0b3c17302cd19e634386788cef1a1c33b46758d0e19d232dc6890cb5196634486588caf1a2432b43a982f20ea256dc2430e2a073256bc6450c811cee19684d91ff61cea3c3c4e90e1a1e1a398c73106592b3e196873d0e751c9612181cf0e2b1c543924acb82c2024a55dc3d307012abe02380a500dd1e76060816120651b5e02586d6841b13a47b2879c840f081c199820c951b149462343db86a60f6a534cf730ded29966278441188505f60cc817c876f1a2434383b6946f005c2ba43799ef20de20bec25102f9284e34586870bc61784132843f0da51af63bb86bc93c32c4c34586871646174458f47d18f3e1f424efcf691f911c461a9837d1ee61c424b5c3c718611f3e1a983788f83060c37ac4e920721bd23d4c68b0d0e01745c1850b159d1e4624a80c5091d1e2e346868900ba2df430d8b4e8e7f167456546d386a61b4a399c3531f96063a386c7cb0dea05fa385cf710f9d06160cc81848e0703040b080ec8de70d4c7bd46e98e06063236bc16101311b4e7e1818e8d931e4427446c78c3e187402f46c595ba153c56d46a98aaa154c02e46a789d23dd41bc469196021a343448b610a9e2bf42a08b628c4305b4064828701f1172e2d585b909fd0ea61ff823701790e9e1d384db075115e6177865a89a3005c0a544cd87ea1392207c6850af110361fe80ba82a305d40a843e785b619421dfc46b07de13921b7c4d918aa057a1a5c16d059a042c0a1420b88c203d20a6c17100a212a40a340d782da0b5c027814680cf0a2c233806589b230e407a405f84160efc032804700ee1a2434389dd13c201741a5833f00be007c052801514260dbc0b8822307d6028454686bf029a047c06b81210fc6040c5af8abb170a1ba417c84b302b9017e02f8345067e1a1c34484dd00ce10f45ba868b171a1a44343868906960d1426e8101146e017c033843d16ea0efc4ee89e1067e2f9c06484d115190efe03380170c41082e2708067077e082a1dbc5950c750dbe033805f0d121a1c26e8345067e10f45ba83b7019a1332105c6890d0e0d2419f8b6b03ce2c444b58055206a2a32033c065069613841a4833f00ce0dbc10580470096053c1ce80bf09c20d2419f81e707821cca1b7c05f0d121a1c3458b8d069613741a2833f0032006c0a8826302022a3459b8a37018e2f9c2d0836f16e9082e344868713ba2784105801487b71c2c0c6420b87b6017c34486870d162e341a2833f17ce082c35343db80ce1a24343834b09ba0d1419f839d020228dc1058b7501922a341ed81508417017c26e80c30871019e032807700be1a24343868b171a017427084dd068a0cfc033820b16ea118c1f3850b15ae0eac0198035003e1aa45098a3702e20fac050828b0d8a1eac36a80f9019613321f3c6870d12082c5ba868b171a017c3638c5c84171b4c105806700ca01dc02f86890d0e1a2c5c689dd13c2017427084dd0a162b5c1d5836706de00cc00f86a916d6005450983e702e20284364873d0f0a10e4206840f16f62e1424d90228417019c03280770d121a1c3458b8d00ba0d2c27084dd067e011c025814f151a05b436b850b15ae0eac019801f0d5200d45098a3707d60a2c23380a10d8a))) (q (q (ReplayFast.packedGroup 6 0x13841a4833707b2082433143b3988e0ed461383b30a0a31322dfc017155d151e6238c0503b2017c0c88503184e0d440bf8f97188e3f944b645079f2e06021d9c59f0dea06020cec05f06920d140d9868d09c20cdc57f8bab002e2abc1ec82090d221aa458e405f988e017c0ce8543189215c45468c05188a140c2808c27189a0d4436486ff204a2f620cecc490e7e017c6238571151a1a242708c450a060ef461389992079017e39f819d15aa13b4346868b0d121a1c5b6805f06fe178202fc6890d1a1cfc0ce8b6d15aa1a24345868d170e017c62785cf06fe2dda0d1c6870d1213ac276863b054218e423e868b0bc2178c0d1843f04ca3ec462141dd9ff21de20cecc4915aa311c3468689171e301439f805f0a9e12ec4e88ad314be309c0ce8c450a0231340ee8b7108522f620eecc2718922a34330419d8d1a1a2427083bd16ce0ec41d9868b170e0a245468509033a141c0ee841f0b7e0d8c599874102f61e3c2a341dd8b361a24345868d170e274402f867d16e2171423182450f0213643e385f50cca1f040ee8ace94bf140c1c48c45033e2e6a39fcc0515aa311c624868d0d16297c2818505188a31342b8836d07122e6c0cf873f15a1297e6028c27188e31245468af9189a297c2a283510d9225b437f8f7d0306168c1b14af99892309c1a88c47151a2be42a2903c95f3309c6028c49151a0d44345868912da1f047be82450b8a107c1b14ad5988e312454684ed09d61a243438f5715f218ec1508ad50d5230140ec8fba95ab0cfc1a481e309c20f546238c490d1a1a245818b0516da15c42a18b63077a140c56a4b03867e0d240f184e107aa311c6248b030a8a1a441b483bc96070cfc1a481e309c20f546238c490d1a2c0c2b8853f0d220ef42818c4495f30cfc1a481e309c20f5462386890d0e0cdc6028c5103b23fb45828b070c360af457c4fed988e30140ec8c51067e0d240f18c4909c213747f68647189a3fde282850107453fb6346868900be153c5854be99f362e367c6823e964b2fa41b1408580860212590c05f0d1a1a245928b20961f0d4c35046bd8d7a021a580c64b0e751b1e1e286a68cc3107c7dc450d9eae311c2948c311fda0f143638c4f0d161a241a4833f0f123dcc3c28b8d18922bdc2988c510a1a313432385ed03c630140ec8b0e8a1b30c43638c4f188e14a47ab87891ee63d743c28fed078a19845c68c490d1a1a1c2b6850d09d21d1434586890b82107c7fb805f0a7e0d7c5808367184d3fde0f68c4f186230640c785d506f52e3662385710a1b017428685cf06f51986623868d0d0e13cc2b3878918921e142b8850d00ba17b43308c4d0b223142363cfed078a30c462385291eae1a34343833f066e3fdc7fd84f30b2a165c2b3878918a20af42478c490f0a2e343634ffb8d161a1c5e885e09fef311c2948f5715850dde2e783769fe331246238c510a66198432384ff189e163c6264fed988e14a46188f570d4d3fae1588f8e9fcb14946244baba06e07640ed8baa9f5305440974f6782da0b5c02a8ff69703056c35784d896b71dfc4b646d384da1b4a5abc19903152b3612a8180958f102c24749f59ece09023d4c19902fe1e2e7d4818a8d8f1e2c4fa86c70f511e2e346868b0d121e2c363861916ae2d6c2858ac68f171a243c58b810a162b3430d8ac497031a2c3448b810c362d427ecc33f066e0af2532ca651861175e2f685d69fa714b43294fcb83721bf40bf4fc383f6062a7dfc0410d3d3ee681d83629f6b2354470855111753ebe496854f12453e9e0fb818a8d331a640e64f9fa08e1ce27c8c1f7031d2c962a78b248a9b15342744f679f5e101a56fcf9f0ded1e1e494818c8cc71a3434386628eab07dc7b346c58ece1fa21dcc7550771198e33186c515bd198e354868d0d0e2c0c2a88b068ca700fc0e545f383ae1e1a2bdc22307d60b6c255816d0fba1eb432886530aee15ec2f9866306593de62b2867a9eef0c5c0b34799806a0a6c08045498ae21e642a44f758b321234062841a9ee30c447b5c29104e92dee1578b7a9ed311bc0804f658c9e411c8034e5984da06326e2c30d057531ae21f8c65883e1062631c48d018a2e8262ec33b0682097262dc2dd057531661ad902698ab16442de8640987309b411f4c3588b2039a615c4211bbd308e220837a983f3fc43354c0b8ad608dc04a4bc9887e0df2389d02907de2f2203ac713048101c603a800500e12ff67c1817e97f318ec18a867a97d70a4c3074bdf97be01b25f4d03f02fd2f9e37c8f6103992f8e1578f9c97bf0bac0f14bd3855e3e425e8c43f06f52f261c784e49783066c0c64bbb8a0a10cc1b94ba7974e106a3ccc79912d92ed67cb8b7c976710cc20c8ba7800e0dca5d0c5990839029e053806a972b3efc1b04b9187e216225c6c19117112e2e29887cc971315c42874b85844a078a5c1c42508092ae62c88ab88d7b1af438b4b7f8452081231fc28b0e7518f631f84f30c792df60cb817e96f709b43924b7983ea063a5bac75b0ef51ece15087b296e72b0c1bd4b6f88da183a5b5c3570a0613fa5b4c251047d2d8613a829101cd2d7e0cb8fce96bb07d40e54b5983b2060a5aac5ed0b4d2cf615b8b3c968f0dcc20f874b86f61d2c2024b418d3e1c9c11f4b3f82c2024215cc767081d0ade15b82b8967b164429886430c8219c432a834c966f) (ReplayFast.packedGroup 6 0x5c40b5803113d91b6e1a98b728aaf155c5cf81991731155e0cb819f1839044e0fc852d0aad020e0b6817102d606f40dc81130db6020a608c25118213de608e814e9edb19dc269867a80d301a40a84f65853216dc3094435886a0b127abc1d9176931460228002989f0fbc1c0470f8e1e0732626d02504aa13a429dc53b0b5131261728258988f0bb480746bd8d7a073a622c7850ded310e1f8858a8d971a6c3658f8d01a230c60858240984f07944774c19800e00148184c0583ae3e940c18bfb8d961bea5d6c0171efd0d961a883648f1b0d543c64071975a01c400d833d068e00e40ba817903c601aa038c17902ea0cf42718347077a078c0384bf78a3e0e8a0d9c34302e60cd40bb80e50366039a5ecc66f0acd2efe21b85c8976b1f5c1204a8b82e605dc0618a8a975f17ec2e14bad807e2eb25d5c14302b6303c36f40e181ea06840704b9b85b6193a5c7cf7d1f2e0d8c065818083d3012c0b080c11f5107960f2833b03d12e1e01b846b07fa0b125bbc22307d6103a5b8c4f909de17042e382e9052a0b0a5b6c3170aba19ea137c28b08ce03dc13780a096cf0d6c1ac83d709b611625b1c35b06b22d162358458967b01ec181815e96670d641f783d696430a3c11381b0963b0a2c2fa4b1b86a23b3a58cc46d0c152c561fe80bc96170c6c0b34b098c6a19da583c3191ef12c1631e86430b221972581c3150ced2bfe2b7822b20152be67cf864e95ef115c0744ad587da0f62569c2e700e51e6623c879895a311ac2664ab982a204ca557c22d05be0b0a54ac42906c52a4e02180028f2f065c0c58bb50e011d3e3a787968b0b0fec2c24a8d8a5e3faa532c66f0bc1297e0038f730d6a3d741bd8025031a10fc52ac0ef04ca03a251dc047014a005c2df8a3580da28c6175901a945717745f549998a82266226ac46d0c21134e2988ab88997132c26984d50c360bec7b24a13818611542cb84188e7b0a7439e49e1895601542a2814514f619424e8c2850b3e17d24ccc21d0aed177e18a85df0ced194e294865292d70bb432d492588f60a7c080491f88d611e40744913a0161624487c65b0a6223fe55c865c8f1f005c0a8475782021d061ce843c8e7f115c1c0472b88f6184a389ca2b1582032452a45ad8b5a0ba427f85310cb51c16278852080bb017438946f580ba2cf215bc05d056d133602e84cc877f01741df44e580ba405a1a6c05d20010b1602e84e4858701741a6426185860cbc162425f84c20ce412f46c783462ad2354c10714f100ee01d869e8d232c6458d8619162d1a363b187b48d171b14207468996760d8a343c3510d4119f646e88d50a8222da332c3070cd5198e1298be88cc3099421f8a348b8b3fbc335456d818a1234098454994762a540858a928a8f102c248451789ee13ec31c812d0c7514360a281230d561b92270c28b08ce17dc26ec40f076f1d9c3e243b3881e0dc4050434983b205fa1a2d01b00d90cfe35281cc866f3e0c5be405f85623d8a02ec05d06920cdc1028345067e0f4c814834500ba0cfc1e98af70a4607b460c805f0d1a1a2c62183551f9e0644290891e868b01740f6833f1832017c346868b06920cdc618850d040a31142908fc503220f140c58af70e1213cc27b85310e9e0dec7fd843f14ca030c20e8345092a08360258aca80bb3064623868d0d0e01741068f57186214a40fb8c490d8e15b2106c33f00ba30647b6868d0d0e1caa02ecc19067e311c02f868d0d1614a4106805d0a1a3114290819103161c147b086d717f62fda1a2c4e109ba00cc5188719074901761a28c49188e14a41068b21067e306402f868d06b20ecc622857100ba248c7f886d7121d0ece60c805f0d1a1a2c1d9420d98320d14624805f0d1a1a2c27083d5041a31141d9c521070e064461383511f9d08361e28c470d1a15c4802892504190d1619f8c1900be1a34343856d07a60f14618850d1f8a311219fcc19188e0d2419f8337177e080c29481f5068a314415e82b11226277a1a2c3b718322efc0fa8349066e080c270834509e614c462483d9076609d45a28c3112d6284a1dbcbbf008630640fa8c470a520d2419b82030d1a1a1c27083450ad231241ec83b304ca09d439282a1076d0ece34586870766402462743b38d1a09b44f085170a9e2c520d9c45704e9068e5a98105150d017e343868909d613b40d1863b18a206cc62783b300be1a342b383d3177e1a2c2f18265188e149c2b481ed00860ac439243b38366313c275868d0d0e017c2b481ed0ace0f142768c31142630620d9c05f0d0e13ac346856707660f4c5df80430d1213b40d1863b18a2311c293856903da0ac40e78f6103650ece343868909d613b40d1863b18a2311c293868d00be15a40f68f5718321b247e3826d031d068e275868d0d0e017c2b481ed0ace0f14276868905423f6431c847d03462efc1e98c311832284c7c48c4f1f6e310a0d1cc471fb214a434384eb05421a3402f856903da159c270807700860f5c0e781a31ec2313c0d9c1b3184e0d447b741b3988e14a43458349067e140c2828c0503c6311462681d90bda240c7b7419d88a6107202fc757188e3f94624868d09c230140ec85c500be0ebc1de8503188a15c447f854880bf311c60281d91fca312402f81910d1a1a2c3448349068a151c62281b30ae216fc0ce8b0b161223fc1d98bae8b8b)) (q (ReplayFast.packedGroup 6 0x4fc18f8467051605e40ba810713de0fac111868502aa12cc0b4833d068e1cec3c087c70bea166c32e81e314b518860ba810710ea21c40b981770903287454180ea831305e40ba810713de0fac342887510e212cc18f81690a96158c2b28a6d00fa0f340c486a9150629c4230836e8313119c0c443cd82ea21d4438833d093a126453c8a6f0347172c32e418982f205d44f783eb04461a1426f816909c61e0439b84d90f5a1d64595840f079a02842848375090105560bc8175027e041c4f7887510e621c4086831f055205cc190830702aa0c0c17f89d514c2299c4bc8a1d14ea1aa41f5826f00421a7c38481891f12309433789f2827f05cc0ba82af154e04fc5a781a3060e0c0c4ea8979162d068e0ba82af14e605cc553897b12ee138c1a3813f169e1624805815703460b6c255854b02ee28cc3108b5108ce0a2c47f8179141e0aa40b4866513aa12fc33587eb0fda1e0456783e5042a2d242af8b168ccb138c1a3858902f2283c0b98aa702d225e42ad8b171692085425e83e50e750ab625f866482b32c9c2fc4157867a243a09fc177055e28cc3108b5108ce0a2c47f817514e605e45078173154e05a419e834704460fac0ac81a30cb619740ab813f05ae078c57d415792ee25ec0bb8a3302f2283c0b98aa702ea0c1c0aa830305fe27541378b1716720ddc00f802116422b1209fc15707d6088c39d832d027e410407a41578446055a0acc22308ce0a2c16d8a8502af05640ab832d055641041564a8585b612ac1f5822308ce0a2c39d84d902aa2cac091813d00cd188647f82af12ee25ec0bb8a3302ea05e45078173154e0aa426f8ab10c420a1c13e8283158a2ce45968fa5143a2d3c4ea83eb097e1cf40bb8a3302ea29cc0b98aa702d2166c2db85b31696068c252846515f123fe157897712f605cc55382a902ea0cf427183470d0a19fc3408b93169e27540d1862711fe402a310c2af15662ac45428177146605d45398179141e05cc55382a909be0d0c0b4833d068e0cb480382ab2082411c5558ac5004218845a58a870cba184c0d1851909560f9c5a783eb0a82028c57d81eb809a07aa555c2af15662ac454282a915552ace4bb897b02e62a9c0ba830705fe275450e8b38956305d41578a7302e62a9c19e82d305b62cb451481a2955705dc519817514e605cc55384df02d20cb48039041208e1cf45438b4b08ca032407a4a878b3616c40d184ab0c9d2a160bc8a0f043e088c5628fa5169d2a0e26f8343066a17643088a779eda183a514c5b30cb9287626f8343066a176c3088f6d17d527ce1a1833504e925e627183470aba1622216c0c9029a2e5421647cb8a82078c2a4461789c60d1c30b464981f204f40514485809a028a240c01f07550dde19a862715923db215ac17909c605dc28f839d1f9a00da154c3350c2a0ddc33b82a90bb6176415a43258ef21db422142b582e605dc07542a986ee0cf430a865b02e605d415482b5021e042c30e8a50856b185419a86770b9a19e40bc81750d520ad42408325020e27bc1f583e514ea156c5364481863e119c145833d0c2a196c3488681090a12040bc816902ea138c1a381dd0f0214243e3900b0bea192439d861f020e27bc1118a748c3f05e40b989ff04462aa215ac33d0c2a196c348831f066a19e42a586770b9a187c15a46a982e605d4555810714ed1a460b981750d51187e0bc8175064a041c18189ef14c20fac2ae8a74864b05e40b989ff07d60f94554855b15410c7e0b9817502ee286c0838a26856b0c8418f8325090a12040b9816902ea138c1a3846703ba1e0428487c70f5a402c2fa86470aee2aa40838a748553185419a83770cf2152c33b85cd067a196c0bc817302d2138c1a38177056a402c4bc82a9154e283c5a98a3316a22d3c34082db0516119c11183eb0c3e2cac36c8acf02aa0ab6091813d01e90aa60bc817302d20aa41568691020a2acc55a8a050f962ac24bcc17902d205d40bb8a73150e2a144f98a1d15060aa415687cb8d020a2c233822307d62b3c30fc7c90f5e17d43238576856b185419a83770cee173433c833d0cb6142415a861e8d2305cc0ba81771452041450e41dd8d060a2c23381dd0bed187e2a5817902e605a40ba8177154e283c5a98a7314662d4434084ab0516119c2fb87c50f8e1d9c5bb8b4f0ab62d2425e83e50f010dde19e86150cb605e40b9817509c60d1c4ea861f16f6283c34883770446087c5a78ac50c2f1474805437782ea29cc19e86150cb62d4c25582db02e62a9c25f83070cfe05a427183470f960cb456787ed0f923f6c2e68fa9169e402c28483770a322d421bbc17514e60cf430a865b16a612ac30b8173154e12fc0bb8a3302f2283c4bc867f02d2173c2338b4d0f0217e41f2864706ee2d241bf8c369f5305a456787af02ee28cc0bc8a0f09be0d0c1f58b770e761424233861116a11f2e0b98aa7097e0c1c0bb8a3302f2283c33f84df068605a4143827d05160a0c5628b3916a22cb47d28b4f07d6147c3088f650b9a17745a58fdb169a11743e54fa589c60d1c28d900a8d230cf430a865b02e605d44ea861f16f6138c1a3854b0b122d3c2a886911f130d1c19a82048d8f1aac351461f82e605d430f861b0d8d2dee0b981750c321aa63548aac962307dc5bd4b0d96222c3260ec1d702fd2e7e62783ac96bb010c5ae4b9982da) (ReplayFast.packedGroup 6 0x15c45f2410d827e025c087817502e6042c19a84ad0962120c2578a4b13aa291c08683cc82ab16ec2d6410d812e04fc087810b02e605d425889d5095e291c2b0886310be12b4525886102220aa41bf85591ef630ea084c13f012e042c087817302ea138c1a38589021212c425789d50ab6291a084c13f012e043c085810d021205cc0ba886310be138c1a385892016055c52882cf093a1a0415481690f021f74327859b02e605d4431885f09c60d1c2c4900b02ae29441a1833d02aa293c2cf8263147d04360b9817702ea28542338155149d042604b8173027e043c085817510c6217c27183470b12402c0ab8a51059e1a042a5817913da05dc50a82a902d213141f28a4703d6157c0aa89d5147a293c17d82150516307a04bc13f055205e40b9816902ea0cf42718347063e025c4508a4313fe22741bb810d0d520a2c08484c507d60f945548aa10b1207ac2af89130a96275454b8691060a085416d8c1e821304fc18f810d0d52119c145837702e605d404b8a43093e05e44ff82a902d2138c1a3818913aa12c43c084d90fd604242c4854b0cd60c842f780210c2e2a3a084c13f063e0434354846702d205cc0ba80971486127c1bb818913aa12c43c087ad0fba1fac084817913fe227c154833d15521a7c1e482b50a96120433586670cb60c742f6864f0d210f262a68b76856b05cc0bc809713fe04fc18f817514860434354846706ee127c0b4818913aa12c455487810212227c154833d056a196c7c38b04856b05cc0ba89d50d2218f42bd857118d1062609f831f021a1aa4233828b06ee05cc0ba80971486042424f889f055205a419e84e3068e0cd421687810f8e1f740c485890cf62aa42e685f50b36197434883e70a6a1a820c4c377027e0c7c08686a908ce05cc0ba80971486127c0b4842d09b22cac3c087c7051622740bc89ff1142138c1a385f11542062480589790a12055c54b85f90d22085403f859d013e0ad4551418982e6025c2f88aa10a960ddc09f831f021a1aa423381751486127c0b4842d09b21cdc3ac828b02f227fc26f84e30c3e06242f7801f07560dd41e445f18a960ddc09f831f021a1aa4233817302ea025c521849f02d210b426c87810f5a0a2c0bc89ff06860d1c0f58aa90c3e0624207850b151e17bc00f81b08bdf1b645958648885b04fc0b98175012e227445082a9067a0d1c2568483095e2a9455081eb155210b42b0837f0ab2196c63387cb0d21156633784df067a11642cc80c30c82068c20d442d866a0f3633d84e307aa114461f41898a12025c0b9813f063e04343548467051605d4521849f113a228415481570d220b6c0ac859b0b3e062454c41eb89c60d1c2ad8588821b0ddc0b98097113a228409f817503d60f3408684ad09622a9454189d486ef05cc04b889d11420aa40ba833d09c60d1c342867f0d022e4c55489d5155a402c1bb865c879b05cc04b889d02ea290c450813f063e137c1a1846508c22a8c5528a8313aa055430f82b5079a18443098f650bba16c454c8a9b0d220b54063828306021e521e6c1550c3e05cc55481eb02f227fc1a383350a12147c547802101460aac3d6840f0a9615441028a96856b05cc0bc89ff02ea290c271804d00a2403454f415589c60d1c0aa41eb82e605e44ff84e3068e0fac0f5410d827e05cc0ba80971486127c0b484e3068e1e0439c87dd1fae3fd408681eb9552055628c900a821b04fc0b98175012e290c084849f063e0aa419e84e3021a166c32e869107ce14fc2a08a9f0a920554551818915321ab4026900c83130d0c19e826282ab05cc0ba8a43067a0d1c06481eb0ee904360b9817913fe05d4521889f067a2e6c556865d0b6216cc5518a9905a610b204bc13f063e05d419e810702aa197404b86a90b6216cc5378a6301962f5a04bc175027e041c27182b502ea04fc083818914ea12cc0b9809713aa19fc0bc89ef07d60cf40aa865b160a0c7c233852310e6043415481690f021fac36482ad0d4a15440e742b589361264535892f14dd05561e6817902ea04fc08389ef031229d41f5822302e6025c4ea867f02aa12cc18f82a902d21a4431e849d18ce31a429f857114d6318415a86a90516119c39d87810c961f1c2fc42b582f205d44f782b51746008428f8a56879b05e40ba813f020e27bc0c48a7507d6088c0b9809713aa19fc0aa84b3063e0aa426f834302d20cf42a5866b0fd21fac3b3840f0a12120432d8691093a1e0423386a9079a184a240c33d0a622c121e6c59b0fca411c3f5816902ea1274327878105aa119453185b714dd06260b98175012e275433f8155027e041c43a887109660c7c15484e3068e1624805854b0a12055c33586910c7a1f9c3f587ed093a319c7fc81890a321aa20c4c17902ea27bc0b4828b08ce17e43c0864b07ca2b3c53682150abe298204bc15502f205d409f810713de21d443884b30552137c1a1817302d2138c1a3818914ea162480589790ab615640ab8a6114da025c1e68691042a01ec1f28bc3179e1a0433784d3179a183c5e586a90bde17c4580418982ea04fc083887510e205cc0bb81890c421204354462182f205d408389ef14c20fac34284b3063e05a423386210e6e303c59e462182ea0cf424e8a7911fe196a0c4c155027e041c0ba8335031219ec33c85cd0c421aa4332849d14f223fe31383cc8ccb)))) (q (q (q (ReplayFast.packedGroup 6 0x103401b472f8e5e1f7254dc2af03ae2ed254cc24f1a092a5e01e869e951f1c9c1204a8784a61d5a542c1bb0005073629481cc9507065c53ccadf14e129d637f8a7094e710a412a835e94e3093c0c04a6f95be0602536c28d04b129ae02186a08d771aec0434a678e4e1d5a532c47d15ae16a251cc35314711b2e02286ca94c70d4c7df4a618a522f4a44fc529113d296e0cc818094af14a40ec886094a30abc7114a4f855e093c7ab4a4d849e1a32525c24f16b1292615781cc948f11f47d84a45889e10b2521c0c11b79033e07780ce948303046dd4a3f947e14942958e90947f3a2c2938e96947b14a43c44a398a5228d6127889e94672fec06746cb80061b2c3b284069457078c4f04a1d84520b0a507c4eb0cde2bfc2654a0b9f2e3df43be817f06c2150c28749f58a5227ce62886c893df08bc0f149ed88d210da4f0d01b00d527561f683bc92f308c411b806e925f01ac598807285cb0b940f14689833e1a22489c1d91b29243e323862291ff0d447dc489f92da3e5c5ac46a989da1aa243acc5110c714b43644861808a0abc7c547cb855e3d5a3cfc3190bc51e561de80728eeb0c24161475989da111423884188eaf0abc120475589b610f23a1c66f0c711cf634e82408e7710f420c472b84a236c236cc251049e356a369c1810d7b2e3437d46b7863219e2356cb230b511aa633785e28b6714b42d945ef946a01ba2d9c5291b59108621085b31b41108621085ee8d23094461c453d8892106229dc5291b2914e61b1905706f5141e11f81970a0e1c7a1b2c25103010d7e1b2853906be1d1c3a186ff0f2614ec0c145398a7a14e40c186910b510d961a88f9b0d920d943c986ff0b5215140c146918f261bea346c2b11ead199602282af0ca71a747c9464b83321a22324c5a7087e18fe13286258bd61792310c2af1f25187e0cb86888c2f1a342d345f18566121c4fa45ef8852355a2e5c52f0a5236ba2ddc22b040516ce21084231ab504360b7810c834705bc0d1418982e20622041c045010516be02186bc8b5b11d43ab458989523d9a13cc2f504f107760b881dc8af7011458840678d06019a2bbc2db0f3d0afe11182be8553085c154457386a6000a2acc5311fd1153616c89e08a9314145d9453587c215ca0f3c46703cd04461f58110835f12ac5cd41ad835e0d040d644cb8a622f62262c46716390676061819c8907076c32944818b2a3f7a216c59514c90f9e25583e680d30bac03443cd863619da1e4c35316350eb623b873c86ff0a7c395437788da28aa18fc30f1611098e16e8262857f0fac04f837102210ad6112820284f30b2413c86a28553154c20742a7844e0826188820283d70d0419d825883cf0a2c2fb41dd8596086c56741a388ce0a2c15f418984460fac50541578a5a1d520aacf6f1ec22d7209fc62516d504ce2cb8451083904461118576821b119c31f41098a0217ec290409788821b4a02bc17302ea04cc5f984df068605e40b9816902ea0cf40bb82a9027e025c087810b142a27b40848a4d0d0a088c1f5810d02ae152c02b89d509020bec32d866b14a21f943f48fef093a0b3c82387670e6e193c20784670b3614243098a4e80af055c2a5810d02ea04fc04b810f02f205cc08589ed021229341f5868510c6217c0b4833d0312015c5bb87ad0f02127424c8a511492196c32e86270b95015e09f8097021e042c0c48157021a05d40bc817313da042452683eb0d0a044415484df068605a419e850900ae1734337865b18ce294424e82cf0a821ce43bc8549208e3fe4327859b0c26293c28589d114722b7451f40578a1206240ba817310c605dc50a885f09be0d0c19e83350cee18442988a4f0516077402b849d093229440d18a4880af06242a5817502f205cc4f683eb04461a144318177142a217c4308169067a1de43bd81a10d561d9c07c80a30aee1a5c35b805714a219740aa85cb147e032c5244057933214fc02b41dd82ea05e40b989ed07d61a1442f886109be05a419e84e3003e0eb434f87cd0cba294424e82cf09d21ce429a90470ca1055e0868175027e025c087817902e6042c4f68109149a0fac111868502ee2854154833d09c6055c32e8a51093a0b3c0ee89d50c7a0bec633853f148a079c232892f1491079e0b9817702ea285426f81690e6e1cec7f7827d051619a45208a4f0b9a2faa0eec175027e025c087817302160cf432e8a51059e1274086817913da042452683eb0d0a0aa40b4834703121ce482387cb0ca106260ba817310c605dc50a885f08c2119c5258a83149d055e0868175027e025c087817902e6042c4f68109149a0fac111868510c605dc50a885f055205a42cd815714a21274167864f0fba1e04232846108ce29245258a4f0b6e2a0c51f89d50506132a0abc10d02ea04fc04b810f02f205cc08589ed021229341f582230d0a218c0bb8a1510be05a419e865b0b22055c2d985bd0b76293c52484ff0516119c24c86270f02275417d82a70659055e19e810d02ea04fc04b810f02f205cc08589ed02122934111868502ee2854154816909c60d1c19a8a3f05920a0c0ab89d505f60cb456782ab0fda19ac2a88a3d041201dc091804d0782079c52280530a91055e0ba8173147e0cf432d859102f227b41f5886302ee285442f8169066a19ec31385cd09fe172c2d78a49149e12640658be103ba) (ReplayFast.packedGroup 6 0x200c3968202824305ac0b889fd140e20144018103099e0ca450085a317520484502861d09121cbc3274121824a048400a4ba982d605c44fe802b11423f344fb4489899e132430e84030911225e2ba817102d6054417582e113f206d44ff457581aa005c0b8816b0062200c402857489cb06d444a40d5912e13940b7817102d6052c00b80a513ca03540b8816b1006201400a48a183b2076c5d4489789ca011c0a544e59fca2fb40138a310296016405884e5112d224e44e88a10029139614884e502d6224c0da889d11423efa449c16b1122224c7df4897a0363f945f68027029602c402c816b065e080c44b88951f7f035400a4bed82e205ac5f68fbf13fd3fb617082ba97db28c40b5817113f206d44fd82a713ee406c1738bed13f93f960b7817102d627947f28feb85d6018c0a74fe582e205ac0b789e514423efc51381b514460c447efc22904052fb60bd82af17d93f660528fd8981300dc1478fba97bb30241278bdc9fb30c4c0b34fcd82f630327e2c2e704b13eee17582c3045a3eea7e0c11b1f7f0b847f14fbb845e00da7dcc2e702a13ede181815c8eeb0a343ba4fb186aa1a7a7d6cf73184534162128d049bf30ed46fc478b832e1e2c0c04c319862101a75bce1d1d473b542438ee09d3f384c73b84871cd537667568e9d076a34726eacea91d6a121c70c4c2b98563a7c75184251ba930ae75b8c2b1bb13ade21484231d6d3ea61648fa48b170ffc2c54fa585021cc27c5c33b20352e3e0a881368e3b1c743f640258d66065c5c780249f13164c20d4f87862208ac1614f7f88ee182a7bec10101c93dee216855909020a4c28186129edb164c21984188e8714c43a14f67932e309c2a089909ecb0c4c13a4a6d8b8617941738a6c9eb70b7412c4b3b95a20dca1b0cb3b06c12a7654e85e29eaf07643d44c4d832e0f6a385c3550e15072e29481ca83131a140c4437986a60de22bbc6810aed2ebe2808bae921f140448742a987c60aa22a4c5930a911ed63da8c4c9e7707dc296902a9e570d647bf4f1f8a523ab2771c2df05752ebe2c78bae9d2f09b45bc4e29818238a234ec0450d3a2f8a748cf730f9d2cae1278b2b0dfa1c9c56b425784ae03e273dc19907b538460608e109b4311a42f24bcb8a523682487c58f0bf617023e8c527121d188e7c687d104822f2c3114e3f890e3bea71dc52d0a5e3cc271cc58f0bf62f4a713c1c503861a5254bc351152d388e0608e349c370a3c13a4dff863619ea612c013002230926fdc52d15f537e601f8fc096470abc591457b8a5a15ea6dec9291f592c8e1368b229b7714b47974db9818238fa02bc49100ad1cf6158873c97e7163c5f94db1849e08fc3948b889b5f14bc78c4da18a5e3caa596c7291659073e0fc81ce950b1bfc3948183150a09022f8c24f084617c24efc52f13bd355e129807588520d8c158807493bf0ac44ef4d0584a617c2634c72905620902358c6b10be928ce5198180839707dc0ec804503952fce21b8bf28d7b1af45384c678dfe292a630c0c31bfd1f5629481d9008a1f52622c2510d1930fe2e082e904b12c4e2f58b12987703047184c37818238b2612c531202130162c78bf297fb3f6c0af8bfb8d5e1fb25f9c5fb0b8d2fae2fd85e097cb25ac2e14be1886e171a5ecc2b11c352f4e2f28b1b963617825e7c30f0cf52f3614c84d49797191412285c8979303047124bc38182030c7134bb384a639925d1c71f0efe2d525a4c45715752b7e0cc8b52956b108c5a449f593ea2acc56f824f156a2e6e5c4872904821bfc0c181bd15f52e5627684570bc92e4e18c85650cf12b7e4fa8b00956b2b7c4fac9f51bde27d41578ab517121ca4120824f1cdd2ad64fa8ab5049e0abc02283510e7927ce1a889f293eb0d444fa4b8d818637ea5c4c4231659143e3c2850e96f714b47924b5d83b2072a5accc4517112c762948b1c96a724a47e143cf879e0b125a4c35116912d4619981e2969f07d45ab4b4d8922190201ec03d19e52d2e1a88a929693000c5964b39855e3d6a598c2030ad52cb63a383629657108c5954afb86a22bea595c74506c52c8e0fa8694964307dc34a4b1d83b2292258dc3150cf12c262828f2694c31094203489f83322ff23cac4db0f291b2e44f8e6f113e1b2c2828a611611283e2658a0f0b021632530c3531b9229847394b09913e2c02365c89f0d96395244fcb09113e0d4c06086651c5d2c265848505113e3c9a584c89f0d963b6253ac529161128e653a86c8913f28e4128889e961307645844b178a4a3aba584c2af14921c547c94a3994722c2244fc353113d2c265848b118a0a37ca584c6cb1bc12c165828f1f0a063b72582c5010a0a3b5a365cb050d9639ba582c52910c21b2c580c0c11c252bee2118fb895f339ac0628e1290c3011458746cb90c21b2c57c8afa95ff030c0608e3895f7030c7884af98a52076452586f91ec2292456fc0c3018238aa56ec4b5064929260228a4890c31b2c6f7852903b22aa41a9886095af060c0de82408d972b5c2118a39049e0d4c06086cb1c5d2b5e6f7835314ae2aca562c0c31bf12ac60618ab0956b030c73d4aa981862aa23b4c76908552ace0608db69563030471d4aad807e075c7c04aab9dc6141479d4aa9818236e2553c3c517912a960cc8c1c954709546024aa1807e2c3a385c4870566149c385890e953f)) (q (ReplayFast.packedGroup 6 0x2a7e6e781db19f92a2e5868e571cfe10a46e54a7b855e29761588e36948f156c33c4a2791e603344334a25849e37ca511c24f1bdd288601781a8943f093c1288e0284630bb411881e2943b093c1288e089437094470749ef8012003416f81e513de01b250cc06d03c9285e1f083ca942b08941024a0789f613c42e48dde940b00d40d64a0383ea065c45d49f9809a076c4fc4a0194f606ba4ffc2b1055e34324fec1d91a2527ee1588d4893f327ac70a49f7930626042ce897293d7075c0ec8d0a93d300d40d449e7809e01444774769895a100c22e87690ef1279600f80f693c712bc1f0802a9253075c73748a19112151443b4557995e09b466d40298a1200a42ab8bff03362e5a44bc2890a1617da423c223014120fe21783cf0699137e07380ed08ea137a41dc16101cd20ce09882e1057920c601f8d1c8ebf1c843af8b36905f3eb4390480585de406a3f0c7e1194e094c64247e184a2093c64747c3892a10723c7c5930f0f10cc02b477788d211622d7c1f50b5d1dd641e8777124d015e02b841886fb062c7d9837c8ee70fbc1fd84ca80af015c59d412180ae04823acc0571f0d1d3e02b87748e87015c7dd43cf80ae0f3a21ac05708691cbe02b8b708e27015c5c346f580ae2b4235ec057155d017602b805c8cc3015c37a42b780ae0ada266c05709990efe02b83be8c3b015c52e434d80ae0d32161c05705850b1602b82c48c37015c6278759058916562da847306fe184c13880e88583005c160457582c21c0c271c0e709bf0a4408044cf88a2318a1a3c52916f50d0e01f81d717ce307219ac1f511c505de0cb818082eb0d4c0b9c929031501c619a8fc880af01c402b8a8b185d01c6038835300ae030c0b9817701ca09940ba433d849e2d0212ec2030add06ce12786bc82f30d4c3e141758d3e1c9c11f8bd7049e300a02bc179099e315c5ed8253067a0d0c12e84df087206cc60d817302ee05d402b80c101ce039421f82650aea16520bacc07173a0d0c0ba834702ee065c0d4871289a3065c7c244cf899e134430d8bd689a3312c0bcc1b306ea015c060866103660dd40bc84df09c63fda0bcc17302ee015c06080e504ca163c0d9835302f2306c2688b9d180e065c038878682f305cc0bb80c101ca039c21f826509c61874002804907822d1c1ba84df09c60e940bc8c168d8b142c3bb41b3899e06ca330c4df02e605dc61a41b3836630ba30ec17302ea04bc09882a1148d186e0b9817701ca198407345959852315c5ed8b3508522cb2268c4df068605cc19e817701ca039c13285dd087e115c60d8c330aea301c12c8e7b17c21404629417982f205dc268457582f205dc00c84d189a200da26bc12f092113460c883da866b3d7c5bc4057867a0cd402b44cf867a0cd40608056891307d43d440578576015a206c23b031d0cae2ca8742864707d40c542e78a221d3c1bd416988de11d420c4129846602fa092c331065e096208fc31301d1046625d867f0446153c7f941178bca19da06fc62b0799022625b861b0cd21f8432740839c4a38fc777402b89361ce43b9848a805300ac06c802880b7135c19583230992153c20780598d8a19aa014c02b00522e62015c029005605b40b7816b142a0164416817113c620bc06f80150106285c117805b0819020e0b7816d005220b4417816b142a037c0158059002a05c44f183fd010602ec19d8229143206d450d81291fc5020e0b6816f005220b4417816b142a037c0158059002a00e41328a37177a2fc404482af01061c92044c1f5182901660b6816f002e079402c8a16805705b40b7802902e2278c0158a17014a0162015c16d02de00a40b889e3014a0792014c0290056022408b814a811300ac01481190c3a046424482e7005600a41708161100a1224173802902de022c04484d10249046624482e7005605bc0b8811906760b84104840d099d0466014872f09120b9c015831302de05a42ba814f058604643c7811e900b05bc0b8805913cd047e06a811f04521ff611380368e5f0b9c015802906820ce4147861d0f1e2a7a30ec161029d15d608d814e824b035408fc11f024a0052267c9e913ce06d44f5448980560792173c0d9005101664508c0d03ae2ec2015c02901b2005c014816f02e200ac05280470ffa1fe406f8014805700a41898169005602c402c82c302923f6202cc029005602c47e0805900c6005c189816f1fb2045c06a82e7002a080c08f42e7a026049641b81b51079047e41d81b5107d03564228847002900ae00b8029062605bc0b48171181200dc4f382a713d206d44f5811b02cd00a60b7802b02d605c44f2802900c6288406a8149002e20cc4188169023e289c0da8a2302420a345ea8a25049e3002014c16b02de00ac419883101aa04942448a21114200a42ba82e105ce289c51281b51446133c39682a68aeb0354015816b02de00a44198831023e00ac0b5816f024a122451088a102e227940b48a27036a288c090828d051e2894267cfcd143d122617581e0805305ac0b7817100522792092c17102d605bc01589e5067608bc1148a21144606d4513878f01aa05ac0b7802b106620c408f412186222872015c0310aea037406a817102d6280c44b89fb02a20cec17582e105de0b9c4fc89ff13fa048423a8125003200ac21b89f718c605ec1588c12824b05ac0b88311100a) (ReplayFast.packedGroup 6 0xbbc52c810507ea30fc5724c87894a2ba462bc4710589314e2e78668989716c43074c3f85da0b8c1748ae305f2056c3758fd705de296416384a9028a014461ac3fd141130ce0828167152130be19c8479145f00c408049f993f228b40648ae893f303340638a2e93d727ac4fc4c2980f608540504bdb88c62f6a60dc16b07ca01f460d4c23880612b41924c1b897a0dba5a1c4eb1685306660c872c9813005c02385bf05d601b25b7c5d916dd13562ec846d09a9211e1f5884694ef29dc73081db1a2129de0ec81d71a59135653b84d4980f10bc1624b1f833e2d6458f4ac386a62b0c611412987e604a25ffc5d5123909e6242827897332e640cc82511e812e661288ec692b3088410c88fc8e57245c4d08551134917fe16482d513050c7e2ae820484f3130414c829f04f21cac4208b9907fa203a13cc29f05320a743ad85ff052624c426d83df04f20c7c00884f706820cc41fe83fb101e251410f8959040a0ecc2b385090c1617640744959901e24dc006890b012a061c03f8c7687670d041989013040a01dc2a583b28eb700241fe80368e5709e40068293053e0ce4198875b0e56256480983fd07ea024c5ff8603072a301c0cb826d1ce9301e11d8c0700423022603c00d0022002406a8c07109130260068009102a205c603c2bb023601b46ec4bff87fa0a7c14982790eb6136c18f80110012003419c83310c161dcc11d82bd102a008406a49598e561fc627b83fb0ad51cae14f8293053a09e43ad831f06820cc4102872b12b208ec5d2852d001a0ff41fd8095180207e45ff8d651afa1fc47ca4c01907a00844064bff8a5a07e42a98d651afa1fcc7ca4ba59d76067c7264959853e0a7413c834106620814149875b0e560c7c00686030cf60ff41ca838b012a0f244ac8853105620346ba85550476010c76386531c992566010884b107a210e03f8d748eb7210c01083fd10251cae5ff818700420ff4406460989ee15f42b5460789ee15f42b3448588ee12122ffc31f0fc109e614e829f106a05bc14c88bf0526230c18f833906820cc426083ef119609e41fe83f507f6231c46a86850b1a176446784610bfe08ec46245ff85760af431a81030c2a278c468458d91aa201c465800d09ee23842b3854f040a22ec04a807f0e5635ba13cc29d053e13041f788cb08ee0a6445f829311860c7c1a083310c1609e4102867b117623842aa88bb119600341fe8807012a01fc6bd826d1b6509e6284883502de230c00884f706720cc42a5857d0ad6235480980e50d0a0ff40b088070576088c5bb88c50ece09e2264c01101d1130623b82c487971d6c1e5431f863e1824242c3ef05890c7e2ff860909f613c414e829906621634162831f119612ec25a84af11c2233c46886770c5217242058459070610da18fc6090b1a0b1426484c7098217fc2cd8299052609dc1988485126224dc25d84af12a2250433b831f0c521854499894d05ea0b3c32787df159e0ff410f880e890b0a4c2ff858d0c120b1414f82990c0e25641fe848492b3008442984bb095e0ff4409882b104208ec18f881490a70ff440c46078022002400688431082212c25d84af10ba214c18f823b01a9163614f858d1812181c4248609099921be6e1819b1b99181e14f829d106a0a644208009001a0ce41a083af0c0e16c44268c0103c620dc037817b02a22de467e46078ff20ce41a088590c0e078c41b4607875e002400681d102f6014c2a2806f1a2d163660485ff0c120a7414c829306720d042c688c3117e232c40383e50c0e078445b82d1099a231c029886f0b6223742a28d1f04da351a437c8bf119a054423280cb094221945d287b08c0f0a742c68c090c12181c26688c68c0f0024006833906820ebc4ac458d90de302430386090012003414c8339068200842c684cd12b3078c037458d901e0784405817b0b1a205c1e0c3f507811636405858d1046150c740819b1c9521be60484848aef257c4a0823b12ed121660385ff0c0e182414e8299052609dc19c83410aee16c424288c3183622fa242c485183630bc4ac80cb191606646424485901e24dc614893b07ca087c6438465019203dc43686d502a21aac24245778b36002400682c507ea0fec0f1806f02a215dc6148cac8aef306c4aa881312ce21bc4b189e7018e14fc2bb4c15917e237446388d5116e219429f89291829306e617826d183632a2617cc9b049e321a3afcc9d1952328413684411f5a1d7a614c931117e155c13681991951306e127826d1921305e0cc8c8682830b4c0a04c15818e15da609c8bb02f6238a606c0cb018e21ea604c6091805301e3048009053a0a7c01b8c0387fa0b12600c04d03c2054441b805510592ffe41a818710792fee0ad8bfb0cd12fb634282210e612f9e25c84bf13852f6e2d082850be92f5e1848f6a906700440068261061620ca2ddc5bb0acd2ec627d801117612f560f5812504092ef6148831504e92ec6238853c975300440738f7101d92e760cb81749733007c01088bf172f147c0d643e987d2129c04f8651208e1b025c3c183207e0d8a5bdc3ed00dd2de606680cb1059289e51388e496e3275c4d985a112992cee27d84f104be0a5c61f4b37802200240068977020e224a59ac22d0351047e08f8166965b0b8c15e4b0d9d1a094c6e74ad1930a15544884aaf88aa0f324fcc9f91a11))) (q (q (ReplayFast.packedGroup 6 0x23844db890917462542684c3d1058927be771812713dd1f964cd8997060e0ab43f287eb208e1bc40d7815b10ee040c7f64cfd894e12a44444ced9146266c463893511de05ac5f383070502086460f4b37966e042c08288aa99c31a1434189ca982f0c34096816695c70c2413a487986360262437cc1715c621ba435c88d10d6135443c47d788ee0e8a215c4a30855079e0f38467208603d2356c6ad04811d1e3eb8f9286c7005c795417982f21d1c1b14cb399da076c6b64a999532094c1288cfc995b176c581413f8c4e04fa5b2c59708392d76113831104092cbe7d38f5f11cd2bce0218b5c801700e45874005801600143c7c5050f1d2b8e0cb819f1bb52a061298e7e94ff067c50f40eb81d603a406081668e6b1cd457982cb165d1cd616c82d5059e2b8a169c2d305061cd24f8c17102da27c253eca8114fa128c2528a7e94fb2a0453e84ab16c92a0625084a709522a02653c359011a0f5a650c08b1eed327611b900a94530ba45144c8f92a224dc44c84d51215304e609817b1122242447884d586061352646c0c7019224ea645c235035532162fe82c4982f322c60b8c84990f0cec0a84c1f8cfe307a632c47b053e1842629cd67032e31e2626ce4f1966067c75e4c3f986a2e946584c35832e066466c4c339e8238042128f38985f32e4646842919c12f066e582511bf92e9e0bd87e11a2a066c6874ba382f62a2a54cca991a352e7e4fe8d328b8b19fc17d85c51f512d6e18386689403280424f4a6f87ee0b124fcc19914dd20fe39f8457142620fc4fc4b1588663e2257ac35309d10c3e18786788e9f07ac3a744f389d613cc2e34af187de0ff404949f988e201745cf479d983227e43ce4aef80361c6427d805695db24942f24aeb989e2ba648f82c495cf14c4265856f04560822572c359197d029e02380a695c31b5c553870295b316641ad8fdc9597136c1eb4ac782a610fc076445188a22af620c8c4f18ad1f66615819715150cb610c82d1065910ae32787d9085516e601885b88e9f0b743a74a9187da0b1252cc3950589294e1ac84fe945f11cc6d04a2d84a62e8c61c4a09865e0cec10141cf8086073a3aec75d0ec63e5c3da49f985c20542473c1f71fa51b06360818a817308cc05c47b184da2f023d5c27904e21792094c0910252026239cc26d18991c7601b83fd07451b960cc826d14dd0d8e21f8c6506c50d860cb83608c37114c30d46e396b6169a36fc45508a63be2360c07f0045179e05680928b7308a458a45ab896e314a2b1c235051e0b0a28ac66f0a6215a2032c16f094a032403244d5897e02042aa8bfc898f3f6c38e81fc89870a6c0d4449f89560b6c0a2443d85fe12f40af43c38a0a164c5d34371863219da1a5c24f04a6385a0d8c197029b09b453c414788d60b120a1c3090d7904365bb8371108d03e60078aca81a70a7416140bf846a14742c3409d850a17e2033c5b10c25014617682e900ce30d405f806705d20bb447282ef14b20b8c57188e706720b1c19780d301f2131c1fa83ef07f62b945738aef00a2053425d84b5095e088c3728af515d62bb4355862909aa048c2ef8af100ee2b8413f809d05ea1eaa07cca59021a2ba425281430d0a03e20a1c3df02861ec2069ca5901f227e419c84db0202007c1638ae301a6050e02883f515c9034e1118ae9094a0f7c47380a30d823f5c0a28103020a042c5488aed01b6034c80a410d95d2129426d88e511ce130c231846508ba2bc45168aeb07ea0fbc1fe83fb09aa2b945738a0915de2bd417d854f021a28bc08280db1521043636f86e51fde1d9c7ed8b770b9a142430840bf80ce0bb417480bf01f30fec57740bf80ce0fd417682e9017e2bb4033810d095e03e2086c2ed05d22b941718ae305de296405f8aed0216127c342806707be05b4163810d15e230fc5488147141201440a181451ffa2baa0a3c3fd00cd050e342816d00a205147eb873901b6119c516410d80ce136c19c85b10c26136c1ca843c817f019c26d82ef05da0ba452c80bf15e2043432a862915ea0fd457284a902862bac2058438821b019c1fa82ed05d202fc1778a5915ca12a432b85ab0b722b1c17682e915e21a1403383df11ca0b8c57188e7058e0cbc575814315ea19e408b867714a615842b18ae715b212d417b8217187e043454880d91459050e22f868500ce0f7c17782ed05d229640b682e315c60bec2e784b72032153c07cc3ef15cd02fe2d886570672019c26d8c4b0b62184c17682e911ca239c31685151fd1019e17682e905de296464382c505d20bb405f8a0905de29641718ae3058e0cec197845b08ee11e46478af1145a0a2c0a1807700ce179c07c804d00a21b5457286ab108e2bbc80583990785050e04e81430dc6068407a409d820630ca033c2e905da11e4516847715e20a2c2358aeb05de296464782e315c60ce4163833b00ee051c04e8ca102860d2c0818aed00ce12dc57a86290929051e23c8a2d00422af400f8c8f028e1b94355812315de14740d840bf85de0bb41748a5905c62b8c163833b065e30bc51682c508b611dc2358c8f15e22bac1458c9d003e02fc026814719431b8c0d0820a993b0a2c34187350bce040c082804d18662a4405f808b00662b6455e82f70426068a648c2f902b928be0a2814300a227e45178a08991f11c423c89f8987f0bb417182e915c6) (ReplayFast.packedGroup 6 0x282448e402980b600bc4e1830717ce00a427d801109ee18545d480ed01ce24741488ae30c7625d415781b502b623dc37882310fd626f42a8866a843324b42e78926814326142e78980805f028402d8be7005213ec00884f70c2a2ea407680e705222b8c13a863b05e60cbc19981e304c60cf40178a29043224ca017c33d02d6091410c891111d6084416883e1055a307c3f582810de2231459e81a9005e20521f0c9110a962b442a88971172225f210cc67f02d60abc0ad8c0f0de21fac33583e113d208621f0c54b036a15542a888f1172223f219ec3e11309098e13184e50b9e0cf44c244e5930206d449344d589aa093c1288de689ab2ecc6e3447597822a041278bc085f725442e7894884c724242e78900848f173c2e989688327276c2ea896482af00440a2c47901cd050e1ff8566824301143dd40a18022028401481211e5239d40ec87e2824300a473a824f1be9028613280ec80b7016c45388b50cfe22a425b802909f60044004800d09ee18545d480ed01ce2254132829108ea0c14571863b0c86224c625847d115e173c22f85ab0fce1fb47fc876d0886101c3b28729047e0a1416485f51822094456781ef1ca1016e01484fb002213dc090805b0142190a090c02909f613dc31d8011014302845eb80ec81430044073405b802222a445a8009001a1854317889305f6016c45785cf0b561f9c7fc8bdb1132039c20f8b3a80b728a444c8011001a0024317889300b608ec44d405b80220034004862f112609e4014827517520cbc199889503c606d44484029805212147ff40299ffe098c514827909f617a42e68011001a13dc30a80290c860b8c18482bb0206039c23d82c50142026402d8c8f02d62f9c3f289a5125a0c0c040815b181e1bc409088e10502050c118890918262edc1964143850226944968081060613dc2b7872b09ca09246b7412189ee15bc18482c3041e050c2b189090e560b445e384d51add016e006809909ee15bc18482c3115622a445a88a5113212b444a805b060a155444781430ac608cc44888ad10060b440b8807f0232091c6b740a1801a04843ac80930996081a02dc8a5116a0f7c107800d09ee15bc04c8895060a155433487e90d560ff4401807f014235bc0cb8d7a80533ffc1318a2909f617a42e680110012003427b86150c5e00a41798333062215bc04c805b112622a445a88a51132225425b86690aaa1fa43b38145111e084c2e28bc503ea30820a2c2790356142428d82a91159016e13c805b0a3e06aa02dcbe702d613dc2b78a2900b61fdc4c289a512a223844968213010205147d48c0f1922040c0828805111905165db8bb9178e05ec0e0815680b705ac33f8b5b0fd63fbc378805b043202042aa81451ade35ec49988c50492064c26ac2470e61086648588bb0f32088410c89230462238a0a2c081055e324202dc971126e232c48b82131f5100a6131862f1ffe28a413c84fb0bd2173430a8145005205ac5f3805b0e8219fc1838b5b0fd63fbc378815f00ee2b9c103886b191e0bbc161820f0f3213544b88fa911951e664888fa911751d064c28951111a238417c82c905de0a0427282310eb20f82272c9a502d6132c4e98bed181e057c03b8081040e24b202dc02904c63ffc13c861500b6261444682ef058608b411383e192120cf60da892c80b72f9c27d85e90b9a1f941838b5b02061fac378815f00ee0a9c402886a80533ffc1318a2904f213ec2f485cd002200240068615112622a445a885f114a226417d84b705de19a41618fef0052223c116822709ca2242014c20f0cfe0bec7d481710052016c40182371159051600884fb0bd23ffc07382630c5e1734004800d0c2a051445184b707c20cf42e68615060e2d6c08287eb12e21bc426a815f122201dc573820687c318542e688a3096e00440738fff09f617a4004800d0fca0cf644982fb0cd21fa435588a5001a24943cc801f0062223c401809307ca087c5738207014201fc44a414584c618bc7ff82790022003409d812f01ce11ec4e188b5134a051422e89b70b62019c3a08924828b18bc4c2810505f20b3427d85e9138612e40ad86eb1fae303c3fb816d04ca13344cd84a907c22eac0a28737007e0cf45f748a3915225d408287e4824f049c7f642639ffe0044073847b099a13ec2f484f70c760c2431c85cd0c2a27bc131833b0576040c09388a31a2a1f94484888d0a9a2772451c8a313361f965f3830717f5098e27b8fff04f213ec31d863904c6343a2a2c5430a8a273a2d6ca1d1619098e27d85e909ee18ec18482630a9608147ff801101ce11ec16285ad0b0e0fbc395c72b1f5e15542a989d28b5b284c00880e704f217ec2d6426389ee3ffc13c84fb0c7618e42f4830913de0044073847b0012003430a82630fca123450982bb05c201cc67685ad0c2533b627b84fb0c7617a41848639091a0aec19d8fff0022039c23d82c51426173400684330ee608141fe8091090a0ed46768895101a01f448b4ced99da01ec03f88a4876b36b467b83b51b0933b6401882b09aa214a3f2c7e51ffe0044073847b124a2efe1cb82c48fcb3ffc27b84fb0c7617a400880e708f613c43f2874f177d1f967ff801101ce11ec13c8613058a0eb61cf892484c709e445188ef132e2f9c16c87e50b360eb41318cec9a2b2244459854d10bd343e15b84909747)) (q (ReplayFast.packedGroup 6 0x272c411845f02e2136458382b5134223f425a83f51322278c2c489c5023a220a26cc4f700b50cf620084db0c2213dc19e805b056a0fd448088250012264c80e849180a6150c53b840f9a8e110469e440189ee0fcc7ef856a867b09d419e850b0802174c00484f707de0fd42b58203056a089c45b901d100e231c02985431a8d100650288c2867b09d42a583df09ee0cf44098b770f4e3fe402d845f0406282415a822711d2230c14488970bf2166c12d893102f639e42208e5e867b117c13f85d31b523afc2fb81f50f8a1d9c5bb840f101a083c101426b99c20044074895b137e09ac50288ce84d709fc4de854b07be13dc2858221081e016c3d290470f5e00a4585831b04060ad411488f7103e09ac4ba81dd85ea0772135c0290c2a18ac08d89c110fe15041f341f189b61844014831b04ea37fc2a583df00ee0f4405781ab05860b1c23f8b6d0116136419e895b137e233c4de881f04fe07c428585ab02e209aa19ecce10aaa0cf44b289a31396209425a8491080109ae1358fd4892305c4110827b13460f7c1e5826b0d4510062c18eb302e2088413d819b108e09a4363433d87be100419e89570b8a2682200c2891026208c2e9850b0442317c5068ebe867b0fd419e89550b8a264219ec171096a117c1ef861509ca179c3148491080218bc2e98963067a259a317c45f064a110c253876b139e1ef444b45e792be27142e2c5d30b57142c2c1cebf1d0e158e0cb810c8aab33841ef861511b2232c46a880708be12d40b883f5118e0cf446e84e50c522342272ca1709362dd226cc1610051135e00f810c88ff0f4400684f7012a0ffc2b540af87a200340ff80af01290f864de881f13822ddc43f87a5208e06ba1edc57d09e214841cf81a886df003411381a90bce080a1a5c22704090cf625386850a7e3e7c328431d863a225403f8802863b020403e880c85f309e428d8c8a8277226c44a818707fa0fbc40188431149041627b86710586160402dc3ef0ad500be006809107e60262014c33d00b6136c1ef802f005213ec00884f109ee185407680e7062a0a4413a866f0bb6041420e82f90c8204ec7ad86810b860c7445589c7128205ac25c845f13a21f1c3c084a3087226a218ec4db07be127418e836f08be11741a5436f82d6127425686810ef2308c7fc834b13a210e449d434b887226ba18ec8af1132117c16a89d10b3e2c9a17cc3150c2a18ac1f783f504c60fec1f0800d002204e41ef83fd05f2117c4e388af1302249c4d189cb021e154c71842f999c2003404c801102720c744558977133e27144108921131e0be42a9807d1836367c2d984a10f190c760068099063a22944568803112a0ca62a9807f1b2d0c760b5831d12e2261c08782f909362e0218ec16b063a244448a810f00550c760b5830301020dbc6b0847f1b2104ee26d83df09f613c427b86411392275c7ad868308be170c1fa88b302d6265c24d8c23087226ca082c029002203b418a80e7052209d42ed833d00b600bc00686150c5218d4082834b06520c7409d84d68653136c266431d89b2004407680e705220f7c18e88b3136622244eb899702d612e42508fc50d061de44a68ff917b50c7626c831d07de0f8218ec01101da039c14883df063a040c248431d89f613c42e080110012003418e8fc51fce04bc03989eb10cd0c761ed831d02d60ca445788a7113227442ce8b2689b3117c22e89ae87c312e425a88a4863b1a041ed84d90ef21e043578ff90fba0c7445789d111310c760ad831d05f227dc32743db8946129c4c4434b89b613ec00884f1001a12440978a6d0871041601486350c520044076831501ce0a4413a85db067a016c01786150802318c509810506960f6c42f888902d612e4442868309b60f7c221876b0e6e129c266887687b7004427d800909e2003453684df02961d5405983bb0bdd0d2e004800d08be22141fe83f50bde052a082c3df00220d2c1ed84b9020a0be40ad86eb0dda411c3b6844308be275c0d784df0b360e5c3aa43db82da0f7c45788b30d06117c2558325096a0fbc452434b82da22744c0898309721a0c22f84ab06490cf601480110b9a03b45de80e6863f16740ac4263801a081410382290125055e5d882c4816f11e4162402f805e016e0ab82c4805f00a400880ed062a039c14882750cde00bc18a82750bb6098c48e800d016e06a446782a30b0e016c578833c85470fec38240b7923a02dc15188cf063e0cf42c18704867b0b440fa81f917490b46168819b033e359218fc00d015e0242168cd6b032e35da151c33b123a22a4004800d0ac608cc11689bd103e024447b83f500f62634037854300a633d205bc91d189e0994454800d016e0644119881f012201ec63b83db18f502de48e805b0b06161202dc8cf137e13c44de85210a1633640fb8cae805f22a4014801101da0c54073829104ea19bc131891d0606176c4df8615016e25d431586350e9e27044dc893f093a0b542cf84b300b60a1401740b7803e0f7c4df8683115205ac15082f9055e0a8c0da88f7189224fc14282d10586083c05b86a3103e1aac61442d1927e26fc27d801109e2003417682eb1382170c097859f06963702131c00d15e2081a0f8c2130442247418f89bc805f1a040b5864f0fa61f7c6078acf02ba083c03b81f1005d016e081810705760b8443f402f8586) (ReplayFast.packedGroup 6 0xc9a01ac2cb0c5213ec02d85e5145218ac13c83fb0cde00a418d8c4f0c2a0bbc16183e7040e2c2c1ee81030aee095c3428035045e0ebc135806908c612440b883e113c60ca448e845d12351246409823b1029118e49f880f126a24ec22e840f82e2278a01ac05b0cde0fec16584fb0bca0f9c0148207006a09e418d82ef058608e405a815087cf00a4165816110090ebe2d8865c8597016c337802906360b2c17a8b0b075e0f9c054814a87cf002400683e700de052a1f3c00d07da02541edcf8b04090ebe0148a3105eb13ec27b811d05e90b2e004800d07ea0b2c0f283fd00d90eb602a881683e315140f842d99a3e345c0cb8c70859700241fd83f5001a01cc1fe82ab05960b643ff42cb801a0aac004807300aa0b2c00682ab00aa00240398b9f001a0aac004807311fa14fc699405593ce015440542db815a040201ac011172e00d4074421b83ca086c16cc86700a62e7a10dc1e513ce086c165cb9f1209086e0f2821b00ee081c58581030a9a23c403f88e285570024006806d03ca205c43b8c2713ce2e7a10dc1e513ce33f416d821b11d60abc155421b843615141f442bf83ca203440a81b510150aae47e886713ce14320eec2331441028e0518223042a248a0d7c4fb0f550276115820480b70fec014831b1bfe06bc1a084f7013a01dc02d409d835e09e404e8339068207740f1890083bb06bc13c809d139607740148dff0a9608741fa8992843b014c2a182be813b07740b881af04f23384014831b1bfe037c19c834107be0044004800d043a1eb43b382ab05b20ebc1d6807707a20f9c04e845f18c62e8431481e300de053c67e840e813b06bc0ee821d0f5a0aac16c83ad00ee0f9c0148dff07a20ebc3b3827919c20c6c06f809d06720d0462784db07be002400683db08c60134037812303a20b2a231c3af02e2078432e8491094e103e3bd84b511e22684029812287cf0ce41a089bd0246013402981e111ed0f6e22f84630872269a1d6c029063637fc0d7834109ee016e101805a85b308740d7833906820eb43d2904700520c6c6ff80df013a06bc19c861507ea0b6217ac11b0c810b660e88009001a2644037865d132e150416c83e70ca221dc24e8f79131d0876014831b1bfe037c04e81af06720d0410e82f5075b078c1fa88ee85eb0ce42a583df05ea266432e83f5132d0bd61fa8990843b07740d78029063637fc06f809d06720d042a583df0012003430a83af05ea074410d8053043a01bc3ed865d0d56151404f81111a3e01dc0fa820312450bd619c83410596044429f81e30cba2412165c3390682078c47e421d875e002400681d100a601bc32e85450222345c4e781d5094e19420f8c8fd0a7e24120eec1af00520c6c6ff80df013a0ce41a0861503ba078c40541dd84f2209441183390a960f7c0ee865d104d07762a082d913321e94823864d0b3e097c40740df87fe155204ec3fb0b3606bc13c827706720d040148dff0a960f7c00881e3013a207c41188251016117c10e80df0a16201c147849e81bf13742fc409d835e0eb400884fb0c52107401480df04f2166c26d84f1013a148414a839517c102760d78011005237fc0f8854b06720d040f182cb02e2004427d841d04f2338413b8c4f013a103c22f83db03ba258c4be88fd128a174c16482f504361ac20eec2cb04ee09e4207845f19c212b42e985f50f8a1f243b3811109ca23940ee893289cb088c0b884e511d60b2417a8ace89cb08ec2a183f512dd12b600888c3093f0a6c074440f92ca260411d894887b70edc12bc96312fa08ec4a2409d86720d040f1828f05221d6c04e88d511fa251442a817b0042327a04ec28f06720d040f1827904ee152c12b83b71292260448082c902f602721dbc45f0a160edc2fc425784f22364468845f095a05c413c8ce10a960f7c27b8256813b0a3c148875b02e213dc13c8ce104ee152c1ef809d11b2234422f84ad04af0fbc2b588cb20260fd403b84e5118d027604e885708c2008412b875f1935027622f850b013a0ede1db8b76859705c413c83df137e26f44ba88f704460b2c1ed893f0476256c1478291119e1d6c428850b02f6008465143db84f226fc13b828d052a256c46782f50a163f521d6c1af04f213ec00884f10b8607c6146829701d106be0148dff0636004413a81f1035e2c2c07480af075a0f6a15cc7ff1402209a0d7c3f5005237fc0f8831b0afa1554004800d035e074c16182eb1431074e11282b8835f00a46ff81f103a60c6c2be8555001240740d7811d190e19821f0c95512de08ec49a432791fa23e447788f30d0a126c3b441af805237fc0f881d30b360c6c26c81ae85e315f42788521044e0ae61f7860883a715f426d84f109ee183c29083db07de089c2b541af80120034039857d18c6040c01485550a12152c62783df0c2a0f8424881d3035e21dc3ff88671142103a0d7ca01035e279c3ed82b91045074e081857d0a12152c26d8615041e0c9c16182b707b60bc430785b714fa193c3ed87dd0ece1b9c2c1849f13ce074c405458391062ddc3ff455589ee0fcc200808b0ad51366008800d01be18a409b4491939e209c4cb84911209103e53b8053081d0cf64a6893511ca1534436426b92ae25c411d893683e30fec0088029063609d40f880e91616318c08184db0c2237fc62783df0c2a33841358401067a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c0ac43b3801213dc2b58705011600dc03585ad0cfa21bc238833d96f23034426406b801a002403588e510da22fc4a2894d101e013c2a082d8817b1324138802b005209e426482c50206002414683390682078c19884fb09e2003427b861502c2080c1d9867b09b215ac2e1900b07420e6405e892f077a015454c833c876700ac014827909920b14146833909f613c41d3c0690cba0dce23885c6861b0044096c28f01d102d619e85c3153100ae1fd802a80d30ce419884fb09ee18ec31c812d0575019e27d84f70c760c341d9402b87fa00aa02dcc3f016a39340cd8e82805700a4015805b07b609e426d84fb00d2142430885e90626019c1f783b280cf0fd4014802b09b6016c13c80690a12184c27d86110bd20c4c06c83db189e28a4033865505860e9c0b0820707ba0dca1d3c02b005213f427d801109ee371480a864286e700242788373001a1cac04a83a702ce1d6c08c822d00d601541dbcd03075e289a1d9c4fb001a13dc31d8639025a305c6e28095064f0cec102406987ea01a211cc32f16a101a6014802b00b60f6c13c84db09f601a42f4860f04720adc19343af9a3207646a1432783ca01545cf84fb0bd2242447b88fd11d217546a683b30a9e0edc4784055864e015447742b789f613dc08c814f0caa0b8431d423980120034037806d05d604640f18333044a0ebc0b34069805600a4004800d00d2079403682eb2036046627d84f7023a046c321406980b600a4189802b07b613f427d8011001a13dc1f78069012a0584102833b1fc618ec321865d0b624052034c3ef00560f6c103872b00d20e7c78e406980520c4c0b38c630056016c1ed82070e5609e406c82750b9a136c1ef84fb09ee18545cb823905860adc163863b14520bbc32a861308720e545d1846112b201a43f0828118021f6418289f1103626b408c899c80d324fc4a284b700d111862c688be87b713dc1ed405b805613dc02d83db87de159a02dc02b005213ec2f0805b048e064c1fe8f2f07de1cac18b8a15014e1c141fa8f210012003403783db0ae2208c4c888fd00a627f21edce8f1d86351c0cc83da881f268c28589a087b7075c59743b7811e081a1d9c90911fa1544471424786263daa0c9c247032626fa02dc3fd00b50d2e18b8b7e80b713ec01585e10052004402d822101d1091e12389c30ba2256a110c3131c35029e18b834a80d31a2c333405b89f600ac2f084f70eb60fbc2b380a700b6238446a88cf1196173c2a78f2e80b700ac3ad83ef014e1c1427d85e100d2274c4de882310aa173c10f802100b632a40cc8cb480d300ac3ad83ef014e13dc2b3870509f61784110850b076e016c42e80690766212a02dc02100b50ede415881f10a6173c1d9c54f1e85029e27b85670e0a276c4e5882510ae23644d180210a9e02d2034c85110ba173c42b405b99b600ac02d882b0b9e207a02dccaf19b6155c1ef802900b626f44ad831304ea0ecc13781f51239016e6278cc100560f7c014824708820c4c1378cd500ee318c0b3402b80520c6c02d866f014e00ac0348b0a83cf0a2c0f340b5994a30d46584069801a0ff41ed83ae805700a40b0802a806b142c270402b814e00a417a82ef023a046c631810307f6016c01a85db0cde173418d8c4f09b60f7c00484f1040e03641ee81af058602d411780690e8608b438283a706e610e400484f106e613dc30a859b18aa0794026802b1096206420788ca80571c1467082bf076e209440b881f1046208440787f908ce12d42858bdd00550ede207885110ae215441e82890aa60eda207c2870042028c3618ff90342131407b8461137d0afe46c8807106a231c4688467081d02d6053802905ea0bbc18d805b035e0b0c63180350bb6136c27d800909e20afc05a901d0776197412c8be0857f029c014821b96520bd2053c05b006a176c13283fb0cde00a4006861507fa029c10d83f505460e7c1478b5d07de2cd404a834716160b2c15582bf03e201541508d9500e2347a165c011001a124210dc0a703ca0b2c05383fd006a0fec02d802907ea086a248c6290c5604da10dc5db0cde0c6c1ef8011001a18541f7839704e2086c102809516160adc09b8629057d086e06c81ad09e200241b98615041e0cec11c820700ee05847f1821b0cba16f41948993102e231c4248463804209ba194c1ad00aa0b6c194886f173e0f9e43388e5018e20da194c8d50a8622da16dcd0b05b20abc462421b855607c402a821b05b2201a165c3fd00b600d42ed83fb0cde00a462784db001a18541f783f5074e09c406c875b16ba06ac04a833b045a2c2c0818c630596317432e833d055607c42d642cb89f613c40f58be080ab0c9c02a8866857f0aac10d82be814f0ff4004800d07ea01b201ac05b0052136c27d8011001a179413c82cb0c5218ac01a8137161603a416d80290636004400682cb0c5218ac01a8137161613ec02d85e5145219bc0538329142a0ebe1f7809486530eb419483ed04d50eb647488eb04762392194c00d001201ac1938b9e82db0abc4bb40a780520c6c008800d059618a43158035026e03a458584fb00b61794514827907f619bc26d83df00120f1404a8205142a0cec05383af02020e7c1fa86130b36076c0b64327864e013c1d643278ffe014c43b41db973e076c4944257953e075c0ec8d0082db23dc4338a2702da) (ReplayFast.packedGroup 6 0x2dbc06b82c30b3615ac32a8a09024605840a58055182a0b640348c6e82b30794014846b058a0fd41fd83bf001a13dc2b3803300ce0254395814100aa0464177814e8283079467b83af066a3482034c279001200a406d81250352079423582c507ea0fec18d8b6f058619540348122809f00a406d84f7001a0efc23582c507ea0fec27d8009009e09e45148c4900de07ac7dc825900aa0cbc16e863b01ae04942b581a918de048c504816105b601a633e81f100d1049623582c50e260e7c0d5404f809e00a423582c507ea0efc004800d024a01bc11c82e5045e059a092c04f005213dc1df846b058a0fec27d84f1024a159c18d825f028217042a38c5b18a905060f2802908d60b141fa804f09ee0efc06d83fb024a159c0a5805504be132c27d80110b7a18a420d849108b20a541c6838b024603cc637830d0192219401087fe824b00a400683bf024a2f5404a4125824a059a027c16102c6040c01480db09ee00341df846b058a0fd41fd83df09f60024278861504be07ac2cd820305ca15ac0378fb900aa050428b85c1046e013c33d828b08ce173422a85f513da0aac3df835d03e233f41dc414189ee15ac165872b1a69048e0f28837106a212405587f881eb0cf421c886c81e721bc12b88b681af176433d40ab80a627f416c40698042205a032c2bf1195013e42c8a01105900ce18b82048057038c014c02b058a11dc0148069006610b47b2802b074e0b12019c02b058a2ec4014842100ca13ec034802b058a0ecc00883d90bca036458585cd01e600cc42b824500ee13ec2788471109a171c5ed85a10f8a06bc35580ab16ba02fc41e88550aa6212c04687f9108e048c00f804d166a052c02740ab90ae11c442685a1048a13c427d85c7106a05041cc839b0fc2313453f819b1d0900ce122802900ca13ec034802b058a0ecc00883d90bca036458580770b9a116c00484f10506315c2e3803301ae007c1d0839b006e03dc055834b2082161c0ac87c7135a26bc44b88cc81af01a401582c500ca00a41d985cd161601dc00883d909f6179406c8c57006613dc06b84990679035e141845b01ea41043e380d717b617dc466850910dd035e12284f109f6171c4d788d902820e6443740338506116c05f8033035206b459a833b0466142480d833d01ea079c3688fd701ad00ce141845b003e00cc1d080f703561b4436a9041067608b47eb86ab0f8e406c19e80d717b626b4423881a81af26bc44288251202129406b40f380521084034802b058a0ecc00883d901e611c4248893a81e700a4210806509f601a401582c5076600441ec85e501b2173420f8491129221040798b5d121612740d5833b045a371447281b51265127628483a103ce06a4646833b203621b2079c069002200a401582c5076610841ec8491063613ec2f280d9108213c42e388bf093e12741cc8705013a03ca24fc009073600dc1a580f2893b019427d84f710de32344368499a03620141708b4c87b311ec2ed80e880cb0194015802902c20f5c014816102c6019401582c500d20044575847704ea10b41ec449189f613c412f82590caa1702027c82d106e013c3fc43a982e205bc3fc422f801a08bc112809480cb00a40b0806486e7003427b81ff1815019601582c508f2019211bc9d714022212032c06504be0044014842101d201a418d82750bb6019401584fb09e2315c2e082cb05de0962032c42100d200a418d801101d209d42ed802b058a13ec2788373084201a4014831b002203a413a866f040e176c2e6838118c600ac162845b08e208dc03283a9133a246c4d68553035e09441298dd08753081c1d489a31096245c2d080cb035e07e46ad43a988ea13541d481af084a09446e843a9878e1b646b4406599c224fc4a48841127624dc4a2828b02de12d41f1806510da04744a0831f8932308a11bc009017e0c7c01b83a1046e162a18fc0bf08e2081c1d4858507320c7a230c8bf0cfa16b2210c02b058a108423b8ffe88730cf46468840884300a401582c500d20ece7b283a78022247a034c02b016e01a218fc0f302b21f84186c84d119a008440d42d79292210445f88e5127621b43ec82d70f0506be705824f1d2505666158141106a236445d80cb0b4207dc705414198562a2c3ec81990fc20e8450f40f388e222fc485893b0fb22a2c615819903ee30cc1d08c2e817b07d42108d8281771c1405d88cd135e246c4d6850b143e39240fa8d6a81772a2c6158a1f0db206640fa88ba80d301a419c8029017a197417a901a80d30ce413c802b005213ec27884c9051a0b141d3806909920a341868341005600a430a80bd0176156c5c840bb858a11c419c865d08b60d040f1827904ee02ec472894910da22fc4a6893b128a0b5c285831e817709e438283390cba0d040f18277001216b433e833d10de007c01b808d01762c2c026810302b203cc3688fd70282221444188890b3e1b120acc855106e150442c40bd80560b14264828d04f213ec278837280d313241468279005613ec278806918ae171a034c029067202f46e284c9051a0c341a081e304f209dc01584fb09ee185432e806916160b140d7845b17f20ecc805850907420e640ab847102b22524436894d0e6a24ec18fc4a5063d056619c865d0682078c2d685ff0fc205643ec8a8b03b222da0acc27904ee21ec4d989af0956)) (q (ReplayFast.packedGroup 6 0x13dc006854b005600241ef83fb0996159c2b58671202628247ef827500de064444888f111d212f41e5806505fe1bbc02a815d0206053a0c8ccb303ae076467a40ab8012003403788bb11c62454055880c80d713dc0f6806900d605662b5812787f60b12035c06b058902d63958d9680f309642e3406b801a00ac0f68069013201e402683f50012003403583fd00dd01ae03d81911b2e0e5c1ca806b03ee02d458f8d7880f307b4015802900f20b141df80bf89ee15ac1ff811880f307e403c40af9b2e01e60fa8eae80a700a41df8079005605640f682c5005e013409380290012003403683f5023201bc6cb80af0aa623c44298053130d01e60158159058a013409381af017e01e20c8c07b122623bc1da816783ee35d203cc1ed005e0644004800d115a23f43f9899102ce0fcc03780791045059e4d0808102cd06be0f6802f15aa0fdc1fc88fd0232059e489807a82b301340ac812700560b141fe816682db05b477983c71e4905b64898d6c82cf00bc44a88e302ce2b5408c89131ad1059e40687ef11c60644004800d00de245403cc053075e014c4fe8cf51a3e01e45a94159824e00ac006820702872bc4162412780520efc093413b855e3d8a093c12700560b1427b85670ade003409a86072026322a082c10516e216744a4413587a2050c04f4127805600a433882c509ee049c2c08227077e15aa093c00d09ee0efc235806d058a024c1fd8b30824b2264472880f128a24dc49a807d043904162d18b7081e70fc42b740d7897e057a057c1f903ee33ba051c1f71b0901ee03d8d6e809b00a4026806d88d6300a035c1f718ed0136014846b00da08c4176804d00d62e1427b85690c3a074c0f1407b83ee3592035c029077e0134284806d05da08c4015800d0126081c08c806b0e5635bc6bd823903c62adc1a0822d021209d46d9826d1026258c2b188c280d701b4162804d05da08c41cf806b00522cd4382823901ad01ae1a081e2809b01b4176804d045a078a026c23901e601ec034802b015e0b14006800903ca2854036823105da00dc035872b003e00ac048804d005218541ef80dd0276041435f80a3101a214c4098187063a35d2082cfef181e0ab44b489a5063a10f2035c009001a01ac16283f5068903ce03682ed046207940158009001a13dc11c809f056a15ac2b4806b0c3a0fb41a2409f9a12024a03dc06d05da08c40f2804d100e2e1446a83eb044600ac4478615117601ec04f86bf1fde303c079862b0c52231446884b3021e3eda079cfb5055a238205acd7703ee3692036c1e500120034162806d07ee25e45ef40af801a024c103805b01e60b440578c75033231da036c12503ca08e416283df009a00ac0148009001a185403682eb03c6083c1a0822d044a041409380d71f8a02d2093c4fb09ee18e4093863a816b0564006809109f613c438285c3016a059c0d78135132624d4285816c835f338445689cb104625144e7816b06060a2404f82d50d8d04d627d84f10b8604d44a689490a7e142c6d1413582da142c412813513ad05b66b582511b4d059e48589231256203409a8914816b13ec27885c3063a02d41df80f2816b1c141df80b4820b00340f2800900da0bac0f1822506820b1427b81050ad1056644788071176237446388d5117e01ec09ac2d50a7e0fa2092c6f50051048e22582c4823b0d040804119863a229440c807b122d042e44e881500f62442079c31d03f2245a05ac937081e2e6474140af85a231fa035c02b002200343158629027101a61df8028805700a4235802a80cf09b473d402b980600aa032ccef04da33e2027c4fb09e2170412f402b80560584081804f00520464057806909ee0efc23582c507ea0fec27d84f10c2a079402a80650ad6050439582cb0169019608c802908d60b141fa80af03ca0154015816102c6040c004804f01b6019c1fd806919c20efc27d84f109ee185410382030996159c178822709b21c4c07980650b8601ac5d383e68057046403380af005211ac1628069009e036c27b800d077e0fd401584fb021637143208643161602546238055173e0eb2085c00908d60b141fa83fb09f613c419d8339024a06a415181e500aa03cc1f3810b05c6170c0358ba708c1042e4f581e5065205b443b810b12dd0466057821b0295019e0578069009e00a406d846b058a0fd427d84f100ce18a42e18119023a052a08cc1e500aa046407a8cfe8233102c09a4067815e01a4027802908d60b141fd83bf005613ec27884f70bc6159c0338159067619742e3840b17c20e0c22c40af80120034014846b058a0fd4037806d05d60134034804f07f60efc01584fb09e213dc30a823903c608bc11281670ad6040c08c811d02360bd433d83e104d62adc22a8be10aee0d74257849b0a6a122c3b8875280d313dc0068029077e11ac16283f507f60024034806d00de0bac11c81e3045e08940b3856b01ae0462034c04f005213dc1df846b058a0fd41fd81e500d20cec057856700ce197415b85b100aa048c5cf88f111fa153c484412383ca0eda057c06906760ccc0f28279009e00a406d84f7077e11ac16283f507f618542ec8b6f01ae18442cd856b015e0e7c1c5851f1eee048c5a281031eea312c0a88055182a31bc01082b880d3079413c804f0052036c27b83bf08d60b141fa83fb001204940d481590636) (ReplayFast.packedGroup 6 0x17247ba802908220b140a5805700320a5c12b86370f99095e2cd861506a6079412b8869070629da12bc1e506aa095c47688f5120e20e416680c908ca10aa1dcc029077218b43e6425793d62e7c09e825687730f040f343b783ca04f443443b5874e0ebe22983c8874f0e9c014835117160d121d3c35506a63bbc1aa83af074e3c4a1d9c38305890e9e1aa8f1107120d546638387074d0ebe1a88344875b06640a643a79e1e2c7c73543a580521f321c7c5ed11610e361aa8d2f198e026c6c8438b8bda221a1bfc44d05890d96627836486db3f3c4b681b70e19097633b825c86d30ac45284365871e0b121aec24f15590d2e0528c0881ef0a2c07b422d844e06aa069c22d01a50d161aa8ed4867b14a40ec8698855b0ab4534837a85cf067c1734335831e0f140f686d6865b165c20c8431063f0e7c162430d887e1c0a0e7c3c70e22073a038c52f04da0ac40384133891a04ca175c35115090b96014855885ab29c437f8b8885a7075c19b42b9917a22ec00a415b897a056a14bc29702010a0614782b882e7010c0fa8172846700fc35040eb85a6140c0758e6d05a60cd4075850505022be411980c31cfe0b947234233846603ac0618e7c850308cc16a82810a4a0baa140c33501d60b4c282828104a639ca140c33505aa03ac18f83551f363e3412082a10f261d842128b55065a16a41a586471d3508ce16a85290d960a0416980eb0186397470883350a0a39946828e6909aa140c72f8e4306aa08cc331830d1ccd0a0607582d30a0639b419a82d501d60b4c2828011160239cc72280c31cd61c2c1198e771cea0e1422b8280866b03ac6e4432d86aa13b412984250cc619245c1432987060e14162430d84ca0c3218fc0eb05a6141473942eb81d639c216ac0eb1cdd06165668adb170503ae07582eb04a2061436581d90a5229d43e08355178503ae18f82eb065209440cc82d30a0a140c07582d50dfe0d1c364825f11820b6e1c481ac85ab0ca418f819906ca0baa075c31f05d60ca4128819905b609b4132818505a6141428180c3018203ac71a8f171bea0cb416a8a7081d713b422b8b95169217a41bf867301d50ca618f82eb030a29d4194432d884a0d543ae432985d6094416985050a061b2c7148a4115fe109412f838906da06b456080c1032e325a175c18505a6141428182eb0652030471e432985a614142818a1f0f950bae18f82d30a0a0bac0608e3285d7061417582d30a0a030c5278dfc85d70d540cc818505a6141436582eb0faa099413683291bce3c2451c85250a4e3c142408f0a865306140cc82d30a0a097c1aa8503071206b41b4832d049e28e45388abf0dee14dc28742eb85d609b40d9832c85d710fc1aa82d30a0a1b2c27684eb05d613546f38f09147229c429285270dfa1bec7828f0b0ec63e3433784090f660902175c2d30a0a115c799418586520cf41a28335063e09440cc82db04ca09b4175835d030a0e2c1208f950e423d740dc8b5687170abc521435d83320b6c132826d05d6290c37d8f8d0c410d2e27684eb14ca101a175c25109da109453886fd0df61d8c3c982d51706169c1758db8867b0b4c281831f1e360cf44fa834a868b27d41aa831f068a0d2e0618aaa868b0d5419a833d83322b145588a711f322a1a19ac2d30a063c6a196cb1105a50cae00086c9038b07140df8bb486532c24169431f9bae0b4c282825f063e3ab416985031d56093c1948b1714690ca616985031d5e16142b88946863f093c16985050a063ab47558eb106561edc18f8ea9084a0ca45aa8eb28657319c7564329884a1d943db8a610b5211f4322864706563ad218fcead049e03143e58e18863b09b416d42f183320bc2186c42509021aa421f85eb0c2e2e0a17ac5291db10bc67c18a7085d710fc31242dd86aa21d2169c2dd05a50b9659c8715150d0b764fa80c11c3a27d416e80c31da90b764fa835514ae3b6216dcfa116d10b66136850685ab1bec7c686fd0d9a109461880d085a727d472a42cf84a2141a165c0431f79028e16580a31ae50b2e0fa81f91d410afe12882ac822315fc290405980b2044215dc3fb09810ae611381a88453089411489e0856f0ac432386ac821304241fd83a4855b067c0c042ab860a131a144c45d063d0a061ab8f7a81130b3c044426b8a022fca063c0c705a508e62cb85e4846f0a041964233884a28b2118c0c10ae9041620f8104845f14a457940d7860e035a10dc3f7077907ae2c78bea83cf10cc1e141cf8a5a073a0edc4731895074e060883a835f030c30d416d88e213320aec59117c1053e37e87b4824b17b428840bf8bf6163c28085c105d23012055c0c101cd01ae0f2822d17bd01a61a88df880cb01147164053849e35ba015c31706220392014c02908d600aa026c28d04e900ae026802b00120034032806900a601ac16283ff00de076c44888f100fa202a035ca6f00a70b14034806500ee013401580290012003427b80530a9602fc2658567202628243388203080209d41fa806f00d60e345a2815100aa15b40f582bb024a0eb44fe8257049e345a035c06900a6019403b84f70ace19c4265802b017e404c13a80111ef9019601483bf00ca049c029c06b00a601340158029058a0fd40068af1040e238c48b89151246150c0b6838d00da02aa032c4cd005600a4006806500da027a032c2c5009a))) (q (q (ReplayFast.packedGroup 6 0x59a09ec12b0252152c09e83870b0904f6094835303ee3a92095c351025207dc74e412986a2001476d81291b0207d474e412986a20d4c76783551daa0f4c8144005800a0e6c5df405180522b62002c32906a600141ca8cbf027a0b12002c32906a632fc09e805707563bc41fd812b00a200147798e5b033e04a2095c32906a632fc778835300ae0d5477785491dee396c0cf82bf04a21bdc369878504ca14442f5812a827b0d541a98eef00ae396c235839908ee15247788ef7033e0afc12886f70da61e141328511025717b411c8ef88253235c464853f0a86237c4b588b88193138c076405781920d5409e805706a63bbc094834d0701015e1aa835301923bbc09e8129000a051c1dd83f9070e0e247878cc7071a015c40440c9827a0a841a9814500a23bec779813d019203140958b151dee0d4c6228e5a828b0d4c7798353027a0324062812b162a3bdc6f18253082e107c631814a82571bd40a280c9025604f4062834f06d613345d88014828b03240628145099903261a982810dea04f46f182cd056e3bdc24a80c8856f0d4c14086f5027a0d9c71282cd1df60acc12982410e463f44167847d056d0b3e1a987d11de50b3609e83670dea1664061841885031bd414042a1870a1332140c38102520d3409ec3f5077904a609483ed027a0ef212bc0c309bd04f609e8399054104f60948353027a3bc41e98256827b04a41f68147027a0d4c1408abb180e0adc1668f6d08321e6c77b84fb0b2e048c77c8cbf0bda135472d825f033e252c460829d0c190b3609e834f002203ac2098fdd0f210ade061841685432a4409442818252095e1f68a91070a0f5209ec35502520d4c7778351068a0e141e7412986aa0d4c094813d1ddd052e15b8efa827b1bd41c0412982521bd4061834f06ce0dac20b841909f61cb480a412986a20d4c767845306a20d4c1c08ece8247006462c40cd858a11b4239879a819310cc2c9841481730fd41d14057833e39aa002c2db0172095c028834f06a6114c0618efb1de60014219840b1dee195c6f186470fea1c64695879d1c4a052c09e40058172095c0618005019a1c62002c35304ae114c77980511df6015c0028ef70cae191c42d89b51bc60324065888b1f72253a002c0b904ae030c091805700a2001458a849502c203941408128824711ac5df40cd89e22bba02bc29b08de040412b845505b6114c00c82cd00ad02e612b83af0172095c22283b281730b3c12b83830172006402bc39d024614142c980c300ad02e61c18353054234ac6c58ef300a23bec1678257197e02e404d80cd1052191c77b85050b2617242e0851f1799033640e805106a615e44008de3019a032440887fb052a3da21c1c353054234ac6c58ef300a23bec167825708663bdc32b8647059a32fc05c809b10510b361a98ef300a23bec12b84331dee191c32b83531dee3be41ce8f7f05990b3e22a8256827b04f444542a184ae115412b82a1059e005c16d838901861e3c1c142cd859a3bc21c1c39d02450b6e1d78256859f0d441a98cbf196e0e1c0d642a18542007c0d6412386a63bc477c8ef300a23bec58c81231ded0b362f689d885430a841a883531d9e0e6452c42a188a6095e1aa8351068a0d4c777838706aa0d4c777835105b60d12091c6470bda195c4ec4051821e095c1aa8f1500a23aa40918f1705420e4c663826d059e39aa150c355021e048c78b805104ae3c5458c83551e1e17b47548351068a39ac0cc82db11b50a5e0fa8f5682470a5c0918050852f043c1a8834507060142087c45300a3043c12b8353059a378c72d83531dee3bcc12a829703b2014214bc63d05420a5a166c3531cb63bcc0ec829906a60d4476784110b32102c12b848d059a015c2818ef109d6396c77b8ef3021e0e2c77c8b190bda26c44818ab70c76276415085a3052d0e2e14c835306a23b3c20885990816123416680570a063bc472d8ef3088e0b141df8397141e32fc77a8afd033e2d62166c3531cb6389477983511d9e006c695838f1bc50a661aa83531ddd043e1aa83531dde030c14c865f04ae0d441a9843f1d9e3bdc77c810f0a063bc472d85d70f723e5c6f183531de22b340cc8ea4821f0d4c14c82571de6197c014843f021e3dd4246841f08d20b141d38ad9179e19ec6ff832f1571043e1a9859906a23b3c6f182991df2095c77b8ef30cbe00a421f8e25074a107c234840b058a0e9c695814b021e04f41668dff0a620e2a1d3c3531df23bdc1a88ecf07760fec1ca8ef10c1617b42eb8995139a1ee429f877f0b49043e1a98e251bc60a6477c82571dee0d4476780291a56052c09e8881021e21cc319838b96d63bc4305838a874b0d4c712859906a23b3c6f18ef300ae006c72d8d2b071f052c0ef83b6859b0d4c77c8ef706a23b3c23482c5072a3bc4305838e853317341aa83530dbe3bba028c0510cb90a5e00084e703b21c3a12bc35106a6095c1d382971d9e10cc16686270a622d0c2ec8298859b0a5c1a98351074a3b3a14cc353052e0a6477883a706a23b3c2198f751c4a3bcc12b8ef50cf62f3c2b883330b0e0abc4bf4299852e0d4c1d383511d9e095c2c8802916d618c40618b14852f114c1d34257876a095c1d3801b17760eec0a34257874e16441da850508660ee42e485c10532095c7ad863c84af0e9c1da84330a0a16441dc85c108da) (ReplayFast.packedGroup 6 0x85c259802904c2254c488830300fa152c02c807700220024006815f0dda1bbc0d0871b03fa099c0c388c503ba06a44f280d480c70044006802904c2016432f808100c6026401782c5077e25d4073847b0141018e008800d00520984004889300b201dc040809d12a6035c37681a10de20c1c33f816b00fa0c445d481ff04ea386c06e833904f20a3446280d5130224cc23380f7046e1b8401088eb10e2205403181e0813b003401482610cbe01f402c84f70baa17444ba898108da025609a82c481030044006802904c200244498307097e01f42a5805900ee2ff203ec0590022029c040807d015e03b203ec02904c2025433a8985014e25d403e80a10baa09e47b2895280fb00040a98095005219d4040826112e201640b2809d1c823d4c74a80450a5e1a1c2748f951dd61b747a7807d022a121c79e409d930a2b442a7809d12f902560148261010225c4053805900ee13ec0088009001a03bc4c285e90bc202bc18980d901aa02546508b5d013a2054462803701a5025602c8081001a02541fe84c081df00a400686790d6e21e2040c0a7005213ec0778485005209840408981014e25d44a985d300b20044076808f1222029c01484fb00221f0c083814a82171a0c12882490d6102060148261014e25d402c801100120034040808f011a0c4c48888150cf2036410a898501aa19fc182810b04ea386c13c828d118a00dc4c080a1126600840d182491951042e01480a709f603be2428bd2810309940148261014e25d402c807709f60044004800d112612e40408679130a0c1c06b86f10fd603bc2e68fdb0f862c840a540ef80222d82040c02904c2029c4ba8011001a002444984b900b201dc27d82f3065e0cc419983150622057c488802f181e1bc43f580ef01ce020420e897708f2016401483cf0296020c08381f708823c4a077c9850cfe25d425c816b005213ec2e68bd31fb615444be8c4305f207ac462825b0cb2084c49985ff1f4902be00680990622098a053c46b058a0ff40148261077e25c405789110d6e261402c8077002200240068093102a059405380db013a1c4c46280d501a725f4010854f021a142402d40af80b200340f680af01c60efc04c40af83da01640148261015e211423780db005e0b12057c02904c2254c17e805909f60044077816f04fa03940b28679130a19fc23582c5015e1254136818712ee2314258810708aa178c74f81f703de3f6c3f68acf058e075406988ea820f07dc79740af805209844c281ed1d5e2b442a8897107e225f203ec4fb00220024278878680b3016403e8011015e047c1bf83d6815f0fbc03e405980fa004427b805916163ddc06c80db15d602dc1ee83f10ad101660838d6100b200a413080af00fa076c08540af820e02ba02cc107015e081c2a5807d0abe00a45c98a09025209840088009001a224c4bb898512fa12cc18381df02b6076c40a80590c3205620efc02904c201f44b783ed016d076e1f980b682b700a429f81598cb6260a083c07d005209841578129016e0fcc0838b3710e205640858a09203505660148261055e01f409480b707e60fc44be83ed12de041c0ac854b166e21c440a821d146223aa0acc2071222042c0ed410780fa02dc1f8801109ee2c2c7bb80d90ad2036c57583dc815f00a452e407d82ce01f2040c02909f600442498169058901f6014849500220034014826100120a844498971015e05642378107058a01f4488808102b6076e0a28d9682b711bc3f882c480fb00440068009112625c40148207202615741b883190a9625f42ec8fdf06de2604151807d1029041e014826112ee25c4008800d00120a8444984bd130a08e4183820720260a042a5895302b61fac378810682b700a4130897709f600443358fdb0c32173413685d1130637544c081db0835041e5048307005209840ad810703bd0566008800d0052098400482a1112603b40ac828104710566166802904c225c400880af054203b4148800d0012224c27885db130205641038a090b7208243ac82a70a962054088897d00fb231403e82d10a1604320acc0af0052098400884fb083a11e40a584f7122207dc0ac82be859b02bc00882a101da0a44006802904c200244498ba904ea0c5411c42a1805209840948977015e0a84585898509f6036c06c89750bd2254c2ea8e351e6e121c78b42a189f6004406d841c815f00a413084f705420adc2b7816712e2244456880ae857f07d46cb42b7802213dc103802b0b750a8601480111616039c14cc5df01c90a0627b82071412404c3ac8566847300a4130897109ee24442b78ad10102365a0efd01b10e1059e0148a7a829700a424b82611baa25dc1578bd8825725cc0658932825300a424a411f823e039a087c52d00af000435040058dae2dfc106400186a2001474e805709ce00041a88005021e1c941a9812904da3b7c36f812a821f0d440028129055e0ac470e8ee1021e318a095c12906a20d4c0028ecf107e313c1c882c482530d540948f0f1e22015c7358f571d5104a61aa83531dde0d441c3834480af08e40a583531cb6059c0958057050204a412f85491776006c69581df0fc63a9413686de8503052c1a98e5b027b093c6f141298472052c09e812b0252152c1a989470aa615c449c8ef1072a0f5211cc14b06a63bca0b3c29902970ca4095414583f2)) (q (ReplayFast.packedGroup 6 0x11c4044406780b20284040802f005213ec00884f109ee058407482c5087e11a4227844d0b820f3412f82b7013215bc033811b00e202ec04680a705623b340fb8f5080e300a46ef8e0f1ab601c4706406789e213ec2e0825f013203d45038de71ba63834033809480b300bc0148011001a0164098813905c20af418480e4817b0ac476640bb82562112057c02918da31d46418c7718fe075c01f81990a5e0ac434c40a180520284057802f0022003402c8579026d01660ab8058815f00a459640a7925a249c2e8890c814300a4197865a80a7014c6ac4081890a020204ec00103ca00a40318d011a2e3524692824f0a5e0bac3644099820a026449d40958eea356c0fa8dde81170ccc19d82bc81030fbc162802f077e11e40e9808b01022b2a045c011123e11c4045828d0069022e1df8011123e00bc23c81d30156058c04a8bb108e2040c01484fb09e2171c045804f02360af457180f505be0b8c2f08a470a421184437839b01760b5a04ac02909f62e4c80985e104e9022e278847109f6171c01783bf08f202ac0b18011123e0994014808b148e17847b283390cb202260448095013304145b8859f135d025627d85e109e2171c04c808d012a086448e409989f6178427885c712ea0284422812b1c1902560da802905623a645448e0e811b00a41588f54811324fc499893b12160bec4a8894d020a0bdc2518088811713c423884fb0b8e11e401783bf03a62ec422d8ce10a42022c04680bb121624ec5458c2b033202f2046c479005e0efc0e9834c8117231446688d5106a22ec45f821702de0a0c17b82c901960382040c365072206b203ec0011f9d018e0f88f66806b00d412c40598052123a027c02906620ce415e402f82ce00ba01ac2e9009d00be02c802909f6004403e802f006a018c339808108fe0b1422783d9022d0206017807d00c619cc0148261006a254c2a5805900ee13ec008855d03fe25f43428081022e09e416182c7012a0234045881502e2026404e88c504f61a8c1348129083a052a04ec1ab0352142426b40998052098402c807d00c602042b2897112ea12d42ae897d07c6152c03b83ca812b00a403e8063010200bc27d80350ce6045c02c800d08ee050a040c07d00c6159402c800d010201b404940818052098401a8953005e018c2ec898104fe01f42b289710aba25f41f181ed0b9a016403b801100120034557808d0116036c24988150752035413789770296119c74f826902161e2a031c02904c200d44a9802f0b9a01f42a5805909f60044004800d09ee26142f485e30cfe018c1808279122207fc10082c3058e020404580db011e205406a89710ace19b417c88c5075209f43f6821f159d020601a84fb005e178c2f4846d00fa016400684f7012900d601785cd00fa152c02c8077005209840088009001a00d41908081130202642ef80e3130a224c25f8bfc810300bc01482610bb602044c24099806a00bc03e802904c213ec2f585e101322e4c2ad8911042e25f204cc02904c200bc03e84fb0bd6178401a8059002200341388099011a039c57880b68133083c27b89110ad6084c462851d0355023603e8059005209842ae808b12fa088c40a4035805e173403e854b005209840088009001a02644c285df0bb625d44c0803501b20354138808d0aca15744b8897d07c61384284850b045a2312046c28b02de1a0c22f802f00fa19cc2e6805900520984488847f058a02344b88373096a0b0c1638bb108e2124c4b989770296100c22181f3159e1dba046c16f0d0600bc2e6807d00b200a4130855b011a04a44be881512ee0fac144847112e500d60148261005e02644c285db1302177c4ba845f00b201f4008803501ce027423f80b6813b00bc2e6807d0a9601640148261001a15942ae8971012625f40ee83e3118a225c28584dc806b0044006802904c20024449802f013226142ed89810d06177c4ba85cd00fa152c02c807704ee0a44146828f01aa24cc462809d060624442b2855d12e225f41f18034813b12e40b5815f0dda303c0d087310496082a04cc02f0b9a01f42a5805900ee00a413084fb00220024006865f010217840718893097e0c1c5fe408184ca00bc2ee802909f600443e1807d005209844ba80630cbe124c4bb8dd5031e1c1c7c68081058a0fec1ed4081805e00a413084730bfa25cc20184750479018e32f807d09ee07b42b78485005e13ec1df85e0805f01f402c802904c213ec00884f7005e0f344c28063122211fc2b78305058a023422d8129102a25dc0b882150102254c0718f6512ea1f0c13b8279051a3a7c4c080a1021624ca040c02904c200bc1e6898500fa13dc031856f00b204a44bb84b11222023440a821502e211fc162845b060a15a433f854b010209b413381871fb623143f387ed05f208d47fc8acf130217dc2fa8509049a06ac14a8932810300a4130802f079a261403e84f700c615bc02c812912ee12c4488808d102a085423f854b00ee0044155814b0ba203344c04063805209840178059011e25c4045881507ca01dc0088009001a018c1238f650442035413c88c51302087c231406380222ba4014802f079a0164047807d09ee0fec2b3402f80520984031898506e200a41308063130a00440068009112601f402c891101320244017855b0c3a04a4581867712fa116c4bb83310666) (ReplayFast.packedGroup 6 0x162035c26d00fd01562298054809f06640144035832e00a2019c00114d500360008e191c26003471681991b6e093c51c8a710dfa071434f400d80660e7400640338002384c6db824f192a38640cb8a391f0a070c3c5403183021bdc3c28124801b386401a8e1d1c2601ac7128033001a163c6db824f0846013c01882651c5a17ec2f2843f0e9501ae70e800d13ea36dc12784231b622e2413286cf019e2bda027c00100d500d670e8e131c6a3864136800d1b6236da014c0010dd1008e0048028801b38ac0618e191c56013c70980810b2e106420f80231c5a36dc127819913f2295400640318c963862011c009009e38ac04085970832107c0118e13065a38cc12880311c3a2dac29180890c7e01ea018cdb71c56013c0408023065a38cc0188e12804738ac06180351c4a32540468e2d1c26067c71580810b2e17340278bf117ea106420f8db7049e29c400682ad0d121bdc37e86fb01e238747b986b50d9a1e4c7b687cf0046034471984b507ca0c9425585a8811b38ac06180090102325471585971c26013c20c841f1b6e093c0468e1d16d6148c70c8001032e28e2046c61f1c31022e31881ea810338d47098e1904da00046db824f00d708fc5a087211eba063c11f871f1f2e06dc0c1406385ce2c4c156405380022fa2027ce1900a638b40318e130332013a031c0811c31014e70c806b1c3a002400080631c6602042818e2b1c5e01fc7188ad91c6e149c0294089800209446db8663151206fc5a040819c5609b422a8e3480ff000479d407b80021b8a035ce1300c600ce0198e3280cf0dec534817680c7002400085011c56164c1ad84ff0a4600d4712843f16e5017e0008dbc80b7000454640598b2601560618abc806b384c01a8e2d1c5638642298001001206641ad80551c6609440c086f71f2e06bc3c2896d0a46144427f85ed0b2e38d202ac1990b2636dc0d9814d04ca38d42f28c4f190900d601a8e1280a7198c6db40359c56114c7158393006a20fc71a4035806a0e4c64a825105b23862027ca791b6d00d601a83871c3900d67158e330b2627d455e40339b6e00c6214825506be38ba017c59708a100a62808a52804317a43188b64802307e400082ca801b093c5194009806a0fec01a83fd009e00cc018803507be0204017802907520834103872b00aa0044284839f0012014c08c800d02c62064403880d10561fe441182a9042612ec18282870f463f547f782c70cd60af41528814801b003445d8c0119990036040807f1096232c01081f51961002601a8055001a0fd4004806a802300040e88207010200a40088009001a01640d6805b100e232c15c807f00f635ec6da85cb05620db434c4059801a00d41fa800900d61d6a02ac081009e00bc106820700661cac01a80290012016402f83f5203a050402a857900c636b47458ec11e7e075c244405f806a0e7c6664033805219e418d803280b3013c040802f041a081c395805900a700a402940598102013c017820d040e1cac02c81f5012901661038035005e002440683f5013640740a0404f806200d4040802f00520044004800d09ee159c2b581ed06e20c64019804f02c2037c5048203056a0af4113901d0eb6196c031805901d211542478b8e80b300d40148265195a0a8c02c80af03220b4445b4059800200a45e5805900ce3b14418805e80cf063c3808f971cde2a94699405999ae34fc75c8e810136065c816404f87ea00d2019c031005e00a40088299015500c601a83f500ce00cc027800d010200d4578803100b2081c08c80b500ce00bc0148011001a19d433c830f04e604e40768455091d0166040802f00520044004800d09ee159c2b58a0906320af415a812f203a0542019c033009f0fec01a403380ce00d426d802f002200340198139009e0402019c0590066081c044843f00ce0204014848f2052115433a872b011604646b48d7b1902363439c8db281170ff401a403380ce00d4040802f0dae0834131803301520cbc0f440598112019c040802f0052004400684f70ace15ac18c867708aa123c02c408980ce00d426d80110191019e01a84db0112047404480db01b213ec576802f02c2036406d80890986058c1018029079a019c045808d0129022e045808d013207d44968bff121902666718a031d290236040808d0069022e0408035011a32046d98d6f032e09b4461408981b600bc0b180d902c202240454095800200a46ee8d7b1c9a3b2c021824f0e7902361fd872a8117000427d85e9006a020401484f707f6159c103872b011631940c98ec91ea6277c6d9408b873e00d2044c081006a00bc014800909ee19e41fd80df0ad6282415a83f5072e40740a8865b0111014e0298d688113015404e407181fa0b12033c081005e00a427b816304b9014e0298db50d1a36b202cc833027100d605b803480670164040830b0066098a02cc029011500d6260806704ca0164050802f09f613c40b0807104e2315c2e080350132023404480f5023602ec04a80290179025604480951506333a04ac001005235c44ef8e98811300a40448dde811b019c0388271005e016416280e309f600a418985e10cf20584040800909ee0e84046856b1916327401b408d80123f7c15380368113000470789df1ab501c60178059058a019c071816104ca02840408029079a3d9415b804f051a)))) (q (q (q (ReplayFast.packedGroup 6 0x32e0b78d5480bb360402e8d93019636442cc848d0339032e0cc82d51aa90176065805d1b21032e6c080c99aaa00ee1278b9a80070084006803b031207d4021800300fe032c3a887090e2e1acc74b822f031e3bcc1058f1106b6035c064418f9e22133c7944189808601fc39387170e121bf40fa81890646063c56b817b0476071a090cc89043e378a01dc121049e010c01d807f0dfa2e7c0c1418980861eea090c03b19fd017e1ab80188093012410f40218042017c090412581d6004c6f88ded05ca06646fa8c25063a37ca090c0eb002604846c98199024a365c1728d9b184a0c746cc41259b2606642a58d550b660562090c0eb002601040c481cd05ca046202fc0210186008402f81f91b2203ac0098d55049e05e46cd81250a4604820bcc82f1871017e02f802082e3148c092405f93ea017c6c080e1870e362a02fc9f501d6004c020805f003e065c0b8807f0e1203841c38ef51cb20b9477c40e181d6004c11982e51cb23b7a02fc9f500be0e1c1ce8cbe80bf32dc01ec3931d9d008602f80210445009600181788043017c6aa803d032e017c0ca8599004a360453c826504da366c22a802101a10096012803c811b31ac1bd403d832a0d6c02f808d1aaa31f46c9803d02bd023602f819506b6355463e808d007b00e40cf803c811b093c03f81391b3602345098d99083e03846ca41d180ba32fa064c1f11995021e26f841880bf017c0648041032a08b406680870232083c0cb81d0845b010403f81190dfa083c0cb8a71107e378a107ccc902be322202fc22d0192065428480410b320d6c2b980cd00fe1d4435a8f5d0dfa017c29880dd00a2034411a8cb71bc2083c5824235841632246658a73199d017e020805e846732dc0b88eda80bf03347ae805f032e0c8a02fc05f199908b60648195008201fc37e835b00ba378c65f819702e22b3477a80dd1ded083e0cb8acc8103093c04040f38a6219bc0798514831301040ee41699ec22ce208cc0cd1eba04640cc8e5902be37d208ccded041e3c82064c1950192046402f81cd02d20d6c1728455142616542164169808203347ae81f516462d5c790411986b6040c08c8599073a1154046873b02d2047a08cc041017a3e3402f8b230232037479740c9832a16640648189157a2c8c36f422783ae2e7a064c393008207d40648f61045e3bca0fdcef30726332a0e8c18b03a106560ca81fa8447364c022815f1aa907ee08b8d9483a33c740af8df0810f010406686b9078e07ec0e886f30446021a0e6c1cd1e3906560fc81948447099456341f994c61c9c38b804102b607e4157817b048108861e38e90832b08840ca8d90844306540d78f10842b14ec02b414b9b2606646ca853b029506560ca8d950a7601140ec8fb10e2e29220cac19500823ec438b870903e22d3c78d4195842a065210fc359033d08561ac80411f621c5c0f88b3901e2075679280dd1e4d06560208fb10e2e07c47794189839a3bc208ccbe301e23cca089c16f1bd500f6020803c810b0764294800102c5017e296811b078e076429681f70086046c10a80d502b6033408c805f03aa0bfc3d081950d72044c0c48084843b14a405d40a78a52029a10cc5290069085e0608018807700fc0eb803b03ea1c2438b818f038e08ec07b4215808607d435d80c8839f14b41e381cf158e16ba0cdc19b03d5009601280450195084e1e281ed06f9083e127813984da04e20fcc2af03f1082e0cb86c10f9d07f61578c1d03ae07e61218187038d07ce07e811e83e307d411741ef84a202020f5c1f70a5a01f20f2c52900ad04160eb810483c314a40a541df808a0776157812283b714b40fb815683a3010402f41cd8332056a0dbc429154506d6022805682e3065c0b88fc2835f14a40ec811a835b09b412881388353030c04e41a38f9e00943a441a180fe1c5a00cc019002901562cc8054833f005c00a4193856204d20c6c07f0e4d062e7ae8f730cde14c40c6818b04ca07b42408aa70add02561ab858f0a0a02547ff8627086a17020c8c6ff017506060ec80bb0d4a07320bbc07f151d05ce6b181731931008e2fd858f02ee163c011873f08ae15840f5417788ae2f4a0b9c0df1a1905c603f8708829702d47cb8348824707dc0a5400180020db2004c009024505be000835c82d700043534167800217ca0b2c0010465058e000833682bf0004178415b800205ca0acc0011471055e0008b5e82ab00041694153800228f209dc001027505460048362827f002409f414f80121e720a5c0011f79050e0048b8a8283002460c413980022d0209ac0011ec504c600482c0825f0004329403b800200ea095c0010d3904a60048f2a824b00247f4411d8002218a08dc00102a904660008ade822f000452b41158002277a086c0010cc50416000889e81ef00047c040f580022ab2078c0010cc903be0008c5081c300040a740df80122eb206ec00909a5035e0048a3681ab000454940d380123162068c00916d5033e004872c819b000434940cb80021a3a064c0010d2d02f6000869a8177000436440b780023e6a05ac00112d902be0008f6e815700043c440038002000a053c0010f8102860048ac8813b002438c40158012005204dc0011f1d02660008faa812b002427f408d88aa030c196408981863db2040c00109a101fe000869e80f700047ca405988a6) (ReplayFast.packedGroup 6 0x640cc8003004a066402280ef161e05d40538751037200a40244061803200ec02e80030b32378c0ce845308a2123455d8df5001a15ec6f8405d80ba00ee001802103320eb453886f700c200ec7ae8f7314f2057c5ab8265008a07b40068ae10dbe318a01dcf1700763c4a030c6ff023900ee0c58b491ddd00660cc802100762aa4030852d02560062030caa9055e011434c81d9158900ee0cc824f14e21be437d8f611f1a00ec0628757001900ee01080c1001a2f8c59c803a80bb00846f5403b81d6004c04b8f12805306640468b24804b00342468c63087e0182010c021000e00940cc80eb002600a4127814d02b229c437d8f8d048214b41578e2305ca30ea014cab3024a04240ee40258042001c61b8ded008a0abc1278176804300840128199021201fc0ba8fcb00ad00960108029000e00940808cc8804b0d5c0038003003e017c06e8039009601fc00686fd0e2e1c9c06540218052000c04e8029004a00840cc81e1020a0214665402186ae000c02f80df0072057c01040258052001c0018ef1013a0094698402981c2000c01d81990212041c691808100ba00a40f580cd1dbe062c76d4081802e32dc0408de0820f04240cc81070f7605d403f8fca8213066400081bf03861ea2083c19903c2001c0018ef3156a07ac08c8b491be104160f08d328077001c76b803b1bd90386053800702de37b206ecd3101be3322053c03f02090256022800c80bb0174767403d8096017a012c08507123322010c19919fe00840b3401981d6004c63082e51719001e003801901d6004c0128095014e04240758013055e0114091803c814f014404bc2e51e2d025600c812b021100960038019004a042400980eb055e011416e803d05ca019e0978f32807b3cb4797817100f500c60ec80a6804b001c00c8025070e00c45e4882f02f21a445124031870e00c44178be280633bdc157804500f607bc018402584da27d476e825105ea014a003c019000e0094084801301ba030c789852d10c100960038019004a0e1c77780c501c10096003801901860092003c019007a004c06e859101d6001c03380970252041c05085fb072a025421f8b4706f60d9c3a684f3121e3e34122813f1539041e6688dbb020e055a094c019007a20bc5f181098182003204bc019073a019e4fa801301ba3b6c2968ed9015e02d47b08f970396292c559403d93ea004c06e803d00ce0e1c04b40679db6076c65b403d873a27d401e402593ea3b5200cc025003212341ad800300ce03c604e814e812f32fc0ed8ef480cf009400c800318c63dd420f843f091a0d6c04b80f10212093c0338cb7032e0182033c43f00ce044c22a8cd08227048409c41098a723782078c0f1049e318c0e882d90dbd03c66f1813301e1025e246835b01be053a030c04b02c2033c0a0814f00c2024410980928033000c012804b0032017c04b8101191205bc04e8c6e812f00940018097010a02741c38d2a812f012c02f8c89012e093c00d80f518dd040607c8188810b00fc0aa40198032021476a8101198e37ac6208c3d049e0b640cf8f108203331c00181971bd63bbc1278a7106b20b6437b8f171eba3e9c0848f12810b0064042810082130f4c1728513099504060128003196e37840cb811314f209941368edf02c21c0c072843f089e06140808edd05360422089c197029a06cc76f826508ae1c0a07cc1970002070c0df8796810b006401d8c891bde065c04240f1991237d46f7826d0431025e57280148033000c01280190226025c76a8deb1a5e093c09080a506f20f141064097804a000c00c8113012e348c6f08131049e029407c83c506f207140b54097804a000c00c8097049e0484343807f01ee06f454740978226012c67f80f1026202940b083a101f202441e281ed012e37d4090824504a209ac6f9412185d60caa089c113007e05bc078c0210f75006600f804b025203c412780191dde054469740f1824233fa00cc01f00322e6c078412981ea093c078c3931bc50096012800d025203c42818051008a0652078c025070e03860068de3149e3bca012c0250252058c0068003008a0d6c03f80f101be32dc0708af481e3011403f87270e2e1bf41ad8d2303ae239c76d80dd01e100960948163001a0114012419f8346093c1b0861f00ce0ec4250842715b900962cc802481e303c40658d36832b0d1c587418f97a210620c4c0e100ad04a60068129008a01fc38b8b1d1e21058e0b1800d03120d6402280f100fe1c5c59c8b1d03a9062665f8197008a0abc19e8ef282c70034022807f0e2e2c741c98ef282972aec36f8b491e2d04a60068045055e045c7d8872714460902070c16303722e72065c04503f90326128874680bb04a469140499bc2027467f40218a5237ba001c021001a030400140318a5207ea00ccecf1a46012465b40038042003402e8003019200640658d911b2612346318199162a1b646cc803108aa366a065cd93033207ac6cb80291b36062c0a98d94805309b47d680291c4e033200cc0c900060174065850306ae364402885b31b2e076c5878c7d00720062065c021001a140c1ab80cb1b360b946cb8d95028a07640f287970072085c63e40cb84da08547138ac28193000c0a5805d0006038202ec021001a000c6c0805d1b1603246c8835b18c610fc0658cf31aaa093c03380d718f9)) (q (ReplayFast.packedGroup 6 0xd6414e829f0c0a180c38e4189853a0a7c0624185888209b44ae418386ae0ef41a5418186160c9c15e41799286234c0bd88fa82ef0a4414780c482eb003c18883130121047608e816882e3019434340ab80ca02aa01fc03f02c505be03280b482d7045c077400b80ca002a0b4c065161d0116022816282cf019436d4165800603ba0b1c06500ad056e75480031cd501960328f1e82af030c22481f282ab097c06280ef0006054e615808d811a24f20a8c0a5008e058404f414f800602ba0a6c199032e33720a5c0031e6e016479041419ca6000c769413f9cbe000c77f41399d0a000c7a340598212016209ac047014a04d459f8f5907aa0fb451d4135814a011c00b8135027205842df8af1077904ee1f783d4827308940528047040a0cbc18b81e3012627542df413580ba08141978a2a8267065c5be8b250dee107c7b9818e8153065c52f402f8096164c017408786b6037c023859302c2021c22482c50152027a017c161005e02b616280ad013d04c6509845500d2095c0b08494825f01d401f81091a610496188879e81033dcc092808106f504ae2cb8455010d04a622a8e38824b3dcc7ae83350f9d048e01f8d22823b010c01f8cf0822700fc69b410b856236aa083c285021503be0778d688033006474940978866025a082c24f05d500a629782b1005103de12880f7030607140c840f18a5e03c2018c2510061019e297806681e30ac40c040ef9fc200ca075c0dd1a0d03860028e6281bb319c10e40cd856214bc05ec03f017903160528017006d02f60eb80ea81373c1c5268de48043014c04d82b1004100662a5801880d3030c0344019816e02bc00c80bd193e02bc1c38e6d0336391205ece6b1b9237ec72a40b7800e02be0028e5a812f243c05f865a80ab03141ad80df08aa284c0b08256807703f422781d2800b0014738402f886214f2002c005005a35a2002c02f000a39140fb852d0076003404b80551ced025e01d800d05621a547d182651cea1154381405598c63dd421f841f0a7101060fb8fa2805f00bc72a40059ce20014735800d012a3ec438b80551c8900160168d69005e39547358041087e11043818e751c8a099413981f70e660f14002404186f61d343b0804108090206132830c805f00bc738406988aa2d92017ce451cde07dc017852d06ae01a46b4822102a501a6067800d055e01a2017c01b005e344a034c0cf00d101d601f8d1280d3025409a402f807e00ba033cc69017500be0d08482805b0f1c021837880330e2400c8e55005e0034033808113ea0d640988d131b92108c0348e6e803300bc006806701020d6401689f5026200641c98ded02de34c200cc097000606640848075003234e479b852f02cd025e001826d00b636c46fb4075800606640ad80bc805b019c001802f001a3b8403a8edf022a3604025802c8103001c1ac8ed51cd627d400181311e3236bc69782b1068606641c98f0e805b00b41c98ed6805b37841ac8199036609940608af7005a005203ac5cd0726044a033c067005e00341ac8e9d1c8a27d40988d1d03ae375c0708423170d019e0038ea8805f0e2401781b480cb3f840018bca80ab2ce4738402f9fc200bc17a8529165637ba020c4231b9100d604c82b31e3100be0038035000e3aa40178e6b000e000c78c82b30132001c1ba81150296364201ac5291e2100be0038f130a5a001c7898ea902d202ba003c007005e0032003c07508a6010400381d2805f01d40338041018600bc2298abb01e2015401a8e751e5e3ccc03280dc806b00d451f80811ced00d671d826d013200d41598cd280cf01d407880550082114c55d8eb5012e39140338eb080eb0104061802f08a60d64082800d0082030c0178055020e114c55d839302a20e2408980b701de01d451f811d0a56033478e411d9bee04661d68f2280eb09b403a8098820f0d640208453018600bc0828106816f3ad404b82b301c202da089cedf1d3a3b5c72a83ad1bc104361d68caa820f015424a8a10820b058402580cf03a61c0c07d802704ea0c4404840f180aa030c22980410b26284420c849502c2137a077ce751e6637d40db8d3881d70cfc05d40e18196391204bceaf0a563ad203ac2b300e90236046824f012d037641f8f36814f14bc0c940759e6a04346fb40658a56019a020c0650081019e159807a80b314bc02b4041808236046b480a71b3a01646cc8d550db201d2020c0411caa015402c8e771ce6355c6e4404180820314017805500ce037408a8eb281bb0104062805900aa019c158804301d5019e75a80dd04a200bc79b86e505b23c8c1c98cd28083003402080e10566030c02c802f00ce03ae07580ef1d623e4c3938745152a375a077c18d1f3903ae76e81ad1d390386006804100aa037475a80c304a200bc09c8f3681bb016479a40d19a762f2c0b240cd875a37c205bc2411f1a02da065c24f1bad00461588010817b172c02b40a79aea000c6b4409784a6393a046cdc304a2377a040c2b3013101fe136805a80cb0d34814406181d6165202ec33b045101261f98ca68077011409d40298c4602f2012c53301a100861278a1a80330d64067845703a600b4003c4790461000e010800700323c3c1ad80031bda093c012848d18c6031422a80f11e42044c76b4025849e0064003800d00ca01fc533401980c201742cc835b0076) (ReplayFast.packedGroup 6 0x4ca017c035005d027601a812a807b00d401e4099806a073a02fc03500bd025e01a8172812700d439d402b806a00aa00ac0350029023e0b28d5e811b000c0a64089806a0272041cce7003632ea03dc09502d100d6060803480a7093c029406384da014a014cb4b006d006e00d86f50111006e04484330a0a079c23e8bbb0036018c2c98147072a01ec097802880f720c401440638066001c0318003028602ba031c00700c639a46f4843300f604fc1ce8cc5012e06c4786407b800e39a41d68a131e19018e0318e7700f63cdc6698df7073a046203dc4331425018e73b8063012e37dc0d88f3680c710cc50984330a0a007c031875106f610fc044406380c638147a48e8903623372031cfc70b26030c20c843f00c6324c0868cea80c71ec40318e9a80cb019405e407980ca2a82027c065009d0006032800080e701940ac407180ca2bd2037c06511fd01b6032811a80a70194029405d80ca01ea02bc0650391013603280988093019403d80b500ae3e5c0dd9024801f003c06b403b80ca2bea01bc065017500d604a816280673ab472280dd1bad00ae00780de802f005c00780148027010c0b1400f89f213d402e8049005600d403b800f0ade159c115820305760492007c02b001e09c4015800f002e062c01b84f900da1792007c02b00ba19cc01b80b10586005c059835706b2003c009825f00e205b405f87d7031d004e015805d0ce600dc05882c3002e004c05984f5009200ec2b5866f006a01dc077803306b60d5c007804d011e01cc176900b07422ebc0c98c2b019624f2026c1491fd602b2009c037016202cc02e84f5009200ec2b5802b0cde19cc019835b06ae003c00b806f034e146c161848f077a01c400981491fd637540c8808280270d6c00984f909de003c0398be5009901c66248ad280df017427a8049007615ac0158673006613e4645828f053a02342f2403780ba13d4024803b0ad600ac1ab84f906b2005c1fd806f01fe00dc1d187d7191611ac14785e4809b1af4026406f80ba13d4024803b0ad611e4093404d826e03ca01dc05d005619cc01a8077001e005c101822501da02c40378479099900d6015804900ba00cc6ba80a5041a04ec02e80491eb207fc00780a5012613d400b8567006a05dc06c80c501fe06aa01ac4f500ba01242b380a5001e024c01584f90bd2178c06d81890a32322c062402b805601740248f59032a03ec07e82c5040207fc16183f5069500ae1ad801306b200ac01a831b062a027c08f4035806a00ac03880790092017427a82030ad60fec01d4035805601c403c81ab051e00d201dc04900ba00ac038807909ea0b1412e80fd00260d5c1ac87d7123e013401d4079809201741ab800f09ea005c03c856b12f216041de407981da03f405c407180ba13bc03881a5022211dc18f40718056012402e84f500e215ac18c820280e301742be807100ba15f4015803306b6004c1ab8359003e047c0728b0b0206038c01a80e9058611643bb814908b611b403c83bd1856097c4c5893d109e21f425480c681c700ac1e68013023e09d4149828d01c604b401d40e5802600ac08f80e501ce09d4149828d0bbe069c01d411f86360c5407240ff8a3a00da076c0170632080c05887fc8057012402e84f50ade159c115820904060c5c1ad801306b200ac04fc0ed01fa1162024c09f023e027c02480ff01fa342402e4049813e012402e803316660f4409d8135089e0b1209dc00d06b619bc24b82611baa0abc4bd413586ae13e41ac84f50ad2178428c87d6823f0d64007801707ae0fcc1f685ee81ff004c0ca8b67023d027e599800f00922cfc1ac80fe811f0d5c10d4049802e027c1ac800f062e012404782b516f60f5a04fc359013e03fe05980a507ad027e599805d001e0f440ff8201013e060c161801301fe05dc07240f39baa020a02ec05d06b204ea02ec03306b201746ba820701e604d448c405d801e005c0528f5901260c5c102820d00b904d60a28eae81e73a941e38eae815b0d6c24b8dd502f102360c6835b06ae30ac12f843b0119020e1ad8357185610ec4d5403b86b60d5c277803b087611c40ae403b86b60d5c27c84ef0b8e055201ac0fb06820cc4019835b00260d5c1ac801701d2116423684690e261cbc14a8152806700cc1ab8359026a020c01a803306b60d5c247803b001a0984157897b1d4601944f9403b80760542041c083000600d4019835900760544057408380060d640578035010611dc522408380ca00d40418265001a0254157872503da03cc1624083800600d40198359001e020c0a7844f02b6036c056415b818a0d5c27c83590cde1dcc5fb85e2810712040574035806602941ad8359032a03ec07e81750336058422c80350006056c72d81851ce900d6032835b001a020c01a8f168107067400680831bea3cdc2f88e7481070d6c24b835904da25744b08441010506761ad835706b239547678ed51dbe000c22084971d6e26ea0cdc35b00260d6422c80ec832b029400980c516c603a4096817582ea09d203cc4f909de063c03c419386b60d5c21b412d802603ec096419186b60d5c0078baf04d60bbc3ca403381de019405d8357006636040828d5480430194010418f89f213bc2e382e90b8102e61ab8359001e005c0588225017201ba0c6c34106b60d5c4f6872e80fb019403e418b86ae))) (q (q (ReplayFast.packedGroup 5 0x442cb8005004a00442cb8455142600640048092803311cc58d8a2e8023001c008400980d21154002835b0252022c0504005800a001c7798007000a002400d8019016e00c401980031e15006600d80070095002600280071d4a002400180b68013001c00480050032020403f401980d2009c24a4011829e00ca004c00902ca00ca004c005000e002476880291b1900260028009000e00446c54009800e3b4c0148d8e800b00cc016801903ee0014004807d0006017401b819901aa042a016c0050066006401681f7001200d40218011014e04246c1404380063ba477382971b1100d600d8d99008604540524019806a006c0228f410066006402c810901490116002804502de3e5c0ec90251bba05f47004045800a01247034035805a3b946168ea1000a002401a402d805a00140ec8045006600240368d92808b00b400280330332282c0b74041806e03546ca402d800a020c0208ec1005a01146ba40839d7200240098da281030204020813e81030ac402c804d1df901fe7218e6900fe399a037c0ab01de01560b480810129013e01b81711f8e0bac0e0840c806b0664027807d006e05bc13480a30dfe1df4037816714b605fc288845d042200d2025c4d500cd01160198009801600240028003008a09b4027807f1e4501160a58004808304240b140098016010401980050006009c509841f08aa00240ef8044804f115402a80d30096058438181d3013a09cc01380910302081419d81e8808b043c084806f1c3d002600d8089085e002401f800313fe01746a080591aa1002600482308083284c01980050006107c0058041049e01240338f511e8a006c3258eec8083002c0028003020200fc700805919ca00ac6a7400b801600cc002800302d200dc0228001024200fc7e386a5020a05ec1288041013236fc04180550252352a04cc1f71f2208ec02b408380063cbc03f8f30808300cc002800b02d204841288037020a3f1c00980031b3204a46ae826d00fe3e446da400b80660264002800b0036022402082b100ba044c0b4404180060342005c00500063b8404c800b000a000c158804500ba019402081291c4201546934041856201740808cb90082020a04cc00b000a00cc009809918f2028c629800117390266001801b1b321b64024810100ce324a005c033015a0014001800b014602bc0ab83690132165c22a81290125026634a826504da361c04c8eea815f02b4005800f023902b6015800b024605a2005c00b00bd02960018e0f02be04e2043c00102c5007600d835b019e021c017801c80a709b40294071952e01c201ac26d020d005e01a8016810f00d4043409f806a) (ReplayFast.packedGroup 4 0x1c0098049011d001e003800500263662003c0130b26006c019800b000e002401081d9000a05940b58d891ac600fc04f8cfb001e320a003c00b000a00cc0b28009000e00440108d8e802300cc00481af00170014020400981de00160048007007e34ac00a803f001600440ec80330006002403b800506b600642c980211a52027c08b8c73005e025a010c1d9056203c402d821d00021a9400ec18700ad006601f800b00220764019800300120064622811301e1006607b8d50802b00fc01980110006002c004801b15321a340754011807e002c00480071a22087403a857280170024003800b1a2e01e4730400b8066002400c81d700220054128800a803300246994011802200cc0018005000e02140668ee919be3c0c038802f001900560018d45019a3d2a008c0330036287400482271e4e002e00180c901ea27ea004c0330012001c005859b002213540318ef880230154055400b8056002400280070016004400e800d000e0abc0268ef88023379c7328f090362330a005c0090056011c002835b002a002c00e807a801701bc00180ab004202a41368ce6801306a4002802b026211545098051090210b42da801100c10016002800b001100462cb83770c02024a004c00700123c0475380e10006026a004c007001200cc0358ef88013)) (q (ReplayFast.packedGroup 3 0xcc009803702c6000408086a5001e0ac4033800900b5003e00180051906022464981051979003601980050006058c0068001001e065c0248c92801f001401980030002065c046802319d10036002803302c6002e15880370002019c02d86a5001305ec00e40038066000c002c00501de022403a8162800b00240028e6a8013395401d8dc8800f00cc0038e5b197e065c0398de2800f00cc00480ef000e003401b8105001500360a081151afd002e0098d52801300cc0158d2b1cb6000c0668efa800f007c0048007007a003472d813d1535002607780331b1606bc77940079a5600ac65f40058066002c00480050042) (q (ReplayFast.packedGroup 2 0xc00380f91925001e0028003000e03747a6800500a600ca003c0070022003a003c007001900460b18039002d003e0028033010e00260028033007e00dc352872902c6003c02781210012090a007c03900be348a006c033000a0034158802100ca058c019800501f231c2006c00301a1001e0068007000a) (ReplayFast.packedGroup 0 0x2c60014019800b000a00cc001800100220022001c0050066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29544 : (runProg 6 (evenMask 217) (s29544,get4 s29544 0) p29544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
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
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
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
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h74 h75 h82 h83 h85 h89 h100 h101 h110 h111 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s29544 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3979,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1194,Z4777,Z1194,Z1194⟩,⟨Z2083,(R (R (R Z6369 u37 37) u82 82) u101 101),Z2083,Z2083⟩,⟨Z3086,(R Z7279 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z320,Z4171,Z320,Z320⟩,⟨(R u32 Z1424 32),Z5176,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2305,Z6744,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7552 u82 82) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4358,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1579 32),Z5480,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u113 Z2550 113),(R (R Z6912 u74 74) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R Z7787 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4542,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5866,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2876,(R (R Z7129 u37 37) u101 101),Z2876,Z2876⟩,Z3762⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,⟨(R u32 Z1219 32),Z4922,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2144,(R Z6433 u83 83),Z2144,Z2144⟩,⟨(R Z3127 u57 57),Z7450,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z378,Z4212,Z378,Z378⟩,⟨Z1466,Z5260,Z1466,Z1466⟩,⟨(R u48 Z2359 48),(R Z6799 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3326,(R Z7593 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z651,Z4402,Z651,Z651⟩,⟨(R u32 Z1629 32),Z5564,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2676 u115 115),(R Z6967 u83 83),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3555,(R (R Z7806 u37 37) u101 101),Z3555,Z3555⟩⟩,⟨⟨Z1008,Z4634,Z1008,Z1008⟩,⟨(R u100 Z1864 100),(R Z6012 u118 118),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2962,Z7155,Z2962,Z2962⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4070,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5061,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2203,(R (R Z6603 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3156,Z7484,Z3156,Z3156⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4263,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R Z1516 u85 85),Z5345,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2456 48),Z6850,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3393,(R (R Z7623 u83 83) u118 118),Z3393,Z3393⟩⟩,⟨⟨Z692,Z4450,Z692,Z692⟩,⟨(R u96 Z1652 96),Z5697,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2749,Z7024,Z2749,Z2749⟩,⟨Z3635,Z7837,Z3635,Z3635⟩⟩,⟨⟨(R u21 Z1056 21),Z4686,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R (R (R Z1974 u101 101) u110 110) u118 118),Z6148,(R (R (R Z1974 u101 101) u110 110) u118 118),(R (R (R Z1974 u101 101) u110 110) u118 118)⟩,⟨Z2993,(R Z7199 u74 74),Z2993,Z2993⟩,Z3860⟩⟩,⟨⟨⟨Z284,Z4123,Z284,Z284⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5104,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2249 48),Z6670,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3222,(R (R Z7534 u82 82) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u75 Z551 75),Z4310,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u96 Z1548 96),Z5431,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2484 112),Z6878,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3452,(R (R Z7747 u37 37) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R u75 Z761 75),Z4496,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u50 50),Z5792,(R (R (R Z1735 u2 2) u36 36) u50 50),(R (R (R Z1735 u2 2) u36 36) u50 50)⟩,⟨Z2827,(R (R Z7074 u37 37) u101 101),Z2827,Z2827⟩,Z3703⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4732,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2032 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z7249 u37 37) u74 74) u101 101),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3987,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1198 u85 85),Z4800,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6377 u82 82),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3094,(R (R Z7284 u74 74) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z328,Z4182,Z328,Z328⟩,⟨(R u32 Z1431 32),Z5186,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2318,(R (R (R Z6756 u37 37) u74 74) u101 101),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7556 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z627,Z4366,Z627,Z627⟩,⟨(R u96 Z1599 96),Z5503,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2628,(R Z6932 u82 82),Z2628,Z2628⟩,⟨Z3505,Z7794,Z3505,Z3505⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4594,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u100 Z1848 100),Z5870,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2890 u118 118),Z7136,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3767⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4043,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u96 Z1235 96),Z4932,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2156,Z6542,Z2156,Z2156⟩,⟨Z3134,Z7455,Z3134,Z3134⟩⟩,⟨⟨Z383,Z4230,Z383,Z383⟩,⟨Z1476,Z5264,Z1476,Z1476⟩,⟨(R u48 Z2363 48),(R Z6804 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z658,Z4411,Z658,Z658⟩,⟨(R u32 Z1634 32),Z5586,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u49 (R u21 Z2688 21) 49),Z7000,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3561,(R (R (R Z7810 u37 37) u101 101) u118 118),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4654,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u100 Z1868 100),(R Z6045 u82 82),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7161,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4086,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u25 Z1312 25),Z5066,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u75 Z2219 75),(R (R Z6616 u37 37) u101 101),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3165,(R (R Z7495 u82 82) u83 83),Z3165,Z3165⟩⟩,⟨⟨Z472,Z4279,Z472,Z472⟩,⟨(R u32 Z1520 32),Z5372,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2460 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3399,(R Z7628 u83 83),Z3399,Z3399⟩⟩,⟨⟨Z705,Z4458,Z705,Z705⟩,⟨(R u96 Z1656 96),Z5727,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2757 u50 50),(R Z7030 u118 118),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3642,Z7842,Z3642,Z3642⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4702,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R Z1998 u37 37),Z6156,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2997,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z2997,Z2997⟩,Z3864⟩⟩,⟨⟨⟨Z293,Z4131,Z293,Z293⟩,⟨(R u25 Z1371 25),Z5137,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨(R u112 Z2269 112),Z6698,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,(R Z7538 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4322,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u96 Z1558 96),Z5436,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z6882,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3460,(R Z7762 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z777,Z4510,Z777,Z777⟩,⟨(R u100 Z1750 100),Z5813,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2835 u115 115),(R (R (R Z7087 u37 37) u82 82) u101 101),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3710⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4737,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2045 48),(R Z6228 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3051 u115 115),(R Z7264 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1203 32),Z4900,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2122,(R Z6393 u82 82),Z2122,Z2122⟩,⟨Z3103,(R Z7402 u82 82),Z3103,Z3103⟩⟩,⟨⟨(R Z347 u67 67),Z4194,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),Z5209,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2343 u101 101) u110 110) u111 111),(R Z6762 u74 74),(R (R (R Z2343 u101 101) u110 110) u111 111),(R (R (R Z2343 u101 101) u110 110) u111 111)⟩,⟨Z3318,(R (R Z7560 u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z638,Z4378,Z638,Z638⟩,⟨(R u96 Z1603 96),Z5508,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R (R Z2652 u36 36) u50 50) u51 51),(R Z6950 u82 82),(R (R (R Z2652 u36 36) u50 50) u51 51),(R (R (R Z2652 u36 36) u50 50) u51 51)⟩,⟨Z3519,(R (R (R Z7798 u37 37) u101 101) u118 118),Z3519,Z3519⟩⟩,⟨⟨Z989,Z4606,Z989,Z989⟩,⟨(R u100 Z1853 100),Z5930,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2924 113),(R (R Z7145 u37 37) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4054,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u96 Z1242 96),Z5001,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,(R (R Z6572 u37 37) u101 101),Z2165,Z2165⟩,⟨Z3145,(R (R Z7464 u37 37) u101 101),Z3145,Z3145⟩⟩,⟨⟨Z391,Z4243,Z391,Z391⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5303,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R u48 Z2404 48),(R Z6814 u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z666,Z4422,Z666,Z666⟩,⟨(R u96 Z1644 96),Z5624,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2718 113),(R (R Z7010 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3614,(R (R Z7814 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R Z1040 u83 83),Z4663,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1936,(R Z6081 u118 118),Z1936,Z1936⟩,⟨Z2984,Z7167,Z2984,Z2984⟩,Z3842⟩⟩,⟨⟨⟨Z262,Z4098,Z262,Z262⟩,⟨(R u25 Z1316 25),Z5071,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2229,(R (R Z6628 u37 37) u101 101),Z2229,Z2229⟩,⟨Z3182,(R (R Z7499 u82 82) u83 83),Z3182,Z3182⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4294,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1530 32),Z5412,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2465 48),(R (R Z6861 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3433,Z7737,Z3433,Z3433⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4466,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5744,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2796,Z7035,Z2796,Z2796⟩,⟨Z3651,Z7850,Z3651,Z3651⟩⟩,⟨⟨Z1095,Z4715,Z1095,Z1095⟩,⟨Z2013,Z6168,Z2013,Z2013⟩,⟨Z3006,(R (R Z7211 u74 74) u82 82),Z3006,Z3006⟩,Z3870⟩⟩,⟨⟨⟨Z297,Z4146,Z297,Z297⟩,⟨(R u75 Z1396 75),Z5142,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z6726 u118 118),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,⟨Z3252,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3252,Z3252⟩⟩,⟨⟨Z580,Z4338,Z580,Z580⟩,⟨Z1570,Z5440,Z1570,Z1570⟩,⟨(R u113 Z2510 113),Z6891,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,(R (R Z7770 u37 37) u101 101),Z3465,Z3465⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4522,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1756,Z5848,Z1756,Z1756⟩,⟨Z2841,(R Z7092 u82 82),Z2841,Z2841⟩,Z3733⟩,⟨⟨(R u21 Z1151 21),Z4761,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u112 Z2064 112),(R (R Z6317 u37 37) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3056,(R (R (R Z7268 u37 37) u74 74) u101 101),Z3056,Z3056⟩,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1212 32),Z4907,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2133,(R (R (R Z6420 u37 37) u83 83) u101 101),Z2133,Z2133⟩,⟨Z3108,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3108,Z3108⟩⟩,⟨⟨(R Z352 u67 67),Z4202,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z5236,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),Z6792,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R Z7565 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z646,Z4392,Z646,Z646⟩,⟨(R u96 Z1607 96),Z5540,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u100 Z2671 100),(R Z6955 u82 82),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3525,(R (R Z7802 u37 37) u101 101),Z3525,Z3525⟩⟩,⟨⟨Z993,Z4615,Z993,Z993⟩,⟨(R u100 Z1858 100),(R Z5977 u83 83),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2936 113),(R (R Z7149 u37 37) u101 101),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3810⟩⟩,⟨⟨⟨Z194,Z4063,Z194,Z194⟩,⟨Z1250,Z5057,Z1250,Z1250⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6584 u118 118),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3152,Z7468,Z3152,Z3152⟩⟩,⟨⟨Z400,Z4255,Z400,Z400⟩,⟨Z1508,Z5309,Z1508,Z1508⟩,⟨(R u48 Z2408 48),Z6844,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R (R Z7618 u83 83) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z670,Z4439,Z670,Z670⟩,⟨(R u96 Z1648 96),Z5658,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2742,(R (R Z7014 u37 37) u101 101),Z2742,Z2742⟩,⟨Z3618,Z7819,Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1046 21),Z4674,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1950,(R Z6119 u83 83),Z1950,Z1950⟩,⟨Z2989,(R Z7195 u74 74),Z2989,Z2989⟩,Z3850⟩⟩,⟨⟨⟨Z275,Z4114,Z275,Z275⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5089,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R Z2236 u111 111),Z6648,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3206 u118 118),(R Z7528 u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u75 Z544 75),Z4302,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1534 32),Z5418,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2471 48),Z6870,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3439,(R (R (R Z7743 u37 37) u101 101) u118 118),Z3439,Z3439⟩⟩,⟨⟨Z740,Z4486,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5749,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2815,(R Z7049 u74 74),Z2815,Z2815⟩,Z3680⟩,⟨⟨(R u21 Z1102 21),Z4723,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R (R Z6204 u37 37) u74 74) u101 101),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3031,(R (R Z7220 u74 74) u83 83),Z3031,Z3031⟩,Z3876⟩⟩,⟨⟨⟨Z302,Z4158,Z302,Z302⟩,⟨(R u32 Z1414 32),Z5146,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 (R u100 Z2286 100) 112),Z6738,(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,⟨(R Z3261 u111 111),(R Z7546 u82 82),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z591,Z4350,Z591,Z591⟩,⟨(R u32 Z1575 32),Z5456,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2518 113),Z6899,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3491,(R (R Z7774 u37 37) u101 101),Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4535,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u36 36) u51 51),Z5859,(R (R (R Z1788 u3 3) u36 36) u51 51),(R (R (R Z1788 u3 3) u36 36) u51 51)⟩,⟨Z2865,(R (R Z7102 u83 83) u118 118),Z2865,Z2865⟩,Z3758⟩,⟨⟨(R u21 Z1164 21),Z4769,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u112 Z2071 112),Z6328,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3078,(R (R Z7273 u74 74) u118 118),Z3078,Z3078⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3982,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4778,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,(R (R (R Z6370 u37 37) u82 82) u101 101),Z2084,Z2084⟩,⟨Z3087,(R Z7280 u74 74),Z3087,Z3087⟩⟩,⟨⟨(R Z321 u3 3),Z4174,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1425 32),Z5183,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2308,Z6747,Z2308,Z2308⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7553 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z618,Z4359,Z618,Z618⟩,⟨(R u32 Z1580 32),Z5484,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2551 113),(R Z6913 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,(R Z7790 u118 118),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4546,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1845 100),Z5867,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2885,Z7131,Z2885,Z2885⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4034,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,⟨(R u32 Z1221 32),Z4923,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2145,(R Z6444 u83 83),Z2145,Z2145⟩,⟨(R Z3130 u57 57),Z7452,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z379,Z4218,Z379,Z379⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5261,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R u48 Z2360 48),(R Z6800 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3327,(R Z7594 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z652,Z4406,Z652,Z652⟩,⟨(R u32 Z1630 32),Z5565,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2681,(R (R Z6993 u37 37) u101 101),Z2681,Z2681⟩,⟨Z3557,(R (R Z7807 u37 37) u101 101),Z3557,Z3557⟩⟩,⟨⟨Z1015,Z4638,Z1015,Z1015⟩,⟨(R u100 Z1865 100),Z6026,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2965,(R Z7158 u118 118),Z2965,Z2965⟩,Z3826⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4074,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5062,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨(R Z2212 u11 11),(R (R Z6604 u37 37) u101 101),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3157,(R (R Z7492 u82 82) u83 83),Z3157,Z3157⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4266,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5362,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2457 48),Z6853,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,(R (R Z7625 u83 83) u118 118),Z3394,Z3394⟩⟩,⟨⟨Z694,Z4452,Z694,Z694⟩,⟨(R u96 Z1653 96),Z5704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2750,(R Z7027 u118 118),Z2750,Z2750⟩,⟨Z3637,Z7838,Z3637,Z3637⟩⟩,⟨⟨(R u21 Z1058 21),Z4690,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6150 u118 118),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2994,(R (R (R Z7202 u74 74) u82 82) u83 83),Z2994,Z2994⟩,Z3861⟩⟩,⟨⟨⟨Z287,Z4124,Z287,Z287⟩,⟨(R (R Z1359 u74 74) u82 82),Z5116,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2254 48),(R Z6680 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3226,(R Z7535 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u75 Z557 75),Z4314,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1549 96),Z5432,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2485 112),Z6879,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3454,(R Z7749 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u75 Z762 75),Z4498,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R (R Z1736 u2 2) u36 36) u50 50),Z5794,(R (R (R Z1736 u2 2) u36 36) u50 50),(R (R (R Z1736 u2 2) u36 36) u50 50)⟩,⟨Z2828,Z7081,Z2828,Z2828⟩,Z3704⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4733,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2038 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3047 u115 115),(R (R (R Z7257 u37 37) u74 74) u101 101),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1199 u83 83),Z4812,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2110,(R Z6380 u82 82),Z2110,Z2110⟩,⟨Z3099,(R Z7287 u74 74),Z3099,Z3099⟩⟩,⟨⟨Z334,Z4183,Z334,Z334⟩,⟨(R u32 Z1432 32),Z5189,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2319 u37 37),(R Z6758 u74 74),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7557 u82 82) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z628,Z4370,Z628,Z628⟩,⟨(R u96 Z1600 96),Z5504,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2646,(R Z6941 u118 118),Z2646,Z2646⟩,⟨Z3506,Z7795,Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4596,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1850 100),Z5871,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2891,(R (R Z7137 u37 37) u101 101),Z2891,Z2891⟩,Z3769⟩⟩,⟨⟨⟨Z181,Z4046,Z181,Z181⟩,⟨(R u96 Z1236 96),Z4939,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2159,(R Z6552 u118 118),Z2159,Z2159⟩,⟨Z3135,(R (R Z7461 u37 37) u101 101),Z3135,Z3135⟩⟩,⟨⟨Z385,Z4234,Z385,Z385⟩,⟨(R u25 Z1478 25),Z5265,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨(R u48 Z2364 48),(R Z6805 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3335,Z3335⟩⟩,⟨⟨Z659,Z4414,Z659,Z659⟩,⟨(R u32 Z1639 32),Z5597,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u49 Z2692 49),(R (R Z7001 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3564,(R (R (R Z7811 u37 37) u101 101) u118 118),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4656,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R u100 Z1869 100),(R Z6048 u82 82),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2978,Z7162,Z2978,Z2978⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u25 Z1313 25),Z5067,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2223,(R (R Z6618 u37 37) u101 101),Z2223,Z2223⟩,⟨Z3176,(R (R (R Z7496 u82 82) u83 83) u118 118),Z3176,Z3176⟩⟩,⟨⟨Z475,Z4282,Z475,Z475⟩,⟨(R u32 Z1521 32),Z5399,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2461 48),(R (R (R Z6858 u37 37) u101 101) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R Z7629 u83 83),Z3417,Z3417⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4459,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),Z5733,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2787,Z7031,Z2787,Z2787⟩,⟨Z3644,(R Z7847 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4710,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R Z2001 u37 37),Z6158,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2998,(R (R Z7208 u74 74) u82 82),Z2998,Z2998⟩,Z3866⟩⟩,⟨⟨⟨Z294,Z4134,Z294,Z294⟩,⟨(R u25 Z1373 25),Z5139,(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨(R u112 (R u100 Z2273 100) 112),Z6712,(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨Z3235,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3235,Z3235⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4326,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1559 96),Z5437,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u113 Z2507 113),Z6883,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,Z7764,Z3462,Z3462⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4511,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u100 Z1751 100),Z5816,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2836 u115 115),(R Z7089 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3716⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4740,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u48 Z2050 48),(R Z6232 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R (R (R Z7265 u37 37) u74 74) u101 101),Z3052,Z3052⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1206 32),Z4903,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2128,(R Z6397 u82 82),Z2128,Z2128⟩,⟨Z3104,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3104,Z3104⟩⟩,⟨⟨(R Z348 u67 67),Z4196,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),Z5211,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6763 u74 74),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3319,(R Z7561 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R Z639 u9 9),Z4379,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1604 96),Z5524,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u100 Z2666 100),(R (R (R Z6951 u37 37) u82 82) u101 101),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3521,(R (R Z7799 u37 37) u101 101),Z3521,Z3521⟩⟩,⟨⟨Z990,Z4610,Z990,Z990⟩,⟨(R u100 Z1854 100),Z5951,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2927 113),(R (R Z7146 u37 37) u101 101),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4056,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u96 Z1244 96),Z5007,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2170,Z6574,Z2170,Z2170⟩,⟨Z3146,(R (R Z7465 u37 37) u101 101),Z3146,Z3146⟩⟩,⟨⟨Z392,Z4246,Z392,Z392⟩,⟨(R u25 Z1485 25),Z5304,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨(R u48 Z2405 48),(R Z6815 u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z667,Z4426,Z667,Z667⟩,⟨(R u96 Z1645 96),Z5648,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z7011 u37 37) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118),(R (R (R Z2731 u85 85) u101 101) u118 118)⟩,⟨Z3615,(R (R Z7815 u37 37) u101 101),Z3615,Z3615⟩⟩,⟨⟨(R Z1041 u82 82),Z4666,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1941,(R Z6084 u118 118),Z1941,Z1941⟩,⟨Z2985,Z7168,Z2985,Z2985⟩,Z3847⟩⟩,⟨⟨⟨Z263,Z4102,Z263,Z263⟩,⟨(R u25 Z1317 25),Z5072,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u75 Z2230 75),Z6630,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3184,(R Z7522 u82 82),Z3184,Z3184⟩⟩,⟨⟨(R u75 Z539 75),Z4296,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u32 Z1531 32),Z5413,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2466 48),(R (R Z6862 u37 37) u101 101),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3434,Z7740,Z3434,Z3434⟩⟩,⟨⟨Z724,Z4470,Z724,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5745,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2797,(R Z7044 u74 74),Z2797,Z2797⟩,⟨Z3671,Z7851,Z3671,Z3671⟩⟩,⟨⟨(R u21 Z1098 21),Z4718,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2022,(R (R Z6180 u74 74) u82 82),Z2022,Z2022⟩,⟨Z3009,(R (R Z7212 u74 74) u82 82),Z3009,Z3009⟩,Z3873⟩⟩,⟨⟨⟨Z298,Z4147,Z298,Z298⟩,⟨(R u75 Z1405 75),Z5143,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u112 Z2280 112),Z6730,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3255,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3255,Z3255⟩⟩,⟨⟨(R Z586 u11 11),Z4342,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1572,Z5441,Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R (R Z6893 u37 37) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3467,(R (R (R Z7771 u37 37) u101 101) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4526,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1763,Z5849,Z1763,Z1763⟩,⟨Z2853,(R Z7097 u83 83),Z2853,Z2853⟩,Z3735⟩,⟨⟨(R u21 Z1159 21),Z4763,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u112 Z2065 112),(R (R Z6318 u37 37) u101 101),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3067,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3067,Z3067⟩,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4022,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1215 32),Z4910,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2134,(R Z6422 u83 83),Z2134,Z2134⟩,⟨Z3109,(R Z7422 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z354,Z4206,Z354,Z354⟩,⟨(R u96 Z1456 96),Z5247,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,(R Z7566 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z647,Z4394,Z647,Z647⟩,⟨(R u96 Z1608 96),Z5541,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2672,(R Z6956 u82 82),Z2672,Z2672⟩,⟨Z3540,(R (R (R Z7803 u37 37) u101 101) u118 118),Z3540,Z3540⟩⟩,⟨⟨Z999,Z4618,Z999,Z999⟩,⟨(R u100 Z1859 100),(R (R Z6000 u37 37) u101 101),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2946,(R (R Z7150 u37 37) u101 101),Z2946,Z2946⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4064,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u25 Z1255 25),Z5058,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6598,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3153,(R Z7469 u118 118),Z3153,Z3153⟩⟩,⟨⟨Z403,Z4258,Z403,Z403⟩,⟨(R (R Z1513 u85 85) u89 89),Z5312,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2409 48),Z6846,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,(R Z7619 u83 83),Z3385,Z3385⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2743,(R (R Z7015 u37 37) u101 101),Z2743,Z2743⟩,⟨Z3619,(R Z7824 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1050 21),Z4676,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1963,(R Z6120 u83 83),Z1963,Z1963⟩,⟨Z2990,(R Z7196 u74 74),Z2990,Z2990⟩,Z3854⟩⟩,⟨⟨⟨Z276,Z4115,Z276,Z276⟩,⟨(R (R Z1355 u82 82) u89 89),Z5091,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2242,(R Z6656 u118 118),Z2242,Z2242⟩,⟨(R (R Z3208 u110 110) u118 118),(R (R (R Z7531 u37 37) u82 82) u101 101),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z545 75),Z4303,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1535 32),Z5423,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2481 112),Z6872,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3443,(R (R Z7744 u37 37) u101 101),Z3443,Z3443⟩⟩,⟨⟨(R Z747 u11 11),Z4490,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5750,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2821,(R Z7050 u74 74),Z2821,Z2821⟩,Z3684⟩,⟨⟨(R u21 Z1105 21),Z4726,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z2028 u111 111),(R Z6206 u74 74),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3032,(R (R Z7221 u74 74) u83 83),Z3032,Z3032⟩,Z3877⟩⟩,⟨⟨⟨Z308,Z4162,Z308,Z308⟩,⟨(R u32 Z1418 32),Z5147,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2287 112),Z6739,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3262 u111 111),(R (R Z7547 u82 82) u118 118),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R u75 Z599 75),Z4352,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1576 32),Z5459,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2519 113),Z6900,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3493,(R (R Z7775 u37 37) u101 101),Z3493,Z3493⟩⟩,⟨⟨Z894,Z4536,Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u36 36) u51 51),Z5862,(R (R (R Z1789 u3 3) u36 36) u51 51),(R (R (R Z1789 u3 3) u36 36) u51 51)⟩,⟨Z2866,(R Z7103 u83 83),Z2866,Z2866⟩,Z3759⟩,⟨⟨Z1167,Z4770,Z1167,Z1167⟩,⟨(R u112 (R u100 Z2073 100) 112),Z6336,(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3080,(R Z7274 u74 74),Z3080,Z3080⟩,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4779,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2107 u9 9) u57 57),(R (R (R Z6372 u37 37) u82 82) u101 101),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3088,(R Z7282 u74 74),Z3088,Z3088⟩⟩,⟨⟨(R Z323 u3 3),Z4178,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u32 Z1426 32),Z5184,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2311,(R (R Z6750 u74 74) u82 82),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7554 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z621,Z4362,Z621,Z621⟩,⟨(R u32 Z1581 32),Z5486,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2556 113),(R Z6914 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3501,Z7791,Z3501,Z3501⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4550,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u100 Z1846 100),Z5868,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2887 u118 118),Z7133,(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z3764⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u36 36),Z4038,(R (R (R Z165 u2 2) u3 3) u36 36),(R (R (R Z165 u2 2) u3 3) u36 36)⟩,⟨(R u96 Z1229 96),Z4924,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2146,(R Z6446 u83 83),Z2146,Z2146⟩,⟨Z3132,(R (R Z7453 u37 37) u101 101),Z3132,Z3132⟩⟩,⟨⟨Z380,Z4222,Z380,Z380⟩,⟨(R u25 Z1473 25),Z5262,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨(R u48 Z2361 48),(R Z6802 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3328,Z3328⟩⟩,⟨⟨Z653,Z4407,Z653,Z653⟩,⟨(R u32 Z1631 32),Z5582,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u49 Z2682 49),(R Z6996 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3559,(R (R (R Z7808 u37 37) u101 101) u118 118),Z3559,Z3559⟩⟩,⟨⟨Z1034,Z4646,Z1034,Z1034⟩,⟨(R u100 Z1866 100),(R Z6035 u74 74),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7159,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3827⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4078,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1307,Z5064,Z1307,Z1307⟩,⟨Z2217,(R (R Z6608 u37 37) u101 101),Z2217,Z2217⟩,⟨Z3158,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z450 65),Z4270,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5368,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2458 48),Z6855,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,(R (R Z7626 u83 83) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z695,Z4454,Z695,Z695⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2754,(R Z7028 u118 118),Z2754,Z2754⟩,⟨Z3639,Z7839,Z3639,Z3639⟩⟩,⟨⟨(R u21 Z1062 21),Z4694,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1977,Z6153,Z1977,Z1977⟩,⟨Z2995,(R (R Z7205 u74 74) u82 82),Z2995,Z2995⟩,Z3862⟩⟩,⟨⟨⟨Z288,Z4126,Z288,Z288⟩,⟨Z1360,Z5126,Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R Z6684 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3229,(R Z7536 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z4318,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u96 Z1556 96),Z5434,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z6880,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,⟨Z3455,Z7755,Z3455,Z3455⟩⟩,⟨⟨(R u75 Z767 75),Z4502,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5800,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2833,(R (R Z7082 u82 82) u83 83),Z2833,Z2833⟩,Z3706⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4734,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨(R u48 Z2039 48),(R Z6218 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3049 u115 115),(R Z7261 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4848,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2113,(R (R Z6381 u82 82) u118 118),Z2113,Z2113⟩,⟨Z3100,(R Z7290 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z335,Z4186,Z335,Z335⟩,⟨(R u96 Z1440 96),Z5192,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,(R Z6760 u74 74),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7558 u82 82) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z633,Z4374,Z633,Z633⟩,⟨(R u96 Z1601 96),Z5505,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R (R Z2649 u36 36) u50 50) u51 51),Z6945,(R (R (R Z2649 u36 36) u50 50) u51 51),(R (R (R Z2649 u36 36) u50 50) u51 51)⟩,⟨Z3515,Z7796,Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4598,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1851 100),Z5872,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2892 u118 118),Z7141,(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3771⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4050,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u96 Z1238 96),Z4953,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2162,Z6553,Z2162,Z2162⟩,⟨Z3139,(R (R Z7462 u37 37) u101 101),Z3139,Z3139⟩⟩,⟨⟨Z386,Z4238,Z386,Z386⟩,⟨Z1482,Z5266,Z1482,Z1482⟩,⟨(R u48 Z2402 48),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R (R (R (R Z7607 u37 37) u83 83) u101 101) u118 118),Z3337,Z3337⟩⟩,⟨⟨Z660,Z4418,Z660,Z660⟩,⟨(R u32 Z1642 32),Z5603,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z7004 u118 118),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3579,(R (R Z7812 u37 37) u101 101),Z3579,Z3579⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4658,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u100 Z1870 100),(R (R Z6070 u37 37) u101 101),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2979,(R Z7163 u118 118),Z2979,Z2979⟩,Z3831⟩⟩,⟨⟨⟨Z247,Z4094,Z247,Z247⟩,⟨(R u25 Z1314 25),Z5069,(R u25 Z1314 25),(R u25 Z1314 25)⟩,⟨(R u75 Z2224 75),(R (R Z6620 u37 37) u101 101),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3180,(R (R Z7497 u82 82) u83 83),Z3180,Z3180⟩⟩,⟨⟨Z478,Z4286,Z478,Z478⟩,⟨(R u32 Z1522 32),Z5410,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2462 48),(R (R Z6859 u37 37) u101 101),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3418,(R Z7631 u83 83),Z3418,Z3418⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4462,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1658 96),Z5738,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2789,Z7032,Z2789,Z2789⟩,⟨Z3647,(R Z7848 u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4711,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2002,Z6162,Z2002,Z2002⟩,⟨Z2999,(R (R Z7209 u74 74) u82 82),Z2999,Z2999⟩,Z3868⟩⟩,⟨⟨⟨Z295,Z4138,Z295,Z295⟩,⟨(R u25 Z1375 25),Z5140,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨(R u112 Z2274 112),Z6713,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3236,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3236,Z3236⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z4327,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u96 Z1560 96),Z5438,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2508 113),(R Z6887 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z7765,Z3463,Z3463⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4512,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u100 Z1752 100),Z5833,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2838 u115 115),(R (R Z7090 u82 82) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3719⟩,⟨⟨Z1148,Z4751,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R Z6293 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R (R (R Z7266 u37 37) u74 74) u101 101),Z3054,Z3054⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4006,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u32 Z1209 32),Z4904,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2130,(R (R (R Z6417 u37 37) u83 83) u101 101),Z2130,Z2130⟩,⟨Z3105,(R (R Z7406 u82 82) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R Z349 u67 67),Z4198,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),Z5217,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R Z6785 u37 37) u101 101),(R (R (R Z2345 u101 101) u110 110) u111 111),(R (R (R Z2345 u101 101) u110 110) u111 111)⟩,⟨Z3320,(R Z7562 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z644 u9 9),Z4386,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1605 96),Z5528,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u100 Z2668 100),(R Z6953 u82 82),(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3522,(R (R Z7800 u37 37) u101 101),Z3522,Z3522⟩⟩,⟨⟨Z991,Z4611,Z991,Z991⟩,⟨(R u100 Z1856 100),(R Z5964 u74 74),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2930 113),(R (R (R Z7147 u37 37) u101 101) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4058,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u96 Z1245 96),Z5053,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,Z6580,Z2176,Z2176⟩,⟨Z3147,(R (R Z7466 u37 37) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z395,Z4250,Z395,Z395⟩,⟨(R u21 Z1486 21),Z5305,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2406 48),(R Z6816 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R (R (R Z7611 u37 37) u83 83) u101 101),Z3352,Z3352⟩⟩,⟨⟨Z668,Z4434,Z668,Z668⟩,⟨(R u96 Z1646 96),Z5649,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2736,(R (R Z7012 u37 37) u101 101),Z2736,Z2736⟩,⟨Z3616,(R (R Z7816 u37 37) u101 101),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1044 21),Z4667,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1943,(R Z6104 u74 74),Z1943,Z1943⟩,⟨Z2986,Z7169,Z2986,Z2986⟩,Z3848⟩⟩,⟨⟨⟨Z267,Z4106,Z267,Z267⟩,⟨Z1327,Z5075,Z1327,Z1327⟩,⟨(R u75 Z2231 75),(R Z6636 u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3191,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3191,Z3191⟩⟩,⟨⟨(R u75 Z541 75),Z4298,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u32 Z1532 32),Z5414,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2467 48),Z6863,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3436,(R (R Z7741 u37 37) u101 101),Z3436,Z3436⟩⟩,⟨⟨Z738,Z4478,Z738,Z738⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5746,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2807,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2807,Z2807⟩,⟨Z3672,Z7852,Z3672,Z3672⟩⟩,⟨⟨(R u21 Z1100 21),Z4720,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R Z2024 u101 101) u111 111),(R (R (R Z6201 u37 37) u74 74) u101 101),(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3018,(R (R Z7217 u74 74) u83 83),Z3018,Z3018⟩,Z3874⟩⟩,⟨⟨⟨Z299,Z4148,Z299,Z299⟩,⟨(R (R Z1408 u83 83) u89 89),Z5144,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨(R u112 Z2281 112),(R Z6734 u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3258 u111 111),(R (R (R Z7544 u37 37) u82 82) u101 101),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z588 u11 11),Z4343,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1573 32),Z5442,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2516 113),(R Z6896 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3488,(R (R Z7772 u37 37) u101 101),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4530,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z5852,Z1765,Z1765⟩,⟨Z2862,(R (R (R Z7099 u37 37) u83 83) u101 101),Z2862,Z2862⟩,Z3739⟩,⟨⟨(R u21 Z1160 21),Z4767,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z6319 u37 37) u101 101),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,⟨Z3075,(R (R (R Z7270 u37 37) u74 74) u101 101),Z3075,Z3075⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4023,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R u32 Z1216 32),Z4916,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2135,(R Z6425 u83 83),Z2135,Z2135⟩,⟨Z3115,(R (R Z7445 u37 37) u101 101),Z3115,Z3115⟩⟩,⟨⟨Z366,Z4210,Z366,Z366⟩,⟨(R u96 Z1457 96),Z5257,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),(R Z6797 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3324,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z648,Z4398,Z648,Z648⟩,⟨(R u32 Z1627 32),Z5555,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u100 Z2673 100),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u100 Z2673 100),(R u100 Z2673 100)⟩,⟨Z3543,(R (R Z7804 u37 37) u101 101),Z3543,Z3543⟩⟩,⟨⟨Z1002,Z4622,Z1002,Z1002⟩,⟨(R u100 Z1860 100),Z6002,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2958,(R (R Z7151 u37 37) u101 101),Z2958,Z2958⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4066,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5059,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z6601 u37 37) u101 101),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3154,Z7476,Z3154,Z3154⟩⟩,⟨⟨Z404,Z4260,Z404,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),Z5314,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),Z6847,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3388,(R Z7620 u83 83),Z3388,Z3388⟩⟩,⟨⟨Z676,Z4444,Z676,Z676⟩,⟨(R u96 Z1650 96),Z5686,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2744,(R Z7017 u118 118),Z2744,Z2744⟩,⟨Z3620,Z7828,Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1051 21),Z4678,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R Z6137 u37 37) u101 101),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z2991,(R (R Z7197 u74 74) u118 118),Z2991,Z2991⟩,Z3858⟩⟩,⟨⟨⟨Z277,Z4118,Z277,Z277⟩,⟨(R (R Z1356 u74 74) u89 89),Z5100,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2243 48),Z6664,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7532 u82 82),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z548 75),Z4306,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1546 96),Z5427,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2482 112),Z6873,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3447,(R (R Z7745 u37 37) u101 101),Z3447,Z3447⟩⟩,⟨⟨Z748,Z4492,Z748,Z748⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨Z2822,(R Z7051 u74 74),Z2822,Z2822⟩,Z3697⟩,⟨⟨Z1113,Z4730,Z1113,Z1113⟩,⟨(R (R Z2029 u101 101) u111 111),(R Z6209 u74 74),(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3035,(R (R Z7223 u74 74) u83 83),Z3035,Z3035⟩,Z3878⟩⟩,⟨⟨⟨Z309,Z4164,Z309,Z309⟩,⟨(R u32 Z1419 32),Z5158,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2295,(R (R Z6740 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3264,(R Z7548 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u75 Z600 75),Z4354,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1577 32),Z5473,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2520 113),(R (R Z6903 u74 74) u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3495,Z7785,Z3495,Z3495⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4538,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5864,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2872,(R Z7104 u83 83),Z2872,Z2872⟩,Z3760⟩,⟨⟨Z1173,Z4771,Z1173,Z1173⟩,⟨(R u112 (R u100 Z2074 100) 112),Z6344,(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3081,(R Z7275 u74 74),Z3081,Z3081⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4782,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6374 u82 82),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3093,(R (R Z7283 u74 74) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z326 u3 3),Z4179,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u32 Z1430 32),Z5185,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R (R Z6751 u74 74) u83 83),Z2314,Z2314⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7555 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z622,Z4363,Z622,Z622⟩,⟨(R u32 Z1582 32),Z5487,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2574 u82 82) u118 118),(R Z6916 u74 74),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3503,Z7793,Z3503,Z3503⟩⟩,⟨⟨Z941,Z4590,Z941,Z941⟩,⟨(R u100 Z1847 100),Z5869,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2888 u118 118),Z7135,(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z3765⟩⟩,⟨⟨⟨Z178,Z4042,Z178,Z178⟩,⟨(R u96 Z1232 96),Z4926,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2151,(R (R Z6540 u37 37) u101 101),Z2151,Z2151⟩,⟨Z3133,Z7454,Z3133,Z3133⟩⟩,⟨⟨Z382,Z4226,Z382,Z382⟩,⟨(R u21 Z1474 21),Z5263,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2362 48),(R Z6803 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R Z7601 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z654,Z4410,Z654,Z654⟩,⟨(R u32 Z1633 32),Z5583,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u49 Z2686 49),Z6998,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3560,(R (R (R Z7809 u37 37) u101 101) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z1035,Z4650,Z1035,Z1035⟩,⟨(R u100 Z1867 100),(R Z6036 u74 74),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7160,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u25 Z1309 25),Z5065,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2218,(R (R (R Z6612 u37 37) u101 101) u118 118),Z2218,Z2218⟩,⟨Z3163,(R (R Z7494 u82 82) u83 83),Z3163,Z3163⟩⟩,⟨⟨Z471,Z4278,Z471,Z471⟩,⟨Z1519,Z5371,Z1519,Z1519⟩,⟨(R u48 Z2459 48),(R (R Z6856 u37 37) u101 101),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3397,(R Z7627 u83 83),Z3397,Z3397⟩⟩,⟨⟨Z697,Z4455,Z697,Z697⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2756 u50 50),(R Z7029 u118 118),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3641,Z7841,Z3641,Z3641⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4698,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1996,Z6155,Z1996,Z1996⟩,⟨Z2996,(R (R Z7206 u74 74) u82 82),Z2996,Z2996⟩,Z3863⟩⟩,⟨⟨⟨Z289,Z4130,Z289,Z289⟩,⟨(R u25 Z1362 25),Z5127,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R u48 Z2261 48),(R Z6686 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3232,(R Z7537 u82 82),Z3232,Z3232⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z4320,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u96 Z1557 96),Z5435,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u49 Z2500 49),Z6881,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,Z7758,Z3456,Z3456⟩⟩,⟨⟨(R Z774 u111 111),Z4506,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u100 Z1749 100),Z5812,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2834 u115 115),(R Z7085 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3708⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4736,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2044 48),(R Z6224 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3050 u115 115),(R Z7262 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1201,Z4854,Z1201,Z1201⟩,⟨Z2116,(R (R Z6384 u82 82) u118 118),Z2116,Z2116⟩,⟨Z3101,(R Z7291 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z346,Z4190,Z346,Z346⟩,⟨(R u96 Z1444 96),Z5197,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u111 111),(R Z6761 u74 74),(R (R (R Z2342 u101 101) u110 110) u111 111),(R (R (R Z2342 u101 101) u110 110) u111 111)⟩,⟨Z3317,(R (R Z7559 u82 82) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z634,Z4375,Z634,Z634⟩,⟨(R u96 Z1602 96),Z5506,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R Z6946 u82 82) u83 83),(R (R (R Z2651 u36 36) u50 50) u51 51),(R (R (R Z2651 u36 36) u50 50) u51 51)⟩,⟨Z3517,(R (R Z7797 u37 37) u101 101),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4602,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u100 Z1852 100),(R (R Z5922 u37 37) u101 101),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2921 113),Z7144,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3773⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,⟨(R u96 Z1241 96),Z4959,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,(R (R Z6570 u37 37) u101 101),Z2164,Z2164⟩,⟨Z3141,(R (R (R Z7463 u37 37) u101 101) u118 118),Z3141,Z3141⟩⟩,⟨⟨Z389,Z4242,Z389,Z389⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5267,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨(R u48 Z2403 48),(R Z6812 u83 83),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3339,Z3339⟩⟩,⟨⟨Z665,Z4419,Z665,Z665⟩,⟨(R u96 Z1643 96),Z5606,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7009 u37 37) u101 101),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3613,(R (R Z7813 u37 37) u101 101),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4662,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1924,(R (R Z6072 u37 37) u101 101),Z1924,Z1924⟩,⟨Z2983,(R Z7166 u118 118),Z2983,Z2983⟩,Z3832⟩⟩,⟨⟨⟨Z261,Z4096,Z261,Z261⟩,⟨(R u25 Z1315 25),Z5070,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u75 Z2225 75),(R (R Z6624 u37 37) u101 101),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3181,(R (R Z7498 u82 82) u83 83),Z3181,Z3181⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4290,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5411,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2464 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3420,(R (R Z7733 u37 37) u101 101),Z3420,Z3420⟩⟩,⟨⟨(R Z721 u110 110),Z4463,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1659,Z5743,Z1659,Z1659⟩,⟨Z2795,Z7033,Z2795,Z2795⟩,⟨Z3649,Z7849,Z3649,Z3649⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4714,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2010,Z6166,Z2010,Z2010⟩,⟨Z3005,(R (R (R Z7210 u74 74) u82 82) u118 118),Z3005,Z3005⟩,Z3869⟩⟩,⟨⟨⟨Z296,Z4142,Z296,Z296⟩,⟨(R Z1385 u11 11),Z5141,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2275 112),(R (R Z6723 u37 37) u101 101),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3248,(R (R (R (R Z7541 u37 37) u82 82) u101 101) u118 118),Z3248,Z3248⟩⟩,⟨⟨Z565,Z4334,Z565,Z565⟩,⟨(R u96 Z1561 96),Z5439,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2509 113),(R Z6888 u83 83),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,(R (R Z7769 u37 37) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4518,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u100 Z1753 100),Z5837,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2839 u115 115),(R Z7091 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3724⟩,⟨⟨(R u21 Z1149 21),Z4757,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u112 (R u100 Z2061 100) 112),(R Z6295 u82 82),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3055,(R (R (R (R Z7267 u37 37) u74 74) u101 101) u118 118),Z3055,Z3055⟩,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u32 Z1210 32),Z4906,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2131,(R (R (R Z6418 u37 37) u83 83) u101 101),Z2131,Z2131⟩,⟨Z3107,(R Z7408 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R Z351 u67 67),Z4200,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1451 96),Z5224,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2346 u101 101) u110 110),Z6787,(R (R Z2346 u101 101) u110 110),(R (R Z2346 u101 101) u110 110)⟩,⟨Z3321,(R Z7563 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z645,Z4390,Z645,Z645⟩,⟨(R u96 Z1606 96),Z5537,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u100 Z2670 100),(R (R Z6954 u82 82) u118 118),(R u100 Z2670 100),(R u100 Z2670 100)⟩,⟨Z3524,(R (R Z7801 u37 37) u101 101),Z3524,Z3524⟩⟩,⟨⟨Z992,Z4614,Z992,Z992⟩,⟨(R u100 Z1857 100),(R Z5973 u82 82),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2933 113),(R (R Z7148 u37 37) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3799⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4062,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1247 96),Z5056,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6582 u118 118),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3151,(R (R Z7467 u37 37) u101 101),Z3151,Z3151⟩⟩,⟨⟨Z398,Z4254,Z398,Z398⟩,⟨Z1502,Z5306,Z1502,Z1502⟩,⟨(R u48 Z2407 48),(R (R Z6840 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3375,(R Z7615 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z669,Z4438,Z669,Z669⟩,⟨(R u96 Z1647 96),Z5652,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2737,(R (R Z7013 u37 37) u101 101),Z2737,Z2737⟩,⟨Z3617,(R (R Z7817 u37 37) u101 101),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1045 21),Z4670,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R Z1946 u37 37),(R Z6115 u82 82),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2988,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2988,Z2988⟩,Z3849⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4110,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1333,Z5077,Z1333,Z1333⟩,⟨(R u75 Z2235 75),Z6642,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3205 u110 110) u118 118),(R Z7524 u82 82),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨(R u75 Z542 75),Z4299,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u32 Z1533 32),Z5417,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2469 48),(R Z6869 u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3437,(R (R Z7742 u37 37) u101 101),Z3437,Z3437⟩⟩,⟨⟨Z739,Z4482,Z739,Z739⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2810 u51 51),(R Z7046 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3675⟩,⟨⟨(R u21 Z1101 21),Z4722,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2025 u101 101) u111 111),(R (R (R Z6202 u37 37) u74 74) u101 101),(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z3875⟩⟩,⟨⟨⟨Z300,Z4154,Z300,Z300⟩,⟨Z1413,Z5145,Z1413,Z1413⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6735 u83 83),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R Z3260 u111 111),(R (R (R Z7545 u37 37) u82 82) u101 101),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z590 u11 11),Z4346,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1574 32),Z5453,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2517 113),Z6897,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3489,(R (R Z7773 u37 37) u101 101),Z3489,Z3489⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4534,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u36 36) u51 51),Z5858,(R (R Z1786 u36 36) u51 51),(R (R Z1786 u36 36) u51 51)⟩,⟨Z2864,(R Z7101 u83 83),Z2864,Z2864⟩,Z3756⟩,⟨⟨(R u21 Z1161 21),Z4768,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u112 Z2070 112),(R (R Z6320 u37 37) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3077,(R (R (R Z7271 u37 37) u74 74) u101 101),Z3077,Z3077⟩,Z3971⟩⟩⟩,⟨⟨⟨⟨Z141,Z4026,Z141,Z141⟩,⟨(R u32 Z1218 32),Z4921,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,(R (R Z6432 u83 83) u118 118),Z2136,Z2136⟩,⟨Z3121,Z7447,Z3121,Z3121⟩⟩,⟨⟨Z377,Z4211,Z377,Z377⟩,⟨(R u96 Z1458 96),Z5259,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3325,(R Z7590 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z650,Z4399,Z650,Z650⟩,⟨(R u32 Z1628 32),Z5563,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u100 Z2674 100),(R (R Z6966 u83 83) u118 118),(R u100 Z2674 100),(R u100 Z2674 100)⟩,⟨Z3553,(R (R Z7805 u37 37) u101 101),Z3553,Z3553⟩⟩,⟨⟨Z1005,Z4630,Z1005,Z1005⟩,⟨(R u100 Z1863 100),Z6005,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2959,Z7154,Z2959,Z2959⟩,Z3823⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4068,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5060,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2189,(R (R Z6602 u37 37) u101 101),Z2189,Z2189⟩,⟨Z3155,(R Z7481 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z405,Z4262,Z405,Z405⟩,⟨(R Z1515 u89 89),Z5343,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2411 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3392,(R Z7621 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z678,Z4446,Z678,Z678⟩,⟨(R u96 Z1651 96),Z5692,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2748,(R Z7022 u118 118),Z2748,Z2748⟩,⟨Z3632,(R Z7833 u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1052 21),Z4682,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R (R Z1972 u101 101) u110 110),(R (R Z6140 u37 37) u101 101),(R (R Z1972 u101 101) u110 110),(R (R Z1972 u101 101) u110 110)⟩,⟨Z2992,(R Z7198 u74 74),Z2992,Z2992⟩,Z3859⟩⟩,⟨⟨⟨Z282,Z4122,Z282,Z282⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5101,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2248 48),Z6665,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7533 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u75 Z550 75),Z4307,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u96 Z1547 96),Z5430,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2483 112),(R Z6877 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3451,(R (R Z7746 u37 37) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R Z749 u11 11),Z4494,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R (R Z1734 u2 2) u36 36),Z5752,(R (R Z1734 u2 2) u36 36),(R (R Z1734 u2 2) u36 36)⟩,⟨Z2823,(R Z7052 u74 74),Z2823,Z2823⟩,Z3699⟩,⟨⟨Z1114,Z4731,Z1114,Z1114⟩,⟨Z2030,(R Z6212 u74 74),Z2030,Z2030⟩,⟨Z3044,(R (R Z7224 u74 74) u83 83),Z3044,Z3044⟩,Z3879⟩⟩,⟨⟨⟨Z310,Z4166,Z310,Z310⟩,⟨(R u32 Z1420 32),Z5163,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2302,Z6742,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7549 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z611,Z4355,Z611,Z611⟩,⟨(R u32 Z1578 32),Z5477,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R u113 Z2521 113) u115 115),(R (R (R Z6909 u37 37) u74 74) u101 101),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3496,Z7786,Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4539,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u100 Z1796 100),Z5865,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2873,Z7128,Z2873,Z2873⟩,Z3761⟩,⟨⟨Z1184,Z4773,Z1184,Z1184⟩,⟨(R u112 Z2076 112),(R (R Z6349 u82 82) u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3082,(R Z7276 u74 74),Z3082,Z3082⟩,Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29544 ok29544)
