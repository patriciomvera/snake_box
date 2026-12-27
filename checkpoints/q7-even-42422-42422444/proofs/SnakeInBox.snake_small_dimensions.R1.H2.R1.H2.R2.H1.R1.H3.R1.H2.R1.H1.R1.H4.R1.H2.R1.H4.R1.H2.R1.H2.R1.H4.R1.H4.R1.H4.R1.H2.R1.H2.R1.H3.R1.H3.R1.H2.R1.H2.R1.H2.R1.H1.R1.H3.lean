import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19361 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 1157560353694859278) (lf 22541666230281) (lf 22541666230281)) (node (lf 178126521434181) (lf 9224281842053018107918) (lf 178126521434181) (lf 178126521434181)) (lf 68727597867061) (lf 7600959357463881646096)) (node (node (lf 50031738740763) (lf 141300532576326) (lf 50031738740763) (lf 50031738740763)) (node (lf 1695823) (lf 1125991174495322148) (lf 1695823) (lf 1695823)) (lf 1144052860663447738) (lf 9298140884738121613342)) (node (node (lf 163831125229612) (lf 108856349179912) (lf 163831125229612) (lf 163831125229612)) (node (lf 16711885013) (lf 1062960569982206002) (lf 16711885013) (lf 16711885013)) (lf 3227941) (lf 8855337970971087274030)) (node (node (lf 8120639513) (lf 108858631045132) (lf 8120639513) (lf 8120639513)) (lf 1925351) (lf 3162467) (lf 9298239989218691383372))) (node (node (node (lf 1215997190170869775) (lf 1125984577425514522) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1646665) (lf 747682205102555162) (lf 1646665) (lf 1646665)) (lf 69827109511255) (lf 9372026936926361485336)) (node (node (lf 52228882915343) (lf 1157559260491448428) (lf 52228882915343) (lf 52228882915343)) (node (lf 1712209) (lf 1098987168514752548) (lf 1712209) (lf 1712209)) (lf 8523800671) (lf 9371864816135868874792)) (node (node (lf 129754989985965) (lf 135247849914376) (lf 129754989985965) (lf 129754989985965)) (node (lf 16846119067) (lf 1062958370958917700) (lf 16846119067) (lf 16846119067)) (lf 3195187) (lf 9372062977818008420398)) (node (node (lf 137451705696443) (lf 1126034055449444364) (lf 137451705696443) (lf 137451705696443)) (lf 16846266603) (lf 3244399) (lf 9372081028500401651824))) (node (node (node (lf 936845490254913678) (lf 141298384650278) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 1663051) (lf 891797393312874522) (lf 1663051) (lf 1663051)) (lf 1117028512710705334) (lf 9371729701549977747484)) (node (node (lf 1319057) (lf 747675606019325960) (lf 1319057) (lf 1319057)) (node (lf 1786070) (lf 891803990382641190) (lf 1786070) (lf 1786070)) (lf 3187075) (lf 7600896322462261133356)) (node (node (lf 7583703057) (lf 84669374873612) (lf 7583703057) (lf 7583703057)) (node (lf 14832738461) (lf 909835983359918150) (lf 14832738461) (lf 14832738461)) (lf 3178821) (lf 9150485882748046737466)) (node (node (lf 4228341815) (lf 1098956382188896270) (lf 4228341815) (lf 4228341815)) (lf 132507057627309) (lf 3187075) (lf 141303619682312))) (node (node (node (lf 14362591384) (lf 141303082745906) (lf 14362591384) (lf 14362591384)) (node (lf 51132458688581) (lf 9076707896060143026202) (lf 51132458688581) (lf 51132458688581)) (lf 69827377979483) (lf 8043591150937750011934)) (node (node (lf 126456052383911) (lf 1098962979258581000) (lf 126456052383911) (lf 126456052383911)) (node (lf 1827031) (lf 9224471006431507546150) (lf 1827031) (lf 1827031)) (lf 3244303) (lf 9150666019036560490540)) (node (node (lf 64325524299813) (lf 1107976775717404684) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827025) (lf 9224434997425697816650) (lf 1827025) (lf 1827025)) (lf 3293515) (lf 9298077857433082495048)) (node (node (lf 96718788214909369626001440) (lf 1098956382189010958) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1974385) (lf 9371648630159615164432) (lf 141303753916428)))) (node (node (node (node (lf 24740957921293) (lf 88521021210650) (lf 24740957921293) (lf 24740957921293)) (node (lf 1468220762757857351) (lf 9224480000436622770190) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104933028053) (lf 7379400274593406222360)) (node (node (lf 119857371906203) (lf 1126008766681628705) (lf 119857371906203) (lf 119857371906203)) (node (lf 5302214671) (lf 129749620244516) (lf 5302214671) (lf 5302214671)) (lf 2072701) (lf 8855211866882985787432)) (node (node (lf 1417261) (lf 134148203626504) (lf 1417261) (lf 1417261)) (node (lf 67626072629275) (lf 129749620686898) (lf 67626072629275) (lf 67626072629275)) (lf 3162407) (lf 8855364992568851546158)) (node (node (lf 16711622837) (lf 1126008766681628684) (lf 16711622837) (lf 16711622837)) (lf 16577781959) (lf 3309923) (lf 9372081008709192351820))) (node (node (node (lf 113811198828687) (lf 4563697697) (lf 113811198828687) (lf 113811198828687)) (node (lf 57729259986953) (lf 8707610884998695272474) (lf 57729259986953) (lf 57729259986953)) (lf 13798732086666477846614) (lf 8043492070646436053020)) (node (node (lf 10551960982613844549646) (lf 1157562559563251828) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5436416017) (lf 1098989367538040868) (lf 5436416017) (lf 5436416017)) (lf 9445881521099733975230) (lf 9298239969427482083368)) (node (node (lf 385063) (lf 78068681129996) (lf 385063) (lf 385063)) (node (lf 6241869901) (lf 111057654333508) (lf 6241869901) (lf 6241869901)) (lf 3326259) (lf 8855355988668131672116)) (node (node (lf 8389107771) (lf 693632412504244238) (lf 8389107771) (lf 8389107771)) (lf 1941613) (lf 3482023) (lf 10804625416))) (node (node (node (lf 1745049) (lf 141298385092646) (lf 1745049) (lf 1745049)) (node (lf 181425459003467) (lf 1098962979258925082) (lf 181425459003467) (lf 181425459003467)) (lf 66528440295513) (lf 9371783744745506291740)) (node (node (lf 160532187676709) (lf 909805195020582920) (lf 160532187676709) (lf 160532187676709)) (node (lf 1531287651155116117) (lf 1107976775717650470) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 3350935) (lf 9150422824656682041388)) (node (node (lf 3691421747) (lf 1125984577425457164) (lf 3691421747) (lf 3691421747)) (node (lf 8523604055) (lf 9224281872839343685702) (lf 8523604055) (lf 8523604055)) (lf 3342661) (lf 8855364999165921312826)) (node (node (lf 4228309023) (lf 747675608032788494) (lf 4228309023) (lf 4228309023)) (lf 9298240007368015970476) (lf 3309947) (lf 17247272972))) (node (node (node (lf 1261056277933719577) (lf 141304022384690) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 59928551710733) (lf 1125984577426096154) (lf 59928551710733) (lf 59928551710733)) (lf 68727731871803) (lf 8043618172535514284062)) (node (node (lf 57727112241189) (lf 3355738120) (lf 57727112241189) (lf 57727112241189)) (node (lf 16577650887) (lf 6979878962) (lf 16577650887) (lf 16577650887)) (lf 3522833) (lf 6863008546213539004462)) (node (node (lf 1499191) (lf 111055640870924) (lf 1499191) (lf 1499191)) (node (lf 1810641) (lf 1108015258624950376) (lf 1810641) (lf 1810641)) (lf 3490133) (lf 9371900862525073948744)) (node (node (lf 2105535) (lf 909805195021025294) (lf 2105535) (lf 2105535)) (lf 1153054011597390000) (lf 7379454313390888255504) (lf 1157516373229092878)))) (node (node (node (node (lf 1206988891270283277) (lf 909815645750247450) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 179226167328839) (lf 891797393312612378) (lf 179226167328839) (lf 179226167328839)) (lf 134705544077493) (lf 7379454317788934766616)) (node (node (lf 1286173) (lf 1157554860163170378) (lf 1286173) (lf 1286173)) (node (lf 114912858267791) (lf 111055641018404) (lf 114912858267791) (lf 114912858267791)) (lf 114852675792889672121417788) (lf 9150368779262130241576)) (node (node (lf 7315234853) (lf 129749620391944) (lf 7315234853) (lf 7315234853)) (node (lf 16846135515) (lf 1099008059235991602) (lf 16846135515) (lf 16846135515)) (lf 3326247) (lf 8855401021365870575662)) (node (node (lf 4094124059) (lf 1107996566926999564) (lf 4094124059) (lf 4094124059)) (lf 66528037642313) (lf 3309929) (lf 9372081009808703979598))) (node (node (node (lf 927837191354318991) (lf 141300532297764) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 57730333745161) (lf 84666959151130) (lf 57730333745161) (lf 57730333745161)) (lf 140204444672231) (lf 6862963500321660567580)) (node (node (lf 1318945) (lf 3355541512) (lf 1318945) (lf 1318945)) (node (lf 14027448465) (lf 91264028917798) (lf 14027448465) (lf 14027448465)) (lf 1056895) (lf 6862972516317008347180)) (node (node (lf 855780697969049742) (lf 1098956382188716044) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6241820701) (lf 1126010965704917060) (lf 6241820701) (lf 6241820701)) (lf 3506491) (lf 8043618185729653817398)) (node (node (lf 4094009373) (lf 9224065669270903930894) (lf 4094009373) (lf 4094009373)) (lf 68726792233005) (lf 3211639) (lf 88521021014024))) (node (node (node (lf 14295670941) (lf 10805084210) (lf 14295670941) (lf 14295670941)) (node (lf 129207314800843) (lf 891797395594592282) (lf 129207314800843) (lf 129207314800843)) (lf 113643749955257345633878072) (lf 9298140883638609985564)) (node (node (lf 161631296618535) (lf 1125977980355592200) (lf 161631296618535) (lf 161631296618535)) (node (lf 1810645) (lf 9002902911963730853926) (lf 1810645) (lf 1810645)) (lf 3547567) (lf 7600977387255553949740)) (node (node (lf 7717953587) (lf 111055640756236) (lf 7717953587) (lf 7717953587)) (node (lf 14967070927) (lf 9224471024023693590598) (lf 14967070927) (lf 14967070927)) (lf 3260743) (lf 8855419042361449857082)) (node (node (lf 12819325087) (lf 9002758783581515202574) (lf 12819325087) (lf 12819325087)) (lf 8523751471) (lf 3416479) (lf 17247535116))) (node (node (node (lf 2080612379) (lf 10805379140) (lf 2080612379) (lf 2080612379)) (node (lf 130306155323595) (lf 9076897047244492931098) (lf 130306155323595) (lf 130306155323595)) (lf 67627683373115) (lf 7600959365160463040542)) (node (node (lf 57728185999369) (lf 135247849357320) (lf 57728185999369) (lf 57728185999369)) (node (lf 8120901717) (lf 137447141310514) (lf 8120901717) (lf 8120901717)) (lf 3375389) (lf 7527109347266800336942)) (node (node (lf 3825655861) (lf 135247849472012) (lf 3825655861) (lf 3825655861)) (node (lf 2105561) (lf 9224480056511715786868) (lf 2105561) (lf 2105561)) (lf 3539291) (lf 9372026963314640552008)) (node (node (lf 1515697) (lf 891790798524825614) (lf 1515697) (lf 1515697)) (lf 8255365235) (lf 8043555114444149587984) (lf 88520216051726)))) (node (node (node (node (lf 25840603766799) (lf 1062938033081122842) (lf 25840603766799) (lf 25840603766799)) (node (lf 117661570236615) (lf 1098962979258662938) (lf 117661570236615) (lf 117661570236615)) (lf 1135041811574325428) (lf 7379535382582227583000)) (node (node (lf 10478164998020239958028) (lf 141303082745960) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 999913480378728646) (lf 137447141310500) (lf 999913480378728646) (lf 999913480378728646)) (lf 9445872513899808129212) (lf 7600959370658021179432)) (node (node (lf 59926403915789) (lf 111057654333448) (lf 59926403915789) (lf 59926403915789)) (node (lf 14967070875) (lf 1126034055449444402) (lf 14967070875) (lf 14967070875)) (lf 3260715) (lf 9298140893534214635566)) (node (node (lf 67623924949019) (lf 135247849914380) (lf 67623924949019) (lf 67623924949019)) (lf 1621361844068098120) (lf 3309933) (lf 9372026971011221946454))) (node (node (node (lf 44531361898509) (lf 141303619682340) (lf 44531361898509) (lf 44531361898509)) (node (lf 118761216090310) (lf 1062934181702942746) (lf 118761216090310) (lf 118761216090310)) (lf 135805189939383) (lf 9297933718055750565916)) (node (node (lf 270353) (lf 134148203315208) (lf 270353) (lf 270353)) (node (lf 14698602709) (lf 1062940778772709414) (lf 14698602709) (lf 14698602709)) (lf 2105599) (lf 9371729710346070769708)) (node (node (lf 3288719377) (lf 84665750994956) (lf 3288719377) (lf 3288719377)) (node (lf 14832853205) (lf 1126029657402867780) (lf 14832853205) (lf 14832853205)) (lf 3440961) (lf 9372062982216054931510)) (node (node (lf 12685107373) (lf 891790796242845710) (lf 12685107373) (lf 12685107373)) (lf 1639378441399271468) (lf 3408249) (lf 108862456250376))) (node (node (node (lf 14429708441) (lf 111061479538738) (lf 14429708441) (lf 14429708441)) (node (lf 128657491853515) (lf 9224263834251578359834) (lf 128657491853515) (lf 128657491853515)) (lf 1153058410315055288) (lf 6862963501421172195358)) (node (node (lf 127005338443943) (lf 84666958954504) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564384967) (lf 9076707902657212792870) (lf 14564384967) (lf 14564384967)) (lf 3244301) (lf 9371864818334892130348)) (node (node (lf 11289920815357227335731) (lf 91264028819468) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 17114587351) (lf 1107996566927245386) (lf 17114587351) (lf 17114587351)) (lf 3490121) (lf 9298239979323086733370)) (node (node (lf 17114325175) (lf 891790796242960398) (lf 17114325175) (lf 17114325175)) (lf 201219084517422) (lf 3383707) (lf 17247830028))) (node (node (node (lf 6107144219) (lf 141303753916484) (lf 6107144219) (lf 6107144219)) (node (lf 129756332400842) (lf 91264028819492) (lf 129756332400842) (lf 129756332400842)) (lf 140204713140459) (lf 8855364983772758523934)) (node (node (lf 12349415590) (lf 909818389160312840) (lf 12349415590) (lf 12349415590)) (node (lf 8120901657) (lf 1098987168514752562) (lf 8120901657) (lf 8120901657)) (lf 3408159) (lf 9150422825756193669166)) (node (node (lf 3825639449) (lf 6979878924) (lf 3825639449) (lf 3825639449)) (lf 9445732885817342951584) (lf 3473761) (lf 9298086866831360507980)) (node (node (lf 2105521) (lf 9224263827654508593166) (lf 2105521) (lf 2105521)) (lf 68727597867123) (lf 7379508356586416799760) (lf 141296774479886))))) (node (node (node (node (node (lf 40133852274697) (lf 1157562552718147598) (lf 40133852274697) (lf 40133852274697)) (node (lf 178126521466949) (lf 1107963581578412046) (lf 178126521466949) (lf 178126521466949)) (lf 66528305913909) (lf 7822320286348798918672)) (node (node (lf 6107389979) (lf 1157554859894734918) (lf 6107389979) (lf 6107389979)) (node (lf 5302214727) (lf 4563812388) (lf 5302214727) (lf 5302214727)) (lf 1144052860663316666) (lf 9371927861033094037534)) (node (node (lf 19998818348) (lf 111055640870920) (lf 19998818348) (lf 19998818348)) (node (lf 14564270233) (lf 1098989367538040882) (lf 14564270233) (lf 14564270233)) (lf 3260709) (lf 9150485876150976970798)) (node (node (lf 12416639157) (lf 1062958370958917644) (lf 12416639157) (lf 12416639157)) (lf 15705358564) (lf 3195235) (lf 9372026965513663807564))) (node (node (node (lf 1216014783430656015) (lf 1125988427864424474) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 48933166964805) (lf 7305658335394219212826) (lf 48933166964805) (lf 48933166964805)) (lf 69827109511223) (lf 6346391615862070296604)) (node (node (lf 10551960966121102983182) (lf 1157560360003092588) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 5436465225) (lf 1107994367903711268) (lf 5436465225) (lf 5436465225)) (lf 8523800639) (lf 8855364989270316662824)) (node (node (lf 1433647) (lf 1126034055449444360) (lf 1433647) (lf 1433647)) (node (lf 138003407790235) (lf 1098987168514752580) (lf 138003407790235) (lf 138003407790235)) (lf 3227955) (lf 9372080992216517935150)) (node (node (lf 1126004373065261210) (lf 1126035154961088524) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15906726091) (lf 3285391) (lf 9372081032898448162936))) (node (node (node (lf 114361021759633) (lf 141298384797734) (lf 114361021759633) (lf 114361021759633)) (node (lf 50033081294923) (lf 909811792090791962) (lf 50033081294923) (lf 50033081294923)) (lf 1144050110474928310) (lf 7379535384781250838556)) (node (node (lf 29140078370853) (lf 78068681129992) (lf 29140078370853) (lf 29140078370853)) (node (lf 1744981) (lf 909818389160558630) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 7896044227642150830124)) (node (node (lf 11879702697) (lf 1062934181702746124) (lf 11879702697) (lf 11879702697)) (node (lf 6376087631) (lf 8707773038774536716358) (lf 6376087631) (lf 6376087631)) (lf 3195205) (lf 9298059835337991585850)) (node (node (lf 4228341807) (lf 1107963581577854990) (lf 4228341807) (lf 4228341807)) (lf 9298240007368016167116) (lf 3219847) (lf 88520215609356))) (node (node (node (lf 117659959279768) (lf 141303619682354) (lf 117659959279768) (lf 117659959279768)) (node (lf 59928551710789) (lf 1062934181703385114) (lf 59928551710789) (lf 59928551710789)) (lf 69827377979451) (lf 7379517371482252951582)) (node (node (lf 126456052433063) (lf 1107970178647539720) (lf 126456052433063) (lf 126456052433063)) (node (lf 16577650887) (lf 9224480013630762303526) (lf 16577650887) (lf 16577650887)) (lf 3293455) (lf 9298239971626505338924)) (node (node (lf 11363716799950966136882) (lf 1125991174495322124) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 2105567) (lf 9076897073632771997770) (lf 2105567) (lf 2105567)) (lf 3342667) (lf 8855365006862502707272)) (node (node (lf 1564857) (lf 1107963581577969678) (lf 1564857) (lf 1564857)) (lf 7584194665) (lf 7379409277394614468624) (lf 141304022384652)))) (node (node (node (node (lf 42333143965709) (lf 141297579343898) (lf 42333143965709) (lf 42333143965709)) (node (lf 1468220762757857351) (lf 747682203089272858) (lf 1468220762757857351) (lf 1468220762757857351)) (lf 139104933028021) (lf 8043483061248158040088)) (node (node (lf 981886983952629915) (lf 1126008767151816774) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6375989319) (lf 135247849472036) (lf 6375989319) (lf 6375989319)) (lf 68727732084845) (lf 6862972514117985091624)) (node (node (lf 3288703013) (lf 135247849472008) (lf 3288703013) (lf 3288703013)) (node (lf 12765696389844770185242) (lf 134148204068914) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3211559) (lf 9150512897748741242926)) (node (node (lf 16711622825) (lf 111057654333452) (lf 16711622825) (lf 16711622825)) (lf 16577781927) (lf 3342691) (lf 9150666037728258162766))) (node (node (node (lf 95668115996815) (lf 10805084196) (lf 95668115996815) (lf 95668115996815)) (node (lf 57729796874309) (lf 9002758790178584969242) (lf 57729796874309) (lf 57729796874309)) (lf 13798732086666477846582) (lf 8855148809891132719132)) (node (node (lf 10671579279) (lf 1157562559697469558) (lf 10671579279) (lf 10671579279)) (node (lf 7583965201) (lf 1107996566926999588) (lf 7583965201) (lf 7583965201)) (lf 1153061709118423230) (lf 9372026945722454507560)) (node (node (lf 516143) (lf 78069889089548) (lf 516143) (lf 516143)) (node (lf 6241869853) (lf 1062960569982206020) (lf 6241869853) (lf 6241869853)) (lf 3506485) (lf 9298239976024551850036)) (node (node (lf 4094074925) (lf 693632414920163342) (lf 4094074925) (lf 4094074925)) (lf 68727060930637) (lf 3178869) (lf 17247076360))) (node (node (node (lf 14295670937) (lf 1157554857747251238) (lf 14295670937) (lf 14295670937)) (node (lf 181425459019851) (lf 1107970178647883802) (lf 181425459019851) (lf 181425459019851)) (lf 66528440295481) (lf 7527172387765978988572)) (node (node (lf 1368103) (lf 78072305008648) (lf 1368103) (lf 1368103)) (node (lf 16443449557) (lf 1125991174495567910) (lf 16443449557) (lf 16443449557)) (lf 3416479) (lf 7527172396562072010796)) (node (node (lf 63225610018867) (lf 91262015537164) (lf 63225610018867) (lf 63225610018867)) (node (lf 6376054815) (lf 1126008766681907270) (lf 6376054815) (lf 6376054815)) (lf 3162439) (lf 9298086856935755857978)) (node (node (lf 4228243487) (lf 7305658328797149446158) (lf 4228243487) (lf 4228243487)) (lf 9298226494919463764140) (lf 3342715) (lf 91270269943820))) (node (node (node (lf 10330573028833030774792) (lf 108862456250436) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 59928820162629) (lf 9003074042152501477402) (lf 59928820162629) (lf 59928820162629)) (lf 69827243696219) (lf 8855274911780210950174)) (node (node (lf 57727112241161) (lf 4563697672) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973401673) (lf 129749620391986) (lf 5973401673) (lf 5973401673)) (lf 3408153) (lf 7896026214343152943150)) (node (node (lf 65424633258023) (lf 6979731468) (lf 65424633258023) (lf 65424633258023)) (node (lf 2105565) (lf 1126029657402867816) (lf 2105565) (lf 2105565)) (lf 3539285) (lf 8855419050058031251528)) (node (node (lf 1548473) (lf 1098956382189158414) (lf 1548473) (lf 1548473)) (lf 7986913395) (lf 6862963493724590800912) (lf 78068681285646)))) (node (node (node (node (lf 1207006484530069517) (lf 1157536165243994138) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 118211393167559) (lf 909811792090529818) (lf 118211393167559) (lf 118211393167559)) (lf 1135043461982748884) (lf 6862963498122637312024)) (node (node (lf 33537051025421) (lf 1157559258209747018) (lf 33537051025421) (lf 33537051025421)) (node (lf 113813078204559) (lf 6979878948) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792886373586534460) (lf 9371729708147047514152)) (node (node (lf 7315365933) (lf 134148203773960) (lf 7315365933) (lf 7315365933)) (node (lf 14832853147) (lf 1108015258624950322) (lf 14832853147) (lf 14832853147)) (lf 3162411) (lf 9150548926545760272430)) (node (node (lf 4228341787) (lf 1126010965704917004) (lf 4228341787) (lf 4228341787)) (lf 66528037642281) (lf 3342697) (lf 9298239993616737894484))) (node (node (node (lf 113261375897743) (lf 141300800765988) (lf 113261375897743) (lf 113261375897743)) (node (lf 99135754527527676485877828) (lf 891797393312727066) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140204444672183) (lf 7379472334386467536924)) (node (node (lf 270367) (lf 4563501064) (lf 270367) (lf 270367)) (node (lf 14027432137) (lf 891803990382493734) (lf 14027432137) (lf 14027432137)) (lf 1056893) (lf 7600842279266732589100)) (node (node (lf 104465417232550) (lf 1107963581577674764) (lf 104465417232550) (lf 104465417232550)) (node (lf 8389369933) (lf 129749620686916) (lf 8389369933) (lf 8389369933)) (lf 3350935) (lf 9371846809433940754486)) (node (node (lf 8389107757) (lf 747675606019506190) (lf 8389107757) (lf 8389107757)) (lf 1639378441600868428) (lf 3252619) (lf 10804936712))) (node (node (node (lf 1745077) (lf 17247535154) (lf 1745077) (lf 1745077)) (node (lf 1053962173398221003) (lf 8707755000186771390490) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 136905775554777) (lf 9371927859933582409756)) (node (node (lf 161631833489447) (lf 84664811470856) (lf 161631833489447) (lf 161631833489447)) (node (lf 2007253) (lf 9224263840848648126502) (lf 2007253) (lf 2007253)) (lf 3211529) (lf 8043699245025388494892)) (node (node (lf 3959873587) (lf 6979616780) (lf 3959873587) (lf 3959873587)) (node (lf 17114587355) (lf 9224480031222948347974) (lf 17114587355) (lf 17114587355)) (lf 3293511) (lf 9150566947541339553850)) (node (node (lf 17114325179) (lf 9076545759876487626766) (lf 17114325179) (lf 17114325179)) (lf 7583948847) (lf 3441021) (lf 108862456250380))) (node (node (node (lf 32437673631771) (lf 17247830084) (lf 32437673631771) (lf 32437673631771)) (node (lf 130306960629963) (lf 9224470999834437779482) (lf 130306960629963) (lf 130306960629963)) (lf 13946306041455445950522) (lf 8043681222930297585694)) (node (node (lf 101166882300070) (lf 137447141048328) (lf 101166882300070) (lf 101166882300070)) (node (lf 5973385241) (lf 909835981346619442) (lf 5973385241) (lf 5973385241)) (lf 3391773) (lf 7600896323561772761134)) (node (node (lf 3825655833) (lf 137447141163020) (lf 3825655833) (lf 3825655833)) (lf 1777825) (lf 3318163) (lf 9372062992111659581512)) (node (node (lf 1515681) (lf 8707754993589701623822) (lf 1515681) (lf 1515681)) (lf 7986896947) (lf 9297933711458680799248) (lf 1157533965415399438)))) (node (node (node (node (lf 43432789811215) (lf 1157554856941944858) (lf 43432789811215) (lf 43432789811215)) (node (lf 126457663258823) (lf 1107970178647621658) (lf 126457663258823) (lf 126457663258823)) (lf 2023543) (lf 8043618169236979400728)) (node (node (lf 990895282853224602) (lf 141303619682408) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 8191291231262545068174) (lf 909835981346619428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445872510601273245884) (lf 9371846801737359360040)) (node (node (lf 12617908397) (lf 1062960569982205960) (lf 12617908397) (lf 12617908397)) (node (lf 138003676356763) (lf 1126035154961088562) (lf 138003676356763) (lf 138003676356763)) (lf 3309867) (lf 9371927869829187059758)) (node (node (lf 8254873627) (lf 137447141605388) (lf 8254873627) (lf 8254873627)) (lf 1621361844068098088) (lf 3342701) (lf 9298239996915272777818))) (node (node (node (lf 44531361898505) (lf 141303753916452) (lf 44531361898505) (lf 44531361898505)) (node (lf 118761216090310) (lf 1098962979258777626) (lf 118761216090310) (lf 118761216090310)) (lf 1144050661371723990) (lf 9371720694350722990108)) (node (node (lf 1319071) (lf 137447140851720) (lf 1319071) (lf 1319071)) (node (lf 14631485652) (lf 1098969576328544294) (lf 14631485652) (lf 14631485652)) (lf 2105597) (lf 6862999537914772619308)) (node (node (lf 7583703087) (lf 84666958954508) (lf 7583703087) (lf 7583703087)) (node (lf 14832853197) (lf 1108019656671526980) (lf 14832853197) (lf 14832853197)) (lf 3506497) (lf 9372080996614564446262)) (node (node (lf 12685107357) (lf 909805195020763150) (lf 12685107357) (lf 12685107357)) (lf 132507057873069) (lf 3449251) (lf 141300532297736))) (node (node (node (lf 14429905049) (lf 141300800766002) (lf 14429905049) (lf 14429905049)) (node (lf 128657491869899) (lf 909811794104107034) (lf 128657491869899) (lf 128657491869899)) (lf 1153058410180837560) (lf 8043555122140730982430)) (node (node (lf 127005875364007) (lf 891797393312530440) (lf 127005875364007) (lf 127005875364007)) (node (lf 16577667287) (lf 9224281855247157641254) (lf 16577667287) (lf 16577667287)) (lf 3293453) (lf 8855364991469339918380)) (node (node (lf 1482805) (lf 891803990382395404) (lf 1482805) (lf 1482805)) (node (lf 17114587343) (lf 1126010965705162826) (lf 17114587343) (lf 17114587343)) (lf 3162443) (lf 9372026955618059157562)) (node (node (lf 12819226783) (lf 909805195020877838) (lf 12819226783) (lf 12819226783)) (lf 201218144714798) (lf 7379382255796850196496) (lf 141303082745868))) (node (node (node (lf 50031738724379) (lf 141304022384708) (lf 50031738724379) (lf 50031738724379)) (node (lf 1062970472298815690) (lf 891803990382395428) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 140204578791643) (lf 8043744273325080887326)) (node (node (lf 101166882300070) (lf 1098969576328445960) (lf 101166882300070) (lf 101166882300070)) (node (lf 14564384981) (lf 1107994367903711282) (lf 14564384981) (lf 14564384981)) (lf 3522847) (lf 9297996778346138517550)) (node (node (lf 8120639541) (lf 134148203773964) (lf 8120639541) (lf 8120639541)) (lf 2900082) (lf 3490145) (lf 8855392030659290234956)) (node (node (lf 2105505) (lf 909805197034340366) (lf 2105505) (lf 2105505)) (lf 66528306159669) (lf 7379517363785671557136) (lf 1157554856136638478))))) (node (node (node (node (node (lf 40134926016521) (lf 88521021095962) (lf 40134926016521) (lf 40134926016521)) (node (lf 1630279) (lf 9076897040647423164430) (lf 1630279) (lf 1630279)) (lf 13724918087124272185396) (lf 9298077826646756917264)) (node (node (lf 120407194837147) (lf 1157559257941311558) (lf 120407194837147) (lf 120407194837147)) (node (lf 43435743043599) (lf 108856349179940) (lf 43435743043599) (lf 43435743043599)) (lf 1135045110511911098) (lf 9298239963929923944478)) (node (node (lf 19998916652) (lf 6979731464) (lf 19998916652) (lf 19998916652)) (node (lf 16711884953) (lf 1107996566926999602) (lf 16711884953) (lf 16711884953)) (lf 3309861) (lf 9371846805035894243374)) (node (node (lf 12416639145) (lf 1098987168514752524) (lf 12416639145) (lf 12416639145)) (lf 16443613413) (lf 3228003) (lf 9298276018015710412876))) (node (node (node (lf 1216014783430770703) (lf 1125984577896005658) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 57729259987013) (lf 7453232287984164061210) (lf 57729259987013) (lf 57729259987013)) (lf 66528440148023) (lf 6862900449926877265948)) (node (node (lf 10551960982613844549658) (lf 1157562559026380908) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5436448841) (lf 1126008766681628708) (lf 5436448841) (lf 5436448841)) (lf 115457138711704186634616894) (lf 9150512894450206359592)) (node (node (lf 401455) (lf 693632409685573644) (lf 401455) (lf 401455)) (node (lf 9224371956933029609626) (lf 1107994367903711300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277107) (lf 9371765743541136310324)) (node (node (lf 4094124085) (lf 6125012664882062114830) (lf 4094124085) (lf 4094124085)) (lf 16846250187) (lf 3309935) (lf 10805583884))) (node (node (node (lf 417819) (lf 1157533967026012198) (lf 417819) (lf 417819)) (node (lf 1486237360290627659) (lf 84669375217690) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 2039929) (lf 8043618171436002656284)) (node (node (lf 160531650773029) (lf 78069889089544) (lf 160531650773029) (lf 160531650773029)) (node (lf 64327403610181) (lf 1062940778772856870) (lf 64327403610181) (lf 64327403610181)) (lf 3252619) (lf 8043618180232095678508)) (node (node (lf 16174686381) (lf 1098962979258581004) (lf 16174686381) (lf 16174686381)) (node (lf 6376087583) (lf 9002920943954426413126) (lf 6376087583) (lf 6376087583)) (lf 3227973) (lf 9371846811632964010042)) (node (node (lf 4228341791) (lf 1125977980355772430) (lf 4228341791) (lf 4228341791)) (lf 9298240007368016167084) (lf 3244411) (lf 88521021014028))) (node (node (node (lf 14362787992) (lf 141303753916466) (lf 14362787992) (lf 14362787992)) (node (lf 42336231399437) (lf 1098962979259219994) (lf 42336231399437) (lf 42336231399437)) (lf 68727732068443) (lf 8043600158137004769310)) (node (node (lf 1384489) (lf 1125984577425457160) (lf 1384489) (lf 1384489)) (node (lf 1761479) (lf 108856349327410) (lf 1761479) (lf 1761479)) (lf 3440913) (lf 9372026947921477763116)) (node (node (lf 16443220149) (lf 4563812364) (lf 16443220149) (lf 16443220149)) (node (lf 1826977) (lf 9224471026222716846154) (lf 1826977) (lf 1826977)) (lf 3391829) (lf 9150512912042392404040)) (node (node (lf 1564849) (lf 1125977980355887118) (lf 1564849) (lf 1564849)) (lf 7584194641) (lf 8043492064049366286352) (lf 725164211931660302)))) (node (node (node (node (lf 42334217707533) (lf 891801247240732698) (lf 42334217707533) (lf 42334217707533)) (node (lf 179225630408775) (lf 84665751076890) (lf 179225630408775) (lf 179225630408775)) (lf 136905641205973) (lf 7379409281792660979736)) (node (node (lf 119859250954395) (lf 1157562556476244038) (lf 119859250954395) (lf 119859250954395)) (node (lf 5302181903) (lf 137447141163044) (lf 5302181903) (lf 5302181903)) (lf 68727329366077) (lf 7379481348182792060968)) (node (node (lf 7315267629) (lf 137447141163016) (lf 7315267629) (lf 7315267629)) (node (lf 104576584825608357357895706) (lf 135247849914418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227943) (lf 9298086850338686091310)) (node (node (lf 16711622809) (lf 1062960569982205964) (lf 16711622809) (lf 16711622809)) (lf 15503777959) (lf 3178857) (lf 9298239990318203011150))) (node (node (node (lf 113260302041231) (lf 8657600548) (lf 113260302041231) (lf 113260302041231)) (node (lf 57730333745221) (lf 9076545766473557393434) (lf 57730333745221) (lf 57730333745221)) (lf 13798705064518622036022) (lf 9371657643955939688476)) (node (node (lf 14966579355) (lf 78066265194504) (lf 14966579355) (lf 14966579355)) (node (lf 14027448525) (lf 1126010965704917028) (lf 14027448525) (lf 14027448525)) (lf 1153061708849987774) (lf 9372062974519473537064)) (node (node (lf 385039) (lf 891790796242665484) (lf 385039) (lf 385039)) (node (lf 6241820749) (lf 1098989367538040900) (lf 6241820749) (lf 6241820749)) (lf 3359035) (lf 9372026952319524274228)) (node (node (lf 4094074909) (lf 8707556835206096961550) (lf 4094074909) (lf 4094074909)) (lf 68727060930605) (lf 3277173) (lf 78067540279304))) (node (node (node (lf 1482909) (lf 1157560355305472038) (lf 1482909) (lf 1482909)) (node (lf 120410416455883) (lf 1125984577425801242) (lf 120410416455883) (lf 120410416455883)) (lf 113643749955258445950812216) (lf 8855419025868775440412)) (node (node (lf 30239724216359) (lf 1098956382188716040) (lf 30239724216359) (lf 30239724216359)) (node (lf 1777877) (lf 7453376409769309945894) (lf 1777877) (lf 1777877)) (lf 3449251) (lf 8855337969871575646252)) (node (node (lf 3959857203) (lf 3355738124) (lf 3959857203) (lf 3959857203)) (node (lf 8523604047) (lf 9224434995226674561094) (lf 8523604047) (lf 8523604047)) (lf 3211591) (lf 9371873833230728282170)) (node (node (lf 8523341855) (lf 7453232281387094294542) (lf 8523341855) (lf 8523341855)) (lf 9298240007367613317292) (lf 3375485) (lf 10804936716))) (node (node (node (lf 10330573028833030774792) (lf 141300532297796) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 59929625468997) (lf 9076861018447473901594) (lf 59929625468997) (lf 59929625468997)) (lf 69827243696187) (lf 9297996769550045495326)) (node (node (lf 57727649128485) (lf 108856349065224) (lf 57727649128485) (lf 57727649128485)) (node (lf 8120901719) (lf 134148203774002) (lf 8120901719) (lf 8120901719)) (lf 3424537) (lf 8855256906177794457646)) (node (node (lf 16577388711) (lf 129749620244492) (lf 16577388711) (lf 16577388711)) (node (lf 1810593) (lf 1126035154961088616) (lf 1810593) (lf 1810593)) (lf 3359063) (lf 9150666034429723279432)) (node (node (lf 1548449) (lf 1125977980356034574) (lf 1548449) (lf 1548449)) (lf 8255348851) (lf 7379472327789397770256) (lf 78073983025166)))) (node (node (node (node (lf 1207006484530167821) (lf 88521021653018) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 127007486189767) (lf 84669374955546) (lf 127007486189767) (lf 127007486189767)) (lf 1135043461982617780) (lf 7379481339386699038744)) (node (node (lf 10478020867438799962124) (lf 1157560357721391178) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 122609439694991) (lf 134148203773988) (lf 122609439694991) (lf 122609439694991)) (lf 139105067245805) (lf 8043618178033072422952)) (node (node (lf 7315234829) (lf 135247849619464) (lf 7315234829) (lf 7315234829)) (node (lf 14967070923) (lf 1126029657402867762) (lf 14967070923) (lf 14967070923)) (lf 3195179) (lf 9371909855430677545006)) (node (node (lf 3959840795) (lf 129749620686860) (lf 3959840795) (lf 3959840795)) (lf 62129453998121) (lf 3178861) (lf 9372026969911710318676))) (node (node (node (lf 1187857) (lf 17247830052) (lf 1187857) (lf 1187857)) (node (lf 99135164195684672269221896) (lf 909811792090644506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 136905775440087) (lf 7527046286976412385308)) (node (node (lf 270365) (lf 108856348868616) (lf 270365) (lf 270365)) (node (lf 16174948557) (lf 909818389160411174) (lf 16174948557) (lf 16174948557)) (lf 1056889) (lf 8855220876281263800364)) (node (node (lf 104465417232526) (lf 84664811470860) (lf 104465417232526) (lf 104465417232526)) (node (lf 6241755165) (lf 135247849914436) (lf 6241755165) (lf 6241755165)) (lf 3375425) (lf 9371864823832450269238)) (node (node (lf 8389107741) (lf 78068681310222) (lf 8389107741) (lf 8389107741)) (lf 1639378441600868396) (lf 3277175) (lf 10805084168))) (node (node (node (lf 116560313417880) (lf 108862456250418) (lf 116560313417880) (lf 116560313417880)) (node (lf 119860593524939) (lf 9002902905366661087258) (lf 119860593524939) (lf 119860593524939)) (lf 136905641107641) (lf 9372026939125384740892)) (node (node (lf 161631833538599) (lf 747682203089190920) (lf 161631833538599) (lf 161631833538599)) (node (lf 1761367) (lf 909818391173873702) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 8855355984270085161004)) (node (node (lf 7717969971) (lf 137447141048332) (lf 7717969971) (lf 7717969971)) (node (lf 14967070879) (lf 1062960569982451786) (lf 14967070879) (lf 14967070879)) (lf 3342663) (lf 9298140900131284402234)) (node (node (lf 12819292335) (lf 9224119712466432475150) (lf 12819292335) (lf 12819292335)) (lf 8523472943) (lf 3506557) (lf 141300532297740))) (node (node (node (lf 50029859676187) (lf 141303082745924) (lf 50029859676187) (lf 50029859676187)) (node (lf 1062970472298815690) (lf 9224480007033692536858) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 13946297033705831219258) (lf 8043699237328807100446)) (node (node (lf 101166882300070) (lf 91262820859912) (lf 101166882300070) (lf 101166882300070)) (node (lf 8120901705) (lf 108858631045170) (lf 8120901705) (lf 8120901705)) (lf 3490077) (lf 8043618181331607306286)) (node (node (lf 8120639543) (lf 108856349327372) (lf 8120639543) (lf 8120639543)) (lf 2105553) (lf 3375457) (lf 9372081006510169096264)) (node (node (lf 2105529) (lf 9002902898769591320590) (lf 2105529) (lf 2105529)) (lf 8255332403) (lf 9371720687753653223440) (lf 1157536164438687758)))) (node (node (node (node (lf 43433863553039) (lf 1098966830100152346) (lf 43433863553039) (lf 43433863553039)) (node (lf 126458200129735) (lf 1125984577425539098) (lf 126458200129735) (lf 126458200129735)) (lf 69827109511283) (lf 8043681219631762702360)) (node (node (lf 1302559) (lf 141303753916520) (lf 1302559) (lf 1302559)) (node (lf 999913480378728590) (lf 108858631045156) (lf 999913480378728590) (lf 999913480378728590)) (lf 2089087) (lf 8855355982071061905448)) (node (node (lf 129754989985965) (lf 1098989367538040840) (lf 129754989985965) (lf 129754989985965)) (node (lf 16846119115) (lf 909835981346619460) (lf 16846119115) (lf 16846119115)) (lf 3326251) (lf 9150666020136072118318)) (node (node (lf 94905178124558541550665754) (lf 1126029657402867724) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1621357445551554600) (lf 3162479) (lf 9298276037806919712880))) (node (node (node (lf 82209907429036952849072136) (lf 137449758998564) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 118761216090310) (lf 1107970178647736346) (lf 118761216090310) (lf 118761216090310)) (lf 1144050661371723958) (lf 7379481341585722294300)) (node (node (lf 1319069) (lf 693632409685573640) (lf 1319069) (lf 1319069)) (node (lf 1753300) (lf 1107976775717503014) (lf 1753300) (lf 1753300)) (lf 2105593) (lf 7379535393577343860780)) (node (node (lf 3288702993) (lf 891797393312530444) (lf 3288702993) (lf 3288702993)) (node (lf 16980353243) (lf 1126034055449444420) (lf 16980353243) (lf 16980353243)) (lf 3522881) (lf 7527172404258653405242)) (node (node (lf 12685058221) (lf 78072305188878) (lf 12685058221) (lf 12685058221)) (lf 139104396091597) (lf 3473785) (lf 10805379080))) (node (node (node (lf 14429905055) (lf 10805379122) (lf 14429905055) (lf 14429905055)) (node (lf 1679437) (lf 8707773014585280905242) (lf 1679437) (lf 1679437)) (lf 2056315) (lf 7379481342685233922078)) (node (node (lf 100067236446375) (lf 909811792090447880) (lf 100067236446375) (lf 100067236446375)) (node (lf 1777879) (lf 9076861025044543668262) (lf 1777879) (lf 1777879)) (lf 3326221) (lf 9298086849239174463532)) (node (node (lf 33538661834789) (lf 1062940778772611084) (lf 33538661834789) (lf 33538661834789)) (node (lf 106390194915959185433296928) (lf 9003074068540780544074) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3195211) (lf 9372062984415078187066)) (node (node (lf 17114325151) (lf 78072305303566) (lf 17114325151) (lf 17114325151)) (lf 1648386740366983214) (lf 6346382602065745772560) (lf 141303619682316))) (node (node (node (lf 3959676955) (lf 1157536168196784198) (lf 3959676955) (lf 3959676955)) (node (lf 129757137707210) (lf 909818389160312868) (lf 129757137707210) (lf 129757137707210)) (lf 140204578660539) (lf 8855419026968287068190)) (node (node (lf 12349472937) (lf 1125991174495322120) (lf 12349472937) (lf 12349472937)) (node (lf 16711885015) (lf 1126008766681628722) (lf 16711885015) (lf 16711885015)) (lf 3178789) (lf 9371783754641110941742)) (node (node (lf 3825541145) (lf 137447141310476) (lf 3825541145) (lf 3825541145)) (lf 1892581) (lf 3514795) (lf 9298122895628379537484)) (node (node (lf 9445588753034933305504) (lf 9002920913168100835342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727329415253) (lf 8043618164838932889616) (lf 1157559254183215118))))) (node (node (node (node (node (lf 1188989886728896521) (lf 1157516374034399258) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 47834058006599) (lf 9224470993237368012814) (lf 47834058006599) (lf 47834058006599)) (lf 13724936101522781667380) (lf 9372026932528314974224)) (node (node (lf 102265185861787) (lf 1157560357452955718) (lf 102265185861787) (lf 102265185861787)) (node (lf 6375989323) (lf 111055640870948) (lf 6375989323) (lf 6375989323)) (lf 1144052309766652090) (lf 9372026940224896368670)) (node (node (lf 19998916654) (lf 129749620244488) (lf 19998916654) (lf 19998916654)) (node (lf 1794139) (lf 1126010965704917042) (lf 1794139) (lf 1794139)) (lf 3326245) (lf 9298077843139431333934)) (node (node (lf 12416639129) (lf 1107994367903711244) (lf 12416639129) (lf 12416639129)) (lf 16376496357) (lf 3260771) (lf 9372062994310682837068))) (node (node (node (lf 113811198713999) (lf 1157562553523453978) (lf 113811198713999) (lf 113811198713999)) (node (lf 40136939708425) (lf 747682207518474266) (lf 40136939708425) (lf 40136939708425)) (lf 69826975031351) (lf 7379409283991684235292)) (node (node (lf 86441664369572614550798350) (lf 1157560360539963508) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7583965257) (lf 111057654333476) (lf 7583965257) (lf 7583965257)) (lf 140204578889951) (lf 9150548923247225389096)) (node (node (lf 3154436111) (lf 78067741605900) (lf 3154436111) (lf 3154436111)) (node (lf 6241869909) (lf 1126008766681628740) (lf 6241869909) (lf 6241869909)) (lf 3309875) (lf 8043618184630142189620)) (node (node (lf 4094124061) (lf 693632411296284686) (lf 4094124061) (lf 4094124061)) (lf 137454793089226) (lf 3342703) (lf 141300800765985))) (node (node (node (lf 1286297) (lf 1157536166049300518) (lf 1286297) (lf 1286297)) (node (lf 181424653697099) (lf 1062934181703090202) (lf 181424653697099) (lf 181424653697099)) (lf 66528440393833) (lf 9297996768450533867548)) (node (node (lf 160532187643941) (lf 891790796242665480) (lf 160532187643941) (lf 160532187643941)) (node (lf 64327672045637) (lf 1098969576328691750) (lf 64327672045637) (lf 64327672045637)) (lf 3318163) (lf 8855274919476792344620)) (node (node (lf 32439284441139) (lf 1107970178647539724) (lf 32439284441139) (lf 32439284441139)) (node (lf 6376054863) (lf 9076707920249398837318) (lf 6376054863) (lf 6376054863)) (lf 3293509) (lf 8043708259921224646714)) (node (node (lf 8523341883) (lf 747675606824828942) (lf 8523341883) (lf 8523341883)) (lf 8855504637150434525356) (lf 3277179) (lf 10804822028))) (node (node (node (lf 14362787998) (lf 137449758998578) (lf 14362787998) (lf 14362787998)) (node (lf 59929625469003) (lf 1107970178648178714) (lf 59929625469003) (lf 59929625469003)) (lf 68727732068411) (lf 7379535385880762466334)) (node (node (lf 22542605918217) (lf 91262015537160) (lf 22542605918217) (lf 22542605918217)) (node (lf 2023639) (lf 111055641018418) (lf 2023639) (lf 2023639)) (lf 3490065) (lf 9372080991117006307372)) (node (node (lf 134153036562613) (lf 108856349179916) (lf 134153036562613) (lf 134153036562613)) (node (lf 1810649) (lf 9224480033421971603530) (lf 1810649) (lf 1810649)) (lf 3424597) (lf 9371873840927309676616)) (node (node (lf 1564833) (lf 891790796243107854) (lf 1564833) (lf 1564833)) (lf 140753663295664) (lf 8855148803294062952464) (lf 141296773922830)))) (node (node (node (node (lf 42334217805837) (lf 1157533966220705818) (lf 42334217805837) (lf 42334217805837)) (node (lf 179226167279687) (lf 84666959036442) (lf 179226167279687) (lf 179226167279687)) (lf 136905641074869) (lf 8043492068447412797464)) (node (node (lf 119859250970779) (lf 141300801011786) (lf 119859250970779) (lf 119859250970779)) (node (lf 114912858300559) (lf 108856349327396) (lf 114912858300559) (lf 114912858300559)) (lf 114852675792889672658288700) (lf 8855220874082240544808)) (node (node (lf 3020201997) (lf 108856349327368) (lf 3020201997) (lf 3020201997)) (node (lf 14832853195) (lf 137447141605426) (lf 14832853195) (lf 14832853195)) (lf 3309863) (lf 9371873826633658515502)) (node (node (lf 1531963) (lf 1098989367538040844) (lf 1531963) (lf 1531963)) (lf 135255433986214) (lf 3211625) (lf 9372062995410194464846))) (node (node (node (lf 113261375783055) (lf 17247535140) (lf 113261375783055) (lf 113261375783055)) (node (lf 57729259970569) (lf 9224119719063502241818) (lf 57729259970569) (lf 57729259970569)) (lf 13798732086116386258998) (lf 7379454319987958022172)) (node (node (lf 8191210140627843104910) (lf 91262015340552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027448521) (lf 1126035154961088548) (lf 14027448521) (lf 14027448521)) (lf 2105473) (lf 9372080988917983051816)) (node (node (lf 3154436111) (lf 909805195020582924) (lf 3154436111) (lf 3154436111)) (node (lf 8389369941) (lf 1107996566926999620) (lf 8389369941) (lf 8389369941)) (lf 3391803) (lf 9372080995515052818484)) (node (node (lf 8389107765) (lf 9002704740385986658318) (lf 8389107765) (lf 8389107765)) (lf 62129722466349) (lf 3309941) (lf 78073982730248))) (node (node (node (lf 1745053) (lf 1157562554328760358) (lf 1745053) (lf 1745053)) (node (lf 129206509478091) (lf 7453376403172240179226) (lf 129206509478091) (lf 129206509478091)) (lf 113643749955258445145505848) (lf 9150566931048665137180)) (node (node (lf 1324087980348211239) (lf 1107963581577674760) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 16443482325) (lf 891803992664358950) (lf 16443482325) (lf 16443482325)) (lf 3514795) (lf 9371846803936382615596)) (node (node (lf 63225878454323) (lf 108856349065228) (lf 63225878454323) (lf 63225878454323)) (node (lf 8523603999) (lf 9076897071433748742214) (lf 8523603999) (lf 8523603999)) (lf 3227975) (lf 8043735281518988918842)) (node (node (lf 12819325111) (lf 747675610448707598) (lf 12819325111) (lf 12819325111)) (lf 8523751503) (lf 3391869) (lf 10805084172))) (node (node (node (lf 1269787) (lf 141300800766020) (lf 1269787) (lf 1269787)) (node (lf 59928551661581) (lf 9224434971037418749978) (lf 59928551661581) (lf 59928551661581)) (lf 69827243499579) (lf 9371783745845017919518)) (node (node (lf 57727112224777) (lf 111055640756232) (lf 57727112224777) (lf 57727112224777)) (node (lf 5973385289) (lf 135247849619506) (lf 5973385289) (lf 5973385289)) (lf 3490073) (lf 9150404811357684154414)) (node (node (lf 1107989974287311014) (lf 134148203626508) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1777873) (lf 9224480052113669275756) (lf 1777873) (lf 1777873)) (lf 3359067) (lf 9298239987019668127816)) (node (node (lf 2105533) (lf 7453376396575170412558) (lf 2105533) (lf 2105533)) (lf 7852679219) (lf 7527046280379342618640) (lf 141296774037518)))) (node (node (node (node (lf 1171471) (lf 141297579786266) (lf 1171471) (lf 1171471)) (node (lf 127008023060679) (lf 1062934181702828058) (lf 127008023060679) (lf 127008023060679)) (lf 1117027413064843444) (lf 7379517368183718068248)) (node (node (lf 10478164998020239958042) (lf 1157562556744679498) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 122609439662223) (lf 135247849619492) (lf 122609439662223) (lf 122609439662223)) (lf 9445872513900345000124) (lf 9371783751342576058408)) (node (node (lf 59927477723173) (lf 909835981346619400) (lf 59927477723173) (lf 59927477723173)) (node (lf 16846151899) (lf 1108019656671526962) (lf 16846151899) (lf 16846151899)) (lf 3244331) (lf 8855419035764380090414)) (node (node (lf 8254873651) (lf 134148204068876) (lf 8254873651) (lf 8254873651)) (lf 66527500509225) (lf 3244397) (lf 9298239994716249522262))) (node (node (node (lf 9346855575561) (lf 141303082745892) (lf 9346855575561) (lf 9346855575561)) (node (lf 99135754527527676485877768) (lf 84669375070234) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136905775308983) (lf 8043555121041219354652)) (node (node (lf 270361) (lf 111055640559624) (lf 270361) (lf 270361)) (node (lf 8855378520966094717072) (lf 91266444836902) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1056881) (lf 9297942734051098345516)) (node (node (lf 3288719401) (lf 747682203089190924) (lf 3288719401) (lf 3288719401)) (node (lf 8389369885) (lf 1108015258624950340) (lf 8389369885) (lf 8389369885)) (lf 3408193) (lf 9372026953419035902006)) (node (node (lf 12685107381) (lf 78069889269774) (lf 12685107381) (lf 12685107381)) (lf 1639371844329504812) (lf 3309943) (lf 17247535112))) (node (node (node (lf 12282224793) (lf 141300532297778) (lf 12282224793) (lf 12282224793)) (node (lf 128656686547147) (lf 9076689881661633511450) (lf 128656686547147) (lf 128656686547147)) (lf 1153058410315284696) (lf 7379454321087469649950)) (node (node (lf 100617059377319) (lf 84665750994952) (lf 100617059377319) (lf 100617059377319)) (node (lf 1540282755513507910) (lf 9002920926362240368678) (lf 1540282755513507910) (lf 1540282755513507910)) (lf 3178765) (lf 9298077842039919706156)) (node (node (lf 7718002739) (lf 91262820859916) (lf 7718002739) (lf 7718002739)) (node (lf 14967038159) (lf 1098989367538286666) (lf 14967038159) (lf 14967038159)) (lf 3457353) (lf 9371927876426256826426)) (node (node (lf 12819292319) (lf 78069889384462) (lf 12819292319) (lf 12819292319)) (lf 201219084517454) (lf 3359103) (lf 10805379084))) (node (node (node (lf 3959660571) (lf 141303619682372) (lf 3959660571) (lf 3959660571)) (node (lf 120960239378634) (lf 91262820859940) (lf 120960239378634) (lf 120960239378634)) (lf 13946306040905085960250) (lf 8855355976573503766558)) (node (node (lf 11812544678) (lf 891803990382395400) (lf 11812544678) (lf 11812544678)) (node (lf 5973286937) (lf 1062958370958917682) (lf 5973286937) (lf 5973286937)) (lf 3522845) (lf 8855274920576303972398)) (node (node (lf 3825639465) (lf 111055641018380) (lf 3825639465) (lf 3825639465)) (lf 1712289) (lf 3408225) (lf 8855365009061525962828)) (node (node (lf 1450145) (lf 9076689875064563744782) (lf 1450145) (lf 1450145)) (lf 2007157) (lf 7379481334988652527632) (lf 88520216346638)))) (node (node (node (node (lf 43433863667727) (lf 1157560354500165658) (lf 43433863667727) (lf 43433863667727)) (node (lf 126458200178887) (lf 747682203894595610) (lf 126458200178887) (lf 126458200178887)) (lf 66528440377431) (lf 9371846792941266337816)) (node (node (lf 34636696870927) (lf 141304022384744) (lf 34636696870927) (lf 34636696870927)) (node (lf 999913480378695822) (lf 1062958370958917668) (lf 999913480378695822) (lf 999913480378695822)) (lf 8523833463) (lf 9298077839840896450600)) (node (node (lf 129754989985965) (lf 1126010965704917000) (lf 129754989985965) (lf 129754989985965)) (node (lf 14698504347) (lf 108858631045188) (lf 14698504347) (lf 14698504347)) (lf 3162419) (lf 9298239972726016966702)) (node (node (lf 104466222637210) (lf 1108019656671526924) (lf 104466222637210) (lf 104466222637210)) (lf 1621361843598065704) (lf 3211631) (lf 9372063014101892137072))) (node (node (node (lf 82209907429036952849055752) (lf 141304022384676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 14497218761) (lf 1125984577425653786) (lf 14497218761) (lf 14497218761)) (lf 1144050661371592886) (lf 8855220867485170778140)) (node (node (lf 1319065) (lf 78067741605896) (lf 1319065) (lf 1319065)) (node (lf 1786068) (lf 1125991174495420454) (lf 1786068) (lf 1786068)) (lf 2105585) (lf 7527109346167288709164)) (node (node (lf 3288670225) (lf 909811792090447884) (lf 3288670225) (lf 3288670225)) (node (lf 14832804045) (lf 1126035154961088580) (lf 14832804045) (lf 14832804045)) (lf 3547567) (lf 8855337977568157040698)) (node (node (lf 16980091061) (lf 1062927584633061390) (lf 16980091061) (lf 16980091061)) (lf 139104396091565) (lf 3506553) (lf 17247830024))) (node (node (node (lf 12215107736) (lf 17247830066) (lf 12215107736) (lf 12215107736)) (node (lf 59928820162635) (lf 9002920919765170602010) (lf 59928820162635) (lf 59928820162635)) (lf 69827377979507) (lf 8855220868584682405918)) (node (node (lf 126455515512999) (lf 84669374873608) (lf 126455515512999) (lf 126455515512999)) (node (lf 14967038151) (lf 9076897053841562697766) (lf 14967038151) (lf 14967038151)) (lf 3211535) (lf 9371873825534146887724)) (node (node (lf 64324987412517) (lf 1098969576328445964) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 9076861044835752968266) (lf 1827033) (lf 1827033)) (lf 3244363) (lf 8855355999663247949896)) (node (node (lf 516153) (lf 1062927584633176078) (lf 516153) (lf 516153)) (lf 201219084238894) (lf 7379400270195359711248) (lf 135250735710220))) (node (node (node (lf 6107160603) (lf 108862456528966) (lf 6107160603) (lf 6107160603)) (node (lf 129757137731789) (lf 1107976775717404708) (lf 129757137731789) (lf 129757137731789)) (lf 1144052860663447770) (lf 9150566932148176764958)) (node (node (lf 3959808045) (lf 4563812360) (lf 3959808045) (lf 3959808045)) (node (lf 14564368585) (lf 111057654333490) (lf 14564368585) (lf 14564368585)) (lf 3195173) (lf 7600959373956556062766)) (node (node (lf 8120639529) (lf 909835981346619404) (lf 8120639529) (lf 8120639529)) (lf 1925349) (lf 3539297) (lf 9150666036628746534988)) (node (node (lf 178125984563269) (lf 9076707889463073259534) (lf 178125984563269) (lf 178125984563269)) (lf 68727597867093) (lf 7527172381168909221904) (lf 1107974028549603342))))))
set_option maxRecDepth 524288 in
private def p19361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13e425d87a1036a0cdc05a84af03de07a40f0804b089a109439280570d0e0d2c0e2835d0eb6067c0378041014600ec3d5405b897e12e42b44059897212fc29b84bb0f4206d405a84bd0f3e12bc1ba81fb03f2016402d86870e4a05d40e481e10086181c2b4c13f09ae1aaa020c57709f212ec25c84bf0f420cdc05a84bd0f3e12bc1ba81fb03f2109439280570d0e0d2c1ae80a3002e00e4020860689db16ec27645398a72078201fc0b7007d01463ca80510e59133e2678568809712ec25c84bf0f4212f43cf83ff08021e54025872c89df15f4277486d8eea1e0c1128787825221223c1c12910891dd609488428ed32204141888e8d9f05b421e41af880206ba2d4c7870b5221b411488728d3712fc25c869b0722304234dc4bf09721a6c3b844d783f207d407e44d189a215c2260c55b0982135c00a45d389fa13042c0c58106f5159e35084bd097612e4257837506e20fdc1698bcd070a1e0c43a88991882220c11c82250ed21dcc3ba832d05e2159c39a86ce8acf06cc24984cd8ba613342b382c898830b4c17282bc8f072f341c287828b63170c2d847838f061a823c3c5a9045e1e1a3c1c7350dcf12fc25d84b90f061b9c3d04c11872e1aaa3c4c87904c6225234dc3930d351b9e1d786e68f0712fc25c87828f0f089c440478387560ec437246d99822031a274c4d109d11a861e68735079a12e425e878709761e2425f878303f207d436c83ad11320e4c07e86a0985f2e641bd4bcf82d61c923dfc85f008a205a3ddc37b179e091a3dbc1ff1822031239dc4f30ba213aa1e6c4bb097e1ce41e4c3cd06fe0f2239cc1f90e6f07bc08d473583f207bc08e45a98f761edc11287be8aaf16a42ab473383f207d407a4725897212fc39b84bd0e7230bc39983910e4a12ec39d837506d622641d5827f0e6930fe1ba836b04fd00fe01f84e5099a13b40354c3d841e30c61008c239762152a392c4b9097a1ce425d873b03ea07bc6188725070a308c44d41af835e124a61dc5b9187317442e74c37970a041261ac37503f607e40214c338406152428380c88e4b2f343924c2b97ee034a608c5050a8f15cc2a34725897212fc25d8c2b078a07d439284b9097a1ce425d8c310e76100444d472598221c92618c4b9097e1cdc25e873907221ccc617c37506e208fa616c1f903ea0e0c1c680f498570e8c1bf84bf09760dd41b581f903de046c13b83cc985301ec2348826984f22a40cb8862984b07fc2a0c37b0a8217042c04c238802059c39248378fb6043c41b4c218252212a60fc283111930760d0808e97d702ac0444bc984ca2f22261c4bb097211fc19084c28a2314445f5820e98371f3c3e881fc87d312fc1f44c198a6e07825c1c37b1706040a60bc3e307b519c6338801d00361972338c67100321bfa60ac4f5033a133c2984c0f874e0e0a2ecc4d10afd02566078094868302f41a0809a8acb17442b2457b899e15ec1ae45d78bb2175a415c82f105607f2609c3a107951f1e3e487c703f920f641e883f03f930460de8166981f13d40f084cf0a7530360ca8ab09817091c5e281048b9315cc2e44bdd86f62f740684c09804a153c270c5b309c114b62ec852c980f17442794c05896612dc1da4c038b6617122b7c35d0ade17642ba456d8bb215b2600c5130b2b17042ca4bff978a09225cac4c10b2a0eca3c8c4bf097612e43c883d10f191ade25d86b70e0d154e2b98552898b13145ca4bfd824e041a5fdc397041d2fe60638bf797aa1422264c4c90a392fd628e81ff099215225f9c24b178a041a5f8cbb904192fbe264851097db14441088beb8992155226fc5c309bd2fa6112887897572eac1bd455f8b66157a283c4c90a0d2f9e0648be597aa144a5f1c00d0fb52f86094810297bf0dec5eec50b0b86160a5edc0e9018d2e9609780d48987130c25d84b9174a12025ecc283110d2eb625e84b917592f5e1348bd097ab170427e4bd38b82135a5e8c4c704912f3e5c0855e979b12f425d82d3082514962d185249797109c3904bab8b122f0c12546b7897e12ec5d586b6979309245e3cbb503fd2f1628d8bc38ae615825e0c83301d2223a263c56106f6131c2c44ba382522e8c5bc4ba982522e3a261c4bb09720e841d28ba509062ea418383810986206c5e0824b0ac2131c28d8b79032a21825e0c2810506220c5dfc2e5043d2ef6141824b177708445dccb970ab92ede1248203176b156c5d8c5c10a81130e5d480cb03d207e409984c2975f12f425c82e30875130e1b58307070212f425c837502522ebc261850b0a9a167c5d8843d176a2edc407827510da098c42b81950de12ede14180d507be0f6c10883e3084e22725dac2e5057a2ece0248064976304a45d784c30a1605a406a4baf8a2a15740818249175712fc25d83af07621c7a5d4c381097a12e4409812917562ea45d6c2e708752ea65d48894975716142628517020e065442d4ba986f62e9e1f9885a8d6f1adc1d586b4974b07a40f7819e97471454261850b01a12e861318202973f04440644b9d87d60dea5cdcb7d020d2e662c18b978b8615325cac51702092e4e1bd8b83020d2e462d98516971f2dfc0834b8d898a2e2e2c2837a97130b941604b8796f22e161bd8b838a2e2e062d9858496ff03545bec51516f7170c2854b798252041a5bbc12901a92dd6141824a96e70dd41b882130471) (ReplayFast.packedGroup 6 0x36e0fc81e9026612fc25d84b910061fe43f487f302520a0c387870d0e12118c1f185110ff50106026849300821ad406d86ee8dff127c1ef46ef83de07a40d086ed8156021c375c04700bd1ad631f805a884712f425c84228923048c02d442389221ad421184210dd51ad625c84bd09221c94212871480b702ac01940418d6a016c02086ed03f207a409984bd0972127c01c87210d270e4c39986928ddb07e40f481330d6a016c02084bf097207d40f781e9034205bc43281970dfa1bdc37483cf07c614441a04041913a127c020459f8b86167a020c1f503d205bc02087248dcf0a04125405b8dca1e1c0f486b503de068439981291082127c0cb805a8dcb04a442646d197da035235ac84f02521ad2249c4bd09720dd41b881f903d2200c2498801026a127c01c86d1025201443f4878f071a1fe41c882390ecd1b4601c838106fa12f425c87210e1e0a0c3f987f9072630b434946b5909e22ac434816b07e61ace5ef80d48b17162c1bd46af8b060dea31dc19710b5180616a82108bc31e7435483970edd173e1ba8371047114461c0837d097e12ec1e183c504ba042460543419096228c0b58860835f0fc41fa886481b311bc2348166815302ac047408188da119c0b3404d835e0dac1b1832503de07a40d184bb009a225c409819b111e020431d86aa810307e40f4813301b20e2c2f0805a809b07bc0f481a307020df425f84bb03f2020405483c3078a09741a081090206146c2b98561048e0924026830902660a0c1c6880e815302041b58363064a07bc0f481a3097e07e4054838d071204cc355849f1146227440f83e303361ad2054c08106d60d8c19281ef03d2068c1ba82990152041c35985170b661614288837a8acf0a0c4414511897207e40f483f117b20e2c09986f508d61bf2054c19b1036203c14180a90a2102060f781e903460e041be84bf097607e404088a507860f1412e83410212040c28d85730ac2091c0268567183d02060f781e9034612fc0fc8081020e146c2b985610b9e0e3444f813307c61bda2e7c4bf09760dd41b18299183e1d2c3a483ab048d0206413836b06c60c9425f84bd03f207a42e7838d0712227c09988ab07c61c5c01c871d01021084211865f0e22017437645cf86ea0d8c14c8c1f0a220f8c44f4511897e12ec1ed85110f1a167c1d885c30a2a040a0d7c12303de07a40d1838106fa12fc25d85cf035e0f0c1e2825d068218022e7c36b06c60c9444b8813033604a402888470c7e1aca0d7c36b06c60c940f781e9034612fc1ba87350b9e1abc09480510d660a6431f81af100e1ad618487508d6712ec25c87470e9a11843a546af897e03fc0cd81291036201c1c6863f0152203c14186da8b9f1cd4094884f071a18fc60f85ce8d5712e40b3871b08d21bf234bc6b5079e1aca343c2470ac215cc28d8655825a040a329c3070c930a2412585610ae6146c320c12d020d18fe1ba8363071a0a6231dc6f508c21bea316c22503fd18861e887768c0f2ffc0824601821201342b085730a361802026c24106d60d8c1928249048e0134028c3d507a600e2026c4bf00a20f3c37b863f08de0132300c0a3020917d606883f117bd178624f88948b9f1f8c1c0837d097e12ec1ba836b078a09ec45282690b7116ee1bd8b99041916e635084bf09761ddc1e786d1075a1de22b4c6ff0ece0f443b14567871a04ca29bc6710c0101b605a817d00d914461ed824709f72f0c2d244d186a612b2248c6ef17961c4a19ac1b509210296052830b09a213ea04cc0b900160cd404c44f585a60afa279c51101a513ae1c48bae83f7046c13b83c882cf12ec25c84bd0f4600e40b3839309ae1aba0b3c1fb113620d425d84b903ea07bc0b3885f02be1cba273c2e50439132e2be84e680d702dc035449386ea0d8c14e434b822220d20fdc73903f6159a176c2e500c107ee1ba836b04ee09fc1d1809a83bf15f427a41af897e12ec1be8381071a0f1442483e31095016602c86530c920204316405980b219bc03a875681530f8c40b40a38146066c0ca88688147209c0cb880a813712fc25d8085870a0f1202dc039097a12e43ae83930d2d016603d80730d05014625c80510c81015e0cd810480a312ec25c87230e3630a437e404d80f6209a025c04b0bc2003c2fa404b8016003431d4041909222740b5885e8073012c01c80410fb900e625c84bf0072195425e84bb009a013c20a4041808212e425f837503f207ec021860700960dac0f780390caa026c1b887c1006e1ff4028862100061dc413b827f04760e8c149825b010a00b2028c4b9097e00e40238654809712e425f80390caa12ec3d084bd0f3e0ffc2008050808312e425f837503f207ec02186070e6e1a8425f84bb09721b941e486e717c500e625d84b9097e1e8419b8039099612bc25e879f0b9e01041d481af0e5a06d424983ff00a61e52020c039099613cc020804b097212fc0f781f902420454372404b897212fc0f781f9024220dc3724041897212fc25d87a1036a0cdc01dc0b5013100e625c84bf016a12f43cf84eb0072188417c818100d100e625c84bf06ea07ec0fc80390086181a01cc4b9097a12fc3cf80590f320bb42bb84f909761e8419b80b5095e01040ef81750e4a015c343834b06ba02a401d80390f5501062dc84b9097e12f43cf80590f320bb402d85770a6e)) (q (ReplayFast.packedGroup 6 0x1abc2d8842c89630a0412344a5860e1b9a059c2850421029605980a4812b02d404a406d85e601b219ac4b30669114625a8450889f12d42274097816a025a226c4b1094902de25a844c80d302dc034448f8966123a27bc53f09ed14ce2be85588a5314cc29444dd8a66137226ac53309a9136e2b984da8a5f1744297458f8b4616b22c6c5b30b2d13662d984d88b13170c2c744d38b86134a2bfc5c10b5515e62e0858c86f716241bd435d8afe0d722bbc57906b915d62bb835c8a7715d41ae41e18a760782053c0b3014d00f605c803c89a312e426845d980a21e42021c0c100850f9e25f83e6893712ec24d445b897a116a256c4b90959116625e845888af12f422b40af817602ba255c4b9095512a625c84a8893312ec24c44978976125a29ec1e106ba176429e463f8222144229ac1e1033a14b429a45e183c214fc29e45cf81d2034a2d0c37b170216822e4c2d50681161e1068561972e13fa288c5d30189142e23f84e3860e2eaa261c4770b92158221fcc23041d108e5dc824a853f30c41064217984607fa10ac017175904c600b84bd097210f421d816905aa1b42020c57309c5005e26b8041002e0dd41b181f903de07a4098838d053e04d42f081a1042a142c06d85110d32227a10ac12d008104c6020801703f207d40f48131042a178410b838905ca04b43464217808204b41b18375002e0a7c0fc81e902620e0425d84b9042e1c5437b870f08461c3210bc1ef03d20684020812d06c60dd400b829f03f204c405182170de5108e21f8848842f010410b828d1119085e0f781e90346085c0cd828d101d085e09681f903d2005c09884bf0972161a10ac1f903d2010400b8131070207bc10b812d01b6108c10a8389109a219426181a10c7e22aa211c1f903d2010400b8131025a173c06d421783f207a40208017026207d420d816f0e3204b406d821708451c6620d838e8a9b0f8c441450b871a173a1c9c447085903d625f80f50a160e5c1c987628a1712fc25e878b072a1d9221fc0410dee0e0426184bd09720e3c440889f111e1184125855d0b8615342858211174a0b540b4843e8e2f03ac0694715863e096a389c4bb0e2312e4385c31d08fd16d62d185b48b8f168c2e346918092018231fc1970c7d1a3644e816f08451446146888081b712f406d40f5897e12f428840db81b603d434883910d191c261088703972e145237cc11102091bde144828d10f91bc61318bd08ddf142c2e184ff01911bb625f86a107a21d7a374c5d30191161625f84bb00721e6c231875088eb0fb4245837b08ea300c2c24569897e12e42b4468f8d1e153a372c5b30b4113f62e084fd018917161f8849f0b891ad65bd85428d5b0fc424f84768d570eac35046a58a82080a34dc3090495171623b8b8d0b89036e25f84bd01b51a4e24f868f8b6616841ef468b8f1e1c2c1e8878a8c77223c3b48bf2808301042f0c4b9070212ec23f848103de07a4190819e892712fc25e84bb0bc112462a98210887312f425c80390d36124c1ca877281eb0e4c1ca870281b71c7434783970e01010606d804103f207a407a838d071204cc248843903d207d40b787e910021fbc24f8bce8923200c21cc29300b503d602080db03de07a40d080f50d6a0e2c21c849103f207a409a86a5100110e602080db03de07a40d086b509220dd41b1829f0fde065c2e543418156019a07ac1ef03d2068406d8041097e12e41ba836303f204cc35a83410d1610e407a87e9053e1fbc09481970c751a2e02080db03de07a40d081f902661ad434984bf097a1aac35686f90dee0e4c399868a8d5b0e041be84bf097603640cb86ad08c61c7c38c83cf07c61c34430824d07851ab625e84b906ea0dc401c872107221ab2355c0db03de07a40d081290dda1fa2349c4bb0972217c3c381970dfa1bec230831f0de90d0602080db03de07a40d081f902661ad434986a510ca065c1a0863e8d4b127c18f86aa8d2707a40fc813303de068406d80410dca04a424f87e910821a940cb8693049a02a235ac49110051ab611c870489230c7c05440f58156021c023806081b7036c07a838b014606bc5c980f50716036c051838d0f7e07bc0f481a30d5a12f425c837506e2221c24f84908d5b12fc1ba83710d5a127c1e88be904721cfa356c4bd09720dd41b8849180721d741c882390e8903d63df81f903d204cc0f781a3097e12f40fa80a309221be437b839301ea1a2a2e5c051097e12e43a483d10e99147628e84770a66172a2c1c5831739124609484908d4b00e40b3838106fa12fc25d83c30d420eac610434183d207d40b7838106fa12fc25d84b90dfa1bec37b86e908c21bd412683c30de20eac1a04693897218fc372849f00a21d3231fc4bf097218ee37985878dfa0f3c37b45178b0e0dea248c807008a210206dc827008a21a2026cbdf01a50106026838106fa12fc25d80410fea225c06d838b0c7e223c44a83f1093e00e41f18891078a0424248837b0b0a16cc28b863b0201036e25f84bd03f207a409988470252036c1c4888f0e66173c5e0868d0d1e0e4434840db908e04a40fc81e90266225c25e84b9112a127c01c87210d26223a020c04d06ea0d8c0fc81e900820e2c1c481330532016c06d46a3897612e4387870d08c611845f9469990be065c37945118d461a941c88698892712f425c869b0d59) (ReplayFast.packedGroup 6 0x4b401787f88e030fac3f38b8b0dca162c26481fb074607e40f787010e22046c3ec8569821e15a2388c4bb09720a0437f86ed113d1c061f587e717161b942c584c9088e1c0437f87110206043c3f14711897607ec1d187108fcf036c0fd83a3097612e40fc81f503de07a4405883b07d6162c5c584c90dca20d422387010d160a4c3f3812d020e1bfc0c7848110790f361e681fa87270fac1c94841825e0342407c3eb101d20b609480d090530fcc43448279722157c08380510495168e2d18104903f07bc0f4805d1839205e61c857490271504100480f89d622aa405c4eb01b5201e275889c8d171c0425f84bd09721a2a38fc3cf0e3d1ff61f68447093e10ac3f4c5b50a2d1e1e16a842c85d30ba410f44e7802e139a017c293186a00ba3c1c12d0ff91dd644f849f11391dae3578589073d1c86141871d97e2091a38dc12d02521fa22b4c4bf097215a2382c307031e120a272c03d03020be427284ed00d51c0602884bf097a12e438e83cf0e410826447887d044a21ba06dc37106ea08e41b180db053216a410446ed820e063c24046b984920c1c23f4697911a21ec112889e88cb1194235816683f712fc25d837506d607e40f781fa81b7036c0f781f902360dc41ba8239097e12e410484390a22043c2b4c41f0d2e1ae2288c1f903ea07bc0f4883510560894418443983f207d40f781e90fb21f541128c1a883f014425f84b90db60f4436f4209897e12e42b480510e020f3c38240db85020e8c25f84bb097207e40f7880701b603941e6838502360f24126847f04121f544188885083e2232104c209113e1f6441a841f11350fee0878510841307e40fa81ef03d20fec21c8209183510e6104887710f6107e08783ed0a210fee0fc81f503de07a44158209844a005c25e84b903fe150c5cb858904120e7c16a843b07f6107c61243fb83fe1524283883b114e30941fd80c6879b0e8c25f84bb03f207bc08d83c4842f089410b41319846083206dc3cd100e005c06f82810872036c440878705020e8c25d84b9049a11fc098889f113a127c37f87230e36169c23484c9020d036e1b883750472036c43687750f06085e10b820c8873005c06f837106ea08e440383a3097e12ec25c88431092211406d8439044a1bb41e8824d0ed6124c230847f109d201e25f84bb03f207bc12e811b0791200619c83248053076c014825683b7076c057439b888e0e6a118cb8b1722157c37282308feb0a0c12347f382522f72118c23102051e6616187988fdf045461b47c182d6034a3dfc2d50f570b0c15e47a385aa1e8619082c08ecf2ac40228a208ebf0c1c27a474984c61e3a39ac32117111cb64d48227117912864eb822711851126117839c885f15bc18543d5844e237a0f1c115002504ae095856281e30dec2a38b8b0abe03c40f183d5048e092414183070ece2a3a1eac37b0aa62e2c2af80f103c6098c3d08a8e8463091c1d783da81e303c4118838d1716157c3af8b8b1722040c37283af0eba0f6a078c231071a048c071816917161abc2af85b107aa08c41c6812301be03940f18263105a20a454982630d5e16245c586e5040a0f8c225839b04420bd410d80f1050212841eb43d5848e0a041ea821f05aa10ba118cb8b0abe08c4143c249060e2e22118cb8b0dca2e440f1826314f204a408183af07b60a1c5498263105220b43578589040a03c42248399046223aa252c4c90b4d078e2528b8b0abe04442c68b9102061cd41318123020a063c2c08bd508361cb43a483810f460a0c12583070582121c1ac84ad03c607940ec80fd01b91e8e48785c3163d1d26133872d894a2e2c2af81110b1a2e44081873504c604a41bd855315821d2414182c105aa1cb2252cb8b0abe04442c68b9102061cd41318269025212944ac47a18506092c18382c10a7b0b543a244a5871a14f416a84a5043d1e7e16182be8f3701145424799860e0afa262c4c50a01099e08882668ecf098c3b3479584c61e465c5837b0abe151c3c7c2490ee70c1c3b3477185aa083a3b3c2bf0586080a252c4a5058102961a280a48ecb0c8415f475f848e1d761408bbe8eb70b4415f44b1844212c23a4c11117162e4408283210e911d362ca85808e970c4418b83788e9330345104747860e0b022bbc37b050a124229ecb8b0d5e2e442af858d0b62040c0828123031e038c0b4842f093a0f541e8853d049515662a9820e8a7b0c1c24184890769112e1f1839c8667010428d4267971615642c0425f89ba152211ac3e30d5e0dec5c5859f17862e442c683d90492041c1d9849d060e063c244848281e31abc5c585890b3e2e442c680f082571324081412597162e445f0411381ce0312086c12d170503c61f1812502560434089826701e104ae09584a307b104961f1810502060ed41db81c3024a0ccc0d480f184be14f42bb844b0aae0e641cd80f104691d1614182108e6f0a0c1044735848e0f4c1db4733860e092a397cc2f041d1cb6392821115811c9613187ba8e33057c064470f844a083a37bc229041d1bce0b480e501c11b9e11788da8d33111c202468d850a2eec12345d1815600aa2e1c1110b651706113820e896312c410d45b381de03122d6c16901c515665c88bd50ab116ae26d851a8b472f9406245978a0a146c2ac457d978e091a2b9c4c90ab30314081853f81ca048c06f44b5888e))) (q (q (ReplayFast.packedGroup 6 0x151c040837a820300bc0fc81ef023a00a44478039106621bc02884bf097a12ec3708689072e02042c086e91762056c1fc8200810300a420e869680a3036c017802906fe12fc25d84b906ea0dc40fc81ef023a020423f8481060e063c1188051083e0444080851b17860824141854d0491107e4198283106108c60f781f9005e0474014837506c60a6406d84bf097608c436e878d07c60d2a118c1ef03f200bc08e802906ea0d8c14c80db06d608c425c84bb06fe0204240818f08fe0c1c0f781f9005e0474014837506c60a6406d84bf083e1b6c1f1863a810307bc0fc802f023a00a41ba83630532036c25d84b903d2020441988970222159c36e86df08c60684360456781b600a40408833022207bc0fc802f023a12fc1ba8371041308e43b4820907c61b32040c1ef03f200bc08e80db097e12ec04080510506307c418811102062e442b38167079e1b8a2b3c02901b61da45c583e308be00e2040c1ef03f200bc08e802906ea0d8c14c80db06d6020420f85d904630ec413a85b8810307bc0fc802f023a00a41ba83630532036c25f84bb01021f4436e86db075604aa040c0810462036e017802906fe0dd41b181f903d2224435882990ace1af42da88a50d46036c09986c302da228a361c6ff07e2168235ec02f002e048c06f8c208d6300bc27588a30d86229435886bd17151b0e172802f09d6228c3a385c5005e065c43046bd805e00a4448837f097612e423f8481060e063c41346bb8eba092a358c02f07e62182214c3f10fd210a234bc4eb1129139e091812909cd131e26382448d17044461b466f8e9a0ee2318c39501890d2e017834b1131184e0b384bf09761c7c38645a98b1a0eda21cc0390756059a1fcc2c308290ae65ef8ba4854f039c27941a3863e09620bdc4610cdd00a6014837f005e0dd41b5827f04ad00a601482e506fe00bc0bd82b9187e09620bdc37f0e260afc18f824d16e616a409dc0a303de07a40d0802f097e12ec39f87430e7a0eac40d804510c100fe16982bc80530b0425e824d063e0af41bf8713005e12fc1ba837106c607e40f781e900a61a44024804f015e00a40908043052608ec0d187c901461aec31886c30c261b1c36486bf0bd61af4358817b05d604ec153800b000600fa11ac2850e3903d634b80f508720e44017837506d60d8c14c827b07f208d42a6c2690fa90fe625f837506e208f43454235805e12fc25e84bb0a9a1dfc3c0877709160fe40288235183d1a5e1ba8371047a2f3421c80f50722221425f837506c60a64345c3e305061d8a07acbcd072200bc45080f5005e220c1078b970d5e0fbc43040f586e20dd411c802f179a228421c8391002e12f425c836305aa10ec451844707d61abc2c4839f0ace039414c80f4887310e444a8ba710fa10e444a86af172e1624017889107220f8c01c83990842083a21cc87d072210e400b84bd097215545f7843d02d21a2c5bb88468d1712f400b84b90d9d139e06f88468723139c1c88017097a12e41ba836303f207a414c868b02661b3c273839106ea0d8c14c869704121a2c091802f097e12f425d87050ace2f6414183e310ae1e741f98b8b046a2e4439cc3b102051c163458123005e12fc25e878b07c6228c43083f30e091a5e27387390d2d139e11084e68e0b12ec25c858b06f613245e181070e0a092a3e8c02f03f207d40f781e9114a044441e439187220e5c01784bf03f207d40f780fd023a1a243e4c837022204543e44783912e098c43d4429893e10a23a0c0170502086a39cc45d005e005c607471b8afe1602388c16b0da11c2e0cb81068b6b12ec25c85b48ddb03a406845b588fe1204183818f17e5164e00b821a8ad30fac1bd451181d203145fb80d087932fbc2c941fb870a0e0a095c12b048d00be01781fa81b7005c0fc81e901c204ca04dcb8502010206040846517e500be01785b50746026c2b486ed07920dc41ba82390d2e21a41f785811762036c22388ab06f6154c4468439802e12f425c87710875036e0f781e9034212f43a080a3063e036c12c43c98e26227a017c09b07da1bb42b4802f024612fc25d870b079209742c08bb103fe10e4288810f17051c2e04d83ed005e04240918b828e0308942dd46ed905e026c1d1802f02461f4408786ed0e2621ea376c3ed170516d61d187128ad300bc00b81f903d204d41498bbe879b043c081409b879a026c01785690e0216d4140812317161b9437f86ec8e0315a414083cd013621dc442889b044a16d42dd4569879a026c1d18877002e095c12e8569043608840ff854706f60fc4376c4eb114d147628e81068a33171c28c45b587ea218a2b4c3cd013621dc0178123110a226c11281ff0a8a151c5c8837b0102041a1e6c3cd01370e8c39c809a879b0e8c38988a881b709740ff402f897612e406d81fb07460f34017838509d6229c2da8b8b17221b942b482930e021e0c37688a88ad300bc1e68385107207e40f7811b0ad21f72380c28105261e0c37f45b5897612e41f8870b115100be2da80db005e201a2dac0db03f60e8c2da84bb09720fb4385880e8b6b1f9c06d802f002e16045ea85b5018a039407484eb01be21322dac7e701b600bc08784eb0fc10e6e28280c4805f0fac0fd80db002e160428b85790b6a1c0401784470d160a4c38d80e301be05a4072842b07a20e6a017c1fb01b6) (ReplayFast.packedGroup 6 0x9e217ac35b09550ba626a8548854b089c0ff4275871a038a122c245073d09b618e82c084d70a24125425187120ba2127c1a1010d09162a98590846f0e041be83cb078a0ad41f3423185f6086e1ab8132842b0c7412c420984c6091a0fecb7b172e083c21280d283f30bf422c41ef85ce0af20b8c18b08b5003e0e0817118310036006800b001e17b2006c633001a177a0f4c0eb073e0f2406941b38e7601a20d7c11503c616ac0814167863a0afa09dc33b067e0afa00bc0170e9504ce00b8378805307f400bc029002e0e943894121884e0f7a076c703041900e612e828104ad00be0bf8680804f01d43234017802e00bc01c80ed03de07a443081a1032e172c017803901da21840cb81211725005e01780390052009c00b81ef03d221840d0838304a204cc09687fb008a02a440d41338052009c00b838304a20a0409940d981b21bea099c039005e011440d80ed032e005c25e84b9020e14542cf86ff114610ec40f843c81b31bf423086f4814716841ef409b898a032201cc027002e0e0c07680a301b2048401481ef03d204cc230803904620eb412781a10b96026a099c0ed01460364090802903f207a40d98167026604ec12786b70212026a0b3c0ed0146036400b84bd097206bc3678166835f12fc25d81ef03d206ba0b3c16707c61dd20d9c0ed02ce028c06c84bf097607bc0f483d1035f06843ac413b8bb2184a051c0ed027607bc0f481a108ea065c05181af07c6217a0d7c0ed00520c7c2c2413b804e005c25e84b9035e10ec5e6813a835f0b9c10d813b81da229c61385c4824303b410a81ae81db03b410a88291155040636c820081db227c43d80ed111a0dec2a3855306ea0dc41128239041e0b5401481ff0402097416182bb063e04ea076c89f01da13ac4558447043622a2076c02f114a00a41f18b8b0d5e1b942c483990442164c3a08293182e04b440140b787c60eda014c209005e07e40f78121036600a405b8231020212fc36a83cf01d908ce190808880f7188c32d807b0cb103d600d8019025502de05b802f114a03d443080450e6a206a118c4390d41086e0138bcc822f03ac06840b784361194080802f097e12ec1ba836b04ea045c3508461016e1e0210dc10101ea005c275821b04620fc45c5855f0d7508c601787891145086e07a84eb020206bc5e841b3822e040207ac37506c60a640d9821b005e009c07a8899020212fc1ba836b04ea21cc13186a10c4204aa10dc02701ea1da20d9c02701ea0d2a080c101004e06ca080c86f005e224444783e3004e0e4425f84bd09760dd41b8821b1126040411f876d0ede0ffc409421b90b6086c1f986968437223c013839106f6151c10084bb097a009c16184128427065c5c941f587e20dea0d9c0f5111d05fe3aa80730ca1045e0fc81f503de07a408b82691836098c08bc02f10ea09943ed40db8222098c3db40b7879e1eea013c4d7004d02062e980c680a309943dd4029805e1f22013c0db022e009c1f181b304c621ca013c0b702ce045c06d83e30102014400b84bd097612e4013821b0ef21e14109843b0efa108444e4027816e00a401784bd09760dd41b5802704ea1e12013c0b7005200bc25d837506d6009c13a8760804f036c08b83e3016e059c1e883e501020144102802905ea009c29985bf005200bc25d837506d609d41c3869f07ee05fc2284027805e12ec1ba836b06c608dc13a87790e0e1a7c14e8027000a181208bc0b70102014410280db0052005c25f84bd097612e43ce878d0d5205fc08b841b0876084c3b7849305ea223c22785bd0aae08c410d878084630a941318232822f0dd401484bb097e02dc040878d097a1e740b380db005e0dac13a87810f1210843cb811716e6098c2498872843700a4104c02f06ea0dac13d40b7805e0e1c06d80b7010206cc1d683ab06ea00a41b5802f04ea1a84076c3d1025502de02880b709d612e425d837f08fe0c1c0d9837500520dac01782750102036c10482630f1203b41f98852841300e425f84bd0efe1a74122855b0abe2ec45c5841d113a082443c40b7807206cc1ba802906d600bc13a808100a2036c25f84bd09d61dd405b8029093e117c2308789098d02de43d8783107e1dfc34e80b704130e5c0ff41b380a213ac0148895022f00a45d380db0052223c040801717161b942738c1681db12e425d837f0a150206014802f097e12ec1ba836b04ea020435080ed079e1e02040c08101b607e40fa81ef03d2098c1348c1a81db036c1ba802906d600bc13a820900720204140805106fe005c25d84b903f207d40f781e904360884076882b03fe15142a3855f06f6117c35c883e81db0dd4014836b005e09d425f81f903de047408886d4816f05fc1fb85450a8e16341bd83b708be10740d980c30e5210443bd832f05e2123c61d80b681030a0402880db0052005c25f84bb0f4e20cc0408167079e0d34354821b044221bc44784bf09760dd4014836b005e09d43c0826b04da12f43ce817f01da0e1c08b82c3082208043958545018616341da411787ee12ec25e84bf0f3a059c2578793082a0bc40ad857b06ba16fc05b841d09461ba408b85e08103036c014802f06ea0dac13a808104130f3c3554081805e02041c3410187d61a5a040c039005221bc1ba836b005e09d402880db097e12f4447810107621a743bf839703fe)) (q (ReplayFast.packedGroup 6 0x7dc0f6811f10321f1408a80c10bd617c4036845d0bba069c195801b068a0904053406d818207b41b68499104611a42f9404b800202ec05e808b00da0abc408825d03da0db40f3825904aa0e9424c882305ea206406080bd03da07dc3e2811f00160454025863708c218e2036c0bb017a022c000881900da0444402406d80da0ddc1b6827e80d3030405d806880db000405d80bd0116006c0f681f7023e18d436986bf06560d140e281a700da027c22e80a7861a15c427b8096813f07b41b68499104611a436b406d81ea029c03684f88063167c1ec401d85121a1a00dc0bb017a022c0008819003a006a013c02708d2118c341402782f619a200dc001017602f404581ed06ee0db40fb801b0932208c1f4866b0cfa11a4342401b804e02ec05e808b0002206400d8031093a02fc091809f09120f7424285a50b4e0e945e184c910221ce4123411d83be025a05fc0310036009c00080bb017a022c1b280c106ee07dc1f48679013e122424283a500560a7204fc819017603041bb81f707d2179c24e83d70b3a16541d9800b0f8900c600d8001017602f4045848709060e94244881110320ba41238b950ab5006e0138001017602f4045837706da07dc05f801b090e0fa41d2809f0cf9006e1bb81f707d20a0406080bb0bce1a1423c811d0cbe00c400d411d817603042f3867d093a2064091828107b216742ca83b304ba002c1218253127d02fe00080bb017a022c1bb836d03ee12241f4867d090a0e9404fc811048609ec33b406d980e025a013c0bb017a0ddc0fb802707d218aa034c1230055009e05d80bd0116000440c801d87c6205200dc01d0fc9000600d80830001006e00080bb017a006c03c8624803701fc000c3b506ee07dc03680bf076a186c013875305f206040e680bd0c8a03042fe80b103da07dc0a082ab0002006c0d8811d0d89000605f861b018217f405d8669013e072c0e484e50dea1cc400081430d29006e0a0801a804f07341da80bf0c3602f406085fd017619a40138373035a01a40be817302f21a54398872706d601ac3a8805905560d3c0b880bf0c3602f432280bb0cd202c41fb840f08161d3c0bf833105e60d320e6c3b506ee07dc25b806d87d21d42034c3b5039a06b41e580bf0c3602f432280c10bfa02ec334802706e607cc05881e1183213bc61c80690d2a0004036874f079e116a034c3b5039a06b41e5802700d1073605d8669017a07340e4805900d61cc20d6c0bd076a191405d866903da0db40d681b50e4e0f240bf4069817e186c05e8645017619a41b980b103c230642778c3902e20f3c3a782f300d1000e27782f700050f3e1fb840902fe0cdc24743cb818217f40a0836b0ea10f26205849a80d70d940f384330959000e001806a876b01dc05d80bd076301f4314402788ba0d940f384ab004d0eb632780730cfd0eae03983370d010e6605d80bd017e183c039860a86d70ddc0fb83e8804f02ec05e805906da07b422e849905da009c05d8669017a01c432242ed817602f42378463005d009e05d80bd08c2009c33642e990220abe3e2826910310ab60cc83090d36127c2614231821e0312105c1b306d502e6112872e816b02d405c801083670874157821e827f0e84243413b84b20ab412d40fb8742125424240f38b1213fa06bc35f06c208fc10c40cf855a04ec1608231057d025616682dd0575021e18f87e480eb2fdc062405f844e039c3db4055817602fc176405389160fb4337403b817602fc030401b80d213b429c4019836a123a003c0c10176001c2f1805f0732198c00c80750cae035c32e802b0f8600743e78095172e02ec05f803a800f033c05d80bf0f5203ec0438007003600ee03082d504160b943e940078f5203ec1cc805f0032030402a85f900a6180c19882f30f9a03042fd81e703ee07cc0f687c701e6148428f84d317aa001c064817d036206cc01d40558f521f3c05e80bf02b60154161813f05d2080209fc1e703ee07cc0f687c70182030c08d85ec81e705641f9816d0fbd033e0f981ed03ee079c06787a90f8e03bc3eb40cf972e1f3c04ac1f303da07dc0f380cf0f8d01d600087a8803302fc02f83990c2e05b400c401b818202ec140801b005a1f0a00cc0bf017a182405d860d010e186406085db00be0e6430b80190c2a035c308813f0f9a01d43d281e70fbe0fcc03082d506b6187c17281cd0fa6083c2a8852502b201140d681770129021e05d80bd031e01cc04387c4819f02f405f84ff0a860eaa02fc7cf03e6030405d81ed03ee079c05f87cb01e61ea43e380e70bd2195c00c83ad00be033a1d6c0bd017e143c284854717aa0eae10080c70586056c02a4019818202ec00c4075817e02ec30680bd0112187403a87c4873302ec05f805f82d2017a00cc123003200ac3e140f383e607dc07940fb83e6030405e81f7017e177c30480010c5e0e6407d80bf0176017a1ccc0bd0176189c06085df005618f400c87c286f308bc11287b8830b08bc223820106f20e7a0a1c185028603ee06b80fa87230bfc17d821c85bf0e34192835105be087a1bcc5470b210dd6149825686e30e2c1c1436b847e08721aec35d06d30a241468af286c7126420c435d93b20a0c4ed435b86a611f4254435784ca07fa1a6c817091d0d2e11781fe85fb00dc00342e985d2001a13ecaf5044e2ba213cc27d06d2) (ReplayFast.packedGroup 6 0x200fc10f013500362018bfc800f093c0f681e7033e001c183805510aa003442c87cd10a20994124855b176218b442e400d800e015442a880906e602ec05e8377063a219c0cd88510f6608ec113866700e2190a004cb8500ad001e0038055049e0114406400786ee0dcc02a823900020d9406080bb03da07dc0038299005a093c18e824d047a046c004400780020ddc1b980550472003418f823d000e07cc06081f701fa011404388150f62201401b80ef0bd1003601d82e705aa01541b28377053607dc0f38135003d002600380c1017a003432585ff00121b2a000c1ed03ce00040cf80bb017a0222210c28d041910761d081fa85e304b4361423d883a0bc4435401f86e60ddc11e841d003e1ffc3fb87f1083f0fcc05c41e9888e07a220ec2f110e208a43da440396fa2e92127c0bb017a07b40f38233049d0de60938510865b0a34108401f818202ec00f42f186f21ef4113887e803f19c417885f7003e178a178c0c1017614da14cc365018202ec1bb8299005904ae094828302550b3e1128c3c83f309945db413d88b207e409e421b939a0a0c4e541d78336065c506406583ae01920d5c2e70f4105d616782be82c703a41128217041a0a7c2a58555065a2f542bc8bef018e0e7c06981ab02ea0bc4201814902c614ac26782c88307060c10d41fd85c20b020bdc17b03f9093619d824d064910662cf86fe85f7127c50d40cf8702033c12c41fd85f607f220ac26517a110461328248881f04a435942a7844e0a9a03cc3a500f106e60dc819e8817125423f44098d6a009a17ec22f01de0bf21ffc293043d0f6e24a8c1281bb048c06e4395825203441ca83da87f3089407484f2846f125407d8481046e079426842ed85da121a0eec1dd09590f1e08483c687a312541e880fa87d3125420c43e582d62e921eec265021e181a17ac15b05ea105a129c253018902c60af80b087af27941f689e087a311fc1e7c1d309590f2e20c8413079306240fc43c1844208621dfc9e307e227921decabf07e22af21ddca3d076b0fc451f42ad84de046415643ab87560be21d9c11102050ec60888112875f03cc22543ab84c60eaa1d6c4f70ad50eae2a38bc3096207fa1cec28917550e66529838514a90e5e157820280eb03a4094807486db0444174436b850a108c059435b94920e14523434f96aa0e145ab434d822a041212fc25f00290d261408600868b29941c28a6280eb01d4376430d861a160219ac26f0c590cae604820c861b2ec43164131844e04c217cc1110b2d0bde270802485eb11141cf42f3949a065457842ed893a0f7a174c195020904c609882a485b30fcc1fa8aae81f303bc07c42cd844e0832156c37b171616042a3858d17aa0ab40ff425384a60eda157c5a90a89002e1ed800b0dd90ab631883b684ff08945ea8bb10af2031431683af073909ee07480e711950406077810083bf08940ef425b85062eaa12ac3070de1094e2c68500848716045ea8b9e847f03a4040421b839e00a210ac37d05b20e4415e41fd84b604ec10d41e185ce11020efc227119507365ea8bb10afe031c10083970809072e09486ec836301144ed41ad8506064e3a282d50303138c160417f83362de20bec227040105ee19c833f04b105e602289d882e708045da824a82e305ac1c9415385ba0b3415e41438a96083a09fc2dd057901e618e8079019f033c12d413d86020af208fc339026503e60638403073d03de074815f018d03d611288128163065c05840e3832e041206cc0e9044a0402058c11117ce1be204fc22701ce040204cc3f30559003e0d2800e81170fac34c4019866e006203dc0f903e203da03cc3a5042901ce08a810280d70e3410f4059871a0872025c1d306b500be11281fd073d009e117820080171b942864003871605b40714001809600040418001009601e40258001017602f403f8624800302f40008645009602ec1d84001809603d401380010326000a000c0c10176012c07a80730bca000425b84b301b21a041de867500161e92013c0c10176012c07a80730bca00041b280bd03ce04f40a0807b01b20eec1df8027090a12aa013c0c10176012c07a80730bca050406c8001017a04f403d83c10cea0efc1d5802f034e0ea401383350baa077c04c40038176012c07a8073073200041d480bd000605cc0c081790cca022c330806b00b202c401783ab05da0cd42e685d7023e0d2433d8437013d047e226841b013d02c600081ed06da102c09f84968007030405d804b01ea01cc2f281a707320dcc058837703c2000c11f867281eb012c05d80710cd1036605d80bd0c9a01cc33e409f86e607cc22c408b8096022c3a9402f809602ec05e802e811702ec05e83ac809702ec05e808b0f8a027c05d80bd0116000402580fb103a2024402815f017f043c374409f817602f40458001009603ec40e83ef101101b65bd815301a901a617382c08097012c05d80bd0116208c1b281ed06da079c25584f5092e01b403480d908de027a053c2e30581027e06c84690e4501a609680690fc901b605d80bd01160ddc0fb8809032e03643ab83d107ce1d42025c4f5017602f40458823017602f40458809032e20741f681231725006e25283de8003012c00080bb017a022c40c80c103da0ddc1b681f70f8a047c08a801b04f60ba42f7401b817602f404580010096)))) (q (q (q (ReplayFast.packedGroup 6 0x1d940ef837a869f0df40708169072605640cb8b66847f04040b9842d06fe0ebc01a83db023e0dfc48b8b4515362d04119c44701e504060b9842d023e0dfc1d782bd058608cc48b8b41045e040454d4233806a0dfc0b987a103be0ebc1bd81930865077e1fa83ef16c9064e1128227123105ce1d7823f069e08cc17381ef0f420b04161830705ba05cc1fa837b032610cc14281de82e70ebc01a845f044e05cc2198415140d117e01a892311a2116e1f7828503250d3e1f981ad047d08ce11f83af006a08cc132834f089e0dec219822513310d3e1d7823304ca08fc01a87a105aa267c4cc83ef017108ce11f8233075e00d422d87a10eca0b54161834f0406150c5cb80b3140508ce1d780350156117c119845a88bf0ebc01a804f0eca116e3c8844f87ea0fbc5b8423f885a047c1d78035089e116c213894f047e260222dc035023e113c21683af023e116c22f8135084e26144c38981129e111c45a80f3845e03bc06380f3073d117e4ad810f14f5116e08f84270dd2253a228c2650a8e2f0c3c742798a8e09e20f4c16b03d1113e1fa83f307de2d440d58b4e889b0b9c22681ee83c30df40f044419856031a216c11f006a10b4220894f02be2612226c26308970b0c1608307176d11062168151075e00d4220815f086e08944cb4441885a05441d78437044a254a21ec227086f0dec219c5530a8e10e4107442d885a054408f837f075e00d4219843706fe2a9c21dc22506f602e42a3843985aa1eac100443782a205342124433968a057c54d41ed8f4207b43b2442d82a20ebc213c2650f21021e15e8307010d10960878c36842f0a0c10b442384c60c3211ac2630469107e14185ba882b0fbc1bd40398aa6151c106803903fd103661782cc880704b45c9408181de02021d7c40306fe2ca41bf8403006a2a4459683af02be16043578bd50afe16c4206437f863e0dfc160419386f6154c0c94403806a0ebc20181ad86f6154c0d6440d8192031c07280e901de244c206810f12b110361be813501c205a448a808b0f7e0e4a201c035023e2c8c1f78a8f163e057c2c08bd5018e03bc48743af87e60fbc12a81ab16750b760558690826b0b9c09a81ee84ab0fd41f78b3c823f0b9408f423d806a0ea41c3411987de174a01ac23d0232095401f82e505ce00d459284f507e60c1c5eb8974806b00fc173811905ba095401a823d05aa13d41838321075e0f1e1fa83f3167d0ebe5e8837b04d2154c10782291165046601f82dd06fe095401a823d05aa2a4417282e712ee2c74597811907e61ba42c0837b0d5e05245ea85530b6210b45fd80c485bb095401a803f05aa011417282e71482292c1f9837b0aa6083c11488d884ab00d411e803f05aa011416e83af04c60d3c17282e714ae13d41f98254875f0b7401a823d007e0b5402282e505ce100c1e383af1422295c1f982ac878f00fc17282dd008a24f401f82dd006a0b540228225078e083c2a58bb104020b0c0b38948880700fc17382e505ba00d416a8045149e107c53042dd806a08f401f82d506fe0b742018225075e083c2a58bb104020b0c3b283c71325100e16e803f06fe00d411e83db07e60b9454d82ad12fd0f6e17382e5168d0b7601a823d007e0b54131879507ea0fcc1a782e705ca0b721a7c225087e18b216ecb53056f0b4c3b2427997861d2201ac03f05ca08f401f8045006a291417384f506fe2cd44bc830716520fcc5eb4035807e0b54022803514a20b9c53383f306f6154c2e088de806b08f401f82d5070a0dfc1ed8b41154e13d416e82e106420c4c099898b04f20d3c13781190b020dec5e98bb10b2a154c00981ff076e084401a822107c20a0415b43db85a608f401f82bf0eca0c1c378834f87ea0fcc1738b6c847b00fc1c283f7008a08f45998a6309ea0b4c1bf8765060e0d3c5b5899507ea105211ec03f05ca00fc1c282d507ee011411e8a5306b60b9c20f8a6c847b0e1401f82d505a61d9411e8b3916420fd4488837b0452156211ec385007e0b4c3b2837f057e0c1c11e8b4d16860fd420a8982847b1d9401f837f070a08f4112803f05aa083c2a58bb10c5a09941e3838513390f1e1fa80b886ff0dfc18f8001057d0ebe112843f0669050e11780ef04fe050a08fc11f058108ee11d829701ad0cfe17282ba85670cfc159813282830aac0a04377899a123a129c3e304a50dce07783af0b850d96141812917e50c6647a88fb02be239a13ec27d045208bc572430181d22412167c50916f62f54057c0c702a21aba032c065015d047608e85d48537043c4ae4299820a093e2898bd50e3109361268973032a2522126c19b032e24e20a0c141007908f65b0891b05aa0b941738b4316be08f41f88c2e847b083c1148b54847305b41738bb303dd08561c6806b03660d4409941f7815601820b9c227050a05ca0f9c10f019107b616182d5059d00c61f180310d5d079e0cd851c83170c1c15d40d197da03420bdc0eb03090006000817a819f000406741838002060a03cc00100f1005e0008016826700040994029800200a208fc00106fa087c1a881b3057a085408f413586fa05b4070844103161034180845a82370f841e340fd85c20c6416040c187420dc205ec2830d3502ee1c283da810f0b0c5db40558a36166408283b908ce0dea01dc31f011100b62828112800f04bc3614001800e) (ReplayFast.packedGroup 6 0x9c35a8116828f0b940a34325867a0c921bac74505061a3a1b7c035141908d61128234810f098c043436787ea28321b1ca0f06c302fc49d4359850601421aac3f51725030e061804c840f09841034001857e000416042a7854e065c0ca8a6e854f2c540cd8a38851f0a9c18a82be83bb0a3c0ee4347825a04a44e641eb868e0dd20c4c1bf08b207ac0c48362837f0d540df8412868f0e041ff433b867606540cd8afc867728cc0cb8a58837f06fc24c433982220c1219bc49f15e107f61d68096802f04cc00b81fc866707bc173844a842b0e1c3fa40a78ac60852043c2e3010e029a0dec38d057a06f4160431b863e033a174c26f06350abe13782af03fd09ce08a82e884e309cc138813285e70bcc191c19b032e28c212fc25f03fd0c6e5fa807285d7162c16bc10f0a0e15ca15ac1110b450ace161802681f315e45ea822f01de03e40c2429581d2049c5ee41b98372158437b424581de08a412286f684ef03bc3f94259858630f2123c2d5007d08ee1738970846f0a343848640838b07144cd896b02d6065c00641c592d60f940e2823713150716142845d024e143c11d804117860094123824b00fa071419480a48477049c5cd423780f2266c0948100842b15243a44207868e081c17582d683e30fc42c5413b82760964139813283bb0a5409940eb81d620b20ecc3330045074e1f783f3169d07465c88640838303ac420419f82be06e20b0c19f02c1019e0b68066837b0ce41c88214837303bc063419f86c208ea0c6c3eb0969060e1d083d0809706d4025417787e6113a0b0c2ff056504de1d08236818b0444282851b018a0324082810302ee04dc0af8161038614d20b2c3f301e105161f78124817703a405d411d81ce02ee08781f080cb1584062400f8382003a025c019066e0472014c04b00520e141bf8495082606240a283a107060f9c1b78459086a0af2031c359079d00a624a838506fe104c0c481ef08b206341e4835f0052077425681d900c500a61bf8385092a104c0c4804b07420f0c0f783c908b21204032818d037a02ec014406586b60c8c03240bb83ca06e2032c36706de09da014c02903060744031404b86fe0594032837f02ca02ec1d08385092a0f1415a841303a60cec09984530706012c240819f06760c8c13b404b8742012c11b41d387420e1424a841306b603ec0e984ad08620e0a032c0bb07420e1424a83c5056a104c1af831b00ca0d6a18dc0bb07420e1424a83c5056a0c6c1a98481033f0f9c0f2819e86ef0cbc1bb43a9851a0bc21cfc55903e90b4618982d105750e66320812d08321452182c84116fa19520f8c82d16fa2f82042c4950109019625381f108b101860328060831b0c140c6845887272634088895083e307c41f343878aba2e5c3a2437f870a0fa21adc3a10815064e1f5819286ab0df420b435186f60a34248434f844a10e43874349851e095a10fc19517e5076e02d8349068106de1aa81da834b0e24171814785820af410f81b306a20ce41c88132801f06940a3800f0a5e06720c1c1b703050b5e29d856d05ad0d16137811507710ac6142820c854f0afc15e830f05b604ca076c655051a03b2152c26f054909a6158813282e30fac0b8423d832e30da119c2290b0e16ca0f4c0d30dda05445fc40d381d21abc2c08b7b17aa0d6c06941af806e09a40d741e184ca15f20b8c4470ed505263578b970841047e0968100815f13fc057410187ea084a04fc3f302d6103a045c2e704d902061f983ef14e100d601a8387023e08f40808045017202040a8811f047a0404022808b086e2842045c08102a20ea408f823d020201140af8437073102061d4809f026a040401a8045011628641a28a7107e60204470408b813e04d408f823d02020df402283ef011628545088a1b044a111c21985910b5e16dc1cf840501ca0b0c07082bd02d21e1a045c11f047a0404022808b017302e411283d481731b9c528408b823e027c065823d0202011404581e914a208cc46d408b813e0fbc09a823d020201140a480810866238c2d780b90586022a05cc2bd05aa02e20a4c23d020201144a080d9886614140f9409f847a0404022811f013e03645058a11044a10cc28785af02e20b0c0a4871711a505260228101006a28641f78169029205ac20281e1143505c611e8045023e04045088035044a10cc2db8a19057a07bc16a81711435036601a823d013e011408082a7044a10cc282859101b20af416a820f0a962ec4100834f01d20fe41adc149018d0d3e51580f911a9036611e82a7008a00d408082250866143c16180d914560fbc0af808111a9036606c81490b9d0a9e02280350202047c52a8a2307de057c07481df018e295c27f850303de2dec2c782c301a610140b481e1888a078211fc26f0d49027e08f823d020200d40228a65142a289c528815f047e0af4161809f11bd08fe08f80450202294411e82d505ce299c0b582a711bd08f611e8101008a291211ec101008a283c0228101047a0d6c1f7815f010223620f4c11f144604d452b41df81d205ac22041cd845e07a20c9c71b011505ce08780e2820305cc216837f075e00d408082d505ce08fc0ef891d07de23bc0c9820f0866152c28285270b6e24640e680c7058603940748765069e23e20efc23f02020b540b9837f075e00d4113820f0866152c5d882010586)) (q (ReplayFast.packedGroup 6 0x289c14182e7058206040ab830706c90b161f98427128109d651b8389071a299c51383f3078a237a114c229083d03d6112837b01ea154c16182bd05aa1cda04fc05102862854506809f142209d450d838b14160b141f780db14310b161418b8b0d5e107c3728b7b072909d650683f304c70dec2a9828317560c1c16082d50dee234a04fca0d07120e3450d809f1415036e27a80db007d08761f9816b057103ce0798a2c839307240524125821e04920b2c227029d056e16980288147057c1ec4081864a020451e405181460464028414f853e0834161854f057e157c399414b86ce287209acb97059904661738134818b132405340a382ca03145258a670232052c0518a748297050c52b830d04ca251a08cc143143601440a5805114ea286c51e83f504ea057c538838505a613d401f82c5079503160b2815b018a283c5268a4707e20e6c2c540c5828605940ad8119043a09fc0a7827f018a0b7c211830d04ca250a0a7ca51029e298a08cca15142e28741f8837b0a8e046450883351269056e0b280510286098c17c8a4d07e228c42c584c90a0e0c8c083812301be0394063815f02b6292217cc14302ca098c10e814304fe162c264831106a6056c1bd8bc305f20b0c15f82bd060e0b541b7844708510dbe5ba8a5482b70b4c1c282bd05c2056a1a9c37b0aa6296407a82c311ca0af416a86f6862328dc5348197020a043c4a0421d8286059410e42f9902603d43734263941e285450e8147142208941f8841e82cb01440a181651436292c5338a3d062229b4131814714ae18b42a382f886230e8401a838284f30c443ad416586a601440a1816505ea051c1b7827905f10dbe5318a531472089414183f310261e645d5435387420e0c1a9841d064a0e841c1858106de0ee41c380f9006a235a1cdc4c907910d562828527018e1bcc0ac42df9466294c19d80b104c6044452a875f0c0d0316410882514de09fc06286f10ebe29ca13ac19704ea05a40ac851f0a462f545c880c70a7e1c2a13ac0e104ea039409180c717ca1c2a162c33d05bd052e52583ab14d904661f883c281e3130c125405181e201441628a21145e051c51181430506287c1fa8700810f057c1f786e880a303c450582c500a228840a1808714520e840a58382810f098c0438a1f1446108c31681190a910b160788a2683971abc5bd81ca8547174c0cf40f794720ec446b40f181e203dc526812905e60d54518414f884e108c4a041198222141c26480c9029e041207bc0f101ee051c0a1825302320924104411997162e44124811884a729a400d8a50841329641fa8a3282570b4c0f7411994b20ed451940f7828628740a3801b142103c602881430412051c0958353028601441048147025603dc22680f081ef050c095841d02860ee407480f7044a0a0c2198163073503de52a8a33023203da095c383074204ac5238a4107aa2912095c2a304c604ac074811104a504ae0958a508547298c5298249850604a40b185108413283c50a8209142e098c0438217142108261d0836f0705031613180c50a8e2f0c5d081ff0412092416282c705460d0c21743d98586064a1eac3e3050604a400543d181d20d3e094882d16fa0eca06dc30705aa2ef2028c05101b6050c0a38a411442292c1a78a4c87930c8c37c43c581ce1fca028c0db0286014453a8a1b078a0f2452b43cf81a628f21e4c01b1459028e1fa8a3c803704a414180a3003611b423883df09f6092a00dc28302520d94083846b0035028e0948b93175611bc05143c594ea28b453383af947a0fd42c5850717b6057c172803f14e100be2c48a37146603a4017433f84ca18b2028c0db00a1087613f821c839b04a40e6405182860ebc517833f14460fc41418051126d0cfe51783f10439046e357859f093e04a4092811b07b108761bd8bc3177e0b94140821d04960884183881305860cfa1e1c75d0e490ed6094870a875f050c0a383af04fe103a1d7c16b146628fc1a7c12905061b0a061c0c302b109fe1f983b4839b035414186930a19052e01a8a1e81e70fcc50f40f1806a28e206dc143028e036c52b8a1b145a292c53380e9147a03c45368263084609fc31685090a92173c283814b17b503c6112841d14e210cc0af850517b5036e0a3814301b6282c5118a21144e287c1f9842314521074515844702be03cc46a40db81b629141d78a0e81b7050c0e6834f01e20fcc51b8a33147203a411280da869f0e8420e83250d5e162c2c08b970a0e2ec407b8383069e0ee601a8a3681ef294452a80f71465073650a8a11044a073450b82630e41073620e8a19141a073446942f594620fcc17a412b822204aa1d7ca3107e60e4607483fb127503c60788a6301a628e20b2ca1702ca28321c3c03514750d4e01a8a30864b0fcc1f58a3a85eb03c4523404d81ce0132122c58b0b02204c283857905860bd4063416d851a04bc0684135871607bc0b681350582110c1c1835308f620020efcbdf0f81050e52d8143057a0b0c51a81df149e00fc52f8a4307de03d20dcc0df024604020a1ca43142628d416a81df149e296c0a18a5f02be06e446e414394b60b540ef8a4f028623720adc3cb057e00a41924143844a09140a181b9187a111452e815b05860e1420b437f88121c5a0efca5b142628d40a3838d071228941728a61007e297c0af81de822f) (ReplayFast.packedGroup 6 0x6360c683ed07d62c6a0c6cb1707e22c620c5c2c30315060e183839c82f70fcc1f78ade82f30fd41f78ae082eb065c324417187e60fd4571416d86fa06fa09dc3a30275058617f816082c70e6454b415d85ca06cc14e835f0415051617281bc826f065c201412185120e62089c197021e0a62084c31302e902ee14482f0802f003c07d801700f200c203ac04500bd00c60228028802f005c01880bb00f2259412489688063005c018896a80bf03ec0144031821e01e457f8ae904ca017c4824017801e00c40748075021e09e40a9801712ce0a441728251043200fc4b8822102e225ba018c10915ea2e24183896b00622ba2084c11300f2042457981a51609042620d80e900ea0d3c3f9810907d62e8c0c78af316022c0c09b8146822701e457f410b81d20fea07dc3210eca03e60278bea81eb043c1328c3281d705a40ed40d181ce02ce167882c80db1abc0368b92815f0114573409b80ee0052049c5530a8e03e42e0407f8aa60b3203dc15b15ed018e23f80630909010604983768063043c2088bc517c1003e03d8079008200a4007803100fe010403c8029015e0fcc04d81ab1265026e087815702a2026a057c37b0aa614f43d0407b806201ec4f380790082027e39a802880f701e40208029001e00c403f873500f501962c5837b09ba141c2a38bc300c901ee496810f04ca1d9415b82c300f627d203fc92f021e0adc0a289fc80f7057c6194031801e01e4020802900f600c4093807f0f420b9417380f5130100c60938031079a145428d851316f6136c2a38bc317aa0f9403281ab166901ee093807b131601fe07481e880f700c408787a1056e0b9c5ab8b5902be1bbc1f24065821e099420880c9002a080c0ff832702be057404b82ef075a0b22007c00f00ca277c1e889dc80cb003c03c80410052019403f809f00f61e841728af680ff027c5804065801e2c2405781110a262f540898904801f01e4020802900fe27743b282c30f420c8416a80e900ea04a4085800f05c627641ae80d0801f0b543f687eb08ba278c03289e107d606340c9800f170d01fe0598079008200a403f812f0dda14343728b910742041c0c7832105120bb203fc7a106420b9c5868065161601fc1728af4816701e44ed8aff006225a203dc28508ba1e8409382d501660dac34686d10a9e0ca427081c90049019607d806306b5010603c804100ca01ec0d880eb0103089c04040f985aa1eac0be407b808201144614065808201940bc81a505ca0af401f82c301d601144f089dd02f6278a032c04100f2032c46488c700f609ec46582790f5a1ebc0a981a517120b9400b88cf060e0af401f82a1118a0b0c466845707d6111c352876b0d4e081c5d5404180f2010403280f901ce058a07cc0790082019402280f912d101960228903120a019447f407f8242160a020c04500f201fc073804115e62bfc0e082e50a1e0af42a382b315cd01fe03f80450602010203fc0451205010609782891082143c0208bc3004a01fc1354163908205b428782d517860b04183826a80cb03a4142822502c6019415841818512020a0a5c54f17221952041c1270106137c012807d00fe2fca041c5150aba020c5fe4121825e0a145cb8b7b0b3e02cc0908ba48107020c12540f9821e039c18240f7844e00e207ac1c5133103ae02289d681a70b4c0b340af824e0eca04fc0e90671021618e8b8880a30b9c4fb4031821e0de2017ca110712286a014c051001600a41c5802f006228bc1fa8a1e8063002c017805100520e241048143029602141248a4d07ea28c2017c14300a200a41c4838b010a00bc51180f5144100be0288143010a00a401883890722034c0174031828601440148389013e0212014c085001601440a180310052046c05780eb14ae03d452540eb828601440058085006200a407580af0236290411488d881d702bc08d80ea815f046c1c68a1f015e067a075c58106fa03d446d822f01de03e407b4029810a00c400580eb02360f3c08d80e90052077c51840298236034c014411b877609fc1fa8a7481d7002c018808501d609fc042803102860e44102827681d70ebc53a40318016287450d83f102860214018809f84c62842018c00b143a014417d838d1416286c1f88143010a0e041be81290062285c1f8837b02362f0c12e8286810b291450a800b14d201440a1808507160e241298a26810b299c0fa8553010a289c1c68a5105060b3446f4085819609d41c7402f849228ca014ca3d005e1aba005c0510286027c0148a450302002c042838b1441021601480eb1462292c17a828317560c1c16082e1030629240af8362801728c40e5838107de2924141812900ea0f440058109148e0f8404241818286014404f80291482050c028809f005229140c0819f871a28820c0c181071229020c0c39101d728c41f98a4a80530604014822501030a0c0a74029830200a41c58389144601d4087893c8053060401480eb01e60e3404040eb81d60e3451988db0b022f541be819f045e03bc07bc24514a903ae50f80af91aa16045ea837d033e08bc0778245145500a60148276810328cc1f98a568053020403a8029021e235c1f98946805303a409480eb022e14245bd82c317aa02bc01480f684ef0b1413b88da858b2e241728307057a2eac16182810782204a0c0ca3704ea29441628a670716))) (q (q (ReplayFast.packedGroup 6 0x1baa04cc06b050608e40998307049615745cb82cd013e23a2035c8f3044e1c84132895480cf127c1f88309019500e60068a83048201d4541828304822a640338a79007200a408c8099152d019e0cb80af06ca05ac1838069152d00e65418a9907ea065c11c8a97093e03c4011c3070265000e173800300d206dc033400d81d60034477803913760a3409682cd0a9e1384011803712a100e6006803914fa2a1c094804500520404035403981d6003401c8a8682870b5412c4039806223bc11c8aab007201ae07d8aac80730fcc1138197073e204c2e282d503150036075814300d6003401c814511d2253450689b514ee00dc0bf828d025a07620a2c145007300e403c8a8c807301e4105400d80d60c7c03c8069001a2a2c54683f10305003600683f5032e00e420189c2801b2a044e2800d02dd01ae03c813b02c223a4546894d141a29dc113817f0252146c174806a82c3082c0a2c1d707ea01145c38a0a828705840c2823900f205140a14185863e01e411c84f502ee05bc0c18a8b026e270a0c1c039032e0ea44da4039830622fc493822706f61fbc01c83a3137d060e146839882df23cc4e28149844e05220b0c161047204ec0a2c1451516011450d416180f204ec0a1414583ae0fc40a2804511d22534113837b0fde01ae0358038828b0fc44698935044e0dec3f780390746285a0a1c20b151904ee18f813381f20afa075c0eb152104be16a823681d703ac54183f307ea2a5c0458a9881d72a0c0758a79025201e40808a9881d70dec3578b8b0a2e154c02285b118061494507831f047201e427a8a9715322a540cb849f0752040423989b7024603ac0ae40ad827602b4170869105750436183825a820b0cac2a7807d03a1035e18380688197066c078409f91e20fd40cb849f01e102165fe8b7d108101ae1d18a8880b30e8c0ee827104ad010e1a4828e803b043c132801c801b055c0aa800c80670994352837b17a21eec2a3832706860d5c185822b045a15ba015c10f0219009e0878104801f0a243dd400785ca001c007829303d608640b082bc801f009c019800f0285009e172800703ee00ac1c6806b00b206cc14b830305a204ca007c033004e0694620814502ee003c0228213160d00ce0198027034a027a019c085019600ac0198a31004e2bc418481a5048231040c682e517560a0406b4033810a032c097802b800e069417280ab03ee0d040c3816f03ca0754019802b0522010a097c085004e06941e386af008a2dec525816b16ed02be0948182810b02140a28027034a31040e082c4810b009c0d2814515962b240978ab0804f0b943d080850332050c01380170309009e17287a1010a066462081a5037a0af416180af15aa2b6456b83eb06f6151c01388f8815f02bc0a1419983d2066462082e5057a0b0c160830703ea005c0fc894c83eb0b9415e82c305820c1c0de81a5058a07e40fa83eb12c107d617281bd12bd07a60cc82e5037a2ac40d8c0171505066617280850f4200c20aec3f3085610040ac4147960225a457f82ad150d04be5c48117860e01860cb85c480930fc41f98b06805f0fcc1f58b02801f011455a4007800e003c017811713b500be024802f0636051a017c049005e051a024c00f034a001c5828a8702ba0e3457f8061156a03a4583812f0be900be067831505ca0122007c00f034a00bc08bc2e5028e0c6c0fa80ce805f001c4ff89e905ca05741c682bd13f62734161816b06fe2322007c00f022e0664102821d028e0c6c022802e833306640d2814514fd06660d88145028e0c6c0678199141506c603c81451501045e0d2800715562a44172815d071a0af45538a7d058605ac1bf88ee801f06940d8800f022e04bc0d281e907ea0ae45ee816b01d201140a3831b14cd07a60d2821d028e0c6c0f441f5862a012602482bc822f04bc003811707ea0ae45ee816b01d22d6208bc12f000e2cc417282bd16b60b0c08b891e836306c40a281f5034a01e40b8813683330c1c0cc85c483eb01e40d28147063607d20d8c007028a01840d88ada80c30b943d082c1057a0c5c024c04900c1084e5c58b9102fd082e0228a1c840f0c7c27a41f5808a28bc10e8a7483d3011453a41b187ea0d1c1094185808a2a1a06bcb89057a035c400418396fe1c2a0c0c183077d027e172803f02ee0b12003c1b1000e005c0c089b5000e0904022809e830306c4003824105ca1e840c0800a83070fcc1fa8a08800f31040d881e90712060c00389e313ba27944da89e1088e03a421482d5057a0b0c461818513ad001e0f48183071205dc0d881f5040e2a2c0038a8c840f0a540d841f5961a001c587418383d20e240bb81b1030607d42c58207138627044e2816b0ff9081e5f78507036203a4063815f0f8228120faca03137a05ac02688ca83d309040ae40078512001a0efc3f507de281a0bbc177031907060e08adf07e22b820e0c3ed07d62b8a0d8c1c1048206c20edc0ef045e09120e5caef03930fc457841c5832e10920e0c1c1038a069455e41c583820b945c482bd060e0b0c0e283eb007e2aea0e0c1a5008a07041728b890f420c1c4d280f3073907060d281c90382271a0e4c17105ca2e2415e8307058607162c08bab17620a0410c822104020e744e441c1877a060e0c18b88837f0fcc1f78a0483630e340aec15d177d067e1f983f516d9) (ReplayFast.packedGroup 6 0x57c0c98050810703141b6405f80f2001c041897f0472017a041c00700f201140148239056e074c015407b95fe2c04573890307c603bc224405f800e261c4ba892d13020fcc3ca839d13060c1c0ad82bf01462612019c239004500be0a182be8047001c019802f120200bc003803315f62a14011805f07d62be403d8007027d017e0038033005e017c57a402f805e00cc03a800c810309f4106407580ea043c0408905010623fa040c283010208cc5744075916202044b24061920e02045754033804601d401740238066001c011806115fa0fc457d406180c2008a041c265042d0186019802f00c20fc4485808115dd0186486808115e1008e019800700462bd4480805f800e2a1407783fb12cd008e01782410066008c014837b00be2f0c05e405f921a08a458740338066067c017800707e60fd45a98283078e08940f089a2806700bc04182410b161324018805f005e00cc0cb8173000e261c03085c4806701bc0038b4b1116222459380331311027e08684f4810700bc1208031004700bc011825a80c30c1c04f405f805e0b64003800d129e23b4547826502c22a72017c05f00c2020c0528b05015e056c01740af950e2bfc2c5850712d208c40778902814b017c030803101f6020e02f806101062a1c5838b0503e2141c4b4810f15fe16cc481408380be018400380f1006201240038b8b1806162c2648133060e020c0528b49087a247a052c19702e611dc24f899081072cc45978977032e035c0b9406180f201841fb8177015e04ec04180a5000e0e8c06780df05d6259a06fc58b09920dec06f819b004e259407b88b081bf0bac49c40cf95fa2bc41bd80f71219020e057806102760fdc0bb8083014b033c187831502a60162041c08302be16045ea80c701ca06e2041c58b008a0292030c3a3000e0184041817715da2be41bd80f712110186057813b00c2020c0228a7080c304ec04183f301be033c1838061008a29ca06fc58b008a0b5c4a2408387460e140418382815f001c0068145154601e455280af022e03761f986af0b62162c2948b8b1806127c0cb81010b8a11cc091830702ba033c2d640af800e003403c8aa509ea0c1c18f833b0b89017e02f80af07ee001c07880dd160a00bc0a38ae681bb0fbc2c5850702be02fc1c98718815f01e41fb8177000e02bc0a28b8b01ba2e4409d82a7004e25b206ec3f702ee001c057814517162e441bd81110276037402b80df15f903761fb817701ba28f206fc63f01ca044402b868b0206048c06f82f3121a0e0407b40dd9806163451f848b093e11cc1798345127102be00380af01d60fdc0bb815f0b16141c06380e50a5204ec153815902d203745c940eb82be0fdc0bb8242815f0fdc0bb800d154a2a7c551849f032e122c28b85c708e5017e057816316ba2d8c0b7802f16062aa4075805e82df00bc5548b0302de2d920b1c07902ee001c08b816316322c445c581111722015c09d8a3a82c7058c09d804514d5058e075858b00f205bc539831b05ae268208bc00d154102be0578079022e058c5808ae7000e2bcc57f822506e6240a0b6c2270f42050c3b24163815e01e415b8030827b0adc0144117815e01e400380f1801a2a6a057c0f1015d0126024816d160903c6169837d057e0af4078833d079503c61be813c815f02bc0788007074e0e0c01a8af3160a2bfc1128049086d03c608b80af01e2001c0b1817f07e22bec5868b13044a04441f182af12e105fe0038b0f15fa2c541128373121903c609d800702fe03c40cf83f516a62dbc112811107c60abc4d1417f87e603c20b6c04907ea2d9a0b1c58b05ae099c4b640f18b16011416b8267128502be08b80af16562cc45738b2f07e205ba057c0af06360bcc0bf8163171603c460186ad060e033a09ec16d0312115409e40af815e05fe59f8aef166e05d60cb83f50d1505be088823c815f058c27a8307063e02ba0b1c3c7039102be17985c5015d045e003800d154a2a14551811709e905862a0834a828b0034542413f95ea09f41b9412f866e2bba078c68b167103ae2c584c906d9035e28c86ac815f099c59c40a9844e0782033c28300cd029616b89488133089c132872080030c7c0004083819e0c3c18a803900b101ae17382dd03dd00e6165813e801b02bc01c800d0506090406b8099010626d44d9806b02520b9c03487a1060e087c014408385060904052802901e2020c53b406b936a270c4d98045015201aa04cc0af001a090404c81ab023102660068039015e035c04c80ea81e3032c0ca812f0581026600680af0072035c04c80a5825a1174141806f0f420b5411b8bbd042a1d141ba81c704c20292075c283136a270c1f987011379035e22e8283150626dc09680cb05820b5411b8bbd042a1d141ba81c7032a0ca4052c54f014a0bda065c241060e0c843248195005102be00680390506032c14180af00d20c1c125855d172e0b3445f88f302ea23a2057c0db015d032e5418a99136e065c0b180d70c9102be0bb816f06b2249c09b894c81531e8c0144075848201d2035c1290e2100e601c800d00d603ec04cc24100520114141816511d101ae141824100d6026401481d700ce02f418483650aba2e5c16688e7023223c204cc2830132027c183824b177a157416a8b9716f60d04166816916ee239a04fc0ab01522fac0dd81a1039e)) (q (ReplayFast.packedGroup 6 0x14a406180e28003001c002800112cd001600080050036042c57a401b8002001400b8afd07e22bec1f6812b15f100165428001800200340278001001a001400d803f09ea0c7c00b8037021e0124016890c8093043c1f882e7147a242c02b80930a3500de4b983f10475006e27a830705a60fdc00b801b006e07bc024402d812600b201bc10f179200dc1ee81f904460cc40d3807700a307f4164401b802e006c4b4400580020034002804f887a04944584005801a005c0278017023a001200dc01b12e50006028800f13ae01d402c8aeb0746003c00b800115d203a40374059867203a4574405180b201445728a83002e072c5788067025e04a409d8a310ebe079a033ca83002e2bc45778ae7025e04a40e6806706ea05a42e4802880b3014403a8079150613d401f8315061e0c7c16d88ff05e6016407382b515d5014603a807900e201441e288fe80eb06c45738ae500362bc2038c00d151d01be4eb82f30109019626e84c900c3005402ec077069900be01782c080ab0e8c18d81fa80a3095457883ed15d9013e48483ed121900de13284c1082100ce13287730821002e03c800a806305c41de402b83be0f5a011c033000500860118002803b045402a400f801e001c00689b8802301cc6008344801f001c001800d14f6004455280791536003c5518a85019601a2007c00d000e003a008c007024e0404542400f843a2a12004c225029d000e0078003001900164b783ed12e5000e0018241001e004400288c3040a0d740b289d68007004400289db0006003c008800511860c7c25089d70042150c5cb8771058100160078005002201d2002c003000a003c0088205006200ac113800906d2007414f854f0aa60b0c3728765160e0dec15e82d5025a08dc23683de80130e8c01080090e2900ae0158ae68063000c481802b87460002002c00f002200ac030800511fe08d4482402b8022003c0018205005600c4573836900fe164403d4031863e0b0416a832d0a96153c5d88b9100420142015c903120e0c7c14682c105aa04440a58210802300c401580110006003c15b804f006e10f41f983f500b9013e15b88c511a20fd421388ac806f27b41fa809e80630044001802b001e081c46489e9044e05b450083f5086d00ae008800f01b60044001800f040e0adc08f8b31123e08e4024843c802300ac0088003001e00c4027803680bb08e4504404f87de06b201bc06f047206fc498806513d500c646489fd07de0a8c4fd402b801e00ac22d800f0006017401b800f000600ac02e82850d5e2e5c01882cd009d01763d082d500ba055c11b4037847205da015c00f00060044015815f07de00dc0388149026e2cc2038c3ef00bb1e8416a8350806f02fc45b402b84722d8c051898e8023000c00780790022077c01b815f00f2017401588d1010e22b202ec9ed010e24aa01bc8cd13d600ae2a0802080130a040044011863e0c6c03c803702be0fbc02e8011004204dc01588ba80bb0fbc09b802b12f900de03c8031009e00dc010404f9172017c4914031967a09540e2897a80430c7c3cf817c802315242a3850706aa031c0c780e5011a023c070804f00ba0aea004c1350a85000e010800f0006269c51888d7044e004449c40038042003c00480310006036c4ed4003801e008401888c30012000c0698181087a275a018c009001e091c03e40098042003c0048071118627844ed811913c60fac11489dc80130084007807113c212844eb800313c624a41f58031021e00244f24071801e0084038812d051a081413e8105010101f6096828d046e084403e8c0880e32424001890b11620fac015403b89b6026a002c1110caa03b401d8513000a13f201dc28d025a076432a40378a862e5c00e403182ce050c1364021801e00840228029117a00c406989b107ea05d44d683851352076c4d54031935e057c4d4872d01b22492010c031001e0114010803701a6047c4728003023610f201bc0d3149a065c1238236804301140078037006a00ec0af83ef004208141d2831d04da059c1b882d500c60b0c24480b9080e083c2a985ae807723841138011128900de524815f07de0d82010c0bf049a100a00ec28d0599004608780ec801f00440078007154a2a140cb89b904722a8c00e8121153500760038011150a007411c8aa3001e2a9418f84f501ba2a8200ec011000e1e6c50840118106001c4b389d900222bcc00e8ae48023020c0038967021e276432a851b09b6145426f812d002200dc480401180220084048809d00e200ec5194083800e003c04189f907ea07144964083800e020c0078095014a065c056865309e902b600780070106025405280ad02be021c11c80bb130d02b61fa81c51309029611c8b531312028e1f9802a812b2d241fa81c512fd021e0b9810f17cd020e003800f008a020c043805f040e24f2043c20714b1020e0228007001e020c043893d130a0c7c0588095015a260a043c007001e017c041c98916a2043c043405f87ea0712007c00f00be001c542405f801e001c4ec8967021e2bd457286550a2a134c17e890080a32bac0888654801f001c03c805113722a6c00780cb09e9003e003805115420fbc4dc807915362a3c0078265129d014603c800700be01444f7813d0106056c4f940838106279a028c00700be27d403c804500521e843b282c313e2) (q (ReplayFast.packedGroup 6 0x3c10183970a8a13645c8858d03c60054039834d068a04e415581b50386067429884cb0caa00f41e98130801f0fbc08a826f07fa0b1c00883450b32166c26d84c9002a0d340d381c3182a025a005c11504de003402980050b1630dc11f866f09ba1324163848d002a01cc04b81c3001613c2006c26f000a04540078013002a136c2cc8345065e146c039834d038606a400e800d091d004e007826f000a004c1a285990b36151c26481ff069a088c0d380168027012c0da826f002607fc111801786620142009c26f0a8e0072007c11504de001410185450a8e13645c8858d002a01cc1a68345038600740da8019001b1734005c52d00060672002c00d022a09bc00282030a8a13645c88060800b0014006826f00160b0c15e82d5001e10fc0ff400f801e09bc08a82230026166c1a2801709b6146c1a6819106ed005e020801480270454032400f84de04541f58569007630da006c02300fa00240018ab8800b001400682390012000c5894005801e09bc00682390012004c28d85470c5a0012009c2731215003e1378115054a089c2a2825f17220172006c07d001600b400680670116000c55e400d84ca0ccc0048add157a029c26482728017066c005811504de0d3428a851b0a26137c26d85470b2a02d40098015054a07fc1018345180a0edc15483310446122c164856b0aca13a42ba8141051602840968024801700240018001157208e458983f108762c22004c0090046003a004c00d0036008c0018ab100162adc11280170062255c08780ed009e002428d854708a218b4100806f04ba0b0c1d180428013043c0058009156200b4013805708e2287c5e4805500dd005e0118003156e2ac42c5837b061a13242a3825d002e008c4ab401780462ac4005802d067e043c03780570746068c50f400f800601da005c01b0016008c017400b803e005c0078023001607bc034808b05860c1c0fc806e8017056c011800f003e005c1d080750016145c213858f00de0c74136816700c60b0c244840702be0162005c017001601d200fc023002e00d43b3400f801e006e0018000801f003c011894a801f00d4011801700f624da005c3ef07d62af2004c001005a0fb403a400596d20a944904003808a001c00180050012008c5114009800e002c19d8209170d00160068023008a000c0148005001e022c0048a2e801f003c0ab81551751003e094806c800b008c0228003000a005c0798937006e162a002c0230006011408d8005005a29d40b5804d11c90016001804500460014004c05f126d00160cb8003008a046c5c34003800a000c035800e800700140018007004607bc03482c305a60c1c18f832100fe00244ba8b2302262c9a004c007001204a44ad400983f22d140898b48800b00840018007000a0024560801b00be25d2004c007151d00160018007000a003c4a78aa302760fcc5c5837b1536157c2a38032800b008400180070012256c4c38017000a2622004c0210006001c01b85630a92007c3b2802b0012001c27a803f00660c7c1ed8005169100ae003802d02e6144c5ea808111ed007e00382d30013074c2c54003804600240918003003e00ac096804e806f141c26481f3029a009a015c05b00720a0403a80fb07de057c016808712b21034457401f801e239c09d805b00de0a044a580a914f1000e0048037000603ec09d800d0246016c14080b301ce0334015804707ea055c0a8801f1341011e055837b0aa6084416a81f7008e2474271808880570fbc0af80710b15000e093800f0056000c059858b02be0334038c5070a52032407f8158806f002409180370073042401c805b0ba203f413440378012049c00780370166039c468805f11590026004806d02ae05545c740098012008c4738083006a0adc0388075049e040a041c10100590026041802300fe05b403c806f006a1d941908ac512b203e40d780088107034400780fb00ff040403f4081800e29ec4ad810f0b662b3a03fc07f020e14545bd8023005a03540aa8b9280ff065c03f8023005901fe0ab806c80ef001c03b407b808a255a02cc00706322acc21e8ab0805f001c02c402d805a01bc0038ad311fa01ec565402d959600b403f831f005e23f203fc00715a500161f8800480fb0114000406d80da000203dc09912c500d6003802300f201f403d8035156207b455b407d864204cc01b407b80fa2aca01ac06f01f6013c01a87a1056e0b5403a83ef0aed00d6003807d006a01ea03eca7b158201e43b2806f058601f407a895a80fb057c0ad807480f70304010407780022aca03ac07500ed00be113802e80ef28ac03b8abb02f201ec027800702762b440378ac706b2257a03dc179026e2b8203bca2b1576001c03c832100d22b44037817b035901d60228aba80e3044414d406f9586019e0038acd156a019c01f82e715b20fcc037406795ae019c037c43d11f1019e1f78ab480b3003453d4003800600ae004802a8007000c4e8800f0012281c2c584c9000205cc498404f800e272c460800913aa271c1fa843d13910026001800880930f8c08a826f072d002601b89c9009200dc004808b1399002601b89cf048200dc00389cb001200dc003821a809300dc4e789d31392001c01b89cb044a10dc1f989c6806f005c007402d957e0114517401b951e005c59340058002162c0b581970992) (ReplayFast.packedGroup 2 0x3000200240038af715ca259c57a811504de012405b82c30b32166c15f845109922bcc1a68079063e0cea000c0230002006c0018ab08003001401180030002255a002c0230036000c00280091571001608a800d04de0014029800b07de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19361 : (runProg 6 (evenMask 217) (s19361,get4 s19361 0) p19361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h74 h75 h85 h89 h105 h116 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s19361 := ⟨⟨⟨⟨⟨⟨Z158,Z6164,Z158,Z158⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7151,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2959,Z4860⟩,⟨⟨Z634,(R Z6580 u116 116),Z634,Z634⟩,⟨Z1977,(R Z7500 u82 82),Z1977,Z1977⟩,(R Z3153 u121 121),Z5305⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R Z6830 u68 68) u89 89),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u112 Z2280 112),(R Z7707 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3491,Z5547⟩,⟨⟨(R u32 Z1432 32),(R (R Z7003 u70 70) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2511 113),Z3765,Z5812⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z6345,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1818,(R Z7413 u98 98),Z1818,Z1818⟩,Z3005,Z5053⟩,⟨⟨Z739,Z6680,Z739,Z739⟩,⟨Z2030,(R Z7536 u82 82),Z2030,Z2030⟩,(R u55 Z3228 55),Z5389⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z6872 u68 68) u116 116),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u105 Z2340 105),(R Z7736 u98 98),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3555,Z5585⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7035 u70 70),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u113 Z2712 113),Z3821,Z5871⟩⟩,⟨⟨⟨(R Z403 u70 70),(R Z6408 u89 89),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1871,(R Z7444 u98 98),Z1871,Z1871⟩,(R Z3049 u121 121),Z5114⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6735 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R Z7588 u98 98),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3318,Z5456⟩,⟨⟨(R u32 Z1221 32),(R (R Z6940 u70 70) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2389 112),(R Z7770 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3632,Z5714⟩,⟨⟨(R u32 Z1573 32),(R Z7092 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2776,Z3866,(R Z6020 u68 68)⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6516 u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1929,Z7466,Z1929,Z1929⟩,Z3108,Z5242⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6790 u68 68),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u105 (R u75 Z2228 75) 105),Z7631,(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,Z3385,Z5503⟩,⟨⟨Z1325,(R Z6969 u70 70),Z1325,Z1325⟩,⟨(R u112 Z2474 112),Z7811,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3668,Z5759⟩,⟨⟨(R u32 Z1642 32),(R Z7125 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2840,Z4767,(R Z6096 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6306 u89 89),Z261,Z261⟩,⟨(R (R Z1786 u33 33) u51 51),Z7172,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,Z2984,Z4911⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6597,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u55 Z1993 55),(R (R Z7517 u82 82) u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,Z3158,Z5323⟩,⟨⟨Z1095,(R (R Z6836 u68 68) u89 89),Z1095,Z1095⟩,⟨Z2315,(R (R Z7718 u89 89) u116 116),Z2315,Z2315⟩,Z3498,Z5562⟩,⟨⟨(R u96 Z1452 96),(R Z7008 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2615 113),Z3773,Z5816⟩⟩,⟨⟨⟨Z346,(R (R Z6361 u82 82) u98 98),Z346,Z346⟩,⟨Z1828,Z7418,Z1828,Z1828⟩,(R Z3020 u51 51),Z5068⟩,⟨⟨(R Z749 u11 11),Z6708,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u48 Z2048 48),(R Z7543 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3260,Z5413⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),(R (R Z6890 u70 70) u89 89),(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u48 Z2350 48),(R (R Z7742 u98 98) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3561,Z5621⟩,⟨⟨(R u32 Z1523 32),(R Z7072 u98 98),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2734,Z3830,(R (R Z5954 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),(R Z6428 u116 116),(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7450 u98 98),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3060,Z5147⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6740 u68 68),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z7595 u98 98),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3328,Z5461⟩,⟨⟨(R u9 Z1257 9),(R Z6945 u70 70),(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2407 48),Z7775,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3641,Z5728⟩,⟨⟨(R u32 Z1578 32),(R Z7097 u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2784,Z3871,(R (R Z6048 u70 70) u82 82)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),(R Z6532 u89 89),(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨Z1934,(R Z7478 u116 116),Z1934,Z1934⟩,Z3115,Z5263⟩,⟨⟨Z993,(R (R (R Z6795 u68 68) u82 82) u89 89),Z993,Z993⟩,⟨(R u75 Z2235 75),(R (R (R Z7691 u89 89) u98 98) u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3399,Z5521⟩,⟨⟨Z1360,(R (R Z6984 u70 70) u89 89),Z1360,Z1360⟩,⟨(R u112 Z2478 112),(R Z7835 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3713,Z5773⟩,⟨⟨(R u96 Z1647 96),(R Z7129 u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2892 u116 116),Z4789,Z6120⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z6318,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7402 u82 82),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2992,Z4942⟩,⟨⟨Z671,Z6612,Z671,Z671⟩,⟨Z2010,(R (R Z7523 u82 82) u98 98),Z2010,Z2010⟩,Z3182,Z5337⟩,⟨⟨(R u21 Z1102 21),(R (R Z6843 u68 68) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u105 Z2327 105),(R Z7724 u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3506,Z5573⟩,⟨⟨(R u21 Z1474 21),(R Z7014 u70 70),(R u21 Z1474 21),(R u21 Z1474 21)⟩,Z2645,Z3799,Z5837⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6368 u82 82),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1838,(R (R Z7434 u89 89) u98 98),Z1838,Z1838⟩,Z3030,Z5091⟩,⟨⟨Z777,(R (R (R Z6720 u68 68) u70 70) u89 89),Z777,Z777⟩,⟨(R u112 Z2065 112),(R (R Z7578 u89 89) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5420⟩,⟨⟨(R Z1195 u85 85),(R Z6898 u70 70),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2361 48),(R Z7747 u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3595,Z5658⟩,⟨⟨(R u32 Z1533 32),Z7081,(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2754,Z3852,(R Z5970 u68 68)⟩⟩,⟨⟨⟨(R u74 Z504 74),(R (R Z6494 u89 89) u98 98),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1911,(R Z7455 u116 116),Z1911,Z1911⟩,Z3078,Z5185⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6747 u68 68),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z7602,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,Z3339,Z5473⟩,⟨⟨(R u9 Z1264 9),(R (R Z6951 u70 70) u82 82),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2429 112),Z7795,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3647,Z5743⟩,⟨⟨(R u96 Z1601 96),Z7104,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u55 Z2796 55),Z3875,(R (R Z6064 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u9 Z619 9),(R (R Z6546 u98 98) u116 116),(R u9 Z619 9),(R u9 Z619 9)⟩,⟨Z1953,Z7486,Z1953,Z1953⟩,Z3124,Z5269⟩,⟨⟨Z1009,(R (R Z6804 u68 68) u82 82),Z1009,Z1009⟩,⟨(R u48 Z2254 48),(R (R Z7696 u89 89) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3451,Z5533⟩,⟨⟨(R u32 Z1414 32),(R (R Z6990 u70 70) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2482 112),Z7852,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3741,Z5785⟩,⟨⟨(R u96 Z1652 96),(R Z7139 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u49 Z2904 49),Z4808,(R Z6130 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z308,Z6330,Z308,Z308⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z7408 u82 82),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2997 u121 121),Z5002⟩,⟨⟨(R Z697 u10 10),(R Z6656 u116 116),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z2024 u119 119),(R (R Z7530 u82 82) u98 98),(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3208,Z5374⟩,⟨⟨Z1114,(R (R Z6857 u68 68) u116 116),Z1114,Z1114⟩,⟨(R u105 Z2334 105),(R Z7731 u89 89),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3522,Z5579⟩,⟨⟨Z1485,(R (R Z7025 u70 70) u116 116),Z1485,Z1485⟩,(R (R Z2649 u50 50) u51 51),Z3816,Z5859⟩⟩,⟨⟨⟨Z357,(R Z6392 u82 82),Z357,Z357⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z7439 u89 89),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,Z3045,Z5100⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6728 u68 68) u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u105 Z2110 105),(R Z7583 u89 89),(R u105 Z2110 105),(R u105 Z2110 105)⟩,(R u112 (R u96 Z3300 96) 112),Z5430⟩,⟨⟨(R u32 Z1209 32),(R (R Z6935 u70 70) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2375 112),(R Z7762 u98 98),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3616,Z5706⟩,⟨⟨(R u96 Z1547 96),(R Z7086 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2759 u50 50) u53 53),Z3859,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R u75 Z545 75),(R Z6502 u89 89),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7460,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R Z3103 u116 116),Z5211⟩,⟨⟨Z969,(R (R Z6783 u68 68) u98 98),Z969,Z969⟩,⟨(R u105 Z2217 105),Z7610,(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3375,Z5480⟩,⟨⟨(R Z1276 u17 17),(R (R Z6961 u70 70) u98 98),(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2433 112),(R Z7806 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3658,Z5748⟩,⟨⟨(R u96 Z1605 96),(R Z7119 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3881,(R (R Z6080 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u9 Z625 9),(R Z6564 u98 98),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z7491 u82 82) u98 98),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,Z3133,Z5288⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R Z6810 u68 68),(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u48 Z2261 48),(R Z7702 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3462,Z5539⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z6995 u70 70) u98 98) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2487 112),Z3761,Z5794⟩,⟨⟨(R u96 Z1656 96),Z7144,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2947,Z4828,(R Z6148 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z6168,Z159,Z159⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7161 u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2962,Z4861⟩,⟨⟨(R u9 Z637 9),Z6584,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u55 Z1989 55),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z3154 u121 121),Z5306⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z6831 u68 68) u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2286 112),(R Z7709 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3493,Z5548⟩,⟨⟨(R u96 Z1440 96),(R Z7004 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3767,Z5813⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6346,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1820,Z7414,Z1820,Z1820⟩,Z3006,Z5058⟩,⟨⟨(R Z746 u11 11),Z6684,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u48 Z2035 48),(R Z7537 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u55 Z3229 55),Z5393⟩,⟨⟨Z1148,(R Z6882 u68 68),Z1148,Z1148⟩,⟨Z2341,(R Z7738 u98 98),Z2341,Z2341⟩,Z3557,Z5586⟩,⟨⟨(R Z1516 u85 85),(R Z7036 u70 70),(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u113 Z2713 113),Z3823,Z5872⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),(R Z6412 u98 98),(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1873,(R Z7445 u98 98),Z1873,Z1873⟩,(R Z3051 u121 121),Z5138⟩,⟨⟨Z894,(R (R Z6737 u68 68) u89 89),Z894,Z894⟩,⟨Z2136,(R Z7589 u98 98),Z2136,Z2136⟩,Z3320,Z5458⟩,⟨⟨(R u96 Z1232 96),(R Z6941 u70 70),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2403 48),Z7771,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3633,Z5715⟩,⟨⟨(R u32 Z1574 32),(R Z7093 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2781,Z3868,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R Z6524 u89 89),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1930,(R Z7474 u116 116),Z1930,Z1930⟩,Z3109,Z5248⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6791 u68 68),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u105 Z2229 105),Z7632,(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3388,Z5504⟩,⟨⟨(R Z1330 u10 10),(R Z6970 u70 70),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2475 112),Z7815,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3670,Z5764⟩,⟨⟨(R u96 Z1644 96),(R Z7126 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u55 Z2841 55),Z4774,(R Z6100 u70 70)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6308 u89 89),Z262,Z262⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z7398 u82 82),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,Z2985,Z4916⟩,⟨⟨(R Z667 u73 73),Z6599,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u55 Z1994 55),(R (R Z7520 u82 82) u89 89),(R u55 Z1994 55),(R u55 Z1994 55)⟩,Z3163,Z5329⟩,⟨⟨(R u21 Z1096 21),(R (R Z6837 u68 68) u89 89),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z2318 u41 41),(R (R Z7720 u89 89) u116 116),(R Z2318 u41 41),(R Z2318 u41 41)⟩,Z3500,Z5563⟩,⟨⟨(R u96 Z1457 96),(R (R Z7010 u70 70) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2616 113),Z3774,Z5832⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z6362 u82 82) u98 98),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1830,Z7420,Z1830,Z1830⟩,(R Z3021 u51 51),Z5069⟩,⟨⟨(R u75 Z761 75),Z6712,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u48 Z2050 48),(R Z7544 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3261 u119 119),Z5414⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R (R Z6891 u70 70) u98 98),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u48 Z2352 48),(R Z7743 u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3569,Z5648⟩,⟨⟨(R u32 Z1530 32),(R Z7076 u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2748,Z3842,(R (R Z5956 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u74 Z501 74),Z6432,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7451 u98 98),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3061,Z5148⟩,⟨⟨Z936,(R (R Z6742 u68 68) u116 116),Z936,Z936⟩,⟨(R u105 Z2165 105),(R Z7596 u98 98),(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3331,Z5464⟩,⟨⟨Z1258,(R (R Z6946 u70 70) u82 82),Z1258,Z1258⟩,⟨(R u48 Z2408 48),(R Z7786 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3642,Z5730⟩,⟨⟨(R u32 Z1580 32),Z7098,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2785,Z3872,(R Z6050 u70 70)⟩⟩,⟨⟨⟨(R Z590 u11 11),(R Z6534 u98 98),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1936,Z7480,Z1936,Z1936⟩,Z3117,Z5264⟩,⟨⟨Z999,(R (R (R Z6796 u68 68) u82 82) u98 98),Z999,Z999⟩,⟨(R u48 Z2247 48),(R (R Z7692 u89 89) u98 98),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3433,Z5526⟩,⟨⟨Z1375,(R (R (R Z6986 u70 70) u89 89) u116 116),Z1375,Z1375⟩,⟨(R u112 Z2479 112),(R Z7836 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3715,Z5779⟩,⟨⟨(R u96 Z1648 96),(R Z7134 u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2895 49),Z4802,(R Z6125 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6320,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1796,(R Z7403 u82 82),Z1796,Z1796⟩,(R Z2993 u121 121),Z4955⟩,⟨⟨Z679,Z6620,Z679,Z679⟩,⟨Z2016,(R (R (R Z7525 u82 82) u98 98) u116 116),Z2016,Z2016⟩,Z3184,Z5339⟩,⟨⟨(R u21 Z1104 21),(R (R Z6845 u68 68) u98 98),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u105 Z2328 105),(R Z7725 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3517,Z5574⟩,⟨⟨(R u21 Z1480 21),(R Z7015 u70 70),(R u21 Z1480 21),(R u21 Z1480 21)⟩,Z2646,Z3800,Z5848⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z6372 u82 82),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1839,(R Z7435 u89 89),Z1839,Z1839⟩,Z3032,Z5092⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2067 112),(R Z7579 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5423⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6899 u70 70),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2362 48),(R (R Z7754 u98 98) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3613,Z5671⟩,⟨⟨(R u32 Z1534 32),(R Z7082 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R (R Z2755 u50 50) u53 53),Z3854,(R (R Z5986 u68 68) u89 89)⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),(R (R Z6496 u89 89) u98 98),(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R Z1918 u97 97),Z7456,(R Z1918 u97 97),(R Z1918 u97 97)⟩,Z3081,Z5186⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z6779 u68 68) u82 82),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u105 (R u74 Z2172 74) 105),Z7604,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,Z3352,Z5476⟩,⟨⟨(R u9 Z1266 9),(R (R (R Z6953 u70 70) u82 82) u116 116),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2430 112),Z7796,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3649,Z5744⟩,⟨⟨(R u96 Z1602 96),Z7105,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u55 Z2797 55),Z3876,(R Z6066 u70 70)⟩⟩,⟨⟨⟨Z621,(R (R Z6548 u98 98) u116 116),Z621,Z621⟩,⟨Z1958,Z7487,Z1958,Z1958⟩,(R Z3127 u53 53),Z5272⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R Z6805 u68 68) u82 82),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u48 Z2255 48),(R Z7697 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3452,Z5534⟩,⟨⟨(R u32 Z1419 32),(R (R Z6991 u70 70) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2483 112),Z3756,Z5787⟩,⟨⟨(R u96 Z1653 96),Z7140,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u49 Z2908 49),Z4811,Z6136⟩⟩⟩,⟨⟨⟨⟨Z309,Z6332,Z309,Z309⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z7409 u82 82),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2999,Z5007⟩,⟨⟨(R Z721 u70 70),(R Z6664 u116 116),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2025,(R Z7531 u82 82),Z2025,Z2025⟩,Z3210,Z5381⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z6858 u68 68),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨Z2337,(R Z7732 u89 89),Z2337,Z2337⟩,Z3524,Z5580⟩,⟨⟨(R u21 Z1486 21),(R (R Z7026 u70 70) u116 116),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R (R Z2650 u50 50) u51 51),Z3817,Z5864⟩⟩,⟨⟨⟨Z360,(R Z6396 u82 82),Z360,Z360⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z7441 u89 89),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R Z3046 u121 121),Z5101⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6730 u68 68) u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z7585 u89 89),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,(R u112 (R u96 Z3306 96) 112),Z5432⟩,⟨⟨(R u32 Z1210 32),(R (R Z6936 u70 70) u98 98),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2376 112),(R Z7766 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3618,Z5707⟩,⟨⟨(R u96 Z1548 96),(R Z7087 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2764,Z3861,(R Z5996 u68 68)⟩⟩,⟨⟨⟨(R u75 Z548 75),(R Z6504 u89 89),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7462 u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R Z3104 u116 116),Z5217⟩,⟨⟨Z980,(R Z6784 u68 68),Z980,Z980⟩,⟨(R u105 Z2218 105),Z7611,(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3378,Z5484⟩,⟨⟨Z1307,(R Z6962 u70 70),Z1307,Z1307⟩,⟨(R u112 Z2435 112),(R Z7807 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3661,Z5749⟩,⟨⟨(R u96 Z1606 96),(R Z7120 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z4741,(R Z6084 u70 70)⟩⟩,⟨⟨⟨Z628,(R Z6568 u98 98),Z628,Z628⟩,⟨(R Z1974 u70 70),(R Z7492 u82 82),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z3145,Z5298⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z6815 u68 68),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u112 Z2269 112),(R Z7703 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3467,Z5540⟩,⟨⟨(R u32 Z1426 32),(R (R Z6998 u70 70) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z3762,Z5798⟩,⟨⟨(R u96 Z1657 96),(R Z7146 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2950,Z4839,Z6152⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R Z6294 u82 82),Z160,Z160⟩,⟨Z1765,Z7170,Z1765,Z1765⟩,(R Z2970 u50 50),Z4874⟩,⟨⟨Z648,Z6592,Z648,Z648⟩,⟨Z1990,(R (R Z7513 u82 82) u89 89),Z1990,Z1990⟩,(R Z3156 u121 121),Z5308⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R (R Z6833 u68 68) u89 89) u116 116),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2287 112),(R Z7710 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3495,Z5550⟩,⟨⟨(R u96 Z1444 96),(R Z7006 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2553 113),Z3769,Z5814⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6347,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1821,Z7415,Z1821,Z1821⟩,Z3009,Z5062⟩,⟨⟨(R Z747 u11 11),Z6688,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u48 Z2041 48),(R Z7538 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3234,Z5394⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),(R Z6886 u70 70),(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨Z2345,(R Z7739 u98 98),Z2345,Z2345⟩,Z3559,Z5597⟩,⟨⟨(R u32 Z1520 32),Z7069,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u113 Z2724 113),Z3824,(R Z5879 u70 70)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z6416,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7447 u98 98) u116 116),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z3052,Z5143⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z6738 u68 68) u98 98),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z2150,(R Z7592 u98 98),Z2150,Z2150⟩,Z3322,Z5459⟩,⟨⟨(R u96 Z1242 96),(R Z6943 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2405 48),Z7773,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3635,Z5716⟩,⟨⟨(R u32 Z1575 32),(R Z7094 u82 82),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2782,Z3869,(R Z6042 u70 70)⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6528 u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1931,(R Z7476 u116 116),Z1931,Z1931⟩,Z3111,Z5253⟩,⟨⟨Z989,(R Z6792 u68 68),Z989,Z989⟩,⟨(R u105 (R u75 Z2230 75) 105),(R (R Z7688 u89 89) u98 98),(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,Z3394,Z5505⟩,⟨⟨(R u74 Z1352 74),(R (R (R Z6982 u70 70) u89 89) u98 98),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2476 112),Z7816,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3708,Z5765⟩,⟨⟨(R u96 Z1645 96),(R Z7127 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u55 Z2843 55),Z4779,Z6110⟩⟩⟩,⟨⟨⟨⟨Z263,Z6314,Z263,Z263⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z7400 u82 82) u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2986,Z4927⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6600,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u55 Z1996 55),(R (R Z7521 u82 82) u89 89),(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z3176,Z5330⟩,⟨⟨(R u21 Z1099 21),(R (R Z6838 u68 68) u89 89),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2319,(R (R Z7721 u89 89) u116 116),Z2319,Z2319⟩,Z3501,Z5564⟩,⟨⟨(R u96 Z1458 96),(R Z7011 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2617 113),Z3793,Z5833⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6363 u82 82) u98 98),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1832,Z7421,Z1832,Z1832⟩,(R Z3023 u51 51),Z5072⟩,⟨⟨(R u75 Z763 75),(R (R Z6713 u68 68) u70 70),(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u112 Z2058 112),(R Z7545 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3262 u119 119),Z5416⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),(R Z6892 u70 70),(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u48 Z2359 48),(R Z7745 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3589,Z5649⟩,⟨⟨(R u32 Z1531 32),Z7077,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2749,Z3847,(R Z5957 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z6444,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨Z1899,(R Z7452 u98 98),Z1899,Z1899⟩,Z3075,Z5183⟩,⟨⟨Z941,(R Z6745 u68 68),Z941,Z941⟩,⟨(R u105 (R u74 Z2166 74) 105),Z7597,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,Z3333,Z5469⟩,⟨⟨(R u9 Z1260 9),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2409 48),Z7790,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3644,Z5731⟩,⟨⟨(R u32 Z1582 32),Z7099,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2786,Z3873,(R (R Z6058 u70 70) u89 89)⟩⟩,⟨⟨⟨(R Z591 u10 10),(R Z6536 u98 98),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1941,Z7481,Z1941,Z1941⟩,Z3118,Z5266⟩,⟨⟨Z1002,(R (R Z6797 u68 68) u82 82),Z1002,Z1002⟩,⟨(R u48 Z2248 48),(R (R Z7694 u89 89) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3434,Z5528⟩,⟨⟨(R u75 Z1406 75),(R (R Z6987 u70 70) u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2480 112),(R Z7842 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3716,Z5783⟩,⟨⟨(R u96 Z1650 96),(R Z7136 u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u49 Z2898 49),Z4803,(R Z6127 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6326 u116 116),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1797,(R (R Z7405 u82 82) u116 116),Z1797,Z1797⟩,(R Z2995 u121 121),Z4969⟩,⟨⟨(R Z692 u10 10),Z6624,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z2018,(R (R Z7528 u82 82) u98 98),Z2018,Z2018⟩,Z3189,Z5368⟩,⟨⟨(R u21 Z1105 21),(R (R Z6846 u68 68) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u105 Z2332 105),(R Z7726 u89 89),(R u105 Z2332 105),(R u105 Z2332 105)⟩,Z3519,Z5576⟩,⟨⟨(R u21 Z1483 21),(R (R Z7022 u70 70) u116 116),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2647,Z3810,Z5849⟩⟩,⟨⟨⟨Z353,(R (R Z6380 u82 82) u116 116),Z353,Z353⟩,⟨Z1840,(R Z7436 u89 89),Z1840,Z1840⟩,Z3033,Z5093⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6722 u68 68) u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2070 112),(R Z7580 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5427⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R (R Z6932 u70 70) u82 82),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u48 Z2363 48),(R (R Z7757 u98 98) u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3614,Z5679⟩,⟨⟨(R u32 Z1535 32),(R (R Z7084 u82 82) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2756 u50 50) u53 53),Z3855,(R (R Z5990 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),(R Z6498 u89 89),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7458,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3094,Z5189⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z6780 u68 68),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2189,(R Z7606 u116 116),Z2189,Z2189⟩,Z3359,Z5477⟩,⟨⟨(R u9 Z1270 9),(R (R Z6958 u70 70) u82 82),(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2431 112),(R Z7803 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3651,Z5745⟩,⟨⟨(R u96 Z1603 96),Z7106,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u55 Z2807 55),Z3878,(R Z6068 u70 70)⟩⟩,⟨⟨⟨Z622,(R Z6552 u98 98),Z622,Z622⟩,⟨(R Z1971 u98 98),Z7488,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R Z3130 u53 53),Z5280⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z6807 u68 68) u89 89),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u48 Z2259 48),(R (R Z7699 u89 89) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3456,Z5537⟩,⟨⟨(R u32 Z1420 32),(R (R Z6992 u70 70) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2484 112),Z3758,Z5788⟩,⟨⟨(R u96 Z1654 96),Z7142,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u49 Z2911 49),Z4812,Z6140⟩⟩⟩,⟨⟨⟨⟨Z310,Z6338,Z310,Z310⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z7410 u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z3000,Z5016⟩,⟨⟨Z724,(R Z6668 u116 116),Z724,Z724⟩,⟨(R Z2027 u119 119),(R (R Z7533 u82 82) u116 116),(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z3211,Z5386⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6860 u68 68),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u105 Z2338 105),(R Z7733 u98 98),(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3525,Z5581⟩,⟨⟨Z1489,(R Z7030 u70 70),Z1489,Z1489⟩,(R (R Z2651 u50 50) u51 51),Z3818,Z5869⟩⟩,⟨⟨⟨Z378,(R Z6398 u82 82),Z378,Z378⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z7442 u89 89),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,(R Z3047 u121 121),Z5105⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6733 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z7586 u89 89),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,(R u112 (R u96 Z3309 96) 112),Z5454⟩,⟨⟨(R u32 Z1215 32),(R Z6937 u70 70),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2377 112),(R Z7767 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3619,Z5708⟩,⟨⟨(R u96 Z1556 96),(R (R Z7089 u82 82) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2774,Z3862,(R (R Z6006 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u75 Z557 75),(R (R Z6510 u89 89) u116 116),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1924,Z7463,Z1924,Z1924⟩,Z3105,Z5225⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6785 u68 68),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u105 (R u75 Z2219 75) 105),Z7625,(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,Z3380,Z5486⟩,⟨⟨Z1312,(R Z6966 u70 70),Z1312,Z1312⟩,⟨(R u48 Z2471 48),Z7809,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3663,Z5751⟩,⟨⟨(R u96 Z1608 96),(R (R Z7122 u89 89) u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u55 (R Z2811 u53 53) 55),Z4753,(R Z6092 u70 70)⟩⟩,⟨⟨⟨(R u9 Z630 9),Z6572,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R Z1975 u70 70) u98 98),(R Z7493 u82 82),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z3147,Z5303⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z6817 u68 68),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R u112 Z2274 112),(R Z7704 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3488,Z5541⟩,⟨⟨(R u32 Z1430 32),(R (R Z7000 u70 70) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2506 113),Z3763,Z5805⟩,⟨⟨(R u96 Z1658 96),Z7149,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2952,Z4854,Z6160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6300,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1770,Z7171,Z1770,Z1770⟩,(R Z2971 u50 50),Z4900⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6596,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u55 Z1991 55),(R (R Z7514 u82 82) u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R Z3157 u121 121),Z5309⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z6834 u68 68) u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z2295,(R Z7711 u89 89),Z2295,Z2295⟩,Z3496,Z5557⟩,⟨⟨(R u96 Z1445 96),(R Z7007 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R (R Z2574 u82 82) u98 98) u116 116),Z3771,Z5815⟩⟩,⟨⟨⟨Z336,Z6348,Z336,Z336⟩,⟨Z1822,(R Z7417 u116 116),Z1822,Z1822⟩,Z3018,Z5063⟩,⟨⟨Z748,Z6704,Z748,Z748⟩,⟨(R u48 Z2047 48),(R (R Z7540 u82 82) u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3249,Z5405⟩,⟨⟨(R u21 Z1160 21),(R (R Z6887 u70 70) u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2349 48),(R Z7740 u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3560,Z5603⟩,⟨⟨(R u32 Z1522 32),(R Z7071 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2731 u85 85) u119 119),Z3825,Z5922⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z6420,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z7448 u98 98),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3054,Z5146⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6739 u68 68),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2153,(R Z7594 u98 98),Z2153,Z2153⟩,Z3326,Z5460⟩,⟨⟨Z1255,(R Z6944 u70 70),Z1255,Z1255⟩,⟨(R u48 Z2406 48),Z7774,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3639,Z5727⟩,⟨⟨(R u32 Z1576 32),(R Z7096 u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2783,Z3870,(R (R Z6046 u70 70) u82 82)⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6530 u89 89),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1932,(R Z7477 u116 116),Z1932,Z1932⟩,Z3112,Z5258⟩,⟨⟨Z992,(R (R Z6793 u68 68) u82 82),Z992,Z992⟩,⟨(R u105 (R u75 Z2231 75) 105),(R (R Z7689 u89 89) u98 98),(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,Z3397,Z5508⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z6983 u70 70) u89 89),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2477 112),Z7817,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3710,Z5767⟩,⟨⟨(R u96 Z1646 96),(R Z7128 u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2891 u116 116) u119 119),Z4780,(R Z6116 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z267,Z6316,Z267,Z267⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7401 u82 82) u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2988,Z4932⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6608 u116 116),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z2007,(R (R Z7522 u82 82) u98 98),Z2007,Z2007⟩,Z3181,Z5336⟩,⟨⟨(R u21 Z1101 21),(R (R Z6839 u68 68) u98 98),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u105 Z2326 105),(R (R Z7722 u89 89) u116 116),(R u105 Z2326 105),(R u105 Z2326 105)⟩,Z3505,Z5565⟩,⟨⟨Z1466,(R Z7013 u70 70),Z1466,Z1466⟩,(R (R Z2626 u116 116) u119 119),Z3794,Z5836⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z6364 u82 82) u98 98),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1834,Z7422,Z1834,Z1834⟩,(R Z3025 u51 51),Z5078⟩,⟨⟨Z774,(R (R Z6718 u68 68) u70 70),Z774,Z774⟩,⟨(R u112 Z2061 112),(R Z7566 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3264,Z5417⟩,⟨⟨(R u55 Z1167 55),(R Z6893 u70 70),(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2360 48),(R Z7746 u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3591,Z5652⟩,⟨⟨(R u32 Z1532 32),Z7079,(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2750,Z3848,(R Z5959 u68 68)⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z6448,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨Z1900,Z7453,Z1900,Z1900⟩,Z3077,Z5184⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R Z6746 u68 68),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u105 Z2168 105),(R Z7599 u116 116),(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3337,Z5472⟩,⟨⟨Z1261,(R (R Z6950 u70 70) u82 82),Z1261,Z1261⟩,⟨(R u48 Z2411 48),Z7794,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3645,Z5733⟩,⟨⟨(R u96 Z1599 96),(R Z7101 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u55 Z2795 55),Z3874,(R (R Z6062 u70 70) u98 98)⟩⟩,⟨⟨⟨Z618,(R Z6540 u98 98),Z618,Z618⟩,⟨Z1943,Z7482,Z1943,Z1943⟩,Z3121,Z5267⟩,⟨⟨Z1005,(R (R Z6798 u68 68) u82 82),Z1005,Z1005⟩,⟨(R u48 Z2253 48),(R (R Z7695 u89 89) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3437,Z5529⟩,⟨⟨(R Z1408 u89 89),(R (R Z6989 u70 70) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2481 112),Z7848,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3733,Z5784⟩,⟨⟨(R u96 Z1651 96),Z7137,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u49 Z2902 49),Z4804,(R Z6128 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z300,(R Z6328 u116 116),Z300,Z300⟩,⟨Z1799,(R Z7406 u82 82),Z1799,Z1799⟩,(R Z2996 u121 121),Z4992⟩,⟨⟨(R Z694 u10 10),Z6628,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2021,(R (R Z7529 u82 82) u98 98),Z2021,Z2021⟩,Z3207,Z5372⟩,⟨⟨Z1113,(R Z6848 u68 68),Z1113,Z1113⟩,⟨(R u105 Z2333 105),(R Z7730 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3521,Z5577⟩,⟨⟨(R u21 Z1484 21),(R (R Z7024 u70 70) u116 116),(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2648,Z3813,Z5858⟩⟩,⟨⟨⟨Z354,(R Z6384 u82 82),Z354,Z354⟩,⟨Z1843,(R (R Z7438 u89 89) u116 116),Z1843,Z1843⟩,Z3035,Z5097⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6723 u68 68) u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2079,(R (R Z7582 u89 89) u116 116),Z2079,Z2079⟩,(R u48 (R u32 Z3284 32) 48),Z5429⟩,⟨⟨(R u32 Z1206 32),(R Z6933 u70 70),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2364 48),(R Z7761 u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3615,Z5704⟩,⟨⟨(R u96 Z1546 96),(R (R Z7085 u82 82) u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2757 u50 50) u53 53),Z3856,(R (R Z5992 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u75 Z544 75),(R Z6500 u89 89),(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7459,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R Z3099 u116 116),Z5198⟩,⟨⟨Z967,(R (R Z6782 u68 68) u89 89),Z967,Z967⟩,⟨(R (R Z2211 u11 11) u41 41),Z7609,(R (R Z2211 u11 11) u41 41),(R (R Z2211 u11 11) u41 41)⟩,Z3372,Z5479⟩,⟨⟨(R u9 Z1273 9),(R (R Z6960 u70 70) u89 89),(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2432 112),(R Z7805 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3656,Z5746⟩,⟨⟨(R u96 Z1604 96),(R (R Z7118 u89 89) u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3880,(R (R Z6078 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u9 Z624 9),(R Z6560 u98 98),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z7490 u82 82) u89 89),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R Z3131 u53 53),Z5281⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R Z6809 u68 68),(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R u48 Z2260 48),(R Z7700 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3458,Z5538⟩,⟨⟨(R u32 Z1424 32),(R (R Z6993 u70 70) u98 98),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2485 112),Z3759,Z5792⟩,⟨⟨(R u96 Z1655 96),Z7143,(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2946,Z4816,(R Z6146 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z320,Z6344,Z320,Z320⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7412 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z3002,Z5020⟩,⟨⟨Z738,(R Z6672 u116 116),Z738,Z738⟩,⟨(R Z2028 u119 119),(R Z7534 u82 82),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u55 Z3222 55),Z5388⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6862 u68 68),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u105 Z2339 105),(R (R Z7735 u98 98) u116 116),(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3553,Z5582⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z7034 u70 70),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2652 u50 50) u51 51),Z3820,Z5870⟩⟩,⟨⟨⟨Z379,(R Z6400 u82 82),Z379,Z379⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z7443 u89 89),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,(R Z3048 u121 121),Z5111⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6734 u68 68) u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R Z7587 u89 89),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,(R u112 (R u96 Z3310 96) 112),Z5455⟩,⟨⟨(R u32 Z1218 32),(R Z6938 u70 70),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2385 112),(R Z7768 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3620,Z5713⟩,⟨⟨(R u96 Z1558 96),(R Z7090 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2775,Z3863,(R (R Z6008 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z6512 u89 89) u116 116),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1927,Z7465,Z1927,Z1927⟩,Z3106,Z5231⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6787 u68 68) u116 116),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u105 Z2226 105),Z7630,(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3384,Z5487⟩,⟨⟨Z1316,(R Z6968 u70 70),Z1316,Z1316⟩,⟨(R u112 Z2473 112),Z7810,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3665,Z5757⟩,⟨⟨(R u32 Z1628 32),(R Z7123 u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z4758,(R Z6094 u70 70)⟩⟩,⟨⟨⟨(R u9 Z631 9),(R Z6578 u116 116),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R Z1976 u70 70) u98 98),(R Z7499 u82 82),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R Z3152 u121 121),Z5304⟩,⟨⟨(R u21 Z1044 21),(R (R (R Z6829 u68 68) u89 89) u98 98),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2279 112),(R (R Z7706 u89 89) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3489,Z5543⟩,⟨⟨(R u32 Z1431 32),(R Z7001 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u113 Z2507 113),Z3764,Z5811⟩,⟨⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7150,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2958,Z4859,Z6162⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19361 ok19361)
