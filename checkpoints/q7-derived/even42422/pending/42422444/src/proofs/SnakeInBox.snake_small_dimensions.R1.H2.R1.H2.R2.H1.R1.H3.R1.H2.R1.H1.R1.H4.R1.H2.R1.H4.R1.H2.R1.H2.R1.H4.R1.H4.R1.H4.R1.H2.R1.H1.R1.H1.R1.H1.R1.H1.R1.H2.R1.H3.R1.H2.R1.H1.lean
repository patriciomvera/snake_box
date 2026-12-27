import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s36421 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 3473693) (lf 127555294609434) (lf 1204359)) (node (lf 11068532865974057410572) (lf 9371702677753190219800) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 128107132035209) (lf 7822347324439237607470) (lf 128107132035209) (lf 128107132035209)) (node (lf 106390194915959185433296928) (lf 141303083761772) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 87420906365063) (lf 3342663) (lf 130855037943876) (lf 87420906365063)) (node (lf 102266796662930) (lf 8043555121041219354652) (lf 102266796662930) (lf 102266796662930)) (node (lf 6375989263) (lf 8855401035659521736776) (lf 6375989263) (lf 6375989263)) (node (lf 62129856700463) (lf 6124958620587021942796) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825541145) (lf 7379454321087469649950) (lf 3825541145) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 141296639574028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17114783927) (lf 7453232281387094294542) (lf 17114783927) (lf 17114783927))) (node (node (lf 999903581619609742) (lf 7895963147455695224848) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819292319) (lf 9372080983420424912926) (lf 12819292319) (lf 12819292319)) (node (lf 67626072629275) (lf 1157516374705487908) (lf 67626072629275) (lf 67626072629275)) (node (lf 115457138711701987074490430) (lf 1098989367538040852) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1188989886728896521) (lf 3227943) (lf 7453232293481722200100) (lf 1188989886728896521)) (node (lf 61026049777679) (lf 8043618169236979400728) (lf 61026049777679) (lf 61026049777679)) (node (lf 7181393995) (lf 9372062977818008420398) (lf 7181393995) (lf 7181393995)) (node (lf 2900074) (lf 6124958618387998687240) (lf 2900074) (lf 2900074))) (node (node (lf 26939175854089) (lf 3227987) (lf 137453047332946) (lf 26939175854089)) (node (lf 134702591025317) (lf 7896026204447548293148) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978770998050958) (lf 9371909873022863589454) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040714415) (lf 1044917586317459468) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576584) (lf 3375485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 67624193450011) (lf 9297942726354516951070) (lf 67624193450011) (lf 67624193450011)) (node (lf 5839151127) (lf 1157516373229092878) (lf 5839151127) (lf 5839151127)) (node (lf 9445854496202495295672) (lf 1044946173754425358) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413531813) (lf 7600959357463881646096) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 7600959370658021179432) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1157532867514368038) (lf 6241869901) (lf 6241869901)) (node (lf 2105599) (lf 1044925283570057238) (lf 2105599) (lf 2105599)))) (node (node (node (lf 221197) (lf 3195187) (lf 9002920925262728740900) (lf 221197)) (node (lf 3288719405) (lf 8855401009271242670104) (lf 3288719405) (lf 3288719405)) (node (lf 114912724082885) (lf 9298086854736732602422) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 801715503818293256) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7674638256168252833928) (lf 3539291) (lf 1044942877635412018) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 7896107269240841109532) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 9372026973210245202010) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 135249326424076) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 33537051025421) (lf 6198790635077291409424) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107771) (lf 9150422816960100646942) (lf 8389107771) (lf 8389107771)) (node (lf 1108007568553951382) (lf 2105364) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139654890217658) (lf 213012) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1384489) (lf 9372026932528314974224) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9298122875837170237480) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 13557309514) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 135249997512726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112710479126669) (lf 3440961) (lf 1044946175365038118) (lf 112710479126669)) (node (lf 16174686381) (lf 8855148809891132719132) (lf 16174686381) (lf 16174686381)) (node (lf 8707854109071898132676) (lf 9298086856935755857978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722466349) (lf 129751499767816) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 3244397) (lf 9224444023316650246252) (lf 47830836387863)) (node (lf 105015642742935) (lf 8855392004271011168284) (lf 105015642742935) (lf 105015642742935)) (node (lf 119861130461395) (lf 747686057956655112) (lf 119861130461395) (lf 119861130461395)) (node (lf 2023543) (lf 6567716508253387145230) (lf 2023543) (lf 2023543))) (node (node (lf 52228882915351) (lf 8043483056850111528976) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564735) (lf 7896161313535881281566) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1157554856673509398) (lf 14564368585) (lf 14564368585)) (node (lf 139105067245805) (lf 13153894420) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121808009) (lf 6420178589958019465240) (lf 97318121808009) (lf 97318121808009)) (node (lf 179226167328840) (lf 9371756733043346669614) (lf 179226167328840) (lf 179226167328840)) (node (lf 14967038159) (lf 16509747233) (lf 14967038159) (lf 14967038159)) (node (lf 3277077) (lf 127554489204762) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 11208302727) (lf 3408159) (lf 1125997771565187098) (lf 11208302727)) (node (lf 130304007577741) (lf 7822203197156533583896) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 9371873826633658515502) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2105567) (lf 1157559260491448428) (lf 2105567) (lf 2105567))) (node (node (lf 113810124972175) (lf 3490121) (lf 115462277578826) (lf 113810124972175)) (node (lf 64324987412517) (lf 7600842270470639566876) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405666967755) (lf 9372081006510169096264) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438094895) (lf 9076437672385918910476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7896026205551489900690) (lf 3408249) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639145) (lf 8043537107742221467678) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206611) (lf 747686058225090572) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039929) (lf 97866064740366) (lf 2039929) (lf 2039929))) (node (node (lf 270365) (lf 9371720687753653223440) (lf 270365) (lf 270365)) (node (lf 17114325151) (lf 7600842277067709333544) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139091) (lf 17248321572) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578824415) (lf 134155988795412) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 110510650499207) (lf 3408169) (lf 97867541135396) (lf 110510650499207)) (node (lf 97318524477583) (lf 8855337958876459368472) (lf 97318524477583) (lf 97318524477583)) (node (lf 119860593524939) (lf 9371765743541136310324) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023663) (lf 675614712372822024) (lf 2023663) (lf 2023663))) (node (node (lf 82208726765350394861289480) (lf 3375445) (lf 16510681206) (lf 82208726765350394861289480)) (node (lf 1098981675520925874) (lf 9371765730346996776988) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7583965263) (lf 9372026966613175435342) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323242032) (lf 6567779557548658819084) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 50029859676187) (lf 3473789) (lf 50029859676187) (lf 50029859676187)) (node (lf 11585104751533025091610) (lf 6863008537417445982238) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 7986667543) (lf 17248141326) (lf 7986667543) (lf 7986667543)) (node (lf 69827377979451) (lf 1108013061212389390) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12081004709) (lf 8855337954478412857360) (lf 12081004709) (lf 12081004709)) (node (lf 1564833) (lf 9298059825442386935848) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 1157555957258895398) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 7748380190965030502422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 614427) (lf 3391797) (lf 111061815083046) (lf 614427)) (node (lf 3288703017) (lf 9298239960631389061144) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871749) (lf 9298113876334496874550) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255283307) (lf 90169080578056) (lf 8255283307) (lf 8255283307))) (node (node (lf 115460667523219) (lf 3440993) (lf 9224281861844227407922) (lf 115460667523219)) (node (lf 93694038668630720082395158) (lf 7822338307344378200092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 9372081032898448162936) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 1044946173620207628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85835946946058649289785356) (lf 7600743184681767469072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8389107757) (lf 7822320294045380313118) (lf 8389107757) (lf 8389107757)) (node (lf 8120901719) (lf 17248878612) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 15569469460) (lf 2072701) (lf 2072701))) (node (node (lf 26940786663433) (lf 6420169582758764707864) (lf 26940786663433) (lf 26940786663433)) (node (lf 1459212463857270853) (lf 9372080988917983051816) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 17248698450) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 9002812831175090257942) (lf 3326217) (lf 3326217)))) (node (node (node (lf 112160656195725) (lf 3547567) (lf 111062620389426) (lf 112160656195725)) (node (lf 1466419) (lf 6420223628153316507676) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 137448081276936) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1252047977422454807) (lf 3375473) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1157540562082611208) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 9529671694) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696838159) (lf 6198817656675055681552) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341883) (lf 9371900839435329765406) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 1107974029086474262) (lf 14564270233) (lf 14564270233)) (node (lf 139105067180221) (lf 15838576660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128104447385737) (lf 7822131139562495524888) (lf 128104447385737) (lf 128104447385737)) (node (lf 1646665) (lf 8855256906177794457646) (lf 1646665) (lf 1646665)) (node (lf 14966972575) (lf 17249026170) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 13153894426) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 747680011046158471) (lf 3522847) (lf 1107996566926999578) (lf 747680011046158471)) (node (lf 130304812884109) (lf 7379517368183718068248) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 9371900848231422787630) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 1157560360539963508) (lf 2105565) (lf 2105565))) (node (node (lf 927828394321764486) (lf 3293515) (lf 134153975529546) (lf 927828394321764486)) (node (lf 64324987297813) (lf 8855220867485170778140) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609439694991) (lf 9372062994310682837068) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114734831) (lf 801717702841499660) (lf 17114734831) (lf 17114734831))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 990910679573217476) (lf 1157540562351046668) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905775554793) (lf 15570419726) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319069) (lf 9297942718657935556624) (lf 1319069) (lf 1319069)) (node (lf 516145) (lf 7379517376979811090472) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 1157559255659610148) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 10066542614) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261177481) (lf 3522857) (lf 15570599972) (lf 110512261177481)) (node (lf 131404458745999) (lf 7896134288639582126104) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 16712081641) (lf 127552475791368) (lf 16712081641) (lf 16712081641))) (node (node (lf 82209907429036952849055752) (lf 3490133) (lf 135255768875116) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 7896044218846057807900) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 9298122900026426048596) (lf 5436448785) (lf 5436448785)) (node (lf 132507192107241) (lf 97865930522636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959676955) (lf 3383707) (lf 3959676955) (lf 3959676955)) (node (lf 1126004373065261234) (lf 8043600158137004769310) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068499) (lf 1071945231530573838) (lf 135804653068499) (lf 135804653068499)) (node (lf 13946306041455445884986) (lf 738672804676943892) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 161631833489447) (lf 9298086833846011674640) (lf 161631833489447) (lf 161631833489447)) (node (lf 1548449) (lf 8855364989270316662824) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 1157562554328760358) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 97866601611286) (lf 3318163) (lf 3318163)))) (node (node (node (lf 3020136461) (lf 3424567) (lf 130853024677926) (lf 3020136461)) (node (lf 7583703081) (lf 6420178592157042720796) (lf 7583703081) (lf 7583703081)) (node (lf 130305886871693) (lf 9298239977124063477814) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255266891) (lf 1044926382142177288) (lf 8255266891) (lf 8255266891))) (node (node (lf 46732801187861) (lf 3539297) (lf 1071984268219891786) (lf 46732801187861)) (node (lf 101717107957911) (lf 7822347314543632957468) (lf 101717107957911) (lf 101717107957911)) (node (lf 1522266157846528083) (lf 141303082745889) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 738668406630416398) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 103364831715468) (lf 9297843639466133225488) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685107357) (lf 9298059819944828796958) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 747686058896179222) (lf 5973385241) (lf 5973385241)) (node (lf 68727329366109) (lf 909817289648668692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10920724719606218129416) (lf 7600761203478323494936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 117111747322053) (lf 8043618180232095678508) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 15838576673) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 1108013061749260310) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1171471) (lf 3260741) (lf 130853829984306) (lf 1171471)) (node (lf 168229171789875) (lf 7600815248872875294748) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465167) (lf 9372026955618059157562) (lf 5436465167) (lf 5436465167)) (node (lf 138554573168844) (lf 1044942874816839688) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 9150566931048665137180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995624981) (lf 1157554855733985288) (lf 51132995624981) (lf 51132995624981)) (node (lf 1684415537855774774) (lf 127552878493710) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 86441664234464075638292494) (lf 7822131135164449013776) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 4228243487) (lf 9371909846634584522782) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 1318938) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445872513899808129212) (lf 16778215444) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8560118005452542083208) (lf 9297870665461944008728) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436416009) (lf 8043618181331607306286) (lf 5436416009) (lf 5436416009)) (node (lf 778273) (lf 1157560356110778418) (lf 778273) (lf 778273)) (node (lf 3375385) (lf 15838576666) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 40134926016521) (lf 3309861) (lf 130857453862938) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 8855256894083166552088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107537483) (lf 9371909855430677545006) (lf 6107537483) (lf 6107537483)) (node (lf 1777825) (lf 76974940848136) (lf 1777825) (lf 1777825))) (node (node (lf 1187857) (lf 3359055) (lf 129756465823826) (lf 1187857)) (node (lf 134702591025331) (lf 9371756723147742019612) (lf 134702591025331) (lf 134702591025331)) (node (lf 999913480378728590) (lf 9298113889528636407886) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 140203907735727) (lf 82472767504396) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 7379481342685233922078) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716100) (lf 1157562552583929868) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641107641) (lf 135249460641806) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1315079681447624741) (lf 7896026197850478526480) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 466993) (lf 9297978760649094119464) (lf 466993) (lf 466993)) (node (lf 1126021967399051466) (lf 11140382753) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056895) (lf 945838390623027222) (lf 1056895) (lf 1056895)))) (node (node (node (lf 900812294115631238) (lf 3359023) (lf 135250937036836) (lf 900812294115631238)) (node (lf 1071961176731410574) (lf 7896161310237346398232) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 59928551661581) (lf 9371846809433940754486) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016041) (lf 1044917586049024008) (lf 16712016041) (lf 16712016041))) (node (node (lf 97316511015049) (lf 3490135) (lf 137454926381166) (lf 97316511015049)) (node (lf 65424767508503) (lf 9297996768450533867548) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027448525) (lf 9372081013107238862932) (lf 14027448525) (lf 14027448525)) (node (lf 132507057856689) (lf 15570403340) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (node (lf 137451705688242) (lf 7600896314765679738910) (lf 137451705688242) (lf 137451705688242)) (node (lf 999917878962176150) (lf 17247191060) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204713140411) (lf 127553415331860) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 100616656707719) (lf 9371900831738748370960) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105529) (lf 8855392010868080934952) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 13153894433) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 15570485270) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217707533) (lf 3440955) (lf 7231925408891845099558) (lf 42334217707533)) (node (lf 11879702673) (lf 7600770212876601507868) (lf 11879702673) (lf 11879702673)) (node (lf 130306960629957) (lf 8043681238323460374586) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478765) (lf 107761266884616) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1243039680132481045) (lf 3260771) (lf 9224444004624952574026) (lf 1243039680132481045)) (node (lf 105015642841239) (lf 9298086840443081441308) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 1157503178686709768) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105268) (lf 1071934784021889038) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 990895282853224588) (lf 6862891436130552741904) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091061) (lf 7822347315643144585246) (lf 16980091061) (lf 16980091061)) (node (lf 14564384981) (lf 17248206870) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792889672658419772) (lf 945847186716147732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 128104447402149) (lf 8855139800492854706200) (lf 128104447402149) (lf 128104447402149)) (node (lf 14228717765) (lf 9298122878036193493036) (lf 14228717765) (lf 14228717765)) (node (lf 14967070935) (lf 15973228654) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 11140382746) (lf 3522833) (lf 3522833)))) (node (node (node (lf 3154370575) (lf 3211591) (lf 111063828348996) (lf 3154370575)) (node (lf 102816485367955) (lf 9297915703657241051164) (lf 102816485367955) (lf 102816485367955)) (node (lf 61029271330891) (lf 9298086864632337252424) (lf 61029271330891) (lf 61029271330891)) (node (lf 1135039063399170220) (lf 9224281838754483224584) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 118207768879239) (lf 3277173) (lf 118207768879239) (lf 118207768879239)) (node (lf 8120639543) (lf 9372026939125384740892) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045637) (lf 1157559253780561928) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 6125057700878335901710) (lf 16712130775) (lf 16712130775))) (node (node (lf 122606218043535) (lf 6420223621556246741008) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 9371927861033094037534) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 17248878618) (lf 67626341195803) (lf 67626341195803)) (node (lf 69826975227999) (lf 127556502716436) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 33538124849165) (lf 7600815246673852039192) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455598217) (lf 7822320302841473335342) (lf 114912455598217) (lf 114912455598217)) (node (lf 729169) (lf 1157559257807093828) (lf 729169) (lf 729169)) (node (lf 3490073) (lf 16778215450) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1196166) (lf 3490077) (lf 1071954575231434778) (lf 1196166)) (node (lf 90673421238059478307602444) (lf 7895981166252251250712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 7896134300734210031662) (lf 128107668906121) (lf 128107668906121)) (node (lf 1827037) (lf 141303217979502) (lf 1827037) (lf 1827037))) (node (node (lf 96216999387271) (lf 3408201) (lf 134153572876356) (lf 96216999387271)) (node (lf 1482805) (lf 6715398554930970476572) (lf 1482805) (lf 1482805)) (node (lf 7449731087) (lf 9298122893429356281928) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324303) (lf 78074720927756) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118209782145159) (lf 3277175) (lf 118209782145159) (lf 118209782145159)) (node (lf 8120639529) (lf 7600815249972386922526) (lf 8120639529) (lf 8120639529)) (node (lf 119311307530437) (lf 725162012774154252) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310192311) (lf 1044926382544830478) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140627843072142) (lf 8855193839290336739344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 6715398561528040243240) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357961242) (lf 11006148641) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578889967) (lf 1107996566926999572) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1188989886728962057) (lf 3260711) (lf 7748380198661611896868) (lf 1188989886728962057)) (node (lf 61027123585039) (lf 7600959361861928157208) (lf 61027123585039) (lf 61027123585039)) (node (lf 12175328519692063703115) (lf 9372080992216517935150) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1958121) (lf 78074452492296) (lf 1958121) (lf 1958121))) (node (node (lf 44531361898505) (lf 3277139) (lf 15839592556) (lf 44531361898505)) (node (lf 134702859460773) (lf 8043600157037493141532) (lf 134702859460773) (lf 134702859460773)) (node (lf 1712209) (lf 9298140911126400680014) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 9395453964) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878685320454280) (lf 3391869) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 67623924949019) (lf 9371729702649489375262) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426781003799) (lf 9529729038) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 9076707889463073259534) (lf 2056315) (lf 2056315))) (node (node (lf 98967590600869) (lf 7822320286348798918672) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 7822320299542938452008) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 127554489204769) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 9076536757075279380502) (lf 2105597) (lf 2105597)))) (node (node (node (lf 614413) (lf 3277107) (lf 1044950573277397028) (lf 614413)) (node (lf 3288719401) (lf 9298122867041077215256) (lf 3288719401) (lf 3288719401)) (node (lf 130306155323595) (lf 9371873831031705026614) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 882780298318921736) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 12013723795) (lf 3318163) (lf 9076680887656518287410) (lf 12013723795)) (node (lf 34638307581975) (lf 8043681221830785957916) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948557) (lf 9372081016405773746266) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 137448349712396) (lf 2007157) (lf 2007157))) (node (node (lf 51129237069837) (lf 6420151563962208682000) (lf 51129237069837) (lf 51129237069837)) (node (lf 4094074909) (lf 9297996769550045495326) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 141300398063636) (lf 1777753) (lf 1777753)) (node (lf 1144052860663316666) (lf 97859890528276) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 26940786663461) (lf 9372062961325334003728) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 9371909852132142661672) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 17248632906) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 137449020801046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 8781713119864653971494) (lf 112711552868493)) (node (lf 11879653521) (lf 9150296715071022415900) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 9371873833230728282170) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792233005) (lf 130851011411976) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 3211631) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802505322647) (lf 9298113862040845713436) (lf 135802505322647) (lf 135802505322647)) (node (lf 117661972979858) (lf 9127075848) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827109511255) (lf 1044917586451677198) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 34636696870927) (lf 8855139796094808195088) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341815) (lf 8043735266125826129950) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 1071945232067444758) (lf 16711885013) (lf 16711885013)) (node (lf 139105067245789) (lf 13556596756) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128104984289445) (lf 6862900447727854010392) (lf 128104984289445) (lf 128104984289445)) (node (lf 21878128712) (lf 7379517380278345973806) (lf 21878128712) (lf 21878128712)) (node (lf 17114587351) (lf 16510099574) (lf 17114587351) (lf 17114587351)) (node (lf 3293461) (lf 1062940778772611098) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 10134610055) (lf 3440927) (lf 127556905418778) (lf 10134610055)) (node (lf 103915460010125) (lf 7895990173451506008088) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296242312) (lf 7896161322331974303790) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1826977) (lf 1157560360003092588) (lf 1826977) (lf 1826977))) (node (node (lf 113811198713999) (lf 3539273) (lf 15570911306) (lf 113811198713999)) (node (lf 64324987412501) (lf 7822203199355556839452) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858300559) (lf 9298113888429124780108) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541573198) (lf 738667307118788620) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 7896026202252887867526) (lf 3424633) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16711622839) (lf 8855193846986918133790) (lf 16711622839) (lf 16711622839)) (node (lf 134704470319301) (lf 9395511308) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 107761669537806) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270361) (lf 7379481334988652527632) (lf 270361) (lf 270361)) (node (lf 9371806279240076607646) (lf 7822203205952626606120) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003542139083) (lf 141302814769188) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578824383) (lf 135255500439572) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 110512261111943) (lf 3424553) (lf 107763145932836) (lf 110512261111943)) (node (lf 131403519221903) (lf 9298059816646293913624) (lf 131403519221903) (lf 131403519221903)) (node (lf 13826097355) (lf 8043618184630142189620) (lf 13826097355) (lf 13826097355)) (node (lf 1958055) (lf 9126969352) (lf 1958055) (lf 1958055))) (node (node (lf 82209907356971112272592904) (lf 3391829) (lf 16779116666) (lf 82209907356971112272592904)) (node (lf 1098979476296319140) (lf 7379535384781250838556) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 5436465169) (lf 9372081009808703979598) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 9002749775282748817420) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3959660571) (lf 3506557) (lf 3959660571) (lf 3959660571)) (node (lf 138001394393267) (lf 7379517371482252951582) (lf 138001394393267) (lf 138001394393267)) (node (lf 103367511432038939215151126) (lf 127554154512398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727731871803) (lf 1126027459721904142) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368103) (lf 9298059812248247402512) (lf 1368103) (lf 1368103)) (node (lf 2105535) (lf 9371864816135868874792) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 1157559255793827878) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 1044926383081701398) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1197998184555724812) (lf 3424565) (lf 115459861659686) (lf 1197998184555724812)) (node (lf 3288702993) (lf 9372026936926361485336) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 9371900852629469298742) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742795) (lf 1044925282630533128) (lf 7315742795) (lf 7315742795))) (node (node (lf 29139004497941) (lf 3473761) (lf 1099005864373551154) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 8043699236229295472668) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 88520082333708) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 9076707888363561631756) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 85837127663781805736280084) (lf 7822104113566684741648) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107741) (lf 7896107270340352737310) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 141303082745876) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084845) (lf 135247849275412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174537) (lf 6715317487938654404632) (lf 31338833174537) (lf 31338833174537)) (node (lf 178125984563269) (lf 9371729710346070769708) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 1900577) (lf 6376087583) (lf 6376087583)) (node (lf 3391755) (lf 9076680872263355498518) (lf 3391755) (lf 3391755)))) (node (node (node (lf 112161729937549) (lf 3178821) (lf 115460666966066) (lf 112161729937549)) (node (lf 32439284441139) (lf 6715371533333206204444) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465227) (lf 9150566947541339553850) (lf 5436465227) (lf 5436465227)) (node (lf 139104396091565) (lf 7453286321284087955464) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1252047979033067543) (lf 3408241) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9076653869361651925142) (lf 9298122869240100470812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972369477) (lf 127552475897864) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537923154006) (lf 801718802353176590) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 52228882882575) (lf 6715326490739862650896) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228309039) (lf 8043744273325080887326) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 1157560354231730198) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345131228) (lf 15972810772) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6789194545579406164104) (lf 7895918115857467949080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436416069) (lf 9150404811357684154414) (lf 5436416069) (lf 5436416069)) (node (lf 17114587295) (lf 127555295518770) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 13556596762) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1122313) (lf 3178789) (lf 127557442355226) (lf 1122313)) (node (lf 846773498580074636) (lf 7600878297068635340824) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 58829174317131) (lf 8855401021365870575662) (lf 58829174317131) (lf 58829174317131)) (node (lf 1810593) (lf 1126035157578367094) (lf 1810593) (lf 1810593))) (node (node (lf 927837190414786694) (lf 3391821) (lf 135253487173706) (lf 927837190414786694)) (node (lf 93091568025198314593337380) (lf 9297942725255005323292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405532717199) (lf 9372081008709192351820) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194319) (lf 127552744226828) (lf 16175194319) (lf 16175194319))) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416524441) (lf 8043555122140730982430) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716114) (lf 141302814572556) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775554777) (lf 129751902421006) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 9371756716550672252944) (lf 1319065) (lf 1319065)) (node (lf 516129) (lf 7822239234749645635624) (lf 516129) (lf 516129)) (node (lf 138003407855819) (lf 1157560355171254308) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099197104318) (lf 801723200399687702) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110512261243017) (lf 3391789) (lf 129753378816036) (lf 110512261243017)) (node (lf 855780697969049742) (lf 8855364980474223640600) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 59928551710789) (lf 8043618185729653817398) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145161) (lf 1098953083653881864) (lf 16175145161) (lf 16175145161))) (node (node (lf 79724190736521) (lf 3539285) (lf 137454792163436) (lf 79724190736521)) (node (lf 31339772796967) (lf 8043618171436002656284) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 9371909876321398472788) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107217) (lf 107761535320076) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6107160603) (lf 3408255) (lf 6107160603) (lf 6107160603)) (node (lf 1126004373065261234) (lf 8855256897381701435422) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122609976631447) (lf 1157555955648282638) (lf 122609976631447) (lf 122609976631447)) (node (lf 13946297033705294348346) (lf 10066509844) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 161631833538599) (lf 7896161305839299887120) (lf 161631833538599) (lf 161631833538599)) (node (lf 2105533) (lf 9298086847040151207976) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 11945787425) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 107762206408726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5167751181) (lf 3522871) (lf 134151559610406) (lf 5167751181)) (node (lf 7583703057) (lf 6715326497336932417564) (lf 7583703057) (lf 7583703057)) (node (lf 130306155323589) (lf 9372026953419035902006) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613))) (node (node (lf 1243022086335823893) (lf 3162467) (lf 1126027463748436042) (lf 1243022086335823893)) (node (lf 135802102669491) (lf 7896134290838605381660) (lf 135802102669491) (lf 135802102669491)) (node (lf 185823237144659) (lf 134151224172660) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 747675606019375118) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120957017759884) (lf 5829873768000938803216) (lf 120957017759884) (lf 120957017759884)) (node (lf 16980091067) (lf 9371846796239801221150) (lf 16980091067) (lf 16980091067)) (node (lf 8120901705) (lf 10066599958) (lf 8120901705) (lf 8120901705)) (node (lf 68727329366077) (lf 11140382740) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121824421) (lf 7822122132363240767512) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924391109) (lf 9371864818334892130348) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604047) (lf 15839010924) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 9076897045045469675542) (lf 3440913) (lf 3440913)))) (node (node (node (lf 25840603766799) (lf 3293509) (lf 134152364916786) (lf 25840603766799)) (node (lf 168229171806259) (lf 7822176177757792567324) (lf 168229171806259) (lf 168229171806259)) (node (lf 6375989323) (lf 9371864833728054919240) (lf 6375989323) (lf 6375989323)) (node (lf 138554573168812) (lf 1044946173351772168) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 118207768879251) (lf 3506545) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 9298140883638609985564) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 1071945231127920648) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114800375) (lf 1062927584632979470) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572614550798350) (lf 7895918111459421437968) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 8855419026968287068190) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905995) (lf 2105370) (lf 52232909905995) (lf 52232909905995)) (node (lf 9445872510601273245884) (lf 945853783786012692) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8560118009301034123400) (lf 9371657641756916432920) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5973286921) (lf 9297996778346138517550) (lf 5973286921) (lf 5973286921)) (node (lf 761945) (lf 141302815031364) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 15972810778) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 40134926082057) (lf 3326245) (lf 134155988795418) (lf 40134926082057)) (node (lf 1433647) (lf 9297978751853001097240) (lf 1433647) (lf 1433647)) (node (lf 7181279307) (lf 8855419035764380090414) (lf 7181279307) (lf 7181279307)) (node (lf 2105553) (lf 6567671468958578475016) (lf 2105553) (lf 2105553))) (node (node (lf 9346855575561) (lf 3539279) (lf 130855977467986) (lf 9346855575561)) (node (lf 103915996995749) (lf 6863008536317934354460) (lf 103915996995749) (lf 103915996995749)) (node (lf 1071971074416656526) (lf 9371900865823608832078) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507191861423) (lf 6567716507153875517452) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 119307280507017) (lf 3244411) (lf 119307280507017) (lf 119307280507017)) (node (lf 33539064487963) (lf 7600842271570151194654) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 141296773791758) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 137448483930126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 160531650773029) (lf 9297978747454954586128) (lf 160531650773029) (lf 160531650773029)) (node (lf 1056825) (lf 9371765736944066543656) (lf 1056825) (lf 1056825)) (node (lf 1126020867820241098) (lf 11141390374) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056893) (lf 127553415364630) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900812294652502150) (lf 3457327) (lf 137449960325156) (lf 900812294652502150)) (node (lf 8781505959783715618958) (lf 8855392002071987912728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 9371864823832450269238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638012073) (lf 738665108095582216) (lf 15638012073) (lf 15638012073))) (node (node (lf 114908697043081) (lf 3539287) (lf 135256305746036) (lf 114908697043081)) (node (lf 34638307680295) (lf 9371783744745506291740) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448521) (lf 9298239994716249522262) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014896) (lf 129751768203276) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 15944730714125) (lf 3539327) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 7896044219945569435678) (lf 4094124085) (lf 4094124085)) (node (lf 9076798002144061571222) (lf 270356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067032763) (lf 1107967979624251412) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12282306727) (lf 8855401004873196158992) (lf 12282306727) (lf 12282306727)) (node (lf 1450145) (lf 9298113868637915480104) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 13154656324) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 129752439291926) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 1044932981225308198) (lf 42334217805837)) (node (lf 16174686383) (lf 7822131141761518780444) (lf 16174686383) (lf 16174686383)) (node (lf 121509793800333) (lf 8855337977568157040698) (lf 121509793800333) (lf 121509793800333)) (node (lf 59930564993069) (lf 111059801817096) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1243039680132513813) (lf 3309923) (lf 9224480033421971603530) (lf 1243039680132513813)) (node (lf 135802505322675) (lf 9371873816738053865500) (lf 135802505322675) (lf 135802505322675)) (node (lf 118211795902611) (lf 141296371138568) (lf 118211795902611) (lf 118211795902611)) (node (lf 136355885252788) (lf 675618011176157198) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 1302559) (lf 7379400270195359711248) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8043708244528061857822) (lf 12684992669) (lf 12684992669)) (node (lf 14564384969) (lf 127554154577942) (lf 14564384969) (lf 14564384969)) (node (lf 114852675792889672658288700) (lf 127554489204756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318121824393) (lf 9297861658262689251352) (lf 97318121824393) (lf 97318121824393)) (node (lf 14228750533) (lf 9298140892434703007788) (lf 14228750533) (lf 14228750533)) (node (lf 14967070927) (lf 15972966510) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 801731996492808218) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5301854223) (lf 3227975) (lf 115461874925636) (lf 5301854223)) (node (lf 102266796671155) (lf 9371702679952213475356) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232104534031) (lf 7896161336625625464904) (lf 52232104534031) (lf 52232104534031)) (node (lf 1957999) (lf 1044950571398348808) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 3309941) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 9372080982320913285148) (lf 3825639465) (lf 3825639465)) (node (lf 64327672045589) (lf 1107974028146950152) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 90169483231246) (lf 16712130743) (lf 16712130743))) (node (node (lf 122608365592719) (lf 7379454313390888255504) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 9298239963929923944478) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694859) (lf 141303082745882) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634747966) (lf 127556905418772) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 59927477723173) (lf 7895963151853741735960) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 8855337970971087274030) (lf 128107668906181) (lf 128107668906181)) (node (lf 1056857) (lf 1157555959674814538) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 882803388063301658) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 9597689991) (lf 3522845) (lf 1098976173398310938) (lf 9597689991)) (node (lf 97318390243469) (lf 7379481339386699038744) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874766045380) (lf 9150512897748741242926) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1827033) (lf 141303620632692) (lf 1827033) (lf 1827033))) (node (node (lf 113809185431687) (lf 3424585) (lf 135253084520516) (lf 113809185431687)) (node (lf 33538661834789) (lf 6862972507520915324956) (lf 33538661834789) (lf 33538661834789)) (node (lf 61029271330831) (lf 9298239987019668127816) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826438324271) (lf 6567680478356856487948) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 6715326495144419672198) (lf 3309943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120639513) (lf 7822176178857304195102) (lf 8120639513) (lf 8120639513)) (node (lf 134704738771155) (lf 1157507577001721868) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 8781397854696597929998) (lf 16577650871) (lf 16577650871))) (node (node (lf 1318945) (lf 9297915697060171284496) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 7379481348182792060968) (lf 12819226783) (lf 12819226783)) (node (lf 104576584825608357357895706) (lf 11007172644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889951) (lf 1126010965704917012) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 9740205152083657228297) (lf 3309863) (lf 8707610890496253411364) (lf 9740205152083657228297)) (node (lf 11142328850567662002190) (lf 7822320290746845429784) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 120410416455883) (lf 8043600170231632674868) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023657) (lf 7231763262812585050120) (lf 2023657) (lf 2023657))) (node (node (lf 44531361882121) (lf 3293523) (lf 15973810286) (lf 44531361882121)) (node (lf 846777897163571364) (lf 8855256896282189807644) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5436465229) (lf 9371927887421373104206) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788145326) (lf 6125057699778824273932) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 2080612379) (lf 3416479) (lf 2080612379) (lf 2080612379)) (node (lf 11584834534455804051482) (lf 8043591150937750011934) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 7986733143) (lf 10805690382) (lf 7986733143) (lf 7986733143)) (node (lf 69827377979499) (lf 9076743918260092289038) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 11544101029) (lf 7896107262643771342864) (lf 11544101029) (lf 11544101029)) (node (lf 1564857) (lf 7896107275837910876200) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 1157554857747251238) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 91269531746326) (lf 2105593) (lf 2105593)))) (node (node (node (lf 221199) (lf 3309875) (lf 97867675353126) (lf 221199)) (node (lf 3288719377) (lf 9371909843336049639448) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 7896161326730020814902) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117024664621220008) (lf 127552475840520) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 14161207443) (lf 3375457) (lf 1044946176170344498) (lf 14161207443)) (node (lf 65425170161703) (lf 8855337961075482624028) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432081) (lf 9372063014101892137072) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 7748434228663000907788) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537050976269) (lf 6715299469142098378768) (lf 33537050976269) (lf 33537050976269)) (node (lf 8389107765) (lf 9371783745845017919518) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 141301337702420) (lf 5973401685) (lf 5973401685)) (node (lf 138555311210682) (lf 107756703137812) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 31338833174565) (lf 9372080975723843518480) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 9298239969427482083368) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 14093533217) (lf 6376087639) (lf 6376087639)) (node (lf 3260681) (lf 7231925400095752077334) (lf 3260681) (lf 3260681)))) (node (node (node (lf 112711552966797) (lf 3506497) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 16174686377) (lf 9297870667660967264284) (lf 16174686377) (lf 16174686377)) (node (lf 8707854109071898132620) (lf 8043735281518988918842) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630434348) (lf 134149546344456) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 47832447049751) (lf 3244399) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 9371900838335818137628) (lf 135801968320663) (lf 135801968320663)) (node (lf 119860996235410) (lf 10805641224) (lf 119860996235410) (lf 119860996235410)) (node (lf 69827109511223) (lf 9076473702282449567758) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 52228882915343) (lf 9297861653864642740240) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 8855392005370522796062) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 1098966829831716886) (lf 14564368537) (lf 14564368537)) (node (lf 139105067245757) (lf 14093533204) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101716168319113) (lf 7379409281792660979736) (lf 101716168319113) (lf 101716168319113)) (node (lf 21878194248) (lf 7822239238048180518958) (lf 21878194248) (lf 21878194248)) (node (lf 14967038111) (lf 17248993398) (lf 14967038111) (lf 14967038111)) (node (lf 3326229) (lf 1107976775717404698) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 11208351879) (lf 3473695) (lf 1062960569982205978) (lf 11208351879)) (node (lf 130304812884133) (lf 8855220865286147522584) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766045320) (lf 8855392014166615818286) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1810649) (lf 1126029660020228204) (lf 1810649) (lf 1810649))) (node (node (lf 113811198828687) (lf 3195211) (lf 129755928952906) (lf 113811198828687)) (node (lf 31339638464533) (lf 7895990175650529263644) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967695) (lf 9371900864724097204300) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666798638) (lf 747674506507747340) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 7896026205551489900678) (lf 3449251) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 9297915704756752678942) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 10805673996) (lf 134704738771141) (lf 134704738771141)) (node (lf 13872528070710259286072) (lf 111060204470286) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 270353) (lf 7822203192758487072784) (lf 270353) (lf 270353)) (node (lf 516157) (lf 9297942731852075089960) (lf 516157) (lf 516157)) (node (lf 122610245066955) (lf 1157554857613033508) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578693311) (lf 1108016358136594452) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 92919001391241) (lf 3457321) (lf 111061680865316) (lf 92919001391241)) (node (lf 105015105872015) (lf 9371864807339775852568) (lf 105015105872015) (lf 105015105872015)) (node (lf 14631403723) (lf 9371864822732938641460) (lf 14631403723) (lf 14631403723)) (node (lf 2023591) (lf 801715503818244104) (lf 2023591) (lf 2023591))) (node (node (lf 82209907429036952849072140) (lf 3424597) (lf 130857722298476) (lf 82209907429036952849072140)) (node (lf 1098981675319574692) (lf 7600896313666168111132) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5436448841) (lf 8855401042256591503444) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132323012656) (lf 91268860657676) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 6107144219) (lf 3539325) (lf 6107144219) (lf 6107144219)) (node (lf 138001528610995) (lf 7600878300367170224158) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415315) (lf 141302814588942) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 9224480000436622770190) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 9371864802941729341456) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 7822347321140702724136) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 1107976778603741222) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 8707610882799672016918) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 3359031) (lf 15570616358) (lf 1155085)) (node (lf 7583703085) (lf 9372080980121890029592) (lf 7583703085) (lf 7583703085)) (node (lf 130306960629963) (lf 8855401025763917086774) (lf 130306960629963) (lf 130306960629963)) (node (lf 8255299691) (lf 91268592222216) (lf 8255299691) (lf 8255299691))) (node (node (lf 46731190542357) (lf 3490145) (lf 1126027462137823282) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 10805583892) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 9076870017950147264524) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 85837127663781805736280076) (lf 7895891089861657165840) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107381) (lf 8043681222930297585694) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 141303619682324) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 747687700647411732) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 26940786647049) (lf 6862891440528599253016) (lf 26940786647049) (lf 26940786647049)) (node (lf 178126521434181) (lf 9297978762848117375020) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 1900705) (lf 6376054863) (lf 6376054863)) (node (lf 3244301) (lf 9076707893861119770646) (lf 3244301) (lf 3244301)))) (node (node (node (lf 112161730035853) (lf 3195205) (lf 15570714674) (lf 112161730035853)) (node (lf 1378133375436881971) (lf 6862945485923151052828) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 61028331806795) (lf 9298140900131284402234) (lf 61028331806795) (lf 61028331806795)) (node (lf 132507057627309) (lf 1044932979212042248) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252047979033116695) (lf 3441009) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076626847213796245654) (lf 9371909845535072895004) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972369429) (lf 127554154463240) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537923153974) (lf 909805195020681230) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52231030431767) (lf 6862900443329807499280) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309023) (lf 8855401012569777553438) (lf 4228309023) (lf 4228309023)) (node (lf 9150562459341049888920) (lf 1125988427595989014) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445872513900345131196) (lf 16375513108) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8560118009301034123428) (lf 8043492068447412797464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5973286981) (lf 9371765740242601426990) (lf 5973286981) (lf 5973286981)) (node (lf 778333) (lf 141302814883890) (lf 778333) (lf 778333)) (node (lf 3293463) (lf 14093533210) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 22541666230281) (lf 3195173) (lf 1108000964973576218) (lf 22541666230281)) (node (lf 1062952877965025444) (lf 7822239225953552613400) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302231115) (lf 9150548926545760272430) (lf 5302231115) (lf 5302231115)) (node (lf 1777873) (lf 1157562559697469558) (lf 1777873) (lf 1777873))) (node (node (lf 927837191354318991) (lf 3457357) (lf 137452510462026) (lf 927837191354318991)) (node (lf 93091568025198314593222676) (lf 9371729701549977747484) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 131406606491791) (lf 7896161339924160348238) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194287) (lf 1098955282677137420) (lf 16175194287) (lf 16175194287))) (node (node (lf 84628054252200188107210772) (lf 3187075) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16711622825) (lf 9297933719155262193694) (lf 16711622825) (lf 16711622825)) (node (lf 1098997070630109380) (lf 1157554856002420748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775554745) (lf 130851414065166) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319057) (lf 7379517363785671557136) (lf 1319057) (lf 1319057)) (node (lf 1056831) (lf 7896026211044618059816) (lf 1056831) (lf 1056831)) (node (lf 999920078253867210) (lf 1125990077601628196) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445881518900173848766) (lf 882787994900316182) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 756688309946753158) (lf 3457325) (lf 130852890460196) (lf 756688309946753158)) (node (lf 1071961176731410598) (lf 9298086838244058185752) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 42336231399437) (lf 7896107283534492270646) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145129) (lf 675614712641273864) (lf 16175145129) (lf 16175145129))) (node (node (lf 97316511015053) (lf 3359063) (lf 134156391448686) (lf 97316511015053)) (node (lf 31339772698647) (lf 8855274910680699322396) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436416017) (lf 9298239993616737894484) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107185) (lf 111060070252556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738740763) (lf 3441023) (lf 50031738740763) (lf 50031738740763)) (node (lf 137451705696443) (lf 9297978755151535980574) (lf 137451705696443) (lf 137451705696443)) (node (lf 135804116164759) (lf 1125988427059118094) (lf 135804116164759) (lf 135804116164759)) (node (lf 13946306040904549089338) (lf 801723200399654932) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 100617059377319) (lf 8855391997673941401616) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515697) (lf 9371873823335123632168) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 11946696754) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 111060741341206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740957921293) (lf 3359035) (lf 135251071254566) (lf 24740957921293)) (node (lf 11879702701) (lf 6862900449926877265948) (lf 11879702701) (lf 11879702701)) (node (lf 114912724033677) (lf 9372062982216054931510) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930667) (lf 8781397851398063046664) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1243039678521868309) (lf 3195235) (lf 8781713139655863271498) (lf 1243039678521868309)) (node (lf 135802102669463) (lf 8043708243428550230044) (lf 135802102669463) (lf 135802102669463)) (node (lf 185823505580115) (lf 725156514947497992) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 9529622542) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120958896832669) (lf 6198808649475800924176) (lf 120958896832669) (lf 120958896832669)) (node (lf 12685058221) (lf 8043699237328807100446) (lf 12685058221) (lf 12685058221)) (node (lf 5973286937) (lf 10805755926) (lf 5973286937) (lf 5973286937)) (node (lf 68727329235005) (lf 801731996492808212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101716168335525) (lf 7895909108658213191704) (lf 101716168335525) (lf 101716168335525)) (node (lf 116561924391109) (lf 7822347323339725979692) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 17248911468) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 11006148634) (lf 3457297) (lf 3457297)))) (node (node (node (lf 43432789811215) (lf 3342661) (lf 135251876560946) (lf 43432789811215)) (node (lf 102816619602099) (lf 7895963154052764991516) (lf 102816619602099) (lf 102816619602099)) (node (lf 7449731147) (lf 7822347338732888768584) (lf 7449731147) (lf 7449731147)) (node (lf 131957301805228) (lf 9002920909869565952008) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 100615985504407) (lf 3539313) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655849) (lf 9371927859933582409756) (lf 3825655849) (lf 3825655849)) (node (lf 46734814781461) (lf 1157555955245629448) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672215) (lf 1071934784021938190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 86441664369572614550765582) (lf 8043492064049366286352) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 9150566932148176764958) (lf 8523341855) (lf 8523341855)) (node (lf 52232909905947) (lf 107760797122586) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 127555294609428) (lf 2089087) (lf 2089087))) (node (node (lf 8560118009301034107016) (lf 6420223625954293252120) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12101460473106039078920) (lf 9371783754641110941742) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 761937) (lf 1157554859760517188) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 16375513114) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1188972293469110281) (lf 3162407) (lf 1108016358136594458) (lf 1188972293469110281)) (node (lf 26941189316623) (lf 9371765728147973521432) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107553867) (lf 9298239972726016966702) (lf 6107553867) (lf 6107553867)) (node (lf 1712289) (lf 7453115184498247565320) (lf 1712289) (lf 1712289))) (node (node (lf 26939175854093) (lf 3162451) (lf 134154512400466) (lf 26939175854093)) (node (lf 134702859460787) (lf 7600878299267658596380) (lf 134702859460787) (lf 134702859460787)) (node (lf 8781650092566125297806) (lf 8855401038958056620110) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718415) (lf 7231799293808627335180) (lf 17114718415) (lf 17114718415))) (node (node (lf 828750302635278472) (lf 3277179) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 67624059232307) (lf 7822203200455068467230) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401683) (lf 1157507577135939598) (lf 5973401683) (lf 5973401683)) (node (lf 9445854497302812229816) (lf 9224173755661961019406) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 160532187643941) (lf 9371765723749927010320) (lf 160532187643941) (lf 160532187643941)) (node (lf 401441) (lf 7822257249148155150376) (lf 401441) (lf 401441)) (node (lf 1126021967331868874) (lf 11141128230) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1056889) (lf 1107967979624284182) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294652559497) (lf 3522863) (lf 1044942876695887908) (lf 900812294652559497)) (node (lf 1071961176664227982) (lf 9298113859841822457880) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114947084) (lf 7822347328837284118582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803273) (lf 747672307484540936) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7674638256168252850316) (lf 3359067) (lf 137455329034356) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 7600959364060951412764) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948559) (lf 9372026971011221946454) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 130851279847436) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 33537051025429) (lf 5756068777307456864272) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 8043618172535514284062) (lf 4094124077) (lf 4094124077)) (node (lf 1108004270019068054) (lf 1318932) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204578660539) (lf 90162369609748) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11342766215) (lf 9298122862643030704144) (lf 11342766215) (lf 11342766215)) (node (lf 2105521) (lf 9371900844932887904296) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 17248583748) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 130851950936086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9887797121271134814221) (lf 3375425) (lf 8707664934791293583398) (lf 9887797121271134814221)) (node (lf 11879686313) (lf 7895918118056491204636) (lf 11879686313) (lf 11879686313)) (node (lf 130305886822541) (lf 8043699252721969889338) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 115457848393736) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1237015) (lf 3342691) (lf 1108016365787070574) (lf 1237015)) (node (lf 100617327796375) (lf 7896161312436369653788) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410819158163) (lf 725162012505718792) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554908508340) (lf 6124994650483552600078) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 17044242358287) (lf 7600761199080276983824) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091053) (lf 8855364983772758523934) (lf 16980091053) (lf 16980091053)) (node (lf 16711885015) (lf 141302814654486) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 1071947978161569812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335497) (lf 9371648634557661675544) (lf 101716168335497) (lf 101716168335497)) (node (lf 5839118409) (lf 9372026947921477763116) (lf 5839118409) (lf 5839118409)) (node (lf 17114587355) (lf 17248927854) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 882796790993436698) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5301985295) (lf 3260743) (lf 15570862148) (lf 5301985295)) (node (lf 100067639189650) (lf 7600833263271384809500) (lf 100067639189650) (lf 100067639189650)) (node (lf 61028197556239) (lf 8855392028460266979400) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826572574799) (lf 1108013060809736200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488019) (lf 3342709) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825639449) (lf 6420223629252828135454) (lf 3825639449) (lf 3825639449)) (node (lf 64327135043605) (lf 1125988426656464904) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 91268994875406) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 855771900802154638) (lf 7600815242275805528080) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325179) (lf 9372026940224896368670) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 141303753916442) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 1062960569982205972) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 59926403915789) (lf 8855193843688383250456) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 9298059828740921819182) (lf 119310502109321) (lf 119310502109321)) (node (lf 1056849) (lf 141302815146066) (lf 1056849) (lf 1056849)) (node (lf 3391773) (lf 909824986230177818) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 10134560903) (lf 3359007) (lf 1107983372787269658) (lf 10134560903)) (node (lf 130304007577765) (lf 7600842268271616311320) (lf 130304007577765) (lf 130304007577765)) (node (lf 972891882211803272) (lf 9298086850338686091310) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1827025) (lf 137454524047482) (lf 1827025) (lf 1827025))) (node (node (lf 96217938927759) (lf 3457353) (lf 137452107808836) (lf 96217938927759)) (node (lf 29140480991253) (lf 7379481341585722294300) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644900102929465358) (lf 9372026963314640552008) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61030076637231) (lf 1044913188270882828) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639157) (lf 7895963155152276619294) (lf 12416639157) (lf 12416639157)) (node (lf 121510330785989) (lf 141296639623180) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371592886) (lf 9076545759876487626766) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270367) (lf 9371702673355143708688) (lf 270367) (lf 270367)) (node (lf 17114325167) (lf 7527055300772736909352) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439179) (lf 11006910500) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889919) (lf 1108000964973576212) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 92918464454791) (lf 3326247) (lf 9224119724561060380708) (lf 92918464454791)) (node (lf 91277957943850287122137102) (lf 7896107267041817853976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119860593524939) (lf 9297978767246163886132) (lf 119860593524939) (lf 119860593524939)) (node (lf 1908903) (lf 1044913188002447368) (lf 1908903) (lf 1908903))) (node (node (lf 44533509398537) (lf 3342675) (lf 16376463476) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 9297978754052024352796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 9298239990318203011150) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3441021) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665754) (lf 9371756724247253647390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427317907479) (lf 9530515470) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979483) (lf 9224317870850037137422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12080971941) (lf 8043681215233716191248) (lf 12080971941) (lf 12080971941)) (node (lf 1564849) (lf 8855337967672552390696) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 1071947981584711718) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 7453232285785140805654) (lf 2105585) (lf 2105585)))) (node (node (node (lf 614415) (lf 3326259) (lf 107763280150566) (lf 614415)) (node (lf 7583703087) (lf 9298140881439586730008) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 8855392018564662329398) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449976939) (lf 6125057697579801018376) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161436819) (lf 3408225) (lf 9002920932959310135346) (lf 14161436819)) (node (lf 65424633159703) (lf 9298059818845317169180) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 9372081028500401651824) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 9002812825677532119052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 51129237020685) (lf 7379382255796850196496) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094009373) (lf 7600959365160463040542) (lf 4094009373) (lf 4094009373)) (node (lf 5973401673) (lf 15570313236) (lf 5973401673) (lf 5973401673)) (node (lf 139654822838458) (lf 111055640674324) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 22542605918217) (lf 5829873772398985314328) (lf 22542605918217) (lf 22542605918217)) (node (lf 1459212463857270853) (lf 9372026945722454507560) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 14094180434) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 7453286328980669349910) (lf 3293449) (lf 3293449)))) (node (node (node (lf 94568470151309) (lf 3522881) (lf 107764085456946) (lf 94568470151309)) (node (lf 16174686353) (lf 9371657643955939688476) (lf 16174686353) (lf 16174686353)) (node (lf 8707854109071898083468) (lf 8043744288718243676218) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845393964) (lf 135249057988616) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1252030385236410391) (lf 3285391) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119861130453138) (lf 9127862280) (lf 119861130453138) (lf 119861130453138)) (node (lf 66528440148023) (lf 9224047654872394416142) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 52231030431771) (lf 9371648630159615164432) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341791) (lf 9298113863140357341214) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 1157559254720086038) (lf 16711885001) (lf 16711885001)) (node (lf 139105067180253) (lf 1900564) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 128105521160357) (lf 7600770210677578252312) (lf 128105521160357) (lf 128105521160357)) (node (lf 21878194254) (lf 7896026214343152943150) (lf 21878194254) (lf 21878194254)) (node (lf 17114587343) (lf 16778535034) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 11945787418) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 11208417415) (lf 3490079) (lf 1071967769371164698) (lf 11208417415)) (node (lf 130303739076749) (lf 9297942723055982067736) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443753096) (lf 9298113871936450363438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1810641) (lf 1157559260625666158) (lf 1810641) (lf 1810641))) (node (node (lf 783713206245908614) (lf 3244363) (lf 130855440597066) (lf 783713206245908614)) (node (lf 33538661720085) (lf 8043564128240474112028) (lf 33538661720085) (lf 33538661720085)) (node (lf 131406606491851) (lf 9372026965513663807564) (lf 131406606491851) (lf 131406606491851)) (node (lf 13503584176538449985582) (lf 9395404812) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7896026205551422750854) (lf 3473785) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 9371702681051725103134) (lf 12416622745) (lf 12416622745)) (node (lf 134705007206597) (lf 17248124940) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125068344) (lf 115458251046926) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1319071) (lf 8855220860888101011472) (lf 1319071) (lf 1319071)) (node (lf 516153) (lf 9371729708147047514152) (lf 516153) (lf 516153)) (node (lf 138003676356819) (lf 1157555957124677668) (lf 138003676356819) (lf 138003676356819)) (node (lf 140203773386943) (lf 747680004065935382) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 110511187435657) (lf 3506473) (lf 115459727441956) (lf 110511187435657)) (node (lf 131403384938639) (lf 7822347312344609701912) (lf 131403384938639) (lf 131403384938639)) (node (lf 14631420107) (lf 9372026952319524274228) (lf 14631420107) (lf 14631420107)) (node (lf 135255904026790) (lf 909801896485748744) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 82209907429036952849072136) (lf 3473749) (lf 134156257230956) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 7822257242551085383708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7583965261) (lf 9150548947436481200212) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 6567788564747913576460) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637234) (lf 7822239229252087496734) (lf 104466222637234) (lf 104466222637234)) (node (lf 119311441748119) (lf 1157554856136638478) (lf 119311441748119) (lf 119311441748119)) (node (lf 13946306041455445885018) (lf 82465117093908) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 161631296618535) (lf 7822347307946563190800) (lf 161631296618535) (lf 161631296618535)) (node (lf 1548465) (lf 7896134297435675148328) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1125991177113255974) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 9076545764274534137878) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1946296333) (lf 3408183) (lf 129753513033766) (lf 1946296333)) (node (lf 3288670225) (lf 6346391615862070296604) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849485) (lf 9371909859828724056118) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449960523) (lf 6567788562548890320904) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801155093) (lf 3514795) (lf 9076897060438632464434) (lf 46732801155093)) (node (lf 101717107957927) (lf 9371864809538799108124) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 17248878625) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 78067070566414) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736230924) (lf 8855121781696298680336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107373) (lf 8855337962174994251806) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1157515274254319638) (lf 8120901717) (lf 8120901717)) (node (lf 68727732019261) (lf 11006148628) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10920724719606218145800) (lf 7379400274593406222360) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 178126521466949) (lf 9371765739143089799212) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 2105576) (lf 8523604055) (lf 8523604055)) (node (lf 3375377) (lf 1071984264730230806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 918828892453732493) (lf 3227973) (lf 129754318340146) (lf 918828892453732493)) (node (lf 168228903354419) (lf 7379454319987958022172) (lf 168228903354419) (lf 168228903354419)) (node (lf 7449747535) (lf 9371927876426256826426) (lf 7449747535) (lf 7449747535)) (node (lf 139104127393965) (lf 9002812823478508863496) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 8855419025868775440412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51132995625029) (lf 141302814539784) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684412239320891446) (lf 945833992576516110) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 86440483642843358226989070) (lf 7379409277394614468624) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8523341879) (lf 9298122870339612098590) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 270362) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 16509747220) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8560081976655523119240) (lf 8855148807692109463576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4899512329) (lf 7600896323561772761134) (lf 4899512329) (lf 4899512329)) (node (lf 778329) (lf 1157554858552557618) (lf 778329) (lf 778329)) (node (lf 3326231) (lf 1900570) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 40133852274697) (lf 3260709) (lf 129757942218778) (lf 40133852274697)) (node (lf 1062952877965025420) (lf 7896026202248525037592) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 58829979623499) (lf 9298122879135705120814) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105561) (lf 5534653800828964536328) (lf 2105561) (lf 2105561))) (node (node (lf 927837191354310790) (lf 3490125) (lf 15570976850) (lf 927837191354310790)) (node (lf 101716973740197) (lf 8043591149838238384156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1071978771065200842) (lf 8855392031758801862734) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 140203907735759) (lf 1107962482066096140) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84628054252200188107210760) (lf 3195259) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622809) (lf 9371720695450234617886) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269653364932) (lf 1107974028415385612) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641238745) (lf 134149948997646) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1351717) (lf 7822239221555506102288) (lf 1351717) (lf 1351717)) (node (lf 499761) (lf 8855256902879259574312) (lf 499761) (lf 499761)) (node (lf 1126021967399051474) (lf 1157562554194542628) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105473) (lf 909809593067192342) (lf 2105473) (lf 2105473)))) (node (node (node (lf 900803498022609030) (lf 3506477) (lf 134151425392676) (lf 900803498022609030)) (node (lf 1071953480082833550) (lf 9371873814539030609944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016073) (lf 82472499068936) (lf 16712016073) (lf 16712016073))) (node (node (lf 114908697059469) (lf 3424599) (lf 135255903092846) (lf 114908697059469)) (node (lf 65424767508519) (lf 9150422815860589019164) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965201) (lf 9372026969911710318676) (lf 7583965201) (lf 7583965201)) (node (lf 132507192074449) (lf 115458116829196) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 6107389979) (lf 3473791) (lf 6107389979) (lf 6107389979)) (node (lf 137451571470514) (lf 9371765731446508404766) (lf 137451571470514) (lf 137451571470514)) (node (lf 1108007568621101266) (lf 141297310679060) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204713140443) (lf 945838390622994452) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 96218610196615) (lf 9298113855443775946768) (lf 96218610196615) (lf 96218610196615)) (node (lf 1515681) (lf 7896161319033439420456) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 17248436274) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 115458787917846) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 3391803) (lf 137450094542886) (lf 42333143965709)) (node (lf 11879702697) (lf 7379409283991684235292) (lf 11879702697) (lf 11879702697)) (node (lf 130306155323533) (lf 9372080996614564446262) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478797) (lf 97865662087176) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182981059645553180693) (lf 3228003) (lf 9224434997425697816650) (lf 10182981059645553180693)) (node (lf 105015642841255) (lf 8855364982673246896156) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505596499) (lf 1157502079175065608) (lf 185823505596499) (lf 185823505596499)) (node (lf 138555110105300) (lf 127552878444558) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 990895282853224588) (lf 6420169578360718196752) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058205) (lf 9371864810638310735902) (lf 12685058205) (lf 12685058205)) (node (lf 8120901657) (lf 10067386390) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672658419804) (lf 909818389160312852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 92919941079177) (lf 8043483061248158040088) (lf 92919941079177) (lf 92919941079177)) (node (lf 13691846853) (lf 7896161321232462676012) (lf 13691846853) (lf 13691846853)) (node (lf 8523603999) (lf 15972810785) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 945846087204503578) (lf 3490065) (lf 3490065)))) (node (node (node (lf 43433863553039) (lf 3162439) (lf 137450899849266) (lf 43433863553039)) (node (lf 100617462112403) (lf 8043537106642709839900) (lf 100617462112403) (lf 100617462112403)) (node (lf 5302214671) (lf 8855365006862502707272) (lf 5302214671) (lf 5302214671)) (node (lf 138554371571884) (lf 9076707886164538376200) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 118208171548823) (lf 3178869) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 9298239962830412316700) (lf 3825655833) (lf 3825655833)) (node (lf 64327135158293) (lf 1098966828892192776) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672183) (lf 1107963581577773070) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 105014031999119) (lf 9371657637358869921808) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325111) (lf 9298140884738121613342) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 141301337702426) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243729007) (lf 1107983372787269652) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1417261) (lf 6715371531134182948888) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 7600959373956556062766) (lf 128107132035269) (lf 128107132035269)) (node (lf 1056861) (lf 1071964474259128388) (lf 1056861) (lf 1056861)) (node (lf 3473689) (lf 16509747226) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1188989885655154697) (lf 3211559) (lf 91270471270436) (lf 1188989885655154697)) (node (lf 61026184060967) (lf 7379535382582227583000) (lf 61026184060967) (lf 61026184060967)) (node (lf 7181295691) (lf 9372026949020989390894) (lf 7181295691) (lf 7181295691)) (node (lf 9445732885817342951584) (lf 1044912088490803208) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 44531361898509) (lf 3195219) (lf 135254024044626) (lf 44531361898509)) (node (lf 134702322573477) (lf 7822239228152575868956) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978771065200782) (lf 9298122896727891165262) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 17114718383) (lf 7748308127873434304524) (lf 17114718383) (lf 17114718383))) (node (node (lf 972878685320454294) (lf 3342715) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 67624059232283) (lf 8043564129339985739806) (lf 67624059232283) (lf 67624059232283)) (node (lf 7986667603) (lf 1157515273717448718) (lf 7986667603) (lf 7986667603)) (node (lf 9445854497302006923448) (lf 1044942875219492878) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 160532187676709) (lf 8043618164838932889616) (lf 160532187676709) (lf 160532187676709)) (node (lf 1056817) (lf 8043618178033072422952) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 17248337958) (lf 6241869909) (lf 6241869909)) (node (lf 1056881) (lf 90170020102166) (lf 1056881) (lf 1056881)))) (node (node (node (lf 122893) (lf 3162419) (lf 8781559996377811468324) (lf 122893)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 8855364996966898057270) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803241) (lf 9127018504) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850312) (lf 3473755) (lf 137455463252086) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 7822320292945868685340) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448465) (lf 9372081014206750490710) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 134149814779916) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 51129237069845) (lf 5829855753602429288464) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094124061) (lf 8855274911780210950174) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101206) (lf 1056788) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139654890217690) (lf 91262015455252) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 819750800968704134) (lf 9298239956233342550032) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2105505) (lf 8855401018067335692328) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 13556596769) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 134150485868566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 95118293082253) (lf 3408193) (lf 8707745999584586399782) (lf 95118293082253)) (node (lf 11879686289) (lf 8043492070646436053020) (lf 11879686289) (lf 11879686289)) (node (lf 130306960629901) (lf 8043708259921224646714) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930605) (lf 15570370568) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 3178861) (lf 1126035162343096438) (lf 30238650343447)) (node (lf 135801968418967) (lf 8043735265026314502172) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410953375891) (lf 1157507576733286408) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982617780) (lf 82472901722126) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870935) (lf 7822122127965194256400) (lf 34636696870935) (lf 34636696870935)) (node (lf 9298010295745849426076) (lf 9371873817837565493278) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14564384921) (lf 1062938032812687382) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792886373586534460) (lf 11945787412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104447402121) (lf 6198817661073102192664) (lf 128104447402121) (lf 128104447402121)) (node (lf 179226167328840) (lf 9372080991117006307372) (lf 179226167328840) (lf 179226167328840)) (node (lf 14967070879) (lf 17248977012) (lf 14967070879) (lf 14967070879)) (node (lf 3227925) (lf 909818389160312858) (lf 3227925) (lf 3227925)))) (node (node (node (lf 43433863667727) (lf 3293511) (lf 129755526299716) (lf 43433863667727)) (node (lf 102266662445202) (lf 7895981168451274506268) (lf 102266662445202) (lf 102266662445202)) (node (lf 7449862223) (lf 9298113886230101524552) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574767) (lf 5534662810227242549260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 3211639) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639541) (lf 6715371534432717832222) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 1157562552315494408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783959) (lf 6567788565847425204238) (lf 17114783959) (lf 17114783959))) (node (node (lf 999903581619609750) (lf 7822176171160722800656) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819292335) (lf 9372062969021915398174) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694811) (lf 141304022384666) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711704186097745982) (lf 1071967769371164692) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11068316686594672459788) (lf 9297915701458217795608) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128106595131529) (lf 9371864819434403758126) (lf 128106595131529) (lf 128106595131529)) (node (lf 663585) (lf 1157555960211685458) (lf 663585) (lf 663585)) (node (lf 3440925) (lf 945853783786012698) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p36421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c031899d1b27094c6c0c4b7016106663d087a518aa1e9c3d186170c2219c40cc8d810a9e154c6258c3907a214426c7c253096e1aba6c5c3450ebd36060cc87a70f4619c433987a10c220efc1d98d811b16055e0ab8aa89b17194c3d087a518aa1e9c62987a318ae1e5c30b83bf077216bc1a5875f17da248c1cc8303060a1ed45cd8a1d11d6048c3578033096630e26c0c7a10f4a31543d18c570c2e184436186c521f52fb61a585af0e1e1d7c4848873924a248a0ccc7a70f4619c433986530f421e9462a8c5318ae1e5c30883bf076606645cd830304a221cc5f6870f1212242c3da87b7124623b435785f5096e1d7c4ce834b00c6475a5f6c7a10f4a31542a4854f0aae313c6258a1d09b6476c001487383321e9c3d186710f421e9462a8c570c2e184436186c5189614641e8881d8c8a373a3d9c7af133a00543d8c12314391ebe30d83bf077a018c06043c7878e1ea643a82a7a1ce067a0ccc7a70f4619c4218867303ee1e941dc83b303820a9c36b86d909d2142c14181a1054a031c14083190f66189c312862303320ef41dc83b3075636046c98d8f11461ebc6ca41998332204c40c87a90f62207443983cf036236823d9cd8b1be61ecc0cc49179032207e4618872854f1e8415387a70f4619cc1dc83b317da206e8f38c288f67206c3d983ce8f5f06c4326881f10461eac3d7891712061cd437891eb8ade146c2734bed8f421e9462a8c390aa61e9c62984b30f46194c62b8797077a0eac36382ff1c0a1c3c3138623121636ac70787b711da1abc10f823517d90a9e31d87a10f4e1e8c339867123da1e9462a8c57077238143638c29054e031c8f551ed8f4a1e8c30d86170dae0f4431d8404a3d71e9c3d183bd077219cc0d081f50056000a8f4c90d124d479e0d082aea3cb1ef43fd51e3834207b28f0c3cb10d7188443591df922a234a8eec7a70f4619ca8edc617077e0ee408f80070245476630883bf076605628ebc159155147561d983ab11460cca8e9c7a70f4619c23e0c9150f81456689681b2904f209c8ac83e4a3a30a440cf51cf8f42179c30f51cd8c7e1c828e5c25d034207aa8ddc4c1237547261d586090301471e300877d232a23128e2c357238706440aa492f925e24c449051c189c616528dfc07700ea27828dec255042d46ee1e88406a37315842894b478976176c8d88b470c3e10948dbc56107b51b063d384c70d8146d61e885b908c546ce3d386c0a36316c42d983daa35f279c0398a06a35b217c1d04bf781ca284a5a3c4bb09312c665a3807700ea2c625a3cb4700e62fda8cbd197074146ae0d081f4a2431ef446847e9a2421fa28d4c7b71215469e30087fd124a231a5c1cb9b06e62e0a8d2c9251065468e0db8232a34306442e0815780ca055a8cfc925115523363dd88cd0c0146761a4919b8b56198c101843f106e225e4678896a33320d44788928a32f21748cac931125d464e2128594a32324643f4518f8ace1c7a8c6c4cd0191462e19682d704f5462619682d70501461e32187209b2f09741aa81a1042536566ca8d97078146160c9917d0c2e0f028c1c14f052a1ffc425c90d10950a9e0d08355054d46061aa825d078104760c9811ca2ff16fc3b94db59b6e36d41e04d9b9b36367c1e04d418c963da269ecd3d1a820f028bec193024105f60c7837b02f9452e8a5881e8f031e642e7878090ab24c442a517b8f321e028bcc9250ff945de1d088ef11e2218a8bac92511d545ce45091719202246a45ac93111692266498889891bf245446f516fa25a06ba8b6c8d50c4145ae41187eb91ce1faa8b4c2211a51459e3d387a30f42308c60f865d17fd45963088609018e165a8b1c61b077e0ef403180bc90ff230c43f5161800a0242451c8a322bf188c6e747b38f6621d28aec7b3104d456e41383e722b31ecc44051578f5621e41f35155800e00e28a9c51f22a30f9c8a7c4d7229b21e48a5c919113d228e3d187a111461cfa8a4c6470c4143ee2898c4aa1cf1ecc40d48a3a1f6228c6e448d988960f6a451c7a32252184430490fb0b2a15bc3d387a50c2e0efc1de83b311461b5c36c90fd09d20a0c0aa851111b2084c3398d8909aa343c6ea889d03fa1ea4409819e91b31e9c3d183bd0766112c338821500d9228e6ee8ddf0ade4524873862111b21ebc45184d509ee35028a4c7a70f4619c421884491b7a13cc8a3c4d5228b0f3c8a1d0f9113945061dc83b305511f6e48a87daa27f1a2433f8c3ea27b0afc28f9126a277001c001513984e2449426a51379186229289ad1310c4144ce31084d522632364897c8e7114544b6310881f12322352895c4490ce144a63d187a107660eac1978740a24f135c1399125914a230c4225123844206ca87dc59321f5448648c8840a23f0afc881c621220609ca88ec7a70f4a186c30b84070c89446e09d80daa23309bc42091178f56207c0d851158a161b5a889c2bf04e5444646c8620a21f2454409510da212442e8818620a2130a24138510785164416310827122072364421c8e7108544060598005012543fe3748c20a1fb1e943d1829f0db143ee6b980491b8522464618890911f1eb444750f9922a21aa87bc0c321eb002c00150f3800a000a878c8d521df246443c47ad8f5a43b646b8620a1d7240446b50e99232207a873c6471ba9439625982510d59438e30d86170809) (ReplayFast.packedGroup 6 0x186c30483bf077a0eac0cc86a903062dc45be84db04a2094c5878977017e009c00146a98c2e184428987a70f421aa45b88b7d09b6091c1298b2312ee221604180028d53185c308851907861e9c3d287a107ea221c3dc890f0d52331412382531842021c4e146a98c2e18243d387a10f2e1c3c38686e10d5214fc65e46a98f461e84123824d04a2094c35486c7138a206e0438c228d531e841dc83b30d52021c4c9898923ce261a354c7a107720ecc5f08bcb23ce2e3a0ccc3c302da1e9c3d0879716fa0fd43578885121a23b20b6c609077e0eac0bf4157877a0ee487981f280cb1e9c3d287a30f421e5c30b861118ae314c62a8157187212cc2a986a9103601945e7824d0cbe1abc47687b7110a06640b683f48333066402687a11bbe28740ab8c390c360efc1de8013002e03044ce41998f421e9c6298157187212cc3d28c550f46315c0328bcf0cbe1e5c12686af11d61ed4419881b033238243638c2906920ee41d98203032e0aba032c7a110361e9c62987a518aa055c0cc87a318ae0ee41d98da10d8e30a40328c3b0cba380415787af8f4e1e940d0864482db0f0c28c40658f421e9462a8ddf143a0c140c581571872154c3d38c5309661ebc5cd806500c62aa44ce82531b021f4c3ea87b70f721fd443188cb02da045a5cdc7af0f421e9462a87a318ae36843638c291bbe287418287a718a6055c61c85530966066430d8611077a0ecc23382190786065c0d083f51736222c12881d123f31ef44184da18f421e9462a8ddf143a0c1440d87a718a6055c61c8553096606643d18c570f2e186c3088e090e1e19744878c3b0f72221c3d783f51b420f0c23347af8f42377c50e81571872004c00b87af1339377e40d8ddf10361e843d28c550f46315c1dc83b30d8e30a48f9d1d7055147c60f481a490371e843d38c530f4a055c61c84b30f46315c3cb86110d861b6440d8bcf049a197c1a486af11d61ed4491875f0b5e4714554481b90361e943d187a702ae1b643228199077a0ecc8f6c1a10429368602687a10f4e314c3d28c5502ae30e42a984b30f2e0c14387890b0f6e36840c587d31552017c4ce82530161368602687a10f4e314c3d28c5502ae30e42a987a318ae1e5c5f68da10cba26740318c3aa3af185c1df83b9023e476c88ec0c30005206e3d087a718a61e8c62b81990f4a31540ab8c391c02197461d865f179e1b0c2a98617077e0ee41d9881b009a018c032899d1552368436c8303060a2e6c50e81a10246047c1528d95818644ea40dc7a10f4e314c3d18c570332380432f8bcf077a0ecc10b46a98f421e9462a87a318ae312c36290fb1bbd055e88e83c30f421e9c6298157187612bc3d18c570cba16ac3d28c550f2e0ee41d986a9009a10fc44988950f6a1ee447589290d5e0e5c12682510ebe2f3c5cd86c30d8e206a354c7a102ae30ec35480130c360efc1de80c11b2a267288ec6a900261ece30b861b080d055e35480130c36185c0ab87b307a2447420747b38f421e9c629815717361aa400987a318ae185c1df83b923ae197c3d98bcea3af1e8c3d08c570f4a315462586c50332382487dc7a50f461b5a0abc19902ae18ec70047b187a214620abc6a9002606643d087a718a61e8c62b861b0c2e184432f91f1179e1ebc4ce815708ce01340328aa921f6312c3d891ed1b411ec635480130f421e9462a8617077e0ee42ab87b09b431e8c3d08c57069616bc3d38c53096e094c0c687a518aa1e5c1df8da0a1f71e8c3d08c57069616bc3d38c53096e094c0c687a518aa1e5c1df86c50a9e3686387890912161ed43db87fd0fa623240a680ad0c02059403891c9166d055e3d087a718a61e8c62b865f179e47c435480130f4a31543cb86170c220efc1dc83b307860f4462586c50a9e169c38789090f6a22ac2808123143a03340ab4d958f421e9c62987a318ae19740cc8d1500ae4764554416d81ba1e8c3d08c570f2e18241df83ab0b5e0d2c30083a102da05fc59b46a983321e843d28c550f4e314c3d18c570c36185c30883bf07721aa432f865d179e30ec8f891d71b42119c026806300ca2674554818d04a616bc1a58d810fa21ed43fe814d029e365428885490aae313c50e84db21f644ec08f51f18f421e9462a8617077e0ee418291f30f61475e3d087a518aa312c3d18c570d8a475c36b8cf8a3af1e843d28c551896153c3d18c570d8a1e5c387890f0f7220b448587b70fa61e9c62986a90cba30ec32f8bcf0332186c30883bd0766475c6c0846704320ffc0cb8e0503a21b7c0d08b9a9b030134031899d031a3602354c1990f421e9462a87a718a61e8c62b879719e238041ff91d70d5223b43db890b23e647c462586c50a9e1c3a8f8c7a10f4a31540cc8cf123e638041ff8df507d213a48f8854923ef0f941e691f5a1f221da8f9c303060a2e6c0198a1ca3e306646788e0107fe1e843d38c5323ae1aa447687b712161e9462a87970c2e18448f7c70f23db1b0c28c46a983321e843d38c530f2e186c30886090d5e1aa425784a9096e19ec61d8c43133a119c059849ea3af09441298b9b0062267287dc617077e0ee40914da183321e843d38c530f46315c1e88c3b0cba33c41ff8e009b2b06643d087a518aa1e9c62987a318ae1e5c30d86170c220efc1d9851902aa1b0c554870f17da04ec485865f0cba1edc5e78c3b0fa6)) (q (ReplayFast.packedGroup 6 0x37be3da883303fd377e0c58119016236ae3fa890d0fa536963d387a10c2e18241dc83ab0a7e0bbc65e80e300c936862c08cc091631eec4584d918f421e9c30d83bd077e02fc4e086170c1212ac25a84b11952321c0b484990896101a6c6d1db1b02000c3d387a10f4a33140778be101e603c40618b7d15f232f403287070dce35f409391d518e1214e3de88529b1724c44264d81877e0ee430b811e9af7062409485cb234e05326b0c9111a5f233c3fc4cff848e1aba678c00d000533461a5814e894b1e9c3d084af094a32a2648c6c71b152a6654c8df2991f31544624c8d8fea243446447b98f721f52639c8e918ab24c44034c3ba3d222b261cc1191736053a616c6f11843210447fc91911fd2ffe191910297a7075c0d34a9987de33ba1efc7a70f461e841ef8a99198d2f2e6f78e0b07720eac61d4bab818227025b4c6e719792d5e3d287a30f4233243738cbe959f180438791a911912a663308bde935b308c3408caa87bf1e9c3d083de8eab1e9c3d286450f42292c5e38c87003633ba1efc65d0cc62f72111c6e71ad505a611191d30f421e9c64787a3192605a432f8a9917a505a68e981691bde088c6c687a107be30b41438d4a87bf0ee41d982a482d3474c1118d8d07be1e943d187551796382436c86d7050613a40b481c1135a37d4516c3ff07ad26b61e788d5922e06720b4d1d307be1d541118bcb1c121e943d186d702d21e9c30b86110c8a0ffc424c511105b031c001475582d244748e98cf10f420ef41dc83b3075635848c28a2d0226352a0b4c8490eaa003c00681688eab474c67882231b1a1e841de83b9105905a63d387a1191e186c1de83bf017e26b41298797096e1abc47787b91196218c47687b71216474c6978cd10f4a32443d18c930c120ee41d983ab1ac246140c18a2d16ae155c182816b02d21c3c3008755074121268e987a10c120efc1d58007000a3584697818316ae05746bd482d83d636940e38baa8f571ef43ec4655877a088c3d091d30f46324c3d38c8f076608645e9865f1ba90f7e11183df23a62a621efd1d30f421e8c64987a7191e2f4c32f8e00868b0f7c149d0f10c41088e6e787a10f46324c3d38c8f23a6188c6ea86550c4223543d588790f420eac31383bd046a2ffc3d387a5044619141f48c8f07c61a046ee4223844601340cb87a10f4a32443d18c930f4e323c3cb882d18e6154c2598acf17a6068461686c7068a0bfc38789090f6a2124149898918723812567c24d0cbe0d2410186af22ea20ca416c223009a065c3d087a319261e9c6478acf002600c44d6818d04a612dc05887d10f6a20cc4168c2d03422f4c32f8349040520b63d08acf006628b401889ad0f4a32443d18c930d8e20b2567c22323a61e843d28c910f46324c3d38c8f0c36185c30883bf077a0ee41d98acf0d861b1c3628c2d191a06845e9865f19e2048c28982a91a9628b4063811300d6000c6b0800b017d2b3e111804d032e1e943d08c910f46324c30b83bf07722f84567806d0b5e0d2c0d08c2d05fe30840658b68984306248c14be1877e18441d98154905b1e8430883bf076620b40658155159d2f3e3cb897792121c3a416c7a50f4232442ab82ff0f46324c1a287a7191e12dc129818d044601340cb87970c120efc1d5829510921ed43e887f310be02b408a83a100e203740b4818316ad00ae30d861700561032414c61b077e0ef401880c084471e8430883bf0766088c4bb8159159d088e4148c210f42474c3d28c910f46324c3d3861b0c2e18441df83bd07722eac32282230d8a323428c83ff0182048c4d68a2d002a33c4451874b19fd088e61087a70f4a188c3d08c9117560c0c3228627032e088a414cc210c4e1e840cb87a519221e9c30883bf07661b0c0ac8acf12ee2eac32286230606088e3d087a319260ecc30883bf02b22b3c1a585af0312185c1dc882d135a088c0098bce84471e9c3d08c8f096e09443d18c930f2e0ef41d581d1105220ac3da87b712461f4c43088ed0ebe02bc1d086ad00e2088c11d9166905b1e9c3d08c8f04a21e9464887970c360efc1de80c1002600bc0e88a2d105a155c3dc890f0e1d25de3d08be1185a30848e987a319261e9c647861b077e0ef40d081e917a603044bb89ac97c3474c3d287a119221e8c64982830d8e2f8436c8e08987730a46d24be18f421e8c64991d30f4e323c1de83b317c130e613483b90756189c3128dab1c2230a617482bf00c930861d991d3077a1e843d38c8f0f46324c7008be18cbe085c5e948d391a618825e7c01516d12f2e3d287a119221e8c64983b907661b0c36382af18592e6e3fe89250fe52dfe3dc88ee96d3048c5164b2787720ecc58bc6c3055d2c3e1dc83b3055d2a661de83b3042925de09c81f70cbe01540378d1483331e9c3d28e051b2207a4322416d81ba019406f86a905ee1e9c3d287a30f421e5c30883bf07660664361816d17022df45bf8bed0e1e299c48581590f6e23b4357824d04a62c5c02f89769387001401d499d8e1e0fd4487899391e2221a4c4c7a50f461b620ccc0dd00ca037c35480e3033205b41f487a70f4a1e8c3d083b907662e045bf8b690d8a033c67c8e05164e19140f482ae82db03740b64987819e033454c46a98f4e1e8430483bf075612cc25a84a716fa270465480890305066630b86110a32144c17b87a70f42) (ReplayFast.packedGroup 6 0x1c2a07dc3bf0772185c09191db0f421e943d38cc50a92231c3d18cc70b5e06243cb8033190e12d430085d116fa03bc00140a18f421e9c42f87a3198e0d2c0c487a5198a1e5c07b80fb16fa019417c836d07421e843d3809d185e20240c4802b0f4a186c30b83bf077a0ee409180a102e2270401680bd0c8a01c46a48d13027605ba0b8c02b0f4e1e84127824b178e365c5ee40a18f4e1e8401780331382093c5e3409d90be20243f987a30f421e9c663834b031200ac3d28cc50f2e186c1df83bd05fe06f452581710bde15242a98cbd190e360407b80fb16fa01941b683a102ea01c405e89c101421e9c3d0861707720e44127809d178e05d40198b7d01ee45f2050c7a10f4e1e9466281710aa6321c2a48cbd0bde1fcc0de8a4b05fe217c40487a3198e0d2c0c4802b0f2e341407b80fb16fa01941b683a102ea093c0508bc70066335a0b8c7a10f4e1e9466282ff0f46331c3638bce81eb1e5c387409f918e20243d187a10f4e331c2d7818900561e9466287970c360efc1de86e700ca03d45be85d10c0205c4038809f017a2702079c7a10f4a1e9c66280f301e232f43738064837b0bfc0c4855701960452015c7a30f421e9c66387a5198a01346c68a4b0316155c18281bd185e00ac5f0898680571e8c3d087a7198e1e9466281bd185e1b1c3df8b7d1b1a292c1828557009a1e5c1dc83ab01ba037c032802b05d61b8438589090f6a1ff41118be115f1088e0c585af01963342015c7a70f42363452587bf16fa038465e80dd103a00ac30b86090c5a20b429d41bd8f421e9c40e802b1b1a292c111862d037a43f400180c3018e09dc66f8b6900c906f611187a10f4e1efc5be802b1b1a292c2528003018609dc0de8d66894b088c3d087a700561e8c66387a5198a185c30886c5196e20b42894223903a189c111861b1afa185c2068d91044600ac6c683b9076600d48a080b3054a369411187a10f4e1efc5be881d0f4a33146c68a4b0aae01343d18cc70f2e186c3088609034a017c8b18af902d216bc1a5862b093e10ac25285951af633026c8c22321c635f261cc18b187135f60158d8d00761d52111c7a10f4e20741dc83b3054a0aa40cb862703ae06845ee8d7d1b22088a5b4c7a10f4a1e9c66286170c1235ac29d8b689b4b1e943d1911484471e843d387bf16fa3634525806501be207401587a5198a1e8c30b86090c5a1b5c2858537197a04341114d918f461e843d38cc706921efc5be881d0f4a33146c68a4b060a062c0268797036a307c1b88241074237bc42f4d7d8f421e9c30d8617081e2a6464347f5921a1fd23dfc02b0f7e000c690c609077e0eac061817e8f7f00ac1dc83ab0f7e348417580fd00053486316881c8f7f019401587bf0005261e57c85af019633445cd811492ef21841d0484d99f2044c6a647bf8f421e943d38cc50c120efc1d587bf0dce32f407f817e8f7f18241df83ab02fe037440e81ab0f421e943d38cc51b1a292c18285570f46331c3cb8611077e0ecc1d5898702aa1b0c57c870b0b5e0d2c48389090f7e1ed44268923059a1d6c1b18723066631c240ec02b0f4e1e843d28cc5103a000c061897716fa03f407f8065197a1c1c3738d7d1be2228c8ea8e15064631c24bbc7a10f4e207401580031b1a292c4c386c30f4a331418285570f2e34843da89769a431e8c3d087a7198e0ecc40e802b000618441df815515f20d2c2d78d8d1496261c36180c5031601343cb86090ffa248c0a6875b02521c8c4c4c5971981261e3d187a10f4e331c3d28cc50c2e18441df83b90766030c06282a90a2605546178cb7130e1b1c6a6481d80561e843d38d8d149618241df83b907660eac6ac8003131234846c8881d055136463d387a50f461e8430b860907720eac87e82e70dae01940718cbd09b614e2690c7a70f4a1e8c3d08c2f0db21e8c3d087a7198e1e9466286c70c220efc1d98d2093131e843d38d8d1496356401580030f46331c3d28cc50c220efc1d98cdf185e1b1c4c48d219a9a032c0aa8af8931336346ac87a10f4e292c01580031312337e3d387a10c120efc1dc83b307560a9440ec27700ca05fc06f8b7c837b037c0324081818e0aa2015c02b037a002c6ac87a10f4e00ac6c68a4b037a02045be8085195217540418c1f06e2003400580710f4a33141828557031601343d18cc70f2e18441df83b907660eac6d280df0dc2019438682e7120e24243df87b5100e1ff40b9815515f216bc0938cd118e2032c13a8c2e837b1e943d3861b077e0ef405f8029004e2072015c7a10f4e27040158609000a0eac1df800703062df40048d8d14960ef41198c1f00e6348468e91691b4a18a4699402b9b221e843d389c11b1a292c1de83b90056321c00b8cdf1c02188c0de81f29c0333643d387a10c36182424f8cf5090632a266fc001001600340ab8cdf0c4a3692015c02b1b2137ce1de83ab234536463d087a713823634525818b009a2f1c00a824f1be638043db87d3016202a40388d909c03093c00a87a10f4a1e9c66283050aae062c3cb87f51056242c08b80dd039e1c340d586e11b4937ce3d087a713822f1c1278d8d149600543d28cc5060a155c0c5804d0f2e00140038009007a37cc05887d30f6e1fd448581171b4a1b843864df38f421e9c30d86170c1212c425581691952126424f844b0c461012015c63b0055))) (q (q (ReplayFast.packedGroup 6 0x32dc0ff80f5029a02840b7816881431e8c3d087a7198e16bc1a5801302e232dc0ff839114961e946628557060a0bfc30b86110a26032c61783b907660aa40638519055e062407a814d0056186c1df83bd07a202844e090f3017903d63d087a7002605c465b839114961e8c66385af069607fc3d28cc50aae0c1417f80cb185e027c04e80dd00561e5c30d86170c220ee41d987fd10061ed43dd8883125603d436185130a320aa41e181570caa0f442328c870ca605b43ae827518e21cac66084d9197a038435483f482af00ac2188157066605be8e9816e866710c48e98d1482af0ecc01583bd0ca6055a07ac7fd0f6a24243d087a70722292c3d28cc50aae0c1407a42ff83120bfa0ffc09d01ba1e9c3d086170c120efc1dc83ab02fe2df409481ff198105c604f809d01ba1e8c3d087a7198e0d2c2d787a5198a1e5c30b86110c120efc1dc83ab0d8a153c199817f16fa04a466085990b2a1c8c266875b124e1edc45684ff019a05c2199c7a10f4a1e9c66287a3198e027406e834b0b5e185c1df83b902e2153c0c48305019a0bfe08c8b9b029503ce17c836b0741027e04e80dd00561e9c3d187a10c120efc1d5817f16fa027c66081290b96341c1c88a4b01be019407980cb185e0bfc39f8d7e85ff1e8c3d087a7198e0ecc1d587230e5631c413a833281e71e843d287a7198a0c142ab87a3198e0d2c2d7818900561e5c30d83bf077a052c3fe87b50fe6231c08c8601002602945d5409f813a03743d087a70c2e0efc1dc81710f421e9c04f80f3196e033469c409f8f421e9c1d58609013a03741df817f16fa0ecc0b0812718e20bfc65b83911496033404f872306690e4604e80dd1b010bfe3d087a7013a03741df8617077207fe0798171823e292a079c7a10f4e0eac304809d01ba0efc0bf8b7d0c2e038406f8cbd00ca1364382853a813f1e8c3d087a7198e0d2c2d7818900561e9466287970c360efc1de86c50a9e1d6c491892712561ed43db87bb0fe6231c45688030c02140466884370caa109465484ab094e270464380c1105200bc0098bc714960c0c08c409d8f461e843d38cc7069616bc3d28cc50f2e0ee41d9809d0f6a248c04f80f30ca632443af8b17185d03ce0158d0f01e61e843d3802b07660ef404f821917ba07f46c440f38f421e9c04f809d0f6a248c3d18cc7069616bc3d28cc50f2e32443af8b27185d027e3d187a7013e19c43d387a10f46331c3d28cc5069602743da89230b5e1e5c04f86530ebe1b1465b86c301e6185c30887b0813f03cc04f809d0f6a22ac3d187a10f4e331c2d7802b0f4a331430d8611077a0ecc0b8846707860f4465b86c50a9e14040668a4b0066085c0d2417182d200ac1de83b302de055c68a416f80561e9c3d083bd0766016c0b84157842e0f7a079c09d0f6a248c45587a30f421e9c663834b0b5e00ac3d28cc50f2e186c3088c870aa603cc65b86c50ebe194c1ec846702d20f141ef8df90a021b7c0d0816e81e71e843d380f302de055c61780cb1b1a292a0b8c21717b905be01587a70f4a1914689813b1af1055e04f8197013a1ed449188330f461e843d38cc7069616bc01587970c3618440d081d703d22f740b781570d8643f43ad875f0ca60f7c32a84670a161c8c3d187a10f4e331c308860907660eac1988c710e5626220abc6170c220ee41d982a90a26031c0ab416f8f461e843d38cc7069600ac30d83bf077a02f44e08055049607fa07dc53505be1c1a079c3bd07720ecc1d58d3c81431e9c3d0809900aa2f740d0803923b600f204fc09d0f6a1e8c3d087a7198e1e94662816f0d861b1c61780f301f61e843d3809d0f6a028404f8cb681e71e9c3d080a1196e186c1de83bf005603044e088930f46331c2d786170c220ee407981230a32292c1e183d102d2015c2588171087d05be3d387a1013a1ed40508cb712461ff43d18cc7069616bc3cb875f0ca605bc04f80f282e30f7c66b81a1002a2f1a079c7a10f4e0efc1dc86170246292c0658c2f0c360ef401580c11382321c3aa80f3034201545ee416f8f421e9c30d83bd077e00ac06089c10f46331c2d781890c22334402b865508ce0f4407dcc870f421e9c30d83bd077e00ac06089c10c2e0ee40918cdb002e292a050c7a10f4e186c1de83bf005603044e0892311561ff43d18cc7069616bc0c487a5198a1e5c30886c50a9e1d7c32980a119a2140402b83c308ce1952050c7a70f42185c1df83b9019a0282079c7a10f4e186c1de83bf005603044e086170772335c00b80a18246292a04fc7a10f4e186c1de83bf005603044e0809d0f6a224c3fe87a3198e0d2c2d781890c2218243d983c307a205a402b84b1029a10ec45184111a3216646d0409d8f461e843d38cc70696062401587a5198a1e5c30d86170c220efc1de87f312120274617809f1496155c1828117022a004c06680c1196e270400a8017178e321c050819703422f7402a91ef04960f0c1e881690962466a050c79707720ecc0b7409f8c2e0efc1dc811f121200ac3d087a50f4e33143cb861b077e0ef40508cbd0a9203cc4e080c1005a00bc5e386450606344c6a4870d0276027a079c7a10f4a1e9c66280a1197a03cc18180fb178d03ce3d087a7013a30bc0508cbd121203ca0b7c2af0d861c3a079d1db07721e843d287a7198a15243cb83b30006475c07982a90d86) (ReplayFast.packedGroup 6 0x243c488890d11e2233c46488870ff218041fa811909f60f0c0aac519197103ce24f823b0f461e84655802b18461a043d187a119561e9c61186a500ee34ca041c8f30053233c3eb40278f461e843d28cc900561e5c3618dcf01e6476c526818b060a155c387890b121a1f4c4768155009a020c01389c504a612dc35680b10cf600545e48029195637cc21d40298c36182424f40278f4e1e941df861b077a02fc01480270c89020e0aa804d0f461e843d28cc90d8603cc8ed8a4d060a1e5c2ab870f1216243447687d3031600ac0388159138a020c0428c231956091c25486810d59056612984b7015905563d187a10f4a332436180f323b6293418287970aae1c3c485890d0fa6062c01583bf0c2e18441dc83b302b22bec0aa89c504a612dc0b881bd00e2003405680af00aa015c00b801517be324c6448bc9239646ec36f41bd80561e843d180f302aa271412987970f4a332436191db149a0c142ab870f1216243447684b70d5a19ec30d8609077a0eac0de82ff001e127c11d89ac88771a0461142ff85fe026c68d81131a390bfe68081131a0906f63d087a301e605544e28171005612dc1d98611077e056457d87a519921b0c8ed8a4d060a1e5c2ab870f1222233c3fc890b121a23240c586090756336466b8cdb022e051c06e8601030605ac5c041718056094c3cb87a30f421e9466486c301e6476c52683050aae1c3c485890d11da12dc356867b0fa6062c1df861b0c120ef41d580130012001c00280af0306127c11d8b81195601fc6114155877e186c1de80c1000a02f2079cdcf0d861e8c3d087a519921e5c1df86170c2218241dc83b3075603cc009862702e2056457d818902aa293418285570e1e244446787f9022e0374312853f05de0bfa0aac7a30c220efc6e780f302aa0ffc3d28617077206f20b8cdcf01e605541ff87a30f421e941df86170c220ee40b88a4d037b047c36b8511018a000a0b8c04d01e6004c36187a30f421e94664802b0f2e062c18285570e1e242c48687d302e2364c4e241718f461e843d28cc90aae0c14079801303161b0c6e787970e1e244446787f9022e03741df86170c120eac05981831702189407081578a7e32fa0aacdcf01e6189c36187a30f421e94664802b0f4e1e5c30d8609077a0ee41d983ab19121914259855303d2188c36c82a502aa475c5268037060a02cc387849f0476242c6558c23121a1a0412388ed0d5905561d98dcf01e61e9c3d2864503d21e8c3d083bf0c220ef40ac8afb02aa293401689c504261e8c3d08bdf00aa343a0aac3b30772373c07987a70f4a19140f487a30db20a9487d87a11912004c3618cc900561e5c30b8611060a0e441e1884881e7186c30b80f3080e1e8c3d087a519920efc1dc8617024629342ab83050d861e5c3878911119e1fe40c5815701ba045c079890b121a232448489251126186c30883bd07660f0c6d2817107a2324c0aa815901822bec4e281bd002a015c6188bc91b2e02920aac02b095e1e8c3d08797077e184430483b3009a055457d85ad0c0210ec2088595198615cc2bb8d7682e31e8c3d087970d860efc1dc8617024629343d28cc902ae03740b88611076632e429cc0cd07bf055457d415781e61e8c3d083bf0772185c0918a4d1b9e186c30483ab080e369429c862502ae315c1c6c62705dd09363d187a107720eac1c640f38f461e843d28cc90d860efc1dc8617024629341828dcf0f2e155c3878911119e1fe4485890d10c21e9c30483bd0756322432286250c4e1b640f591cb21fa2f7c8ee82e91796315c1ef8c9301e614fc0ab40f38f461e8462b802b049a1e946648a4d0aae0c140c58797077e186c30b8609077a037408b8017138a030405f806100062bec06283470a6e03cc40d810c8a4f1e8c3d0861b0c2e103c54c8c88894b18b429f443786060c145e4803314990e46259855313390e3617582fe86671c1c0ab42ff82ae315a0a4c18d00ea175405687cf0faa24c44788807100205cc1c6814883ff16bc668816f0ebd02963d387a3014a05a20abc7a30f422d5c0ab8cbe82e3062c1828557022a3584387414b8b5e0d2c3af814b02df24ac0b6c8cf1005055e0718d6a813b027457a8abb026a299a04ec09d168a04a463740f59ae637a41918db681431ef4408409fa2ee1aba04ec12f024e2de2015c7a70f4218441df83b3005602740ac8af8813b00ac3d087a70c360efc1de83b907660eac04e80dd014203048c289c11496027c0b4805719ae044c68040a58cf20f7c68a409f8f421e943d38cc5077a0eac1d983b9013a037405091851496186c1df802b0182270404f87a3198e029407a86c50d8e32dc61791b5190e1d5400b8cd700aa479c5ee40f5814a1e843d383bd07560ecc1dc809d01ba02848c2884d1495029630d802b013e184423184650ca61e843d287a7198a0ef41d583b30772027406e80a1230a292c1828557077e03044e087a3198e0d2c2d781890f2e185c30486c31b4a1d7c49187b5118e242438586e10a7632f429185271a2233a405286008143027c3d187a10f4e331c01587a5198a1e5c30d86110722292c2ab830501421b0c07a865508ca194c5f640f583121e8c3d087a7198e16bc1a5801302e232dc0ff80f5029a00ac1de83b300b62f7410b87a70f4610c433840a183121e8c3d087a7198e16bc1a5801302e2)) (q (ReplayFast.packedGroup 6 0xefc30883b3004e0014001808107bd009e3d187a1004e185c07f86110a3232e41df861b0772048c526805f15f603346a18cdb080e0fbc644405f804e1e843d1861701fe184428c8cb90f4a332405286c91862026c026861b0a4e101c64487af00be2f7c4e28061095d02963d087a3077e0ee430b8123149a009c07f86110a3232e41d985391a9901660198059000a1e8c3d0800323b22bec040c0ff004e1e8c3d086170c220ee41d985191972020406880cd186247cc52640818f461e84013861701fe184428c8cb90f4a33241dc83b31a9a350c36484f3186202046a240598f461e843d383bf0c360ef41d980c1138a048402c8671042d01663d087a319262f7c02c80a48243186c07f861108ce194c01587a10f46186c1de83bf0182271425b8253031a03fc01980710f2e185c2038c891b1e23cc46787d71b7a0fbc05740ff82aa000c1dc80330016003407f83ab024218941774157904e06c2090c7a10f460efc1dc80330016185c0028121149a03fc3d28c570666185c30486250a7d05560b580ff004e1e8c3d087a519920efc30b83b9076605546a683ff024629340ab8cb90d9230c415482770186348462b8d3701be2e020b5c0ff0f461e841df8617077205541ff8123149a055c65c80cd17c22bea0abc0270c2e184428980c709b60314312824c82ab03fc01387a30f420efc30b861107720f642898625018e136c062824d023e293207fcd490f421e8c07f8cb90f4a33240138e050d9230c4019861b0c2e0ee41d984f7055237f41ec80c70006001420640ff80661e8c3d080ff1a92000c002800b23b633bc6ae8113149903fe6a480271c0a1e8c3d086170c220ee41d98513018e0aa46f6828b1861026e01387a30f420efc30b861107720ecc157812302e214646188a4d1a9a033c65c405f8f421e8c1df83b90c2e048c52680270f4a3324015801701fe33e40de8cda8067017c3d087a30c360ef41df8033017e27140aa8d2d19de026c68941558f421e8c30d83bd077e00cc05f89c50c4e05aa02fc7a30f420efc30483ab00be06045c040f3889601a202fc7a30f422f8457d804d0c360ef41df8033017e27143d28cc90056185c1dc8123149a03cc1e180ff1912103402f80330f421e8c30d83bd077e02fc4e28cd900e601d417f8c2319561a8467a40ff8aae12dc129818d002e02c41fa87d910d2222a079c7a10f460efc1dc861702462934013861b0c22101c28c8c891972005c0668cda80bf005431d8bc880671e8c3d087a5199203fc21b80ff0332055c1ff83910f421e8c02f89c5031a004c07988cf0fae02bc0ef88f510d220c447788f1121e1e94664879702aa2f2401981e9149a155c0b8870e83bf00ac3cb82ff0d5905560e781ab02d503ce3d087a300be271407f815707fe0e440cc80130f4a33240158797105e23cc356867b01e606ac0ef8bc90606073a02fc0ff02ae0ffc0cc8013004e1e8c3d087a519920efc30d83bd017a00c4017804d17922934181818b0aae055424c8cb9095e2f7c02f8afb019a10ec08c83430ff230c44678b0f105e065c0e844af8f421e8c649802700561e9c0fb86610cf238246fa81bd1a95126601386170c2214620aac7a30f421e946648557009a009c30b861100c601845ef8afb068e055421dc0cd0b5230e21c8c013004e1e8c3d087a5199200ac1df861b0c2e18441de85f90bea12dc25789c5192602f4018802f00c601840268bc9149a2f7c57d8303068e30e4066815482af03fc0cc802b0f461e843cb83bf0c36185c30483bd1a5a101417f81570d5a12dc25484af138a32ac64980bd089612620abc0ff004e38140cc80130f461e843d28cc907720ecc47788f511e221a44188157149a00cc5e4830303a2065c6a482af052230c20abc7f7121e333c3d187a10f4a33243cb86170c120c142ab870d022e1b8429480dd02ad066601587a30f4209441298bc90062271207fc013004e1e8c3d087a5199200ac3cb8c890966154c07f8a4d033238146968d49037a0fd444488cf11e60bfc35690e504a62f2401689c485ff1e8c3d0861b0c1219ec241849f195506f601387a30f42185c30883c309fa05520ccc7a10f4603fc52687a50f4e19140ef802d138a05ae31180f38c3618241de83ab01e503fe0b580dd0f461e843d28cc91912154c01584b300261e9c3cb818b060a045c3fc87fb119e21a4488888b0e1e0fd41e180ff0c8a07a40b8c0270f461e843d28cc90c2e18441dc83b3055e146461886c9197103fe3d187a10f4a33243cb83051912154c009816b01ba062c08b87f9119e2444386802b09661fec43488d102e218040cc8525170232fc07f913a833334b40b28d7882e300ac3d187a1191212cc00987a51992154c06e818b060a045c3fd886911160fd41e187970ff2233c488870f004e185c30884f902a905ae3d187a11912004c01383bf0c120eac0c18b811b0229340b88e051a5a05ac6ae41718f421e8c6c08a4d1912004c3d387a50c8a07a40cc87a30f421e946648305004e00ac3cb86170c220ee41d982af186205c41c88d4d0786033c0aa41998f421e8c6c08a4d0c120eac1df81831702322400980270332353c0b58d1e82e31e8c3d0860907560efc0c18b81052234dc68d816b82d6061c3d187a10f4a33242a9802b0966009c3cb86170c22182418280e1197e14fc370870d1216) (q (ReplayFast.packedGroup 6 0x200e40187b490a310cc1e7484da26e134a424d0ef07c9211e8a284d28fd309bc3f480ea907b10cc1e5483b81860a0241cc57d09ad20d6355883396fe1efa418c6f109ae1dd42b78746886f12d421b41498956052202fc18b00bd07fe0c481fe8f431e6c5f641218f4204820a5c189029520be8df91ae8877154421d41558f360552415c79f19fd1e963d291cc90530c348c048278f4a461a387c79d0e1d1c363ce870c829b06240a6414f8312053a3bec7990ef91dfe3cc877e8ef71e643bd40a9831a02a2055c18d01551c2e3ce870a8eb31e6c3ac40b1831a02c2056c18d01591abe3cf86ae8233062c08c41158316045208bc18b022d1d6e3cd875a8ebf1e6c3af47578f361d5a3aec79b0eb91aae3cf86aa903b21a441e480590d2201240dc8cf1171204e4678888901f233c407481190b6211a3f7c85b0fdd1f9642d87e48f93216c3e447ed91861fb23f1c8c30fc51f1e46187c6900f23c444a480391e220ea3fec8f110691fee48688b68ff3243445647f7921a2142025c92500951f8649288568fb324c445e47d791ce23e23eac8e70fc11f3e48088e08f9b24043e647c392321f0a3e5c91511ed188646d86208c03234430047bf919618023dec8c90c011eee46386008f6f231430043a190ca0e823dac8630741012e3e5804a82e7061c0b940af831a02ba0bac18702e90ee632683b88f4712cc20543df8f420f7a0efc7a303bd1ece3d2918e881306542044033832600ca0acc18d02b11ec63cf8d8e8f5f15848dd47ad861a472a3d3c7a322fd03060ca80c0817f065405f40bd832a02f20a9c19102a505460c881508307063c0c1417f831e05fa35fc7a70d7d1af63d386bc8d771e9c35d41238326048a08fc193023d1dce3d187728e431e9439047958f421e5238fc7a50e3d1c763d2871c8e371e9438d4181831e06023c9c7a10f251e463d087908ee31e8c3b8476f8f461dba3b6c7a30ed91dae3d1876a8f2f16dc8e2465586b6468230dc1cf07422184304c90d105515de3a487448a930e84300912110cd13ee42e83a089f30e84434886689a302cc03544af81660242250c6212206236c46b88c31202229448d854909ad126e328864921190ef6059808e8773191c85943318a3e0cc21d9c62121d6239211ec4a10c0e126a11bc237074e08f21d5c64d0aed0cce4988838866315ec8a840fb8c9a1ddc1dc40f5a1de2102015c52907cd009e32a802b22520ecc1d58331004e457c3d786090c3601c424f83bd046603d42578bee8057009c8af87af0c12186c038849f0056031c1de83ab04661e8c3d083b309a21eb407d83350c4a0a0415884af1812301c5f783330e523852257c4af004d0cce3d187a11812301c5f783330e5218446d844d19146009c8af84d10c12186c038849f077a0eac11980fb0c4a377427c8de4877f002400140fb8c12186c0138071093e0efc8e4802b0f4a1e843178e030f2e35e427d815d01f635723d6c02b0f461e842c9873e8c2f239c48144db91ce2472199c7a50f4230243718c0480570ccc31684db077a0ccc31583ab004e01c411c86170c1218b429b861b093e12bc31586270056380a26dc7ad1bc90cce26d83328f2f120c70144d189061e5a199cde50c2e182429b802700e20ef41d5823322be1ebc3d683330562182430d802700e2127c3d387a50f461e846018c131832305c60a867d1b5237fc0d98477104a37ec461842f114a15bc26884e90d8a1b5c70747af9b3e08846ee47ad8a3e37223cbc4771bf51d5648c887907c51cd60cf86e78c42477c40946c98c8e4442356c57310f518468ad81b28ae7240447245398eee1cd21dcc73502d31eb448d406589ae44c48a4402b8f4e1e842b98c02804f228c29c915f1a52136c32a8ddd1bd237943bb87a1077a0ee41d983ab046a366c30886c900ca0ac417780c3004e05a46e4851f005505a61d983ab09ce109419a816880cb01941638d5901861ab2364c6170c12146c29b853f018e002c35682b102021bc404b890508d21aa2356c3b307560cd4140402b805630643788681120a1aa643f83e68cbb1cd48b984d682d30ee41d5842f22ca0a0487a82ee804f00ac01387a70f4619c40b4865d1ba919e689a84d68cc344b40d846558c4e373a308cde5077a0eac1dc83b31b3630a46da45778eee1a3a199c7a50f420cca2b9cca10cfe3272199c3330ae61b943718be68ae71e843d2833300ca1b9c60c45539232238a2a7c8dd0c41152637487348a73184430483b307560cd42cc8de91b8635cc2c0915f1bba370c3d187a10c36182424b84750a7232943948ca28a731e8c3d08c5f18c61c9c630452797a21ca45ed452580ea01dc58f44fb8f4e1e845af8b5d0cfe2c6a27ccd731b861e8430886091bd216642c087771949136e3128dce895f120c6ee44999632268221dc189019a0c0408c4437802e092c02a8dde88171e7c12886ae8813097c05e43df8bba1e521c8c5e30a6d0cce5f590ff18290c0e204861508150bfe26085b30c3d09363cf86ac83bf1b542dd876e837b1e8c18886d10e39066612f821682e3043c0848007061e048a0b5c0c709cd05561a5875c824317ac1c486250f2903fe301860708c903462ad85e10976187a052c00b011d026e3008c8f02e902060c4834700aa053a02fc3050aae01663008c8d022900ce2af811e804f016401987a30f42) (ReplayFast.packedGroup 6 0x45ce14f86dc91bf1d2c46f5167a2ce206440f83cb22d30fbc6725167876e0ec41dd83a91b0a366c46b8ce4a2cb0edc1dd81f5001207b28b1c7f512ed129630c860b0949457e06f8d54a29343e488783cd019e067266ac1950326070400a803d19a9450e06680cb11a9022e25f808aa283083c0d4513187de33d2894c57f09ad3cf601a803b09921022768ced102ba3cf24b9c97301be2532890c307034d447612984b7049936ae1828557022e15066d580ae8a7b1504302853ca22f01cc1b8817484af0c2412b81b503e51c2e182870aa22b001c0874101818e0404140817d82fa0dec0c085332229040606383810202060488ac5df09cd43fe2bf84d4a1fb112c1eb420d841a081c19b4205840a082c19b50fb89a643c68a183cc83bf0d640ef50eb8c5a1e52872c4930855438e29084d29c2b176c24f4e1188a2083c0354e0f871217ac0c04e0b8b6a1dc2638c3ef18e138263b886dc8117096404580bc9c0b177439e87909c07159c2b183d89c030e1c6374dff87061e426fec37d0f2137ee1ed842d07ae15842ed85b109760ce26d4c5d91b5137e63a586cc9beb32343ad4df38af613526f8c1a9061a06926f7c1e5034d37b62ac853e9bd3131c35f47c983ae3772010c7c9004137961f790c09bbb06941aa81a69bab41146e7c62720d91f263e488749b930fbc1e54c6f8bce31ba6e1c00903ba06fa6dec113004536de32181f49b6b0d7419b4db18b26139a6d4c55b05fd0d461a891c283070c246d24101870204042f281829b4b09741a783369b4313f41e64d9f832a064c00481d70069364e21883ce9b2314848a84d8f86b219a40ef83da9b1b19cc33a83590b7e1dba6c4c4bd0d36360612d86be9aff19dc33984c30d7d35f607683e71af71fbc4404d798ab235de2f083389ae70dec2ef817e9ad70a7c13d4d6781661344034835b86b6470a6aec6fb1219356637e890c9a9f157438f4d4d818a14d42714827862a209a6a5d1a504013526224842a9a8b0d7433787709a8715ac18b81229a730a7413d410d8ad6047a084c1090002043269bc593085934ce22e83d6968f16cc2dc84e4964f01b4034825f017d24063588674804f009c59348c5804e2312414c02712010bfe01382fe81a3009c068461f804e2d1a1e0c02710510ce6013861e866f009c1e042ad866e0e8c19c42ab855a0eb41554d2d8016046c68043e18a3e0f82694c56f08d210ba690c43108d210aa68fcce916ed2fd60948ab897e72fcc5fa872717e1347624381730142226a47dc6cd09aa44dc47d48d591aa0f3268dc46907c534662258a2c9a2b07040d34d138bae0dd48e34d1186ea1dfa687c4f3108d341e2eb83750a91341643583ce9627297406f89d49623294c07089ca95972b2c5aa812718b9293e5278b13025e2c42680c0b3006d33fe3dc880099f30d042a44cf58a520b1c0ab4cef960e2ebc03a898099d331b40938af299bf470c0374cdba21e0672447c88f084533668d487bc87670ecc1d54cd7a2223346421826e999f10c40364cc9a3320802662d12d224519763bb865c99872cec59480e313c52d163938b448dc7112c21543458dc60d12660c00903ae00ea46fc8df0ccd32f60eb81a499530a440ce4ca585620a0c13e4abb83822aea651c89307cd1ea63d483ca993b21fc1f14c9388620f2a648c221035d323e43583cc991b21cc3dd488d857a440a40ad11710291d563aa888c991311442154c87a3ea0f8a638c3e311df23bc43b4c6f8d461e52631c30b0e3d31860c687bf0f7a1ee43fa80af07320462618c5b10b3130be1ad821698530e140c04c15818a138a609c0970122301612c80c09807030c13f4bef8a3e0f9a175c30705d52fb66ae8d5b07812fae43991ac97cf01dc0574be1857e06c25efc2c703612f7628d8bdb89d2138a5e7c4e90d992f2e197874697570ebc1da82a89737097410b4b69858209ca5aec4fd079d2d5e0bf8096964f0d5412a83c096370afc1374b1785362222587c565023d2bd613086bc95770a0c0d34a99857e23b60d881c111da069a4e0c7530b4615224d6c3ef1c89236e29188da933b147c1f24993a32e1dfa4c4c30d03e5261e14f827c8d831b041328261034924c60f389258542069a491c4c50811247627e88509237031c14049198e8a1d041c183de922b1d1c39f83530ee52436185871c9217031c13f419b8796245c0cd42f189c2146c43c42ed85e20e94176490989d20f3a481c3f513261efa480c5890b1e187a47cc7450ee60e8c3ca48df91be234a47bc50b07b523c605a806691df43e41e548ed850609ba473c3e907a5239643f83e491c713dc26948b9858222e2470c3ff07b1237627484d491b70b1c07648d7838e066a468c293119f11d41f348cb858e06ca464d19101d920c640783a0858b185c41842b7858a0adc2a448c788622292462c3d907ae15642dc861e9187157438e48bd8ade135a45cc28904dd22de1f484e907b122b60e3916e91571bc43ba874091170fa444583d8914b13a41ed484d909a1882451c3d707b60fa4274889587ca224e8a684d2911713a42694889865609fa443c2a103aa069a441c28b04dd0f2687c83c890f7116c1ed487987b221a61f483e490cf0fbc1f24865886613d41e74863848e25da430c4f70516134c892826e90bf13d4423485d81860b74140485b869e085a42bc8cd1271))))) (q (q (q (ReplayFast.packedGroup 6 0x64430e83bb167a267c6368ab31442319c619879b0b5e0d2c072854b0ba20bdc1b68d5f0e96359438891b318d2094c25b8548814f1c8c30583a90f221b843c9861307621dc40c78185032615c42bf85790e4e1d344e6879b014e04a44b68cc31676152c3de87fb0a55029e3cd818f032604240ca8185032229544ac8a9b1562037c17b836d0a9614ac6af88bb116a1d3c8f284fb0f6e029c08b4727831e06444f141b58156184c1d887230ee2063c0c881b50e4e278e09a812f0e562992393c7230c160ea43c886e10f2606540c889d70e4e25b40948959096e12ac55a869715591c9e393874c93af063c0c88b4102522ada4e6c18f03222d0a4b6c195031e25b425b84ab167e1a5c59c474d831e06440c989cd0252278a393c5790ae20d160c28344863f056409d8114836b1c8c30583a901561e4437087930c260ec43b8818f032206d4191831f06421c9c3a6885795e2049c5ba474d8a4e1b840ca818503221e7418285570e1a241c48789131b162dfc27c874d068a215c09385d50ba205844b08ad515ce0b2c12286a30e062a0a42bc67b032a063c4ba911d048a2dcc34c8b1e8e9b19ec0ca818f0e9a049c4ba911d09562dcc34b8b5a8e9b19ec0ca819112c244742558aef0d2e2b52393c61307621c8c3b8818f03221c94579874d1ba51c9609385af16ed149e0c78191032627b409389d6868b1e74182855719b21c320dac67b032a063c0c2819103262cf44cf8c6d15662884635879b0b5e0c142ab870d121e24445bf911d18d21a5c62f85d509562332055c61307621c8c3b88195031e06140c8861d0776064c04e87990e5a1c9c59e899f18da2acc51085d70b5e06d41a2824b04a6093c122852718d22e7c5f98af5236618fc320869b18d6316462f8557002e12d403a87bf18c21ee409d80aa868b0644559861307621c8c3b88c6d0b5e0d2c0c78b3d0bae0dd40c98a21032a267c3cc81850c3a0eec42b83a109f224ec8bd8bf518d246cc1a28c6b0c7a316425a85550a910d160c88ab30c260ec4391877118da16bc392818f167a175c0c98a21032a267c3cc81850aae233425a84ab06892fd60c284f911ea065488e899e90af063c59e85d706ea064c5108195133e1e6430c83b7030a0c0417b830505fa2e7c6198c6b185620c463484b717ea1c7c8b286e10dfa31948bd8c670a8a215a5fac643049a31644798555119920c630e83bb0c7e46ca0dac61307621c8c3b8818f032202743968727156631b41a58b3d0bae0dd40ca899f0f3218741dd867b0d7a31a433f8253096e2fcc0c98a21032a267c0c78b3d030a0eec1d48235047201c44188c33036a2e7c00a8301015e1ee43da483181be0bdc41881748e5b063c0c8872d0e52347a393c18f03221c9c5a1cbf5168543ae140827f07060c1c177423b870e1a7c875823a9e6316dc8e14ed19da23cc28ccc5b706b5463e0c581870a4203a26d1c30f024715940914ceb99d6071c6d151878c461e528b2c3110da61c828b0c25f0181455e286850f06714546224842c8cb319643664e1186aa0a926fbc42d097210ba6f1c7610e8937362d984649b5b1a4c25e86be9b4f083c8a0845d1b1f19d46c786769af304bc1384d6989ea0f34438912f1a05358e36b83110db9354613f8307050110a6225842883070ddc0d48183034d345e25c8b4709ce35e42724d098a060f62681c4f509a9337619682db1235313e3ea8816989b35242ed842c96db0b4c14c827a80cb184c3058e11099a01942ca49738c3a184c23089729333455c44f406580ca10942348e110ade25cc66e8493133245440ca818f07760ea40c9851b0a42147c6818d17014a04241728234933301046b84973832a0644034453b89ea44e21c6c29f034d01960328dcc829306540c99165006d041e0ca818f07760ea404a8091001a08d2032c42b0862384426686190c1606540c883a90ade18944b9804d01e632246f181070a760e3431386230f2a019429184d7113e43bc8c890e9189e00ac30e83bb0d7a148c5b68195032219f46fb8da711960b1c46d885f048e2664550812502912db60c78193189a2db406f8a40989f063c0c98c4f16e2037c52240659abe358c8c7806499c3148c893438d876e0ea41c641078c4a384426686190c16063c0c98ce11c22189426686190c160edc0c783a9032634248c18537020e002c6924d098186189c1744ce18a6e04224b9ce11032a063c2b78cdd22c20254048821b001a25ca32ec64d0cb933768c38d0c92e7002c8c783a9076e0bbc26686190c1614dc6a884d7113e43bc8748cdd1b5a345c6b48973036533760ca819307ca338466e801900362532670c195119634246708973003226626a8c4cd0c32182c29b83a9076e0bbc0ca918f09ae227c877919121d206bc6848d5119c225cc1f28999002e03aa8c7c51f0a4235a28c3c03f1a4925ce0ca818f0322064c4b948618a420af443049739626013c4b95161832a063c8b051658c32065430e8193080a459401e5169832a063c0c8800122d201a2708d1831a4a45dc0ca819107620eec6e38d71008234347089185042a11440345185832a06440335169884a0242708cd71008234340ca819101e636ec2c98de7031e38440348dd3086210943248091000a45a48f05183808a35c28c0cdc122ff011c69251779b8201246b851758e221b62447c651111d) (ReplayFast.packedGroup 6 0x64c0c889c70c3206143db8549232a0bdc182877d14a6298c370890c8e4f184c1d887730c160ea42e5c7450f251726055813d026a06440c7812f0c160ea42e285c914ba02742e58191015604f40978135031e171c52c85c90d3a02722e5c6ff0f2908ee3128794836b1dcc3a2413d8156063c0c8813d025a295209ec3b10c2608ec3a78195032202ac0948959068a2ad425b8253031e08ec04e8799027a172c3a680a7030a27343a185a31c1a381c0da89d7060a155c2a488cd0ea6244438741b5832a06444ac81b519fa005c00a8aab0c8629b2385c77f126e2dfc12643458c3a0eec381423b832202ac094861d077608ec45a8ab4847702ac11d8345032a06440948959150a01cc0ca818f0c461a7404a8d2a868b02ac094819104762a1409e819512b2172c3a6860b0762184c1d487950e4e1b844eb8557068a168c55c87730d861c2c37f8701120e2ac454d8c5501ca445a11dc13d0156172c094874d0c1606441d8861307760ea434f87950dc21c9c4eb8557068a168c55c87730d861c2c37f823b0e02241c5588071153631540728174868b02ac3a68195032204a44ac84b70b960d12393c60b07521e540ca81910252256425b82530f3e172c3a683b7031e06141d886130776064c3fd87511536042455880df05ee357c2a58bed0e221dcc6b289c1139904f60c880ab0252063c1ba837106da02745428727153502ae055861d077604f463487038d7a0c7e31191b28433175c688413d832602ac510821918d6155c182890f03222acc0ca899f031e2cf40c283b10776094c25b831f02ca0d0c1a3813d028230ac5e88ddf002a47b45cf431f832628840ca899f031e2cf40c8837502c6057c1b8836d013a36ac5f88c330e06004c00a8257173d05960b284b704a615241d0813f028600a4697815902ba04520b2c25302c9017e1298557060a0d2c02f816582ce05940b083a1005234bc18f405f869616bc25b82530aae0c142a4860102c6057c3d581590276017a10cc90f0156064c5108191156606544cf818f167a029c30c83b7030a0ec4309877904320c0417b82fd173e30cc61588310ff631a404e84b70bae25843b9871d104e33a43708c590b5e15546894961832628840c88ab3031e2cf40c286c30da61b446328ce90b5215446fa490f8156063c0c8861d07761e7c3cc8c69013a22d634886bc843302ac4b68779116a064c5108191156606544cf818f167a029c30c83b7030a0ec430983bb074246b44bb80291a5e0d9c439860918b225845cf80150876319448787730e4233a431e85af02aa07446348197096e197c0588bd1009a08624b0c0ab12da1de445a8195133e029c4188961096e31a24b6c18f167a06441ba836d013a1fec6194779832202ac559818f167a0ec43098343069630ac3bc8ce892c3064c5108191156606544cf818f167a18640c283a1235a34bc439836718b2209c4878c650b521544066854902c204521b3cd2f005215541b3490f8d861b3c67485af0eb522d60ca899f049e094c5cf883118d1212e30c818f06020bf45848b250da6209a207c619076e063c49d892d0efa1b8438e86c30d9e103a3a8c6190c160edc1d486f50ea10cf60c7819106c60da459887fb01390c6e180824f002a0e8419e802906351de63688772837b063c0c881270ff602740ca8975096e0cfc30c8185037a24343928b770e861b0c709875b125224ac5bf88cd0ef244723fdc6190c160edc1d486f70ea3461c38f47278c160ea434f87010f29103e3ad8b7686cf005c25a8119063704ec05840ab825602aa14ac63b081d02ae29383b7032a063c0c281910762184c1dd8a5f12c20d9c0558af30ee61b0c18d86d10d9e2a5c56f833b05fa033c2a88ccd067a29dc4188aef04a625dc3fa884b02320a540098017032e36dc561433d802a093c8b181188637184c1d8819101562bcc3b986c3031e297c1b3819512c2149c30e83bb15e20c142ab872723662bbc12984b70ea21fec19e833b06362a0454b88b514ee00543878deb121e0a7c3dc8219009a02c245ac3b1077647b23fdc191032a25841298557060a1e74361818f14be182c0c283a909f213ec48983330e161b843ca87fb00e601d45478c6f15a91fee33d8191044a1a7c5474751832202ac579861307621d3e3a387708e4f184c1d887710e8e1c0e30583a90c4a461a055c18f0322297c1b38527068202ac57883050aae15dc0c8818f014e182c1d48e0d0e061e4404e818f0322297c2eb879b032a25840c2872715de094c25b84f90a92244c3a8870e8e4f063c0c88a5f0bae1e6c0ca8961030a18741dd86bd0cf61dfc49a8939127646a427c870f048a1d4454788cd0d3612ac56a47038f3606440ca8961014e063c0c2861d0dc21c344838913232a13e4125824504a62a045478aef15ea1a6433d877b013915c606382810e0605aa055c7490a4e029c05587431c0e029c0c8819512c2063c52f81b519fa005c00a8ac30c8629da0dac195032606d42b88643006915c60ca8193006d06d600280071a6a05746b640ab8e92182c1d480ab0e8a1e42055c18f0322297c29381930dee1bd4551810922bd029e305818f03220ea40c9872301561e440da86f70dea042405385710a4e1c9c0938ae7154603946aa4727831e064c0848b3116d6038c6aa4571831e064c084861307621c8c3b88195030a)) (q (ReplayFast.packedGroup 6 0x63c6b8805f024e25d419f80a70ca6064425884b71596237c3368a4f00aa352a065c7b50a921ee40a180ac80bf064c510813f0ea6155c3ce80cb028206544cf818f167a35c40c2805f18d2094c25b816502c6057c1b8836d1b562fc43a78013002a005c5cf8c590c76095a02fc18f167a35c430581910c3a0eec1d4805f06ea0dc404e8bf10d3208ec35f405f8326288409f87530aae032c02f8141032a267c0538185029d05662d7875e829f1e7432987a10e1e31b4489866b09f2092c5e8413f8196017c0a08195133e064c5108d71014e194c30c83b7030a25b409f8cd30e42243c63487a50c7a2e7c01e801519ed04fe6b8896d0196017c0a08195133e064c510818f167a029c32981850322378c3c8809d0f3204fc634825302ca13e42f98551125a31943af86cf18d904fe0c781911ae2029c6f1879110ae0272065c05f028206544cf81931442063c59e8d71014e194c0c2819107360bdc18282fd0e9e1d4c61587fb013a175c06586d10da61de463285af0aa203343af81ff1256015402b88cd17a22b2c25b866d18d1032e0c98a21060a1d4c17b874f0c32357202fc19314421864361805f05ee0c143a78d5d0ea5017e05383b10c261b0c02f8c6d0ede06544cf814f17a201541258141032628840c78b3d1ae2194c30c860b076e06141d48159027e03340658c651856144c15782a91062031c0cb891b0ea6139c3a382030f3a155c38291a50f2a46b433d869f0d22059c1b88729183505660ca899f029e2f441258141032628846b8818502b217ec2f9855701021d4c0b6896d074105660ca899f029e2f4402a824b032628846b88619031e064430e843718b205642fa85ad0b52377c5658c65002600541e88295173d05660ca899f032628840a78bd1086e316402a824b0d8605040c78b3d1ae218640c2808118721ffc0b680150fea2e7c08a882702be1d4c3ce83a080bf017c3a986c518ca1b1c615819314420c140ac8195133e053c5e8805504961b0c0a08d71014e194c30c83b70762184c1578519032e0f441018c5906ce20da02fc6c3032a267c0a78bd10496017c634879b0282064c5108d710c320edc0c2872112da1e9431e8b9f18b20c041b383a082b31b0c0ca899f029e2f44125805f18d201540c98a210c320edc0c88c5d00de05643a987210f4a18f466a8b9e82b306544cf84b1029e2f4402a824b0d8618641db83b10c261b1c3628c2b18ca0abc28c8197078646720a7c6c3032a267c30c83b70762053c3bc8159049e094c5cf8c690f4a1d4c36391e7185505660a787790b5e06544cf818f167a029c329860b0c3a017c634866d18ba12c402b81590f72201c056843d00e201cc03a841117e2317c34d849c82b306544cf80a7029e1de402f8c690cda317402b819314420edc1d88801044630ac157820f1a19017e2d7879b028206544cf81931442063c59e8d71014e194c30c81850322017c25b875312da1ec447988f516fe00a427c890705ee2e7c3a788270ff6316404e85550bae1efa0a7c141032a267c0c98a21014e0ec4309866b0cde1dbc6348c5d04a612dc02b85ad02b220040a780cd18ca0e5c0658c2a872f184c30c8513032a267c0c98a21076e0ec415782a903422e7c3a38831094a031c00a85710d421d4c87580dd1b5505660ca899f096e094c05386530c1618743dc880716fe056421e86ab00e211f4208867b093a317a0a0cd71014e0e5c1a3814106860d2c5e88c6d0cd631a449b8195133e12dc0538653016200a447986ae926f2f446158195133e064c51083b70776004c00a8017173e31640d0863b03e9243e12984b7013d1e4630583a90f2618a43c8490d8b461d5a419c4b710661ec246fc18f03222bbc0938b72916b063c0c88d710c160ea43c8809d0c320edc38f8527014e06540c986b10c7e18f401e88df116a005400d89a691bf063c0c88a77024e2c2242bc85711bd241e00a83010162050427c48df8c320edc38f8195133e064c51080a70d6218fc31e8b9f007a005445accfd19f61ddc67948578c3a0eec38888358c521afa3a9cd710ea631aa418c3b70c320ec4154816b1ab2246a3bccd71031e064468f4753831e064442b474f9ae2063c0c88c33165204a454d474d8f961b3211cc493085d08ce1dd83a9046618ac11c472b84a61aaa350c18f167a0eec1d4807100ea01cc62f8bf10d4208e2394c253096e20d2252c0c71236139c16e84a48e4f1ddc37846ff88a210b22e4c191032a03cc30c861d03260014680803503d210121a2ccff016104f628f8ca2825f192446f40ab81561cac3948b7881572d1459e40a79ae206540c78191014e02ac09e8135025e254c1a28a6104a612dc2e486ff0cf61c9c04e83690e151c9e37f80ab027a04d40978191032a063c4a986230d3e1a74528809514b201dc69546ff831e0644055813d026a04bc0c989c70c160ea439387950dfe1894380810914ba294c0718d5a8e4f1c9c36185c9032202ac09e8135032a063c0978953068a298425b82530f3e064c4e380a7030a0ec4309809d0e8e0da43b88a650b460d043ad8e07125624b431388cd09f236bc2a5855506020bdc0ab47278b920644055813d026a06540c7812f12a60d1453084b704a61e7c0c989c7014e18641db83b10c261dcc3938a650e8a02742d1834106d21d3470385570c4a1c74531474d831e) (q (ReplayFast.packedGroup 6 0x297e00080b32202340404883850bbe03bc0bf4a55a0de191c8384a538c8e42020cdc037006a0fa40e0819a949f227c8939191144304c407649ed858230b24f1c28719ad275e14580d8939b22e44e0c0f50055247e408891e87ab0ff41ea45b7816610b42db8d66934f03646278ca8933f0fbc6d0499980923e42418c3ef09ea20c24b0c0b3000225824bbc3ef07c525d61d183a712db085441049619a02088e111803892b3180c3078496926f15a401a48df8002237a489c6472131243e1f786588b6f16dc03449078f4e1d1246fc0b3106e177c04848d58afe19348994837800220da45ec21b220122d629083e6912f030c79948939f7a191c7dd486f8a422664871485789e613d47b6484b88d219622cec6210b3a44ca41bc0b322020244419c38502fd20c61e691f5104f14841f24669a1de19a22b4c11d023e15a401c482180ce01ac2e091c2900f117c19c480180923ba23ffc4311a091ff6325886a8ff7193c46847f38ab214623dac42b0bb6165a3d2c1c103391e8687183ef21e1103e0c3840e8f2f1d2c399479186fe246a155c0c705551de689284d28ebb1e5c036457186ee0cda222c4450ae11d4e1ad806a8ea31cec1a9876e8e9f10bc6fb8d768e5b180c30285188e57183c30a85188e533bb423a8ef48e4b138c27385b10a311c8621284e08e1b334440b46d18b6a1daa108c21104120cda367c64b10d62192363c2dd02d91b16063827c8d470fbc1e646a18a3e213220cc621103e44cc20c83ce8d3f16c42dc842c8d3710cc21146998912111421546978f8221dc1f2466b90fe19a689b866387ce196e23488bd085d196664383cc8c770fbc8fb46118b2634dc28bcd17085d145628b860d0a2917ee32585f5886634122f9c5f50be60f3c43a887121ce1f5c32c819e8be7196c32b819f0be61b322fad1110a9e34143eb90e70d9a198c0cf45f38fae205a2e5c57b0ca244ca2cec56f103e364c216459b87de071c46a4571889e0ce2293c2890a4b0c8c2bf913889633c6c3248f12894b164c69b86ff089e2452242c6050b2d11ee215842f086215bc8a3443f8f9e21ba21ec56f086210b221bc4f309a6227c44e90ef21f20f3c69083e6881f1e64683409d8aa202721d0c79f10650e5e0c68728871f061c68943699bf610aa0ffc34b03fd080625c82008107094c04140cb848e032a1b3c30922410cf62248c4c82971e6c0a5406f8aae01ba0f8c4b70e5507be0f883b503dd0c861fd8d0882ab16bc0aa41438186050a053c37d014d0c6e2b1916485fb031c271410d862e043214ac37d1c09095e2df8d44849b13cc11dc99d0a3e224a111c313023d080e1ae85bb0ee1080625d83d6837b142c1ec418589060884308416d818609f2041c4b7015a020c39541678b3a180c2cd416589ee44ca0b1c52907c9053e2b9882082870b7c13e41418b6a1dba09fc30f055104b613286351b59049e10781a481971a0412640ab835a045c1668d8b0fe102a622083d7097610aa053c73d0bba1e4a037c3050e19017e6b8805f026e017c6b8812d00dd027606681190a02467c3f9406f9ae2017c0c781910266295202fc19100be2acc6b8818f0262297a02fcd71014e194c0ca818f00be149c0938975015604fc065838f06420cf43a9855700de1de43928155124e24a43fa87b9013a046409d8045015102766b8805f024e063c0ca89750a4e02ac09f80cb071e029c329832100de1c943bc815512560d9c5a6892916fe0d9458f83631662004c00a8b0904ae19043d888de80df35c402f8527024e02ac09f80cb067a1d4c2ab818f03220da404e8365163e06544ba833f014e194c30581850c3a01bc46f84b70282293c3378b5500ae16b40a188f30052225c46680ad087a11ec038841116b61a8c24e4143832a063c4ba84b70d5d050625b80550402469447586ae80df063c0ca8975032219a43358b5500de015c686413f832a063c6b8805f024e25d405381910f3e1e6c46f8b770cd219ac5aa806f00ae332a055c195031e35c402f812712ea029c30581910752092c1228253149e2c7c46f866b01561a642e540ab832a063c6b8805f024e25d412988df014e06441258a4f0cd61de43a180ab1bcd032e0c78d7100be049c19f8527030a06441d88613019617bc2f9854b0aa2155c2aa8b6b16c61d4c5a687511096027427c840f0e461cb4367876e8197063c6b8805f024e149c05386530322032c17b830505fa2cc43a98b250ff6027409f87790e4a1d0c3968155125624848ca81410b9e2dac37e88b5037a237a0a0c195031e35c402f812712ea061446684b70efa237c37088b4827f0ec430986d10e8e1dba065c195031e35c402f812712ea0cfc29380a70ca606140c887b509f246b41d087fd100e2dfc496917906ce04fc18d80cb0282152439285ad159619a448788de828335c402f8127031e2c245a6819512ea0cfc05386530c3a0eec2f681410d56237c32086bf02861de43ae80ab0d2e1a642928b5a828706540c78d7100be049c4ba833f0a4e029c32981910cd619a45278b5500aa080c0409143087d0506038818f1ae2017c093860b0c3a19ec242849f16b5032e0c2805f067e46b409f84f9125a1ed45bf87b9032a063c6b8812712ea029c329860b03220ea406580ad0bda015402b8a4f159619bc336877911be1d743958723015619ec3c9413f832a) (ReplayFast.packedGroup 6 0x39a8b2c6272151458e312904c80b710c400082871572067c06c80db038207dc02d8111027201b401d8e18a2bf188c845514f8f321e6c3984d5f8fde45746af4de783b23d02541c3e9104d28863128f66908f147c269441388a216da0ecc1d91ee213d42099077009242546d780451dde3c6c23484930cb242e41f783b9215639a4095903b03d2049c0208ec2825713d4143812b0a49149e29088471a4221ba292c875114e10f2250c7eb14410766250864d0ca207642098a831ada41a48388eef0926011478444a183b215fc8a2914f1ad90766250915f0a4e19343248de709ea149414180410c5640d40ec90ac9bcf149c326916322bd197628f865c9507104c54144a1a2be379c250864d22c718ac7b544a1a2be15fc19184a11bce18b47b751458afe45128afd15f22c6149c3248f5309ea149414180411d5a413c8a0901ea2c7457c6f38f52a2bf15fc191913d22c6149c326864922be13d429282830082459431286292149459681c90b122823b028b1c57f064644f46f385270c9a457e7b58b3b8c523dba293c57f06463384293915f22c613cc292828305163d3c0d48b3b1ed2083c0208e8ea2c73db40249091008a3c5c2498eeea2bf15fc8af84f31bbe1494326828b1ed5457e2bf90b51eda19348a745279bce149c7b6514f89ea44ca8a2c5210cf133866709132a2871c4436b47978c921e5a670c4e92222334e42184db04e2334c399489785823382209c4131e82104c44b912580923d8a52fc8d51ecd225e2098f41112e104c7b8857f14da36441f483ef08d238ac02280411daa10bc52f8e8e968707a409348d58c4e3d4a44bc8970827449446a84f516861484437885f1fd63fe42bd84132265449627a912511aa2d0a896c60512c1235606188d509ea4474290884d0092422c3118e04a23b01247da48d5818613d488e88d5224b21bc890c4691ddd235627a8fc311aa3ef288ec4f51dde11a4249886f2233011476f433188ea0cc2397c7770e5d44068878a84a1e30a7c1c681a903ca081419682db1ad543ae2188676a1c3183c6b350d980823ae286bc0431d451d7637f8451041e1d748a050d584c602fa80cc7611bc61d046bf83a707bd405e14f9140a027193c8384db78ec236da806c7c31b793ff68a081271fcb0a0c0e09118989f148c6274fcf87121e52627c7ed226e313a6dbc6dd0db21a7c6db45398c9a14e26aec64d1ab93e5e024902c9a231d846888de29ddf13d4215842f086215bc7754eed8ec21b726b2c2bf22450c161828d649dd745146814ee3822603aa74ad0570c9a4142709c64d1cd107668a081a703b23ae259ecb3d04dd3836850864d2135381e84486512141381684a864d211d37ee24d90b29bf337e4328864f21c137e686b864d21a937d619190b29bd7083c093803100d5149e27985269bcf0a1c27a85249bbf13cc8994dd38c9a3f0a6dbc5630a2136be27a859c9b57422406390689b43191c86c4d9390222c6a66cc2c119b135de0008ab08e1b1c3455c4d6d912e3d7a627cc4f11b5359608c91e5127535867ce80c3200d357e46d80791195357688886170e4d356e0238efc9ab3192485c4d4ba2f605d4050893a9a8b1c4436d4d359ffa030c7cb4d1f8e22346e0d482038db6080c36c4d178db61b643b185109a2b0a2c6fc4d139a2a06c267ed12d19f9344639f8d0986fa1e52683c5bf08cd33fe15181a899fb0af466b8abb036133ee36e86d719ef0c446a74ce98c96425266ccf9d057a3f92669c74919a53356191903a99a70a0c36e4cd19e86030c7974ccda12e03147dc4ccba09603147d24cc39dde031c7754c938516335a403c457100d269e08989a698d331a48064c8782260362637c04920d131b6024909098cf319c8464c6b809242325f8c64b17e131a60248ff098cf193c8564c658c9e18821d9c64d0765317e3258f6298bb207c89b843d879e10f426a4c598c8e4142627c13309ad313616087269867183430a8c2d88c2359a5b5cb6b018a031c7c9441d8a42188443f9137116a107426b4c2b9e6603147b24c1b8e921b325ffcfbf018a42725facfb3018a41ea5f9c8c904e52fc6323908e97db13d44264bd1a02603147cd4b9f8312062c069406f80de358408b412b8fca204406d812b04e12de668d910096ef21fc4134b7589e613f47b24ac3850e3d8a0aec15d15852d560888b5496e741ac0618fb696d73e640618ffe854f07f41534b638bd205fa5adc0411fd12d561f4803a969b030c7d94b459fce2d0e0618f90968307f48e84b3f904e45348714b3d8fb620fa59dc57f064605a632481690f2d2ce62498aa29663209c53688770ade43e4649842c965347944964b25850e3a5258fcfcf09263b8a584c4f721c52bce0e791f911e92bc614482871ed92bbe82781fd1d592b9e2b085651a01237e46f842e95ab14a41608d7c9597071c40ac8151571068e0f981a2958714a407645f389fa0a442f94ab9850e067255bc1c7102a067255acff90c923fc2559c64917fd15de2bb86cc8cd3147c334466b8a3e0afc33581b094a7294c83f466b8cd62092334cb1b108219a442248c991922102558c0b300692ab68518aa38c8e429254dd0190c8e405a54bc0b300cd2a3e23488b491df23bc4134a8585060672541c0dd23192a0607480ed05ee046253bc881114e198a536c521229e209a531c11101b1)))) (q (q (ReplayFast.packedGroup 6 0x2721d0c18d07410e5e3cf8396871f1e641c74acf98d631a20ffc79b03fd20060238800819712a40654aa3800a3402540c0b3000a00e2527ce5f123f189473348fb807e3b52464c0451e211cce46488fb0e66244631690a891f71ccc099904c91df06a47f281a491b709741ae821691970d3c19748c18ec21cfa45ec0451df9216615e8ffc8e67189c312813311924152099c521057a22f409b813317e5166e0f481a689a71d2447d43c98792227209ec271123e1cca02dc13d00b6057e27a84d280b7016c0af8fea89a7379c20c41d98ec219da0afc1d900b6057c2cd8d610a3e334427a84d3113e43bc89083e68b3707640af805b0c4a40040618f9a83b3076402d85258c4e3fba0ecc05b1fb2076409e84f500b61bac28ecfef065318947fb41d98652016c7ea81d90c5a04f427a805b00020a1c2928eef21ce204455c819f04de09c4313862b1b5e07040fb82b106323fcc0df86471c0236247f88747084a19d2194c32900b63f62194c05b1faa04f427a81d900b6057c39182870a4a3bbc2cd87e521ce204423480db01b22ae4137827119460cfc18082bb0a3a0ca408b87f510b104f602d8f408257100c696405b80b6057c46088cb09ea04ac777805b0b3a191c09e80c3025613d42ce86471dde11a40af8ca3008a147c58f88d58c4a3f0209ec46920e218a409e90749197016c0af8d6c8257057c02d812b118331bc061911c8b6f212c777412b82be016c6b684f50256030c7dd8eef008a01042348edf1d32196422885b707de38da095c15f00b635b427a906f1dde011402084691e123ac432c84510b6e0fbc72b405b80b6189c0958394914f424c312908a80b704ac02d8625072b0124845405b8256016c1ca84f5114e1bac455c0492091229e02490928d0b19c4348873e82570e540958eef0d0a189c0228daf16723c42342c395025613d402d8685114e42a4375904c914f18a45518dae8d0b0e540958eef0c4a36bc3238685216e01142498f18825704ac85183951dde11a427a8045008219641f78eb91e22104c72f412b8c4a1a1409590b08d0b0e54293ceef08d213d409e412b872a3bbc234805b09ea011402086591e323b041f7820f08a21344733405b8256016c7cb412b872a13d4777846900b640c43128ca30a3e40e202dc6850256016c28f8049114d016e1ca82870a4e13d402d48a78c5a424a342c395050e149c27a86850fb2147c02dc85f09a643ec44e83e907de1f6c02d47d9a09a1e9631290548d0b0e541438527033e07dc09584f50b36012402280412116396c7868eb50c4a134484984310a3e217a293c4f51032205c3f191371086036c6bc8d02825704ac1cad1251ece23541ca851f0a4e076415f8f4f0dd613a42798f6d18421d8413586851ed61e763118f668ef321f444088430e1f457454c426b857e447c66b916d21d209aa375c51f1dd5149e52f83950a3e149c7b48f670c463dac32386c9223e44bc09b84d68d0f3dac342c6471ed1149e2938a5e8b0b189c7b34527872a147c0ec82bf0a4e3db43b08c2109d21de462e8319120a22aa293c4f30512364c29244eb874e0cba21ec6251edd0e565108f6e8573229c43a84f30879057e0af8521072a13d4871889f21d213ac43782b910be106c80586252022188c313900f1fbe1a1c46544eb872a13d4293439582be3d02182c41f0842364215cc52117da14840af81d90e46107442691110c4213bc27587eb225e21fc8c784d7116a209c2e384a707de161446087d923ca02843db8a81072a01ec0b9416185061e920afc16109ea01240af8f630c4e1a1418285210082011427584ef09e613d415c88da8d0b18b4598415f8092058427a8a4f02be3dec27a804500821a1453683ef11b51a1629084f5008a15bc099842f08d235f434282c71eb51a1631784931e51057e0b084f5149e0124290815f1eae3e0c62782c7104a241431086f103661a143118f7e82bf0c14290816109ea293c27584ef09e62cc40af82b98ade15d4099842d085e10c423488ef116a35f41f5887d05721fac30b918f150234bc3fa89110f7a1c3c3cc86ea82bf058452784f5166213ac27784f30a420764391915309ae29b444f912f07d6464487488ff2222463c0af86231eba11fc34186f10dd60ae43ce8ace966313d47b74a4f8092058427a8f63060a148402080450c4a13ac27784f511b615bc2ba8133085a10bc218846911de22d41f5887d0fd6463c54087f51a8e1ef246dc0dd1b2211a47498e3111be3b5a464c521058222f409b813311922da245ec521149e135a182c3ef1661058629380491d9222f20afc521058e236c46586f10dde03ac0b0815f0d0e0c1245ec52721c6227487c83cd07de227c87480410092011472d8e7710de11a48248eb5117a3c32182c3050efd3b26313908a917b22f44654e779d92438c44e90f9079a0fbc1f480dd10de149c2348f231cee44b47654ec9a1c6227487c83cd07de0fa406e862510de149c2348f211d9239cc896d12d106d308636e86d705061c241378c210ddd3bae3bc84d3113e229c874881104d62c6a6f3c4f50842106c77541d983b2379c7fc51a3857a23b2689c189234509ae141826b1a25468e0c580d48ef3147c3bc91129bcf468c6f384f503b2172c7f551a383b2379c6d7864d23433fcc8cfc6231fdd46760d381a903aa08128cdc1870316) (ReplayFast.packedGroup 6 0x60e1a6833680bf017c0c14d5580be3b2a62ec05f18b934f602f8db48b7b017c2de4d3180be35e2680c05f1a011d3e02f874e9a57017c73b451780be145a692c05f2291343602f8d608ae3017c2b84cf380be4692634c05f18d120f602f883c99db017c8784ce580be4672403c05f100d184602f8610888b017c222421180be0842633c05f22ad081602f8204841b017c1064c3580be36921b4c05f06d1009e02f8026918b017c462482980be20a217fc05f05fd034602f80d082e3017c0b8461f80be187a5c4c05f239d0f0602f83c08673017c19c433780be0cda5a5c2df05012cfe03191608c3b06940d383d707b219b432286250ac61b4c188871c832b081c13281a483232c4c550405f80be06440ca917701e618724fac593085d187630e8d7092e7380439f48e797e2319a445c29311691c362748b3e8c3b010468646198c8e1882309c6490c41017e6dd8d710082017c686460b88d200aa2e4c4d507c613a447345199116267224ec51b05f912663258df888fb443c6544407838e06721ddd15b03610ede5c28979002e27d21d8cb8d176601fc586405f832a06448c2805f00d10ea64248840865f0a1c38642338c4a103210ac44907ad07ae062819b801e000a0c9c193186a0384595419381c6037c5a5418f8c2e44420a4c48307cd041e311849e8207006c4a540658c6e1b5a02fc107041e017c1e189730b92064a02fc10702920f0c10789730c320edc1d8861307760ea40c78065085e017c19790fb02d6031c28c8003071a0a7c0f9827d0c4a040c8cd418f831e064e8c18d24831f0f0c4b98195031e066c24980910016064a0cdc195031e0eec1d48235014a064e6e383b707620eec1d48ce51aaa20c469e41498786041c1078973029233c48b4805b00be371c1d883a9018e0cba0a4c233020e18741e186191b3e101c305862b093e064c3138d2b19da120c1f7814883271874305849f078618642038195031e33cc69883ef163205244c5807f12dd05260ca818f0931041e08383b1077608542288dc0820f0524208860b0c3a18ac24b810723010526309861d078610442318461041e07dc21881930786186430e8623080a05248b341938822182c0ca818f0c3a0eec1d482350326125c04a4193876e0eec6c2819303d6182c30e8411093a0eec1d48235076e0ec46ec8ce51b36349423e8221038e2e220c9c1f7032600148bf4193832a064c0cd51cb84ba07ca019c313006547260ea8297034d471e3138e5e9b6b069c0d481d31b6946ee701871e837706ec13e51af853e1b6a7bfc0c706f63dfa8d6c7db190d157e2af811ea35335ec1f251a5834e36940d4519b82d643ec2ac85e10a7d1db63b687730b1216ec87d47258a7e1c926a7c71f1a9e3f962b184e28d1f120c3474c2f8eda382c8d2877091db189c818455f8abe159427147e7a0961c2e31390968be30f6c20245c183421b722dec5590b760ce21cecfe5072705fc0c0800b02150bae13a82ea86b716f41ad42e58bfe0e741c985f10cfa1c2a0a9c4c508c503f612f821281e30ddc1774061a35237143f38d5305ca13a489d818b031206340c3805b01fa03c46dc89c7127e0f6c2e0806102a50b968d48dc505ca378469d8d130fb622744234183853e060a172c7e71aa60ac416f82e51b6636644768d3a967b097461748ed967a360c68987dd0fc643a442288ec967b0a1c59e8d128fcf46a46e282b11a76466c3f387eb0fb621f468984e909ea36e4541ca8307b146a615891a91b6646bc8d691b51aa646ec69d51bf8b261d1a8ddc2871b062f4c0d38d990382466c3f58823036146d6062913aa35b0ac48d491ad1b6546be8d48db305620a0c8d6cd3b0316062459e80d2a353031c8d3cd6f008a43cc69151a58a1213922b8c3070ae1463e3b08de30e8217742d88594a29316c42ee8338a25b18b429e5125818e139c3f990faa2430b5c0df50fb818e13926bcc69f1af140462d984250b31403e14b82d30d89402e88a8da30211041616780c3001e04140b644858b6212142894ffda362165a082c2d1061e04127f2c0c302fd0c7e18f86a49eff0e041404f5d8c1a14fa5b1c08f16c6024a794c00d037d24ee26586be90a7214c49d4f238b7a470a16ec00f05ba06fa775c3af2385207640e893a9d97000414f827d0307060c13f40238f82071c8a480229cef000462e84e29bcf09bc42090ef02c536be36e86d70ace0c4438f408580d212fc0428b269b531ac46c9c6750ce236461ae85bb0edd362628584e28a2f145c2164d798ab21d3a6b0c5b10ab2176419c4c5d98ba0f626a3c4c70ce1349e219904e9a0337dc8e7842e99a30a1c7a94c699b52111c068842e98bb0f6c6d484e4989f0c8c82b483d821644542b285e906711ff63fe883c97e74204110904697db07f40cf4b39844241c247dc8fb1d1d0cce199852114ee457440891a296631d2c3a6433396721484598867b17da29dc15e87ef22ba204407580ed233606cc0d8826f06020dc403c8243050a08941998d2709f52fb659882bd0a42055c2498a771dde1fbc8ae80ed0366056c10d8097000a38aa59cc7331fa92cc629082bd00b6055c5988b3882af0fbc0e3815696732ce429082bd14ee1fbc8ae80ed036601e478a4b398a420af40c28a77102209bc1438ed49663148415e8003000a29dc4088b1f84de0a1c715409d8b52)) (q (ReplayFast.packedGroup 6 0x132c13387028fbf178c46047dda2361b343f288fc8f9b010c70c47c588820ce23e0c6e321fa236425d91d68d53158c18d8c6304f9029e48d87070c52029a34bc7771ccd17a62c68d30882f142c27243d1867a319c2458d48868b21fc63242e39c26398a16ac5070671092e125834480d301a48cc806a8343083c22b81d881cf164c06bce5b00c3012471f405d8c32120c354402d891610aa012c05d004a37140168ce30342062c0c680d71b720fbc00f87c310da466a02ec18b005a338c0c680d71b720fbc00f87c110ee1f143f580251b8a061c06280c71aa636cc0738163057a0b52016c0251b8a00b423491a7018a375c6b78d0b008a01246918dbf106e1634217402d80ba348c879802d1b3201840128dc5031606340c380c5018e375c6b78d531b66342c02282bd1a4635f4059851b0a5225144b58de1021a17ac38341a18a36035c34b8db881af035c0d088e11b95068669d84e91a261f8c06b80251b8a141c6eb8d0b034235bc1e880451ace348a16acde10c5a366206bcce3031606240c680d709d234ec06a87dd0fc61f0c00f83e923ea068669990fd1ba236fc325862081af375c68588d91b7e01246b74025804a105c6dc88a31ade01246df844b0082342a02ec0451add00b63138dca804b147c6f0862d1a76062c6cc802519c600b46c181c7031a00743e287d50a3e37842908d5319222e7a012c02d1b06009428f8de10a42354c20b8db90316062469d8c9101a61f8c3ed8845113a36546d9827107b213a426a81371add00b601285211aa6146c20b8db9031606240c683d907ae13a416a80071a760b8c32a805d034e035c1ee895b005a273a06bc0610caa001c2dc818b031206340c380d7127a254c4ae80ef097220f206bc0610caa062c0c4802d00c6131408489d10112102202ec1f70862062c0c4818d0506068406b80390fbe018c3e6805d1a150b8e8f88dca85ab009420b8db907b20f5c2dc8d990a42354c28d82d505c606940d48da3021247140c58189031a24f44e784c504c60f7405f808913a10b8e20b8db907b20f5c2dc818b031206340c38b950caa24f44a9895b07ba372c4ae8d710bd2159419c42d58a3e37842908d5305620b7c17182d51b6623bc10291f59a16375e0208d6e804b105c6dc802507fe372a648c283050e050c6d9402587d2366420b8db9192200941fd8dca9923338c0e081c71b06069c1418d3b031606345cf801f0f861f72012c3e90316338c0c680250f8e209428f8de10a42354c8fa800b1a4632443148dd6a3eb0fa40c58ce3031a00943e0887707c611a43e38825035e086c28f8de10c4a18a42068dd70992120c0498d229b0f16e419c4697831606341f78697003d105e69d84f51b0e1f5443883cf0862361c3ed889d0fca13d42a784d5082e15bc2168dbe9b0f13d468946019b0e360c30051f388a219da6f3c2c11bcd47be063805ea3db0cdc10291e983c606928f3c2bf03091ab635683e698530a5c01341678bbe30a42cb8167011a16cc2154c298bbe30a28f2c3d908c5045617b80e302291d6e3ad8c3b09fd15c61a68570a3bf09e446551dd8bb612e419c51db86ee06a40d38309186947661e88d66a3af319c1e88591085947560208ebaa3a708a40df51cf88ba28b28e6c1a9034a0a0c0e08c87116e36f207ac02b01ea2da23d9c6370f65080637f8c890bb6114410a820107b615848d88338a34b09d448c4dc990ce47d46e4519d807600d42648404a3372f6c1e64909903e24228c2c6512179348643f881f07c634841e55183816e01a2365c6cb23031f2c469517b8b261392698c16b1a6243ea2f5c3890bd52bfe2e78afe9a970d2c3cc8189074e0d8427d84f9232a24b43bf81550cf6194c35e4345810201541a2463f84ca18fc41a4c7385ea06b41664059831616a4066805895e71e8c00c8af2903b175c03f86891a95089e8bd881d044d032e065807f06e231ca8bfc32d0e8e0e0c140517d8b5e0d2c0a6517786da17540ba4555802e0bdc2aa811698c3141c1ed47d38092010475a4541838e0afc40a439f8c521b7436b82a10e3d017e02f8986873731841cd839f0233150408c47bf8fa61ee43fa87bf0736045a8b4c315066d05661a58158a2cf174c25388cc991b06242d78c8d02a9190613286411bd1456e31e87b2a2af0fec1ec4c0385d2300c1775149830e12ac03a90f18baa026a865c3170ad645f22f5c5eb02fd2e562628b3e95ff1ba43be49df93be2bfc4fd80e513ed2bfe06f80e11729277e58389df01c62bfa431c79f10c5431e1b7877c9f5f14c4273475f8b461d7a7d4c2211e353e261a68379066d187e6a491510c3e08527c0c5030671343646c8d0d08513b2e30f842c9d23112c1b44e7785262672737c2c70a5203aa695c50b1a5527b64f68b6898e731cc0ba4e33857a0afc79d4e2d9f5e147c7d44e018f3e094427d4dfb87de008a6ecc0451e31371e22e83da9b830a44748458b8b1610b26ddd067210e0c8c7f44b7596ea41ec27b8f6090af215c8414db59f020a1c8634da59b4a0a1c14890ca9b4b3e241448f749b3f3f5475181fd1fe1366e00c80b09b0b06cc8b580ec998b193466245198a3e210442290ef226e14620eec1db03ba0cda6bccd791cde0a447164d7985120a1c7194d7189720fde1fb83d699d3142c62e449b893633a46fd4c5d98ba138a6b0c0010125) (q (ReplayFast.packedGroup 6 0xd3412084cd0ce6130c36b83110ad61574096827909d61ad42b8833706f6278608480c8825b1d8436b855d0ace15ac2a1860503b209b446085b30e82090426686731dda194c3618723025a09d4196839306a21e042ca829902121144224823f04ca096c13389e11e723bbc7ca80411d3927864f281910b561e266e58beb1ecd0e7e7188a1d1e9d04b63b086d70e26076413688c11dda1d0412086c302590d1e0208e98825b15742b386050b6615bc1a68319099a19cc18882830ca61c8c1ec8351054a06941cf81c1025a09943158571066e07cc2ca837b222a11441a387891f26010474d4789899a09c489c8841108a43a489b84d71f4a2b245f084f51f950d1e2ae85670ad6150c4978295068e449c89c8b130d73372c5f54347a0ea135c44f90e917be416a14ac4cd0b5a225c7ba426d83b21d8433984c30dae3bb413685b30bba0ce438b8713052909b60ec87610ce6130c1888de3069a0df419b86b90d6a09b43798d1084db18143c442418ec219cc36b863104821d143a086f305290906776834d0ec21b5c3398631068e146c0ec84c30622194c3918dd10b661cf41a8824105fa09d413c832d066e099412d82670d2a0e74084878104da3edc28d89df125e0394071871f13c218b453f426d8a360e7417e87610dae194c391826d162224bc19c85c31eca27ec4f98a15128a284c50d87990956151464649fb819a2b8a497c5430ace27923c0c5b30bb6464a34acd430ad6043488a85df067109b617e839d02123eda120c1d91dda1d8436b86731ba216cc1a8873d069a0c6431883470a36130c18882830ca61b0c39182a506e618142a1856b0ace1c4c701839f0cf61ad4349862b0d2a0cdc2b8837b021206940e081f313f6164c2718463106e01344f28fa5048209b45098a9d188230f406681fe84db3b7c0d88823108609b423b8fc684830d846328a11030e17441208781057e3f1c23b8ee08f033f3423b8ee484830d844978ad915b6274453e8a890f361e0417b83490482465a497ca57146a28dc0aa892f0f01295e06682f71932326c6008bd50482352a508ca1113ce29640668b58942328441ee8a56942328445b380cd13e128462e6879b02aa323449084a7232a2bfc5a949e59422039407189e713ca271c52e89f094232c4454685d101c227cc5088a1314361e64550c4a719192a365968b2b166a29762e684a70f3632324fdc5b30b2a032422890f313f614a474f80411f3127ee792804520290e7e26184ea86e70764776834d0ec21b5c339863109860e7c275434783b21d8433984c30dae3bb418886531ba216cc1a391dd10520ce42ee85df0bb21d041a683510c621c7c370862d0c5220d431f86fb047e096c13384eb0e4609e40b8811f0b563d944fd80cd15da2a345698aa114ba0dcc589881c93f7282c50b89fb14ff06b4825434783b21d8433984c30dae3bb438b8347075e0d3435f840f8d221d021a3ceed0ec21b5c3398dd10ec21b5c389855d0ace15ac38b854303b216cc33984c31dda0c4432986c30e460a543a08351068e0cdc6d685711f121afc1bd867b14fe32c46598bd7181631ec51c8add192a31145b0834b048216bc2074a7f9b9637145f58aeb15da2b044ea8a7f151a2b4c5508a5d06920904207c4a705ee103a5f5c189019a289c5228a4314621e643ab916712550d1e11f826504b6099c2d58dcb17d6320c5ec8a43178226f45758301003601541a380cd18712fae3cd8757124e24a449687f90f7213fc5f589d514fe29d4546818b06920c0427c837315d92fae0668a27140625344fd8055096a366a2d5ccb10b5632cc5eb8bb7181628e456e879b06920c041b98beb02a9374618888c11bc60df41a683370d721ad4379871f0c0a3442125c31119062f64521915b0466470c017801315d6092c4de499385ea264a6e5c5a90b4e2baa6e2c4ff043322a4458919512561d5c5b78219197d13ae27586be852b1d8433982950d2240626dfc01b1ce136e6241864d05260f9a472c8e50c4136ce1fe83d90aca00da6d1c2df0a6a360e362816b05fa029c312831a853b176429f860d0b310a6614c829d066d0e762ef839c9ae311248db82149adf09a4592828b05123a2a587ca2d11c20ffc8f8859b03d2018c01e830f161d3586699845d1bd5354e00280b316c534ee43a90e710da43a40d88ca50339245e4cf89171951348e26483d686270c4c08e461d83d20ffc30e47638ec21d8c23246ad8d5a0eaa685c529058e0612671c7610ce520ce0488833012528760e38f5a93e7287407289f295932b2479d4ba397462eb41ee8bb6859b1ba41b782f701c61e0442982cc8f031ba43c04c8b896a1eea571c0e101c62cba566ca3f14721ba450a4a9f953e2b743748ae49593147c79b45ad9f0e3ddc79d87331e9516ae0c6818912bd16962d285ab0b4e16a456645ab8b4a2b242d78c8a8b4b16942d585ad15c51e263c287890e3e0ed435f4c9186e22072632ce331e69318e81e83ef1c952f9e121801517cd264e3cc8992971f17342e78bb4862f15ac18b871e97072e0c1b7836b171d26e66b083928207265c08189a2932f006400a8a2492e326e44b8894b132e0dcc06f881c973f071c72f4b7584423b7a42bcb7510ae427208ac0cd02291e061b78780964b3aac5928ec6844f06b4113496b8b9e2eba47ec73b1c15228e1ba877c907b) (ReplayFast.packedGroup 6 0x195446085b323ba0dec7c4857106c21b8432986c30e46170c2ec80ab0466092c12980e3048e151427581890b520e3c0ba8b811846331c03f879f095243c20bac7990efa24e440788cd08e212a40ba8b7a871f31046558c070efa214c63940e38a8a2014490919518aa362c3be838f01c6061c07281750b5631cc2388c0881c71e6c5338b7d01c62d7a1c7c79b18862aa40718c5284a70d54188833706c21b0c08680dd04a62014490919518aa1df46508b71183201fc0ba4253982e2dbc65f8c91193d076612981d884970d54188833706c2091c12582f5071e1df45728c11197232dc1a58c730fee0624431438f926624d443987f718e62a2c0aa8c0e8497312c5978be5192230f2123c0dd021908ce1198bb717262c1407281fe8467089c3be8933127221cc407880517822e6458683b1176603948bb422797862f245da8bc714f615143cd80e389523232055ceed0ec21b5c02a8355062219c43898695040e0cdc3c388c10e8217642e186070c5a478c32a85b323ba0dec7c4857106c21b8432986c30e46038c05581ff022a1df45e18a0117922ed45e3854b03161eea08ac933126a21cc3fa8805178213ac4ff8115173107fe5de8b05171632445d640ab8dc21c8c113818b0156004c00d801504662e544d289a1135626a412381fe81570c04125838f022e1fc48ca877d166e02ac591438f8a9615445b0424b8602092c1c788a3126a1fd408b854b0aa232521c7c30119423024621854b0155092e180824b071e01fc0ba880b0fea1fdc08b8c730a961544622438f952a308c6088c1f0f36154425480588497228c64889350fea045c2a585511815089e11389c71392274464889dc844f19fc1138a09147e32444f44227831216a4113838f049615145228c91141519fe0c48a35146e281c5098a33069619fc1218992871f12a45258c911419092e2d5838f1499089e4a989ea81c73bb43b086d700aa0d5418886710e261a5410383370f0e23043a085d90b86181c7c486290caa16cc8ee837b0ae20d8431686e10ca61b0c39180810312038c59f8063017a004c6cb846300e2277c1e1809d0496089c495895393e227bc4f38247895220ba113ca451482285c5058a31048e1a04113492b81ca15145098a1b14321eee25485aa8497285451c80e513d10276180809d15c6037e5b080df1889038e02a8eed06aa1d8436b8311066e1d0432a837b0ae2020446085b323ba3e2436187bb0322038c2e0812713be118c1ec83c3081a004c12540e3842607b422e89df01c600f40c9801b1cbd1eee77687610dae0c443a08f8900aa0d5419b837b0caa15c43c2c095021218fc0398ed48d2b110c22683390b221e14460420780aa0954314825f04ba081c10483a70ec21b5c389862d0dc219c477686c30f760f0c22c845306721e143a088c123ba04b42ef86551196025413a827902e21a54495840d002601cc79989df01023b5c125c19104960c0404e4073812a257476f8191049601cc066895312ad257604a808112ba2634394c72902763a0a495c095007a24ac4b380731dbe25c6040895d92ba28c45fb89e692bb27ec0668c9480e7064412580cd14b225740398a8892cf02544b889671dbe064412580cd12af294403a895692cf02540408967131b0644066824a92cf259c3944971812a254c4b88ede92a70644125807f00ee03344a94971812a020472f811303223bc44b3c13b1d0d24fe71084831ca924ae799839f13bd1eee3b086d70f761bce3798740905f15142d547bb8ec21b5c33886f90f7520762a68c8c900b169c3ab45ab8f36169c2d547bb80aa08241d387610dae232c17e86b50de623023c6c60d0c2a118a3c1c7450e8217742ca860d0c1e16cc38f86710f061bee13086be81c7038c2608d468d6b16cc2ca860708c518fe1aa820f04220cb415245ab8f7621cc3ab456b831a151c64541158a8a04521b9c6030b663442136c0e50195096e17a81ad06d60b22120c387004d076617a81ad15e5060e46085b30bbe1652096c5b30bb20ce2071c5670809028e4608de30f1a060a02ac7610ce61b5c31881d904da23042d98eed0ec21d041a682410ce6130c36b83110ca61b0c391812d0e3e477419c86e10c5a20d431f86fb0df2170c2ef8591047e096c133809506e645cc13c83510d2a05c402a80e31dbe0644125818b09da13c406684eb0f361d5c4908927125646543fa88cd0146254c45189668147028c2558117060229c2125c1ff04962d640398c00849701d403b8b1c83ff26bc4b8898c832320bc4a4893f00fe250a071c5ab09da13c404080cd032229145218a31129a1e64071419193e61e640c880e5071e25142558a12832324fc4f889e701c712ac646408183222c4407280e3138d015604a87231e6616ac02a852103210156188871f0dc2130c39185a9010217e42a2854d0aa2092c501894d00aa07fa040c3390b8615ac1e180808b5716ac57189e901ca28522b5c9df080a118c01e89e5009a38c40ff8a1d1da22dba1b9c26d025a1d8436b8eed06221d041a68373054914062d3850118761d5a275cad915f629945498aa706de2072040c0811b9616a42d38a6501ca2a9a040c501115222cc4589195100a24ac3ab84eb0ad61ad40408afb218e2a9a35ac9c5218e266a2b5cbcd01ca2c52275cbd9137a0204575412d83b209b477687610e82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33bc2a58471048e084c1db804716ea3e9a08cceed0ec21b5c18880550482025408480ab0c4e450c33886530d861c8c06f865501c23b7a07ec0ab0ec21b5c38b86710886113419c80e38b2210ba070c19119de152c5648471048e03341108b8a81bf3b747168cee81571d843388eed00aa0d5436b83110ca61b0c39180ab0e3e0c5c67b8daf0c2a18142a180df0482038c07e83d902ea11444fa8655023203846cb8471048e19ec7e78795070604244ef8f331d3204ec7c842139c6a385c09d8e2883e309748d540e18caa070401e80e103e2062c00d832704260d0419f85cd094e16ac1c989be867f2b5c19f8ca68727062c2e685ab15ee30742d480cd00ee0e6a1a0cae919760cfe21d8b2902a9084e4da8ae1196a32b464b84b50f36084a193c01b06021e8c73d8e451cda23cc3998d2f022d07c60e0803d05fe12d40f889d3147628f451c8a2f0f3e084e2e68c8c83e312d40c681f1149229041938a3283e3006425a824f031a1e7c3d18e7d1cf6391473888f309de00a446680af0aea12048a940e18caa038417f8a251456289c5148a23031a0cfa08cc25f167e02f419b80050712025a070c18b0caa04640a580e10c563f3a08cc18b0caa052c07083891c1e0ba44dc40e1813631f44d18c7b18ea31fc5fc8b490f3e16bc070409b8b52033404d89a91902321463b8bfb169e1e6c070c37101c2452204dc79f0232262c4d0896f09520dc403f89a503161734070809a823309441808015163212dc08c414b92b62b1455e8ac1158e0cfc55f40fd81c63bb43b086d70622015406f824101561c7c2a186051b5e33dc18b867106aa194c361872322e619540a5837d04ea09e431f83c10f2a0e4c07e867b0c5600f4123839f042607c44e7895b158a2af45608ac7157e062c19fc4b7064f173441742138212084c00d8327010238e2193c01b1c3e04ec7224213812a0bfc0c880191c4d052e3b0867100aa3bb432a91730dae02ac67b82fd04d2038c18880df04821c7c2a186050c1a36bc18b843106aa07dc14186530d861c8c3a2832708a244ac1098d9701fa0e9c11f803d07be19ec315814b048e0e7c19f8c63068204ec70f801b00320bfa1a0cceb06820bfc4e889d513a612d42e6882f13b50d0600d80411c3d0cfe0f889cf12b62b1455e8ac1158e2afc5438aab03160c043cf84b70b9a169c1b28cf883e30bac3cd815903e20e744a342eb9456033463f41f1924e24a43fa8b7f03e228a463e80150875091e238824712f62ea45d28ba7174216bc19f4247848e109425a879b02b232344948b7f03e22efc2e68bb0848f26044be8a5d1309052e01e824705d6052c4bd89ad07e90bae1cf8341019a0bfc17589ad09ea1ea47eb43418206390c71d89ad078d091e01e8471048e13ac3ac880506822aba275c9db09d62b1a123c921125221545bf824703e21e8c4ad424793b2091c275c9ad1b7d11c65388a6f12aa29cc53a8a790b9a129c0c685aa864f0bf42ca414b884a052c1a58159124224a442a8b7f064e07c406689fc864f2e745c58365064d10965dd8bc117662f142d4833e87eb25544a0897f130a0334280424b8b9a092a1cec0cd136626bc4db89a30b9a2a821cbc963019a26d21c7c155019a32d2123cc5b17f6091c56242eb85d6265c00c8a2b144e28a451185a7067f17341cb42ff929a24f44a4894714ba2542175c2eb148229244ec8a3b146628a43cd85a702aa1734439856a85d712dc35588e911e6215440983f5143e28144e7824786ca0cfc19340e38ec202ac6d78eed0dae33dc188871f0ce201540718745084a05d417e878282eb3bb402a83550ec21b5c18883d90f1a083c15240e381be1d8436b8eed062202ac38f860506fa1a743ca40df8ec21b5c776831101561c7c30a860d1b5e19c402a8741118218fc06f84250f0206f423140df9dda1d8436b831100aa19c40558cf70e3e1d044608daf0caa0c5c32986c30e46038c0ba83a704aa097c4658275073a042404a80df048d094e1298b930dd22ef2129cb8f019a089c37489f68497129c417424791923e6a06fc543125e02043c480df159905d60718eed0ec21b5c18880550ce202ac67b871f0e8223046d7863f0caa15bc18c831708620d5438482830ca61c8c19b857106f60cb408483d90f1a27d4064800302ea24bc040824b048e094c26b889f11fe1bbc02282c700823a140068eae84a73b1409d8f72848f091c7ff424b85823082123c8971e86217c7fd4175868e3cbc7c98f950a763e62071ceed0ec21b5c18880550ce202ac67b87411182195418b835501c605d419b857106f604247e04175874e232c13a839d02123f42071c7610e82230406e8d730dae3bb418880ab0e3e36bc67b83170ce201540ba83a70412095412f82eb010202540718f8a82eb1d843a088c101ba35cc30a8eed00aa0d5436b8311066e15c4196808107b218fc3c6817513ea2cfc05e8207819243ca0bac7610e823bb436b83111f1223046b9809500aa0d5419b832d0ae21e344fa85ad01c72634744813b1ded02ae3b086711dda01541aa86d706221b8431687130d2a081c19b87870e8223042b88f8906f616cc8ee86550c52478c055859505fe201c19c8d4d07b2131437c810d007a01cc3c28f33032201140c989ad1e8902ae77687610dae0c4402a862d0ce21c4c34a820723c60d5419b87870e82) (ReplayFast.packedGroup 6 0x1ca41a081910f3e05d46a188e911e623d40098d8b0052096c0e582f503120b240d684f913220514058425b986e315c2a6916683b306243cd834b02aa2484494892d232a2dfc20581d909f20bd46298c3f17d2174c89f877e83b3072c62983751665072e1b5836d06de2c8a07cc0dd004e1c8c1b0837b000603e408c825b01470dc40aa8921125231545bf840b0145046608c81cb158e259457b8a9303b22a9a12dc095019a064439489e70cfe175c51b42098bc63422041c0ab0c461d848a180830412091e46085e31a21082604187610dae3bb4188805506aa19c40558717228603f406f802704da189c31180e10c6e18e402c86530d861c8c09685d90e7a195425185370a7e133426f80dd0412096c12983710b52091c07b837309fe22cc45787ab16fe102c4df8c1d17ce29221b9c5510a9a28aa123c095048d0dc663f8cb5189226dc0ec8c0e848f062436185a9068209440ba88f3116213fc2a68bfd048e26aa1a0cb7b190a26fc60e8cc706e201d42a6879921e1096e06e86530b5e05544908927125231546c587f916fe096c20580a309fe17bc2a689a917f6445c5a740a3992e2d9462380a31369096e06e865301ee0dec19b823f0d5e232c1348341181a096c623434189fe15442a68a2884130374361820901ee0dec0be833700e208fc1938ad715ee2be4562896315c227642e9854d0032169c1cd43278d5e23a447988eb232a00a44398341100a0c9c129434192be040c057432795f62a9c1b785d30cfa1dfa104c6c3012a04640e5825312ca2bdc1238a9283971d5c40285ed15c22b4454580cb14b50466490892918aa2dfc2058ad7154a29844b180a380ea45da041c7610dae3bb4188805506aa19c40558717228603f406f802704da189c31180e10c6e18e405186070886344408c8655010616548e08001018a00e486580811e65020e3b086710dae02ac38b914301fa037c776831100aa0d54013826d0c46028c22186071a22020c3cd86370c4e18e402c86530e4606241a58155125a16548e082fd0002384401c820d1c560d847a981cb039213e2051c0550ec219c405180ab228603f436b8717067216444148eed062218dc31f83d90d69028e3b086710dae02ac38b914301fa3bb41888055067218dc051820923ca23043b086710dae02ac38b914301fa340217bc90d100a056456f42e983121e6c646882f0a8e31f2172c6230242177c460426d898a097c59f8063017a0ce419b817b000a025a041ceed0ec21b5c1888055004e02ac8a186270c46038431b86710e2e03f406f863900b2194c129826d0672170c041426d8ca61d8433886d701561c5c8a180fd01be3bb402a863900b218dc18886270c46038401382530c0e110c68881190e7a02541138cbb183a31445bd8cc701ca1ba46484227844e08ca129cc791882301c4d881d9194d020e05587610dae18dc0418c8507ba32ea041c7610dae02ac8a186370ce21c5c07e80df0c720164329823307b2020a113c227048f1a0403b8ed8846726ac1ee89bc810709440ba88e91132020c113cc1707ba2ff2041c4a90d0201dc24380830822091a0c1c7450bba1d020bac4a90d5d03f6311837281bf12e48ee8b89118101663b086d701561c5c8a186711dda01541aa83110ca61b0c39180df0c46189c31b80e106e605d43a088c1004e195409685d90946131429f80dd01fa03dc1bd8337047e060c1138bbb17922ea45cc8a7913fe1e642a682f71766174c02c4227900a05645394183924e24a43fa8b7f0d5e2e9c4fe89830aaa2e5a0bac6530e46048412085e3067214fc25184c501ba195407ec0fd0bda05d447588730eae2ecc2ea8b0c82eb05d42ea897d0f622ec20bacb0b10562bf207ec0fd14e22e844be8bb1175a2ecc2d7854d074103f60ba80fd178a2e340658b0c82eb2c145c580cb177103f610888050b5624842a68c5516022e1488b897a81bf02ac3b086d70c6e03f43b08eed0dae0c4405591430c4e188c070867100aa194c36187230232037c25184c5030609041088227175e2c1c5d28bb7178217540ba4227844e17342e88b02844f089c4178bb307ba2ea2113cb93160a2e2c5d6826d177108460c3818d12d1060e06f84a30156188c08c87611dda1b5c18891430c4e038433880550ca61b0c3918741004e19545c18211171e08cc0c1879b044e1ba45358b91103a2e4a113c227177908465d78bc3174a2edc5e08bbf05ca174c0bac54d0b55037e05586230232037c0ba87610ce2450c1b98eed0dae0c4438b8055067217743a0863f08c5060e5e486e91731037e3b08eed0dae0c4405591430c4e188c070867100aa23845ca80de82eb02ac31181190ec219c48a183731dda1b5c188862701c201544608de31a220df430380a30422097c23188e101bf350c4ef80de823302ac3b0867102421d044608183182a35ca070d1a512320ddc17440df8156189c3b091430ce2015436b8eed0622194c391810902321d0432a8175004e037c04a8ede81bf01c407080de804f0de401340e18d860382123c04d08c505d602a87610ce204643a08655021203f405586230c4e1b5c77683110ca61b0c39184e30c7e00040488edf1e6608dc0c88cef00e6152c12984708233042401e80fd0156189c3b086d70e2e19c402a8eed0622194c36187230482025408c84e10caa17744038edf0322)) (q (ReplayFast.packedGroup 6 0x24487e84411809032e44f90ef104e0fa41ec84e907e614840208f41113e22743ed91910f86044c06a8c8701d603a4027814705060b0c00e8173038202840d38600817b0f64274889d0fb6227c3e180bd1da6032c77c811301aa321c0278abb003902f61eb889d0fb6227c3e180130002025c0488259098a2e5406090fd1eae473481040b1800202c41eb80cb012e024411484c5018243f405e40cb819643f474086271d0d032e79086271e0102f63138f7a8163189c7bc40af83fa235a055c5db2021005e0488495002d028e27a86a0813b1bd429f406f857a0afc037409b84ce24ea041c2bd065d01de6b78b251b823aa203ac3af046901ce7e482bf1fa5015e7c782bf1f39015616390ce8053147c7f64017891a0ce200ac7610dae015400a8261002e18c46d640179dda015400a82610ec21b5c1888355066e01d42b8837b0052005c2658631106a1afc18b862b23c618fc8b089c3017900a602a87610dae0054130863d1b5e18a46f4401780aa005477683550ec21b5c1888261066e01d402c86530d861c8c01480950106015c314862b0e3e0c5c67b91e30c1a150c4ef803d021208445d1863f06a211c410983b7002e01cc67783b100ee092c4bd40739cfe010476d4017974225f400b89f880af1d84776805506aa1b5c188801504c20cdc02c8029010601d41be83610cda194c36187230d7e01cc30784a30dc218b48f182110df218fc1a8818113be04240ff81151d32015c04d877b0efa1a244b5409b97862f245c7882e80af2e1c534805712f1020e3b086d70c62005203ac7610e821e1c3c5863100e71afc30a871e80b30e1c1bc87408053015400a866d1dda0d543b086d70622098419b86530d861c8c02c867b0d621e2c3a088c106320cb42b786290e3e0c5c67b860d0a86042431f83510b4a01cc0818075125e00a410c86b9052a13fa03acea100823e6a039c0551dda0d543b086d706220054130833700b21e2c35886290e3e1834460860503820c5c01e866d0856039c2ca40598382015400a8eed0ec21b5c18882610c621afc30a871f0df2060404a81c1007a04247dc8e5f00b2064478840598036064a014c35101010056776805506aa1d8436b83110ca61b0c39186710156450c38b80fd01be18e402c86230c4e18dc07080150e8a1d040c1812104820f7c19c826d06c2128c01483910a7e133406e86550232028c0c48075019a06040c88073015e05541cc82f5125202744a2407384a627c45248073141d01d62d4808304a6026c27f88a9115e31545bf840b16f631448bb8075137d026e2f7854d16a232140658bfc810716a40c480af0696055417a875b124217bc2a68c55132a2cac88b8be280531d8477686d7062202ac8a186270c46038433880fd0e2e00540c183390e8a128c3a083df06c201541aa80df048209b409086370c72016432987230302025436186550052062c1808083015e094c1b88373019a026c113801b137e0e4c65d40af8f360d2c0aa8929125a2dfc27c840b0486093c4c7408381020462014c191010600a4127809d125220140ac89d28107094c4f88a491436290c50780e500e71754065402985fe25342a2894a802b1d8477686d7062202ac8a186270c46038431b86710e2e03f406f80550c7201641aa86530d861c8c013826d0106195407b801502420df439e9187041a0cdc2e18e11047e09e40b8810d007a01cc0148191015e2dfc04e840b129d02be49488bf05ee291c1b889db13e2290c2cf84cf0252160a04ec7b916fe02bc2058019145100a60398095031602c404e802904a60bdc4948b7f08160cfc64b4029927e00a420580f9035a05d2014c8f311d600a443980af17ce0bdc03a8b20813b0e5c20588eb10e60bdc119825280e717fc2fe85f900e60bfc1ce80b1025a257a039c4b5096e12ac63b401581ee3bb43b086d706220154041863f0ce219541aa80ab0e2e450c07e80df004e09b4313862301c218dc31c80590ca61b0c39188c1030200f400a84a30bf20ce41728591012a042423183c300e602740c882ff1dbe12ac4b8409d821217fc058812d153e0274109412d8bfe03340a584b3094e0cfa058c103003603340a540158caa0c4401383550ca61c8c09682510816051447a88eb00e247e4439817d03220c0405882a5032e0744081801b002a20144d540b1865a1c8c3298311004e19540968251028a01c40be81910c7e0834708826904f20634303859108c602c41e18081022602720c6c33908864702096c12d049e090c1cb8942830304348aa8d4282fb177c1bd8180825b03e4096817583b22a42096c2f5035a04b45748ad715f2276434482cc825b05d44938609039e040c0668a41149228cc2e682e881f3286462380cd154903de77687610dae0c4402a80830c7e19c432a835501561c5c8a180fd01be009c13686270c46038431b863900b2194c36187230412230409685d90946110c29b853f09be037407c820d066e384411f8269016203dc0be8071028a06340ba89211b1607640e58a19019a311a0e5c2f5039606b416441d9981a033450641cb86d60dbc60f418d95ae2bdc57c8ac512c62b8454889d90b4e174c2a6818d00321efc5f34175871e056452441458f3e0c9c205818911e623ac439815904a60dc41758373019a16a48b38a4c8163025408c8189014603342d481d904a6) (ReplayFast.packedGroup 6 0xd0e19c88290a66139a1a0c6190906327219fc3c909a90cbe711803f1c310c9e0e08bde86173c3c184c0451fd90c06140834d04f90bfe84c8649214105c62c6817085ef1134221833885e713f468242eb9f6640ac5cf89de85d347a419b41d583a6075419b42e585460cda166c4491ae245441ed91b107a2144a0b7c4330ccd05560aa816f22f90b263b286d8858709748b442b5904e22dc8714295a1ca08e424985b3048a05e42cb4279818e1842073c0e71bf219246d0426d8ac60bf2133c8d30a9e443c8ae819d04b706c414182b10d89096614c823284ab031c3b683591111094e28f8621226e44a20edc1db01ed094628f8a76849f1484076424b818e138c36286df06161bf46a742458016025a120c063124508fe184830d0d8901ee22890e480f301e46c2807d1af901e603c888100f60f9a03cd15d00f206ca119c88904fa0b3c19b422f88ea00aa113c2810e8a09fc1ac8307066d087e168827c843337dc216844d067106160c2902b0152084c87e844b0dc607fc76542139faa010475342119f4618947d041ff91b243f4371869f0ac207c6248833883b3410c313902283a340e43129030830b3f5481886230c4a189c81c8185039f016c8174185830a031c8144185818a3e7c81a82c1030a14a40228ef9039e211448282730e4e1bc418c81d1204d073e294887f0fda01040b1886701d63a941f481cd1c8d06161608529030a3bec1608529039e211448291130de20c6466a81d18eea46fa0e7c52910fe1fb4020816310ce39bc75383e91c9207360888aa28397141429684e083930c6407a413d8c960c8c3a58581027906be22590e4835b123c19c419388a201b20c8c57d02c906363738ab88317154c346418989ee21320c3cb4d20cd060e15f8ab68303192c2a7417d800202cc6a9837b011d05d62bd867882e72fcc78541718b0e0ce20acc4e9002a215a0a6c7090c89052e0228f0e828f158469241458b6603fc2cc412d9d463ac41918ec28253095412c8820824b09fc8ed827c8233463c00a405780ae037466c41159b1e06a2086c64d0e5d040e1bc91de81fb192c34d40f9861a07c207bc00d23a503a61b78afe81cf104424c40e586a623f206fc5b50ea103560618b4a81a734cc22e820f024e190433a40cd899200c486a40bda1de02f41f24071a0020af47f0401f8aba0ce200cc89f0a42464400c815b01da03a408980df003e01c40588e8d1d260b1c3128e96816301047a04071913e4644290801902b603a40898584803f016c44f8521232200640ad80e9003e1b8c290889f232200640ad80e9022601c4056c0491e8101c644f8521232200640ad80e902263d8a00fc1131ec10066290889f21de21a4066801f01be006406a80d3019a013400f80df003206ac44f90ef0a42004c02d8071015a3dac46780b081ab0f5c009800101a6025c04884c51809006644f852101ba22743ed9191099a044c07580e905620db442483e907b20f5c07284e901aa321c1798343024a061c87787c3000218ac313912d07ce01ec2ea817318aa006400e8099009e024474340198026070400c8e01037e039c6028d811375039e26184c51375039602683d921fa13a43158113113a1f6c06a889f2322148407580e9024a0db487780e5119e0f9c03d847f01cd039687786270c5a0f9c86890dd083e1a8206fc89f21de2a3a069ced5008e00fc07240cd803e016c065c62720f902b6000822f012d028602d90788097016c823401f803e016c7b0801f0a42016c05084e909e213dc2769047113e4644290811301d603a41b6818721de22743ed805b07ca39bc1f383f1019a1754056828301a604940b98c55009502b602d90852106351483e40a1913e464408980eb01d20db40c390ef113a1f6c06a8c87024a0bcc7ee83e507ce0fcc1f880cd0baa05cc0508c55028e012e6ba87b6803f227c87788b50a42227c8c887c308d2012c0218049083e1054023846b08e6032c7a9811301d603a41b681731012203462a91790f72037c1f48dbd003e093c05640df822622743ed800107b20f5c27480d5190e344c179834322fa05342fb84fb01be024477e40df847e044c44e87db11421f3c44f87c3002602642628b95003a03048e68249039a380469986652049032e44f90ef07ca0fa405e83d9056a0b0c2748f41014322743ed889f21d246443e1811301aa321c68980e9068605cc4048c5522f205342fb84fb039206bc122801c8097012c2348521113a1f6c44f919121de02841f283e907e20f6427480bd05860334065811301aa03a42ea81251a390336874919100f601f4074801b035d032e44f852121de0f941f4801301be010407240bda1d24644075801b036102862908f53113e46443e1811301d603a42ea807b0142121c1f884ab003d02861b6889d0fb6227c877889b014205cc09280d509d221e2025c469113e43bc290889d0fb646448978013119e120c23f846f104e0fa41ec84e9017a012c065811301aa03a40928fdf042a1b247f140cb87ae00047ab80cd1da5012e44f90e90002071c0d7821b043e025c76a889d0fb6227c8c887c302260354074801d024a013c056804b0fa102f644f90ef104e0fa41ec84e90a42233c44e87db232202f406580e50226035407580e905860494073c17300962022072cf6321fa3a3a06fc3d700023b3c7a380cd812e))) (q (q (ReplayFast.packedGroup 6 0x18fc83d412b82560eec0e383ef1f6e162c234842b08620f2c436900d1ec9162e2d58f64877704ac7db8e5d09be1abc2018469150218940e0909f02db0b1c29483ba8257137c0958e5d02da41aa26fc4df085610bc2c8844489bf12440f884450b15052e0998135119218c40a58593085e37dc3128623093e178427084e9008a3c2c2c9842f08d234dc2188611018a0f3c4368f191dbe43bc01543bd818a18420b6c0c309bd04ce09a816d02660ef431f816d02660ef42e9867f20fa2e7c35d8e5e8cff43cc335c05b20f919a637f845100d1174e2e986690cca247c0e383ef0d7119a6128866b057e20440e38b1e8ba743cc02d86251ec242141438668877b04d474883bc817f2c9c77580be877b05b42e9907d077a19fc5cf86bb87de348440c8ab91ecd174e2e986bb0dbf011478546bb8cfe071c1f7866b0d73348440c8ab9087919fe0228e228ba70ef47b0867f0cc90ef602d8003000e44620b6c1351d22174c0b686b9077a41f2357c8df21e50ef602d90f3077a20c472f43bda1e60ef487a8fb0877b137c72f416d8ba604d40b686af0d7619942908251058e1fbc8ae80ed03663b8c1de8e588d5f1abc7b043bd82b6086c00283bc82db174c35c86bb0cca0944873915d1f66061c83390f31cb2071c0d882b1150a05b235dc05b0a4e43cc31286ba8da3395c0e389168d7741d426f8e668d733d842e986af80b643cc7af84df1c55174e46486251bb2174c33fc0450a4e3c2a2e9c0451da9172622491511a9215bc23485c8826b190409a80410d5e3adc2c9823922a23af475d85d30cfd1ade75d86290d6b191c75e46af808204d475c86250c463b0475e86ab1d76191c1b846aba2a235242b7846922a504d602086ab0d5e06ac75b8eb10b26184469b842f1d72031425584690c4a3a641768d6f05563b0415e8c2501ea04d456a46af84f23ada355c0411d663a3c293869f9d721894760469b8c4a427a34ac62520e9137e0e383ef1a42206441284de8d1b09448ae8bde8d0321fc89b85008cff164c69b84a905e1140628088468cfb18a4842466d8c463af2254c4410b7211242c984a88ccb1894842415d858e057232ac0631065190602080451d0518fe225802d03fd18f6323854e8c73191c66b4631a1fa112c76586e28c13141438b84e10dae1b6c0688765054a0ed418687030c890e3e1c783c8895737dc21786250c46122c25584670e8a1cfc301837d230d18061ec8c6909c117fe3ca83a306fa241a111c2230a7e0fca283c507035917f632783708bf3016c7f445f79fee18a47f942c5a25e0b120b0c6c702c20b722f7c0c521e90d0e06283428bdb0b044f145d98aae3fba0a6c6a702990eae11083aa8b570fbc4bb802310ed155e3128ff71fd6188c2d585571fe600a446845ab9fd618947fb86271fb2188c7ea85ab0aae3f9c7a082bf13c516ae7ea80c70c46155c27580470b5638fa149c29312ed175e1608cd68bab117426845d390fe18622d8c5b10e8517461448cd68b9b43bc4bb45c39f223f9c45c8ff48b5f21fc01545ad845e3fca2d5d0f31dd116a61ec850d12c101c680d90011e922f440388c928b4f0d343a145a5844245ba2cac45507ad160e23a888a8b0344bc46e8cd28afb0a0c0a145578c9e3fca037c55700dd15d632881758a3e05d22b8c3ef0ff915ae1808335074a0aba210c4e90ade43ea20cc419083610848a34563838e19822b0c51f0c7515568d6889c86e3147c1b8439987321c9a12cd18904b115465bb86188a97147c4334545853209fa2a1c12f0e9610c445286cc8a771de43758501916e267227fc523058e3b8c8b58bde815f1b9c05744ef88723412126c3ef049913ae0e3916d11a643a488784df8362329420344d5822239ba267c86b133d058e29481631af63b8a265c1c70319131e14889a6804f075c0048cbd004e06fa261cd2b105912e620086b70c8912de0898e6e896b1cb461844b38d8a476c485439387fa0e4a1b6c36d05a912ae2168df71a0d12a623384650a16140c6808914844712e46c34037844600da251c2bf057a3f3200fc5d9003d12661638078823f185408f448f850e3d02019c0c512c22a04551860d0c0a00cc2b28d670e4220da246d06f1bea3fc2245c8c10bce344209ec2890279121e107890089031dac368850721f511ce3c88c2888e3143446c407586f201d419a41ad884e12240d6446f9b2611ae263821488c70c8c138435da25645441ae867488b311641f88d2300d1116628185070e9e05aa0f8c48b03e10d761ae814088a73c341109048889b085435d44438ac2156c17e443b8c061814289442582e210b21eac50307a9102e215842d091205c21fac5b91f010fce41484e087bf05fc38f83ad062238220bfc6db07be1b5a04ac3390aba3f92049c093012a002c7bf817e87e3140c0b8437584ae0dd43b843df86b21dc21e8cbab06ab0d5410b43c98a1613821e3c845110506d61d1837d03690ede260840484c3098432242d58ab20b521d8c25d10b50e8667d85bf11ed0e7e1d7825d19bd0e7619c839b8a0e21ea1ccc9050fda3b8a1cbc915041223e21c9c3f906710e461be88ca871f23dc63481bc818320cc0608c05074e2d5a1c3c4470f890dde2ec85e1084d0dd61ac81a886e7114c1b64371909a22dc73b436f8a1600521b6c3f907ad0d4e22c8c6086a313f41a5c74d11a5) (ReplayFast.packedGroup 6 0x112447b45b789ea16da406c44906e610941ed480ba076193481a465b8afe0592205c621226e148432d888a87ab0f54205480989ea323a22cc44b08b22362402c1f105ee10aa401cd210c411ff60218e8e8ff3194473447f789ea172a3f8c0b3041e4504268806708be47123f5c64b20dd1c3e408870e8fa3192c84c47c58c9e41423e1c0431d591efe0218eb28f770b1c1cc47b9858e35723dbc1fd203d1d663ac908a8f63461484847ab84ca35fa3d4c1e1034917d62fa906e8f471ddc4f6479b8c9233f23ccc03f1d591e467b1828b21211e3662f8f7c8f130884326916e8f0f193478d4785850e118a3c1c2c7198915ae2b5827c896b05ac25a82fc8f03192c83f477f8cc22aec66b477d857e23ba1b2c1a7239606a219dd07f0c26421a17dc1a7167a06a2121c1f7025d0896121836506760bec112477b8ca2421a3bcc4eb1c451dce327865121711dc611083b282df1d2c0b742cf859e0b5c119833706b246923adc0471e151d6632890aa8eaf194482b44258a0610921cfc263073d12a62248d928743142c1d0435d88920d72113d17f044d04a61d781288903112c254425584aa120204ec55d013911ce239890a8ea311041ed444d9bd211321bac5bf06e908ce8c48232814f029c0b5474f8092435a3a6c4490ced0be62238c608047065c01140e1860e0382037c2f900dd1cf61608ab2880b191c38f43b7876e4384202410b8a6a3534085872f89d2298a00ec11300391ca68798e588a4743cc72e41cb8a462f7c8a588388047072c011872180923fba38fc5210aa222dc4264709a1e639ca37cd0f31cbd1bbe05989368397008c0e5422590060892374c64f2101008e01986f500451aee1ff8960898f0124194441fa0260dc2201c049168902865788cd68047008c20f80a10d76100c01982bf0c72131c72d8acb1ec518e601985d8898f422406282bf1ec63ed414388151bce070402086e881431aec0198023083e02845618518883f008c019841f1b550eee08983ba883f107c01180330c4a396c0e38f6320d2424c06184ff1f69107e20f88e109d2008c31180330bb21894009805b2126211c897908f0d92010431c8c6a883f00cc0508022860b0c1420e441b883e106c63841838ae238aa011c0330bb2008c0198403009241a47b182870306396c55b82bd0e11008e01985d90dde100c01180491ec6060c72d81c70e12130c62e8c6d09d2131a0c1c0130df1008e01180330bb200cc099c04920f1008e01985d9009200cc2ec8403004643cc6378e5b02662b0c0c140238dde00cc20190f31cb60fbc0e38d3b1ec61a8c01184e910ee138c28d88668ddf00cc2ec86ef0e2f012484442098e7e08243a24709a1ea3ed2380c22b066d1bf68798e368df343cc72d46ef8df21bbc0198f6300663ed4019840321e6396c0e384ff02651be601986f580921762377d0f508051ba61f48a811d691b9e02390888dc7189478c46bb806604ca35cc04720f118e684590791d6a473c72d46018ec20162201c033080617622e9c0471e21170e76f80c31e1116d602485b48a33146458d45b5808a3c322d2c62320d9137e4148fae89ab189485b44ab8e8216d43b94403808a00cc0248f0c839700cc845416d8c46239a099c625212501c632785a4806700cc0c2861100e103462c98d37085e12a422384e101a20f62095c3fb21f901c6019812b205d00ce20185d30d72164c0198611047205b4134812b0356137c37f81330c5e072c54d807088071ae42e98593085e12446fb8d370066100c7f483f5070e455c7f744038d72164c0198611018a34dc0b683c3085e11a41348f911fde18942558ff71382170a0b6c5d3006604ac35c859304f2184469b842f1bee00040628b6b092205b47fd83f50c0105b6234843118e239048008625200e088c015816d080621f40e0803b0fd613522e9c0330ba61ae42c986110dfe031435d86e31de63b6c76782bd050e3bc431186391de91b8e35c86bb0c2200cc0628f911fde0af431280790a523fda35dc6b90c22164c698803302562dac66190010c4618948018d0b200d1ae609580331fd919fe31290968cc700fc7514609807e3ada2e9c0330ba63a8a2ffc49f0bce24522f5c62320f904ae0958e910bfd04ae2f585ff025613341668ff12342191c1b8851c8bff04ac7f7862502563fa47a085271fed17ae0958ea30256174e01f8ee88b5718947f745918bfe24520ffd14d1a0504ae266812a83df11ec1f7884a826b1d9c8dc412b825607bc019813509be18540ff902a8b1718840a5d13710fe147c331412b829604aa2b2c3ef1a41052e0a5805b03de00cc8798e49036a0fbc28f889509ea3d3a175d13b1c9107be01980451df506d63129038829700cc818412ba05e00ce09a814b09be00cc134812b0b2608e4308813303560004317852d09c22b9c0f780c5039612942f587010aca18540ff82eb0b2610bc2348d37086231c472f41338b2610bc37f86150c1a18242c581b5094904ae01981350296137c099863f20f6164413490f3019234b408d83e91aee34840e0812a8b2339740e383ef1a4204ae40c8ab91ec900ce09a814b006604aa2c5c593085e1bfc30286150c1a18943048795094900ce26f861503fe09e48338593085e11a469b84310c2209e426f8c7120da395c201803287771fb4737412b826a052c09990970256)) (q (ReplayFast.packedGroup 6 0x236046870a81ef143c8ec40b9831e1bc2046c62b011a064c0c282690172189c082805b10263fa40c3815910de11a40208c891d6502e60c9808d018609a405c85d911ce016c07b85f9223902e606182690c5a016c0b080b9030e294c20540b98c7e233405c840b0c8e22a205ccfc11f7a191c05c416180b63fcc129871f1fd103de84081870b0641e205cc51f109a45b431084e921de44dc1ec84d707d20f82046c62b0c5a189c854818503261aa407b862d11da023429e80b9112d04161ca85d88173052c316851f0c4e21e440c8905020a0a0c0cf81f7017208a41678281083e3e246bf83110e72215c28a8cb3195e1b9462240b9850606740e0819f03ee147c313800d0c5a46247948b6305620b3c13a80b901361bc4162867510fa11240ed854b0d0622d2082c00d0a3e189c8c4827f046608a45b1825f0136107c33a8431214e343c83e408d830a064c35480f70c4e23b40468105118e422a082c621226e20e2046c6270e9a1b1c141885d02c2067c1148f8903ee04146bf808d0e7610ba354c62d0d521e9c37a90928f4f1aa447387a69073147c2ec8839117f1a8445f90908f4f189c31091370a3e176441c908a8d53064c31688ed030a189c85486a90c4e2ab2354c51f0c4e0034316840b0c42234c89b910f03b6096411982cf05060c040ce81c1037e135c2b7842d085e1e9c4b941db845205847dc40f78c4e18b48c48259002a1d841d786a90db246940ed81f501ed1d360a58818883f454439d874c83271c2c3158cf100b6064c83388dd0c5a234483a841f20d1237652a805b20ce18b41b8907491a3016c40990668327064c44b489d80923fa244bc8970bb11ff63fe8f62912f0124764419399e20614316812b00b6225c84288d11fd2016c7b0828702b2211c44e87db221e446c06d819f1d6604e40fb819291a3016c529858a912f0b3444b48cd8c7e475244bc62d0c4e225a2fcc5210c42213443f85f887c334a41f048c78c9e429245fc4f71ec5152e85b8e630a96420245cc0e310091bee3a686fb225522ce489909a8d6b1ad475d48b18c42052c84248a19cc2191c7314897955a18840a590a884a73fcc0e8c6471fe10616385818503a233c402d86f520f10746315818503a218b444b41d184a606147f588a303a23fca2fcc4e91505094e0c288990bb10616678818504a62284315805b210209a432685f900b645140c348a180b6421a129ccf10c560b3445081850c7e094c457cff31153010475e42538c5a09a4459871f0186094c454471f968a1c7c7f848a199e218ac0c280c3115d06164768cf10c56016c0c2908120ce421c3268dbb1fd244342bf8ce12105061631f88ed19e218ac02d88a1116242048338fe9030a18b484248b1916222de7f380411d6122c6678862b11da22844588ea31d7a06143168ec0916323b4678862b11420b34459862d116122ce326886c916322c47f98253216d22c64588ff1030a42c2458c1fd0a9e439c0cf82871e8206147b748a180b6421c85c8ec320ee0b341dc90b31ee207f445048af80b6421c85c8fc3059a0ee438f90b2915342dc7e090b10c9a1c7a452c64d20ed228e3b98e0491430a1c39a489b80ce0d5c41048998092425244bc049212642547028252912b3fb4447c0411d6d222632690be90f73dbc3c290be8317062c8b6487988163ee2439d1a91dc521b66ac90ac90d70fbc73948698c9a3fe2431c2a30db9217e2cb86070922304a1e0cf2321f507d618681f507820abc1328ce290b719ec0954835818a20d242ac63f01a1214e1f7864705d5200e2948c4c87ef11541fb47f38002142c47b838f05f20f643a880ab0b1a0e4c06047b98aba05fa20bc0c50a16105c6c482f90ea2163429783388c3313cc27740fd88ea186444880fc8cbb14a43dc41d188ea073a05ec0bd22d9073e2bd888f118e44ca0c2c57f06461972095c12b1faa06147cb41b5839e40aa095d035036a04ac7ea86111f2d04ae095903b03a23e7c29490310c4e1ee480f477187de0bae8b690ef07ca2f74647412ba07606d40958da3207243d477d84832062189c3b8901e829f35940a783aa825740ec814880b025640ac0da8fd506461fcc6a684e9191e0fbc17547f3836a40ec405812b207240ac89d8e4907de03ec8f588e4848f139c2728247041216ec3f9416ba1f637b40b541ff87de200a0dad035205e07fc7cf85210ff63e7c81688ed203e40c4019903b036a14843dc484b853209f20ffd13b206a04ac8158e4903fe0d1623a834512ed07fe0958e49205e40b47ea80411d4e40ac1f78f4f09ea212c37f8c890ade11a40ff484ba05640cc3238c8e90930fbc40441ff83fe25da3ddc5290f7520d629a84e6906314c419c412b825640b40248fd49057112469b450d8a1a143c63380e383e2038a40ec8d909d243fa095c8ed02551c9e28f87268257207481888131faa01040228ea71df60cf4095839b10092076819881d2052407c81a8033101640c481d8f4f106240dc41a8625105520d628588d9042520c63a5828b0d92335c3eb82bd057e1b344178f9f207213a46a6902e905f13dc68a456b8ad60a02386d0fd11b20fa4386481d91da40c4312881d1057407c7ea9039205e00cc28f903b2252227c8778041133a3a9c1f490fc8d5b120c11086ac903b116410943ab89060eaa02ec51f00b9204e166861e901f) (q (ReplayFast.packedGroup 6 0xda24a6c94d101e1e224a6c8130f11252e2c9883492933d941998f3292833ee41999096927b24f470c8933127b252449e89411d62252c75a841b129d252e2c98611085e03142348e9912ee21fc3774941929224f44a68789008218442b280c512951f364a087cd1c3925264a4878892a7228c4a8c6230eb125264a48eb11c3225442c1812d0c523b048898565108925464a48eb11c3224f44a7c54f0ee2457440880c523463a624a4c949126525360208fe692971bbc7c8494983fe01044a3d19f0e99251602d8eb700b624d249ec93d1129250e85f8625215525060218e5a927b24f43c4493f87de16da49ec0b10b6e0fbc49dc9331c3124d60208fec9267010471f492fa3aa3fc2058c0b11d1d24b674c80431f6908ee11d86948fe73eec7998fc31d3213d43f946198786215c4958c8f07de1864730492b9eca3974267909c92533c3c78482511e310d3e01f8f1283470ebc1a781a2924f1d6c83c4923834a37740cc803492433ed40238ede8ef71dec83c431b8a6a353418d870686ff0dfc084491f923201142da81ff1c45246671f81ff1fd5245e0f981a4922b3f0c87f8f9092273b9c1638f2c921b1d743544907a17a1924857490187de397a30cce190c32399247ec26b21251bce67e8e988bc7083c8a086b11b190b2612e821711b60ec437982c8872f097410b88db075a45d40f94073922a178c1cb405580e60af402a48f9a0ce420478591e7210923d63948f0a91e715bc41a44ab8f1612aa3d3d06919fa3ed206bc1330ee2035a099c1331fd11c3e3d38ede85730ccc7e08fbf0e1e0ae2476ceb3007e3c2a475c205034923a610681a491cb016c7db48dfa116192c85144ab89561d1a047c23102ee023a46ed0b1212615c473348cf919e4222128c70f04a12346141859a919f41ec84c85711cb9233622e820f024e37c433a819503e5121e24380d281c7181407148c788aa460a454c26503e5121e22e8486914b14ec7f6489790f6192c31f853b216121ee844853b21250ba610682e88edf1b946f483af0edd09fe75e82211d0503c613e80f104fd21e62fc8fb490df011c78d47d3808e3c4a3c4c7d30e9e3faa377c825108a468a2a1c6c90f121f5c0e081a7034a0a0c0fb85428cc70014377416f8c9205ba1cac6630729029e05386c48f1b35043c6486d8f864122434c1af0c6120e60028ab08cc70114331409d8bc60272188c31107bd039e07383de811b02341ef410b818a042a3fcc4f70b951fce32484ee8acf016c89d438f901e142c1c7875105f205c40bf856703791fae2248da907b501e615f852900f11f4609587b98c4640c2053c2fd0636029a3d3c0451f211e560228ff2884b203c22483db1b2611ac212478787de399a3c0d0810c9a421a3a9c40b1f651d364348ff28e773c6438fc04721251c2601f8ec08df742c432390b68de31fe472d46e5a25611ac37d46598a520ea45b4447b8cb211a423d444d8a4244a21b9c37308991aa683f8649210d1a0e75d86491d85082610484e9183519063c38f148c7f1f44844441fa122107c84945078f0241e2226c507089917c63f590688b77404c8344507842a35c422485f102e2141a226c82b101e08546b884490df617c42dd876f09520ebc22643958c823ba209ac373042a35c422486fb072a04d42f845f38cfe427a2f6d0bf0c9242c22c8d0ab0c92428a2c1cec30c9a3af22aec62d21be193486e454b8c46425a29ec19f03fa386205fc0bf0ea62c9a246c54f10221e1476a43df87be122e3138f10883f35148454417808a17621f0c62b03250f7e0228524819b033403543b98a1623621d0c6b1093d0e561b987610df50c4631680e68513233c1f28e6307de42020c9c6272149039e07384110de9039e0738ec9011a18ac47681930b26184431386ff085e122c45b8593085e11a426690a705120b167fb80411d810a264e68ccc8327373c046819319e1088e6e98fbc832723b4315862722ca04342a788110589063e4529070826f42fc32690b6821b42ac32690a481cf039c0868cf10bb218ac0958c6f011a18ac062818f21190436361808d0c5604342c986111a6e10bc6fb80c50445043631581db032641bc876917120ee41d48388fe70e961ddc08681370e61064e0ed812b06220a240ed81928623123488641938a9e439c408819f03fa064c7b884631e81064e88385f3025a3a446dd40e781ce4244046862b062203140c985931a6e10bc6fb82238922088c3068590832718ac095907303b6064a188c62b025641cc315808d0c22076c046861103273db42a78811050e09c485e83231fe9063e8498bf11ec617b47da40e781ce3b2404685930c2234dc315842f1bee031424882230a0a1384104855d0eca1b6c15283a50f2a2f2a073c62b011a04ac0c7819301ce0e5431390c50c4e0c421cac6270ee21c220c9c627011a076c0c9906d0623076c2a78811058a21ec7fb42c5818a13341628fef0f0a0c8c5b48c2a858b3dc42f68fc28327145c2c3819309d214140f887ff0855064e0c984e283b70ee4436418f811a063c31390790a16076c27083db0b66166430283de83b7142c1d081938f720f7a0c7c08d099a189c0c78dbb1fd241fc83390872102421439e80fb17ea15bc28b418f8a163a4420b82f902fe1fcc1ef87191a9d061605a882082c3216c81f40f781ee0f6a082c91904f5) (ReplayFast.packedGroup 6 0x1dc40208e18803b007425982970536031c62e850323de00f48798d6106aa040412a80d700d60e4c196874481af031c16c91150a660b52035c01d08b200f46b084b305360a5c1aa80c721e63174587836d0936035c39d892122da46440ae8f10807b00740638459035601d401e90f500d5035e77480471fd501d624388cc807b00f4063801d09660a0c62e84e908b247bc03a8391017b1c848454075893601d405e854f0fca321c4cc8fb4817b3dbc79982c70a5202f203ace651cd2398459888d2807b007403a81ab007901d625982970536031c62e85030736337419b8205034a0e7c22a84df07e900f60d1862506e50076063801d00ea43cc01e80a791923fba03ac01d0eba031c30880750bde0e1c208891f010b12c40228ab480eb06ac00e80a723de1d74063861102d60254063875d0c2201d42c8810680eb06ac063800300221d7430891ef09660a6c1e0807500da10c431181db03fe38ac1798e6480eb12cc14d83d1018e18443d6808508e608c403a40959ec2421472c8fb307760cea00ec0c7003a43cc035c8010b6a3faa00ec0c701ae2c5c0358127041e08fc00e8095066e09961318820803b06ac00e81a3802220b200ec06b024e08fc0e0820f2282031c06b8b17078206ac478818500da20844c4832d08620264311891b056206c4412887f0f8e207c00e83cf079613a424e83ef0512396a00ecf611cb200747d9406b818e035c58b806b21ee249c04a83d104c9025606382d9065a0a02035d1ef00d6031c06b816b0b12163c3928615088602542308133018e2c5c1e081ab00da068c132d08b020e192c56741a38c4612cc57a87ad0c89035e03591ef096a0a74299852f01ae4504107880705360f04036410792020baa06bc49b018e035a035c0c7201e041c58b8cdd040a0cdc0c2806b12360ac40d18127038209941c38705036219d417e8825086224221c3c6df1fd101ae0638107162e403c66e8337040a47bc0d1812704ca098c035867308be037c89241a3818e18a447380d6820f031c31488a301ad00f6063913b21e611648f7859b03d247c414b855f0c4a05ac2c687250c2a110c01e8241020e10aa06ac335075a068a042c58d018e000c30881a5010a2e540558092814f031c0018611201e189405381a31216035414d81850021068e19a829b0345029e1d182db070e0f04053852d088a0216042842a87a312cc14b91ec87833cc41e0429d82d60a7425a416ba1f61cb40b543938736163c41483930b290e4625982970536031c62e850323de47b424383f7065a1db4414874486e712cc14b829b06e6061619b820503090dce6d384b30536031c62e8503074e3c8c463839d23660dcc317838785b614c40534373846212543c786a486db0b6c053853105ab0db422a82d486ab0cdc10287a883a313f43664089809e1e241c880b101120744068837304c32ad4020868283a302241c88789129e09840208fed0a760742130c6b70d8107460e885f682130f6c1ec83fd070d022604483950bde1bcc0208cfd1f2102c630e826081130e443c4804f0162253c1ca90f306d200140648441088e038c1c38393023636cc1ec88c5124613a40e0866105620424044842f0ade44cc44a426183d247c42cd83ff11c20f441aa86d304c102c61c88789009e0e544a790f301920374058856900823adc0968ec3222215fc2c04569929e00143888fee87231e2402785690cda23942c983951a6e00142f783910f45239639f88038c461e8e86c8fee8e7f1d3402085828cdb229402745698f12013c452866d0b260e5469b80050bde23941c8d1f1033219bc3a283910e7d06660f491f10b3637744918199061e15a2336c04f072a17bc0d588e50b360a0c3128803068e0104760812d1d8614a43d1866c900718947fc851d1f22015c137862310823fcc47f880291cb0bec37948a592aa0e544a290f2912f239c3148896905f18a431190a890471e0402d8e0c8fd723947d9479b91ce188c46f471183d247c41ff8ddd033200e234fc2832209013e027893a8a270dbc388443b92b61032213c57f1689013e02788b687430b341d0404f809e0e521d0c4491ae208541ed85130876183c8d88767081a109c1d0912a809f24f402789550f1221544ab86c100821a7a360ceb70a763b0234fc8550a1b22947fb43138d3e0bee0208fee8217002c085404f916e143449e878912aa253c02780b107290b9e761803f1e35013e28681ab01ba0af447783d1034e0bec0e08313173606c41d183ad104a208c17387c71086013c4418f710f363da2027cf6d1d7e044c00e804f139502c630480b10d821cde1a38f908d8317bc44a892f0d821c26761870180823fe2360c649230220ba304cebf00823fd2237c4491ae21fac10a83db08de1032286c50d116d16ae758804320d114364ae894d035616ac388878906d202a422389570c1224a428680e307b20e1c70191570db61b5c31786c105460a8424982390e6e1a9411887008c13182429d870892af1b8428e80410d3d1d8e7f98049211d1c462858ce911ee0f6406280d101fe13046e684650ec60f2430686d70a7e1c4420645ab92ba1e241c7895d12ae01047f6853b0b56257a3d7c3750f5e1b5a4afc0411fed1efe3df907892bb24f44aa495b8c0a156c2cc83c8929b24f44a6895492af3adc29d869e92ab2d6c759494f8892))))) (q (q (q (ReplayFast.packedGroup 6 0x422484d909f0c4221fc023822f1e1e3edc5b990f48407189405e419983d2198c002819883230cb416d828081ab0a7c06a8ced05860e340d488db186a45cc36c8d6b0e261bdc2d88510830f420c7b081911fd103ce16181a9034e03cc0a5cb9b07620e8c601827a81e70814105809481ab0cb416d827a815b0cb416c883a812b0cb4255403d815a007404a803d0eba204c452403d807a025402f829f0b36007406a805b212d035601e829f012a166c00e80d520fa025401e838d03c2070402f80c3053e06a405680f3042e236c1d88d3922e60ac427481b1104a21fc89b82b5122903562cd9096812b02540a5803d02de03520a5c03d003a09a47b290a11cba052c31185f321361eec5b9805e8297007484b40d5803a02b401e88131cb241ec7b0908704d241f43118625210242140a587bb120a061c39382b1130d025601e829f1aaa02b400e81ab012a0354001838d0352030c0e08203062a0d9468f864321fa1fac0f3805b1eca428484d8e5d0f76427a0f3d07b1ec2396427f9084839713d43508787191d03560d5803d053e069c0ca81a901aa0e5c0f38d6b17360e8c6014095807a188c0d580d4807b00f4056875d012a076c00e821510ae072c056859d0396007410a8857007a02b4130862520f908560568e91007b072c056801d012a00f44a78857114a08547b88f611ed619342ce4215842a1e0449f82e2842b16744aa41258b3a1d4a01ec1cb012a00740ed803d10ae0494134884d042a0b9e879805b0a42061a10ac84d11da365429087f2824b00740e5809503b600f442b86190d42213483f9083210e421429081a30afa3eca01ec09503b6072c2fc8125007a01ac7e1412580d63efa01ec09503b60b9c10a8621226e072c2fc826909ee43fc5a290f3024a0a0c01e81a3069d0b9e04a81db03963db47b88f691ed6150c2fc8ed521ee3cca10ac09503b6072c1348215018624bc30482e70bf23f0a173c2e702ca101421342e78cb63fca10ac1cb042a13a427b83d9217a0fa47fa80450afe3c5c53690f71f7d08560e58125050600f40208ff505e639a410a8fc321ea0b9a179c03d0346398410a8fbb21ea0d3a0e5c0ad039608fe00e8894812b02b404a8e910eba08fc1798f711ec23da430986490aca102c7158d951e650bce11f80ad012a1d74748801d10ae18a4130859d0a4e17b2130c90d0d42421211fc0ad012a072e3ae8e91003a215c850909d20f6426417f81a31256234484b4095815a007411f8629112a016c4aa894f05e602b411f801d112a016c1ad8095003a02b444a862903960d2a04ac23f003a02b444a805b012a204c4aa4095847e18a400e889500b6030c04a826107210e4e0208ab48723030c00e88950c463fbc2fc8346847f08fc87986231d7200fc7884373909a147c14e434b86e60d2c31043738d020a76760803f1e3108fe11f829d06e63db4126ce2b049a2cea1bcce650ac242ea1b9c23f053a02b4311836d920216da14ec29d0bd50d6e84186a902ca15bc11c88ec853b08fc056846f0c520a74179cf711ed23dbc3248370853b0bcc14e434b8d0600fc25842f3a1ea0e5214ec0ad047e188c2378591035644448978003002208e42b7816509ae14847df42958c421594718411588921b941ed8d910229072e16680050472124c2428ffd07b2177c0488031005e248a0b3c23921ca0a542d9816710bd03ce46c90fd06b600c407940ad803a072c056908900b6017c3c481cb015a424484a801d21120a74451849b0bc6422a14ecddf0afe3faa056c1cb015a0a740b7c05b00bd02b60e5816f003a02b442b841885ab1a8c730416f803a072c70390a1213a0b5475b8f65213a05bc49582f30862011c2688f0e8677321c3ea8871133d05be0fb820f2132247421f816e85ab00740808f6483970074056826920f6421c83c82d5053e1efc80b805f071a061c0e08fe90396421468f907c85ab007483d88570b9641e2161c2971bdd05f614b81e7034d035614f8365074a0d9c06a8d6a815b1e246d3849b05aa02b402f80c310f20e3414f8da70352080c18a81c100be030c13481ab02fa0d9419d8d1f1ada3d040e58f6e82fb0e3414f8da70352080c18a820b0586017c061826903d246ec16d8d6b06f205f42fc80470b850cee18a81c103560d9468f80491c7e3e4427f8ff6815b0b543c48da7093609a405690951ec6424484684f7031205940d185210afe0a0c69a8124815b02b416a87891b4e126c19d90f710de15ec02381651e2d0cee16a87891b4e126c20e8fbf0ff23f0a16ac01d05130a24844429d803a0a260248fec847f00742a5421589ee1554584419583520ec40d34107820e42420aec0471e2d041e84a81a3211900f601e8ebe820310d4179403d9d86068c75d401d803a00f40ae8101007a12cc14180c718ba13a48f78107032a3fd47fc81a31fe1040600e803d020205760688788820305748f7801d0201057601e80c718ba47bc0838195047e05720cac80d0952085423781950c6637a211fc03d018e317427484b30506068c00e91d483471d2c324834a82bb010400e8ec2820f00743c4410180823afa01ec01d007a031c879839481af0cdc10687a8807b00f400e82790f1100f6063803d1fd238fc1f7894705d500f600e80c701ae19ec3a789550e7e00f206bc01d00823af43118eb880d743dc1ca403d9232) (ReplayFast.packedGroup 6 0x1e448488f63019a41e4092806789fa234c64986cb099e1f6c03780d880430334033885700423d8420c8f64804303340338857003a00a402681010ca64504093820f05060c34154835900e2194433b84310042041c20c909c804300a4080820f00e2033401086e90efa19f2038c029019a019c00e81012282049c18682a906b2215c038820f21d63412038c0cd00ce01c2080c0cd00ce215c0858101019a019c42b88d321f2055442887d282ab03343ad8101819a019c42b8101021718fc20c85068203033403380210052234c87c8101215e420c432909c8203234c87c87db10ae01c41e6891d13ae0fa40e682d480e3061c83d40678042033401484cd00ce3d840808127041e21640e08f33185643d476a80711ed618a43be8f6e82031e347b485711c56011c76a90f3013333f46154067819a00a4026801d0132194c8a08127041e0a0c18682a9069a0d6403386510c9e19dc33984310202042c3d8840f2169042e27e8107879e21d443887e50fae036c0e8804902a90406374840f0ef5019e033815d0052450400e8127061a0aa41ab820f00ce03343ad84fd199e341204cc067019a05743cd8621103e1d6c48e87d280cf00a401080cd003a06ac04c9141024e083c5d5830d05520d5c1ac8a9700da2624218810100ce1df432786730c4a1ac485b410180923fd2033d1410506083c42c88ef0efa0ac42a786210fca207c5ae806681331e6c01084cd19fa02647df8bff21e902660668621103e153c3f28021005200741458c9305620afc08080b10131040603384fd123a0b5204cc4cd0132333487940998a9e1f9403384fd1202323a033d08502163eca010c01d20e63d7c066906709fa00a40108f0908ee243c72b906d03d2049c0804021803a41cc7af80cd20ce00a40809141024e083c0e0830d05520d5c54b80671cae02644cf83ef0041040600e90731ebe033483384fd0be217d2079cc6f1fcd03360d5802900ea007407990690f223d8c0809089112e041a03ac0750199041e84884f7020e052e883816522220c642b787d70aed040607980290202052c0668124829704040798029035601d4092d15f11cd0406014839b003a03cc83490911ec61e4408080cd19261e9c15f90931a9a13a4281810706860fdc8454101803a17bc3d340f381e62002066c127041e11740668d3281e706ac014807501e6040444b87210efe0afc263410181e606ac01480750bde040431188e719fa2662080c8df19fa3ee2079c01d00923f9a058c1e90b36377409f883880eb083c2ea8074809f46d4587403d876a2eac1b24029803a02247588f5f20e641a4027906d0162188c83385bb0201007600e803d005203cc08cc29f0232204c6db4119853e1d8436c8119065a069c18a8cf281e700a4092875d01e600744528125047e03cc00e8857029605bc3128379058a147c21b416f824a08fc079801d10ae052c480847a829703cc4aa410581860412092c029024a1e24079812703d2007442b907d2116106484b41338586030c0568b1701ad0496079803d005200740a587892282049c141829b052e05bc42b812503c60ba419686250266016c1bc8227050215bc26991a482df1e24079801d10ae427400e8e5d20f63d940149141052e0a6c141803d06763edc84b80ad05d1052e311812580521e2409391410536083c0d582651311041614b821e81e700a400e8813005203cc6b0878881e706ac01480750f11035616180d7041a0cac14d876906bd02f614b836704f90256069878880d70b0c58b819101ad00a60d5801d007a00a40358095017a035414f862f0b3603cc00e805f071a030c3f5805b0382079a079c03d005201ac04a80bd053e06ac00e80d50c5e166c84f8fed20f639740228f0f0aca209400e805f071a43dc19387ea81ab0a7c31280d501e60d9204ac06b007a00a400e81ab0c52188c04a805f01861fac1c681c1212e016c346908481e70a7c5b682d30e2a46bc36c8d170ab21ce438340bd853e1f040d481a7032a236c1648104812b188c314829f0f8206a40d380bd03ca052a035c06b003a215c09280f3012a05bc34386a11edd05be035801d10ae00f4014812501e60254134816f03121bec2938a52831344cc426856f05ce0dcc216842f1bee113c2ff416f82de228449f8a5282df16744584125812a03cc014801d1166427c7f6916d21de049442b907b008a3414787843121ee10ac3058fb682873a44447406b80520254748806b04a6010435a406b80523a44035802902863a442fc8736828700a4092c01d1d222252079c029007a025431280f3003a215c84b8125028605ba092caad0249050e0618143015a2c5c14b8337040a208413181a482df425c5568857072a43dc09240f3805218943708e9106250256314816f007a188c014801d0356062416180f3053602541aa88a48313425c7b3836d20f905be0148e91100502f60d481a706ca0eb45cd4029803a02f40148623053e166c0c482890c4a239c0b78f63039641e20b7c16f113906260d5803d017a00a4311801d0c4a0a7c13481a9034e017c0be81c1029608141968d6b056206c4412887f226e062410185012125080e43f8049080616b47fb4189a112426c84f822f16e500a610580bd0c46080c473801d0052012445f909280533fdc7fa8f4100520622105c0bd0c46080c473801d04d2)) (q (ReplayFast.packedGroup 6 0x42a415f81ab0efe2ab41289097014e17bc03180b789261aba031c5ef0eba1a6411c849321ca164c2c6858702e214140bf871906ca353c1518001030a20cc1d38063122d02c600b8629016e01943ae8aad0182005c00e906d016e425c058907d0ace2502060c01d20da133467e8fb9199a44ea05bc0170c5201943ae8e911cbe2ab40ff907c816301947488016812323041be8de2811302c405b4071802a1d842c980370a1234044604065818201c201bc7130a0a1b5a00bc0171ec6008401b8089041e049c0328091002e00dc044820f00ca47c40d580750c46228c7b08f6b08ea0a4c71540918c6a338a01bc0171ec6005c7b48065006e033400b8f61030220440c1859b0c4a0a0c58d8f6e806f033400b8065006e3d9429d843c806f022401088f719d2005c1fb83210c4a03140668e3311de018c1ce850b1a56011c01b83f30bc217940488ed4806f24c401b40659ece005e07b80170202041a00bc08901ae083c07b877d002e424c312808901ae083c07b877d002e424c07b808901ae083c8a081ab004218a403281090a6a20d46a680c511de0ac418d900b0bba0e243c941098112035c07b801710b23ed2083c0172112424c43d86eb09ea41e206bc0f701ae005c080816d11f9040631280d681ef005c00e906881af422c00bc0890042005c39080d70ec2049c10786350ce5035e04480210e4203dc080862511ce24c4066810703d2035c1359085213e1b3c85840d781ae2002083c72101ee040431288e7019a09ac46e90848203022400b8721019a0fdc312810100921432080c0210a160c8441482f110fa2204421915d00922a647fb40ff9262081447581a903c60b9207bc6230e4101963b09141024e083c0328673054222a2047c761002a083c0d086730a0a1a4441488c080cb1d84093820f034219cc0f086be80c31d84093820f0f5619ca01bc8f70a160dd41ec87b30dad005e40080210112018405880b3000a005c8f881e9011e083c1028663150205dc1ff8401012225646164017804202240308037002e0194850815f210d019684b80490b9613d47f44017835601d424d80ff003a008400b9097039e11d43b14037816602c406b87f103d200dc47b850b06ea218c2e0882080c3022406680650e42018407b83c3020213d407f83ef0af637cc19f889f082a1732080c8cf041e1df434d40ff80923fe207bc89d019a019439080491fda14ec1944065819a022407b806501fe040408380470ae23c4c107877d0dc5041e0238e228203019407f85ef020215c40838fbb041e1df446a410787de0af442c81630c4a2372080c6f119fa38da07fc0ff0bde1d6a07fce591f661bbc3f684b70cc903de0668089004203dc07f85ef0ba503fe83e8e5f0ae2428c42c8fb881ef23dc285839b08aa10ec1ec40d78bde198a01bc5ef016600143f88c33076e00da047d1f1040a083c0cc80b3000a023a066c01d01e501960d58075004223dc285837500ca0f6200bc0b321e600146d980c9002e03dc1eb401788aa116c19c8179002d02de1068cff01ad022605b801d011241a205bc01d011202da060c01d011102de021801d1d6102c60f28924813311041fa8108810b13a40d1406f82120302033c3d907b6317407f84c11b9a03142328f5d09c10086010801d00ce3d7c044875d00de1a1c0428f651d223d8442b894900b61a847b7913b0c4a0a52042c067004200747af80890eba01bc34384cd010a3dc404c8610810b019c00e8f5f1eda0084044875d1ed201bc3438f410646447c44681691ede23cc799406f80ce008400e8f5f01123db47488f6100de3d944a4805b22760932037ce911ec23db43ae8f6900de3dc4324861321da21fc2b291711c560214058846907c63d9c1e2824323e102c62178f410ade0c8c3cb40858c26159471581a30506166c7b340678042007405b80890eba021474880cd0162215c03390af2106427485a86470b39019e08080671166218402d85b7112644ec1f788a082030a2c529814b20f502c60668021003a02dc044875d010a3a4426685930c22129469b8df7085e03142f3843108d2127c080908318e2399405890a68203040427e8d05079e224c40f86ee8203294c67e8bf4819b008400e80b701120214748806f019a420c84e805b066616dc0018fbf07de001c73240cd816e02140668021003a02240378101004201bc314854b00b644ec15c41018c52040429387870b6d040672e909f0aca0afc1e340cd8042007405b8089010a3a44037885720f618a43759084810b008400e80b701121d7404289070a9e457440890a70c4a2a6485d4085816e0334010801d01121d7403381010b2202c40424101816e033427e8021003a02243ae828b00ce040431285ed057e220c422883f103e1f2c1e782d50cae0742080c59100cd0336010801d01123a44841890d1b76441a05bc021003a41cc05b80710eba29540668e9120ce13f4080859d20d504063ff8d36819b0074010875d20de41cc83b874b020e04040668350820f007401090731cae133c080ce9120cd01be252859300dd0336141859b20d902de00e85a480e3007445b406f8d3a10ba033c28b00cd00a646c850305f2112c0f8842907e202dc0344021805201bc8a0801d024e0c3415483591756008400e9069041e1df433b86732126115c31486250d7d01be00e802120d2) (q (ReplayFast.packedGroup 6 0x112428183d280f314a424c4035802e00ca004c00902de254c01a82e30e9a076c02286410082104c2c140358c4600d4314810c806b00240d5862f0b22397c01a8009015246d48368fb9215201e4788807b0f4502a601a80a3818e1be40534035806a021e0a78e0c806b021c01a83c3024a018c293808b826e189408640639ed619347b84035806a018c043c14f1145018e01a8063029e1e02031c14f03b60b341008641007e160a01ac0351146076c171880d0f0100d64a880350c92018c7308e590103203c23740638bd6192440680a307263aea01ace69210e203405187010d05002609a8009006a18ac0ed4035826a0f7c0048187026a003431588a1006a09e404681d7239233c46ca8ddd034a069c13b8663237a06fa01ac135030e18ac0048035116602040318a52810304d402d8cf080c700240c381350c5600d403188930622003474883690152111c07183391142075c08d892280c718ac12988b30e66295201ac62b14aa164c21785ef04a618b423488930df603d40988ad48013061c09a8009011a00d413c8310806b04d431580278c4e0432004c1350c5604d40c380270012471c09a40098eba00240eb86270f9232f40d38035101a112416686e507b63cf436a813e806b075c0d38283197a189c004875d006a02244438081010e01641168f2905620e0404b84690922018c2828015031e088c137884121de00ac2ae408783ae022465e8627001206240df8601021902060eb8887011218b465e862700121d740408189037e08b41c286011e7a208c18b811b021e14dc30183770a2219bc36b40818012081c02cc9371e7a047c204403583ae32f40d3862d0f920164040862703ae002415483df061e0c1c6e190f3198200d48ce80870ab62782040c5930552091c1838dc3020610b4337874480b3075c0d382830c5a1f2431380090eba063c02c815105520f7c18783071b8617bc6608035233a088c1f480870ab602046f388891f1a407409d8ecc80b3208c67883de804f061c09a91c900b2022c07c82e30c4e060c1c681a705ae045401382811236208a07cc62b0269022e02c813503ae18ac1714059830e04d431691c90eba189c31580590116074c0c8811d032a462c8c480f9053e031c4098d7f0e3644b428a83030ece15b445c832e832b074c10681d50ed235fa0c8c0ad10ba1b1c1a681d4811704d40c3805923921d74474813523120004890822d065d01668e4875d0012075c65e81830266448402c89370cde022c2154187826a061c32783e083130d9c170820c830f3b2409a4183a392083465e415988c60a2c7a94135820e39348288e950c9e191c824904f02b2411c415813482b34144323904f0c9e412474a81592096164c7ec86ff03030104756417b89d213cc00a905282b3016c26683c320a2191c8278e9502b243cc77e84831946147c3ec4135889228b409a41798822005c37a4177a2da43a48818cd7044a06ca0bac023002e04aa0aec15d02df008c010416d899a053a0aec7730ca2055e31190aa82ab0c741428270829f188c08480172062152c08486290c46008c0a78759211642a40ba90aa829f188c0928e911d72188c17d414b802e3d3a094c62b209104962f58623212e20bc09281090c4604a40a3c017004640c2094c7590a4e3d9a092c109002e188c3e880230b1642ac2ba908a8247005c815410b8c564132084c62b020f188c82641018c56411a07bd0511c9a413c429904681df3f643998fa481af10b470a842a81931ed421640a5816643cc06480d7014a03bc41c81010c4a03da080c3af04ba208207bc1ed075a25b2064d0f3019202cc87980c501ae25d46a940d7825208d41d1896c8183159406040cda1e643dc2d440c1904a20640e3825b080d02c606381c707de34ec1e684e905fa146c0ab8867056221dc88086c48147112c1ea4085a2da198487790e9038206cc540821b07d22de2037c00b02cd019601480c5000208e424990e509ba1634220806e803f08e4872807b0d3216342c384450a0a138c00f817e80c720142c382188043005c3e8401d8506021200bc063002e01943ae801d0042030405180b104a2188c45940b18c4a188c37d40a380c6005c0108625003a01943ae80c10c461bec0ed86110b260314217889308d216bc3774021814609ac01080a301ee02c47b7909f01ae016c89d81ca8163028c00b8065004203dc74881008147007401080631ebe41ac051906709ea1a8434a40a3803a005c032806311b243f427483e90475008605180b104d6028c01080630c4a02c431190b701ae3c6424191b50526399a010c021002e019403186250162188c1dc84cd003a421447c8f0b2102342c0a7851b17ea36c484340b180c6005c311801d1e1241c459c848301ee41d468583b31f620ef483b40a3814609ac06680a301ee06ac00e8021002e019403180b10202427c06b805b21e9040600b907b04a24212051c01d0042005c03280cd00c606ac7af906b01ee02c483a80a320cd03de3128062819b008403280631262005c3ae83b90bde066431280cd04d6035e67e8fc0819b00747af90671f62395c1f79075058e058a060c62314a902c649880ff0f82112c46c90fd08e20fdc2878d190246319c0f8817b085234341568069028e02c41bf824481630bb406488850715018e010801700ca1d7400e906d0162) (ReplayFast.packedGroup 6 0x244044151801217e20a3c0090ba104fe004910a8277002442441298012153a08fc009099d02b605688e2803b12cc00e8c5c81430024050411d8012198208cc00922dd04360049158820b189c8e491bb1a361b648c58d3c820300248f040f9801245b2048c0090d410226048808881eb443c05ec00911a502ee0048620815b002489a40998012167202cc08701323c5c7848009010e01643e88027091a3c6a04cc0271e3600240438f090646441c76a40879e2218940438f150c463c42043c0091e22021c3138efd004e45b487790e9236a026479689131dce06cc294802b0d1202e204cc0871e22189c77e91b51e32197476f40878916021c77e4095918609b438e40878012031c00b87790fa1016600b8efd004e189c02c80870a1623dc1ec84c1081a1834701895b129e1eba043c0171dfa189c7788027002e3bf404380c50c4e0164443811d1e120c0c1568f1b06463b547118edf012a044c50f409587de3c7a02cc087002e3bf40008627110e031465e81d7126e016431580bb0482035c2da8ef0811714a41608872810f3c2477480171dfa189c0048ce9010e1dc478f4087804e3cac00480171dfa0c8c713869f17a5020616087e880f7002439a407391ee02640b88531079101be0628593129645ec6d882f90902140c0d68072804f0f7c0b78027018a031c76e8eff00f6164c6fb842f08d2020424f85e70e8e0c6407a806f1e0d0206234859302de18a434e8f0703921d1a03dc16f00f6188c781407b82de009c03d8f07018a3b742948f010ff63c1203dc16f00df189478140638c620342013c16f0c22356c7804009804e18ac01380090c9e064a013c0090822018c083811e8013009c0b680270c56018c82580090102022c03780c722f636c4274851b0c76020403780f91056009c315809480df0204013862b00f5009e031806f004e3a52037c0ad0102022c0378279011901be04080f900de0804043406f80c6022c040806f04f2412a037c063208e01bc004806301f205ec3d040ad81f2020404580ad017a0464082810080df018c0378fa4820b03e4004801307410406080808b010202b405e80f9029e1d7404381052312040a082c05b12a9040e8e48627032a23a2080c081017a03e43ae8894817b022c05680f9010220ac063859322f636c48bf805f017a1cac39685590b7a083417b8676819318ac7d240ad810203e43ae8081019201ea040cec90101022e056808b0622002407c894f0c5a01bc0808fe71f223fdc7f482c107de058c7a04101801203e44a7862d0eba01bc162895500820d1c29483ef1d62219c32c82c1094221f2064c62b0e7d02b6764808a812b018c823408b80c64124031806f01f201ec822808708a234dc077904a810f018c08d407b80c63a547ec806301f2010445e807b1d5902068248063810e008c040806301021e72043c14b01030084040806f010e008c0a78222810f020401180870012071c27f80230116053c040c02312a6025404080230192002406080ac819303e46a4838f06ba11ac349813a815b008c06440958012071c011806f102a2ae415e881710863f0c3c28f908103008c0c78009004618a404080950ca2188c08140958c464312040c0f9012a0024011801301010256011818f0012071c03786290c46379404a8fc519ea430a04ac009038e02548989074812b3ec4037c0ad012a01bc0828128812b025420d8008812b0254056806f0ef6188c0a38100815b01bc056811f1d92193c056806f0326047a056c15d002e01bc0b080231145025607c809508ba01bc3c4409587b601bc04a88a3012a0414037862b02190256056814f015a0414037813f012a0234824409580de025407c413f80de03e404a806f0de902b6056810500de07ac08f40ad8a0603e41a98343020a13a4037862b0c461acc3388675015a418403781970de902b63158fd90e9218ac80f80f906de083c0568ead1ea6414c822828b0fb9041600b810500461f42082c06f12a503262f5878080df041407c800900260324037800b00f617bc0b34131802e0402037c0f90262187c037907c8263188c064406f819201bc098842d0ade43940048151008a0c2409f8f4082a300247878ed5027f0fbc6b441379ff2011478d4131819201bc8728131085a161c21584890012004c05f4131819201bc872839480df0024064810501f2004c22881310bde01ba098c0f908a20e52064c131020a03e409b87810892352406b84bd0c1e1d441ae850b019104de004810502621594412813f085610b406b84690bb6183c487859709d235340a883df10163a540e380c10362063c15f813682a303e43ae873e827f041409f80f88263041407c8131027f114439f4131820a002409f80c502621e04215842d005a11a40b8890f0a5e2f6a09fc1050262208c87a4131826203e209dc0f922a211241c782f907e205c41ae83d3026b0fec3b741318bde0b3208dcead00823f62082c3bd023600d41de80f90eba02341008104823703e44a78131033600d407c8105a096411c0bd811a815b02b4082820c826303e44a7894512a90496025904a823f1f14824411b83de0022087c017209900f61b2803d055207cc6ee410d8eae4122085c7991df9040e866854121bd03e607c862301f2189c3cd81db006a316482740f98b221e6c01a810b1559038e74880d08153)))) (q (q (ReplayFast.packedGroup 6 0x624897813f1ee22074747413f825220443c28942827b016c00c813d002e3fa47f38f411faa0a1c28c851c827b02b47ec40c9803241aa056c62d00e602b4064813d212602b40e480c8827b3a440f882c481a7006483740c98196016c056c627199900ce01980ad1f6500ce019805b027e005c7c7862717a100ce019911c818f0a1c11140ad815a03247dd80c70066005c2ec80191f6200142668fb517fe05bc7cf813d1f85031e0198019018e005c7d88fb51aae00947db816f1f3e3ccc7e180d3029e3ef2063cfb700663ed40638fa51f8218ac2fe8fbc81a70a1c0948191031a073c2e5881105660aec0e1846d08f213c427681550a9103260198fb50032032418881791f49032606480d3006624b2064c13f002e032209fc0331f6a00cc37a4105850e0642066cc4f0305031e3168fa4805b204c0718813005a187a019cf91006602b60568ccb0c4e02b4666403380323ec40568017006604a44088fc3002e0c8c88982110f0a30aa061c13f0f0902b68c680198032189c7f780ad019a016c0658018815b031c06680c3009202b440981511f6902b60638019011a18b406680c3020a05447998fc11f7e147c0564105853e041200cc0191fb222ac00c8fd901863e940a180cd00821c347564143819a016c00c9046819b031c3f38019818e00647f68717018e00647f68143029500660a580c3003205447c840198032030c1a381510295006600b81b50bb206d40bf8023113215fc0da814b018601247b18fb502ca113453690910b6a00641f480cd1cb506d60bf80230296030c87e88d907d213a40c480f9225e43bc413891482ff005c063817b90b6053c81a414b802e031c0da814b0186031c3f5805b1fda3d9405e817b00823adc6fd8e5d010a0b1c2f9414b8046421c7f480c720f6030c0a587ea82f70e1c02d830a829714842bf81da828b005c823414183be050487d40ff802e40a2006c00d07bd03ce00b82ae813b14840c740738c4e1c82018d06d002e189c822402f905a03ca002c50b000a1c8c261809d11ee01cc017801707b2156c0189044805f01cc01784c301a331bc2ec407391ee00bc04e84c3000a142c67483d9018a0fa42ad84c100e6176402480d106224122068c51b07520c8c23182730506128c113883080e70f6439180728157019c824409d800a1c8c1c781bd000a1c8c28583db079216cc4ad80ab1a5602742ec80d11b8e1e22068c7230b6616642ef84c1028a05fc31b840d095e16d204ec1bd000a1c8c28583db079216cc4ad8073802e00c4824801700cf01247ec4057858e074201bc14b1e9900be0028723071d0016002802f0c4e42aa018c4c10c4e221c2068cbd0c5a095c8dd86d6805f00c482b80058062015c01b800507be41240188037004e001628583d907f20ff41f98ce9018a34ac002853f005e17942f084ae806f019c01b8027808e009a033c037004e015c0228fea80af0ee406840378986015c313906d0a2633a447b850b07b20fa4033803700ae189c260809d074a46ec36d8283099a24446f38ccc80af144c03380370a160f6447b84c1098617bc42a904900e60fec1f9851b07b20fa40248fdb1f1e015c79f88731c7901ce42a904906de142c28983d911ee13040338037013a0e9c38183e9086217bc695840d00e6156c118878b09c21a942b784690eaa05ea04ec3d901fe103404e8dae806f142c1ec88f7098217bc42a8d2b0c5218b4312840d00e600dc04ece030eca1b6c150818480e70e9c1d284c1081a07cc30281a5092e1952033c4c310aa019c316916280cf176407388aa806305bc0bc838f0062142c73c88e121a500c600b87d1002e42ac31284c3071e155c0248f8521b61504864402f8a1603441b78066800b33a41ec83fd07f201cc47b84c31a9a001431483f306de20a42988497067220dc41985bf044e00bc0188d630dae248c04e85a7054908b687780f8844f16e42df86dc844b05ec6939046844704fc138421f83ee01ea037cf5320a2412c31e881121ce36746cc828715720644138819f05ea09241b181fb22c641540f68fa5199601bc82381e30c3501be2f7806f04333bf410bc0472091085657780f519a2067a106c0490c224122077d04701de3d4c09dc4cd017621fc0948811024a332c09d82078b2610bc82684690c4a00ac82a413b8ca6415c62784630f0a1cf40c18283203e41548298d1f209904960228efd03de43cc72640efa08e412c09280ef1ea604ec89d8e4c80df03146749053041601bc1039057208a0566094881102b23f62105c82b0849081e7ec80c521ea0114043420589e6064a101c4f501b5080606381e282ef224405d4009801205da042c009010907fe004868e83e300242c541ef801207fa0c5c009031507b600485d68173002405c41e780120baa0f2c0090815073e00481ce83c700243b841e18012323a0edc0090cf1075600484ee83a7002426541d18012158a057c009015d073600484ea8397002413341c980120dc20c6c009031906fe00488ac835b0024445419b801222320ccc009229d06560048c9282cb00240b24193801234120c8c00919ad063e004884c831300248884187801243b20c1c009220d05ee004842282db0024333416780121cc20b1c0090d1505860049102826b002488f40a980120a4a016c80f08920be4016833d06ba0ce409a80a882bb) (ReplayFast.packedGroup 6 0xa4061908502de399a032c02901660e52024c44b05f20f5c05f84c9097601a421440298052075c15e80170092001405087d0809300a40eb8049057a005c3e881051ec10126014814703ae012401a8137012e019209bc017037640ea032c035057a04147b8806503de38fa024c029028e00d40eb82bd002e1f4409b8065009106ee00b80651fa9031e31290be805300a408d406f80de413a014c14700521f440528f53018e313c7ec40298052075c826859b050607b43d24029828e39340018011005207bc82341478376051c72681db812e08620ddc14703ae005c0ed8021057a04140cac0471c56025c76a414783ae051c03382bd03cd051e0eb802f20920af40dd8147208206547a8414784d2051c6da8ab683cf074401041bb83ae0af4002915f0256071c40a9079226206ea0ebc70f01663e9400b8f9f03ce075c71b41e7812e1c3a0ebc1d31e65031602f80050c56075c823800503ae40ac361907901d6011c0e680c483af18ac37a81d7012e105c78641df82de011c0e68e4c801304243dc862b0012077c8af81070162011c04381e38c4604ea0efc0050bd500268af862b021207642d2867b020e002415e8f3303a6011c0938ede801300940828d3f023a011c0044109802e04220edd02d1f6a09a41889049057a04147b141d98042407a0ebd049205a02c472d41cf857e04120e6c097010d04f609e804500463fe209ec09700463c9c08980871dce04f478e41bd9bf602f20ddcf7b0c4a3e0a07ec5fb084203f20d2c6070c2a06920dac0f523a103c604b8efc8003000407841b180020832092c00102490076000801c803f000400f41a9800215aa07bc00101ed01ae000806a834b0004392419b800223d20c8c0010a89060e000884a8303000412341798002079a0b7c00103c5059600082ce82870004394413f8002148a09dc0010df1049e00086fc8227000489d411180020962077c00121e903ae00081cc81a7000418040d1800208ca02fc00100bd033e0008c5c819b000461740c98002145a061c001077d02de00081ba8167000467840a58002184204bc00121e5023e0009114811700046d8408580022d1a040c001162d01fe000918880ef000427240618002139a001c0010005016e000827c80ab023c030404b82de3ea201dc0170c7100ce0028254805f005c824402d8002354200dc6a70315000601780008033033c0754001800219ac0164001805e00b4313804b005e006401982bd00aa06cc0d880bb0382086c019802d0a42006415e805b000221fc3f683e5116a093c07583e908d2056c03f81110036025c01d8e2480ab43a407c4019805a016c00c9067005f00b40a88032805b015400c8fe718de0064017805501fe3d7c0168fe7002e06ac01980dd008a010405e8f091d6237ec72b8085016e02cc1638669014a41d202ac055004200ba02ac02f00660af4082802f004600cc02a80651ee101560178033057a01262478190805f015403b802f0092189c48880c30c4e00cc2948e5f0226022c0408901051641f400290a681870064188862717a6075c3168283018642a2062ce65000a3962061c033000214a46f38b55010101262c2802f9ea601dc02a802f0092407c0558e4d1fb2030c823800501c6033482940c3a09a3f640f480c3024e0602061c13b209d012602a80c302363f6402280491dfa00a482440c380ee00bc823811b203e3f64061820f209e0124077904881870fbc0098033034a06a4141889b1bce098c3d2898880ef050c00c8dce805f00bc03b40ad832e0c4203bc1431fb20154455803300ee415c116820680ef030c7a940658646066a02ac01920d63d940198065057a041402a902e80cb01540ec870b015a3d6202ac0170fcd00be0cb8019062100b6056801920ce065c00c802f00aa19ec069802d01a1015600c81970622015482e8fdb041622aa02ac01901a641c431480050066037400c80bd221e01946548055023901960118005032e00640e3806508de39040248e6a80cb203431185d900924312017c0770032065c18880c500ca00040174065803241c4032804500b103163298197000a0aac01980dd003217647ed9005200600d417c8629052240243b582ed200e1d2c1638c2680ef0064064906d0642001409f81c70382065c01980dd00321b243ea8165008a0124020805902f21aec03b80c482f3006470d80291cd5059600c90051c820a4406240c9800a0064064816502f240140bfc47d017905e61908005032e00cc06e8019008a016405e8041221e06746bc86bb00ed05966d2814b99b602f2064c0c9027f00640cb83112089032600c8fe7000a065c00c804500b2012405e80af221e06746548077005236d2056c0c9015a065c046904a827b0af408240c580020ffc470872f007502b61438033057a0642019c13d006603147f6813d006603147b28019027a00cc062906b015a005c09e8033018a40bc0568189108604f401980c500461e1485040ad8066031409e80ad209504f6056813f027a22ac056813f027a016c8238e910301050e00c9044827f04f400c813f18de04fc0108023027a050c7b180c32129050e024813c827f005c3e88035027a016c00c813f0392419c8438dbb0afe44f209fc019006a04f402d813f1ec2419c0619086827f006401a8041031204fc758912f103a41da09fc0350082)) (q (ReplayFast.packedGroup 6 0x3fbc36e8283006204a4153802c80631b74141867b00c604a48738bed025645cc018402d8fa2005c313810920a1006e3e78186802b0e941d6833500590036006862b0036041c006c01b001a4134061804a801b006c00686270f490036313800d002a14a400d8fa50226012a006c01b001a189c82b4015803600543139050802b012c00a8db90399012e00d80691c9a006c025904704020052034d1c7009605bc065404b8092006c10580aa804f085c043401b8036009c00b903100960052013c2b1002a188c07c90e9004e01a4043804722460212034c017002a188c09580eb001a025c73486231cc6189473380ef0cba049a013c2b1004e005c311812b001a189407788af00d23b0c0358ec080d3005407580971265009e08680f921d20054311808704fe448c03a401b804e005400b801b2062012e07580a28037005436280810036061c2b98015002e188c09580eb001a1b140698141050601ec0fb806923e61a9c02580971cc6396c3fd84750a36058c6c18696809706ac00a8087008e423c22984830315006e00a80170c4604ac075800d217239a404b8087009601a4241801a8103005c00a86230256003426680811ee203ac09e8e688103005448d86230c4a005c09583190d8a0a0c0e5807b01d6070c0448e67012e021c040871e8113061c8b886c3009a194c04480971cc61ddc07d8167069233243af4089830e15cc00a80870756011c042d08f0103114464480d7097e19a203fc04500f23fda013c0270f4501be00280f2804f005448d83190d8a0a0c0698017004a003432986230256009c19a8361039601ec0758179030e070c0e283ed07d615cc8b8806f03f201d4380807f0c4a257a03fc199013e06643bb853902ce058c2d1847f0a9101d60208ff280df0054311800d1d86386475e86251d820eac0e6406b8cba3a62034c0170c4604ac141800d00f607dc6c64027802a005c00681a9000a255200ac015004e003c0144015804e005403481d9005200bc2f780171ab501a63e880170eba01940854027802a03fc6ea4015804e01a4836806b20e2003483b80151e122ce424183b30d290056034801520ce01bc1f78073812e395a037c069002a05e4833406b8b4a01a6013806900d601bc191919e80df04d4417406b801a055a034c027002a018c032802901ba1334852802520fa02a47884027832e0c44822810700de413200ac015101a01a48348047012e3c2200ac06b00e6009c00a83c300ea02e4023861f1ec6074c72d407584160862035c027002a00140354073804e0054002806500d74114030cf5f1cae41cc0e3817e804f02b400ac02700c218b400a40618186009a00ac00d000a009c188806b00ea0184039801480eb189c013406b801e009a030c46f0229009e105802103b200346d3886c801b009c3e8800d01c6009c2ec8049004622aa024c0b307bd00f61578000804f0034013801701c6412403a874e804f18b431580b703d60124018401580924312006c00d002a009c31580b6804f02140068017004e05bc7264027802a003404083c1002e01ac8f7813301aa05ac03f85932092025c0134015807a030c0068015021d015600b9044802b00f400680170c4e18943118b430b360a0c00a905303121f5c02a8061041201da02ac5930f11005601e800d0b362d0c8f886230c4a189c00b80150ec2022404584d901c202d4824808f00860124757403d814a02140068017007a18ac82480550052005c02380ef1df901560b78e4e807b00f4042800d0136189c02a816f1cd90156042800d00aa00f404d862701a221ac0b781e11cea13f471740d1805217bc400409b802e18bc038c063208900f602a800d0c5a1894038820f1be200f2038c0170f12252c014904480ab003400b809b0c5a1894038904900aa1f0a04dc0150a0a003404581090f1206040d088288117164c04587df013502d6090874106f6232a042c0b50c4e18b406880492182003405a8085016d034605a800f801e000a05bc07f020502d60a2800c810b04c4006c7d1001a008c0d880848137005428287610b260bdc3428180810b02942ec400d8c5a039c03f83df0c4e18ac06883af010a003405b81dd03e90216052809b04be02d433a808502a50036073807f07be034411482dd001a2d8a068c62b01ce189c08880d102ca0a0c48d812b0302037c10f8d7e81db025c73440e983de395a05fd05320b23d5408f8e4e8143008c3848129102201043c28e8e80c700a4077806f002e04ac03180a10f2a3c52050c801004a00a406e84cd014202a61108483017604a40c3810d0232062c43f88110ae60afc15d82b303861e7c0a483e303fe0fb42e7852b1176206c27c893902aa03a2050c0291e1a07bc0898e2280df018c313905100de41246ad806f209211d404b80a91c9901be0928fd880c701940348063025601bc05080b99c463c2c0e380051e2e05fc76a40a180c604ac034806f0c4e02840028af1008a02f4887819d038e38fa050c173037e3962037c0630256189c05090470416133403740a18c4e0862034c1130051018e00b8627208e001482980651ab600bc031815920ad01962f78029809218b4014404983ae00a4134831100ca01241608529000607b41418ce5034e06e40db8129017205843f78775063203b40ad838a809300a403280c3016601a4024873a80d3) (q (ReplayFast.packedGroup 6 0x9e0048005004e00a400080a0805300040404027800a00240008007001a031411c90e5092617a431185870862119c2628093043608c411582990322060c07282b1049606cc2748825103e0f3c4aa401d80020034497400b80823fc2004c001003a0034005901f15de0024002801f80aa414a005c109000d0026000801d01110006005801d00020194822400180021b0c00580970bde00a401940018002002c077800700520024839400b8bde001c04b801d0016007c00b80cf096613a41418f53004e188c7d54027802e007400380bb0fc6321c3118e50803f007c00e8107000d007e04b802b003a007c81c80371f3e39241dd80ba803f001c07581e28017000401580970016007c017802d004e40b2017d02b210a3ecc02b8e58805b001c062800d017605bc40f8e2b1cc22474732401f8002007482481df208d002e00e80170002001c0628097005e00ac0b5856f001641542948fa48017007400680bb1122089420a8e4d1b92411a000c007014a007c0d78097003a000c0058029000200b405f40018006002c00380a5003e08e42c68699092600ac00e800d002a000401c829b030a0e9c118831f1bfe37f448d4039802a00740d4803d05dd00ce03080fe805b03fc8398f5f0da2419a015c629000d00763158007805a189c015800702ea02aa003c0630056001c01986c5003a001414f812b009e0074002806301090076031802b001a007401c904920ae414c02f906320be0d1472940398066005c095803900d10076031800700661b14006801d052e04ac03580eb1cca39a402f8e6080d7003482b905300be413a00ec033000e034c362800d00de0abc82b9053003a413a034c00d212a423402f909080c700ac0ed800d0066001c06980cd0056005c0958063012e021c11b823d0442120c6038483000e00cc3628283001a011c03d818b0cbe4232031c033211e011c0e6402b806600ac03880631cc6025c3ca808680c700ac01a806300e2005c01680050066189409584cd00d2021c0358073027a3dc2039c48304420ecc089807f1f8101ae01a800d00d639a2034c02b006a018c038802d000a18940068069012e01ae0358e6080e3005c01980eb025501ae00b8033004a04ac01a80070d8a0a0c48d8319005a339c72c8e670312052c0bc807b0eee03ec26d81c103860fac1f6808b03f6059c2d18e3f0af20ada034c005002e04ac0199087016203b2031c02b006600d400b80070351017e00380330d8a0a0c48d8319034605a4274856f00ed00ae82880a520ae00cc02f8459010a044c7d280f1017621fc0198007090636e428d802b1b06415202fc00d209e029482b803301123ab40029053003a1edc7a981b5025500ce019802d00c601a4833805f20d203a4016806301fe008c83b9071012e044c7848fb10f061a52034c02d00c603fc006906f004641dc002907300c23d7c3a580bd11c20a443e58bce806701ac038802c800f00b40318033000e01ac822405f805a018c838800d20de10cc02384751e1231c40394033800e00b4031803302560ac402f811303a2395a02fc007005a01ac31282ec80370034730801b1c31001e0348033000e017c095802300d60ac4016810d01f203ac08e90e90382023c0bc808b012e021c891879481170fa407c85530312185c7348e670116398a047c14302e5022e6ae877707ba1bb40a6816280eb006c751405f800e01ac0428097010e01147ec404f804e00e601c80eb1cb100e6006816f1cc203f4731402781d6396a003c033025601ac158802d001a001401e8027009e368c168809501d604740e0805f00ea0ffc0038039107a191203ace5b008e03bc043405f800a00cc095806b007a009c22c804a809f00b4312804e8097003400280bd01d6443c1ca80971cca012c730404f800a00cc095806b007a009c011804e807b0e8c1d282d905b600f2013c06b004e415c071904900661bd2013c02d0c4a009a02ac0f523a23d4a013c0270e4601ac027c01505dd009e002806b20a600cc095800d1ea606d4577845921ee009a019c06b0066005c08d4033805a015400b806b00be12cc7a9829b04ea0a0c06784e902fa00148298321001a00cc15891ed07ee013c16c82db070601d482b81a31f5a419472985290732418a03ac8290e85017e0168055002e01ac03a904900be022c259829b07a20b6416d816b0ade005c047847520a1023e006801702ee0892045c06b002e022203ac05500be01d2044c00d209e411c00d8eac80eb0154016808903d201a4161809500d600346ca80c905de06941d38074811301ac00b8085801a03da02ac06b005a018c02a4081801a41bc833801b1d6101d60b886bd08861912035c627005901a6312802c8097025c70c8b411c5500b6016804b0256019483680b3027603ac826404b802e02cc826402d805a41f48528f11001a428c1a0804707d2422c87e87a2805b029c01690a50096413400b812b00d2422c032813b018241b2034c43308ea011c638804d82763c42025d0a5005a02cc78880c312020d02018c3df1df900b600690a28037006c21c8041009a00c40168fd880770084824403180821492016c00d002e00ec6cf812f1ff1006e00d84e903a9006e21c8101005a1d241f78439003605b40fb81fd0062397c8188017197a4132018c6270c4604ac00b91f11c9900b60208ff50082) (ReplayFast.packedGroup 6 0xe005c024802d000200140018eb70002001449a400380020014001902f002e412c83d80b31e1e011c7489088800f0004001817a800b001483e8039000640c400b800f209900160018627000a048c82340058c4e00140038efd000e000c00480670075002607781e51f49001e0018020800b00140018e91008e00ea002c0030fa2005c3cc4003800e00f40068003000a1d3c75a40058002065c04680190016071c002800d025202f40a590e722ba43e414188d700a60f3c0218009040a13a45f0841e8017003400580030f9900360008197011a001c002801f001600140f781f1149d002e000800b000e00140cb808d0012007c0088013000a000c747803f1daa3d9c312800c8023002c004802700090026003800500061efc00485aa8017001c002800300161efc09487e50ffa057c1438eb500f60144101400b812e0014003800311da009c47d400780061e2400380030729001e00280290002025c0cb808d0032001c001801d00620a1c005812903a6439c29e400b8002025c0cb808d0032001c00e80030062074c73040078022002c003819700821762005c001000e065c0468019000a000c0118ec31d6a3b04198814f1d79001e000814f000e002c26a8001000a065c04680191bb6000c75e83c3004a1aac85680af0029002e0008197011a006400280030046002c76180111d82147c3568e8301d6006a005c005002200a400280070006002c470809709d2024414e400b8002065c0468019005602bc005402b800a006c7338e6100ba388a00ec003006638aa008c625000f00040cb808d0032000c75c803f003a3c42002c001212e18940008197011a00dc00c40038002065c0468019005600140018fb7022639740e381d103a600bc0a540038002001c0158197011a00d4787800301ba1b9c84b8d19002100d60008197011a0064015800501de04fc7db81c7010603ac835402b805600040cb808d003200d40e3800702a2011c7488e5b02263ed201ac001000e065c0468019004a00d408c802b008e01141108f6310d23daa015c007005607240a886251e3203bc7e04035800e00ac0e48034805700040cb808d0032008c0128f670056012c8558045800206340cb808d0032061c07c8119023a052c022917121de0dac10e807d051e0a340d68bef0596213c6c587e109f60c940cc404b8002001c0cb808d00322e7c089803982a23ee2015c001032e023400c802b038e0132015c0011ece06340cb808d00323c44836801d81d604ea003c007003a00040cb808d003200e402581290fca02f4003802b09ea064c218804f1bf60154143807b01b607dc09c806c80ab044c72b404f8002065c0468019031244bc68184f5032616840ae84ad031e17142a381290fca00946ab8fb10f7a063414387f503a6071408b80d88097001c01c803d09ea0264004403d803a001a015c02b000f2884003402b805600760008197011a006401c801f003a41e40a1875a805700ac01cc007000219fa003c001032e023400c8007006f427c09490e722ba00e401b8e5c8073000404b81131e1e01e47db4037838e07442038be1005f0ac4141805b20d5001e0008197011a00640118007210e42fc0178009212a41dc02382bf1e360744076402f8002065c04680190046009c7b84007805e00dc0038f6f0002065c046801909ea00e40de8e668073044c04e8fc0800f001c0138001032e023400c81291ebe00e4715809702263b546af8f32807300040cb808d01d60062003c001032e023400c8333039e0afc0e880071e6500de0008197011a00640048037212641a40e78f62806f15d43fb8f6e805f00040cb808d005e004c0cd801f0d7100be0008197011a00bc00c40358002065c04680190046031a004c03509ea002404888a68013057c004403580123d8a019c001032e023400c8e8f015e3da2018c001032e023400c8eb11cae02bc837402f9cb200747b0401f80323d8400e8e59022607947d9401d83a603ac8334019832e006437a90488033006400e801e80330064827801f0053062407c912f21de172200fc00120950066000904b005e414400c904908ea007c0d68fa4803f00648248047003d0066000802d208e00640179051209643f41f4855106823e9400fc0ef00610066000802f20a200b4823904b0ca6065c5778215208a007c01490571ea603d405d8189033e1fb430b828300b60ac4393905505be3e9404e85210031007e3298aef003d00be000814e805b00040168fa50226393482583ef02ba3d4a016c00120963d4c015c4f5013900a600080350f82023408d401da08e009c7a9401b800204fc006c00d012e396c07783051c6d0036006801b003a3dbc013c4f501310076000909e803700040f8813e801b0004006809719ce397401280158176147c43f9137133a0f9c42384d70a9a129c2e3859f1205003604b8e668013297c00b8f4f01d60652002cf650003000402280051fdd001e0898e2a8003000402c8ee8800b188c00340018002002400b8213000a002400e80230002001c384878921ca10c40068129102200540fe8041025e3fd200aceb1025a442475f400d800e00043c482390b0e439400280090046003400a8629012a03ac025895508ce072c00d813b038212e2002c005003a000401380751fd1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36421 : (runProg 6 (evenMask 217) (s36421,get4 s36421 0) p36421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h21 h35 h50 h51 h52 h57 h66 h74 h77 h85 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s36421 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R (R Z7438 u52 52) u77 77),(R u65 Z25 65)⟩,⟨(R Z1119 u21 21),Z4951,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1863,Z5559,Z1863,Z1863⟩,⟨(R u48 Z2471 48),(R Z6656 u52 52),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z331,Z3651,(R (R Z7648 u21 21) u85 85),Z331⟩,⟨(R (R Z1306 u81 81) u121 121),Z5097,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u35 Z1995 35),Z5775,(R u35 Z1995 35),(R u35 Z1995 35)⟩,⟨Z2797,Z6888,Z2797,Z2797⟩⟩,⟨⟨Z557,Z3854,Z557,Z557⟩,⟨(R u32 Z1430 32),Z5198,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2162,(R Z6036 u74 74),Z2162,Z2162⟩,⟨(R u115 Z3043 115),Z7099,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨(R Z774 u77 77),Z4793,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1604 96),Z5312,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2315,Z6352,Z2315,Z2315⟩,⟨Z3236,(R Z7269 u74 74),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3501,Z7493,(R (R Z164 u2 2) u3 3)⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨(R u5 Z1891 5),Z5585,(R u5 Z1891 5),(R u5 Z1891 5)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6735,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z359,Z3701,(R (R Z7672 u21 21) u85 85),Z359⟩,⟨Z1348,Z5132,Z1348,Z1348⟩,⟨(R Z2029 u99 99),Z5827,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u115 Z2832 115),(R Z6926 u52 52),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z616,Z3873,Z616,Z616⟩,⟨Z1482,Z5233,Z1482,Z1482⟩,⟨(R u35 Z2204 35),Z6120,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3104,(R Z7146 u52 52),Z3104,Z3104⟩⟩,⟨⟨Z920,Z4860,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5374,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z6412,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7314 u52 52),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3555,Z7543,(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1203 32),Z5043,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1951,Z5685,Z1951,Z1951⟩,⟨Z2673,(R Z6782 u77 77),Z2673,Z2673⟩⟩,⟨⟨Z405,Z3741,(R Z7691 u52 52),Z405⟩,⟨Z1376,Z5151,Z1376,Z1376⟩,⟨(R u112 Z2067 112),Z5865,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,(R (R Z6980 u21 21) u85 85),Z2892,Z2892⟩⟩,⟨⟨Z679,Z4735,Z679,Z679⟩,⟨(R u32 Z1523 32),Z5265,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2241 u99 99),(R (R (R Z6188 u21 21) u74 74) u85 85),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R (R (R Z7190 u21 21) u74 74) u77 77) u85 85),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z989,Z4900,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5406,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,(R (R Z7341 u21 21) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z288,Z3616,(R Z7606 u52 52),Z288⟩,⟨(R u96 Z1242 96),Z5069,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1971,Z5730,Z1971,Z1971⟩,⟨Z2750,(R (R Z6824 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z519,Z3813,Z7845,Z519⟩,⟨Z1403,Z5174,Z1403,Z1403⟩,⟨(R (R Z2130 u97 97) u121 121),Z5978,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2999,Z7057,Z2999,Z2999⟩⟩,⟨⟨Z737,Z4763,Z737,Z737⟩,⟨Z1572,Z5292,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z6276,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3189,(R (R (R Z7228 u21 21) u74 74) u85 85),Z3189,Z3189⟩⟩,⟨⟨Z1027,Z4923,Z1027,Z1027⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5520,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2432 112),(R (R Z6485 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3417,(R (R Z7417 u52 52) u77 77),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3462,(R Z7443 u77 77),(R u65 Z117 65)⟩,⟨Z1137,Z4972,Z1137,Z1137⟩,⟨(R Z1867 u99 99),Z5565,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u112 Z2475 112),Z6680,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z335,Z3658,(R (R Z7660 u21 21) u85 85),Z335⟩,⟨Z1316,Z5107,Z1316,Z1316⟩,⟨Z2006,Z5788,Z2006,Z2006⟩,⟨Z2807,Z6899,Z2807,Z2807⟩⟩,⟨⟨Z561,Z3859,Z561,Z561⟩,⟨(R u96 Z1444 96),Z5203,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2168,Z6050,Z2168,Z2168⟩,⟨Z3052,(R (R Z7107 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4812,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),Z5332,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2327,(R (R Z6356 u21 21) u85 85),Z2327,Z2327⟩,⟨Z3251,(R (R Z7280 u52 52) u74 74),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z174,Z3509,(R (R Z7501 u21 21) u85 85),Z174⟩,⟨Z1180,Z5017,Z1180,Z1180⟩,⟨(R (R Z1919 u69 69) u97 97),Z5597,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R Z6748 u74 74),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨Z374,Z3707,(R (R (R Z7676 u21 21) u52 52) u85 85),Z374⟩,⟨(R Z1356 u74 74),Z5137,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2038 48),Z5834,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2862 u52 52),Z6948,(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z622,Z3877,Z622,Z622⟩,⟨(R Z1490 u21 21),Z5247,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u35 Z2209 35),(R (R Z6124 u21 21) u85 85),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3109,(R Z7161 u52 52),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4864,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5380,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z6436,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3318,Z7325,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3564,(R (R Z7570 u21 21) u85 85),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1212 32),Z5052,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1956,Z5691,Z1956,Z1956⟩,⟨(R u49 Z2686 49),(R (R Z6794 u21 21) u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3760,Z7711,(R (R Z455 u74 74) u77 77)⟩,⟨Z1381,Z5158,Z1381,Z1381⟩,⟨(R u112 Z2074 112),Z5872,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,(R Z7010 u52 52),Z2962,Z2962⟩⟩,⟨⟨Z692,Z4743,Z692,Z692⟩,⟨(R u32 Z1534 32),Z5270,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2248 48),(R (R Z6212 u52 52) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R (R (R Z7196 u52 52) u74 74) u77 77),Z3158,Z3158⟩⟩,⟨⟨Z995,Z4907,Z995,Z995⟩,⟨(R (R Z1734 u2 2) u33 33),Z5417,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2404 48),(R (R Z6468 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3359,Z7350,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3620,(R (R Z7635 u21 21) u85 85),(R (R Z295 u66 66) u69 69)⟩,⟨Z1254,Z5074,Z1254,Z1254⟩,⟨Z1977,Z5743,Z1977,Z1977⟩,⟨Z2774,(R (R Z6828 u21 21) u85 85),Z2774,Z2774⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3826,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1408,Z5179,Z1408,Z1408⟩,⟨Z2136,Z6004,Z2136,Z2136⟩,⟨Z3018,(R (R (R Z7070 u21 21) u77 77) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z741,Z4768,Z741,Z741⟩,⟨(R u32 Z1576 32),Z5297,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z6286,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3193,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3193,Z3193⟩⟩,⟨⟨Z1031,Z4930,Z1031,Z1031⟩,⟨Z1818,Z5528,Z1818,Z1818⟩,⟨(R u112 Z2436 112),(R (R Z6492 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u99 99),Z3467,(R Z7466 u77 77),(R Z139 u99 99)⟩,⟨Z1141,Z4992,Z1141,Z1141⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨(R u112 Z2479 112),Z6704,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3668,(R (R Z7664 u21 21) u85 85),(R Z348 u69 69)⟩,⟨Z1327,Z5111,Z1327,Z1327⟩,⟨Z2018,Z5815,Z2018,Z2018⟩,⟨(R u115 Z2818 115),(R Z6906 u74 74),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨(R u96 Z1452 96),Z5211,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2184 u74 74),Z6076,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3080,(R (R (R Z7112 u21 21) u52 52) u85 85),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4824,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5353,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,Z6392,Z2335,Z2335⟩,⟨Z3260,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z186,Z3515,(R (R (R Z7506 u21 21) u52 52) u85 85),Z186⟩,⟨Z1194,Z5030,Z1194,Z1194⟩,⟨Z1924,Z5652,Z1924,Z1924⟩,⟨(R u115 Z2659 115),(R (R Z6758 u52 52) u74 74),(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨Z379,Z3713,(R (R Z7680 u21 21) u85 85),Z379⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z5841,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2867,(R (R Z6971 u21 21) u85 85),Z2867,Z2867⟩⟩,⟨⟨(R u5 Z632 5),Z3881,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R Z1514 u85 85),Z5253,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2227,Z6154,Z2227,Z2227⟩,⟨(R Z3127 u57 57),(R Z7174 u74 74),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4881,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5393,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6448,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,(R (R Z7332 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3575,(R (R Z7574 u21 21) u85 85),(R u5 Z255 5)⟩,⟨(R u32 Z1219 32),Z5059,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1960,Z5703,Z1960,Z1960⟩,⟨(R u49 Z2698 49),(R Z6812 u52 52),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z478,Z3764,(R Z7804 u52 52),Z478⟩,⟨Z1389,Z5165,Z1389,Z1389⟩,⟨(R (R Z2104 u33 33) u57 57),Z5934,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2985,(R Z7039 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4749,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1548 96),Z5275,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6242,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3175,(R Z7207 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z1015 u52 52),Z4913,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1749,Z5459,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R (R Z6473 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R Z7386 u52 52),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z300,Z3637,(R (R Z7639 u21 21) u85 85),Z300⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5080,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1984 35),Z5749,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6842 u52 52),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z541,Z3830,Z541,Z541⟩,⟨Z1412,Z5184,Z1412,Z1412⟩,⟨Z2143,Z6012,Z2143,Z2143⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7076 u52 52) u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z746,Z4777,Z746,Z746⟩,⟨(R u32 Z1580 32),Z5302,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,(R (R (R Z6302 u21 21) u77 77) u85 85),Z2305,Z2305⟩,⟨Z3208,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3208,Z3208⟩⟩,⟨⟨Z1039,Z4935,Z1039,Z1039⟩,⟨(R u35 Z1825 35),Z5537,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u48 Z2460 48),Z6528,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3432,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3495,(R (R Z7475 u52 52) u77 77),Z160⟩,⟨Z1147,Z4998,Z1147,Z1147⟩,⟨(R u5 Z1880 5),Z5576,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u112 Z2483 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z353,Z3680,(R (R Z7668 u21 21) u85 85),Z353⟩,⟨Z1337,Z5126,Z1337,Z1337⟩,⟨(R Z2025 u99 99),Z5821,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2822,(R (R Z6920 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z591,Z3868,Z591,Z591⟩,⟨Z1466,Z5225,Z1466,Z1466⟩,⟨(R Z2188 u74 74),Z6100,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3094,(R (R Z7116 u21 21) u85 85),Z3094,Z3094⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4843,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1636 32),Z5361,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2345 u77 77),(R (R Z6401 u21 21) u85 85),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7300 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3536,(R (R Z7510 u21 21) u85 85),(R Z190 u66 66)⟩,⟨(R Z1198 u85 85),Z5036,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1943,Z5671,Z1943,Z1943⟩,⟨(R u115 Z2663 115),(R Z6773 u52 52),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z385,Z3722,(R (R Z7684 u21 21) u85 85),Z385⟩,⟨Z1370,Z5146,Z1370,Z1370⟩,⟨(R u112 Z2058 112),Z5852,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2879,(R (R (R Z6976 u21 21) u52 52) u85 85),Z2879,Z2879⟩⟩,⟨⟨Z671,Z3885,Z671,Z671⟩,⟨(R (R Z1518 u77 77) u85 85),Z5260,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R Z2237 u99 99),(R (R Z6176 u74 74) u77 77),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3135,(R (R Z7182 u52 52) u74 74),Z3135,Z3135⟩⟩,⟨⟨Z970,Z4888,Z970,Z970⟩,⟨(R u96 Z1654 96),Z5399,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R (R Z6453 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R (R (R Z7337 u21 21) u52 52) u85 85),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z263,Z3593,Z7578,Z263⟩,⟨(R u96 Z1235 96),Z5065,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1967,Z5712,Z1967,Z1967⟩,⟨Z2743,(R (R Z6819 u21 21) u85 85),Z2743,Z2743⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3771,Z7814,(R (R Z483 u2 2) u9 9)⟩,⟨Z1398,Z5170,Z1398,Z1398⟩,⟨Z2110,Z5960,Z2110,Z2110⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7049 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4757,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1558 96),Z5285,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2269 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3180,(R Z7220 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z1019,Z4917,Z1019,Z1019⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5497,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2428 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u5 Z314 5),Z3644,(R (R Z7644 u21 21) u85 85),(R u5 Z314 5)⟩,⟨Z1286,Z5086,Z1286,Z1286⟩,⟨Z1991,Z5766,Z1991,Z1991⟩,⟨(R Z2786 u114 114),Z6862,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z547,Z3847,Z547,Z547⟩,⟨(R u32 Z1420 32),Z5189,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2153,Z6020,Z2153,Z2153⟩,⟨(R u115 Z3033 115),Z7082,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z768,Z4785,Z768,Z768⟩,⟨(R u96 Z1600 96),Z5306,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,(R (R Z6328 u52 52) u77 77),Z2311,Z2311⟩,⟨Z3228,(R (R Z7251 u52 52) u74 74),Z3228,Z3228⟩⟩,⟨⟨Z1112,Z4944,Z1112,Z1112⟩,⟨Z1857,Z5544,Z1857,Z1857⟩,⟨(R u48 Z2465 48),Z6560,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z3456,(R Z7440 u77 77),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨Z1121,Z4960,Z1121,Z1121⟩,⟨Z1864,Z5560,Z1864,Z1864⟩,⟨(R u112 Z2472 112),(R Z6660 u52 52),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z332,Z3653,(R (R Z7649 u21 21) u85 85),Z332⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨(R u35 Z1996 35),Z5777,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨Z2801,(R (R Z6889 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z558,Z3855,Z558,Z558⟩,⟨(R u32 Z1431 32),Z5200,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2164,Z6038,Z2164,Z2164⟩,⟨Z3044,(R Z7101 u52 52),Z3044,Z3044⟩⟩,⟨⟨Z775,Z4795,Z775,Z775⟩,⟨(R u96 Z1605 96),Z5328,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2318,(R (R Z6353 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3248,(R Z7270 u74 74),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3503,Z7494,(R (R Z165 u2 2) u3 3)⟩,⟨Z1168,Z5013,Z1168,Z1168⟩,⟨(R Z1892 u33 33),Z5586,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z6736 u21 21) u85 85),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z360,Z3703,(R (R (R Z7673 u21 21) u52 52) u85 85),Z360⟩,⟨Z1351,Z5133,Z1351,Z1351⟩,⟨Z2030,Z5830,Z2030,Z2030⟩,⟨Z2833,(R (R (R Z6934 u21 21) u77 77) u85 85),Z2833,Z2833⟩⟩,⟨⟨(R Z617 u74 74),Z3874,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨Z2205,(R (R Z6121 u21 21) u85 85),Z2205,Z2205⟩,⟨Z3105,Z7150,Z3105,Z3105⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4861,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5375,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R Z6425 u52 52),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7318,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3559,(R Z7546 u52 52),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1206 32),Z5045,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1953,Z5686,Z1953,Z1953⟩,⟨Z2674,(R Z6783 u77 77),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7695,(R u65 Z446 65)⟩,⟨Z1377,Z5152,Z1377,Z1377⟩,⟨(R u112 Z2070 112),Z5868,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R (R Z6981 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z680,Z4737,Z680,Z680⟩,⟨(R u32 Z1531 32),Z5266,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2242,(R Z6196 u74 74),Z2242,Z2242⟩,⟨(R Z3155 u117 117),(R (R Z7191 u74 74) u77 77),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z990,Z4902,Z990,Z990⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨Z2401,(R (R Z6464 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3352,(R (R Z7342 u21 21) u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z289,Z3617,Z7623,Z289⟩,⟨(R u96 Z1244 96),Z5070,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1972,Z5731,Z1972,Z1972⟩,⟨Z2754,(R (R Z6825 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z522,Z3820,Z522,Z522⟩,⟨Z1405,Z5176,Z1405,Z1405⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z5981 u21 21) u85 85),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3005,(R Z7062 u52 52),Z3005,Z3005⟩⟩,⟨⟨Z738,Z4764,Z738,Z738⟩,⟨(R u32 Z1573 32),Z5293,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z6278,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3190,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3190,Z3190⟩⟩,⟨⟨Z1028,Z4926,Z1028,Z1028⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5522,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2433 112),(R (R Z6486 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3418,(R Z7418 u77 77),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3463,(R (R Z7462 u52 52) u77 77),(R u65 Z125 65)⟩,⟨Z1138,Z4973,Z1138,Z1138⟩,⟨(R Z1868 u99 99),Z5566,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u112 Z2476 112),Z6684,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z336,Z3660,(R (R (R Z7661 u21 21) u52 52) u85 85),Z336⟩,⟨Z1317,Z5108,Z1317,Z1317⟩,⟨Z2007,Z5800,Z2007,Z2007⟩,⟨(R Z2808 u51 51),(R Z6903 u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z562,Z3860,Z562,Z562⟩,⟨(R u96 Z1446 96),Z5204,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2170,(R (R Z6053 u21 21) u85 85),Z2170,Z2170⟩,⟨Z3075,(R (R Z7108 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4816,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1624,Z5333,Z1624,Z1624⟩,⟨Z2329,(R Z6380 u52 52),Z2329,Z2329⟩,⟨Z3252,(R (R Z7281 u52 52) u74 74),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z177,Z3510,(R (R Z7502 u21 21) u85 85),Z177⟩,⟨Z1184,Z5019,Z1184,Z1184⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5603,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨Z375,Z3708,(R (R (R Z7677 u21 21) u52 52) u85 85),Z375⟩,⟨(R Z1357 u74 74),Z5138,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u48 Z2039 48),Z5837,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,Z6956,Z2864,Z2864⟩⟩,⟨⟨(R u5 Z626 5),Z3878,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨Z1499,Z5248,Z1499,Z1499⟩,⟨Z2212,(R Z6146 u52 52),Z2212,Z2212⟩,⟨Z3115,(R Z7162 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z936,Z4866,Z936,Z936⟩,⟨(R u96 Z1647 96),Z5389,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z6440,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3320,(R Z7326 u52 52),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z3566,(R (R Z7571 u21 21) u85 85),(R (R u5 Z218 5) u21 21)⟩,⟨(R u32 Z1215 32),Z5053,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1957,Z5692,Z1957,Z1957⟩,⟨(R u49 Z2687 49),(R Z6800 u52 52),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z471,Z3761,(R Z7720 u52 52),Z471⟩,⟨Z1383,Z5160,Z1383,Z1383⟩,⟨(R u112 Z2076 112),Z5879,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7014,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z694,Z4744,Z694,Z694⟩,⟨(R u32 Z1535 32),Z5271,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),(R Z6216 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3163,(R (R Z7200 u74 74) u77 77),Z3163,Z3163⟩⟩,⟨⟨Z997,Z4909,Z997,Z997⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5430,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R (R (R Z6469 u21 21) u52 52) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3363,Z7360,Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3632,(R (R Z7636 u21 21) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1255,Z5076,Z1255,Z1255⟩,⟨(R u35 Z1978 35),Z5744,(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2775,Z6831,Z2775,Z2775⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3827,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1409,Z5181,Z1409,Z1409⟩,⟨Z2138,(R Z6005 u52 52),Z2138,Z2138⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7071 u77 77),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z742,Z4772,Z742,Z742⟩,⟨(R u32 Z1577 32),Z5298,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),Z6288,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3205,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3205,Z3205⟩⟩,⟨⟨Z1036,Z4931,Z1036,Z1036⟩,⟨(R u35 Z1819 35),Z5529,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u112 Z2437 112),(R Z6510 u52 52),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3488,(R (R Z7468 u52 52) u77 77),Z141⟩,⟨(R Z1142 u85 85),Z4994,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1874,Z5573,Z1874,Z1874⟩,⟨(R u112 Z2480 112),Z6710,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3672,(R (R Z7665 u21 21) u85 85),(R Z349 u69 69)⟩,⟨Z1329,Z5113,Z1329,Z1329⟩,⟨Z2019,Z5816,Z2019,Z2019⟩,⟨(R u115 Z2819 115),(R (R Z6911 u52 52) u74 74),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨Z567,Z3864,Z567,Z567⟩,⟨(R u96 Z1456 96),Z5217,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2185 u74 74),(R Z6080 u52 52),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3081,(R (R Z7113 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4837,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5356,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2338,Z6396,Z2338,Z2338⟩,⟨Z3261,(R Z7296 u77 77),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z187,Z3528,(R (R Z7507 u21 21) u85 85),Z187⟩,⟨(R Z1195 u85 85),Z5032,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1930,Z5658,Z1930,Z1930⟩,⟨(R u115 Z2660 115),(R Z6761 u74 74),(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z380,Z3715,(R (R Z7681 u21 21) u85 85),Z380⟩,⟨Z1362,Z5143,Z1362,Z1362⟩,⟨(R u48 Z2047 48),Z5842,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2869,(R (R Z6972 u21 21) u85 85),Z2869,Z2869⟩⟩,⟨⟨(R u5 Z633 5),Z3882,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R Z1515 u77 77),Z5254,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2228,Z6156,Z2228,Z2228⟩,⟨(R Z3130 u57 57),(R (R (R Z7176 u21 21) u74 74) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4883,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5395,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R (R Z6449 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,(R (R Z7333 u21 21) u85 85),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3579,(R (R Z7575 u21 21) u85 85),(R u5 Z257 5)⟩,⟨(R u32 Z1221 32),Z5061,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1962,Z5704,Z1962,Z1962⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3765,(R Z7807 u52 52),(R (R Z480 u2 2) u9 9)⟩,⟨Z1390,Z5166,Z1390,Z1390⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5943,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R Z7040 u74 74),Z2988,Z2988⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4751,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1549 96),Z5276,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2259 48),(R (R Z6245 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3176,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3176,Z3176⟩⟩,⟨⟨Z1016,Z4914,Z1016,Z1016⟩,⟨(R (R Z1759 u97 97) u114 114),Z5480,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2409 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,Z7395,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z308,Z3639,(R (R Z7640 u21 21) u85 85),Z308⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5081,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1988 35),Z5760,(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6857 u52 52),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z542,Z3831,Z542,Z542⟩,⟨(R u32 Z1414 32),Z5185,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,Z6014,Z2144,Z2144⟩,⟨(R u115 Z3030 115),(R Z7077 u77 77),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z748,Z4778,Z748,Z748⟩,⟨(R u32 Z1581 32),Z5303,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2306,(R (R (R Z6304 u21 21) u77 77) u85 85),Z2306,Z2306⟩,⟨Z3210,(R Z7241 u74 74),Z3210,Z3210⟩⟩,⟨⟨Z1040,Z4936,Z1040,Z1040⟩,⟨(R u35 Z1827 35),Z5540,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u48 Z2461 48),(R Z6548 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,(R (R (R Z7430 u21 21) u77 77) u85 85),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3496,(R (R Z7476 u52 52) u77 77),Z161⟩,⟨Z1148,Z5000,Z1148,Z1148⟩,⟨(R u5 Z1881 5),Z5577,(R u5 Z1881 5),(R u5 Z1881 5)⟩,⟨(R u112 Z2484 112),Z6720,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z354,Z3688,(R (R Z7669 u21 21) u85 85),Z354⟩,⟨Z1338,Z5127,Z1338,Z1338⟩,⟨(R Z2026 u99 99),Z5822,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2823,Z6921,Z2823,Z2823⟩⟩,⟨⟨Z600,Z3869,Z600,Z600⟩,⟨Z1472,Z5227,Z1472,Z1472⟩,⟨Z2189,(R Z6104 u74 74),Z2189,Z2189⟩,⟨Z3100,(R (R Z7117 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4847,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1638 32),Z5362,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2346 u77 77),(R (R Z6402 u21 21) u85 85),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7301 u52 52) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3540,(R (R Z7511 u21 21) u85 85),(R Z191 u66 66)⟩,⟨Z1199,Z5038,Z1199,Z1199⟩,⟨Z1946,Z5679,Z1946,Z1946⟩,⟨(R u115 Z2664 115),(R Z6779 u77 77),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z392,Z3724,(R (R Z7685 u21 21) u85 85),Z392⟩,⟨Z1371,Z5147,Z1371,Z1371⟩,⟨(R u112 Z2061 112),Z5858,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2888,(R (R Z6977 u21 21) u85 85),Z2888,Z2888⟩⟩,⟨⟨Z676,Z3886,Z676,Z676⟩,⟨(R u32 Z1520 32),Z5262,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2238,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2238,Z2238⟩,⟨Z3141,(R Z7186 u74 74),Z3141,Z3141⟩⟩,⟨⟨(R u115 Z971 115),Z4890,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u96 Z1655 96),Z5401,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R (R Z6454 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R (R Z7338 u21 21) u85 85),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z267,Z3613,(R Z7582 u52 52),Z267⟩,⟨(R u96 Z1236 96),Z5066,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1968,Z5713,Z1968,Z1968⟩,⟨Z2744,(R (R Z6821 u21 21) u85 85),Z2744,Z2744⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3773,Z7817,(R (R Z484 u2 2) u9 9)⟩,⟨Z1399,Z5171,Z1399,Z1399⟩,⟨Z2113,(R Z5964 u74 74),Z2113,Z2113⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7053 u77 77),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z724,Z4758,Z724,Z724⟩,⟨(R u96 Z1559 96),Z5287,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2273 112),(R Z6270 u52 52),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3181,(R (R Z7221 u52 52) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z1021,Z4919,Z1021,Z1021⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5501,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2429 112),(R (R Z6479 u21 21) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3412,(R Z7412 u77 77),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u5 Z315 5),Z3645,(R (R Z7645 u21 21) u85 85),(R u5 Z315 5)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5087,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z1992,Z5768,Z1992,Z1992⟩,⟨Z2787,(R Z6863 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z548,Z3848,Z548,Z548⟩,⟨(R u32 Z1424 32),Z5192,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2155,Z6022,Z2155,Z2155⟩,⟨(R u115 Z3034 115),(R (R Z7083 u21 21) u85 85),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z770,Z4789,Z770,Z770⟩,⟨(R u96 Z1601 96),Z5308,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2312,(R Z6332 u77 77),Z2312,Z2312⟩,⟨Z3233,(R (R Z7266 u52 52) u74 74),Z3233,Z3233⟩⟩,⟨⟨Z1113,Z4946,Z1113,Z1113⟩,⟨Z1858,Z5547,Z1858,Z1858⟩,⟨(R u48 Z2466 48),Z6616,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,(R Z7434 u77 77),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3458,(R Z7441 u77 77),(R u65 Z115 65)⟩,⟨Z1133,Z4969,Z1133,Z1133⟩,⟨(R Z1865 u99 99),Z5563,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2473 112),(R Z6664 u52 52),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z333,Z3654,(R (R Z7650 u21 21) u85 85),Z333⟩,⟨Z1312,Z5104,Z1312,Z1312⟩,⟨Z1997,Z5784,Z1997,Z1997⟩,⟨Z2802,Z6890,Z2802,Z2802⟩⟩,⟨⟨Z559,Z3856,Z559,Z559⟩,⟨(R u32 Z1432 32),Z5201,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2165,Z6040,Z2165,Z2165⟩,⟨(R u115 Z3045 115),Z7103,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z777,Z4797,Z777,Z777⟩,⟨(R u96 Z1606 96),Z5330,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2319,(R (R Z6354 u21 21) u85 85),Z2319,Z2319⟩,⟨Z3249,(R Z7271 u74 74),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3505,Z7496,(R Z166 u3 3)⟩,⟨(R Z1172 u21 21),Z5014,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1899,Z5593,Z1899,Z1899⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6738,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z366,Z3704,(R (R (R Z7674 u21 21) u52 52) u85 85),Z366⟩,⟨(R Z1354 u74 74),Z5134,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2032 48),Z5831,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2837 u117 117),Z6946,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u5 Z620 5),Z3875,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R Z1487 u21 21),Z5242,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u35 Z2206 35),(R (R Z6122 u21 21) u85 85),(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3107,Z7156,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4862,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5376,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6432,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7320 u21 21) u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3560,(R (R Z7567 u21 21) u85 85),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1209 32),Z5046,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1954,Z5687,Z1954,Z1954⟩,⟨(R Z2680 u114 114),(R (R Z6787 u52 52) u77 77),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R Z7706 u52 52),(R u65 Z447 65)⟩,⟨Z1378,Z5153,Z1378,Z1378⟩,⟨(R u112 Z2071 112),Z5870,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z6985,Z2958,Z2958⟩⟩,⟨⟨Z688,Z4739,Z688,Z688⟩,⟨(R u32 Z1532 32),Z5267,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),(R Z6208 u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7192 u74 74) u77 77),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z991,Z4903,Z991,Z991⟩,⟨Z1723,Z5413,Z1723,Z1723⟩,⟨(R u48 Z2402 48),(R (R Z6465 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3355,Z7343,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z293,Z3618,Z7625,Z293⟩,⟨(R u96 Z1245 96),Z5071,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1974,Z5733,Z1974,Z1974⟩,⟨Z2758,(R (R Z6826 u21 21) u85 85),Z2758,Z2758⟩⟩,⟨⟨Z531,Z3821,Z531,Z531⟩,⟨Z1406,Z5177,Z1406,Z1406⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z5982 u21 21) u85 85),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3006,Z7066,Z3006,Z3006⟩⟩,⟨⟨Z739,Z4766,Z739,Z739⟩,⟨(R u32 Z1574 32),Z5294,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z6282,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3191,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3191,Z3191⟩⟩,⟨⟨Z1029,Z4927,Z1029,Z1029⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5525,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2434 112),(R (R Z6488 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3420,(R Z7421 u77 77),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3464,(R Z7463 u77 77),(R u65 Z126 65)⟩,⟨Z1139,Z4975,Z1139,Z1139⟩,⟨(R Z1869 u99 99),Z5568,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u112 Z2477 112),Z6686,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z346,Z3663,(R (R Z7662 u21 21) u85 85),Z346⟩,⟨Z1321,Z5109,Z1321,Z1321⟩,⟨Z2013,Z5801,Z2013,Z2013⟩,⟨(R Z2810 u51 51),(R Z6904 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z563,Z3861,Z563,Z563⟩,⟨(R u96 Z1450 96),Z5206,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,(R (R Z6054 u21 21) u85 85),Z2176,Z2176⟩,⟨(R Z3077 u52 52),(R (R Z7110 u21 21) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4819,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z5338,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2332,Z6384,Z2332,Z2332⟩,⟨Z3253,(R Z7288 u74 74),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z184,Z3512,(R (R Z7504 u21 21) u85 85),Z184⟩,⟨Z1191,Z5028,Z1191,Z1191⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5624,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6753 u74 74),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z377,Z3710,(R (R Z7678 u21 21) u85 85),Z377⟩,⟨(R Z1358 u74 74),Z5140,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u48 Z2041 48),Z5839,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2865 u52 52),(R (R Z6959 u21 21) u85 85),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u5 Z627 5),Z3879,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨Z1505,Z5250,Z1505,Z1505⟩,⟨Z2218,(R Z6148 u52 52),Z2218,Z2218⟩,⟨Z3121,Z7172,Z3121,Z3121⟩⟩,⟨⟨Z941,Z4875,Z941,Z941⟩,⟨(R u96 Z1648 96),Z5390,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6442,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3322,Z7327,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z247,Z3572,(R (R (R Z7572 u21 21) u52 52) u85 85),Z247⟩,⟨(R u32 Z1216 32),Z5056,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1958,Z5694,Z1958,Z1958⟩,⟨(R u49 Z2692 49),(R (R Z6806 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z472,Z3762,(R Z7722 u52 52),Z472⟩,⟨Z1385,Z5163,Z1385,Z1385⟩,⟨Z2083,(R Z5887 u74 74),Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),Z7032,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z4745,Z695,Z695⟩,⟨(R u96 Z1546 96),Z5272,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),(R Z6224 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R Z7202 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z1001,Z4910,Z1001,Z1001⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5452,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R (R (R Z6470 u21 21) u52 52) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3375,Z7375,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3633,(R (R (R Z7637 u21 21) u52 52) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5077,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1980,Z5745,Z1980,Z1980⟩,⟨Z2776,(R Z6833 u52 52),Z2776,Z2776⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3828,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1410,Z5182,Z1410,Z1410⟩,⟨Z2140,(R Z6006 u52 52),Z2140,Z2140⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7074 u77 77),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z743,Z4773,Z743,Z743⟩,⟨(R u32 Z1578 32),Z5299,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2292,Z6290,Z2292,Z2292⟩,⟨Z3206,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z1037,Z4932,Z1037,Z1037⟩,⟨(R u35 Z1820 35),Z5531,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u48 Z2456 48),(R Z6512 u52 52),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3428,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3489,(R Z7472 u77 77),Z158⟩,⟨(R Z1143 u85 85),Z4995,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u5 Z1875 5),Z5574,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u112 Z2481 112),Z6712,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3675,(R (R Z7666 u21 21) u85 85),(R Z350 u69 69)⟩,⟨Z1333,Z5114,Z1333,Z1333⟩,⟨Z2023,Z5817,Z2023,Z2023⟩,⟨(R u115 Z2820 115),(R Z6914 u74 74),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z588,Z3866,Z588,Z588⟩,⟨(R u96 Z1457 96),Z5220,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2186 u74 74),Z6084,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3082,(R (R Z7114 u21 21) u85 85),Z3082,Z3082⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4839,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1631 32),Z5357,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2343 u77 77),Z6398,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3262,(R Z7297 u77 77),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3531,(R (R Z7508 u21 21) u85 85),(R Z188 u66 66)⟩,⟨(R Z1196 u85 85),Z5034,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1931,Z5666,Z1931,Z1931⟩,⟨(R u115 Z2661 115),(R Z6764 u77 77),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨Z382,Z3716,(R (R Z7682 u21 21) u85 85),Z382⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨(R u48 Z2048 48),Z5848,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2870,(R (R Z6974 u21 21) u85 85),Z2870,Z2870⟩⟩,⟨⟨Z634,Z3883,Z634,Z634⟩,⟨(R (R Z1516 u77 77) u85 85),Z5256,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2231,Z6166,Z2231,Z2231⟩,⟨(R Z3131 u57 57),(R Z7177 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z967,Z4885,Z967,Z967⟩,⟨(R u96 Z1652 96),Z5396,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,(R (R Z7335 u21 21) u85 85),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z261,Z3589,(R (R Z7576 u21 21) u85 85),Z261⟩,⟨(R u96 Z1229 96),Z5062,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1963,Z5706,Z1963,Z1963⟩,⟨Z2736,Z6814,Z2736,Z2736⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3767,Z7808,(R (R Z481 u2 2) u9 9)⟩,⟨Z1396,Z5167,Z1396,Z1396⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5954,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R (R (R Z7041 u21 21) u74 74) u85 85),Z2991,Z2991⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4752,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1556 96),Z5280,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2260 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3177,(R Z7216 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z1017,Z4915,Z1017,Z1017⟩,⟨(R (R Z1760 u66 66) u97 97),Z5481,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2410 48),(R (R Z6476 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R (R (R Z7399 u21 21) u77 77) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z309,Z3641,(R (R Z7641 u21 21) u85 85),Z309⟩,⟨Z1281,Z5082,Z1281,Z1281⟩,⟨(R u35 Z1989 35),Z5761,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6860,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z544,Z3832,Z544,Z544⟩,⟨(R u32 Z1418 32),Z5186,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2145,Z6016,Z2145,Z2145⟩,⟨Z3031,(R Z7078 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z749,Z4779,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5304,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2308,(R Z6311 u77 77),Z2308,Z2308⟩,⟨Z3211,(R (R Z7242 u52 52) u74 74),Z3211,Z3211⟩⟩,⟨⟨Z1041,Z4938,Z1041,Z1041⟩,⟨(R Z1844 u52 52),Z5541,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2462 48),Z6552,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,(R (R (R Z7431 u21 21) u77 77) u85 85),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3498,(R Z7484 u77 77),(R (R Z162 u2 2) u3 3)⟩,⟨Z1154,Z5001,Z1154,Z1154⟩,⟨(R u5 Z1886 5),Z5582,(R u5 Z1886 5),(R u5 Z1886 5)⟩,⟨(R u112 Z2485 112),Z6723,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z356,Z3697,(R (R Z7670 u21 21) u85 85),Z356⟩,⟨Z1340,Z5130,Z1340,Z1340⟩,⟨Z2027,Z5824,Z2027,Z2027⟩,⟨(R u115 Z2830 115),Z6922,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R Z612 u74 74),Z3870,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1473,Z5228,Z1473,Z1473⟩,⟨(R u35 Z2191 35),Z6108,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3101,Z7127,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4848,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1639 32),Z5366,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2347 u77 77),(R (R Z6403 u21 21) u85 85),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7305 u77 77),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3543,(R Z7525 u52 52),(R Z193 u66 66)⟩,⟨(R Z1200 u85 85),Z5040,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1948,Z5680,Z1948,Z1948⟩,⟨Z2671,(R Z6780 u77 77),Z2671,Z2671⟩⟩,⟨⟨Z403,Z3733,(R (R Z7686 u21 21) u85 85),Z403⟩,⟨Z1374,Z5149,Z1374,Z1374⟩,⟨(R u112 Z2064 112),Z5859,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2890,(R (R Z6978 u21 21) u85 85),Z2890,Z2890⟩⟩,⟨⟨Z677,Z4733,Z677,Z677⟩,⟨(R u32 Z1521 32),Z5263,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2239 u99 99),(R (R (R Z6186 u21 21) u74 74) u85 85),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3147,(R (R Z7188 u74 74) u77 77),Z3147,Z3147⟩⟩,⟨⟨(R u115 Z972 115),Z4892,(R u115 Z972 115),(R u115 Z972 115)⟩,⟨(R u96 Z1656 96),Z5402,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),(R (R Z6456 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,(R (R Z7339 u21 21) u85 85),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z273 u2 2),Z3614,Z7583,(R Z273 u2 2)⟩,⟨(R u96 Z1238 96),Z5067,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,⟨Z2748,(R (R Z6822 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z512,Z3774,(R Z7838 u52 52),Z512⟩,⟨Z1400,Z5172,Z1400,Z1400⟩,⟨Z2116,Z5966,Z2116,Z2116⟩,⟨(R (R Z2997 u114 114) u121 121),Z7055,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z735,Z4760,Z735,Z735⟩,⟨(R u96 Z1560 96),Z5288,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2274 112),(R Z6272 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z7223 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z1023,Z4920,Z1023,Z1023⟩,⟨(R u35 Z1770 35),Z5505,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2430 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3413,(R Z7413 u77 77),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u5 Z316 5),Z3647,(R (R (R Z7646 u21 21) u52 52) u85 85),(R u5 Z316 5)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5094,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z1993,Z5770,Z1993,Z1993⟩,⟨Z2795,(R Z6872 u52 52),Z2795,Z2795⟩⟩,⟨⟨Z550,Z3849,Z550,Z550⟩,⟨(R u32 Z1425 32),Z5194,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2156,Z6026,Z2156,Z2156⟩,⟨Z3035,(R (R Z7095 u21 21) u85 85),Z3035,Z3035⟩⟩,⟨⟨(R Z771 u77 77),Z4791,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1602 96),Z5309,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2313,(R Z6344 u77 77),Z2313,Z2313⟩,⟨Z3234,(R Z7267 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1114,Z4948,Z1114,Z1114⟩,⟨Z1859,Z5549,Z1859,Z1859⟩,⟨(R u48 Z2468 48),(R Z6632 u52 52),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3452,(R Z7436 u77 77),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z116 65),Z3460,(R Z7442 u77 77),(R u65 Z116 65)⟩,⟨Z1134,Z4971,Z1134,Z1134⟩,⟨(R Z1866 u99 99),Z5564,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u112 Z2474 112),(R Z6670 u52 52),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z334,Z3656,(R (R Z7651 u21 21) u85 85),Z334⟩,⟨Z1315,Z5105,Z1315,Z1315⟩,⟨Z2001,Z5785,Z2001,Z2001⟩,⟨Z2803,(R Z6895 u52 52),Z2803,Z2803⟩⟩,⟨⟨Z560,Z3858,Z560,Z560⟩,⟨(R u96 Z1440 96),Z5202,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2167,(R Z6044 u77 77),Z2167,Z2167⟩,⟨(R Z3048 u121 121),Z7105,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4798,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5331,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2326,(R (R Z6355 u21 21) u85 85),Z2326,Z2326⟩,⟨Z3250,(R Z7276 u74 74),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z173,Z3506,Z7500,Z173⟩,⟨Z1173,Z5015,Z1173,Z1173⟩,⟨(R (R Z1918 u97 97) u117 117),Z5596,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R Z6742 u52 52),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z372,Z3706,(R (R (R Z7675 u21 21) u52 52) u85 85),Z372⟩,⟨Z1355,Z5136,Z1355,Z1355⟩,⟨(R u48 Z2035 48),Z5833,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,(R (R Z6947 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨Z621,Z3876,Z621,Z621⟩,⟨Z1489,Z5246,Z1489,Z1489⟩,⟨Z2208,(R (R Z6123 u21 21) u85 85),Z2208,Z2208⟩,⟨Z3108,Z7157,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4863,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5378,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6434,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7324,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3561,(R (R Z7568 u21 21) u85 85),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1210 32),Z5049,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5689,Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6793,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,Z7709,(R u65 Z452 65)⟩,⟨Z1380,Z5155,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z5871,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z6989,Z2959,Z2959⟩⟩,⟨⟨Z689,Z4741,Z689,Z689⟩,⟨(R u32 Z1533 32),Z5269,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2247 48),(R (R Z6211 u52 52) u74 74),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7194 u74 74) u77 77),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z992,Z4904,Z992,Z992⟩,⟨(R (R Z1733 u33 33) u50 50),Z5414,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),(R (R Z6466 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,Z7345,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3619,(R (R Z7633 u21 21) u85 85),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z5072,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1976,Z5738,Z1976,Z1976⟩,⟨(R Z2759 u50 50),(R (R Z6827 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3823,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1407,Z5178,Z1407,Z1407⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z5983 u21 21) u85 85),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3009,Z7067,Z3009,Z3009⟩⟩,⟨⟨Z740,Z4767,Z740,Z740⟩,⟨(R u32 Z1575 32),Z5296,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),Z6284,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3192,(R (R (R (R Z7232 u21 21) u52 52) u74 74) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z1030,Z4929,Z1030,Z1030⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5526,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2435 112),(R (R Z6490 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3422,(R (R (R Z7423 u21 21) u77 77) u85 85),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3465,(R Z7464 u77 77),(R u65 Z128 65)⟩,⟨Z1140,Z4977,Z1140,Z1140⟩,⟨Z1870,Z5570,Z1870,Z1870⟩,⟨(R u112 Z2478 112),Z6692,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3665,(R (R Z7663 u21 21) u85 85),(R Z347 u69 69)⟩,⟨Z1324,Z5110,Z1324,Z1324⟩,⟨Z2017,Z5813,Z2017,Z2017⟩,⟨(R Z2813 u51 51),(R (R (R Z6905 u21 21) u74 74) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z564,Z3862,Z564,Z564⟩,⟨(R u96 Z1451 96),Z5207,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2179,(R (R Z6056 u21 21) u85 85),Z2179,Z2179⟩,⟨(R Z3078 u52 52),(R (R Z7111 u21 21) u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4822,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5339,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2333,Z6388,Z2333,Z2333⟩,⟨Z3257,(R Z7294 u77 77),Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z185,Z3514,(R (R Z7505 u21 21) u85 85),Z185⟩,⟨Z1193,Z5029,Z1193,Z1193⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5649,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u115 (R Z2626 u99 99) 115),(R Z6756 u74 74),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨Z378,Z3712,(R (R Z7679 u21 21) u85 85),Z378⟩,⟨(R Z1359 u74 74),Z5141,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2044 48),Z5840,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2866 u52 52),Z6960,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z628,Z3880,Z628,Z628⟩,⟨(R (R Z1513 u77 77) u85 85),Z5251,(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨Z2219,Z6152,Z2219,Z2219⟩,⟨(R Z3126 u57 57),(R (R Z7173 u74 74) u77 77),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4876,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1649 96),Z5391,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6446,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,Z7330,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3574,(R (R Z7573 u21 21) u85 85),(R u5 Z249 5)⟩,⟨(R u32 Z1218 32),Z5058,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1959,Z5697,Z1959,Z1959⟩,⟨(R u49 Z2693 49),Z6807,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z475,Z3763,Z7730,Z475⟩,⟨Z1388,Z5164,Z1388,Z1388⟩,⟨Z2084,(R Z5930 u52 52),Z2084,Z2084⟩,⟨Z2984,(R (R Z7038 u74 74) u77 77),Z2984,Z2984⟩⟩,⟨⟨Z697,Z4747,Z697,Z697⟩,⟨(R u96 Z1547 96),Z5273,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z6240,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3167,(R (R (R Z7203 u21 21) u74 74) u85 85),Z3167,Z3167⟩⟩,⟨⟨(R Z1014 u52 52),Z4911,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5453,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R (R Z6472 u21 21) u52 52) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3392,(R Z7384 u52 52),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3635,(R (R Z7638 u21 21) u85 85),(R Z299 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5078,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u35 Z1983 35),Z5746,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2780,Z6836,Z2780,Z2780⟩⟩,⟨⟨Z539,Z3829,Z539,Z539⟩,⟨Z1411,Z5183,Z1411,Z1411⟩,⟨Z2141,(R Z6008 u52 52),Z2141,Z2141⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7075 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z745,Z4774,Z745,Z745⟩,⟨(R u32 Z1579 32),Z5301,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R (R (R Z6301 u21 21) u77 77) u85 85),Z2295,Z2295⟩,⟨Z3207,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3207,Z3207⟩⟩,⟨⟨Z1038,Z4933,Z1038,Z1038⟩,⟨(R u35 Z1822 35),Z5534,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u48 Z2457 48),Z6516,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3430,(R (R (R (R Z7428 u21 21) u52 52) u77 77) u85 85),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3493,(R (R Z7474 u52 52) u77 77),Z159⟩,⟨(R Z1145 u85 85),Z4996,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1879,Z5575,Z1879,Z1879⟩,⟨(R u112 Z2482 112),Z6715,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3677,(R (R (R Z7667 u21 21) u52 52) u85 85),(R Z352 u69 69)⟩,⟨Z1335,Z5122,Z1335,Z1335⟩,⟨(R Z2024 u99 99),Z5819,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2821,(R Z6915 u74 74),Z2821,Z2821⟩⟩,⟨⟨Z590,Z3867,Z590,Z590⟩,⟨(R u96 Z1458 96),Z5221,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2187 u74 74),Z6094,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3092,(R (R Z7115 u21 21) u85 85),Z3092,Z3092⟩⟩,⟨⟨Z883,Z4842,Z883,Z883⟩,⟨(R u32 Z1633 32),Z5359,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2344 u77 77),Z6400,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3264,(R Z7299 u77 77),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3533,(R (R Z7509 u21 21) u85 85),(R Z189 u66 66)⟩,⟨(R Z1197 u85 85),Z5035,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨(R u115 Z2662 115),(R (R Z6767 u21 21) u85 85),(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z383,Z3719,(R (R Z7683 u21 21) u85 85),Z383⟩,⟨Z1369,Z5145,Z1369,Z1369⟩,⟨(R u48 Z2050 48),Z5849,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2872,(R (R Z6975 u21 21) u85 85),Z2872,Z2872⟩⟩,⟨⟨(R u5 Z638 5),Z3884,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R (R Z1517 u77 77) u85 85),Z5257,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R Z2236 u99 99),(R Z6172 u74 74),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3134,(R Z7181 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z968,Z4887,Z968,Z968⟩,⟨(R u96 Z1653 96),Z5397,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R (R Z7336 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z262,Z3591,(R (R Z7577 u21 21) u85 85),Z262⟩,⟨(R u96 Z1232 96),Z5063,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1966,Z5707,Z1966,Z1966⟩,⟨Z2742,(R (R Z6818 u21 21) u85 85),Z2742,Z2742⟩⟩,⟨⟨(R Z482 u9 9),Z3769,Z7811,(R Z482 u9 9)⟩,⟨Z1397,Z5168,Z1397,Z1397⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5956,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7047 u52 52) u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4754,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1557 96),Z5284,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2261 48),(R (R Z6247 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3179,(R Z7219 u74 74),Z3179,Z3179⟩⟩,⟨⟨Z1018,Z4916,Z1018,Z1018⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5488,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R (R Z6477 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z7404 u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z310,Z3642,(R (R Z7642 u21 21) u85 85),Z310⟩,⟨Z1283,Z5083,Z1283,Z1283⟩,⟨(R u35 Z1990 35),Z5764,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R (R Z2785 u114 114) u117 117),Z6861,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z545,Z3842,Z545,Z545⟩,⟨(R u32 Z1419 32),Z5188,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2146,Z6018,Z2146,Z2146⟩,⟨Z3032,(R Z7080 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z767,Z4783,Z767,Z767⟩,⟨(R u96 Z1599 96),Z5305,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,(R Z6324 u77 77),Z2310,Z2310⟩,⟨Z3222,(R Z7246 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z1095,Z4940,Z1095,Z1095⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨(R u48 Z2463 48),Z6554,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3436,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3500,(R (R Z7489 u21 21) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨Z1155,Z5002,Z1155,Z1155⟩,⟨(R u5 Z1887 5),Z5583,(R u5 Z1887 5),(R u5 Z1887 5)⟩,⟨(R u112 Z2487 112),(R Z6725 u52 52),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z357,Z3699,(R (R Z7671 u21 21) u85 85),Z357⟩,⟨Z1342,Z5131,Z1342,Z1342⟩,⟨(R Z2028 u99 99),Z5826,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u115 Z2831 115),Z6925,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R Z614 u74 74),Z3872,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1476,Z5230,Z1476,Z1476⟩,⟨(R u35 Z2203 35),Z6116,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3103,(R Z7131 u52 52),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4854,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5368,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7308 u21 21) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3553,Z7542,(R u5 (R u1 Z195 1) 5)⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨Z1950,Z5683,Z1950,Z1950⟩,⟨Z2672,(R (R (R Z6781 u21 21) u77 77) u85 85),Z2672,Z2672⟩⟩,⟨⟨Z404,Z3738,(R (R Z7687 u21 21) u85 85),Z404⟩,⟨Z1375,Z5150,Z1375,Z1375⟩,⟨(R u112 Z2065 112),Z5862,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R (R Z6979 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z678,Z4734,Z678,Z678⟩,⟨(R u32 Z1522 32),Z5264,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2240 u99 99),(R (R (R Z6187 u21 21) u74 74) u85 85),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7189 u74 74) u77 77),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z983 u81 81),Z4899,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1657 96),Z5404,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,(R (R Z7340 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z287,Z3615,Z7592,Z287⟩,⟨(R u96 Z1241 96),Z5068,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1970,Z5727,Z1970,Z1970⟩,⟨Z2749,(R (R (R Z6823 u21 21) u52 52) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z518,Z3810,(R Z7842 u52 52),Z518⟩,⟨Z1402,Z5173,Z1402,Z1402⟩,⟨Z2122,Z5968,Z2122,Z2122⟩,⟨(R Z2998 u114 114),(R (R Z7056 u21 21) u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z736,Z4761,Z736,Z736⟩,⟨Z1570,Z5291,Z1570,Z1570⟩,⟨(R u112 Z2275 112),Z6274,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3184,(R (R (R Z7227 u21 21) u74 74) u85 85),Z3184,Z3184⟩⟩,⟨⟨Z1025,Z4921,Z1025,Z1025⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5508,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2431 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3415,(R Z7415 u77 77),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z320,Z3649,(R (R Z7647 u21 21) u85 85),Z320⟩,⟨(R (R Z1305 u81 81) u121 121),Z5096,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u35 Z1994 35),Z5772,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨Z2796,Z6885,Z2796,Z2796⟩⟩,⟨⟨Z551,Z3852,Z551,Z551⟩,⟨(R u32 Z1426 32),Z5196,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2159,Z6028,Z2159,Z2159⟩,⟨(R u115 Z3042 115),Z7096,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R Z773 u77 77),Z4792,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1603 96),Z5311,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2314,(R Z6348 u77 77),Z2314,Z2314⟩,⟨Z3235,(R Z7268 u74 74),Z3235,Z3235⟩⟩,⟨⟨(R Z1116 u21 21),Z4950,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1860,Z5558,Z1860,Z1860⟩,⟨(R u48 Z2469 48),Z6640,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3454,(R Z7437 u77 77),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36421 ok36421)
