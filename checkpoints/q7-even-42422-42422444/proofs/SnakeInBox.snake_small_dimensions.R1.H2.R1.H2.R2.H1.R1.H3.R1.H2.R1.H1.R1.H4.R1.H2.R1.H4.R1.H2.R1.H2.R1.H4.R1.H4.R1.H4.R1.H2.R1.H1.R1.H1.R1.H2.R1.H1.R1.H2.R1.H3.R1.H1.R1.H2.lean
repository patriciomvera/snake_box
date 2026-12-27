import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s30599 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3391797) (lf 286731) (lf 286731)) (node (lf 100067236446375) (lf 8043744272225569259548) (lf 100067236446375) (lf 100067236446375)) (node (lf 179226167328839) (lf 1157562554328760358) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638012073) (lf 1126035162343096438) (lf 15638012073) (lf 15638012073))) (node (node (lf 112711552868493) (lf 3342691) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288670225) (lf 7896026211044618059816) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 6567680476157833232392) (lf 5436465169) (lf 5436465169)) (lf 68727597867093)) (node (node (lf 116560313417860) (lf 8043483056850111528976) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015642742935) (lf 9372080996614564446262) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 91269531746326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139654822838458)) (node (node (lf 85837127663781805736280076) (lf 7896161310237346398232) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 1071945231127920648) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 1071984265669754916) (lf 16980353229) (lf 16980353229)) (lf 3227913))) (node (node (node (lf 1188989885655154697) (lf 3227973) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 128105521160357) (lf 7527046288075924013086) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874766045382) (lf 15839010924) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 62129722466349)) (node (node (lf 43433863667727) (lf 3277173) (lf 43433863667727) (lf 43433863667727)) (node (lf 1378131176279400482) (lf 9372080988917983051816) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16174948497) (lf 134149546344456) (lf 16174948497) (lf 16174948497)) (lf 69827109511255)) (node (node (lf 117658348617879) (lf 8043618164838932889616) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639529) (lf 8855392028460266979400) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 1062977065475473430) (lf 16711885015) (lf 16711885015)) (lf 9445872513899808129212)) (node (node (lf 52228882882575) (lf 7600770212876601507868) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 738678859104550926) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 9076743931454231822374) (lf 14967070879) (lf 14967070879)) (lf 3162391))) (node (node (node (lf 1138699) (lf 3490125) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 7527109338470707314718) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448781) (lf 141302814883890) (lf 5436448781) (lf 5436448781)) (lf 69826572574767)) (node (node (lf 26939175854089) (lf 3219847) (lf 26939175854089) (lf 26939175854089)) (node (lf 103915996995749) (lf 7600959373956556062766) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308438262711230546) (lf 91268860657676) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1144050661371592886)) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 9372081009808703979598) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844770185242) (lf 115459056353306) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 9445881521099733975230)) (node (node (lf 1318945) (lf 9297933718055750565916) (lf 1318945) (lf 1318945)) (node (lf 466993) (lf 127554154577942) (lf 466993) (lf 466993)) (node (lf 106390194915959185433296928) (lf 135253218738246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3375389))) (node (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524477583) (lf 8043708244528061857822) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407095878) (lf 141303754850422) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 17114718383)) (node (node (lf 7674638256168252850312) (lf 711654505380560924) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 65424633258007) (lf 9371765743541136310324) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215052822) (lf 90169483231246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69827377979451)) (node (node (lf 120407060603019) (lf 7895963151853741735960) (lf 120407060603019) (lf 120407060603019)) (node (lf 1126004372998078618) (lf 17248878625) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6241869901) (lf 9224119724561060380708) (lf 6241869901) (lf 6241869901)) (lf 3227907)) (node (node (lf 1315079681447600162) (lf 9150422815860589019164) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1450145) (lf 11006910500) (lf 1450145) (lf 1450145)) (node (lf 23757406242) (lf 137454792163436) (lf 23757406242) (lf 23757406242)) (lf 3260711)))) (node (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 9150566931048665137180) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430101703) (lf 17248436274) (lf 14430101703) (lf 14430101703)) (lf 136904835670185)) (node (node (lf 7526974222789667537028) (lf 3244399) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702697) (lf 7896107275837910876200) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 82472499068936) (lf 7583965257) (lf 7583965257)) (lf 1675405039931916340)) (node (node (lf 47832447000599) (lf 7379409277394614468624) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 8043735281518988918842) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 97866601611286) (lf 1777753) (lf 1777753)) (lf 68727732019261)) (node (node (lf 14832345243) (lf 9371909843336049639448) (lf 14832345243) (lf 14832345243)) (node (lf 16980091037) (lf 1125988426656464904) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 108862791794726) (lf 6376087631) (lf 6376087631)) (lf 3178765))) (node (node (node (lf 92918464454789) (lf 3162439) (lf 92918464454789) (lf 92918464454789)) (node (lf 6789194545579406164104) (lf 7600842271570151194654) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769480) (lf 15972966510) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091565)) (node (node (lf 9961593105864873598986) (lf 3277175) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12215287987) (lf 7896161321232462676012) (lf 12215287987) (lf 12215287987)) (node (lf 185823505580115) (lf 1044950571398348808) (lf 185823505580115) (lf 185823505580115)) (lf 1684415537923153974)) (node (node (lf 1253401) (lf 7896107262643771342864) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 9298239987019668127816) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 9076897045045469675542) (lf 14564368537) (lf 14564368537)) (lf 69826975227999)) (node (node (lf 86441664369572614550765582) (lf 9150296715071022415900) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 17248141326) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 115460666966066) (lf 17114587343) (lf 17114587343)) (lf 3293463))) (node (node (node (lf 9597722763) (lf 3195219) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 8043618172535514284062) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906513101) (lf 127556637696070) (lf 15906513101) (lf 15906513101)) (lf 61030076637231)) (node (node (lf 44533509398537) (lf 3391869) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154611) (lf 7896134300734210031662) (lf 16443154611) (lf 16443154611)) (node (lf 14832804051) (lf 15570403340) (lf 14832804051) (lf 14832804051)) (lf 13872528070710125068344)) (node (node (lf 32437673615371) (lf 6420178589958019465240) (lf 32437673615371) (lf 32437673615371)) (node (lf 103916399648923) (lf 9298239993616737894484) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846135515) (lf 134150754304026) (lf 16846135515) (lf 16846135515)) (lf 1056895)) (node (node (lf 270353) (lf 6862999529118679597084) (lf 270353) (lf 270353)) (node (lf 1564861) (lf 1098966829831716886) (lf 1564861) (lf 1564861)) (node (lf 2105567) (lf 130855977467986) (lf 2105567) (lf 2105567)) (lf 3490077))) (node (node (node (lf 9887652997286160605194) (lf 3375457) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176731410598) (lf 8043735266125826129950) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040730831) (lf 1157560360003092588) (lf 16040730831) (lf 16040730831)) (lf 13577380161132323242032)) (node (node (lf 14295474329) (lf 5756068777307456864272) (lf 14295474329) (lf 14295474329)) (node (lf 93696104730989123407757334) (lf 9372080995515052818484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441649815) (lf 97866064740366) (lf 119311441649815) (lf 119311441649815)) (lf 69827243499579)) (node (node (lf 120409073901723) (lf 7600878297068635340824) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107771) (lf 1157502079175065608) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 15570599972) (lf 8389369941) (lf 8389369941)) (lf 3293443)) (node (node (lf 810742502202318980) (lf 7600959364060951412764) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5704884297) (lf 11140382753) (lf 5704884297) (lf 5704884297)) (node (lf 1908903) (lf 135256305746036) (lf 1908903) (lf 1908903)) (lf 3457321)))) (node (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 9372026939125384740892) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 17248600134) (lf 5973286983) (lf 5973286983)) (lf 8255299691)) (node (node (lf 7527046286980976582788) (lf 3408241) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879686289) (lf 8855364989270316662824) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 91268592222216) (lf 14027448521) (lf 14027448521)) (lf 136905641074869)) (node (node (lf 10256777044239291973655) (lf 7379454313390888255504) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825655861) (lf 9298140900131284402234) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 129752439291926) (lf 5973401625) (lf 5973401625)) (lf 114852675792889672658419772)) (node (node (lf 1302559) (lf 6198817663272125448220) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 1157509776025010188) (lf 4228341807) (lf 4228341807)) (node (lf 8523604055) (lf 130853024677926) (lf 8523604055) (lf 8523604055)) (lf 3211535))) (node (node (node (lf 110511187435657) (lf 3293511) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560118009301034123400) (lf 8043591150937750011934) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698520715) (lf 16509747233) (lf 14698520715) (lf 14698520715)) (lf 138554573168812)) (node (node (lf 927828394321764490) (lf 3408249) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 31339638579237) (lf 6863008546213539004462) (lf 31339638579237) (lf 31339638579237)) (node (lf 119861130461395) (lf 6051171644292049518604) (lf 119861130461395) (lf 119861130461395)) (lf 140204444672215)) (node (node (lf 10268893321) (lf 8855391997673941401616) (lf 10268893321) (lf 10268893321)) (node (lf 16711622837) (lf 9372026965513663807564) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 9076536759274302636058) (lf 1794139) (lf 1794139)) (lf 115457138711704186097745982)) (node (node (lf 122608365592731) (lf 7379454319987958022172) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 141302814588942) (lf 12819226783) (lf 12819226783)) (node (lf 778329) (lf 134152364916786) (lf 778329) (lf 778329)) (lf 3424537))) (node (node (node (lf 1171595) (lf 3375445) (lf 1171595) (lf 1171595)) (node (lf 1062952877965025420) (lf 9371783745845017919518) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480269) (lf 1126008769299300422) (lf 15906480269) (lf 15906480269)) (lf 13503584176538449985582)) (node (node (lf 79724190736521) (lf 3506557) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220149) (lf 7896161322331974303790) (lf 16443220149) (lf 16443220149)) (node (lf 1098999269854716114) (lf 135249326424076) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905641107641)) (node (node (lf 10404224882845128286218) (lf 7600770210677578252312) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 138001528610995) (lf 9372026971011221946454) (lf 138001528610995) (lf 138001528610995)) (node (lf 16846151899) (lf 1044943975536443418) (lf 16846151899) (lf 16846151899)) (lf 2105599)) (node (node (lf 1319057) (lf 8043600157037493141532) (lf 1319057) (lf 1319057)) (node (lf 2105535) (lf 10335035418) (lf 2105535) (lf 2105535)) (node (lf 2105565) (lf 15839592556) (lf 2105565) (lf 2105565)) (lf 3178789))) (node (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664227982) (lf 9371909846634584522782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 13893165199) (lf 1157562559563251828) (lf 13893165199) (lf 13893165199)) (lf 132507192107241)) (node (node (lf 12147990661) (lf 7600743184681767469072) (lf 12147990661) (lf 12147990661)) (node (lf 101717107859607) (lf 9371864823832450269238) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976631447) (lf 129751902421006) (lf 122609976631447) (lf 122609976631447)) (lf 13946297033705294348346)) (node (node (lf 981886983952629915) (lf 7600959361861928157208) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094009373) (lf 9127075848) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 135250937036836) (lf 8389369885) (lf 8389369885)) (lf 3416479)) (node (node (lf 1368103) (lf 8855337961075482624028) (lf 1368103) (lf 1368103)) (node (lf 21743960136) (lf 891803996489564198) (lf 21743960136) (lf 21743960136)) (node (lf 2023623) (lf 9002902918560800620594) (lf 2023623) (lf 2023623)) (lf 3359023)))) (node (node (node (node (lf 40133852274697) (lf 3522881) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402121) (lf 7379454321087469649950) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125705) (lf 1900577) (lf 119310502125705) (lf 119310502125705)) (lf 68726792478765)) (node (node (lf 43433863553039) (lf 3506545) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686353) (lf 8855401018067335692328) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 115457848393736) (lf 16174948557) (lf 16174948557)) (lf 136355885252788)) (node (node (lf 118208171548823) (lf 7379481334988652527632) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 9371864833728054919240) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 7305712376390724501526) (lf 5973286937) (lf 5973286937)) (lf 139105067245805)) (node (node (lf 34636696870927) (lf 6715326497336932417564) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228309023) (lf 141302814572556) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 1044932981225308198) (lf 8523603999) (lf 8523603999)) (lf 3440913))) (node (node (node (lf 900803498022609028) (lf 3490121) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 33538124849165) (lf 8043600158137004769310) (lf 33538124849165) (lf 33538124849165)) (node (lf 13826097290) (lf 16778535034) (lf 13826097290) (lf 13826097290)) (lf 1957999)) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136882) (lf 7600896323561772761134) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1744981) (lf 82472767504396) (lf 1744981) (lf 1744981)) (lf 17114783959)) (node (node (lf 14563877001) (lf 5829873772398985314328) (lf 14563877001) (lf 14563877001)) (node (lf 1531963) (lf 8855401038958056620110) (lf 1531963) (lf 1531963)) (node (lf 67626341195803) (lf 1044926383350136858) (lf 67626341195803) (lf 67626341195803)) (lf 140204578824415)) (node (node (lf 8191075032088930599054) (lf 8043537106642709839900) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 516153) (lf 10805755926) (lf 516153) (lf 516153)) (node (lf 729169) (lf 15570878534) (lf 729169) (lf 729169)) (lf 3195163))) (node (node (node (lf 24740152582155) (lf 3359063) (lf 24740152582155) (lf 24740152582155)) (node (lf 61026184060967) (lf 8043681222930297585694) (lf 61026184060967) (lf 61026184060967)) (node (lf 61029271330887) (lf 1126015366369067090) (lf 61029271330887) (lf 61029271330887)) (lf 140203907735759)) (node (node (lf 114908697043081) (lf 3441023) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 9371909855430677545006) (lf 31339772796967) (lf 31339772796967)) (node (lf 47834326425623) (lf 9076473702282449567758) (lf 47834326425623) (lf 47834326425623)) (lf 9445854496202495295672)) (node (node (lf 87421711769739) (lf 9297870665461944008728) (lf 87421711769739) (lf 87421711769739)) (node (lf 1126004373065261234) (lf 9372081028500401651824) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14698569883) (lf 9076870025646728658970) (lf 14698569883) (lf 14698569883)) (lf 3162371)) (node (node (lf 1351717) (lf 7600896313666168111132) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 141302814687258) (lf 2105533) (lf 2105533)) (node (lf 1777825) (lf 16779116666) (lf 1777825) (lf 1777825)) (lf 3326245))) (node (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703087) (lf 9371927861033094037534) (lf 7583703087) (lf 7583703087)) (node (lf 122609439662223) (lf 1044912088490803208) (lf 122609439662223) (lf 122609439662223)) (lf 9445818464107209818288)) (node (node (lf 98966516727940) (lf 5829873768000938803216) (lf 98966516727940) (lf 98966516727940)) (node (lf 135802505322675) (lf 8855401025763917086774) (lf 135802505322675) (lf 135802505322675)) (node (lf 122609976533143) (lf 137448483930126) (lf 122609976533143) (lf 122609976533143)) (lf 139654890217690)) (node (node (lf 33537051025421) (lf 9298059816646293913624) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685107373) (lf 945844441561317384) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1044943976207532068) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 1324087980348203042) (lf 8043708243428550230044) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1468220762757857351) (lf 1157555957258895398) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081641) (lf 9002956972751445442630) (lf 16712081641) (lf 16712081641)) (lf 3227955))))) (node (node (node (node (node (lf 17314365450) (lf 3424565) (lf 17314365450) (lf 17314365450)) (node (lf 1384489) (lf 8855401011470265925660) (lf 1384489) (lf 1384489)) (node (lf 118211393167559) (lf 11945787425) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 9076897093423981297774) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703081) (lf 9371765736944066543656) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 7748272096877392019464) (lf 5436448841) (lf 5436448841)) (lf 68727597867061)) (node (node (lf 1237015) (lf 6198817656675055681552) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8043681238323460374586) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 7305658333195195957270) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2072701)) (node (node (lf 10478164998020239958028) (lf 8855392002071987912728) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 1098966828892192776) (lf 16980091061) (lf 16980091061)) (node (lf 14832738461) (lf 1108013062688784420) (lf 14832738461) (lf 14832738461)) (lf 3260681))) (node (node (node (lf 1188989886728896521) (lf 3260741) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128104447385737) (lf 8043555122140730982430) (lf 128104447385737) (lf 128104447385737)) (node (lf 972891882211819656) (lf 17248911468) (lf 972891882211819656) (lf 972891882211819656)) (lf 68726792233005)) (node (node (lf 9961448981879765196810) (lf 3309941) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1378133375302656034) (lf 9371765739143089799212) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1728595) (lf 135249057988616) (lf 1728595) (lf 1728595)) (lf 69827109511223)) (node (node (lf 117659959230615) (lf 7527172381168909221904) (lf 117659959230615) (lf 117659959230615)) (node (lf 8120639513) (lf 9298113886230101524552) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 1071984264730230806) (lf 14564384921) (lf 14564384921)) (lf 9445872510601273245884)) (node (node (lf 52231030431767) (lf 7895918118056491204636) (lf 52231030431767) (lf 52231030431767)) (node (lf 12819325111) (lf 9529729038) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 9003083055948826001446) (lf 14967038159) (lf 14967038159)) (lf 3211543))) (node (node (node (lf 1006739467) (lf 3359055) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 7600896314765679738910) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755149) (lf 1157554858552557618) (lf 6241755149) (lf 6241755149)) (lf 62129856700463)) (node (node (lf 44531361898505) (lf 3244411) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058227) (lf 7822320302841473335342) (lf 12685058227) (lf 12685058227)) (node (lf 134704738771155) (lf 97865930522636) (lf 134704738771155) (lf 134704738771155)) (lf 2039929)) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450011) (lf 8855401042256591503444) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832853203) (lf 15570518042) (lf 14832853203) (lf 14832853203)) (lf 9445881521099197104318)) (node (node (lf 270367) (lf 6715398554930970476572) (lf 270367) (lf 270367)) (node (lf 1056825) (lf 141302814654486) (lf 1056825) (lf 1056825)) (node (lf 1827037) (lf 137452242026566) (lf 1827037) (lf 1827037)) (lf 3391773))) (node (node (node (lf 42333143965709) (lf 3391835) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015105872015) (lf 8855364983772758523934) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322848423588720590862) (lf 137454524047482) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 140203773255855)) (node (node (lf 7674638256168252833928) (lf 1144014369366392867) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 65424633159703) (lf 8043618184630142189620) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 91268994875406) (lf 119311441748167) (lf 119311441748167)) (lf 68727731871803)) (node (node (lf 120409073885339) (lf 7379481339386699038744) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124085) (lf 141303082745889) (lf 4094124085) (lf 4094124085)) (node (lf 8389369947) (lf 97867541135396) (lf 8389369947) (lf 8389369947)) (lf 3252619)) (node (node (lf 99517413531813) (lf 9297996768450533867548) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 127554355994660) (lf 2105521) (lf 2105521)) (node (lf 1958121) (lf 134156391448686) (lf 1958121) (lf 1958121)) (lf 3309863)))) (node (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 9298140883638609985564) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 117661570236615) (lf 13288128545) (lf 117661570236615) (lf 117661570236615)) (lf 1117024664621220008)) (node (node (lf 7527046280383705464964) (lf 3285391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 8855337967672552390696) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 84671522357256) (lf 5436416017) (lf 5436416017)) (lf 1675407238955171892)) (node (node (lf 47832447049751) (lf 7526983229984559317008) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 8043744288718243676218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 108861718052886) (lf 5973401685) (lf 5973401685)) (lf 68727329366109)) (node (node (lf 12684861581) (lf 9298239960631389061144) (lf 12684861581) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 725157614727577612) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8523604059) (lf 115459861659686) (lf 8523604059) (lf 8523604059)) (lf 3244301))) (node (node (node (lf 110510650499205) (lf 3211591) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560118009301034123428) (lf 8043564129339985739806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874766045320) (lf 17248927854) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132507057627309)) (node (node (lf 87420906365067) (lf 3309943) (lf 87420906365067) (lf 87420906365067)) (node (lf 12483723443) (lf 9298140892434703007788) (lf 12483723443) (lf 12483723443)) (node (lf 185823505596499) (lf 9002956938666584981512) (lf 185823505596499) (lf 185823505596499)) (lf 1684412239320891446)) (node (node (lf 10330573028833030774806) (lf 8043681215233716191248) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16711622839) (lf 9372026963314640552008) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 6125057707475405668378) (lf 16711885001) (lf 16711885001)) (lf 69826975227967)) (node (node (lf 87421577519247) (lf 9297870667660967264284) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292335) (lf 891801246435426318) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 15570714674) (lf 14966972575) (lf 14966972575)) (lf 3326231))) (node (node (node (lf 10403029131) (lf 3277139) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 8855274911780210950174) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432077) (lf 141302815047750) (lf 14027432077) (lf 14027432077)) (lf 13503584177088541573198)) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622757) (lf 9150512897748741242926) (lf 12416622757) (lf 12416622757)) (node (lf 16443416787) (lf 129751768203276) (lf 16443416787) (lf 16443416787)) (lf 136905775554793)) (node (node (lf 50029859659787) (lf 6641539518842936737816) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001394393267) (lf 9372026969911710318676) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853147) (lf 135250265948186) (lf 14832853147) (lf 14832853147)) (lf 1056893)) (node (node (lf 1319071) (lf 8043591149838238384156) (lf 1319071) (lf 1319071)) (node (lf 1564857) (lf 1157559254720086038) (lf 1564857) (lf 1564857)) (node (lf 1826977) (lf 134154512400466) (lf 1826977) (lf 1826977)) (lf 3359007))) (node (node (node (lf 9887797112474236461066) (lf 3408225) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1071953480082833550) (lf 8043744273325080887326) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448463) (lf 1126029660020228204) (lf 14027448463) (lf 14027448463)) (lf 111225898279995991998988336)) (node (node (lf 12147957893) (lf 5829855753602429288464) (lf 12147957893) (lf 12147957893)) (node (lf 101717107957927) (lf 8043618185729653817398) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415255) (lf 108861181181966) (lf 135804250415255) (lf 135804250415255)) (lf 67627146502203)) (node (node (lf 120409073868939) (lf 9297978751853001097240) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074925) (lf 725157614459142152) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 129753378816036) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 94569275629700) (lf 7822320292945868685340) (lf 94569275629700) (lf 94569275629700)) (node (lf 178126521466952) (lf 11141390374) (lf 178126521466952) (lf 178126521466952)) (node (lf 2023663) (lf 137455329034356) (lf 2023663) (lf 2023663)) (lf 3506473)))) (node (node (node (node (lf 1351813) (lf 3440961) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 9372080982320913285148) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528713) (lf 14093533217) (lf 4899528713) (lf 4899528713)) (lf 1941613)) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 9298086847040151207976) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 9076545756577952743432) (lf 16174948559) (lf 16174948559)) (lf 139104664330421)) (node (node (lf 1252047979033067543) (lf 7600815242275805528080) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 3825655849) (lf 9371927876426256826426) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 130851950936086) (lf 8120901717) (lf 8120901717)) (lf 114852675792889672658288700)) (node (node (lf 17044242358287) (lf 6346391615862070296604) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 9395511308) (lf 4228341791) (lf 4228341791)) (node (lf 6376054815) (lf 134151559610406) (lf 6376054815) (lf 6376054815)) (lf 3244303))) (node (node (node (lf 110512261177481) (lf 3342663) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118009301034107016) (lf 6863008537417445982238) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698537099) (lf 16510099574) (lf 14698537099) (lf 14698537099)) (lf 131957301805228)) (node (node (lf 927837190414786698) (lf 3424633) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 33538661834789) (lf 7896026214343152943150) (lf 33538661834789) (lf 33538661834789)) (node (lf 14363033811) (lf 6124958620587021942796) (lf 14363033811) (lf 14363033811)) (lf 140204444672183)) (node (node (lf 14563877015) (lf 9298239956233342550032) (lf 14563877015) (lf 14563877015)) (node (lf 12416524441) (lf 9372062994310682837068) (lf 12416524441) (lf 12416524441)) (node (lf 51133398278171) (lf 91269800181786) (lf 51133398278171) (lf 51133398278171)) (lf 115457138711701987074490430)) (node (node (lf 105014031999119) (lf 7600815248872875294748) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325167) (lf 1157555955648282638) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 135251876560946) (lf 778321) (lf 778321)) (lf 3473689))) (node (node (node (lf 1269899) (lf 3391829) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 7600959365160463040542) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298815628) (lf 1157562556476244038) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 17114734831)) (node (node (lf 114908697059469) (lf 3539325) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443154597) (lf 8855401021365870575662) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 137448349712396) (lf 1761367) (lf 1761367)) (lf 9445854497302812360888)) (node (node (lf 10404368998033204142090) (lf 7822131139562495524888) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 138001528610971) (lf 9372081014206750490710) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967070875) (lf 8781541976481743814682) (lf 14967070875) (lf 14967070875)) (lf 2105597)) (node (node (lf 303139) (lf 9371765730346996776988) (lf 303139) (lf 303139)) (node (lf 1548473) (lf 10805788698) (lf 1548473) (lf 1548473)) (node (lf 1810593) (lf 15973810286) (lf 1810593) (lf 1810593)) (lf 3195173))) (node (node (node (lf 95117487743115) (lf 3514795) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719405) (lf 8855419026968287068190) (lf 3288719405) (lf 3288719405)) (node (lf 16040845519) (lf 1126035157578367094) (lf 16040845519) (lf 16040845519)) (lf 132507192107185)) (node (node (lf 14295474309) (lf 7822104113566684741648) (lf 14295474309) (lf 14295474309)) (node (lf 135802102669463) (lf 7896134305132256542774) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164807) (lf 130851414065166) (lf 135804116164807) (lf 135804116164807)) (lf 13946306040904549089338)) (node (node (lf 981886983818403978) (lf 7822320290746845429784) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107757) (lf 10805641224) (lf 8389107757) (lf 8389107757)) (node (lf 14832853205) (lf 137449960325156) (lf 14832853205) (lf 14832853205)) (lf 3449251)) (node (node (lf 30239724216359) (lf 9298059818845317169180) (lf 30239724216359) (lf 30239724216359)) (node (lf 21743960140) (lf 141302814785574) (lf 21743960140) (lf 21743960140)) (node (lf 2023591) (lf 9076689894855773044786) (lf 2023591) (lf 2023591)) (lf 3457327)))) (node (node (node (node (lf 40134926016521) (lf 3547567) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121808009) (lf 7895963155152276619294) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 1900705) (lf 128106595147913) (lf 128106595147913)) (lf 59930564993069)) (node (node (lf 25840603750411) (lf 3539313) (lf 25840603750411) (lf 25840603750411)) (node (lf 8855234388183685070992) (lf 9298122875837170237480) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 15570370568) (lf 14027432081) (lf 14027432081)) (lf 138554908508340)) (node (node (lf 118209782161559) (lf 9371729694952907980816) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 7822347338732888768584) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 7748524306153106620438) (lf 8120901657) (lf 8120901657)) (lf 139105067180221)) (node (node (lf 52228882915343) (lf 6862900449926877265948) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 1157554856002420748) (lf 8523341879) (lf 8523341879)) (node (lf 14967070935) (lf 7748524314949199642662) (lf 14967070935) (lf 14967070935)) (lf 3457297))) (node (node (node (lf 900812294115631236) (lf 3539273) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926403915789) (lf 9297978755151535980574) (lf 59926403915789) (lf 59926403915789)) (node (lf 14631403658) (lf 16778272890) (lf 14631403658) (lf 14631403658)) (lf 69826572574827)) (node (node (lf 9346855575561) (lf 3539321) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950966136868) (lf 8043618181331607306286) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385299) (lf 6125012663782550487052) (lf 5973385299) (lf 5973385299)) (lf 17114783927)) (node (node (lf 7969822190145161576584) (lf 6715317487938654404632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33539064487963) (lf 9371909873022863589454) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072694811) (lf 8781397861293667696666) (lf 67626072694811) (lf 67626072694811)) (lf 140204578824383)) (node (node (lf 8191210140627843104918) (lf 9297915703657241051164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516145) (lf 10067386390) (lf 516145) (lf 516145)) (node (lf 1056857) (lf 129755660517446) (lf 1056857) (lf 1056857)) (lf 3244315))) (node (node (node (lf 42332338626571) (lf 3424599) (lf 42332338626571) (lf 42332338626571)) (node (lf 61027123585063) (lf 8855337962174994251806) (lf 61027123585063) (lf 61027123585063)) (node (lf 52232104501263) (lf 141303083761772) (lf 52232104501263) (lf 52232104501263)) (lf 140203907735727)) (node (node (lf 114910844559497) (lf 3473791) (lf 114910844559497) (lf 114910844559497)) (node (lf 34638307680295) (lf 9298239972726016966702) (lf 34638307680295) (lf 34638307680295)) (node (lf 65426781003799) (lf 9224047654872394416142) (lf 65426781003799) (lf 65426781003799)) (lf 2056315)) (node (node (lf 102815008792731) (lf 9371657641756916432920) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 9372081032898448162936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 91270471270436) (lf 138003407855771) (lf 138003407855771)) (lf 3187075)) (node (node (lf 10773132750418941878306) (lf 7896044218846057807900) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1515697) (lf 1157559254988521498) (lf 1515697) (lf 1515697)) (node (lf 2105553) (lf 130857722298476) (lf 2105553) (lf 2105553)) (lf 3162407))) (node (node (node (lf 112709673787525) (lf 3228003) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288703017) (lf 9372026940224896368670) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 5534662808028219293704) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464106941382832)) (node (node (lf 116558702772356) (lf 6198808649475800924176) (lf 116558702772356) (lf 116558702772356)) (node (lf 100617327796375) (lf 9371909859828724056118) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 1071984264193359886) (lf 135804116066455) (lf 135804116066455)) (lf 139654890217658)) (node (node (lf 51129237069837) (lf 9371864807339775852568) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 127554154463240) (lf 12685107357) (lf 12685107357)) (node (lf 14832804045) (lf 8781541981979301953572) (lf 14832804045) (lf 14832804045)) (lf 3383707)) (node (node (lf 100617059377319) (lf 8855364982673246896156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1468220762757857351) (lf 1157559255793827878) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175145161) (lf 9076897071433748742214) (lf 16175145161) (lf 16175145161)) (lf 3277107))))) (node (node (node (node (node (lf 1138821) (lf 3359031) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 9298122869240100470812) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893181639) (lf 11946696754) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803241) (lf 9224480053213180903534) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112711552966797) (lf 3244397) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703057) (lf 8043618178033072422952) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 9002650693891923230728) (lf 7583965261) (lf 7583965261)) (lf 66528305913909)) (node (node (lf 30238650343447) (lf 6346391609265000529936) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 8043699252721969889338) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 7748380190965030502422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727732084845)) (node (node (lf 10537361549) (lf 9298113859841822457880) (lf 10537361549) (lf 10537361549)) (node (lf 12684992669) (lf 1157559253780561928) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 9224480012531250675748) (lf 16980353181) (lf 16980353181)) (lf 3293449))) (node (node (node (lf 1188989886728962057) (lf 3293509) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104984289417) (lf 6862972508620426952734) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249747592) (lf 15972810785) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 13429788191944845393964)) (node (node (lf 9961593097067841052682) (lf 3211639) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1378133375436873762) (lf 8043618180232095678508) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1522266157846528083) (lf 137448081276936) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 66528440148023)) (node (node (lf 963870386419859607) (lf 7600959357463881646096) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 8855401035659521736776) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 1108013061749260310) (lf 14564368585) (lf 14564368585)) (lf 2089087)) (node (node (lf 86441664234464075638292494) (lf 8043492070646436053020) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325103) (lf 10805690382) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 9076870032243798425638) (lf 17114587351) (lf 17114587351)) (lf 3227927))) (node (node (node (lf 1812045835) (lf 3457359) (lf 1812045835) (lf 1812045835)) (node (lf 130304007577741) (lf 7822257243650597011486) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315496973) (lf 1157560356110778418) (lf 7315496973) (lf 7315496973)) (lf 69826438324303)) (node (node (lf 26939175837705) (lf 3277179) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170917) (lf 8855337970971087274030) (lf 12148170917) (lf 12148170917)) (node (lf 14564368595) (lf 108861046964236) (lf 14564368595) (lf 14564368595)) (lf 113643749955258445950812216)) (node (node (lf 50029725442059) (lf 9297861658262689251352) (lf 50029725442059) (lf 50029725442059)) (node (lf 67623924949019) (lf 9298122900026426048596) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003542139091) (lf 129752707727386) (lf 138003542139091) (lf 138003542139091)) (lf 9445881518900173848766)) (node (node (lf 270365) (lf 6862972507520915324956) (lf 270365) (lf 270365)) (node (lf 1056817) (lf 1062938032812687382) (lf 1056817) (lf 1056817)) (node (lf 1827033) (lf 15570976850) (lf 1827033) (lf 1827033)) (lf 3440925))) (node (node (node (lf 42334217707533) (lf 3490139) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 9371873817837565493278) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929432590) (lf 141304023285882) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788145326)) (node (node (lf 10537345157) (lf 1144046255204073507) (lf 10537345157) (lf 10537345157)) (node (lf 93694038668630720082395158) (lf 9371864822732938641460) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804250415315) (lf 9076545759876487626766) (lf 135804250415315) (lf 135804250415315)) (lf 69827243630683)) (node (node (lf 102815008776331) (lf 9371729699350954491928) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124077) (lf 134151224172660) (lf 4094124077) (lf 4094124077)) (node (lf 6241869853) (lf 108862657576996) (lf 6241869853) (lf 6241869853)) (lf 3260675)) (node (node (lf 99517145063557) (lf 9371783744745506291740) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 141302814769188) (lf 2105505) (lf 2105505)) (node (lf 2023657) (lf 135255903092846) (lf 2023657) (lf 2023657)) (lf 3326247)))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218129416) (lf 9371927859933582409756) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1646665) (lf 13288874054) (lf 1646665) (lf 1646665)) (lf 7449976939)) (node (node (lf 7527046286980976582794) (lf 3309935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16174686383) (lf 9298059825442386935848) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 1044919785072312328) (lf 7583965201) (lf 7583965201)) (lf 139104933028053)) (node (node (lf 1252030385236410391) (lf 8043492064049366286352) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 9076653869361651826838) (lf 8855419042361449857082) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 115458787917846) (lf 5973401673) (lf 5973401673)) (lf 68727329366077)) (node (node (lf 14832345229) (lf 9372026936926361485336) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 725162012774154252) (lf 1564735) (lf 1564735)) (node (lf 6376087583) (lf 15570616358) (lf 6376087583) (lf 6376087583)) (lf 3293453))) (node (node (node (lf 110512261111941) (lf 3227975) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560081976655523119240) (lf 9371729702649489375262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14698537165) (lf 16375513121) (lf 14698537165) (lf 14698537165)) (lf 139104127393965)) (node (node (lf 113811198828687) (lf 3342711) (lf 113811198828687) (lf 113811198828687)) (node (lf 12483739827) (lf 9372026947921477763116) (lf 12483739827) (lf 12483739827)) (node (lf 120410953392339) (lf 1108013060809736200) (lf 120410953392339) (lf 120410953392339)) (lf 1684415537855774774)) (node (node (lf 84628054252200188107210760) (lf 8855337954478412857360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 9372081006510169096264) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 90170288537626) (lf 16711884953) (lf 16711884953)) (lf 115457138711704186634747966)) (node (node (lf 105014032031895) (lf 9371657643955939688476) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819292319) (lf 945844441963970574) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 129754318340146) (lf 17114587295) (lf 17114587295)) (lf 3375385))) (node (node (node (lf 1155211) (lf 3293523) (lf 1155211) (lf 1155211)) (node (lf 846773498580074636) (lf 9150422816960100646942) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15906611405) (lf 1062958374515998790) (lf 15906611405) (lf 15906611405)) (lf 13503521126143666798638)) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443187381) (lf 9298086850338686091310) (lf 16443187381) (lf 16443187381)) (node (lf 16443449557) (lf 130851279847436) (lf 16443449557) (lf 16443449557)) (lf 136905775554777)) (node (node (lf 50031738740763) (lf 6862900447727854010392) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393243) (lf 9372081013107238862932) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 137449289236506) (lf 14967070931) (lf 14967070931)) (lf 1056889)) (node (node (lf 1319069) (lf 6863008536317934354460) (lf 1319069) (lf 1319069)) (node (lf 1564849) (lf 1107974029086474262) (lf 1564849) (lf 1564849)) (node (lf 1810649) (lf 135254024044626) (lf 1810649) (lf 1810649)) (lf 3408159))) (node (node (node (lf 9887797121270329483274) (lf 3440993) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1071961176731410574) (lf 8855401012569777553438) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14966972615) (lf 1157559260625666158) (lf 14966972615) (lf 14966972615)) (lf 13577380161132323012656)) (node (node (lf 14295441541) (lf 6420151563962208682000) (lf 14295441541) (lf 14295441541)) (node (lf 101717107957911) (lf 7896107283534492270646) (lf 101717107957911) (lf 101717107957911)) (node (lf 122609976631495) (lf 115458251046926) (lf 122609976631495) (lf 122609976631495)) (lf 13946306041455445885018)) (node (node (lf 837756402579759242) (lf 9371765728147973521432) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094074909) (lf 725162012505718792) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 130852890460196) (lf 8389369933) (lf 8389369933)) (lf 3326211)) (node (node (lf 98967322140804) (lf 7896107269240841109532) (lf 98967322140804) (lf 98967322140804)) (node (lf 178126521466952) (lf 11141128230) (lf 178126521466952) (lf 178126521466952)) (node (lf 1958087) (lf 137455463252086) (lf 1958087) (lf 1958087)) (lf 3522857)))) (node (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 6715371534432717832222) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101460473106039095304) (lf 14094180434) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 68727060930667)) (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879653521) (lf 7896161319033439420456) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 97865662087176) (lf 14027448465) (lf 14027448465)) (lf 138555110105300)) (node (node (lf 1252047979033116695) (lf 7895963147455695224848) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 3825655833) (lf 9372026955618059157562) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 135249997512726) (lf 5973385241) (lf 5973385241)) (lf 114852675792889672121417788)) (node (node (lf 34636696870935) (lf 6420178592157042720796) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 10805673996) (lf 8523341883) (lf 8523341883)) (node (lf 8523604047) (lf 135251071254566) (lf 8523604047) (lf 8523604047)) (lf 3375377))) (node (node (node (lf 110512261243017) (lf 3424585) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 7379517371482252951582) (lf 1417261) (lf 1417261)) (node (lf 14631420108) (lf 17248993398) (lf 14631420108) (lf 14631420108)) (lf 138554371571884)) (node (node (lf 927837191354318991) (lf 3449251) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64324987412517) (lf 9150404811357684154414) (lf 64324987412517) (lf 64324987412517)) (node (lf 14631469267) (lf 78074720927756) (lf 14631469267) (lf 14631469267)) (lf 16712130743)) (node (node (lf 119307280507017) (lf 9372026932528314974224) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622825) (lf 9372081008709192351820) (lf 16711622825) (lf 16711622825)) (node (lf 67626206978075) (lf 6567788572444494970906) (lf 67626206978075) (lf 67626206978075)) (lf 140204578889951)) (node (node (lf 122606218043535) (lf 7822176177757792567324) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 1157559254183215118) (lf 17114325151) (lf 17114325151)) (node (lf 761945) (lf 137450899849266) (lf 761945) (lf 761945)) (lf 3490073))) (node (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7822320294045380313118) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 127557443002450) (lf 1695823) (lf 1695823)) (lf 16175194319)) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002857885867424759972) (lf 9150548926545760272430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 6124994650483552600078) (lf 48934106587207) (lf 48934106587207)) (lf 9445854497302812229816)) (node (node (lf 85232590957989897477251082) (lf 8043492068447412797464) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 138001260109979) (lf 9372026973210245202010) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003676356763) (lf 1071984264998666266) (lf 138003676356763) (lf 138003676356763)) (lf 2105593)) (node (node (lf 319523) (lf 7379535384781250838556) (lf 319523) (lf 319523)) (node (lf 1548465) (lf 17248239642) (lf 1548465) (lf 1548465)) (node (lf 1777873) (lf 16376463476) (lf 1777873) (lf 1777873)) (lf 3260709))) (node (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288719401) (lf 9150566932148176764958) (lf 3288719401) (lf 3288719401)) (node (lf 14966972559) (lf 1157562559697469558) (lf 14966972559) (lf 14966972559)) (lf 132507057856721)) (node (node (lf 14295670941) (lf 7895891089861657165840) (lf 14295670941) (lf 14295670941)) (node (lf 105015642841255) (lf 9371873831031705026614) (lf 105015642841255) (lf 105015642841255)) (node (lf 118211661586583) (lf 134149948997646) (lf 118211661586583) (lf 118211661586583)) (lf 139105067032763)) (node (node (lf 981886983952621706) (lf 7896107267041817853976) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107741) (lf 9127862280) (lf 8389107741) (lf 8389107741)) (node (lf 14832853197) (lf 1044932981091090468) (lf 14832853197) (lf 14832853197)) (lf 3482023)) (node (node (lf 1324083581899038754) (lf 8043699236229295472668) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1630279) (lf 1157554857747251238) (lf 1630279) (lf 1630279)) (node (lf 1630375) (lf 1071984266609279026) (lf 1630375) (lf 1630375)) (lf 3162419)))) (node (node (node (node (lf 40134926082057) (lf 3178821) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 8043537107742221467678) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107132035209) (lf 2105576) (lf 128107132035209) (lf 128107132035209)) (lf 68727060930637)) (node (node (lf 43432789794827) (lf 3178869) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 9298239969427482083368) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 129751499767816) (lf 16174948553) (lf 16174948553)) (lf 1135043461982617780)) (node (node (lf 118209782210711) (lf 7896026197850478526480) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 8855365006862502707272) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 9002902903167637831702) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345131196)) (node (node (lf 52231030431771) (lf 7379409283991684235292) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 1157559254048997388) (lf 4228243487) (lf 4228243487)) (node (lf 14967070927) (lf 9076689888258703278118) (lf 14967070927) (lf 14967070927)) (lf 3490065))) (node (node (node (lf 900812294652502148) (lf 3391821) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11068532865974057410572) (lf 9371765731446508404766) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14631420042) (lf 17249026170) (lf 14631420042) (lf 14631420042)) (lf 62129856929871)) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 9297996778346138517550) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820755) (lf 84671790792716) (lf 6241820755) (lf 6241820755)) (lf 140204310192311)) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 67624059232307) (lf 9298239990318203011150) (lf 67624059232307) (lf 67624059232307)) (node (lf 12765696389844770185298) (lf 97866870046746) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 140204578693311)) (node (node (lf 8191210140627843104910) (lf 6862963500321660567580) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 499769) (lf 17248206870) (lf 499769) (lf 499769)) (node (lf 1056849) (lf 130855172161606) (lf 1056849) (lf 1056849)) (lf 3277083))) (node (node (node (lf 42333143932939) (lf 3490135) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 8043699237328807100446) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 141303217979502) (lf 61028197523471) (lf 61028197523471)) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 30239992635415) (lf 9372062977818008420398) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 6125012664882062114830) (lf 65426780905495) (lf 65426780905495)) (lf 69827377979499)) (node (node (lf 120407194837147) (lf 6420223625954293252120) (lf 120407194837147) (lf 120407194837147)) (node (lf 1126004373065261210) (lf 88520082333708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16846119067) (lf 8781397866791225835556) (lf 16846119067) (lf 16846119067)) (lf 3195139)) (node (node (lf 1315075283132653602) (lf 8043618171436002656284) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1515681) (lf 11006148641) (lf 1515681) (lf 1515681)) (node (lf 1712289) (lf 134156257230956) (lf 1712289) (lf 1712289)) (lf 3211559))) (node (node (node (lf 95118293082253) (lf 3260771) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288702993) (lf 9372080983420424912926) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 5682236760618164142088) (lf 5436465225) (lf 5436465225)) (lf 9445818463007429755056)) (node (node (lf 116560313417880) (lf 6862891436130552741904) (lf 116560313417880) (lf 116560313417880)) (node (lf 135801968418983) (lf 9372026953419035902006) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 84672461881366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1144052860663316666)) (node (node (lf 10478020867438799962124) (lf 7822347312344609701912) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16980091067) (lf 141302814539784) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 9076689887159191650340) (lf 16980353237) (lf 16980353237)) (lf 3178761)) (node (node (lf 12282306727) (lf 8043735265026314502172) (lf 12282306727) (lf 12282306727)) (node (lf 179225630408775) (lf 1157560355305472038) (lf 179225630408775) (lf 179225630408775)) (node (lf 16175145129) (lf 1071984268756762706) (lf 16175145129) (lf 16175145129)) (lf 3309875))))) (node (node (node (node (node (lf 1130628) (lf 3522871) (lf 1130628) (lf 1130628)) (node (lf 31338833174565) (lf 8855419025868775440412) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430052551) (lf 11946434610) (lf 14430052551) (lf 14430052551)) (lf 132506789159081)) (node (node (lf 6346382602072256233604) (lf 3211631) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 7600959370658021179432) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 9076437670186895654920) (lf 5436448785) (lf 5436448785)) (lf 1675407239156768852)) (node (node (lf 47830836387863) (lf 6862900443329807499280) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 8043708259921224646714) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 9076545764274534137878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727732019293)) (node (node (lf 12684861595) (lf 8855401009271242670104) (lf 12684861595) (lf 12684861595)) (node (lf 16980091053) (lf 1107974028146950152) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 97867675353126) (lf 6376087639) (lf 6376087639)) (lf 3326217))) (node (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160329) (lf 7379481342685233922078) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296258696) (lf 15973228654) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104396091597)) (node (node (lf 9961593105863934074890) (lf 3252619) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 102816619602099) (lf 9371864818334892130348) (lf 102816619602099) (lf 102816619602099)) (node (lf 185823237144659) (lf 1044932979212042248) (lf 185823237144659) (lf 185823237144659)) (lf 69826975031351)) (node (node (lf 117659959279767) (lf 7822320286348798918672) (lf 117659959279767) (lf 117659959279767)) (node (lf 12416639145) (lf 9298122893429356281928) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 9076870023447705403414) (lf 16711885013) (lf 16711885013)) (lf 69827243729007)) (node (node (lf 86441664369572614550798350) (lf 8855148809891132719132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 9530515470) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 108863597101106) (lf 14967038111) (lf 14967038111)) (lf 3277079))) (node (node (node (lf 1812062219) (lf 3162451) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 7896044219945569435678) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285802504204) (lf 945864784204152902) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 69826438324271)) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 9371864819434403758126) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206611) (lf 115458116829196) (lf 134705007206611) (lf 134705007206611)) (lf 13872528070710259286072)) (node (node (lf 50031738724379) (lf 6198817661073102192664) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 9371909876321398472788) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 121510733439131) (lf 130852219371546) (lf 121510733439131) (lf 121510733439131)) (lf 2105473)) (node (node (lf 270361) (lf 8043564128240474112028) (lf 270361) (lf 270361)) (node (lf 96718788214909369626001440) (lf 1071945232067444758) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827025) (lf 129756465823826) (lf 1827025) (lf 1827025)) (lf 3473693))) (node (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969049742) (lf 7896161313535881281566) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448519) (lf 1157559260491448428) (lf 14027448519) (lf 14027448519)) (lf 1974385)) (node (node (lf 12147990681) (lf 1144052852273938467) (lf 12147990681) (lf 12147990681)) (node (lf 93696104730989123407855638) (lf 9372026952319524274228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 9224119712466432475150) (lf 119311441748119) (lf 119311441748119)) (lf 69827243630651)) (node (node (lf 120407194820747) (lf 7379517368183718068248) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094124061) (lf 137449759055994) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 115459727441956) (lf 6241820749) (lf 6241820749)) (lf 3285391)) (node (node (lf 99517413499013) (lf 7527172387765978988572) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445588753034933305504) (lf 1157554857613033508) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908935) (lf 137454926381166) (lf 1908935) (lf 1908935)) (lf 3424553)))) (node (node (node (node (lf 1155205) (lf 3375425) (lf 1155205) (lf 1155205)) (node (lf 97318121824421) (lf 9298239962830412316700) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 13288611910) (lf 5436416071) (lf 5436416071)) (lf 8255283307)) (node (node (lf 7527046286980775231620) (lf 3342703) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879686313) (lf 9371864816135868874792) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 90169080578056) (lf 14027448525) (lf 14027448525)) (lf 139104933028021)) (node (node (lf 1252047977422454807) (lf 6420223621556246741008) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 9076653868811560468630) (lf 9150566947541339553850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901719) (lf 15570485270) (lf 8120901719) (lf 8120901719)) (lf 114852675792889672658419804)) (node (node (lf 8117414157133615939724) (lf 9372080980121890029592) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 1157507577001721868) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 129753513033766) (lf 6376054863) (lf 6376054863)) (lf 3326221))) (node (node (node (lf 92919001391241) (lf 3260743) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118005452542083208) (lf 6862999530218191224862) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893214347) (lf 17248977012) (lf 13893214347) (lf 13893214347)) (lf 138554573168844)) (node (node (lf 783713206245908618) (lf 3375481) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1482805) (lf 9372080991117006307372) (lf 1482805) (lf 1482805)) (node (lf 119861130461395) (lf 9076861008551869251592) (lf 119861130461395) (lf 119861130461395)) (lf 17114800375)) (node (node (lf 10330573028833030774792) (lf 9371864802941729341456) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416622745) (lf 9371900864724097204300) (lf 12416622745) (lf 12416622745)) (node (lf 9150562459341049888920) (lf 7305649328194964455450) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 115457138711704186634616894)) (node (node (lf 122606218076311) (lf 6862945485923151052828) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325175) (lf 127554154512398) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 130853829984306) (lf 778333) (lf 778333)) (lf 3408153))) (node (node (node (lf 10403045515) (lf 3342675) (lf 10403045515) (lf 10403045515)) (node (lf 1062952877965025444) (lf 9297996769550045495326) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14832738445) (lf 1157554859894734918) (lf 14832738445) (lf 14832738445)) (lf 13503584177088541343790)) (node (node (lf 82209907429036952849055752) (lf 3473789) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058213) (lf 9371873826633658515502) (lf 12685058213) (lf 12685058213)) (node (lf 16443482325) (lf 134149814779916) (lf 16443482325) (lf 16443482325)) (lf 136905641238745)) (node (node (lf 50031738707979) (lf 7379409281792660979736) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015911276699) (lf 9298239994716249522262) (lf 105015911276699) (lf 105015911276699)) (node (lf 138003676356819) (lf 1044932980420001818) (lf 138003676356819) (lf 138003676356819)) (lf 1056881)) (node (node (lf 1319065) (lf 7896026204447548293148) (lf 1319065) (lf 1319065)) (node (lf 1564833) (lf 1157560354231730198) (lf 1564833) (lf 1564833)) (node (lf 1810641) (lf 137453047332946) (lf 1810641) (lf 1810641)) (lf 3490079))) (node (node (node (lf 9887797121271134789642) (lf 3473761) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8781505959783715618958) (lf 9298122870339612098590) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040714439) (lf 1157560360539963508) (lf 16040714439) (lf 16040714439)) (lf 13577380161132188794928)) (node (node (lf 14295670937) (lf 7379382255796850196496) (lf 14295670937) (lf 14295670937)) (node (lf 135802102669491) (lf 9371846809433940754486) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804653068499) (lf 15570419726) (lf 135804653068499) (lf 135804653068499)) (lf 13946306041455445884986)) (node (node (lf 981871590655615114) (lf 8043618169236979400728) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107765) (lf 747686057956655112) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 134151425392676) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 98967590576260) (lf 8043681221830785957916) (lf 98967590576260) (lf 98967590576260)) (node (lf 21743894600) (lf 17248337958) (lf 21743894600) (lf 21743894600)) (node (lf 1958055) (lf 7748524321546269409330) (lf 1958055) (lf 1958055)) (lf 3391789)))) (node (node (node (node (lf 22541666230281) (lf 3506497) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318121824393) (lf 6862945487022662680606) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455614601) (lf 17248698450) (lf 114912455614601) (lf 114912455614601)) (lf 68726792478797)) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686377) (lf 9298113868637915480104) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 108860778528776) (lf 14027432137) (lf 14027432137)) (lf 138555110105268)) (node (node (lf 100615985504407) (lf 9297915697060171284496) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639543) (lf 9372080998813587701818) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 137449020801046) (lf 8120901705) (lf 8120901705)) (lf 114852675792886373586534460)) (node (node (lf 52228882915351) (lf 6641539521041959993372) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 127554154496012) (lf 4228309039) (lf 4228309039)) (node (lf 6375989279) (lf 137450094542886) (lf 6375989279) (lf 6375989279)) (lf 3408145))) (node (node (node (lf 756688309946753156) (lf 3457353) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 26941055082509) (lf 7600878300367170224158) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593524874) (lf 16778215457) (lf 119860593524874) (lf 119860593524874)) (lf 1135039063399170220)) (node (node (lf 927837191354310794) (lf 3473785) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64325524299813) (lf 9371765740242601426990) (lf 64325524299813) (lf 64325524299813)) (node (lf 14631485651) (lf 7305550241306580729868) (lf 14631485651) (lf 14631485651)) (lf 136905775308983)) (node (node (lf 12416393353) (lf 9372080975723843518480) (lf 12416393353) (lf 12416393353)) (node (lf 16711622809) (lf 8855392031758801862734) (lf 16711622809) (lf 16711622809)) (node (lf 52232909905947) (lf 7305658335394219212826) (lf 52232909905947) (lf 52232909905947)) (lf 140204578889919)) (node (node (lf 7010483411371519295630) (lf 7895963154052764991516) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 516157) (lf 10066599958) (lf 516157) (lf 516157)) (node (lf 761937) (lf 115462009143366) (lf 761937) (lf 761937)) (lf 3522841))) (node (node (node (lf 15944059559947) (lf 3490133) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189316623) (lf 7896107270340352737310) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523106831) (lf 1157555960211685458) (lf 44535523106831) (lf 44535523106831)) (lf 16175194287)) (node (node (lf 97316510998665) (lf 3383707) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 9298122879135705120814) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 82472901722126) (lf 65426781003847) (lf 65426781003847)) (lf 9445854497302006923448)) (node (node (lf 10404369013426501148682) (lf 9150296712871999160344) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 855787295844221082) (lf 9372063014101892137072) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119123) (lf 1108013062017695770) (lf 16846119123) (lf 16846119123)) (lf 2105585)) (node (node (lf 417827) (lf 7527109337371195686940) (lf 417827) (lf 417827)) (node (lf 1548449) (lf 1157522971104264218) (lf 1548449) (lf 1548449)) (node (lf 2105561) (lf 16510681206) (lf 2105561) (lf 2105561)) (lf 3309861))) (node (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288719377) (lf 9298140884738121613342) (lf 3288719377) (lf 3288719377)) (node (lf 16040714383) (lf 76974940848136) (lf 16040714383) (lf 16040714383)) (lf 132507057856689)) (node (node (lf 14295670917) (lf 9297843639466133225488) (lf 14295670917) (lf 14295670917)) (node (lf 105015642841239) (lf 9371900852629469298742) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116164759) (lf 135249460641806) (lf 135804116164759) (lf 135804116164759)) (lf 140204578660539)) (node (node (lf 1286173) (lf 8855337958876459368472) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 17248092168) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 7748524313849688014884) (lf 16980353243) (lf 16980353243)) (lf 3514795)) (node (node (lf 1324087979945549858) (lf 9371864809538799108124) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 47834058006599) (lf 1071947981584711718) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365787725990) (lf 1044950575559098438) (lf 1108016365787725990) (lf 1108016365787725990)) (lf 3195187)))) (node (node (node (node (lf 1188972293469110281) (lf 3195205) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 101716168319113) (lf 6862963501421172195358) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 15838576673) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930605)) (node (node (lf 43433863536651) (lf 3195253) (lf 43433863536651) (lf 43433863536651)) (node (lf 32439284441139) (lf 9372026945722454507560) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027399313) (lf 130851011411976) (lf 14027399313) (lf 14027399313)) (lf 2023543)) (node (node (lf 100066162573463) (lf 9371765723749927010320) (lf 100066162573463) (lf 100066162573463)) (node (lf 3825541145) (lf 7896161336625625464904) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 1044950572337872918) (lf 14564384969) (lf 14564384969)) (lf 9445872513900345000124)) (node (node (lf 34636696838159) (lf 7526983236581629083676) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 1157509776159227918) (lf 8523341871) (lf 8523341871)) (node (lf 17114587355) (lf 1044950573411614758) (lf 17114587355) (lf 17114587355)) (lf 3522833))) (node (node (node (lf 900812294652559497) (lf 3457357) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 90673421238059478307602444) (lf 7379535385880762466334) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 127555295518770) (lf 1679437) (lf 1679437)) (lf 69826572574799)) (node (node (lf 44531361898509) (lf 3195259) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622771) (lf 9371783754641110941742) (lf 12416622771) (lf 12416622771)) (node (lf 7852433491) (lf 90169349013516) (lf 7852433491) (lf 7852433491)) (lf 16577650871)) (node (node (lf 17044376608779) (lf 7822122132363240767512) (lf 17044376608779) (lf 17044376608779)) (node (lf 67624059232283) (lf 9372026966613175435342) (lf 67624059232283) (lf 67624059232283)) (node (lf 12765570287955625000986) (lf 108861986488346) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 9445881521099734106334)) (node (node (lf 8191210140627843072142) (lf 8043555121041219354652) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 499761) (lf 891801246972297238) (lf 499761) (lf 499761)) (node (lf 663585) (lf 134153707094086) (lf 663585) (lf 663585)) (lf 3293467))) (node (node (node (lf 42334217674763) (lf 3539287) (lf 42334217674763) (lf 42334217674763)) (node (lf 11142328850567662002190) (lf 9371864810638310735902) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 61029271330831) (lf 141303620632692) (lf 61029271330831) (lf 61029271330831)) (lf 17114718415)) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 65424633258023) (lf 9372080992216517935150) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 84671925010446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 69827377979483)) (node (node (lf 102814874558603) (lf 6715371531134182948888) (lf 102814874558603) (lf 102814874558603)) (node (lf 1126003273486450842) (lf 88520216551438) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9224371956933029675162) (lf 9076545771971115532324) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 1315079681179164706) (lf 8855274910680699322396) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105529) (lf 11007172644) (lf 2105529) (lf 2105529)) (node (lf 9445732885817342951584) (lf 135255768875116) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227943))) (node (node (node (lf 112710479126669) (lf 3309923) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 78074452492296) (lf 7583965263) (lf 7583965263)) (lf 2007157)) (node (node (lf 116560313385092) (lf 7379400270195359711248) (lf 116560313385092) (lf 116560313385092)) (node (lf 135801968418967) (lf 9372062982216054931510) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 90170020102166) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 138555311210682)) (node (node (lf 10478164998020239958042) (lf 8855364980474223640600) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058221) (lf 1157554855733985288) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 9224263839749136498724) (lf 14832803997) (lf 14832803997)) (lf 3211529)) (node (node (lf 12282355879) (lf 8855392004271011168284) (lf 12282355879) (lf 12282355879)) (node (lf 179226167279687) (lf 1125991177113255974) (lf 179226167279687) (lf 179226167279687)) (node (lf 16712016041) (lf 1108016365787070574) (lf 16712016041) (lf 16712016041)) (lf 3326259))))))
set_option maxRecDepth 524288 in
private def p30599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc1f5876f080e1b243418ae10b7e1f643b3891f002e1f76077896c8ecf176c1f283e30ecd1f6671c8b7c8b7f1d443ab8afd05061d5457f83210c261d1c00a820d0fce1fa43b9877511261ecc33785bf091212340978aef123e00c44b644078e8e1d4c3a88b010eaa2bfc251802d15060c843af83eb0eae2bf414186130bb6175c2dc850f0a2e19bc57d8aef11261dcc3f38407041a0054211476f8ea21d5c57e82830eaa2bfc19087530c5e18c430987470bb60f941f188b3116e1dcc3ba88930fd219bc106848d002a247c3b3c08101c51d7e34085130ad21b24260885311610fae01687570ea618bc21f8631046a1d44471875515fe2c0457b83eb0996317c341875f07e50fae3a8875515fe10fc471875316021d5c2f485e30c1610341f582af0d061a5c5fd8c6d1cf231c43088f1687d71d4447183eb0ebf209c72481e0805b38ac01642598fae076e4338824805b1d443aa8aff005a2bbc28b875704061d4c317843f0c6208d44718b0107be096457082d503c60ab419c875f0d022bdc07780f512da274c3b38be503b61f643b783f28ecf1d4c3a88b0106ea15c43aa8aff0646071c3ab863103c60f7c2f48ef9002a04bc3d787710f86060c02a8f148ebf317c2f485e50bc62fec6378c6d1cf231c40fb86110fba1f843af8767117e22a437986ad156f14c426984b684b31d443aa8aff15de145c3ab8afd09121d4c3098b010e8e0f8c1e88683063a317c36485e90bc622cc5fd8c6d0ee6224c337825904d22ada016c6010ea21d5c3a986311e3e1d5457f8b0118be1a0c0168ae09e3f176c2eb86011e3d00b63ab875307c60f7c318862f03c608cc016800700f23b2a790c7790f6d3c7e21087550ea60f8c1ef86970bea078c1154f1d805a001a78dc2d30d2d3c662b881829e2f0fbc40ec5e1103a22f443b4f158ea61d5c1f183d9049a18c2789c35505593c4602781749e1f1d5c3a9862e9e1b12ac425c0031096222c3b24f0b86aa05b2784c1ab02dd3c1e01187db0efb22f43be4f059c9607e273cc7530ea21be42ad8e0c8fcb1f9473c83fe9e07013c0034f018ea216a42ef4eff8af205840c74efd874e05940de4efb8c0a1b6277cc28f03c608a24e0cef906d20d944e04ef9937a0dcc4f14ef7892e108a770cee103053bd61e885c90379057e0af80069de701340034ef18b821cbc46a88689ddf1dc4776c80105753bae1c281ee9dd307341bd83a307cd3b9e14382509dcb012c0034ac18b92172c1f3467d8eae19f2529c811078d289e5298099012e289a529ca53012a2b0276dcedb078d39063bc88748f4739043d14ee38ee622ca770c5c10f86232c4354edf91961fba76ec1cd0b0602140c748539196214a438c77710e21702420c87310813b6e40788d591ae235276cc7b91daf23043d14ed58c0208ca769c60108553b4646588008f77229c3dd42f586a20bd41564ecf8c121b62766c9590d06255a765c28f06fe078c1264ec988463b1e2f3842a9d8b073c09d85d707cd3b0e0c182bb0f8a22d440142d583c60dfc16a4ec184663afe2f482289d7b0b2c0f74ebb8b021c8a75ccc09180a0f9a75bcbeb17de0f9a75ac3a306ad3ace165821103d93ac616280f88277073c09d4eaf874a0d720dbc1cb074e06da756cea910593aae3ef8ea9914e1e4a753c2c505513a9627984b69013235c4044ea39b8a178c6e44d818bda179c6c04ea18bda17c46f247338e921cca74fc74b0ae20f1c0c188111d3b232c3e14e9b878e225444b88149d33092c0f74e979196224274ac8a71185216646b88589087235c4214883917a220a749c2d303dd3a4672581f490f321e42f04e8f8fc21e9e44587a69d1b09745d44e8b8012114a744c53b1cdd39ce73983fc9063219c41847618ec2000a743ce310fb53a160248e83801e001a740ce1d0f7538367068e7f8bc630723b7c76f104d1dae00187698ed61da273ec76f0fc939ee3f284011cf31dbc4194e778ebe20ac200479191821e4273ac4f5024d38f60ea8e3d03f139ce41888670fc539c600980069cdf135c736c4011cd712ac734c82b11822122706c7530ea2383437c4e67808a39961f9875b903a1d6c3acc759000538de0ea8e369cb718342f04e498ede1f62706c557182e1d4c72487551c4a30ac617853103aa3994706887d8bc221f43b3884b1cb539963ab87530c5e10fc731c4bf1cc312a472fc3f31cbb389c4234e5b897e12a2724c7530ea23922710c0031c420782721c1d51c853966433884c9caf01945cd4e559ca21782729c5e10952394643e8e4f9116212a726c01303dd392e2f087dd118221e2724c3d907a20d5c37d4e4789560a94722c84d10ce1ff2721c25d03f1390646087f69c7f075416f8e298bc238a41524e3d8fba1d7c3fb82a49c77004c0804e398eae1d542ed85d70bce108c30542a185421fdc3af87dd03ed2f3e16e8bce9c6f0b7c1524e3590fa1782719c7f51c6322f43e84e2f9c5a38a42f04e2d856a0a8a3c4c8bd0f1138ae3aa875309961a52714c87d0ff7222c3fd4e1d914e1d8256ec6a715b921ee43d8e1c9c4f22f440e4e2585921a5a711c1df000638863e888bd0eb1387e02480069c3b07542f04e1b90f23866460882a8ec71d8c70bc87b0bc1385627a84b69c27229c43d4e1191821f72707c1d517dd38363068c229c1707540fc4e0983ae0a82703c4030841) (ReplayFast.packedGroup 6 0xdd40f18ae5063a0714761407d8106004478787510ea62cd43ab8b3100fa2a9c30f8e9318cd0aee78787510ea62cd43ab8b310576078c553861f05a6319a15dc7570ea22cc424682850392020c02a81d90eaa2ccc3a98b350e8e2b941b7831d154625ec15d880110061dc43b9879710221f1406583c714be3c644fb4a5f81261d543a9875107ca06140748ef50d3a297c0cc8bda95471d543a88b330a360c743a98b3506de1d5c598848d050a0724041805503b21d1c2e483e507a20aec40087710f2e1ebc40880cb02560f1c0498103033e06fc52f48b38a3604ba449c2d31c9907962ed83e507c600cc07140839e1e1d543a88b330ea62cd43ab8b3111262b940f288b303c6020c55389f70c3e319c07a8681165d22ce78783e307b2004c12881ea83cb1d4444982d315c9020e3a8889315ca22cc7878753166a1d5c59885db07ca0f8c0f181e504462a9c0718083125d224e78787550ea22ccc3a98b35055e1a0c449869718cd274e48f8bf491271d443a98b351e1e1d5c59883e307b2224a48fc30705be00b2459c3d91e1e0f8c3a8875716621d4c59a8c5b1127187c1288aa68fbb21dc2f047678eaa1d4c34b46698f86232c3d741a38eea2252068c3e307b203440f381818012094a068c3e307b2001c04281e3007601cc128408587c60f64127408382ee08d430f806101222e6a016c7570eaa1d4c3a8874716022bf457f80d115de122428b818112da071c1918085154609fc30f866f11261dcc3d8812f005a01543a8818112da034457785db07ca0f8c00a801901c6247a016c7510eae2bf40688aef09121d5457f875316020214551861f0e8e09fc33788950eea21bc40a88930ee61ec444887710f861f740168c670d062b840c0896d0646071c041851701ea04ac0d189d2810b1d443ab8afd0eaa2bfc068802d0ea62c041f183d911661a0c570808515e2187462d824f0eae1d540f1860a810b1d443aa8aff030225b419181c701a22bbc28b875715fa12243b38af700aa021404089d3123e0a1433487970f321e6c3b887730eea1f0c3d8881510de068c0964af7805a176c2e8845291671d440c0896d0fba1d5c57e802d0ea62c042ed85d118ce187457887671166114a3b3c751030225b40688aef002a00643b3891e8303020c3a8875515fe03445778517005a1d4c580874707c60f646278af701de03a457089d306de0c7436481811162094c3b881d91dd92bde04187510eaa2bfc3a98af71601313e3ee80830ea21d5c57e875515fe00b43a98b011546187c6338af78d062bda3eec0830ea21d5c57e875501a22bbc244875316021d1c33f86970fba2a8c13f861f06e619bc448877111921c5c2b880f513a51f7662787550ea61d5c06886970bd2182c33f8083005a1d441f183df07b23be40f1801504a61f74459c0550ea21d5c57e875515fe0344577851709121d1c19186c911661dcc0c081c70f32274c03e891f050a033a0c0c0550ea21d5c57e875515fe034457785170ea62c043a384070302187448f808115e1313e33f80830ea21d5c57e875515fe03445778517005a1d4c58085db0ba2316c30f861d15462bc422980550102021448f89d303020c8c18e896d15ef03bc57040838ea61d44580875515fe2bdc340875715fa0344577802d0bb617441f48af108a6013451e8c670c3e2a8c041800681a3176c2eb80d1002a3b225fdc5e7084528f63aa87530d2906063a9875116020dd42b8875715fa123414281c90eaa2bfc3a383e50d9222c445987710ee61f0c3cc886d0302032c2e0813d0336024c77a8a3c96ff17d411848bf80a6001a429c0cf0edf1e643b987b1025d068e08187530ea22c043a385c907ca0f442b883750b8206041e381a3027a06ec51e40d1805a1d443ab8afd0ea62c042ed85d101a2187c30e8aa315e2114c02a8081010a247c4e981c9050a15c41ba86690f2e1dc43e181828cd30154040891f03921dba068c02d0ea21d5457f875715fa1d4c580874716fe316c20d88bf01a2224c3b988b310a619a457b868116c7144c36446698ea21d5457f802d16fe214c62d841b189e103425c86690a1e2bd61ff8a8387e2238e713882890a70c841918a83006a25b2334c02d16fe316c20d87510eae2bf445f80d111261dcc45987b116c61d5457f875316021d1c36486c70d06214c570812d0fb9034601687510eae2bf43a385db0ba217243378669090a11fc246863915e22bd448f845301a211ea45fc283050a2a0c019891e90a7040c34f802d0ea2175c2e48c5b0836313c28284dd15f51dbe24680ce8b7f1b6c1ae402d8ea21d5457f87530bae174401685bf0a26146c57b896d09a203bc34b45bf805a1d4c3a8875515fe2c042eb85d10b7e19fc34084d115ed16fe30987510eaa2bfc3ab8afd0ea62c043a385db07ca0f8c2df89d3038a15c41ba84070e2e0f04190832311922344541896d0ee21ddc44887c90cde060c244848d00aa2bbc48f803501c516fe3ab87530c5e18c430987510eaa2bfc57e87470b7e1b2445888b311721dc43b987771192224c3da876f12da071c09780150ece247c3ecc285091a19ba3b7c7530ea22c043a380e901ce2bdc57085690ebf0dbc38b45bf86460c744b680e715c1101e1ba85710d921c5c45883eb91962322016c7510eaa2bfc0168a830642128c3ab87530c5e18c458087470ebe)) (q (ReplayFast.packedGroup 6 0x174422987510eae1d4c5ac80bd0ee209fc3e18571038a201c1f183d915ee019c1288aac822f13dc17f86c0818702f43b887c30ea61d443ab8b590ae20714403875516ae176c1f283e301c624d408d8b4b022e1a0c5738af700c22ab40f180c301de27da061c5db0bae030c21541178eae1d4405e877111921f0c3a98b5906ea15c43a387170c261d443ab85db07c60f9440380e3126a1d4c5ac8571038a174408b411b8ea21d5c2ed83e307ca201c071893511921f0c3a98b5906ea15c40e2875516ae1d1c2e886810e2e184c08bcaf700c6114c03e40c38bb6175c5fd40bf838a060a05ec7510eae07143aa8b570f5e02f44c6851b064604aa05ec7510eae02f457387550ea602fc3bc80ef0d2a2f2a05fc8070ea21d5c2ed83e507c602fc49a813101c502fe3a887550eae2d5c08d8b510a1e21ac3e6875316b215c40e288070e8e06941dc8317005a045c0988a7b0b2617040d480c3017e2da20d2c8b10ea21d5c05e8ae70eaa2d5c08d8b510a1e2d8c43588110f9a1d4c5ac83750ae20714403874707b20f441e3877902621b14352802d022e29ec2c983930b822c541538357027a31140d280c316d12d8e1e087510eaa1d5c5ab87470ef21b2208dc7510eae02f457388b10eaa2d5c3a3811b005a0c5c3bc80ef16c62d2a05ec8110f9a1ebc3a987510eae2d641ba81c5100e1d545ab87470bb60f941f18683063a308c4c68c430b62143c289851716a22d2c5958c4f0232046c53d802d07320f1c0d4809301be24d405e8b8e989f201c5e580ed165e021205ec7570ea2175c1ef83bb050202f454f81a9006a29ec08c813a971f1d443ab875516ae310c28b8b2b0a1e2d442d887af1846263418e88110f9a1d4c5ac8375038a201c3a38b8f0232046c53d802d07320f1c0d4828101822a7c01a8b68988b21ac3e687530ea21d5c5ac8571038a201c3aa8b570e8e176c1f283e30d4a00b408b8a7b0b2617040d28093017e037c49a4c438ea21d543ab8b57063a1d4c5ac86830e8e30be45886c8965f2cbc0034c23863a071428d812a97fb1ecc3f4c8970fd119a60e3866897eb0f1c09688130f6322d43d84be790260f1a3b3c3e500921d9a5e7c27f0c6e2e7e4018c2290a7071c4294b7f8f6222d43cc4b33969603d45734b318bb6175c1f183df046210a44fb48578eee215a403c00f1de51de63a987510eae2d643aa8b570d021a0c5a580ef15cd0ba645d82e90ef2201a402c8d710092cbe3ab87510bb617441f283e307b210c40288053085e2d5406f818f1dea2cfc49a8a1114f6025c0a18b9e9633184c2294b0190e61ed257fc051000d2bf608d813a95ef0dd40c1475f8d061d7a578c777038e1ed40974aef8eae1d4c3184ae5947a21a2551c5c1151f1ec445a886c8eeb1dd43cd4a3d91ae1f2a4e9c167000d19a60978669030524be35687f7114b23044524085810a28f23cfc21303d91d963b2800281a30b84016408581a217d457080d10f3e17c4042479f8eaa1d4c78d408584fe1d5c3a9862f01091d9e0258ef4810b02144e940d18bb6175c06884210bca1d9a150c1d505411d9e570879f0bd2132c13f87570ea6175c2e483df07a213f4183802d14be24bc3b3862f13a5297e09881228ecf1d5c3aa87511545034613f879f1e1e1d9c00582d301de00f410182af01a2001c401804117ce25ee0e98e228f3f09fc3ab875312f61e7c52f862f0bae176c2118a8f0f3e316a52fca5f16f91e7e2eb85db08461d5c3aa87530c163c6c3cf4a8f8eae1d4c3a88b2d0c3a2caa4bdc5e712f5021604288038eae1d4c3a88803151e2d62570c7550ea638924e9cc4318d20f7c1e889d2958f038c49a497b84fe1d4c3a885db0bae10ac787897b158e316c57282d301de2b8430e8b2d07d22d32572c7550ea61d4434e80ed03da2b8430e8621010a2aba570c7570ea61d445ac808510052b1e1f183df16fd2a9e30e8c2292f70f8c1ef8b7f0bb6175c21587530ea227dc62d861d165a263c4bd8aa095472a8c30e8b570d4a2d42551c7550ea61d445ad86a516a52a3e3108aae90071d5c3a8880294bf104c62549f78eae1d543058751131a2a7c595897b803a2df2497cc45179e2ff2401c61d0c462ab23cfc3e307be3afa014c0290056182a11fc7790f3d01f61f1807d0ea23c3c3a98b350eae2cc41ec8253047d20061048bf28fdf202445743f9802e2df215dc193176109fe03e827f1e1e021213fcf0f0ea21d4c59a8757166208fe553861f1845020e1fc8e1b0bc101f603e82d3047d01f660e87510eaa2ccc3a98b35185e1a04597823f01061d5c598807d151e0a0c19080551e1e0f8c1ef83d10bd2178c2f28269158e308c38682c501ea0c1c4fb802d038a0e5c74f423f80fa020c00881ec80fb020c02a81d90ea21d545998753166a1d5c598874700fa2c6428b8489047e2a9c0f18ae50d060dbc18e86c91dde22c211fc27f0c3e0dcc11f866f1d2e1fba03ec08300aa07643a88753166a1d5c598807d002a00cc49781c9050a123406787970ee21fbc15d8ae503c62a9c30f8373047d0aee3a8807d006a25ec019892f0eaa2ccc3a98b350d062a8a03ec08300221d443aa8b330ea62cd403e86830d022b9459781e301ea176c1f283e30122023c02480e080fb020c008805503b21d543a88b330ea62cd42ed83e507c60aec49780e1009201f44fb808f0ae2) (ReplayFast.packedGroup 6 0x1ed43aa8b5b090a2a8401a88b3131d16e602a807d0ea61d443a385db0ba219bc3098772890b082c0f880818bc61dea03ac7510ea600ac49b802f0f8601fc1db80150eaa2d6c03e87470fd6226433686390ef607c410c8aa10642082a015c02f002a1d4c3a8875516b60f942ed83e30056037c01980311542263c19087510ea601d459a875516b6146c02a800700e201cc5098aaf0ade1f2203ac075000d01fe00a87530ea21d545ad807d07ca176c1f185b90b6e12342428937166a037c0198031010201fc02a8aa1131e2abc50983210f930dc433447c3805e176c2eb8420876f01f43a9875105060a145508033126d00be3a98751005e1f0c1db477b8bb617241f183d10ef51f0e09487c2805f00bc3e1c00b0072001c2ed83e307ca037c3a9875100ea01cc59a8aef173d00be3a987510b920f441f281bf14fa1d5c3aa800b0f86182c10c802f126e2ea43a9875107c60f4404a826715bd1f0e3a987510b920f441f281bf14fa2ec45e187c1832622fc5ec477b88f609bc3bd479b84de2b7a3bdc7530ea22d0403e8adf0c861d4c3a88b410eae2b7c332809917651d9e439879c87f30a1424680ca857724dc1fc8aa080931d4c3a887670096012453e82bb17b11dce2228453166907961908323154200d44c740858ea6079404287730eaa01343bd43b78262263a0f2c3b715c202143a987550ef61d4c3a883e50ba217241ec83d100a210c40298357037a063c58b81e514251dee34b80f70d290ede042807980f23a0a0bec1c9012e165c06587950f36235c44b87cb0f8e069c1db817c8ee315c457b87710e2d1de60258e828eef13d409040bd8eae1d4c05e827e8ee7176c2e88aef08a505fe2b883750e2e05fc3b8c8d10d3b21cc3e440f781ee001a0aec15d141a27940a689ac82bb05745288143162516fe01580e28a7f0b24155451388e210f2287cbd5187a0d1460441e58ea205745ea41a59d3619ba0aec147028229e208dc2d3049901f6403807d010a046c0058b2e80fb0f6440385d107ca1d443ab807d1422046c00581a5031e1d4c5ac800702be3bfc58a8b550dc61bf4638411b834a201c08d815d1739046e08d88070ea21d5c03e8a11165e1d543a980f101e61a720aec7510eae176c1f183e5100e038c49a81a50ba20f6403e8a11031e175c5c280bb176a013c0f2898d00322cac2118471087a057405841e58ea21d5c03e81e51421046e3a887570bb60f8c1f2880701c624d40d285d107b201f4508818f010a2e145ce80bb176a046c0278a9f002e26340f2c0e5000d06963a8875700fa28443a98b590eaa2d5c34086831665046e3a887570bb60f8c1f2880701c624d408d83d90ba201f45088085031e1d4c5ac875516ae3b2c5738683170a2e7405d8bb5009e001c009824c823709fc40387570ea61d4455686371006395a05ec63710062e6a03ec0bd00fa031e02980c38016001a05ec7570ea202f40618b4a817b1d443aa875716ae0f8c1e883d907be02f40818ec5131a0c8c28d875316b21d1c340811b0ee230ba061c07d00a6001c3a8875700fa030c5aa85590eaa1d4c2eb85d109a203dc34b40c380fa014c05e81030ea21d5c2eb85c907ca0f8c1ef83d907a2030c2c4858d0b0e2cfc53d8b51037e11c428280070be6002c76285e51661030e03e8053027a1d4c3a8875716b20dd42b881c5100e176c2e8817f0f821f243bd877710c2234429f84a3018e001c00984530185031e3a987510eae2d641ba85710eaa2d5c3a385d70ba2184c38b867f0d0213445a5407d817a040c40387570ea217241f283d1037629ec03e8b55028616345c881a5131a1d443aa875716ae0c8c28d875316b20dd42b881c5100e1d1c2ed83e507c605fc3e187710f5e21ac09785c1002a031c56341a58ea21d5c1e885c9017a040c1f281bb14f616340a1875316b20dd42b881c507b21de40bf8bdb0f821dec43085410db61b8c58a8ae106b501f63a987510eae2d641ba8571038a201c3a385db0ba201f40d2898d0ef205fc5ed87c9010a1ddc4688b190e2d069603e87510eae0f442e480bd02060f940dd8a7b0ea62d643aa8b570ba2041c0828b51005a07940d28b4b095a1bec2af41a58646146c1ba8571038a1d543a9874707be0f4425c868117b605fc34e82c90f86069418441e5817a1d443ab83d10b92040c1f281bb14f60414083875516ae146c03e85310ea62d641ba8571038a239419c81e516961a045ed817f0d3a0b243e28bd70ee6391c42a84c080fb1d443ab83d10b9202f408183e5037629ec1ec819702822c542878b4b0b7e01f2287c7510eae0f442e480bd02060f940dd8a7b03ca26340c9877901da001c0288431010a2ed20f2c7510eae0f442e480bd02060f940dd8a7b0bae041c0828b51005a12b435f8500834b1dc434f88b10d8901f63a987510eae2d641ba8571038a201c3aa8b570e8e176c1f283e30d02144c38988c911a21dc43bb87af10d61f242e08af7088201f42168b3f090211f449a8b2b01c607940188015153e2634190812e81870f641f1824d0eae1d4c5e740bd8ea21d5c40383e307b2030c05e824d155902f63a987510eae2d642b881c5017a1dc43e187470eaa2d5c46481a50c261d7c57383750e2e2bdc3408b4b01ee201c2ed83e507c6018449a8aff01bd030e3a98757034a18bc061800d100e2cba0d2c8070bb6))) (q (q (ReplayFast.packedGroup 6 0xf44136807d0bd2129203ec5ef0bd201f462e44a5894a312a28bc881186907e63f681f8894b117462e41f9986a175c2e484fd0052024c1f183d104ce383c73f88871102145c16b85c90bb600a4049847b0ef61d5c3aa87530ea22b245698ad915ae2b5431f8bf918ae07e43f18867087a213429884a509721a0434a8c6c910f2fbc12e8c2a9103305c26b8c10854b075c15240d18be20f441ef83070bce17b427a80d118c921de157869690ab03940b6482d906a20b241dce7b1c1520de7398e0a906b229c44447e58e4e1bca3b1c6f30ec6230a3e0c1d71c511da62558e511cb51a960ea8f048c87000c3b487e281d71784001876910fd01f63ab87510d4a2b22014c02900f720043a887530df20f8c1e883df07b23adc2ae8e0c805b0bec093402b8a2e3182014c3e307a239fc5d48c3d185600a42fa85f104d230d403d87c10e4e1f92014c7ed100230ac61e8c350e4e30443a883e307be0f641e882691d6e17dc3f28643005a0b5c0158029182e135c03e4029896e10b4014402d805a0b8c0758bbc8c871dec2eb85c909a6141407582d7023a1ab405b88ab08aa20aa075c3d907a20ab4075835c80fb01f456c86ad0c8622ac415c83108011f062f8877b08e21f0421e40eb835603aa068c0d118c117460d581268b7f1154744407b8ef60f942ed85d10b920f8c1e88471087a10e405980b70abe06ec27a8007081601ec2df40298ef61d5c3aa83e50bb60f8c21c80b3000e01ec01480e2904b100413fc003105623043ae402b80fa00ac3ab87530c5e2a9c13f48119caa12aa401ce4b03ed20062f48c1c8fdb179460e47eb8bce30723f2cc3507c60f441ef83d91d6e247c75c40eb8ef6001c15480eb023d1f4639386508f9b039408f45178eaa1d4428b40d198ba2f0c620872701a11a9659d86411671145e28b86a50d461a8455946a58ea21d5428b802d0d4a2b623e5c1ab016d1f2646088868f831dec05b81690ef60f7c1e887c08f8722042f047c185560ab418681ab000e03c40b647b7954a1b8455547b583aa3a423cec097013228aa3cdc7570ea22994531864114511dee3bd8c1c8f27289c492477b8ea2176c2e483e307be0f641e885e30bce17a42f282691856304475b8c3500a2014c5d4847b1d1a383422e8acf0e4e30f23b9c1930152000c70e87928edf071418f812e805f04bc20a802f0f6d1d1e00c827d00c2214a336c74f050619ba310c29101bd16e62cf87448a2f2ad456e8ad4884f0bdc15683a7023d109621285d5084d106e3a7866c876f127c06f43218d2615f438f431d8ea60cc434786d485770dd438a42b7947a1eb20f2c5c115ca06a20d0c165000d067e00981ec83070724031856f030502f60e2837100c2060a042c0031d020542040c4cb096901fe191851b00931704547812a805701240078e1f00550126024800b15fe00aa024c7530ea21d5c1f285db07c60f640718937009201fc317825080ff1d443a98b35155e019405e40498bb60f8c1f280e3005617441e8845300a2012423880b30bda17d413440498c2601f43a887530bb60f8c1f280e3126e123414281c90056024c3a385d708462cb43ec889910e61e746088413019900ce3f281f680630724191851b0ede0332015cba90056179c01980310ea61d441f183df17ca01244c7807f16fa08cc0408801154101263a987510eaa2d6c28d804880ff1d4c3a883e50b920f440058131037e2f0c3e08a7c8093021400a807f0091021601887530ea20f942ed83e307be038411982ba80931d4c3a8875516b60c8c0188be516c21034473807d0e8e2df409783b70f6a21cc3f588990cde19b431c81e51cb607c443f88770416219c45e88250fa20fbc31081dc806700ac1fa87530ea21d545ad807d165a122428b8033082a20dc44b87b306422d84024898f064604ba024c7510ea60124574807d0eaa2d6c596803306422d845be84890a2e00ac1fa8415106a22d4436874707ca17241e8813101de039c0df8bc3169a284c53e81a10ad61702024c03300fa1d4c3a8875516b62cb41908b7d0062002c5b0808518be2f94244851700560fd420a8837112e1ecc41c8873102e1d1c1f285db0b920f8c1e8831d056e04bc4c78131000e06fc5e1804914fa067c06f83c7050a24da190c5e7005500ce3a98751165a00c401583e50bb60f8c1ef801501c224dc00d8aa10bce08ca018c02b0ea61d441f285db07c6004c01880e1126e00cc00385e7176202ec0268b98810317d401540358bd20c32019cb77006307643a987510eaa2d6c00a8081076e00d401980311542263c1908485038e146c5fe812e806b1d443a989370392020403f83b7002a07643aa8b5b00fa1d1c20d86390cda225444d889710361ecc3f68485154200d44c7832311651216190820c883700ac040841b0bea079662e8bb10ea61d441f183d103ca2fca040c015002600ac1fa87530ea21d545ad807d0e8e0f8c1e88b2d0912145c20a883910e622642f38bb1010224dc01d8285042619b45f9863903cb09743cd408187ca176c1f180df00eb004c779402b900e1d443a985db07c60f9401580e1126e01d45d88b7d01762e6203ac7510ea6176c1f183e50056038449b85e9010100be40d883a80571d4c3a8875516b600bc0f2802f076e1f0c03f87510ea600ac49b81c9002a01d4439879d019e16e444d881b0fda) (ReplayFast.packedGroup 6 0x74c5d84bcf887e0fba5c7cb8f0cd52f2e462840084b309640f04bc388e22dda5dec83107f92ed612e81f49767011c3b54bb1903a0fc25d4c3eb0ed92e7e16e87c09143010c4504b9d8c7617825cdc7d31c2207da5ccc64303ed2e463c38832971f068c46d4b858f322df63d8812e95e32bc41e3416b82d6001a5bbc04d08a210e25b4c8e307f92d8e331874496c3072440a88130eea1ec406683c1025d2d6e00280df01ba0a5401e4b59831e0e0407f4b578afe2d561bd818e969b0ec40de4b4b8ab612d25a0c01303d52cfe05b80b116770a2c0714b398d861aaa59ac4d7080101f603e8e08966704a401e4b3197862f041f34b2f87d6294a596c4db094d2cae25c853109692c6616f81f6962f0b8c0fb4b1589a6217625c84b2901721744054b1389a612e42574af78ab612da577c2e105492ba60dd80b695cf0dfc14383e695cb0abc56f432b8e021bec2bb832a95c312fc3454adf85be382256ec4fd02410b0616088b295b30a4c33c4ad7855e07b256ac2df145307dc1018a2895a707b434c82030d8607dc3558acb8fda1f82514ca2903d92b2608f852309f92b1e38685630ef52ae62098c8c93cb136c4f24ab589ae0ffa559cedb0e612abe0088e1e955b134c20040918ff61d92046c091000a0232555c6ff0df60ebc2dc4aa78e021be41be872286570e0c391430f86561b52185c30f07960c2a550c2551c152a7e17087c0951f12e425a4a7d899212d253dc49d0a4a10822a7c5450a9e177a532c6ff0e460f243a2488391061f72531ce31131d1d6e3ad83ee94530abc7044a13879a0f6c1844a1190620ffa506c2e111ad27de25c84a893cb0b8c08a478f8f1e209a4c7c20903b926361718e0a926f3b5c08a49358f9e0f1a48fc5310955239e09888e5801600f246bc2b51c11232e10487b490eb21d42f048c987fe231673484a69187044c460c7a70ec922f63b588b58ffa3822459c34b055522c61a6835307cd22a629680fe914f0b3c0f748a1817601b244ec2af0d31225e20983fe912b129c7228e089117382471981e0911321e445286aa910f12fc253488590e22372440c185011d21fe1aa82aa90eb396425348739cbe129a437c66b10db068c40a402f8a3200ba435c1c51dc11d1e245874682fb12040be407f838e01fa3b8c1c50ee1101e3a5840690d3071474f417f838a05fa433c05311011dbe28a876e85771d2c15d475f8e9a1d7a3aac7551df521963aa8ece8d931d3436446c78e9a1b1a397c7490e5d1cc63a487308e5b1d2439646c58e9a1b12388c74b0e2107760e981dc83bf074c0ef40cf8392033a065c1c9019519be3a7866e825f071c097412b838e04aa096c1c702591c4e3a587128e2f1d2c38b470f8e961c3a38ac74b0e2919ae3a7866a90bb21cc432483990e62172406c87310711f3e43987ce8007203400147ff901a1ffa3d5c80d0f551e3e406878e8f0f20343c347bf90ce1efa3d4c8670f511e36433878c8f0b219c3c24845912e211241fc897107d1fce44b87f290b722d442d48639196218a41ec8cb1079218646b88609037222c45047bd91161ef240cc8a711091e2e453878a8eff23043bf4817917a22722f0c87f0bc1170643a85c0902b21bc2e0481390da17023b6c86b0b811d7643485c0878f205c1e34753902a0f1a001c76d00051d463ae8002834f070c0d340cd83920332336c1d71c590a8e0eb82a283ef07540fb41f583aa07d20d4c1c30351143e308850e8913122433645b98ea216e2190c753064118860e88620876f07441db43f983920fe23ecc74f0fb11e7e006879e901f149477b4801839a3bfa3f8c1cb1df91fae3a98eba85ab0cb416a475780263aca071c1d101c503760e880dc81c3074407040df83a2037a0c7c1cd031d06fe0e581be8377072c0dd467b8eae19ea33cc7570cf11c8e3a987228db31d5436c47458ea21d1236bc7550dad1b563aa86d48da71d5436941b9839606e20dec1cb03791d0e3a887428e831d443a0473f8ea21cfa390c7530e411c7e3a9871e8e3b1d4c38e47e7870a3b723e8c20b078e204c3e5c8b50fcd1e6e38186fe8ef70f1c2e08e4110311dce40783c68ec70f1c40d88188bb706ac05845c983563c42287c60d1bc1129602787ca87cb1784709888884e309746c4426b84d60f3413843e3808e1dca1efc6110fa10f6646b87f087a30754019422983ae391a0fcc45d1cdd045e30887270ec503460048ee480fb38643fb407b89ba1002015c00b045100a6400807d0052024c1f183df07a2099c03d81f9022e17b42f385f101a2221c183802a83f301f43a9875107b20f4437d86f90ab60d5a08bc0291cfe17242ed809308f601f43bd888107b20f441ac80291cfe221c2e485db012611ec1f182670a1e0f9455c407b8fd601f401480930ef6176c2e48e7f08f622040148e7f110e17242ed809308f60f8c1e882670ea61d441ec807b022e0d742f282ad05ae0f945678acd157207e43708c7487cb00a4608845d185507e63a98751159e2b3455c81f90dc2300441d8c52822f17242ed8029012611ec1f28ef500fa1d543a885f718ba12945ec879b0326045c5e148818ab210f2426c4010d5620bc3f6c88b115107860e981e08baf222c4624517800e03b409041f98eaa1d4456786a1159501f63f581f90be6145c2e485db0052024c0fc85ef08f6175c2f984fd07c6)) (q (ReplayFast.packedGroup 6 0xf3c134826d012624d457581fb150a005c18f8e87819a1dd43a94935820a0c5449a81a89cef072c0e686e90dc231c272ac1cb039a1b7c637cc6f149d387e192830c9c1f2be441983fc98370ecc3308ef304dd2fde1a482aa979b071c0e184d9021d2f1e2bc818e977f178c3a24b8d823a169c0dd4b6d86621a4436c4b518522038a57dc04700052be60ea800295e718643454a8383260432310c621092a128433243fb95060fea56ec43b091e10f2538c7190dfd195632a8a6d892619ea4f3c4b9020126260028f0892470b1c34d491d8b8a171c763840a8ed30e8c0f78e8703d918fe2478e0f096e395425a44b18c1a1f72127c4c509ce12c2044c0091c3d015e73b8848806b08ec0ee400197e614c41278001085a18fc01a84550396073c73684d309b204840058056806b11540e881cb039a073c0208e6d09a6136401a808902422e3201ac3f50bb2072c2ee81cf02422e34004842316da104c01a405787ea17642ee842316da104c02b463f981a00042168ef91e6a248a27dc3dd03960f3c0e7811f09f6048213cc2c703d905f60058038827f0ce415140018002306a01ac0571e59000612784a30bb2172c1e785310bca2f3402a8b7718662b7428080350bd2179c2f187450002136c25588491c323b5c7088769027e01ec57982e317e104fe2ee83e10cf2136c4c481d1039a18fc5fb898d05c6279413c891d139e04fc0be49898396073c57c8a6d020a261a3b4c1cb039e2bec5388105131118f6322863d16a100060008bc5177e2f1c4f38768806b0f741e7803495bb093c2f284a30bb2172c0e581cf0bce2b7279dc4d302412f3602081d1039602c4491c9231729279e26b84d91799248e0218ba480b707440e580b080af07440e6805b1246015c4f34f3983a2072c79bc4710161093e79b8ba503a207341eb83e1008230542ac8bd3008a2e5479d8f39049e114479680889e7307440e581cd1e72023279dc0410ab22f4c0228b9503a207340e5801101123ce621680b09e6f011c5e9855918293cd60e881cd00823cce00780888eef072c0e787769e631b2c34b4f2f8e0a220a796c00f17293cae09587b117cd3ca61ba8712812317642e585f30bea141202ec091054900ae1ee83e1002600aa02dc1d1039a016c02e88fe9d33004474c4f27858a067a62dc41318b53c9629d84aa9e47098c1ab4f1f806e00f424f86209e370c940f64f19807a00dc28f849f07cd2dfe142848d0835141e191851b025a2dfc06645038a0e17142814f178a3e13f278ac095073a06a2787c327051207ec1184f0586461b120dbcf0f055a06dc1d381bd09e23c12787c3ad1d1206f4782c5a1096d3bfe29d84a8848f092412183608483090412383609dfb129c72ece5d07e13bee1c183209d6f3adc6744ef980a211c421c4ef79d6619ec250803a9deb0b4c0f64ef38be61d12778c47708713bbe3be80229ddb13642534ee9892a2fbe2ce847a81170044228824b01150ede00683b7065e07b21dbc037076e2fba772c71d0e46170c2bb87450e013b861da85ad03793b7625c80fe9db70b2c0f44ecf8e421a6a764c59f0dee1d02762cba90e253b0e3bf881f07e13afe1658ebb801a087c0f64eb98a3a141275bc0bb00453ace24e867a9d630e0c72d4e93801a084c7494e9f83ae075474dcd871d2f17a46d54e9383d60dfc0f64e9188260fba5b1c5a916c53a362ab84b681c3003c0704e87864e3a1a744c3ad023a169c0df4e87851e0de41b04c4b8396073c6254e8383a62f7c0eb8c051d03004c0e681cf1d6139fe44984d09cf3080c206803e9ce713647364a6386b205b23edc20903ea298c3ed4e6983a2073c00580369cbf18c431983830b021c7a146c4930cba0a3433d4e5b8c6a18c424c867a9caf045420087ab1065395628e8e518b460f9a726ce190efe38441ff802503ee134c0948e4785ae048a720c557087505a61d385a102d206ea5ccc1d505ba2e6271cc051087538ce35a830e9c5b1adc1874e2b8a421b5a714c4f70965219619a88649c4b3b7c11e4e238b4a0ebc35e87409c3b17ec33e4e1b8316003c07c47f18b4e1fc2709c5570969383e2ba857b09690386047808905220382573c6710c6500a60148ae68a9f00a42a748b1805222c22efc0291dd10f9e01485de86c300a41f3435f86be0f241b04e0d80a60d5a63ac43f08aa10e2638cc5314ed31be0a189e2957f010c3b54abd957a2afc36f8aba98db080c0f64c698b320e847784c6787421cc2632c7a70219318625f8872903b20741f94c5f934604144a0493b9332041c49d4c5d93ea29740a08b049447156c0b74a1f9326288c0a38a1e903b074c40e480383aa200a62dc1d509ba0b8c0194c5785ba38222edc04f0bb513ee27d830698a72c440a08a0a989f1e440534c4b85f6047a622c21904d1310e71881de98833b8c40943e587ca0f7a61ec4bf07e130d671a88818ff63822025c04b110130be0078185020130ae02880b69847064c02381571db2045260ec1d51c96390a60bc4db1021304671881e09813014c2ac843a9803114c0c2816e97fb291c51981091299294636f8a5097f7132c25940838d42020a444c2e111112fe634f872e97e701040034bef801a084c01e4bd9801a2f62441c8830c492f960f1824e97b70b7c41d4bd9842607aa5ebce8703e92f5616b82af05512b5e1018ad69763) (ReplayFast.packedGroup 6 0x1e6a2cac1cb05ce05040e8890d0f6e020c0e081cd07ae174c504859507720c54191831b147229d45188ef314e61234359815d0e521a7c35b8a6b0b221cbc46e8871157a313634787228e53072c0e681410d6605740e8890d091a0d9c2ec81c1063a0c3c55e8a770dfa19fc6398713119e23440d188710e522dfa359c5d90b960f741e786b3187f2efc36b459585ce05040e581cd0b2a0e441c78395145628e45b1815c97fb0f841e7826896c7172c1e7866111b31aec3a248858bba0f8432d86788b2b0b9c0a08a0903a2072c4868083038207341eb85dd0ba60f8446c8277050a28ac539867915b218e432e865b14b229840ae8701091616543908731157a2212585c71314ed23660e082e7028228241b38be70f621edc46c812e95e3060c3ad4ad98bba0f84303867c941700640974a0983961d3c3a68a731de629d246cc2e7039605043db81d1121a006452c870b802a17642ee8ed285cf07341eb85d3039e0b9c50587230e1622de347868d01f91e6e00b828115e11c2e2e983d7039a0b9c50587230cfe072c4d2839303a224043db85dd07c22824191851b0e1619f45038285091a1e6c46c836506c60cec4df89cb15b226e400b86c9187e22dc163877504a601540674ad987ae0f845f248d9839a074448082850a360c8c3a6867f039626942e581c1079e1d8c3b988bb07b23c1434f874511b2025404b89c716c627e246cc639039a097c33089c690b70054214479b839a0b9c50585d307ae1cb638087208e17174c1eb87210e0214e62e583cf0bca2efa173c1cb039a26941c987b706d20b9c50483230a361e6c29c4709832e04aa29cc1cd0396020c2e583cf18d614e43a0815d039607344d285990e96074448081c10e12281c142848d0ec61dec45d870b0d911c260e581cd134a16643a581d1120207042ee83e10cf218e439888d911ba237c77187630d9209dc38589c710e2197424089f88a731d2c0e681d11202020c0e581c10bba1a7c36388af117623543b1827d04ee0a144df89c7140e2b6432d86390e5a0572173c7030f6e020c17386fd0a72318a36ec69113f914e60418c6b039a074448081cb0a72281c30e861f18ba26fc0c08b890032005c4f78609137106060e885dd0ba6073c0c086091d1600da0c0c1d107ae0f840e7803f0072088c0c04539839a074448081cf1de6180c4dc803f002e2e22173c7030b960f3c17386ff0e810b9e0e581cd134a1edc0e786b30d62274409281051771020e2e581cb039a0f3c0e786db01061d0417386b30d62049429c86dd0f6e1c240a08a0113a2042c5dc47098396073c0928a3914d604245dc46dd8396073c09285d307ae1b6c39081d1038207342ee83e11492248458889dd12de2c2c575874b0ae20dd408585110b260c541cc8bc50e0a2f24365867d161a0a14246877a8a731b6c2e583cf0e821a7c3a185d307ae1c840e581c1039e14d429d85390dba1c1c583874b0e12050c3998bfd148e1444409885b09bd1c263a581cb039e04940e881c1039a266c47e89cd13b6041418a83990a22137c5e2885f10b21c2479087730eba032409646dd8396073462642e78106174c1eb86db0e42072c0e682e70dba31360a681470dc626aa36ec6db0b960f3c3a0869f0e8607440e689e10dba1ccc0a188fd091a12044ef865913b11b7636e8706988307440e58907050a292a4f0c1cb039a29340a189e0960f072c0e68c6e8e6707440e58907091a1204525865914851c1e0e581cd039e24f40a1894c8dbb14e429a833f83821cca173c6db0b960f3c04187410d3e1d0c2e983d70e42072c0e686dd068a0cfc1a1870705ce270e504814114e90b9e3db869f03a207040e6874d0646146c36388af116e22ec40281a30ec62c1c3998c410282165c2c98197120227e450082e704ee198c35e89c2988318e40e881cb121a2dfc13b8a730cb628aa583c63903a2072c5838141121a2dfc2408a730cb22982583c63903a207344808b7f0902281c32c89f88e0f174c1eb86db0e42072c0e68abd14161c1c6104abd828215c453b47b7839607340e789550282250a399c74d0646146c62086c68dbb18e40e881cb038207340e78a4912422c444ee896f161e1d2c2b883230a361b1c45b88b903462dfc5868659160e165c24088708107174c1eb86db0e4207440e581cd0bba0f840e7815d0e9239dc72a8a4912422c444ee896f0b3215c4763808304fa0a1414082770f6e2c345428abd15b219f430286070cba2c3c5818b070a360064245809716c1020e0e689dd0ba60f5c36d8721162215c41ba81cb149216641d081cf12de07444908749038217741f08f09078e1d8c46f88bb0e663cb4586867d01062c3c3018b03091614643bd4083839a27742e983d70db61c8458885710dba072c5248599039e25bc0e889210e923a0c0e086a10a362c2c43886c9091612043828b0301062c1c2018c4c9e5b07043b1889b03a22dfc4904f09839629242cc83a1039e25bc0e889210e9217641ee81c1063e0c54191831b150a2bac5878ae31de62c342468f090dae2db434f86b716121ccc585850b11093c26304841b1606226428c88709de717741f086050cf93b1e2e983d70db61c840e581cd02ba39dc72a89dd16220dd452485990742074449087490bba0f8431c8679161a1904142848d157a073c4b781d11242072c52481c107c2)))) (q (q (q (ReplayFast.packedGroup 6 0x17640e0875d0ef6235418a83230e5e26644d4869f061d11862e983d70e46172c1e7836f8dfe1d0a105c253030205340e681cb028e172c1e785870b16268c0ae841b039a094c0c08147029a072c2c489a10b16197c0ae418183a2072c2ee83e10302241c105848d0916292c70e8a3e8417094c383820b13c2146c191836f039607340c0899b0aca074448381c108c205742c585c11e4218545058641147e005c56c8a168c2b094c383820b13c2146c0e081cb039a06044cd856506de11840ae858b10e222640a281d1120e3a0c525876b173a2dfa230c2530e0e082c4f0851b06460dbc0e581cd0302266c0a2856501063a0c2e581c107ae17742e983e1079e187c43888b911a2118433c874514961a7c362867f0e462c1c15d861501d511860e581810cbe290c31c836f04a61c1c10589e10a3607344cd85650382187c2e08f210eba210c19181d1120e17642ee85e31416190451f801508520fd423046419e4204ba30fc253039606042c38589148e290c30ec65f0b960f3c20dc6b90e890b9e2f2874484170dbc0e5818104a6073430f820b05ce161c2c58a470d6205721b7c1cb030207342ee83e10e9e1d24525815d0a7219f2105c1cb030207344cd82530e0e17641ee85150a2214645228a47147e1ac40ae861d18821c3410586d70db22db435b868d145e28cc583836f06360e6c434420b8c3a31040e58a4b0c3e074448383e1079e182450b8017063e033c3cc87670f962264105841b03e218e4320826914491c360e581d1120e07344cd85dd0ba601540318453148118762ee83e10c39187e0e581d1120e17741f0848d0916292c51f861d8c0619f2173c253039607340c0899b0aca0704438876d0b82234474e8f2104a6072c0e68181133605142b28707010617641ee82e70cfe0cfe36c85e50da90b9e0e581d1120e07344cd8e8307ae174c7948a4f0e461a3c517831b06da282c5784181867e174c1eb872d03a20734129814311fa12144ef848d050a072c19f815d0e920b9c2c687070106070458386fd0ac631ac30f861d137a275c631818113c20c8c28d877b10e21c3445c86c8830307440e688fd03022e2400c801713aa18244d747098e62236c0d1841a890b17741f08708867f073412981430bba0f8419f848513bd0cfe1298ac7067e07440e6814311fa271404a81d10396178c32f80b5175d0cfe1298143039a2b1c4e282e703a223f42c687070b960f5c2e983cf0e8a29d434f89e10a360cfc2b189e30e4619fc78286b90d7622bc4ed89cd147a042c78a4ac785ce094c2c681430e0e172c0e683d70ba60f841e786610e8a1a7c53a89e10a360cfc2b189e30e4619fc78286b918361aec45789db0126273451e810b03510cfe129870703a207340a188fd091a163419f4a758b960f3c3a281d1039a050c47e848d050a1d3c2c6870707ba072c0e083d70ba60f840e786b30d62273409289db020a0c545e2851116621b2c3918bc9158e2c1a173c1cd04a6050c0e583a1073a0e640ae89c516c62732129c2e70bba0f841298b0d0e1319e42f1867c87f316646334253839e0b9c4b78253161e146c1918709039a27740e88921039629240e083d707c20a1424683f9033a0db41b8817915c62a94429801717ca2a121fcc1cf12de074449081cb149207341d08199032a0e741cc815d0a0e2aec5758539002a005c7878a84833b067424682850ef60f1c0bd876716020fe40c9812a833b0a140ce407f850a146c191837500fe06760ce81971e5501fe1ba8571091a0a1428d83230ef6065403f42538e120b9c0e7896f039a27740e889210396292404185d907ba07041eb85d316be094c18f831506362a145758ae31de61acc586815d091a166453a87230daa2194629869f160615c428c8c6894eb073c4b781cd13ba072c52481c10cfe1a443478b0918a615ac28a8ec48e130b9c0e581cd0bba0f843a78749161a0574242c6530cf1094e1738c3f16be12140e7896f039a27740e889210396292404185d907ba07041eb85d307c20f1c5298be70ece2c0458583eb0f962c0c3848a85002e1dbc5848a750e461b6462986030ae20aec1068b0d03b2123430f80cf154a0154129470985ce30fc5af848503a224840418ef30e1212345864c3f839629240e683a1073205743598aea96bf073417389dd039629241eb85d306da0dd45718c4d18a51c260e7896f039a27740e88921039629242ec81c1078e294c58083eb16162c0c4328a75161215ac28a87090ef52c2e5808519141529d633f868d18a615c4389448583a224841408285150a3bcc58642e7810607440e581c1039a1edc173814106ce243424285b10b7616d428a85110a32146c5348a6b14b229d444286b102ba237c504876305020a1450e8ad914e528262ec81cb063e0c6c50e8a310d22219246fc5d907ba072c46f88d30e5e1a7c36a867f0d1a2c2a358c5d90b960f741e786b1187d22160e581cd071e0e5451c85958d660572242c1cb05ce05040e8890d06ce1edc0e081cd0b2a287400b8281063e28240ae888514e61d3c246879b071e28e43598a7510a60c7c1408017039607341eb83e100aa018450f812f04a61ecc0ec87e909091e6e18f879a910b07440e5890d038217741f086790cb2221453080b5145612043ce839116be3a1a504c7b7063e07440e58141121a0d9c0e08749072a) (ReplayFast.packedGroup 6 0x1d8c52983c70346234c74e8b0b02f21e6c05f80bd0ef62af42b78c5d0c4e281c45740bd8cfa01fc0a081cb143a29640e8890d06ce00cc30985dd07c216bc065866b115e181c33d80bd0f961c5404186590cb61e7453040bd83a2072c33e807f0282243401981cd0c5202f450f40cb8126072c33e807f0282172c2ee863908be2984202847a817f070403f836714a605e43b188d30ea6068c3ba81d1039619f40a0890d0066184c2e581cd079e02fc06585af00c2018c50f8c5d0c5a18ac3e588af0e2a198436d80830c721d0a0bcc1d1039619f403f8141121a0d9c0198613039a121c2468c5d115e18ac50f80611c4902fe3a9877b0eea05ec065407f839e25bc1b687990a361d3405f817903a224840e58a490cfa070403f8b0d050a12340ce8199032a0e741cc850715761cb400a801700322a1458186011e1d01fe0e58a490cfa172c0e685dd07c20f3c03f83a1073a057455d865b05ce19ea03fc1cf12de0db43cc851b017e01fc0bc81d1124200cc0e084068b7715c438b44078e9a184c20386c9162222ec314876304fa2a921b6c0bf00fe05e40e88921039e25bc33e80330c2617641ee81c1187e0db45b286d9140e2c343aa8603150a00fc00b8b8286db19f461f80bf00fe05e40e88921039e25bc0e58a490066184c0e081cd14e2270c0ae874906da2c34142819d0ec616d428a88d316121c5c3468b1086db072c0e6867d006629c44e189cd02b902fe03f817903a224840e7896f0396292433e80330c2607040e683c3062a0c8c18d872d0f322b8c359815d0b3202fc34786910f962c242b885150e2e1dc4468806100c621c45528c5d091a18ac58640bf839e25bc1918799062a1cb42ec8e3280ff073c4b785d90cfe01fc18a83230e5a38cc3cc407f83a2248403f8aa504fa05e40e7896f0cfa070405f85bb0b6a146c05e87990d3a30fc1e340bf83a2248403f8aa500c209f40e7896f0bb217743a38b03017e16dc4298015002e3b4c54240bf83a224840e7896f00fe2a943a38b0300c209f433f81790396292433e85d9038202f433487c50d3a005c3d88a85025621940ca87990e9a0f1a03fc67f02f2074449081cf12de072c524867d006617641ee883f0f961d2c2b8807f07820a041428a85161a1d543158799160a146c2438063017e21ac3e281970f6204aa03fc83f0f9615c40e889210066184c03f8b0d0c562c14243806306da07444908033107e1f2c03f8b0d0c562c140bc87c7030501fe2b8874b02f2074449081cf12de072c524867d0066184c2ec81c1039a01fc2468799187e1f6444c889b03461d9c3b189db062a2a1439688650d662c0c0ae85190b32205241fc17903a2248401986290c5a2c3458280630ade20fc3e380be907f0744490848d0066184c1b6c83f088d05e633e8033077e0dc40bc836d06ea2a945888629161a28cc0e88921091a00cc30980cf0ece22643374a33954a2b8c0e88921039e25bc1ee83e1002a005c00c8a851606078c76a4a2f8e2e121c5d44a07850a12340d249e3839a074448089dd0cfa00cc13e8285137e18a445749c38b960f3c3a0c7430bd61d024c8c6271ca921b6246886d0fb120f624380630eda20f422348138cfa26440198a710cfe184c0e581cd039e204c0ae88b7039607344cd83a10b1a074447e87070bb20f740e78b071caa158c38788c7119e23540d1872f0e621a7c31c86d70fb2277c3028603138626ba4c8c03314e219fc33e86130bb20f740e881cb039a073c0a3814d11f224e4409815d0dd2162c1ca892b13560da438888c7119e23540d1872f0e621a7c31c86d70fb2269c302860313862642495c1cf039a22da457c1cb039a281c0a08a728ce3072c0e6867d0b960f3c3a0815d0bb20f7436b87b7006607440e786710c0a180c01f89e3115e005c00e892a93c7072c0e689b9028228724e6c86f1399276e00b831f019e05e43b149cd8bb20f7436b81d11242073c4b780330ce218143018a85138700fc00b88af97122e1c3938b8090df17741f086cb10d317ac33d48138b960f3c35787408f3319f43cc8b0e8f9719f40e581cd18e11e660e581cd13851cb633e81cb039a2bac519814313991c4e40b868a8e1b072c0e781208e13013421d46c58e021aee2e583cf0be617bc3a2467d839607340b88bd28cf311dc21e4661850a19aa30fc285091a21ba048c2ad096e0bec04844858e4e1ab2230c04d08a210ea190c2ab064212d2019c1cb039a05c40198bd284a7088c0f5420b8c1e3cba0c0c4d717b5020e04186e30dc229e2041ca51149100ce0e881cb039a020c1298181029a051c47c8485134e0a14246820b006618e4230815d072a1c22230c03304a606040a6814708c118565be881288c307340e881cb11f2178c330865f132a02d44d08099175d00ce0e581cd04a606040a68147039e24e42e583cf00661d1435c85e50d7604944d1899902122f02019c4610cfe082c0e68253030205340e881cb028e23e424289a7091a0a143a781cf1272020c74181c107ae174c0ae8701072a1c844d5856306d21c4c63188d111a617a42f388710ec62ffc62885110a320c7c18a803288c3082c0e68253030205340e881cb028e23e424289a7091a0a143a781cf1272020c2ec83dd07ae174c391846113561bfc0ae856306d20e5430a8c630a36179436a89a88c2b072c0e781cd1272)) (q (ReplayFast.packedGroup 6 0x51c0e58143149a17641ee833e812312342458a4b0c0628fa046c07f0cfa0244409808d07ba17642f286d881832e140664091839607344f0814d1351023603f85d907ba204c36a407f8cfa17641ee81d1039a01fc4ee8901011a0a0414289b9115e02443cc87550c0a21bc36b4091806601fc046867d039a27740e88901050a22bc0488281137209dc4e383c1039626940e7894307ba0f3c28d80c1025a040c082810713a228040fd86bf0619030603f808d13c61f2c0e681d1120209f44df80330cfa277414288af0c5627d42b683bf0c261ebc1f581410e2902f60c9819b154604b2048c1cd03a2240414089b904ee271c13e89bf039e250c1ee85dd07c2005400c80c5018227bc3038233046219ec1258265171502360e581cd00fe26940e7894303a224044ee867d017a02440498193012a025c4e389f9033205e41de83631396032c3cc851b025600cc0e6807f017a27740bc867d06ca26fc31488af011a184c3d981a30cdd05e60e581cd0cfa01fc05e8091012626940e88901012a271c04b89f9033205743a481830336064c4ee8393039e250c2ec83dd038205ec0ce879902f21dcc5f388d50f621cbc096869f0a2a1b5434689fc833b146c1918bf483330f841e7866304d905ee0c181cd00fe072c4d281d11202024404a89c70cfa066c04980bd13ba0e4c0e789430b9607041f08017003226e44f7817b0f321d34191877311aa066460d815c833307341f083cf0e5e1cc4351863913a207ec1374183839a01fc0e589a50cfa27740a48e83030502460e6807f13ba19f40e589a502923a0c04881838db6270c0ae86e701d502460e781cd00fe250c0e889010122005c4dc80190e1627ba0bdc1cf039a176445b8864812302f404681cd00fe27740e589a50726074448080330bb20f740e080cd0ece05ec04887990daa05e418e8a7113962d9c1b183c6812307340e8807f120202340e589a5039e250c2ec85cb07ba0f3c2838103020a041c4e88a0106120c34048850082f707340e8807f12020234066879511aa1d9c4ee81cb134a0e4c0e789430cfa1a7c0bd87990a0e0414083819713a2280439786bd02b905ee05e81cd00fe27740e589a5072607040bc817b078e0d8c4e586af019505ee0e6867d03961d24357815c82f3073c0e6807f12860c5418d89d113961acc06540bd811a073403f89dd0cfa072c4d281490726074448087cb017a16bc2b6814102f205740bd8199019a1e540c188d517f106660e781cd128607444808e8300321d6a0c1c141039a01fc4ee87cb06d21d2c0e589a50726073c4a180330c2617641ee81c10f2e1d9c1f583c70e220c8c33f86d50f3105ee0e581cd00fe26940e8890107c20f3c0498095138e09b403f81cd039626940e88901012e27e404a89c70cfa05e40ae8141011a277401986130c7219741fc8b8f115d05e60e681cb00fe26940e889010b960f3c0bc89f902f602544e3866317fa1b143a1417b80fe07340bc89f90f9602f42b489fd039619f42b68c5d0b5e27741b4874b011a26941c981cf1286074448081c1126a2744359879906461d4c1e387750f9e03340d480150032041c4f78a010806203a0bcc1cd00fe1f2c05e856913fa072c33e856d18ba16bc4ee83690e9602344d28393039e250c0e889010382025c49a89d10d661e6419187530eea21140668015003227bc40783f508c502f63e580bd02831b6c2e583cf0396073433e87cb00fe2774370874102b902f60e6807f13ba0da43a5808d039626941c981cf128619f401986130bb20f740e08715118e234446988d50ec60c54191831b13a21e644e586b302ba166439788710d3e145436e86d4811b073403f89dd039626941c981cf12860744480867d0066184c0e083e10b7a16dc243848d0902317445789f90c56189c3e589c1011a1c544698763063e0c8c4dc87990c0a1952046c67d0b96072c0e683cf0db61b84041c15d0cb21d0a03fc67d0066184c0e5807f0f6e05040418179017a0ee41a188850f32146c04687cb157a0aec46687b1025e19f403f81410396074448687b7010605e405e83b90066184c1a1808d157a1f2c15d88d11616296446781a3072228ac1c78a39002a005c50e8f0f0c0e1f64457408d8cfa01fc0a08083039607340e8890d06ce00cc309808d115e12340bd8a1f0c5a2974031856f030622644208446830707440e5890d091a19ba0bdc48d00c208f476f88910cdd02360e581d1121a0734313862914ba02340318b9482f307440e5867d00fe05044868033039a1d3c3a588af14ee189c3148a5d011a018c5ae408383a2072c33e807f0282243401985cb039a0f3c13e8277050a287c51588af0c52020c32d836e810707440e5867d00fe05044868285115e00cc0e6827d143e18ac52e8629157a1f2c1b3861301060aec468869d030502f60e5867d00fe05041b387b7038207341eb85d3017a16c42da85110a2a146c28c8a6b14d21e6452c86b1141205743b188df0db639dc346871e817b072c33e807f02821edc0198613039a02f418a8323063628e43cc8a310d66057406587cb157a1bf473b82bb11a2231c46a81790b2229ac35b86710e5222ba0bcc1d1039619f403f8141121a0704438848d0e5e22bc34f867081970f5c2e9868f017f1c0438f40bd83a2072c33e807f028224341b387b70066184c0e081cd0ea6) (ReplayFast.packedGroup 6 0x170446a8f210e5e04b434f86a30d42040c4cc89a30a020c243808320806302343a6807f0cfa00cc0e881cb03820734383851b064600c453880830286159448389c302ba162c065807f0396073433e8033006229c40418143138605742c581d1120e159404687070a361d3430981c1107a01fc33e8083028a3a0c3ad40838cfa01fc3838e8303a2072c0e688fd1336052c0418019012215843ad409180fe19f40e581cd1336074447e8707006600c453889c302ba0e842c6867f011a0c8c28d874d0382024405e88b9117621c43b18487091a275c4ef862b0c4e270205ec3230a361b22048c1cd03a223f433e807f0e0e020c00c89d5002e26bc0e5899b006600c453889c302ba0e842c6808d0a361d3430981c1050a09f413b80c913be26f44e2875d10e2181c314880511a22c1c3af80c48107072c0e6867d006600c453889c302ba01fc4cd858d03a223f433f808d0e0e0c8c28d874d0c260704041809113be02f41df827d137a18ac31489d7145e2c1a05ec1cd03821c1c0e888fd0396266c2c6809113be0e8405e8487017e26444eb4091850a123405e40838cfa00cc0188a7100fe14d4299808118b100c60e881cd00fe19f4048814311fa1c1c0188017019e26ba018c0330cfa01fc0488143039a074447e808313be1234142814b011a1c1c191851b0c263a0c0e580310126064c04a8097025a27144ec87b30332068c0ae866b0c7603aa067c1cd03a223f400c80cf0c022752018c1d1039a23f424682850061033e0e881cd11fa17642ee8015003210ac4ea40c580fe19f40a5808d0e0e0c8c74183dd07c200541188f0f0ed607c439687fd020a0a8c172408383a2073403f867d0122050c47e858d011a1c1c191851b0e9a00cc2e581cb03820f3c0bd8083135e03142e08871047e3c844688179137a09f406789d70c4e050458389c10db61b7c3bd815d073a1d0c32d89c482f305ec0e881cd11fa1c1c191851b0c260f741f08629160e1d7c4e481e3025e005400c82330c0e2752067c1d1039a23f42ec85dd04fa0194067801500322754303842a828305ec30981cd0c56189c4e08715160d031603f867d0122050c0e68083135e074447e808d0e0e0c8c3a680330396121c240848b13ae27644ea862b0c0e26f4062827d02ba0e840bc80be810700cc33e807f028605ec0e881cd11fa163404687070646146c3a685cb039607041e78141090e12044eb89d90c4e2c1c0c186db0dbe020a0c1c143039a074447e81c10e0e16340bd8141090e275c3138b070c56270400b82810c2602fc38a8195119a1ec4096417b839a158c2b08b070c4e275a0a0c017050202f605e85c1047e033205fc1d1039a23f430981c10b6e121c4eb862b0c4e2704583876311a61c52048c08d0cfa01fc38383230a3600cc0e881cb039a241c4cd85650122285c00b8141017e121c2468a41149618ac50f837100c219a20a0c1cb0122285c0e88907011a01fc33e80330b960f3c0a08487091a1ccc5208a4b0e86189c37f41418e0e072c0e88907002e07344cd85650646146c3a686130b9607041e78641113617042c48a430fb2292c062865905cd02460e581d1120e19f401981cd0bba0f840488c4104fa09dc50f8a250c56290424380bf0bfa196c33d409180fe072c0e6899b0aca0744483808d0cfa1c1c191851b0e9a00cc30981c1012205742c580cb147e05040bc80bf090e12342408a411496290c3158627051a287c5838a2506e21c541cf8b2e817f19f403f81cb039a05740bc858b1336159404687070a361d34019861303820f5c2e9887111a20aec05f8b0682f30f5c2e986db0e3e39520a0c1cb03a2241c0e086070281032e00c848b0c29024603f81cb039a266c2b281d1120e023433e87070646146c3a680330c26070404880cb0bfa05064368a4a8197072c0e889070bb207042ee83e10196292c33d80c50c721ccc32d8a430eba170451288431e42190404c8465141600541fa8429147d032e30985cb07ba07041f083cf091a187c2e086390c821d1400a85f3046102460e5867d00fe1c1c04680330c26172c1e785b30b12161c5218a4701220314525841b0396074448383230a3617642ee863908de198444c889b1616190442d8a3e818b17741f086590cf502460e585b30c26024433785fd149502460e581d1120e1c1c19188991616180451f408d80fe19f401986130bb20f740e881cb038207340e7808d028615940a38907129a293406280cb10ca1b643aa8a3f0122292c28c874f0fb222645858871062a162c2ca872c8197031403f867d011a050c0e58147149a15940198613039a17741f0867f14e2270c495815d160e162c72a83750e2e231c46a80cb0776310439886050c7219ea065c67f011a19f403f81470286072c526892b160e0dd42b280330c261c5c46781a3118e23540e68a711386057472a858b018a074448385d907ba032c1dc872f0d3e1b5c30280910cde292a065c67f011a19f403f81470286072c526892b160e0dd42b280330c261c5c46988d1039a29c44e1815d0e9203140e0876301960e6c39640cb8e92072c0e7894d03a2241c2ec83dd03820f841e78b0b0ec628fc1cf8609144a1b5c0fd85eb04d1031603f867d011a050c0e58147149a073c4a681d1120e00cc0e68a17002e031453889c31256057472a8e691711031633e807f011a))) (q (q (ReplayFast.packedGroup 6 0x1f043d38e4f13ca0534255419589b627944c682e31e4a1ab40ca8193032e07dc398827511b61fcc12f47c79092213c70887ff03ee2b5c56f47c585a62b4a3dbc9e5131a026c00147b3845e1b0c44e47b18f4e04523d7ce350fda12123cec6cb0d311e6e63681f68f3317b46e4477183ae392c3b847978df21e561d487448eeb1604229477185ba08bc56b81f68ebf1a6c34a8755866238aa314c1d50c511d1e38187408e872ce434c4741855e1a6a399c43f1df11cb616e88bc8e53035c1b0405d85ba0172263c18b06c112be1f3854f098e12ba392c55d08c11c5e0e980ea8e2b157421d43e58c220f92388c7e303ed1c2e22280431cc9119625f8db088c7118c2a8854908c91c1e48f843a8dfb011c3ad46f78f7a055a231c43d08c610ea374c3f304ca12a2373c2dd1c851b763068d908d8b0d146e146bd829612aa35bc2e109091ace30e82a48d63042c0ab427f84fe1402351c78d0fad19860c986608d431154556469d897e3bb2348c4451ccd1a3e02280028d1b18346e9467d8086000a338cf2111a519be022876a8cd7363c11d8cc08cd31e44052466389ba0b8472b43e388ba09741f1466189ba045232ec7e31c15196e30680ea8c83157421e463b841218ae5cd81de8b6f104c2db4629808e03aa313c0b90075188e1018b328c3f130c257461d926e1fda30bce8f13c9185643187ae843f087c76d45c184062c6218ac5c1021e045479083148c130abc0ef4315862a04ba302c833109e0da2301c2df07a117f626c8e6b0a0116f62098c9a857712fc15a82ba8b6f2da474845b5909208a476b8149022916ce170892e8b630d14307819c8a0f104c25f85068b5f104c1fe4595882632a22c4c60d1b8d0d0e20983428adf1fac37f456d9b7618346de456589b2100202bc4d900ae3bb229ec455068514d61d881ba8a3710f421c8531087e3982288cee51555141e1f888e30a0313641ff4487887e2072232c04d04fa0f9c233843888c711b413e445f801e148c28f80fb00e200e209dc32f0a4604ea043c1cd03a2021a227c4390b3a157a225c20303bd111e77684131cb90c761ae82ac85cf1c1437842bb85ce0aec18e42599c8a129a0c6c25907e5023e0c6808e885320cc1ff441b8b721bea203c3a306c109f6225827c880b11b4276891c880710f456e8e508783209c1f843bf839e073407c43bd83be22043ea4391887e0e421ddc2fb05510ee667983b78c2233e21d0c33905550e7e2b9857b08750e662a68504872b139c26284b2872314c43844371801e03fa1b7c77d10520ffa1b6cb7708c211542988e6c86d310041b3c455123e10f21a1cb6907e10cfe2ab8e41064718fc21e4321856a315a146c2e7051a0c761f988271046392440d8af303c10a3630d861703c20a3434542e783a638d43e1881d10363924345862303c10b9657c87c28577186c30b81e115c20a3640d87d4850b10fc1f9427d889e0f9a13bc55f006109be02685571c8211842278aa684cb14c411fc43f087508f625f84a71092211c70c8e2707e631d4200422f83ae30d2116c04d1e6507ee0eb888883c7072430f41a983ae3c320cec1d31c5d00be0e3802e8337075c57d419984260eda0c1c3271e3505fe3a5817e82f712343304179845e0f6c116415d80a23cda025c00f0095022e026808a828f15c415d4033875200ca0a2c3ad1719050e2938b6c8283014479c40cf8a4238b2065c3a91d91032625f8ab509ae2312062c45d04ba20ea05fc13114be1fc408f40bd89ba0ffa048c8350fbd02362bb871e81070a1c133407f852e17f432a40118022092c0f540338dee167c3a140318396073433e808302ba01fc018814d028e023401985891342161c30e89a2811b1b6c4e140338cfa01fc0188147029a072c0e68033010605741c7899907222d8c4ca40338396073433e808d00fe00c40a381cf029a24e4191851b03a223e43a680330c26070405e80bf143e0d9404885630ac226ac4cf8627140e269a048c8d30c26072c0e081cd0b821c5404889aa817f07340e881cb11f2070405f85c1090e12344cf862b134d02fe0e581cd018902f6046867d00fe00c40a381cb039e07340a689390646074447c874d0066070405f8a1f017a03162b18561135618b44cf40bd8cfa07340e5807f006205340e0808d0e9a051c0e888f9039e24e419180bf143e146c0198613017a26ac314886d134d02fe1b2827d0ec502f6046867d00fe00c40a381cb039e07340a689390646146c0e888f90e9a00cc30981c106d21c543b188d1050a09f443889a7143e121c315899e8107023433e807f0062051c0e581cf039a053449c83230a36074447c874d0066184c0e086e90b160e5404189ab0ac60da438a88d111a621c43b18487091a09f44cf89a70c56287a041c031072a01fc046867d028e072c0e781cd029a24e419181d111f21d3401986130382020c2b0899f0c4e18b44d38a1f06ca281a041c0330cfa01fc0188147029a02441ca858b0dd202340e581cf039a24e428d814f0e9a0704041899d0eba235443087310e5e1a7c35089a3017a128c29e40bd8396073474185d90b9613f420189a10c8a03aa048c1cd03a2072c47c8487091a267c31389a6810700c41ca807f0b161ba4392808d0cfa051c0e581cf039a053449c83230a36074447c874d0bb2172c1ee81c107ae0f3c00c848b0eba) (ReplayFast.packedGroup 6 0x26c1598649016e115423b8057056e12ec097402f805e23321a3c5f11b0500be01785ed0563178c6dc402f85ba0f64002814903e2075401782090c3a07dc1de87e30fc2384473e82b30f5239643fd8879121a0a9425e87d50c2208a412dc4db0e6108a608a84ab072616343e5402f805e136c398872a834f17c46eb402f829224bc15b800505ba075401784bd0976188c0498229034e096c44583bd06ca081c097425b85660ac409741a7800a1e9c76b87a91c6a212430884ab0d5614c4289872a825f044c08a812f07261eb451e8809034e0d1c2c68611102108a616e8229054a096c3fa82070562310a311c2dd03aa188c3248e430fc61f8470887a91cb21fec43c81150956382430883930b1a0acc3e54649801631fa311c00505ba1f041148e3d0c221834298825d19f233c421e8ceb19de33d42f28858856f002c64f425b85ba0a9471e87f704b63b5c0898115025e163415b81a687b305244ce84d905ba0754311820d12de097e31c86050f5639f43ff80030226045445b8e0b03ee3824152831f073a026c13a836304be0f645f087728c47052426c82dd03aa21d432486390ea61fa4419860507fe0104029840d1732230c3118c8a8fd30b740ea87ab1cfa1ffc0018113022a22dc70581f71c120c7c1ce809b04ea0acc12f83d9174e1dca3a9c64909b2014423b843d087214c421f8872841b136416e814912de18143d58e7d0ffe24d40898115116e382c0fb8e09054a0c7c0c8839d04ea0ce41b18be11a5a1d4c78887e90a6208342fec4130bf925be0298d2c926b39f449a464989b20b740a4864900a218143d58e7d022a382c0c88255016e11544d0805690eb104c10483d08c93192443a80531a8d21d626c82dd03aa18143d58e7d00060454705809b19e5192626c82dd018a19240298cde8c9313640ea86050c9225bc25c88748c93136416e8e7d12de382c25c864900ad2016029880487c707541f1445f8a3a117a0f1c74f03c506661ed8198843f004c10f471580a61c52320c0530c8126960298d32919b35942f38d688c3b082416e83bd056a0abc0a48103053a128c69f8db91b7e1cac2f284db0a060c2c30e8a81097223324d1c5e51b8121ce2558873109e268625c896e933b001c02981490c2b266469f41d783ae1d943d38003109e0b740a481a91186129c08a84bd097616342a08615025d26662f38d4292df0b743d587ff0d7b044c35e8e08805f243477e88730f561ffc24181131c120c6c017461d83ae21cc43a843f0e2a226a0a6c04719dd05260a4861d12de05344cac5f31bad26467488c9a847f010411f496f829205340a58d8c854307bc15081ea90cb0a3c1c38250907f0de41ab414f8e321be20a4c1490bea053a2dac065004505262da814912de20fc0cb8864907f17b42388865008a36546c88cc1107e18345bb8d8e90cb21946ca496f9b1205262da814d0292375a49bc0511ce124d667086e71ad91ace3068cf08b6b17c40a74197808e338a0a7cdb9029b17a42f28197029618746ca414b89b20b740a685b5029e052c359414d85ba13640eb87650352053402e46bd855e04a407f41978bd2065a323c5e3193d065e2f381968293136c0eb86bd10ca1ff45778149029e3b5c42484aa832f17942f18dc11b120b8426d81d70d7a191c0cb492f856a12fc190872d0ffe0104486414993ca0524432492b809a030a3e3c0130f8d1cb60eb872c92430104738490d909e209c37449078446067a480c7190c6923f626b8d7091bf04a409248db9cfa2b5214fc2df03ae38fc11788791c220a7a12cc4d704b11c1e21f870691a70f341ab444b855e112a466c5ff0d3105363d3814d0229231e2f988c48c3b136417088650b6a053c0a5861d15dd16d626c85b5095523162f48dd6917b31d41f948bb8bd236e23e2c72b1aca136c3e248b98e561f1c6b247ef85261952323c7e3115636f43238e0a8e573704364c5e51b71096612c84a71092213c70887ff053e2b7a355c2e10ffa22ac5778e090d5a1aac1b182b10e561b243f783468c8b1914356479b85ba28a214fc2af053e1e6a12cc4d704b238da45bc1c3038e0432457c7490e961bba3dbc7ab1cfa1eda44ec4d7094d1d1e29884608d971b2c34a42e78c1e0b9a378c7fb0bae0a8c3a386f09137370c3088dbc912b1c6431746bd8d7a1daa376c7270dd918267188608912310fc31a48898b4a1cfa442c2031769220638c8a710df6396c437c3cd0b71149e34b8ebb0a4d0a86157820305411af626d86bc90db0c9c183486b876a1d1235ec7a91cb21af2323c6470d591d0625c874090cb136c17081d70eca06a43d387fb022a053457747e58c221f92430c2e109b6225242dc5e71b191ebe30887ae90b311b43cbc7190f2e29c2321c6431c85214e20c840a908b1c6434d484385be390a420c043197120fe26d81d7153e178472c84ab029e1daa293c5270dad1f1e26d84a705ba1f1a41ec21503d520ee6cb86111b2120563088ca49027373c3088dc880bb075c02e480b868a3782402c46708da0f9c226854b0875138642c84e08783066c1e0435b8dc62b8213bc3cf0ba60f5c1ad82768fe7184468b47f1973607723f5c7450df11f662f38daa8fab179c6e946bd8d7a27923e7c04703261ec43b247cb8a82202c1a347318be2179c6eb46f7808e064c37b8764832f136c17081d71c6a)) (q (ReplayFast.packedGroup 6 0x24e20d0c1c7038a056c60584d7128203d44c0418f82222edc09880cf038e07140e4803911d223cc292857f09a105ae0888bb701ee0bfc17b82ed185a07040c480ff01f2059c2bf816b06c2063c06d829510fe00f438f8525061e0f9c0d786e082d70f540b54189822204c45db416b8bbe0aaa07bc111176e033c09880f7055e03fc07c857f02d6048428e84d082d704445db8c2d180604c407b82af01f20ad45ee818303820eb40b58037043606220b5c0f9038205ac0c4ceeb06c105ae148829503d1059e70d872881ef04445db82d71806033c6098131028a2fa470487fd1cb2129c25484d301ee30c40b2c4d702bf302c0adc5e7183103de09082d7180638243fb8e11038e07140e4815b01f203ec47480f701562e8c72185eb1849056e29882d7180638243fa88170ff607540ad815f0b9206145d18b9300861d920afc531185a2f4429d8c370dfe1c0c570415b82b60dec75a41558bea302a0a8c291006d05162f48c188223033c60982d7018601040888c0b028a230445b414583aa17d45f44111979a3b5c424869d185a04445ee81d30ea1044600582d302a103a626d80d98be230c2067c1c703860b5c06c8c0301d205140678bb7001605545ee82b5185a132c04081010966134c08887a50f76001c29881c5038601040b0815317a1055616b80e9019e2edc005815183da080c1098be9116e1e9c3f081f6819f051407480d91806002c09880ff01f213242658c2d056a2f747388053019e0eb40a8818f011201c403b81bd006e087c10d8ac082a3002c77540cf81f203fc0e381c9038623ac0908071019e1f1c1c48682828b0b5c06c8c0301d2071c0e18e090ffa1efc0aa8c37028a002c0e381c5038604c407c894b018601040ac8bd1068a05420aac2d701b2300c07481c7038605ac5db81311296047474640e9855e036460181c7038a070c16b801501d205540af80f5127205ac5db87e9023a05940b38af7127a250c61b8efb0dc625120afc2d701b2300c074815500162d2c07d8c370702002c07d8b4b030a06240e381c3000e057c0ac8801129a255404086e30e3e25620b5c1c703861e8a0aac2af038e070c09881458f462eda074c2af01b2300c0e281c305ae2f4407480ef096a14c40a2880902a505163dd87f91c1103a606c8c0317a20abc0e381c503860b5c07489391012051470487fd0f7e04de0a98531096d03a607a8381096a2f1c0748145096503a60e381c9038600543dc40d985ae05ac5e880d9057e0b0c074813702aa03d45e384b482ab071c0e281c10392070c49c88e9075a06dc06a8360826f20240e381c5038603bc09884b3096a2edc269853102223b640a940e9858a2f740e98bd1038e07140e18089174606dc074893901de04c42598bb709a61f3a074c1c70392070c00a80e70f7103660b58bd100160b5c155833901b212cc25a810101fe134c298837b178e04c40448bb718462e8a06cc16b03420aac1d18bd1001607140e081c903860b5c2658c2d01b212dc26980cf0d060df40748b570f8e238447c813702620d845db80d50f9e2e8a074c1c70392070c00a815501d21ee647580710fd1055600581c5038207240e180f911f204dc39440d985560ce45e888090016071c0e281c30a6205543dc8ed70d022e8c42c80d901f204c45418bb681b313140e381c10392070c1bd80e906ba23ac06c854e90b32f440e181c505560ce43408ba300162d5c07c88e102621bdc5db468180162bfa0d0c2ab001605140db84b7096602240b48b57026203e20b5c00b0d020aac5fb887f02d6020425b84b514fa30b4067871f03421a0e0e281c30dc203a44cb89ab0d0626a2370c1c703863b344a54681838e070c16182c9054e30b4408855b011a30dc42c86e101ea039c259895312b2033c34089568dc3071c0e281c31272266c4d580ef0dc212cc71189ac90b3002c4e94811854e12dc25a80f502e205cc0278e88901301140238b9301122e8a3e2c3290f8905ae005816a8fd3030c5b8408f809a021c1f3827d011d1f2e02780f9070a1f1a203c325080d0bbe17782bf05511e7600581311e3d0d9626584b509661e742cd83650a091e8e70487a302191f1e07c80ff0afe063a301c4d70c051f162918afc8f5b08245eb81de8ae7036c112841d007d0e7e1cf8572865f0bac19782a88f530ab470f82aa865f0bb4197811e8ee70eb41564753894219ea396c585031d1b4617d82008d5704c409046438532037a311c2a90c3b1da4155458d8d361a5429583310dad0c8e191843a8ae7147420143d98ae614742cd83e687270d14378436591521a621b1c6d10a5a048c09083ad060d0c6e25f8efc86330d146cb42b789a6391a12fc2d714bd096e0ea80430c8508a612e8dae841b12fc48641d788e235920d4c4710c8100be017820d045213640ea876b04fe1cb402e8b990352178420983190dd6075a114c4d90082181473e87ff00261e6a106c149041a17b469f80531ce200ba106c02f041a08a425f87c70e5508a60ec82dd1b7e004c45c84b90f890836017893705ba05240ea87d5025e390c12e87e30fc2384471e87a91cb21fec43c8e090c220d8c12d8229097a129a097c5e719dd00be097802f09b20f6400282dd03aa097c106412f85ba00bc26c887502920f6400281d50c0a1eac73e87ff0006044c08a8e0b1c120a9418d819104aa) (ReplayFast.packedGroup 6 0x47c16b812109a61ca41f083cf0eb6312c13385d90b96001c21d843d08aa1d8423784fd096a12e474080c30056203c2f1837d16f602541fd8bf0812b07440e5877707a2244453f8a19012a2eaa3bbc20917c51d861de81cb087a073c090875b0b961774204847a8eb70ef401881d1039607341eb83e1079e014405780b108ee09a4625816f1e450ef60e881cb07c20f3c27d8c4b077a13ec3e187770aae15641e783d706ba0ab416b8c0d0f9e1f2c3ad87dd0ec22daa3eece8110ea2e823adc7c309f61f3c3e587770aae15641e783d706ba0ab416b8c0d00021d6c0e881cb039e0c9421483e90fc6382c0fb80a101322dcc00e88ea8eb71f3c3e584fb0f861ddc2ab8559079e0f5c1ae82ad05ae3034000875b00122e540e881cf031239e421447cf89f6312c5f547cb8396073c79d47c3839e072c79d80010a621ebc60a47bf9c9e14e23dcce19086113ee27d8c0484ef15642ae82768f5f1dcc25547a3887e0f02388c3d7079e155c01883570f461c42386c1d1039e00e21dec05101620ef405744fb89f61ebc0e581cf023e1c3425682d70002073407e82af0f6f0c9445a47af853a0f5c1e7803106ae072c0e687a580a605ba3d1c3d7079e38323cfc0a71d5607d23c9c20912f513ee14e87930bea13ea3c9c5d90b96072c0e7870d023e1afc27e47738006213a3b5c3250ff909de13b81cb039a0f5c1e783590ecb014c0b642778b9609da3b0c00b0eb707440e780370072080c20683d08853000c21447298396073c39447598396073c3ac8967129e042c4ba47598eb22bb40838a348eb304240828a568ea3013c0b7472985fe047a391c01d003623b238ec3fd000620ca388c1cb039a0f5c1e78a2314c5068619287d6831306840c4470b83422afa37ec1a10f6d1a3e0d0868e8def06843d7466f834219ba172c1a105c91a460d086908dc7068443e46e18342305a363c1a10f9d196e0d0865a8d770684385468383421bf233ec1a11c4119460d08bb28c87068457d427f834209fa105c1a10415188e0d0888281d7068407546218342394a258c1a109610f960d083e4822f068408b461d83421d422f0c1a10eb1177e0d087608b7306843b2454183421f0a29cc1a11c6914a60d087dc8a0b068470b44c783421782218c1a110f1000e0d0800287d306844124085834202121d6c45d08010c960d0876a83cf068437b408388260f0203cc5cb039607341eb83e1079e01e4128824d0c5a020c216842f006205bc003835d06ae079c15486f90cbe2362041c3e107ae01e41268013075a177403c83e107ae094431685d90b960f3c00388bf08620144018835d0df214e421586bb01060df42f685f10e89020e1e78083175e07440e58324878306843ad43ad80f20eb21dec47704d10eb61f083d7049a0eb400682d3077d0eb61f083d7049a3a0400681d1039e0efc16a80368713068473243818bb207342e981cf077e03ec16984d086fb2dec2098c48864b289c192891901422422192c1d103961e4a174c2e90d8d0af6147823083fb0ea41ae41d5857a0aa20e9c5f51ac906860fe81d503a6356c74f82c5034107f61928e9f058a004c0f681fd05510c960e9830f8bd235a2181c2ad079a0e9421386d102623b02179c3a70ee50b1e2f28d94843f167c25b4215896e12d428e85a30a0907a638e87230a8a15f425a41c188ba19420dcc7450b72169425b41af8a4614a425941a19d3e3a0c0098622831f08540cf416b8a3e381a0b3c29501c5059628e857d07cd05461d681230371047609181ba82231db4431854081ef05640de40d780161f1a06ac2910499033e0b0800680e31284321406982222edc09880f7019e12e40e381c50392070c16b800b01fe0abc16982c917ba300c70487fd0f1a0354475800700e201045c9806b00d210fc11a823b183e0fa44a7849f00a2190c31940d585ae03dc06784b9001603fc1648c03055e38243fe81db05a62f74168832501f607041d6815106c20ef4101803d006e103406b829907de2e4c21f84450c66307a067c0d51862059c5ee81d3019e304c08e816502d5062655f871082d7001c25380411095059e07b82d3038203dc08e8189030603543cf81ef060e0eac1d683af000e2fa40b580d5023a04445db81c7038604c43e5816712922e8c310825d18490626163861c82d704445db818918060bdc176811d01ee07040b5813101ae00da0b5c111176e062460182f705da047407b81310382035c0b580388313047407b8111176e071c0e281c10392062417883010262035c01b88e9042e131a0c4c111176e04c408e80d5053a059c07b8089174601c41d68307059a0c9c07c803d030a10341e08bd080e3071c0e281c3127201c40614167838e07240e188eb006e0eb443640d5823a03dc0888bb703820b5c17f82f306063a7c601813101aa062406bc0d702ce0b441b04189807200dc0b5c04d1e3903560e08131038e07140e48b9302d60abc1688e0906c21ff455f8ba301aa23cc07a88e882d7070409880f902d60d841c48f31183105ae09880f91726071c0e481c307aa1f1c0b58295007223ac0ac8f1c82d700f401b840d01aa0fc45d1867d104d05461c28361051e054208ec015023903de00a80f7023b00143f440f7985a033c60984bf02222edc0678c13038e07140e180f705fe30c40c7816b0312068408e895301ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174210ec21d03d51f8616f80c485d720b420041d585d60752056c5a10fc2157c02880ad0aea10e23f0c5a116991f7602180bb0cd319a430e451380a2144a3e1c611098d1e961bd81630e591e8e0e582471d6207ba1b0c04d06c10f3e1bb83ce8ed3167424781cc8ecb0b140f646bd8f4e1fec35e4761809a0cfa3adc773094d13e627c846d0815175e130820085cf183c29c85d705cd139625a84b30a8613940e647598b56219a3a8c0530ab20c8a397c4451d2117662ec81f48e53004c77a415982b2046407d471180a610ea386cab91aa11b7e00586d9826200da35bc89711c63a4201bc03d006e127c21046b190ba0fc2351c43f0e291a0e41881db07fa19e663a83ee8cb335dc15a8df88c7f030c65545478a8e29f2303cb5901f504ee09d80fa8bb3026401145cb80f6137441787ed0d6d16ee0228c650b710f161da85d8875f16442e5428786a21c041d782ac84db3b9c14383c904d90f0e5b083c3078a03021bac3750b75165e0e285711752051a23cc2970c0e3aca211c42308f22472240c1c30902025c2cb81e48bbb13e448e45d98b5a06ea2bdc9891e05125e2bd84970399174e29683370da9172e353872e820b172c08289610216257a082c105020e2a022e5ca1b128e042450a458b8e96158c2c586df1d8916ce6b28dbb04763312277c4ef096d159636c817904620a3c449455b84ba33e20b3c49502cd153e2d98aee8a9306ac08f44ff895a1a6a257cd75041236620decd031a0e135c682415182a206f2237c5490875118e6968cbd04763512215c6590df10c162ad8f13102221fa06bc30509ee38a40918127096e03b44e94073800a04c43ce8073006d01de002813101f201dc1c280d6880f06ac090416f82de0dec1ac44038b42169c25b43ed9c163a3c08a43e78c2230721f0c3d3065a1f1a1eec51d09f90f6673d81f482cb0ddc0e54001800205921cfc001073d0f5e00084028647000419143cf8002101a1c0c00110090df600084ae86c30004231433f80020cfa13ec00104f909060008240848f000412342a580023c6213bc0010ed108ce000863e80530004014422d8002153a0e8c0011161073e0008f00839b00041f341cb80020d820bec00100a2102c1ec843c8283014433c408f87e601e6713852880cf1a8c450403198be273a015c7b90ac9000600085e707ba17d41f085f1011e05041e7802b061a0aa40e581cd00a63c2c01880790bda174c2ee806708a619ec1648e5e800305f4000808f0282014c1ee83e11d02030c11940018bba17640be84210056172c047875b09fe00c40e581cd00a605040b780011e161d9421f875103a2073c01f837d0eb20a9c07e84b90ec20fb20bec08f0282072c0e6805302de178c78580010459050613b808f82fa179c5e9817d02822ebc04782a50016103438642a5806210fc341408f8ea22f4c0be8141175e00c40478451172e064c2ec81d1039617740e7842b16f602ec48488eb003a240c2fa8728811f00c403c85d90b9617742e9808f08a505f6606838103a2073c0018827054a0f5c206817c87af2f3c0184253801a094a152c38117a60f5c2f287510c3a3844001883303a2072c15285e908262dbc5c3898d05c6137403d82550d8e115405a8b6a87af00c421f83c1006210fc0e681cf06fa0e2425c871e87030e045e94067806201e40334381808a00c403c85d90b9617745ca808f801e023a17ec43f07110a963d18030810f18342634067809a021a030c4cb05921a6a018c75107ae0f843d2805500ce0a940c98061049a00c40098380806300c47408710854b00c438a8bd280cf00c438a8bd300ce01445d240678f4a011401881d103960f841e781cf1c8210e422a8067175a050418e8c47000620cc1fe840d08262de462a803f188a02ba033c6b10ea2019c26c8c0c80cf10ec29887a5008a1eba031c4d907d1018603181d103960734033899f00c2242a033c1d103960734033806511f100c63d2875103960734018875b00a630540b78531000208b421c846f181a099e26c87ae845b30e4613805b8c2203aa018c2a50062050402d845504ce0004116875107ae0f3c1ae8c0d055a0fa417e84dd18650c760288ef0845b00c402d845517a605043478833045a2fc41fe84130d022dba02dc05100b508b633787e3006208b455080510f8508b615283d7079e0b5c18e403197a608b43a883d7079e0d745d280310a62079a3e7c4db0f5d018e0e881cb039a28844c9806312091f2e2098e0e84cf0f5c1e7803104ce0d7238fc00b01f508b6152833905560abc018800107ae174c1f082c9045a3a0438f824d17be2e5433e823b0c6a30823e1c1cb03a202ba3ddc45507d11d9601885cb039607342e987650abd0a9613b82a48f4b08b45ca46b182822e92152c3d7079e0d646028031000214c43a881d1039630e45e9834503ce2e940288141181a02c419284550bbe1ff43dd82a50d620fa2116c1d1039a08b23bbcea90bbd09de0e581cd00a609dc0b7475b839607343ad47618006209a3adc5590f491d460158bb88e530f740e883e1039e08c4115800d0071021e00780868cbb0c9432e44fb8efa17821fdc2091e0e07da1dfc0470a761eba1dec09503e9099e0e581cd0ea10256708861c805713ec1de80310396073c08f82a7005600141df401994fe243c00c895c80570ef427d81cb039e) (ReplayFast.packedGroup 6 0xea41a983a710d219540a786d708a22f1c1d184d3024a042c68f4275908a0b241bb87190d2a18c42fc8331039619cc1fc8275029d0fe62ae835682171424295810987f2042c0848951129e24e41b9895887f324ec1fc8593020e13ac4b3896912d61d2423e859687f328dc51a8a3b06e7163c23e874b0b2d09d635786d70b8a1e5a0e1c7190c621a54422833105a2070c2848275029e29c41d481cb0cee1abc36b42758386240438c8631093214242ba85510399070e42282c905a21ac442282d305920b4448087190c62126434a83310c2619fc36d86c10aea0734367852d0a421b3406586fb0aba194c22886390bde19cc32b8bc7052e072c1c683a7038609d42b58569140909d61fc84c083872b440e18b4514ce2d1c54a8981155209d41b98599063e117a1fcc85110ae2354468870f14de0fe45a9465391a619ea065c7190c62032c32988808d83211416887190c621a54198814f14e20ea40e586730d5e1d12358c9010e3218c424c8695108a0cc42e286b1029e1cf41ed867703951ac62e289010e3218c424c8695108a0cc42aa859f0df617e436b88d310d1175e22e861106931ee420042ff9422131a0a1c2ff09ee00ce15484b7096600cc2f28142865f0bec02781ab065e0d24156834f0396175c1308295015d0d260c3834902d904ee09d84b282bf002c78140fd85920aac5fd84cb010203f41b8815f0af22d52342c557086919e61698e3a8cd3209c724881f1c2218ae0fb85bb97aa077a175c2eb07bd161626e82e3018914d609884ac89ff01040754177816214d4059406f8f12389c03783f302ee279a275c96d0216256a0e1c1c3038e254a256c00500710f6e39a87390dae0f6c33d4297852e08aa05ec7b90179117e3a48ab2866f14b419b86d6823b174408e439f8412326a1b7cd67097e35ba019c2ad0d8217ac01942cd800a16742d080b680af117402b42a58a9a0c8a10cc815193d07f63e280f901fa0014256839e838b0b0c459415f895a058c07e415380a20cfa0a2c557010104de37a84fe821f021c22e882a821b11ac21c40a580d2057a042c4550b5d01a606c8c1300d22dc408681c70392104c010877f103e1ac2034c81100d22e4c0e381c90386043c612808516e2104c01087811d5204dc22a8477014a2e8a09bc1c70392104c010877f103e013421c843f1d21043e0348b93038e07240428b7108260084404878508aa2ddc0438c1e810b01a44958b9280d7139c09a812280d307140e481c3010a2e8c09b84d300d22f442dc85e107d21ef43c4845502a601ac298843f00a210da086c4d3021901a609b84d3010a2e8c0e381c9028a12e4034821916e101a603481c7038616e43d3810f176e06ac0acc131023d04de06c8c13038a070c0ac8bd10b721ef409b415981b2304c25b80d90ab2304a042c08506de11540ac84b901b2304c0e281c9095a0a9421a40858392070c0498159059a2f441b784550eee028c12a845d184a015406c8c13038a3a3461b8085180606dc22f82a9055a0ddc0fe8b570cca01c447c445f838e07240e182d700d216ec5b88bb7082600b40108be90f0a1a121b7c1c9038619a2166c15901b2304c2ac8053073e12da152c43f00d61e3c1f9415b8a3e12ca0acc1c50392070c0a28bd10b7218742f087bd0f221e240a980a500d614c422a8155887e10d20a2c0d9182603a62ac84b4810b07140e183450109036606c8be902aa03645f4814509ae17cc61840d981d22dc40e381c902b630b41528bdd0412007c3bf877d103e1874414804101b2302c20986790b5d036606c815b185a03a40ac42a5838e07243948203003e1dfc3c1415b81d22dc40e381c9097e056c605821988263b0c010415996e2071c0e481590e522f74104801f0efe1e143e987e303be07dc15782d705be20920accb7103e2071c0e48203003e1dfc30e80411ce2179c0bc414581d22dc4086c1c70392104c1b7802081d303a45db84a300d2056c6058a5f0262002c269811f0b4e043425c84bf01fe03ec61682af05920b4c6018bdd028a2fa40ac84eb0432077c10182a50db2161436542198fa61f5c70c8e59064a1004255804108aa14c421e415998623c5c16f803d040618aa0a2c00b026203fc16882cd01f6297c08f85a70bd217cc0038e2b09fa056434a845f0e5904360748bb700d2297c26984a7108e389c0748bb700d2297c269800b0262056c60583f307e2103401e8c1904322fa421f84a71796213c22a8af9008210e2074c0e917ba05145b887a1181604343c1c9210c3904360e381c903861dfc76b801f021a080c79385f518060b745f4414581d2203c5ee40e9838e070c3c18b7100d203a460584d9021e3b5c424869d185a05140178c03102f0b2415440e98f062dc407487a7102d03a60e381c301d2043a40bc8110b711e0e0e381c90386205c3e987a1181617d45f48209003e077c3c182af0f4e043416b82dd104b0aa460147a1838e07240e184d90826043c010877d0f41205e0e381c90efe007c0108209082605545f448118082030a407c80f028b05145f4480f80d200bc7538c028d0b30643f182d71c86178c612407d89ae21342008bcb0d0a01f2404c1c7039200845c885ae858b17ac64f4277858a0aac13b82a8900b0b141dd480188a218d23fccc8318f632040a48c7c8feb17bc64f47e9893618ca350c4a50d42)) (q (ReplayFast.packedGroup 6 0x12da22fc08708ba2ef2211c44507dd0dde1568377055110566e3860f1b9d0c0e2a6830287f3113422481cc87d70b8c1f5898c87db0b8c58b83eb95961ab21edc07907dd0f5669e8cfd1a8200bc699421d843a072a0efc20903bd059665a816519c10846107821103950f2e68e84bf1a350f1600681ea836b014418e814108ee15d425280b7036a157a1e1c04719650d8e0508362876b04c438f43b38a5215047188e7d0c550ec65ea81f681ef119c07b432d897e136c3ad40f7889210e206dc4ad11ca036c11540ab826214d401e8295015608ac1e5832d01ee03e21d7c5cd0c0d0eae2698bfa86ab07a41c188b281e300141aa887f0aba03c40b9439d89ae131c72c8f248737014c19f438f89ae181218bc3950dbd0ba6029855d02e90a16344838f062e0ba20d0c74b0e9a1a1a095c1a1131d012e228804a822b136c63040dd8a3204aa050c327065a0aa204fc49b01b9019e25c8284806b111411d806700690276228831c8137026c1f681151cae1e9c04f85b88137026c41984010142027432e409b9cfa2be404d8e0a86ff117403d42ed838a072c15f82ed05510dd656e843b089a07321b9c47503990d8e11281ca86af11cc0e6402589f6009219ac4db05c20452183c7f71c1100663e4864c802f00643918919002e258a09dc13b02010c0e2a181cc85ef1b0c30542d1997a330c1a28cd283cf0b440f34277802609da168c5c708450a6617b830285230cd42b2417d88e205f2141c6110dd90a061cd83ae82d712440b542758aea1da20f3c525092d07962d6886a81b3036460941e380d2302a0e7cf0703e9072615480ef023d071e14387ea80732bfc0038039009a2d6a0dec49b1675068e11d898e82ff0ec41d5811e82f71efc2554165847633c20a3c4a10fd104b638d80d4823b104c214411b85321d4a085c3d504d1032e2c780ca81f70a2413440df837a037c6ce84d91b41037e26d84dd1b35033669f84d71a81032e28683f708fa00c6270875c80371c6434a803100360a4c06585f90ca9032e018801b108a0a4c1bf82d316ee0932060c5a50f2900a60a785a50f2d006e38c869500361b2c31786cf0196030401440cb8bc6042a060c48f0ed2073c0a740298e321a5400d86cf0d9618bc01888450662178c08584490c8207342a880cb03ce29c200ec3a50051006e38c862f108a00c41bf86950662184c33f86db05a21b5c19b87550b1a17542e2850902fe04241ab80fb08a23a3432087e701be006c765817b0c721d141e6811a80371f9c101803f0182006c0e3801d023a03340a3812d0b1e11f40b281a3126504b64fd812d1679068e0e3858f02ca283c56d856b01320f0a0a3ca03169e04b63b78671028d033649889ff16922d0c59b848b0e96033208ec01d063e12246548c8d194e22640a48b010259006e101803f06c6122c00d893f130626144c0897d0e9e03362c785968037122c0e4801b1316261c0d1897e8037006c245828103921d3c2448cad1952323444c84bd0ece203443880cd082a14dc22d8e6e81831f9c060836312e625e44ba897712e207240f140df8522037c0e58051076a02da060c1c70fce047413a80c10bde21aa08ec1c70fce09d406083b5078a3b84183811c818303045908927163e2c6c5918ac314aa1d3c2b881e4818315ac060892d164a2ca458e8ac514b61d2c0f2c39d020e1202060c74f01822464492890908fe0e740508929038e163c08381e481830a0c18f8017144e1234060427591fe27c44f489ed13e627ac0f1c48d0347163c13a417b87b605ec4888a8d15122a2c543857103c505ee1b983b309161d2c1ba8597119e068c0bd8a990b1e2a421b9c91512260dcc48b43db936626c447d89b5136e26ec2c7847d039205921d9ca9715362a4c54e856b03c7163c0f1436391ea23a447888ef06e623da1abc7190c5e0d5c21686fe86af05fc38c8695108a0cc416886d70b8a0ea432f874482ff1c6437d814f108a18bc0188357079a15740bf435788a22114018837f02350b4638c86950c5e1b34224844d039a154439a814e84eb142c0b2c74b0ad205920f3c3cd02fd070e149867a82ff0b2441f41658eda0fac387410b8b8615d43cb4109876600a2082c5750b36073207dc2c91089032e0a78a710e7a0592018c7190c621a542fc884505922404085814f0aea00c438c86310932073434a884506621b5c2aa85eb0df60ddc3294031908a0b2438c86950a4214ac29685091202042c0a78531108a1bec1bb8339019618c424c8331055e184c33f86db01f6001400780f10386157421681030ca617b40b486730bde195c05b83cf021200c4169800b045604140f3817f0e1a2c9a0f3c103094605240f384af0ff1070e366852112020ce438c86310932157432985ef06c6342415187fb19fa16e40b1c045197103ee31884990a5a15d407d84510c0d042e48087190c62126434a88450662058c2ba810a82c7240438c863109320cc453883770752072c33b867302c61abc3cb41638b8a0f6a07dc55502c6073429680fa8217167c0e686cf0d9a042c39d867305a2072a085c86f0cf5032e38c86310d2a17e408586ff0df61abc065410b8e321a5431885f91202126442283770592042c29683370d5e21a40a783cd0aea07342aa83568217070c26984b3108a0ddc38c86950c6217e448084990662184c36d8275079a) (ReplayFast.packedGroup 6 0x2cd42d3838f081a12e422a8531000a00ec01e843509360cdc2298581110e1a546ea4227824e005c194837d04062be4413884f044e375425f8c3d0d3a227420688e71a49089e00d84b9113a375a093c5e5024e089c00b832906fa080c2f18416861b0c3401d441795f220cc6f284d7156a2cd42d38605081a11542988005086a00ec24d84530b8616040e34127844e005c2f28329064a049c0438cf0844f005c194837d04062be42f185e5044e105c20c85e515f2209c4198005083e10fc096803b081a17ec55a8c3d0c5e1c64701441f871212e425f801b1bc510662f28833041a106421c843b08de11542a88b35039a380c33a8894883317941fc855102ea10f470184551669105e1948af9109e049c1ebc3a9113a33da1d4c4b9097e006c67a41278c3a1e4457c883307c611741a5825d08022cd4054c0a905ae134c0c881271a29089e2f285e306520df41018af907ea17542e2847b0752083421e8439044e14c421f83890972006c2d38e028753107c2ea8005007200ec296830d80e2182a113c3f50bc617142ea847b083e17941948af9041a10f421c8531087e0e2425c801b19ea0f8c1a581f905ae089c694417d826613920aec0470d0d04d6274813509c9005e40380168167327c65188431929005e0ae85e7002e05f428985511df211f42388051073e02cc0228cc884bf006c66540b3887e04f419280030fc6209c0fa82550166126c1c081cd09d2102c20683ee82fb05742f680170bce0ca407dcc9b19de1a246e9401782ba17b400b81f1027a097c0288ef908e211f4289843f0a62154407d81cd0832102c0be84d308a6006c3d7804518c2333a12fc15d0bda097c186432d8fc62c62186c5e719de179c66487311b561ac46e9425f861a005c0ae85ed04bd0ca60228047196904b60388633025a18ba12fc0c30082179c2dc8e4f1ba6332406180410bce37543988cef110e0cb412d84d304be343a186c15d0be207c409e80c3000a0714164853f102e1f1c1a88329061907f6306854082bb057406d41e98ee612a20aec80702ba0114662415d802e07a4028800302ba083448684b903f907a640381e90d920ea46628ceb1b82096c34482d705c6325c1568d0b017e030a0f4c6c903d10ec62e284e4875301140238cb686fb0c944bd83618fc60ec20fec01b1b7d057632d8dba8233178c6de4017802e122c0fe40fb88e2105c24d840b02ba05dc0598119036603ec01f43559b9a15ac64c434b808e14220fecdb7002f005c0fe834b0d0a1024746434b828a09c62f68e8d07ae13b427183f884df155c1b0826f08c21c242e2827085df155c177843d15ba1024236837c85df138c30f41fd8aae02040fe42ed808e0e220bacadd087a17942f184c102ea114c37f86f90b860ea45df41fd9b72155c2f285e303fa09bc02684610e1210f42d482718e8a0f241d4856e83fb178c6de81530bca07a66d38ceb198a1ac46e040178aae12dc25a851d002e17c42f6840909da10d40e383f909960d5204ac09503ed005e00b80db856236f200bc557096e12d42698761050e054c09e81b70c720d2c00b85e503721c0437c8b570afa33ac6e086711a160bb40e482a703f9005e0f88557064609c40a9863904d612dc25a851d0bee13bc35f86b905520ddc37c80ef0d2600040f483f905de1a14248849501b605e400b8c968697155c0f88639096e12d428e82870be2385420484ed0f5210d40e3834b07f2132c0f446b185be096a357cc110a511ab630688ca87af384c74685571d4a13b41eb468984121a1e04a8bb48ce71e646db43d7890215f437f83d70df119c617186c68cbf0b7c0c4465d8bda351a32bcd2f0be234c2315c62b1a7617d46a946538be6352a326cd390bde35521d0c3a103c118ee2988e148c630104001462b8bde17b469b40c589ae031217bc66705ed0f7e12e83de8b831ee42d745bb89b2175a2d3c4d70f5d168e15a822e8b3f1c6c0e5459b882602f22b2c2d70ac9166672789f70de1165e25c84bf003635222c9c29502b2297c2d380aa8b1f150472482090b7615a21d0c2af0741163611d81e08ae71c0c3a0457185c6200a2b5c20905be200a2b4c20910051596157863a8aab04a43e343d989ae225a1d3c45d04ba0f62193c2df0f6e0c9415787e30b8207b2161c00b058604c476e42c389ae22744648849081a38442e088e6852b14d44738295064e08aa113c8e70552056411382250586072c1d382ac861b04c41864545888a023a064c413019114ae0fb8bd503bd147e20983f0803b084c5ec801d04010bb6273822d05da04c42b945198f72225a284c0951c8505d621d8add0ee9026e171809a82df05bc0ba44f3856a132c6a444eb868a337a272c151024113866d6880b1a8913060a785a90f2d12be272854d0969042e1d2810b06b90d5e21a846906ad12b61a282a286e711ac1b944a18c6618bc1c3808c84e301441388cea82b714940ad44998a3e0c0a1e9c439087611a4181433187061b5c1e983311d9d0e0e34c83830d29125e17981ba891f0ab41bb8eae891b12346d3438387061c82246c6c51a7d122e2f38dc489032a9c0608a6487af17b4240438182ee038c59d83cd15d10416029810500a60e0421c4105889a112408283d68913151453e448189e6030223fc59b0b4610d2086c051021911f677c85750a2508b60e6822d09e2))) (q (q (ReplayFast.packedGroup 6 0x159478940db9a1600bc6d3408784be32f406d803504be021c02880c3094607c41ea8c8b082608243418e4d0fae21240d1828d1a89021e06d803504be0144061809f191500d61f18715087e190422a8053010e00d42db812c87c7097c65e808787c61c5421f864108aa014c01a8087008616dc20bc0c318fd021e20b80870186326a20bc45507d2135c2f280870186328a1f1c03504be337c0218003109e0a3438b8d450c1a0f5e6a385e31a850ea602983a8851b165c44e81c59a9617946a140fb8186328206dc25f1a7e097c4cc4035838a097c01a805319be34fc65e870b0bda1f8c6a388430be2352a01ac1c5006a157432080c301b617b407d8cb5199a31dc12e82090f6a1eb430682b51996333c2f884c081f704bc2f680430bce03ea06dcceb198a325c021868901b500d612f80c300690716146825f07ae014c0028cdf1a7e32f469e8c8b0bda082405d8d47038a2ed412e87e30f5a1e141578555003d0f5e12f80350c8211541d48c951b4e33a46618209017617b402182290f3d0ea60788006806b337c69f8cbd191617b402182090176351c5da803504ba1f8c6a2879f03b6165c45e428d84be030c0298d3f00a6266213ec0430005097e13e8e8504bd09f613e825f00a2005c146429b8a36104c29e428d853635a212fc27d051a005c12f8ce086fb31d438e428d84fa005c1a883250fc635a4670829b000a0a342ef8ea915f220cc5da845d04ba080c38e85af014e10343138c8e86d336046b24351808a011c658434786a20d1c6bc43518bce17946be43378be235c2176c4c7058b396441884d706d10b0e2098682853732fc347829a84bf005c023804d04be24ac647429b871e0a4e2f28d70851b178c6b6427d84fa005c6b4427d802e179c6b2425f8826020c63a8e0e845b030c64c4225809a089421c843d0aa209f2112c04d08ea0dcc13e846e802f201c00b415d8bca36ca0a5ce4d103d04960c8812481671154737403b85be1eda00bc03b0166005c028833f198d005e059815d0076014400b8cc3029632e40618c770412104c3418e4d0fae131c40f898f07e20fbc61e84b90c36097c667415d816600ec00b8051013e04b60618c76816700ec00b80b30d02011402880871932155c72080bf825a10f2059c03b002e1a04028804515f20e3c0438069010e326a04fc20908261a0c3eb87e30a55021e30e877f0412104c09585b5010501a62f28ca2807b14d4061403b802e01a401e808700d20ca401d8017064a2be430e87e31066209c3bf809f025606e428f83a902c9027e63f809f073e0574162409f98ee328c64a839f0cbd021e01d806906520e7c1be4069865200ec00b809f016601a404380a91905021e00b809f016601a4194841301061c740438cec80d3179403440b3813e0ca401d8017017e005c2f28af910660c943f1861d0efe06e419287e30bc602ca04fc3290076005c04f8224844f3a3470984d30972225c471851e844b02a457c83250c3a20cc3f1877f19da32640dcc209032b16bc20985d8813f00ec00b85e506522be4427837d0412089404f8c85032a321a04fc32906fa082411285e3038a0ca457c884f06fa082410181f104d606e416b82a9055a0abc15f83510cfa072c11a809f194212fc44e828d195d027e33b8633013e0a6a112c5e3102e0b5c63f81b98696327a0cac4bf113904b621f845507122c4c1f4412789ba19c201ec329024d00ee01e803b0652005c093c0a91b8900f62f2803c8173155c53e84f1045a0fe420e812d0a6900f601d8329002e00f467680a98aae12d425c84b709a60fa40438388807b00ec00b803d00d30ca419287e30bc601a47468e1309a612e41f482ed010f115421f868480d336a46e688431b9100f6194801715f220cc01d85e3007a01a46e48ddb199a155c547869080d3117420084d30c523a342c4403d8bc600ec1948017007a021c6e680691b91021e2f1832915f2209c2ab8323096a0a1c00284b903720cdc37c80a1044a167a034c61d0f220c943f18af9111e20cc5da845d06960974101840107fa029c353840d0172193c01f86670ba6182a01dc0a919de049c0548329007617ac1928dd3010e374201dc127015200ec00b832915f2209c19287e303e217ac13580691baa083425f80051ba6221419b406980d22be4413884f064a223433f8719003612e417683f1087e103c20889010c5e36ac6e982350526199c22e825d0cfa195432784a9159a0acc2c541278152005c1948af910660c9445587e30c3a049c22e8b351bad049e76b80171bae213c41981f1156a0e3c0ca840d000a164c68740a9802e02a405fc32915f2213c2f285e319e60f5c32d8cf0815300ec00b832915f220cc19287fd0bca178c05484d7166a19c422e8daf1a262b9416140a98c3a1e4457c88331bca0f8c22e834b04ba02a4200403d80361c6425c82ed087e240431782350bf221dc33e403b824e33bc01e8127002e00ec2f5832915f2213c19288a30fae089c16b82a9055a205c1578dd503c22b84106869d01d6186405f8d20844f0d2c6e9403b86522be4413837d024e105c1f8840d05da10fc1018227025a001401d4417897212fc00d8dd4866f0bb41f8843f081a04b401d4227841a375400d871909720bb421f843912021fbc317403d824e005c194837d04062be44278833044e375c26b8ab5113a) (ReplayFast.packedGroup 6 0x41e17181f104ba1c9c72183eb0fbe134c74a84b7096614c43798339055603bc1358965020e28b2033c009034e17d409b8d610bda35743e181db08ce34ac2ac8c0900ce12d2233c1a7001204dc2fa8d610bda13a46ae41a78bce069a1a5cd4d0696379a0d3c467034d11be2f88d9488cf10642fa84670ea210642fa846f001237642f681b71ba6343c1f382d71ce911be2f6883b1a0213d470a84b30ea212e40768bb1000e1034219840a843f222410f873e88cf17b46ec84670a4a374a233c5ed107615043218d330ab2302425a843f0972023a20fc531022d106600481379d1a1024342813704e109be3b58e36801317b4004826f19d103b600280ec876f097430887b484df00246d7846700121d44002833f1b6a18442a086431a790026004826f19e503b6076832284df0024233800504de1d441918d1301db153427a80ec84df002423383b7000a09bc28487511a8d0ede00483b70be210621dbc00907ea0edc27687510c550ede2338005001209be19f8de680130024670800908ce09bc1db80050be211bc20f8cd888df001416f846f0c2215a43a883230a62045c1a2800b18f911be002833f19b6107e27a875109e60c8a1dbc3b70be217d467243b7876e00142fa8751064615bc66e43b7800a0cfc2fa8ce684df00242338005067e09bc16e83b70ad21922137c00908ce09bc170841f0c221f041a285f50ea2337220fc005067e33e2004c4670012107c002833f0be20fd42378d850c2215043a8819b0cad11be002833f05be0f9c6b9441f883e17c42fa8d5e883f107c00285f50ea20c8c2b78d2a883f001419f841e8013119c2378017001217c42aa861107ce150416f819b0bce1d446ab45559a2e13d470a875109e71534076c0ed096500262378467002e0b7412d81f10be213cc2b28cd30ab200242aa446f88ce17d42f88d9508de00143a883230a62045c1a28d328adf14c41a2811688df001419f85f10ea21592076c0ed09c9119e2378daf08de33a423785f508ce36d42b7857d117e179c6a7457d8c2218a22b7cdb509d222fc69a456b85be0f9a276c047068a13b2237c5f508ce11bc6798de71b2222fc6a38047068a16e43fd8e371d411426023834500b913ae30884eb173d11be2fa84670a1233e430888bf0be2338c66f846f19ed142628485f508ce22fc2f885659a9a37b46cb82df069515566f68d97194a0b7c104880304b6143c2308cd28a7b1564040452d8c221c5a295c611153d142630885088a4b0b8c1f3450997e603aa279c2dd07cd13b63b58aee89d31844248c6430a81119e2ab8e131d1a3a9427680c10002119c21a84cb04e1122e19c87c088fb0b7c150446f868a38fa20fc5f51ac110662fa8da4857b07b415e81ee80f301e41f8419f8596067a1f2c58f18fd0f8e171850887c309741f243d585c21b1a1b7c2e10d7907ee17087b303f504d62e2813486670ccc1f04299900a0a620f3c52503cd0d8e0ec801686c30b8437b417b89a605ea1aaccc90112326a1a8c0c3192903ce78180f30af50d1e00d890109720bf20e2c83103b6071444b40c18df2030437f432d9912022465c43218bc6344a146c5e519a10a1e192832c84df17c467b417f90aa05fa12fc617162d075e20980030852209c0e2c4d310ba147a0d1c32506c21e4a09bc08117f614fc1648136831b178c6d741758bda36ba078c5eb19ed02a62f58ca2806b3a846e04017806a1d8401a8153015200d400b896f067d02a600b8d69002e0d442f38d65015200d600b80351acd02e677785e080d308243f8401780d2005c32084710aba1c5411980351b6e10fc22a80510171005e0348153002e00d46a0406980d21d84078412d809a17b42f882ef04dd03c601a801700d235040788715087e190422a8725025a36dc2db80d1193104b62f6892b1b9216241aa85e51b8903c60788d4080db1eec3424069806a01a403686410e2a157402983a9046633b46d48cc71a1a1c2c3fe83211b8a05d46e5406d802e00d40368d41197a337c02180a880db005c30a4069806a01a403686410e2a15740298455087e08cc05cc5b7045901b600b803500da02e46a08557096a12e465e84f308c63514222818c817301a400b80351a82155c25b8227067e322c05c8d4280db01a400b8035197a337c0218d410aae0cfc25b84b5044e001469e84d30972322c1438d4301722bd42318d45081a11141f9818d10420abc3c588b300da0d8c3134069806a01a42ae86410e2a08cc2458db681e30ea46d440b989ce02e2034c017006a01a206dce8d0d0a139c27883f880d334fc6a085571c2900d601a877904be34b401a8e8504be185466f83d7006a097c22e80db125601a206dc4610a6239bc0e2407d8cba34fa034c25d19161ab46a24035806a036c03e80f11ac61c5432084550aba014403484a3005e35a467f81751e0615ec1b780e51796134c20340db80d200d403e864108aa338465f80431ad20fa42f288fc80d300d4034807d010f075c3204069806a097c0348ce11ac632fc1b4825b05be0d1a03ec25f006a34b2034c3a91a5900d601a8051010e190438a855d08aa036c07880c3087e16dc64d8c9502ea01a465082df00f9036e01a80db010d03c60788f0281b701440618715087e1904238846b0aba325c09680db000e15ec2c180f301ca114c203801b09a631846df412d90fe)) (q (ReplayFast.packedGroup 6 0x3962188e19192a0f646d940e3822635ea058c0b10bde02ce2f48dd2816317cc02780c3016602c40c8816f01ca038a0b7c6391136342c29c8dc109b60b843d840e381c6184468b83351bd9038e21e845501c60d22058c04f01861de405980b101cb14c407285391c9e12ac1ac80e386ce05ea058c04f016205bc56e826301c50d6668586e11b8105ee26b8d1481cb18e4308889b194a17f468b40b3835618e4027877901860dec20f85310a9617cc07286110a1e226c19b8ded0baa02cc1a540e5809e030c1bd853103561de420f8aff093e0b5c180847506b205b4072817b080d11d60d5804f030e122c0b6446782263592219c5ef0225006600c84308847376c3078de6842f07fc319811b015d035606a824d042e00fa0dec6111a99059e028843d087215d42af85a1083d038e057816701c6284c10040b7883e157a058c051016e02c40de8436883f01442e38475167d03b60768cbe86970d2c252440988261a0c3e144058a420e0a012c41300490ffe25f854487c31a3c1c74335871e1eac19a406789ba019a187c2e10cc109a6021843284c3011c0bf412d89ba04b2089cd6d022609840a98e8d067e3384269804102fd09866b9826119fe0c3c670826909ba175a187c11307020c3a1b0c41300f10c3e02880790826030c6474079886238641ff8b1500f10a4e26e836084c335cc0898293028635c41308ce108ba35a42f483e11ab509861308112804f009c05742619ae601440618c8f082601447428395197e0a941308543066e35ac3e181db0845098625a837509720982149cd731ac610146708d69061e356c1498091908602441ef4405822603cc696838101d6011420f437b9e0606ac2e4857b06f60d641d187cc86e312d475c84b686170fcc200843f08aa10da175c4130615054609884f708a61aac2a681508533134c25c8af485170bec1dd8751036e047c0778e1305f60eec1568377057e0a641ae40f38ab203cc25a41139ada359c20281131ae2135c1878d5b002e35cc175868119c105fe22e83e8822735b46b3817f19fe323c2098501105e1fb43d384470972141c6b7827f09b20a2c6b182c9102e0b5c089812906e232fc0228d2d07521a646b986b5081235c2145c5071ade111c25c84670826140470c8149005634b422a828a88cf0e04306801b1ad50a2e3208381086105fe64784131ace05fc696836919c2107c6478413008a10a426b8269880a35c2130cd6b0c1a01e20bfcc8f04c2356c00b83810b82014c22a845d19c23c0c0d584a50bb60a2c13483a502fd0986647841304c216bc4148e191c4e10c41c086a307dd098622a845d19c212942ed826108ce038c24d810c89d3190438a84e388aa10fc2db449f83562b242e844978826117a233c00f1e050b3600282cd092e02da13ac49b04ea176a229c4f7096d029e75680a6886702ec627861c883f3a1465f441980a20dcc21e440989ae1212202c5e51ad10bae22e825d05d50f7e22e83de87d7117459a43c587f20f4a1c0cd730c2235b21b3c4c71cb213641b3802a86df1314257436988ba011c38e435f85ae205a1a5cb3b0bb50cde028837307f210e2185c683098d0bbe63b8779191509c63bc8cc684df0b7c10d421f89b60dba10dc18915ae1eda0f3cd6b06c6378202dc7ff11b50026004805b09ea12cc2388ef90436079c20541578356013c28b413b86c635a202dc21b00123a14028847100b6101409d8ef902ae114a10dc681001105de3d885b882af126c3a881768277173c0048e850a8e132453e83810af2001409d406785c61bda02dc00900a2002423888670872144c5bb84490a9a0c0c1c084e310a500a610d83c48013019c02d802904de337c2f6805b19e6016c674805b005213d4746800900ea0ca467c8611068a1f0429c82d70f7a39d40c8863b02ad00a62f8802900b61d4466f402980b600a46744097808a03aa014c05b0bda33cc02d809700520d14308821f19b238fc66a421f868a04f429584eb19c900a602d802919f1025e02d8096825b1c9c2a7409783e2025a02dc5f100b617d410f812d04e209bc69e826f0bda34cc6a68d4b0ad6351a137c5591c29016e2f8812d04de011c2f68db500b636ba137c047025a17b41378de500b637b2137c2ef001201d409680470bea17b4185826f0bda36446cb841f1c290c2e09e834505a2365c3588de685df04b409e835f0bda17d410f830b1a1209ac6808d151a26345c16f825d068a2ac2138c75119f9087e2f88751043e352c09685f5043e36cc02385ed064a1f8c6ca85090dce381210fc5ed025a17d43a8821f1a6635342928d46843f17d43a8812d0bda011c19287e3043e361c114898c843f0b84276834b1b2d06fe0218cbc825b17c4014c0290259069e1c4813780863302096c5571d1a09c420484348053155c09685ed00120bbc0028e8d1c2600a4060869303da21940f74107868a09ba076c04301d5019e13b800980ce3384004806701da041c3a885ed19e618442c78cdf18fe24ac19480ea820f019c20c8cf881db019c04bc5f519c5019e0d383370ea2069c1fa836907ea00242f68137034e019c0df8107002e1a7c10f81f104ba1c9c67f84f51c2a03b4090826b000e06bc516843306062b3c2058097093e246a083c0170d3e087c1b48611020d06fe0d38067002e35ca09bc1b705e61d642ac8e15037d) (ReplayFast.packedGroup 6 0x14c4023831308c2351224ac52d1bd9124664f8ca50b763222245cd170c1e3442232c4911a7d10ce2fa8db8868310fc38840a987c202a421940b189b23c92054c27b0bde02a4408834107c202cc0bf84d30a5a3a340584341815220441a083e0881324ac6664341800620cc2f985e9068237121b6c6b319e50ca61948cde867716246e44313865206fa177c4651b510a161428866823b36d43078dac815302a474b40cd8bc636aa054c11d015214f406640a981520c4c05480cd07c20bbc63f8cf900a61022177c0a9023a03341f0833b05761aca054c0a90ea2033215dc55d0c8217bc2f984c084e3010c0bf40a9857603341f085ef015209c41778dc909163262177c043015204f417785f3098e20c424a83eb06b10d066eb83eb1ba509c607580a980a60d0402182710086014c24f80a906da17943bc8cd109ae104c1ec8829105e389c727870707dd0db62f580431992375c26b836d09873764252c60f1ba102a665280a918ee183c26b836d1939127e1be85f309362ddc23084550a6239bc1bd449b99a618446664341868206ac64c434180060e3c1a081ab01510d06001838f0c3a38641a085e5194612562338de48683000c1c785f31c0218446ff42bb87c2047406682bb0681122e26384759062119a1a0c3e1019a0cee02985e9098e371416288c685771c5421f86410aba17a42f985ef098237443068de5193e372426b86b6823b03343a8811c850b138c604411d87c204740f88ced18fe0a1467a411d87c20334029811d05761de41a081f1050a373c2048ea28637178c6e2428588260ad424584bf0a0e032418d8827104613543ff881b0cda0a1446b42bb87c203343bc80531942333c02181aa823b03341f0833b057604743928dc7193a17cc0648dde823b1c5421f80530682020c0218cc7019204721a0cc9918ee09f410642bb8e2a10fc32084550b6e0aec64c433b819a0f8438a843f0c8211542db8ca08533384c14c8e8c819b033474b43138bde33ca066c0cd04f717a467740cd84f603341f085ef1916104c6a3845d08ce117c38e8e191a8a06fc21884610aae06f213dc3e1019a09ec02381d684f70fd40f18b75062609ec65043138fea011c1d5817e84f719443fe804703e20ad433688d70cfa25ec1a0833b04f60c4c3e840cd88ea0f8464584130ca60fd40668429100e06fa245c4bf0a3d11d61f0844b08ea104c1b485ef1b9111d60cd88330be6119c2f7835888cf11742d7444b8bd2326a211c5e91a1d107e0548c9e883317bc44d80ea880f010c05d80b887ab136c1ea44058086331a1f0c5f511750cc62f980e483f700246b24145801236e2072c145009e054c07240fb8fe6344a072c04f01ca17bc1c180510012131c6d382c306a1039602780fb06620f843a885ef0bd203946f681fb056a15043ff84ad1a9503966ec84050ff6039429c4405856a28342568cfc87c3013c1eec05106460eee2a1854d072a0cda07dc0fb1d2d0e0e0b78dae81f7013c07d88c486f737b40fdc6111bc903ee2f781fb01f60dce6f586111bc503ee0288009098e36fc16180fa83f717bc02885e9064614c42a1854d066e130c25984d30ebe139c38181fb050703946ec41fb8a0a07ec74a8d170506344a198c5ef06f505160a2804f02a60cc46d6804f0bde0cc41be85051d2a36d46d98daf0e0a0a0c298805106450cc62f7804f0012119c2f7837d066217bc1be875109c20672198c2b50a8239240f0823b0ea23a1465e85b119a505160a2804f001236fc2f7804f02a60df46ee8051098e076c74280c3199e1cbc65041458662051402743318bde0dec2f4804f06fa01441918543066212e42618373090e10e2198c33109650df6287842286631014198437b809e0024233404f8bea013a1b3c3bb08961b421accde507b2327a027c04f01090d2600d84cd099e0cdc2a88418810b17a46e2404f8bd236e42f485f315fe17bc0278085001e01440058c9b199206ac0228dd71a8603242ae864109823752042caff001e2bfc2f7805100160214178c68d1ba1021621885291c32389c0428c9d07b2377a10bc003071d06ae209837d010502164c8843f088a10e40428c7682cf32743068c9e823b17cc66840978be63702027c11d009e3a140ff8d41012e331a08ec5f5009e2bfc007800b0bde06ac2f9811d042e14ec0b3889b1b8236f408b86e3067214fc6df416785e218440b385bf1bc9085e2f98d3f1a96351c64580cd0c22146208ec5f315fe002c0078d4d1b86334c6f68ca5008a135c08e41ab95fe17bc005800f00a2013c2f981ab042e0d2444d86111bca0f8466643498a760bc424683359b82045c6de42f1873a025c6684217842e0a4e0de8d46842f34fc6a58c8b019a14620d5cd4d0356226c66983e11bd906ae6a6809719a502be7658076809f17d4057804f03fe06ac6db41ff8bde204a0d5c32f0be6057c6868c990b363732027c0af0bd236e42f485ef009e0cbc0588d0f06ce03963088dd2816317a46ec40af8bea02c46d480b10bde02bc6e785f31b9236dc6e682931a1902be05885ef01ca204c02780c30ef206ac1bd841f0a9617cc2f4849f05ae0bc40ff80af094a0dcc24a842d02662d4410b840709a638ac1ee83830862386429c87fb045e235c32c88970c7d03960898d76816317d402780c30be602c42f78daf1b4e03940b7c6111b69)))) (q (q (q (ReplayFast.packedGroup 6 0x206c151806d06b61b8a036cccf0e162bfc67a405d9bd612fc57f8cd319f21aec6f0405b8ee232e2012c02500b6155c0f887611d1a0cfc13b80411c26131424480091b5601742fb8357087e375c0378cc880bb155c22986b91a1e1c0419c805c804b016c3b0827702a6002400985e50462016c0a98e8d09a6155c3b082770102178c2f280ed1c26131436a84b9002600946d78ce9074e117414c8203068610341868c94804b016c0a9855701023a342698761067e09dc2f185e50442030424482590e360e6c38180411c2612e4009802519ee11f4316806c804b00946a387e11a95009601282af0d16227c4518e190cde0eb46664025802607b448387c7040604a41d380250c8d096655385a5090108c614f8da6844336c46f18de90fc233d2057c4cb0cf101be009847d007608d4157806e80c70024057831680b709dc031805b1b51018e13b8062831b35146a483ff1979018e031805b0fb1018e13b893700b636ac0c6805b0db6078c6748c071b4e01d42f28cc31b66010c0318d0904b632540648db10e520b4c150418d926e016c6d5805b19d236b46d385e51b66135c087818c81ff22fc6a040f999ae011c67e40a79082335a02dc05b014e17c4009800700820c943f18dd700762b5c58c40c58262004c03b80ff01f215fc73f40a78bce016a037c06f0bc1022e199823080b7096402d80c50116029a090cebf02620482053c0a71b89048600981ef1d3203e407f8249048e1f1c2bf84d10a3a06b409040a783e204fc0098dd5060a375a045c05b018a3714045802f1a1d022e0458203002217ac6e982030026332457f828b19de326c22e825d014d022e2f58dd30bd6004c1108e8516ee022c774846084432bfc6648cef00861a1a0d9c1b3023d04fe39482d30e32006c34b84cd0a4e0a4202dc259002604fc16980c5044209a46e2805b1bad09a62f582f084431ca4101829d0026150413485eb044109a63da8dd304ba2bfc677413f84b2031409f8dc50026375c6ea8dd1019212fc57f8c9b19de24ac35d8cc8827f24dc09f8259818a36e2120c199064904fe06285eb06260bc42f58241002615043ff813f08623844263804d0bd60b0c4958c7f176a327a120c2f1044b0664075413f840607b40f582af0596090439b813f06550316062872905a60a8413480c50e520b4c44985ff0d321a5c266822510c9016e16f825909ae016c25c88ad0e8509a6062872905a609a4150c7190bfe1a5a134c0c50e52088c16980130bca178c2ff869909720bf400982a104b209a2150cde519ee377c24b8ca2818b178c062429f99d6370466282df0086086a12dc253044624ac3ce40c5926e03120c0c05b071d031600985e5030203146758dbd1b820b7c150824b04b63312062c5e50026031467a8ced060a33da062c013018a0c546e48dcd08ba097416f8585106e3434209829f19310c56009802f097e09646f28d1508ba0d0c651829f844601d414540c59bd2372c6f182df01890606009831305fa004c0c0836d053e33da189c55d0e2a014c3208add08f616ac2e18c008303004c13481811bc60c146f242699b9a0cec14f418184ba11740c08268860b12fc12c42fd8ada0a7c6e0428b8f3a07aa13ac4d303a509a66f28d4b1bbe011c32d421d848e0872133c04505c902ae055829502b1098612a86a0849f333412e8cb48443375c02d8daa842f1f8c3fe879a83e700241b2419983320ca20dfc5d504e9067e00483708333011c0df4125833200b2088c33100590396072802c81db08840cf402b83b200aa027c04f005902ae00280aa812f338404b8017100e04446b285ed070203b2051c4d305ae17843be85df1d5202ec0e983f7004600840f98129024a028a0e9c2d7008617843be80bb04d21f740f9819111be007a053c0430b5e02ec05341c9898a181a0dec24f0789041e02381068223044c054c5e31ad1025e6ad802d8bde00ac08981d2805709ec2f7802b0ea20444054802b036e025c269802d0845025e054802b012e04440de828b1a2506f60db81bd075a20a44188e3103920bec247836683931f0c68b41bd9c26072421141118be6231404b802b037a1d4426e81110bae02ca10ac6431a8d044626e8d4d04c2379a04bc5ef012d02f60048d0a812f02a40158111017a00ac0048096817b085c015800911361a7c08180bd0ab2014c25a82150972121c21b4217815200ac18281b7042e00247098d0b03930bec0e442178be606f608180090aae0cfc7098e8d06e2010425c82fd08fd0446004828b1a1502f6004889b08c9018e26b826700c6187413f80bd0a6e14cc22b8ed70822104c0c98314805702142f7802a817b13643ad87cf08520fa425e84bb081e116c088402b86260f8401585f3077233e467b8431073a135c70c8cdf112e014c20b402b8be60c4c1f080a9017a00ac0de8de51a8e014c10b8043100e33320dec643008e06f442785a70952349c25f82fb102e380a05ec3e1062602f4021835909ae201c668435988ba043c2eb8e6d1bc21d1c66940bd87c20c4c0bf84d7092900ae081802b06b2010c6f284090922104c24f80bc86b3136400187af106606f46a380c706b106f629d8de68057136422e817f0082011c01584d9020639b4298843b087e16dc0638490805711740de802a862717cc1f0827b015202cc1d485e91bae135c0fc817f021e) (ReplayFast.packedGroup 6 0x4c418081b2827f0f3c00e40b181623bb409a8d9680b7086c02d40bf894604ea02dcc911b2218346c7883b00b6362c004839b0aae362469984611982011405f80ab8156338a05fcd8b001236242ab80be815709c42698e8c80b736443068d8f1076128c0058aff19c604d402d8d89018626940558d010c86213c596846e826b12e425f80c58036364a02dc00b15fe338c22e84a30c1a363c02b8d01125622fc0988d330c862f2c42784d30762016a055c92b0016030c06385e7026204d42f8805b108e389c1f8840d09f200f44738039015609dc0a3813f05aa031202dc1310016129c25484d30a621aac27285ad0b86053c02d418b897212fc0c540bf80a202fc71c42258bc63762111c33d05660a8a10bc47300a6154c21e413b8bc6371409d81c98bd6178c6eb413b8bda178c6dc82170392178c26b813b044637646a18f25077e21244278cef1c321a3c44b83548277009409d4223804a35a402982c50fc6088c061839e84472c640fb835f1b5508860128d6506c6370a10dc5e31b19085e2f181d38bde36320e4c1c903a5079626d86fd0ae20fb442786e50955074e2f18dd483930c6c2f685e31b72178c2f58dd7097e135c3ad8041047906fe6c581b59a6605246804195895e0dbc26481950399068621d8bef0871065618184ee831b113c21d4107897e041a03dc4dd1c322294322807a8317006c6d14181830233740218cba830301141e14101801e30bc080818b06b903f610484131c99018640b806101fa2fec00587c482eb076c41880530ab212dc25a84d309720c2a030c53f0592018426580810f4a04020b8c209082619a41f884b90966134c43a889705ae20a430482a882ab014419b854306e903661a280d882a333140228d3e82730f042ca8df68243352c0228cd0823b144415641078c42023c0758531047d02de04783910c4102b60578141063a06d42ba80ad016d03fe382860f0e2614a2014c1cb048e00a206cc53b0b31033e14980450935032e669804319f1030666980451a9902be23b831d028206fc1a540918e0207940b8408b800a0cfa036c53102a9017665185e51935009613b8024806300246d3402580ea0094340806c804b00c40388225004a017203ec1390b9a0722018c06d125600c4004808b00262bfc6758cc50086024403e8d0a8123004c036803115fe002445f81510461022e03a808b00262bfc05780910bc6343c10b8cc90e1633ba048c025002602443b8821707721c2c24d409199ae345c68980911a2902be01880130bca1d446878241042d022e009806d00622bfc061825b051622fc020820302a20094057808b018102be1438cf68117004c1378dd680db24dc036407780ee02ba036c08b00da36aa057c893010202bc1c28075178d022e0368025192a022c2f18382811700c400483611b4d01b60458cef00e2022c6a18075004a07c4009806d057a194415787fd095a3762045c07500e200c4004801301161794118408b8332009411285e50116337c65a8cf919ee028e33783450ffa38da045c5e5004a028c04580c1997a334c0838cd08147322c65281071945022e20985e3004a004c149821b08520da416e80a31a2501de0098081019e02ba038c013117d01b600982cb066607b2018c277006236a4009806d15fe009401885ed102633b42a0819b01fd01b60188da900e2004c57f803100da1ca41118dc480db00c46768025002601dc20a806d00ea3434663840500fb0b7410d4077806224ac263870b198d01c60188da90062004c64c807115fe33b2038c0311b6e01d40188013080a331c209870b08521f8c3fe879b0436028c686403582ea369a018c0310e52080c44980250026074c01a811d0706092c2f685eb1986369c6d98071192a088c6d5407187b2104c414877d15fe3ada01ac2d311260094009802f006a2bfc0378d17091618441258d13014e17ac1938d14806b1ca4101802500262bfc0388807006901c61dc8c7f0bda17ac6758cf70826180a01ac0130e52080c012807112420c9c19287e3176a00d42f585f1113501c6038832700060c941de861d10661f8c12e877f032a107a038c041008606041468cc880df030c029807680db01d412d806c80b713443034031804a004c0188db505de016c727853900bb03341c1405b9dfe22fc69e403180ea01f402d8031005e0094009805d1a1e01b60098aff018604c4090828b00a63b2c72f80710a6a11e424e85ed084229ec1d7403181b200bc012801315fe01b449085b90bc21fec727881b1c4e01bc25f8887187a0fcc25481a1090614342c38561006238dc3758dd880df0dcc2f68dbe80db37540658827199209f4677405d894a017202dc02f004a004c0f884c703b601b406084bf0dc601bc29882af031a07b40f7828f01162bfc090805b0e16335a045c08b06820fca0c6c013004a131c060806d0a72393c25f8eff117e06320e9c92101d5032e2de8c3c80fb03640128013005e01f461d8cd31bd6345c25f8aff19f2096c021821b194a000c1c482df109e209c2218887187a134c06581d280fb08840128259097e0884308826900262484001884f104e3bfc03e8c3c84d300bc0098aff04b60c8203ec269117e01f2134c4130c8d09662f183728443004c26381db00da12fc371853107e610fc27f843a8183334c3858aff19f101be29c84c70ff6)) (q (ReplayFast.packedGroup 6 0x18cc1078a6c8003012c01d8063000201b422a842f1202364c03d8d8b0012384c25c80b280f712fc42d80b280db00ec00080410096018c06d8d8b007601ec6c984bf03d201b41c4407b868e018a000c03b00c60cfc6c58001087210f421f85310a36398c25c80c4800300ec19f8d8b00c6115400087191b2601ec23884bf016501ee01d806300021c646c9803f1a660cfc6c5819700060832000c07b007e00ec0008d33067e362c0258063100e3304022808708da17c40e3842d0d1e24041068d92810f00440d58d8880f70cfc01f807a8003012c09d80630aae036c25b84b5046611cc2348001085618da025c03b00c6021c0048e1301b612e422a804b016700441a18d888097021c0258e8d09a6014402085e90bde374c0048cef02fe36e2043c04b010e17a42f780af816601440208cef0022187470c84670865021e01d8d8b0076012c02880410276338c2f0861d1c4e386405180630022119c209818b07e1012e01d803f00c6004419f804b048609140278cc11a6601140d580a28097201c025407d802234cc6c481970355012e738804a80f700ec0318d8b1b0e34cc09a890d00fa146c0cd8d8908e2338a038c1ab1b6d012e1268379070e0f2437f833f009501a607b80628097013c01d813b1b1a179420d403f807e01c401d804b10b6035201fc07b002201c40258087007e082410d403f807e08d4008807b03ba1f5c04385ed00d2014c05782c319d502be01f8235002201ec0ee87d7010e17b40298071009602bc1618d88815f1de4043803f046a01ec00881dd0fa638443eb878d0efe38642f680af087e22840dc8cc4815f021c604813a810f01a403d801100e2012c01f8235077220ec4c787d31c321dfc708801d0372226a034c07b00e2012c01f823500c602bc41d806905ae15242e880870a46041444d4087802201ec01f8235131e1f4c70c806905ae09843ed406980d2004203dc0710096025c0578073070100de01b861101c501ce01d81a900f5012e05c804f01ae039201fc071009600fc1c080970226021a01fc07100c600fc01d839b0e2a1c940278d8b087e035409a8072807f01c4063804b00ae004414e83f50222035441d82090192104c4098603007d012e0298063042e012c2ac81bc8097031c0578071012e17bc025805300c603bc21f84510bda042400882c308261f8c1f7881f1c321dfc2f181b919dd0426008820919d633140c482df0e5503be2f6806315ce36e400880af00e2025c2f7804b00c62b9c029843908aa085c21d854b08d20734298820905861f8c6e281f71cda04cc15b404b8bda3624671805300c600440d5804b026d035601d807a8193004400482851135031e03880c701aa0e040088383017220ec104875110260a0c2f285e706f6226c26b80c908260f441af837281ab1d4409d40af80c6004400a809d015d031e01d839b0752013c6c340b9865e00b2051cd8d0bce3622050c20f1681026e0e881cb060206b408f816d0026039c0f740998356004203ec29b002101ee00884e91b1101ce0d481a719c501be38d8249059e061c1c5406380c6178c03185e906fa00ec36e8d8e80c7130c01d81d305e1016e20987cb017202641de403d89ba026a01bc1131afd00460088025002e00da01dc025002d00de01b801100b601ec10c803b0ea20a4a01dc5e506f6002444d803b01f6049c34083b8807717941bd803d00760e0a01ec92b027a0df400580c3072a2bfc0db86ab09e20fe401c86010bf601cc31940398262002c01e88e70072051c765806e807724ac24d8045004a018c16f803b012a0ad4101837311ce02045fd841d093101ee2f1805a80c7178c1c0405b80b617ac141405b806e002400881f10bee326c008805b018e350c4958dab1bae37640518cc880b700dc008800b000e1d440058aff036e002402d8d0f1b72350c6eb812719dd016e004802503e20c5c3558159014208ac14b8289052a388c0b58664806f00dc09d8812806f04ec01b821880af007444d403781860104029805105260ee40018833003a226c01b803f86f61794141403789ae0fac1df8de6803b179c141401180b6004400e85ef06f9007602d85ef00b600dc016801102ce0034003802d003a0134092802d042600342f98e9317b209b41288201079a0a2c184401d842600340ea85f304f20bd4160811d03da0a9c00e40378022016c02885ef0186059a008c05b0022013c016815300b6004401685ef00a2030c10c4029809e00b402883230a86153419b81af02b624ac2f7842d0bd200a408d807f007d00a63178633070e0352008c05b0bde016c13b80110896016a008c2130e5217a4109800d17b2090c77b81ed0be63a4c2fa8075002200dc0638ebf005204fc02b81831b8a343c6a181491b55015e06382af0be6080408482630e021e7429885031b72015c6fe8d230c9a05246fa405780ae373468a8d4b029236ca02bc05709ba01ec31e8e6f1b51015e6918cd703f2343201bc5f5073600da008c213001a07b42f98bd90bd217d403a80110ea200de061806300fa00dc07784b3073212d2008c3730bea226c1c18213001a07b415785f3102622fc57f84bf0772004407d88610292015c6ac41b3801a084c3b2418383060c04123414f8422091c453401197b2090c10980110bd2003475f814f0f4501ee170807b060d053e109800d0516) (ReplayFast.packedGroup 6 0x3ac000c003017e000c2f785ed002e362400185ef002e362c0088227000617bc00b8011006e008400081d71b15008600185ef0bda00fa000c0010022000c2f78037082609fa000c0030bde0002001c049002e0044001883b009e00b4251800900a2226c0d588070069000e0248003009e054c0164003802e00841d480110006362c00481530ec206040eb8d888007005c01083a91a660004031804b0082000c42780b10145012e00b8021075234cc0008011002e018c09a8447121a146c6c4800308e2065a024c2770041000600b80011a0100d601b80490ea207fa010c0210bea00d4010804b022239c42f9804100a2015c0008ceb1a16369c69f8dc103260b840bb83d509a63a346db405780ae01042f980010bde016c214827f02f5016e0288041000218742148e1909a63a346e48ced1a1a0dfc6e6404b804200d42f7804a80af104c008404b822201d4024800111360a4c07d83830c3a3b5c04c805107720c3c2f9837a809317bc0674035804200d4020807e806b008401a804b009217bc44d404b80a600440d58063073617cc38a843f0576014c0278057009601c202bc00107960e22025c0030b720e2410684b91bf6004c10f403580a600840008063006a0e6c38a82bb087e17cc0248d191bde37c408a8df2806b00440b781ab006900fe00b8d888043008400b8063007e00242f68d8b1076012c0298003026a2432025c017007e00246c58001036a361a01fc017007e3622024c053013100fe30e8e19007e005c10d403f802e00446c8808700a2119c67140218082005c0008063006e361c010872508a239040df4021806e005c0104037802e20ec2f680011a02362401f8d33009204dc67184770282219c29880371b15012600b806316ee11442308455181214c47398d8a807f005c0318045032e02746604037802e00040088d010bfa3622010c1371982338c02280731a65005e010801706c600dc158889a806f00fc01b8011002e08241b180490772316c078404980a200fc008801704120d8c16187d70fc6077c0fb82af05ae0b7402482a90705012601f8011002e082402882c30fc607dc16e82d70fae077c15785e3055236aa01fc01706c6000407d85e31a1d00de0108001006e342c0f188070022000400b84131776082465c80bb07f6073c011839704ae1dfc3be87d3103e20a44c781df0a3e0fbc2d7889704720c4428585670882116c3bd4037900e00fc09d80930042004401b819900860a146624037806e004400b8209173201240d180348093004400b820900b500fe01b80110042005c10483631136104c403849b0176010c0e78b9904fe08a40b88dc8806f0044010801704120d8c31c8bb5113611d43f140218022005c1b18063002a17b401083b9006e184434480410116032c034818508a2038201bc01706c617b400080fb0012204c008820900420ee46f381e51d4100862f6800900c6004400a8051178617c4238806900f60644008801704120d8c00080fb1026097c1bd4017804a005c01085ed070100860128017015200da00ec2211b11000600080210bda0072010c0490bde000444d801108260004025804d093601441dc803f05260294020810300420da4614404980ae01240258051012e0044104804b00a201340208103014a18740958793012a1dfc708836b062207d41cb827300ee104c041805b0046019465a407799d6331460780bb080e0f1c00f8b0101b9015e0128049809601440268041020602946c48bed1982338c010c0110176104c30e80030106101c38e877f104e1104221845b00420fc428a831f0091012e0258057063a01dc738809680ef012c02b831d0022005421c84690876000401f8077031a15e407081990bde17b4298845500fa082404c8db719d6331404a82750f5d022e6a6804719f101de02b804b07a60c7421c8473007e139c0be40578022012c0008063002a11242288057028202bc0564057809617b4158806308a200fc0cc843f01060042025c00100ae0fd40088001009600fc16187e3011610e421d81a108aa124c2ce85cf0686157c25c8e2900ee00b41c0883b0412027c0fb838305be0dea03bc06300ee1282045c01105861f8c2098001009610fc1f7881f1ce21dfc70c83b9002200b41c081b91075012e00080630022012c004889b011610fc22485b708aa10f4057c3950605022e00080110096002444d84390876043422a83030686139c42e407f9ce20442025c001007e018c008801500fe10fc226808b107600941c08209015e226c289804b0abd02be008841302960fba045ce71009d01fe000803f00c6004421d810d1df2063444d857705861f5c31a862f046a070c03f85e9107501fe0088025131e0e02025c46d0bb9000600085ef009501b60a781ea8097000402584a3009e39c42f480af0001012e01f8063009601b46a085570466036a036c06300961144036842f067e331c0228001085e01fa036c0010bd201b203fc5f500e301c4008407b80a22cfa036c00100c6012c2fa845101b610fc0088cc7008a005409c404b8002012c031806d01b62ddc21c8435009e331c00280510aa23af40f585f30bd218cc31a8203041e17d438d867b0396175418084fd024604a46768041002202ec27d801e80db0004025806300da022c027863300fe2d02036c06d15fe00b2036c1eb0bd2))) (q (q (ReplayFast.packedGroup 6 0x397a006c00700ae0ab419c8377001a00940048d65020e36e42f180d5192e1d442f2835d010e0bcc0ac8d0a80af00246dc82d70bca001c00680090bc636f40f880251aca00740838dc101021bdc3e1833900ae134c0ed82ab1c6212cc15781e109723bec11a889107e5021e00680091b820b8c040c00d001236f40f8801d020e370402d8ab70ded01d600381070a7e0b2440b84cb00d30e8c080400d800e09dc006405b80120cd46e1400d81e2039c00680f08033100c0b4819e801b1d440048151020e1062003c009000e003400c80251b110066003800d0062041c0048d891aca05144d1800f815e1fec007800905be38dc04380d7091a36fc0408c96801b002445d8007800e044402d8e70800f00340038069012e0094034801919c501a6007808b0776050200cc075026e000a006c00700d23a6a003c00d000e041c6da80191b5e36ac031809519d2024457f40958f920f7c0ae4019819a001e0068007003202541a285e301da350a04ac095039100660838224800f00340238007001e040c2518dd3014a0064677400d83b2044410d800c812700946c34027800a009a048c05101de002c64a408b808e022c00485f680ff0a740ec8111000e01fc6c84007801e03cc023802502263a14003800501de030c07a4007800e0104036408b808e024401281130116003c27b8d431d0a2fec01f8363053a0b440598cce8123011c2f98d8c8117003c27b81571c51011e04580250226011c007806301fa02440798c8b007e3a1463b40919022031a023c08b004a044c0638041012233cc02380431a8e333407780d1193d0246052800f0206128c048801984ba11740248083015a01c4039801910621ffc41a82df05b60b64102874f075a0ff407584110b22137c42f88390ec623741118280812301040778416811717a4006cd91001a044c03fc07f19c62bfc02880ef0016324203fc07f192224ac09b806c80ff1174049400d801a3244209893719c60da44d280ee801b0034037c05b000d003e0018041053a01fc03780ab05ba003c0458091001200ec05e4091801202440438dbe81230024036853d02a1022e01281fa801f02ac06380ed015601bc00780410076024406080c30115024601d80b90112024205cc025021a35ca048c03b05ba021c0458deb194a0eac43a408b812203bc645400f815600ec03782dd004a025c0cc808b010e024405c8d491a860abc00781f2821b00940488d2c815702ac10d8d90815703c40658cc100de045408680ab1b2d045636d80f91b2a172c09684550632219c69940f98bca3632065c0cb01121de469981970005032e648804d01de03c205ec29d01961de4246406f81f2322408a80bd023601bc680411b804a025c036804101dd01be08a829d022201d4037411580a202f407c80ef191103e60048d0b022a33fc03680ed01f233f40448162822b00942118d00821b054c6cb40818186132c04081610769042620181ba81eb323401f8c7881db018c70c88671812156422a843f08022c4c04740118022156a073ce85005902860278d88813717a46c44091868a032a046cc4300ad01be053800280a71374242404b9df6023425a40018002364c001804b06920602025c03b00a601bc6c98001009501be04885e50c82157404d404b809600ec04883a900de17a46c3406f812217a4037409b8bc61302037c03b0c82115404885e50736368404d801301da0424174806f0322087433181ad1a09026e01d83a902220e6c6c5404b8076012a048c03b00a63632034c0251ac5014e1cd86410e2a112402785f500a6004c3ab8aff03a20ba42d585ef08f5014e12180a0809701a42f880690bea179c2f6800900a602446c980490096367a048c6410aba1302034cd8907520444034801306a604540f785f30aba026c5a585ef01ea024204dc06906a60434009883d0eae0f341e485f30da607bc5ec842500a60ba404d81730362140c07380f50a5e0dd208ac0690aba0d4c37f862d0e2904363ab806900361c6416984cd0bd21a5c37d87370dad04261a683530439041e0018041067d04160718c9081f7362c6c980f7897e023a078c0091b110006000810681b3000406c40b7800202da077c00105d503ae00081c081cb000417640198002006203cc00100f1038e000836081c300042a240db80022ec206bc0010ad10356000858e819f00041d9408f8002023a065c001173d032600088ae818f000417240c580021b8a05fc0010c5102ee00086228173000411740b380020672058c00110f502be0008538815b000428240a98002189204ec0010ddd0266000864a812b000471f409380021702043c0010b45020e000854080fb0114001407b80020bfa03bc001100501ce00087b480e30004352406d80021c5a034c0130eae091c036406580020f6a031c0010861016e020800280af0004294404b9cb2076c25f86e8809300042634037800220741328620802f00dc000802d19c6005c2f1814d05c900de00b80250bde338a00bc03719ea000402480810a62132c00b853900020e4c67c4037802e00dc04b80490b6233e2024c03519d100fe0008266806f009467185e919f6005c67c803519d207f43ff802519c612b4157818f19dd00d601a892b0ea20664001403584f6338c000802507ca025a010c0010d5d005e13d8ce3002300941b180968007) (ReplayFast.packedGroup 6 0xe5c4c78239046e0f1c5298b011da2000c02c805f0046007c07b80dd005e0ae2006c68119d60124328800d0005003e00786811945003e028800f0186325a007c00700a208b402880e4801b010c69f87791989002640b82c900d214fa003c0270022001c3a880bf1a85001e00a800f03b20064003801719be00243bc8164801300540078011001200640418e49002e337c4c78c7f01a2003465a400f801e001c2f18dd0804f178c00740158032025c01280118022032c00a40198032002474280c70092010406181c500ad002600482b1001d0056008801480330044742801581e20114008c5ef001f00542f480270052205c007802d004a044c01d8029007e00c40198ded01aa3294340800f00c61f24014801903fa39f401a8011021e390c35380ea806700a40188019001e00ec01f8025022605c40068ca519a600cc0448779106600d43218d4c8063003c014803b007e00940898007006237740238171001a3284667803301121de441980350c863522023c031001e00a401d803f004a044c6f480d500c632843e480468063003c014803b007e001c0128113006203540248063193a20c43e480331bbe011e1ef8681006900ce0138029001e00cc269800b075a2bfc01a403f800e376c6f38de30063009c01482a9055e0ab419c80ff16560b9a016c02d125600fa016c045001d00a600a800f008e00b402680ef06a1009e00a800f008e00c401380291b0d00c6007803102260054023802705ae00b402680d706a1009e0298031004e003c08982d7009600d406a868100af001c64e800d18ed009e007802705f2050c02982d700ae01c4024825502ea04240ca80d308d602d202bc05305ae00d4025c00f00e20124041825d02ea0852013c03100a6003c089836305ae005402480630106035403b8e110406009c0ba80790096022401a8e430429012e20680630f9202bc3f68ca51946015c64f402780a600c400782d700ee080c03187c9015e1fb4089804906c600540ba8079004e103403e804b19a6334402bc6f70e4e0fdc35482f70131009e0078027001a32f2029c00f0052011401f8089006a012404181750c8634ca018c277006101160038d8f001a330201fc105001d00c600a8029001e011c049402d802a003c02380071b5a0034661400f801e00a62f48014801f001c0048dbb1b7a00746c486db004a35940148dc10962003c718803101aa325c01682d70dee0f9c2698ceb096e022429885b30742016a016c0290012362400e86db1b82003c0188dbd01623a540038dbb0e4e0ab419c805b013a14c438284b5099636fa014c5e50029003e012829d001237040078d64802b051400480451ba600a46c68025022600b41358cef04ba00544958c9a802b009400a8209082610940bc8a7e805b011401f80291b1a0094089804d00fe0d5404f8daa8053374c0228029007e014c01680e306a9014e5578cef125616f422f4045807e3322015c02b19c500fe0068029800e3742013c0071a890036006844500fa015401380290ab200fc6994029804e01f42f48028807f001c012803b08c6082c6a64027804e12d2006c00d004f12e4070400d888a019400687030826111401380a9046a08ec01f8c9b1ad200945ec8d8c807f17a42f18113004a094c648400d80fa00340748d48801b01f425a8029001a15641eb400d8d360abc31c8047010639242c6811312460032014c5591a85009e40c80ac8033009400381e6801b009474d4007800e17bc013821b000f009c02b8d8d008a001c01f802c800f018434f800d00ae0114083875100ce001c16b80af1ba61fb46ec80531a1d001e01f8007020e0ddc156801906ba0e940148c2a80cf011400382fb00d60144152815480c3015c4ca8057004e363202bc02700ae17a416340578bd20034030805709ba009c0038d0100ce09dc089406789a612cc25c804501b61034495803880c3009c08385e91b2d015e01380570bd2364202bc00d000e1bdc2eb82d7006a0ab419c81170a6212d425b84b90a3a023c21f8056808b00340718c9b0bd2009c64880e3001900fe0d98006804f009c02280251ad2001c06a8c9b007e24ac664403f804e01143a8803f1a85015e23f8154808b0b5c012800d000e178c08980d500c638440228057006a390c4958c9e80af01140068025000e178c08980d5020e022465285e3193e015400685e519460f74033832c808b0b5c0388255008a003402485e3020e1d442f283dd0096015c669806119a1015e003805106461d4400680631c322bfc1668455000600fc200812109ba33f2025c0811999011603880631c22012400385e3006a093c72187510101009e0138007004a01146b480cf12560e7a022c075001a001c01285e30226041c154837700960abc01082351001009e3a88025004e35a46648d43008a01b2013c007055a0ce415482af06ee003401281f1014a041c30985e30226015c1ae810b071a033c01080d500f202b40248205040e104420788351d2a009c11c80810122021c2f2808a812319bc6a6408781920694043408b8cde352a043c0c90e4e1f9404e80990ac611643bd40818cde351a013c00705e6178c006810719a631dc66685e519a2019c1ef8cb9006a109c0138afe80c3019c65c4057800e0ab41a7837705520afc0e5867700c2009400685e302260abc0838021046a)) (q (ReplayFast.packedGroup 4 0x76402780010006201c209807b018e018c26c80fd014d00560288009001a003c001801501ca017200ac051001203bc0064009800e076402780010006003c0048011815e393c008840d0e660192008c4710816134c48f8512801f20440364003800e37142f2800703b2013c00080031b9a0b8c0078ced00a2035c116400f800e373400181d9009e0004403840507c600f43394003800e3714007800703b2013c00080631a1a000c07e8c988007001c001868119d9000e0038807080a000a007c5e7001900260418e7d0bda00243ea8bb5025d00262f3839e8003000c000800900560104024815f19220b0c05140098ef204da000c0071b1600246c380011a6614ec05780c501b2364a000c0111b1e365c09a80b700010026007801708c214c40268015018a364c01b84b90036002200bc0111b1d003e0088d8f1b1a216c00680490106003c3188682801f001c42d800d002a00046cb80f9081a104c0078ce3002e135c06f80391925005e42d800d0bae178c6c84015800e362a008c011100e3302008c0550c26001c222866b01f6111401080e10ae602ea006c007001a02846dc80250135003600680111b7233ac0128d65192e08240f8801d076e0462008ce85001a001c66280251aca325c1048db7181e029404180d700e602343c38e490622) (q (ReplayFast.packedGroup 1 0x25c002800300920044161800c8007001c0008d67004a02146c54001800e003c0ec804f0002201c00a800318ee31fc02180c68007001c00a8009001a) (ReplayFast.packedGroup 0 0xde0004009800b191e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30599 : (runProg 6 (evenMask 217) (s30599,get4 s30599 0) p30599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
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
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h52 h57 h67 h73 h74 h85 h101 h115
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s30599 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z983 u67 67) u81 81),Z5178,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6448,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2664 115),(R Z7842 u52 52),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z289,Z3774,Z289,Z289⟩,⟨(R u32 Z1218 32),Z5357,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6737,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2958⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4763,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1403,Z5707,Z1403,Z1403⟩,⟨Z2238,(R (R Z7320 u21 21) u85 85),Z2238,Z2238⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z695,Z5036,Z695,Z695⟩,⟨(R u96 Z1557 96),Z6014,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2388 112),(R Z7553 u52 52),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3635,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1030,Z5213,Z1030,Z1030⟩,⟨(R Z1865 u98 98),(R (R Z6474 u21 21) u85 85),(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2750⟩,⟨⟨Z320,Z3847,Z320,Z320⟩,⟨(R (R Z1278 u9 9) u57 57),Z5417,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2076 112),(R (R Z6826 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3005⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4854,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5770,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z7383 u52 52),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3208⟩,⟨⟨Z742,Z5065,Z742,Z742⟩,⟨(R u32 Z1582 32),Z6114,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),Z7616,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3422⟩⟩,⟨⟨⟨Z194,Z3677,Z194,Z194⟩,⟨Z1133,Z5259,Z1133,Z1133⟩,⟨(R u34 Z1937 34),(R Z6512 u52 52),(R u34 Z1937 34),(R u34 Z1937 34)⟩,Z2796⟩,⟨⟨Z359,Z3868,Z359,Z359⟩,⟨Z1338,Z5543,Z1338,Z1338⟩,⟨(R Z2159 u10 10),(R (R Z6959 u21 21) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3048 u121 121)⟩,⟨⟨Z621,Z4915,Z621,Z621⟩,⟨Z1478,Z5837,Z1478,Z1478⟩,⟨(R Z2319 u37 37),(R (R Z7427 u21 21) u85 85),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3260⟩,⟨⟨Z777,Z5100,Z777,Z777⟩,⟨(R u32 Z1636 32),(R Z6270 u52 52),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2471 48),(R (R Z7658 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3451⟩⟩,⟨⟨⟨Z261,Z3733,Z261,Z261⟩,⟨Z1180,Z5287,Z1180,Z1180⟩,⟨(R Z1998 u37 37),(R Z6668 u52 52),(R Z1998 u37 37),(R Z1998 u37 37)⟩,(R u115 Z2831 115)⟩,⟨⟨Z404,Z4121,Z404,Z404⟩,⟨Z1376,Z5597,Z1376,Z1376⟩,⟨Z2214,(R (R Z7083 u21 21) u85 85),Z2214,Z2214⟩,Z3109⟩,⟨⟨Z653,Z4946,Z653,Z653⟩,⟨(R Z1518 u85 85),(R Z5930 u52 52),(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2350 48),Z7500,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3321⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5145,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),(R (R Z6355 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z7681 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5184,Z992,Z992⟩,⟨(R u115 Z1808 115),(R (R Z6452 u21 21) u85 85),(R u115 Z1808 115),(R u115 Z1808 115)⟩,Z2674⟩,⟨⟨Z295,Z3821,Z295,Z295⟩,⟨(R u96 Z1232 96),Z5376,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R (R Z6767 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z522,Z4774,Z522,Z522⟩,⟨Z1409,Z5733,Z1409,Z1409⟩,⟨Z2242,(R (R Z7332 u21 21) u85 85),Z2242,Z2242⟩,Z3167⟩,⟨⟨(R u74 Z704 74),Z5046,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1561 96),Z6026,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),(R (R Z7569 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3372⟩⟩,⟨⟨⟨Z179,Z3642,Z179,Z179⟩,⟨Z1036,Z5227,Z1036,Z1036⟩,⟨Z1869,(R (R Z6479 u21 21) u85 85),Z1869,Z1869⟩,Z2775⟩,⟨⟨(R Z326 u3 3),Z3855,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5488,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6863 u52 52),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z565,Z4862,Z565,Z565⟩,⟨(R u96 Z1445 96),Z5784,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),Z7395,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3228⟩,⟨⟨Z749,Z5070,Z749,Z749⟩,⟨(R u96 Z1602 96),(R (R Z6124 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R (R Z7636 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z5263,Z1139,Z1139⟩,⟨(R u101 Z1953 101),(R Z6578 u52 52),(R u101 Z1953 101),(R u101 Z1953 101)⟩,Z2803⟩,⟨⟨Z372,Z3874,Z372,Z372⟩,⟨(R u74 Z1343 74),Z5560,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u74 Z2169 74),(R (R (R Z6976 u21 21) u52 52) u85 85),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3078 u52 52)⟩,⟨⟨Z632,Z4923,Z632,Z632⟩,⟨Z1498,Z5848,Z1498,Z1498⟩,⟨(R u101 Z2329 101),(R (R Z7431 u21 21) u85 85),(R u101 Z2329 101),(R u101 Z2329 101)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5116,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z6282,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2475 112),(R (R Z7669 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3456⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3758,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1196 u85 85),Z5293,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2006 101),Z6684,(R u101 Z2006 101),(R u101 Z2006 101)⟩,(R Z2862 u52 52)⟩,⟨⟨(R u74 Z498 74),Z4733,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1385,Z5652,Z1385,Z1385⟩,⟨Z2224,(R (R Z7107 u21 21) u85 85),Z2224,Z2224⟩,Z3121⟩,⟨⟨Z660,Z4994,Z660,Z660⟩,⟨(R u32 Z1523 32),Z5956,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z7506 u21 21) u52 52) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3325⟩,⟨⟨(R Z930 u81 81),Z5149,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1723 34),(R (R Z6401 u21 21) u85 85),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u115 (R u113 Z2605 113) 115),(R (R Z7685 u21 21) u85 85),(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z5189,Z1017,Z1017⟩,⟨(R u34 Z1820 34),(R (R Z6460 u21 21) u85 85),(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u49 Z2692 49)⟩,⟨⟨Z299,Z3827,Z299,Z299⟩,⟨(R u96 Z1241 96),Z5393,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2988⟩,⟨⟨(R Z535 u9 9),Z4789,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1414 32),Z5745,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),(R (R Z7338 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3180⟩,⟨⟨Z724,Z5057,Z724,Z724⟩,⟨(R u32 Z1574 32),Z6044,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2407 48),(R (R Z7574 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3384⟩⟩,⟨⟨⟨Z185,Z3649,Z185,Z185⟩,⟨Z1040,Z5242,Z1040,Z1040⟩,⟨(R u101 Z1906 101),(R (R Z6485 u21 21) u85 85),(R u101 Z1906 101),(R u101 Z1906 101)⟩,(R (R Z2782 u114 114) u117 117)⟩,⟨⟨(R Z348 u67 67),Z3859,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1309,Z5521,Z1309,Z1309⟩,⟨(R (R Z2131 u73 73) u97 97),Z6887,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3031⟩,⟨⟨(R u74 Z593 74),Z4885,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1452 96),Z5813,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,Z7409,Z2295,Z2295⟩,Z3235⟩,⟨⟨Z766,Z5078,Z766,Z766⟩,⟨(R u96 Z1606 96),(R Z6148 u52 52),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2457 48),(R (R Z7640 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3707,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1145 u85 85),Z5267,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1960 101),Z6598,(R u101 Z1960 101),(R u101 Z1960 101)⟩,(R Z2813 u51 51)⟩,⟨⟨Z380,Z3878,Z380,Z380⟩,⟨(R u74 Z1352 74),Z5566,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R Z2183 u98 98),(R (R Z6980 u21 21) u85 85),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3094⟩,⟨⟨(R Z639 u9 9),Z4929,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1505,Z5859,Z1505,Z1505⟩,⟨(R u101 Z2335 101),(R Z7455 u52 52),(R u101 Z2335 101),(R u101 Z2335 101)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5133,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7673 u21 21) u52 52) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3488⟩⟩,⟨⟨⟨Z275,Z3762,Z275,Z275⟩,⟨(R Z1200 u85 85),Z5302,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2016 101),Z6708,(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z2867⟩,⟨⟨(R u74 Z502 74),Z4743,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1394,Z5679,Z1394,Z1394⟩,⟨Z2228,(R (R Z7113 u21 21) u85 85),Z2228,Z2228⟩,(R Z3130 u57 57)⟩,⟨⟨(R Z667 u73 73),Z5013,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1533 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2364 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3331⟩,⟨⟨Z936,Z5153,Z936,Z936⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z6414,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 (R u113 Z2615 113) 115),Z7702,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨Z159,Z3619,Z159,Z159⟩,⟨Z1025,Z5198,Z1025,Z1025⟩,⟨Z1853,(R (R (R Z6469 u21 21) u52 52) u85 85),Z1853,Z1853⟩,Z2743⟩,⟨⟨Z310,Z3831,Z310,Z310⟩,⟨(R u96 Z1247 96),Z5404,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R (R Z6822 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2996 u114 114) u121 121)⟩,⟨⟨Z545,Z4816,Z545,Z545⟩,⟨(R u32 Z1424 32),Z5760,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),Z7344,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3189⟩,⟨⟨Z738,Z5061,Z738,Z738⟩,⟨(R u32 Z1578 32),(R Z6080 u52 52),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2411 48),(R Z7582 u52 52),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3394⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3658,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1112,Z5253,Z1112,Z1112⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R Z6490 u21 21) u85 85),(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,Z2787⟩,⟨⟨Z353,Z3863,Z353,Z353⟩,⟨(R Z1330 u10 10),Z5534,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2136,(R (R Z6920 u21 21) u85 85),Z2136,Z2136⟩,(R u115 Z3042 115)⟩,⟨⟨(R u74 Z606 74),Z4904,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1466,Z5824,Z1466,Z1466⟩,⟨Z2311,(R Z7417 u52 52),Z2311,Z2311⟩,Z3251⟩,⟨⟨Z772,Z5083,Z772,Z772⟩,⟨(R u32 Z1628 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2465 48),(R (R (R Z7654 u21 21) u52 52) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3443⟩⟩,⟨⟨⟨Z250,Z3716,Z250,Z250⟩,⟨Z1155,Z5272,Z1155,Z1155⟩,⟨Z1994,Z6650,Z1994,Z1994⟩,Z2821⟩,⟨⟨Z392,Z3883,Z392,Z392⟩,⟨Z1362,Z5576,Z1362,Z1362⟩,⟨Z2204,Z7066,Z2204,Z2204⟩,Z3104⟩,⟨⟨Z646,Z4935,Z646,Z646⟩,⟨(R Z1514 u85 85),Z5871,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u101 Z2339 101),Z7484,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3317⟩,⟨⟨Z883,Z5140,Z883,Z883⟩,⟨(R u96 Z1651 96),(R Z6328 u52 52),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z7677 u21 21) u52 52) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3496⟩⟩,⟨⟨⟨Z283,Z3767,Z283,Z283⟩,⟨(R u32 Z1210 32),Z5306,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2021,(R Z6725 u52 52),Z2021,Z2021⟩,Z2890⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4751,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1399,Z5694,Z1399,Z1399⟩,⟨Z2233,(R (R Z7117 u21 21) u85 85),Z2233,Z2233⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z679,Z5019,Z679,Z679⟩,⟨(R u96 Z1547 96),Z6002,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2378 112),(R Z7533 u52 52),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3339⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5167,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6436,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u115 Z2659 115),Z7779,(R u115 Z2659 115),(R u115 Z2659 115)⟩,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3566,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z989,Z5179,Z989,Z989⟩,⟨Z1796,(R (R Z6449 u21 21) u85 85),Z1796,Z1796⟩,⟨Z2671,Z7849,Z2671,Z2671⟩⟩,⟨⟨Z292,Z3810,Z292,Z292⟩,⟨(R u32 Z1219 32),Z5362,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),Z6741,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2959⟩,⟨⟨Z512,Z4768,Z512,Z512⟩,⟨Z1405,Z5712,Z1405,Z1405⟩,⟨Z2239,Z7323,Z2239,Z2239⟩,Z3158⟩,⟨⟨(R Z697 u10 10),Z5038,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z6018,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2389 112),(R Z7555 u52 52),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3637,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1031,Z5217,Z1031,Z1031⟩,⟨(R Z1866 u98 98),(R (R Z6476 u21 21) u85 85),(R Z1866 u98 98),(R Z1866 u98 98)⟩,Z2754⟩,⟨⟨(R Z321 u3 3),Z3848,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5453,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2083,(R (R Z6827 u21 21) u85 85),Z2083,Z2083⟩,Z3006⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4859,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5772,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R Z7384 u52 52),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3210⟩,⟨⟨Z743,Z5067,Z743,Z743⟩,⟨(R u96 Z1599 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),Z7627,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3680,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,Z5260,Z1134,Z1134⟩,⟨(R u34 Z1942 34),Z6516,(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2797⟩,⟨⟨Z360,Z3869,Z360,Z360⟩,⟨(R u74 Z1339 74),Z5544,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2165,(R (R Z6971 u21 21) u85 85),Z2165,Z2165⟩,Z3052⟩,⟨⟨Z622,Z4916,Z622,Z622⟩,⟨Z1482,Z5839,Z1482,Z1482⟩,⟨(R u101 Z2326 101),(R (R (R Z7428 u21 21) u52 52) u85 85),(R u101 Z2326 101),(R u101 Z2326 101)⟩,Z3261⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5103,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1638 32),(R Z6272 u52 52),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2472 112),(R (R Z7659 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3452⟩⟩,⟨⟨⟨Z262,Z3735,Z262,Z262⟩,⟨Z1191,Z5288,Z1191,Z1191⟩,⟨(R Z1999 u37 37),(R Z6670 u52 52),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z2833⟩,⟨⟨Z405,Z4509,Z405,Z405⟩,⟨Z1380,Z5603,Z1380,Z1380⟩,⟨Z2217,(R (R Z7095 u21 21) u85 85),Z2217,Z2217⟩,Z3115⟩,⟨⟨Z654,Z4969,Z654,Z654⟩,⟨(R u32 Z1520 32),Z5934,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2351 48),(R (R Z7501 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3322⟩,⟨⟨Z920,Z5146,Z920,Z920⟩,⟨(R u96 Z1656 96),(R Z6378 u52 52),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u115 (R u113 Z2602 113) 115),(R (R Z7682 u21 21) u85 85),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3595,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1014 u52 52),Z5185,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6457 u21 21) u85 85),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R Z2680 u114 114)⟩,⟨⟨Z296,Z3823,Z296,Z296⟩,⟨(R u96 Z1235 96),Z5378,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R (R Z6781 u21 21) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z531,Z4775,Z531,Z531⟩,⟨Z1410,Z5738,Z1410,Z1410⟩,⟨(R u48 Z2243 48),(R (R Z7334 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3175⟩,⟨⟨(R u74 Z714 74),Z5052,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1570,Z6030,Z1570,Z1570⟩,⟨(R u48 Z2404 48),(R (R Z7571 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3375⟩⟩,⟨⟨⟨Z180,Z3644,Z180,Z180⟩,⟨Z1037,Z5230,Z1037,Z1037⟩,⟨(R Z1870 u98 98),(R (R Z6480 u21 21) u85 85),(R Z1870 u98 98),(R Z1870 u98 98)⟩,Z2776⟩,⟨⟨Z328,Z3856,Z328,Z328⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5501,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6866,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z588 u10 10),Z4863,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1446 96),Z5785,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),Z7398,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3229⟩,⟨⟨Z761,Z5071,Z761,Z761⟩,⟨(R u96 Z1603 96),Z6134,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7637 u21 21) u52 52) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3703,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,Z5264,Z1140,Z1140⟩,⟨(R u101 Z1954 101),(R Z6580 u52 52),(R u101 Z1954 101),(R u101 Z1954 101)⟩,(R Z2808 u51 51)⟩,⟨⟨Z377,Z3875,Z377,Z377⟩,⟨(R u74 Z1347 74),Z5563,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u74 Z2172 74),(R (R Z6977 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3080⟩,⟨⟨Z633,Z4924,Z633,Z633⟩,⟨Z1499,Z5849,Z1499,Z1499⟩,⟨(R u101 Z2330 101),(R (R Z7432 u21 21) u85 85),(R u101 Z2330 101),(R u101 Z2330 101)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5122,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z6284,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2476 112),(R (R Z7670 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3460⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3759,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1197 u85 85),Z5298,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2007 101),Z6686,(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z2864⟩,⟨⟨(R u74 Z499 74),Z4734,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1388,Z5658,Z1388,Z1388⟩,⟨Z2225,(R (R Z7109 u21 21) u85 85),Z2225,Z2225⟩,Z3125⟩,⟨⟨Z664,Z5000,Z664,Z664⟩,⟨(R u32 Z1530 32),Z5958,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3326⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5150,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R Z6402 u21 21) u85 85),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u115 (R u113 Z2612 113) 115),(R (R Z7686 u21 21) u85 85),(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3616,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1018,Z5192,Z1018,Z1018⟩,⟨(R u34 Z1822 34),(R (R Z6465 u21 21) u85 85),(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2734⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u96 Z1242 96),Z5395,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z6816,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2991⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4791,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z5746,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),(R (R Z7339 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3181⟩,⟨⟨Z735,Z5058,Z735,Z735⟩,⟨(R u32 Z1575 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2408 48),(R (R Z7575 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3385⟩⟩,⟨⟨⟨Z186,Z3651,Z186,Z186⟩,⟨Z1041,Z5247,Z1041,Z1041⟩,⟨(R u101 Z1912 101),(R (R Z6486 u21 21) u85 85),(R u101 Z1912 101),(R u101 Z1912 101)⟩,(R (R Z2783 u114 114) u117 117)⟩,⟨⟨(R Z349 u67 67),Z3860,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1312,Z5526,Z1312,Z1312⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6888,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3032⟩,⟨⟨(R u74 Z595 74),Z4899,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1456 96),Z5815,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2302,(R (R Z7411 u21 21) u85 85),Z2302,Z2302⟩,Z3236⟩,⟨⟨Z767,Z5080,Z767,Z767⟩,⟨(R u96 Z1607 96),Z6156,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R (R Z7641 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3436⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3708,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1147,Z5269,Z1147,Z1147⟩,⟨(R Z1976 u98 98),Z6600,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u115 Z2818 115)⟩,⟨⟨Z383,Z3879,Z383,Z383⟩,⟨(R u74 Z1353 74),Z5573,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2189,(R (R Z6981 u21 21) u85 85),Z2189,Z2189⟩,Z3100⟩,⟨⟨(R Z640 u9 9),Z4930,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1508,Z5862,Z1508,Z1508⟩,⟨(R u101 Z2336 101),Z7457,(R u101 Z2336 101),(R u101 Z2336 101)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5137,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1648 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2480 112),(R (R (R Z7674 u21 21) u52 52) u85 85),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3489⟩⟩,⟨⟨⟨Z276,Z3763,Z276,Z276⟩,⟨(R u32 Z1203 32),Z5303,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u101 Z2017 101),Z6710,(R u101 Z2017 101),(R u101 Z2017 101)⟩,Z2870⟩,⟨⟨(R u74 Z503 74),Z4744,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1396,Z5681,Z1396,Z1396⟩,⟨Z2229,(R (R Z7114 u21 21) u85 85),Z2229,Z2229⟩,(R Z3131 u57 57)⟩,⟨⟨(R Z669 u73 73),Z5014,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z5982 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2375 112),(R (R Z7511 u21 21) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3333⟩,⟨⟨Z941,Z5155,Z941,Z941⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R Z6428 u52 52),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 (R u113 Z2616 113) 115),Z7703,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨Z160,Z3620,Z160,Z160⟩,⟨Z1027,Z5202,Z1027,Z1027⟩,⟨Z1854,(R (R (R Z6470 u21 21) u52 52) u85 85),Z1854,Z1854⟩,Z2744⟩,⟨⟨Z314,Z3832,Z314,Z314⟩,⟨Z1250,Z5406,Z1250,Z1250⟩,⟨(R u112 Z2071 112),(R (R (R Z6823 u21 21) u52 52) u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z2997 u114 114) u121 121)⟩,⟨⟨Z548,Z4825,Z548,Z548⟩,⟨(R u32 Z1425 32),Z5761,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z7363,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3193⟩,⟨⟨Z739,Z5062,Z739,Z739⟩,⟨(R u32 Z1579 32),Z6084,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2428 112),Z7598,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3395⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3660,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1114,Z5256,Z1114,Z1114⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R Z6491 u21 21) u85 85),(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,Z2789⟩,⟨⟨Z354,Z3864,Z354,Z354⟩,⟨(R Z1333 u10 10),Z5537,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u34 Z2138 34),Z6933,(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u115 Z3043 115)⟩,⟨⟨Z616,Z4909,Z616,Z616⟩,⟨Z1472,Z5827,Z1472,Z1472⟩,⟨Z2314,Z7419,Z2314,Z2314⟩,Z3252⟩,⟨⟨Z773,Z5086,Z773,Z773⟩,⟨(R u32 Z1629 32),(R (R Z6247 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2466 48),(R (R Z7655 u21 21) u85 85),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3445⟩⟩,⟨⟨⟨Z251,Z3719,Z251,Z251⟩,⟨Z1166,Z5273,Z1166,Z1166⟩,⟨Z1995,(R Z6656 u52 52),Z1995,Z1995⟩,Z2822⟩,⟨⟨Z398,Z3884,Z398,Z398⟩,⟨Z1371,Z5582,Z1371,Z1371⟩,⟨Z2205,Z7067,Z2205,Z2205⟩,Z3105⟩,⟨⟨Z647,Z4936,Z647,Z647⟩,⟨Z1515,Z5872,Z1515,Z1515⟩,⟨Z2340,(R (R Z7489 u21 21) u85 85),Z2340,Z2340⟩,Z3318⟩,⟨⟨(R Z905 u50 50),Z5142,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1652 96),Z6340,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2484 112),(R (R Z7678 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3498⟩⟩,⟨⟨⟨Z286,Z3769,Z286,Z286⟩,⟨(R u32 Z1212 32),Z5309,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,Z6732,Z2028,Z2028⟩,Z2891⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4752,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1400,Z5697,Z1400,Z1400⟩,⟨Z2235,(R Z7159 u52 52),Z2235,Z2235⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z680,Z5028,Z680,Z680⟩,⟨(R u96 Z1548 96),(R Z6006 u52 52),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2385 112),Z7535,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3341⟩,⟨⟨Z967,Z5168,Z967,Z967⟩,⟨(R (R Z1787 u3 3) u33 33),Z6440,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u115 Z2660 115),Z7794,(R u115 Z2660 115),(R u115 Z2660 115)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,Z5181,Z990,Z990⟩,⟨(R u115 Z1797 115),(R (R Z6450 u21 21) u85 85),(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨Z2672,Z7851,Z2672,Z2672⟩⟩,⟨⟨Z293,Z3813,Z293,Z293⟩,⟨(R u32 Z1221 32),Z5368,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),Z6745,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z2962⟩,⟨⟨Z518,Z4769,Z518,Z518⟩,⟨Z1406,Z5720,Z1406,Z1406⟩,⟨Z2240,Z7325,Z2240,Z2240⟩,Z3163⟩,⟨⟨(R u74 Z702 74),Z5040,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1559 96),Z6020,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2390 112),Z7566,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3639,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1034,Z5224,Z1034,Z1034⟩,⟨(R Z1867 u98 98),(R (R Z6477 u21 21) u85 85),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R Z2759 u50 50)⟩,⟨⟨(R Z322 u3 3),Z3852,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5459,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6828 u21 21) u85 85),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3009⟩,⟨⟨(R Z563 u67 67),Z4860,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5775,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z7386 u52 52),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3211⟩,⟨⟨Z746,Z5068,Z746,Z746⟩,⟨(R u96 Z1600 96),(R (R Z6122 u21 21) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z7628,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3684,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1137,Z5261,Z1137,Z1137⟩,⟨(R u34 Z1943 34),Z6528,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2801⟩,⟨⟨Z365,Z3870,Z365,Z365⟩,⟨(R u74 Z1341 74),Z5547,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u74 Z2166 74),(R (R Z6973 u21 21) u85 85),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3075⟩,⟨⟨Z627,Z4919,Z627,Z627⟩,⟨Z1485,Z5841,Z1485,Z1485⟩,⟨Z2327,(R (R Z7429 u21 21) u85 85),Z2327,Z2327⟩,Z3262⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5104,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z6274,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7667 u21 21) u52 52) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3454⟩⟩,⟨⟨⟨Z263,Z3739,Z263,Z263⟩,⟨Z1193,Z5291,Z1193,Z1193⟩,⟨Z2002,(R Z6672 u52 52),Z2002,Z2002⟩,(R Z2837 u117 117)⟩,⟨⟨(R u74 Z496 74),Z4717,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1381,Z5624,Z1381,Z1381⟩,⟨Z2218,Z7105,Z2218,Z2218⟩,Z3119⟩,⟨⟨Z658,Z4978,Z658,Z658⟩,⟨(R u32 Z1521 32),Z5943,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2352 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3323⟩,⟨⟨Z923,Z5147,Z923,Z923⟩,⟨(R u96 Z1657 96),(R Z6380 u52 52),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R (R Z7683 u21 21) u85 85),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u52 52),Z5186,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1818,(R (R Z6458 u21 21) u85 85),Z1818,Z1818⟩,(R u49 Z2682 49)⟩,⟨⟨Z297,Z3824,Z297,Z297⟩,⟨(R u96 Z1236 96),Z5380,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6787 u52 52),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2984⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4779,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1411,Z5743,Z1411,Z1411⟩,⟨(R u48 Z2247 48),(R (R Z7336 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3176⟩,⟨⟨(R u74 Z715 74),Z5053,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1572,Z6038,Z1572,Z1572⟩,⟨(R u48 Z2405 48),(R (R (R Z7572 u21 21) u52 52) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3378⟩⟩,⟨⟨⟨Z183,Z3645,Z183,Z183⟩,⟨Z1038,Z5234,Z1038,Z1038⟩,⟨(R u101 Z1899 101),(R (R Z6481 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2780⟩,⟨⟨Z346,Z3857,Z346,Z346⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5505,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2110,(R Z6872 u52 52),Z2110,Z2110⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z590,Z4864,Z590,Z590⟩,⟨(R u96 Z1450 96),Z5788,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R (R Z7399 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3233⟩,⟨⟨Z762,Z5072,Z762,Z762⟩,⟨(R u96 Z1604 96),Z6142,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),(R (R Z7638 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3704,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1142 u85 85),Z5265,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1958 101),Z6582,(R u101 Z1958 101),(R u101 Z1958 101)⟩,(R Z2810 u51 51)⟩,⟨⟨Z378,Z3876,Z378,Z378⟩,⟨(R u74 Z1349 74),Z5564,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2178 74),(R (R Z6978 u21 21) u85 85),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3081⟩,⟨⟨Z634,Z4926,Z634,Z634⟩,⟨Z1502,Z5852,Z1502,Z1502⟩,⟨(R u101 Z2332 101),(R (R Z7433 u21 21) u85 85),(R u101 Z2332 101),(R u101 Z2332 101)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5127,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z6286,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2477 112),(R (R Z7671 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3462⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3760,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1198 u85 85),Z5299,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2014 101),Z6692,(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R Z2865 u52 52)⟩,⟨⟨(R u74 Z500 74),Z4737,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1389,Z5666,Z1389,Z1389⟩,⟨Z2226,(R (R Z7111 u21 21) u85 85),Z2226,Z2226⟩,(R Z3126 u57 57)⟩,⟨⟨(R Z665 u73 73),Z5001,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1531 32),Z5966,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2362 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3327⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5151,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),(R (R Z6403 u21 21) u85 85),(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u115 (R u113 Z2613 113) 115),(R (R Z7687 u21 21) u85 85),(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z1019,Z5196,Z1019,Z1019⟩,⟨(R Z1843 u52 52),(R (R Z6466 u21 21) u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,Z2736⟩,⟨⟨Z308,Z3829,Z308,Z308⟩,⟨(R u96 Z1244 96),Z5397,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R (R Z6818 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R Z2993 u114 114) u121 121)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4793,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5749,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R (R Z7341 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3182⟩,⟨⟨Z736,Z5059,Z736,Z736⟩,⟨(R u32 Z1576 32),(R (R Z6054 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2409 48),(R (R Z7576 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3392⟩⟩,⟨⟨⟨Z187,Z3654,Z187,Z187⟩,⟨Z1095,Z5248,Z1095,Z1095⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R Z6488 u21 21) u85 85),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,(R (R Z2785 u114 114) u117 117)⟩,⟨⟨(R Z351 u67 67),Z3861,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1316,Z5529,Z1316,Z1316⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6889 u21 21) u85 85),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R u115 Z3034 115)⟩,⟨⟨Z600,Z4900,Z600,Z600⟩,⟨(R u96 Z1457 96),Z5816,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2305,Z7412,Z2305,Z2305⟩,Z3249⟩,⟨⟨Z768,Z5081,Z768,Z768⟩,⟨(R u96 Z1608 96),Z6160,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2461 48),(R (R Z7642 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3437⟩⟩,⟨⟨⟨Z247,Z3710,Z247,Z247⟩,⟨Z1148,Z5270,Z1148,Z1148⟩,⟨Z1977,(R Z6630 u52 52),Z1977,Z1977⟩,(R u115 Z2819 115)⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨Z1355,Z5574,Z1355,Z1355⟩,⟨Z2191,Z7055,Z2191,Z2191⟩,Z3101⟩,⟨⟨Z642,Z4932,Z642,Z642⟩,⟨Z1511,Z5865,Z1511,Z1511⟩,⟨Z2337,(R Z7475 u52 52),Z2337,Z2337⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5138,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1649 96),(R (R Z6304 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7675 u21 21) u52 52) u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3493⟩⟩,⟨⟨⟨Z277,Z3764,Z277,Z277⟩,⟨(R u32 Z1206 32),Z5304,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u101 Z2018 101),Z6712,(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z2878⟩,⟨⟨(R u74 Z504 74),Z4745,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1397,Z5686,Z1397,Z1397⟩,⟨Z2230,(R (R Z7115 u21 21) u85 85),Z2230,Z2230⟩,Z3141⟩,⟨⟨(R Z670 u73 73),Z5015,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1535 32),(R (R Z5983 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2376 112),(R Z7516 u52 52),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3335⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5160,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1765,Z6432,Z1765,Z1765⟩,⟨(R u115 (R u113 Z2617 113) 115),(R Z7719 u52 52),(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨Z161,Z3632,Z161,Z161⟩,⟨Z1028,Z5203,Z1028,Z1028⟩,⟨Z1863,(R (R (R Z6472 u21 21) u52 52) u85 85),Z1863,Z1863⟩,Z2748⟩,⟨⟨Z315,Z3842,Z315,Z315⟩,⟨Z1254,Z5413,Z1254,Z1254⟩,⟨(R u112 Z2073 112),(R (R Z6824 u21 21) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2998 u114 114)⟩,⟨⟨Z557,Z4843,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5764,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z7367,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3206⟩,⟨⟨Z740,Z5063,Z740,Z740⟩,⟨(R u32 Z1580 32),Z6092,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2429 112),Z7603,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3397⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3672,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1119 u21 21),Z5257,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R Z6492 u21 21) u85 85),(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,Z2790⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1335,Z5540,Z1335,Z1335⟩,⟨(R u34 Z2141 34),(R (R Z6934 u21 21) u85 85),(R u34 Z2141 34),(R u34 Z2141 34)⟩,Z3044⟩,⟨⟨Z618,Z4910,Z618,Z618⟩,⟨Z1473,Z5833,Z1473,Z1473⟩,⟨(R Z2316 u37 37),(R (R Z7423 u21 21) u85 85),(R Z2316 u37 37),(R Z2316 u37 37)⟩,Z3253⟩,⟨⟨Z774,Z5091,Z774,Z774⟩,⟨(R u32 Z1632 32),(R (R Z6248 u21 21) u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2468 48),(R (R Z7656 u21 21) u85 85),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3446⟩⟩,⟨⟨⟨Z256,Z3722,Z256,Z256⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨Z1996,(R Z6660 u52 52),Z1996,Z1996⟩,Z2823⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,⟨Z1374,Z5585,Z1374,Z1374⟩,⟨Z2209,Z7069,Z2209,Z2209⟩,Z3107⟩,⟨⟨Z648,Z4938,Z648,Z648⟩,⟨(R Z1516 u85 85),Z5879,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u101 Z2341 101),Z7497,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3319⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5143,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1653 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2485 112),(R (R Z7679 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3500⟩⟩,⟨⟨⟨Z287,Z3771,Z287,Z287⟩,⟨(R u32 Z1215 32),Z5312,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),Z6733,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z2892⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4757,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1401,Z5704,Z1401,Z1401⟩,⟨Z2236,(R (R Z7295 u21 21) u85 85),Z2236,Z2236⟩,(R Z3155 u117 117)⟩,⟨⟨(R Z692 u10 10),Z5029,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1549 96),(R Z6008 u52 52),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2386 112),Z7537,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3351⟩,⟨⟨(R u115 Z971 115),Z5173,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6444,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2661 115),(R Z7819 u52 52),(R u115 Z2661 115),(R u115 Z2661 115)⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3579,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z991,Z5183,Z991,Z991⟩,⟨(R u115 Z1799 115),(R (R Z6451 u21 21) u85 85),(R u115 Z1799 115),(R u115 Z1799 115)⟩,Z2673⟩,⟨⟨Z294,Z3820,Z294,Z294⟩,⟨(R u96 Z1229 96),Z5374,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z6746,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z519,Z4773,Z519,Z519⟩,⟨Z1408,Z5727,Z1408,Z1408⟩,⟨Z2241,Z7330,Z2241,Z2241⟩,Z3166⟩,⟨⟨(R u74 Z703 74),Z5043,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1560 96),Z6022,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R (R Z7567 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3359⟩⟩,⟨⟨⟨Z178,Z3641,Z178,Z178⟩,⟨Z1035,Z5225,Z1035,Z1035⟩,⟨(R Z1868 u98 98),(R (R Z6478 u21 21) u85 85),(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2774⟩,⟨⟨(R Z323 u3 3),Z3854,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1281,Z5480,Z1281,Z1281⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6833 u52 52),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3018⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4861,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5777,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),Z7393,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3222⟩,⟨⟨Z748,Z5069,Z748,Z748⟩,⟨(R u96 Z1601 96),(R (R Z6123 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),(R (R Z7634 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3697,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1138,Z5262,Z1138,Z1138⟩,⟨(R Z1948 u37 37),Z6574,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2802⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨Z1342,Z5558,Z1342,Z1342⟩,⟨Z2168,(R (R Z6975 u21 21) u85 85),Z2168,Z2168⟩,(R Z3077 u52 52)⟩,⟨⟨Z628,Z4921,Z628,Z628⟩,⟨(R Z1490 u21 21),Z5842,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2328,(R (R Z7430 u21 21) u85 85),Z2328,Z2328⟩,Z3264⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5110,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z6278,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2474 112),(R (R Z7668 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3455⟩⟩,⟨⟨⟨Z267,Z3756,Z267,Z267⟩,⟨(R Z1195 u85 85),Z5292,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2004 101),Z6680,(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z2840⟩,⟨⟨(R u74 Z497 74),Z4729,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1383,Z5649,Z1383,Z1383⟩,⟨Z2219,Z7106,Z2219,Z2219⟩,Z3120⟩,⟨⟨Z659,Z4992,Z659,Z659⟩,⟨(R u32 Z1522 32),Z5951,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3324⟩,⟨⟨Z926,Z5148,Z926,Z926⟩,⟨(R u96 Z1658 96),Z6384,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R (R Z7684 u21 21) u85 85),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3614,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1016,Z5188,Z1016,Z1016⟩,⟨(R u34 Z1819 34),(R (R Z6459 u21 21) u85 85),(R u34 Z1819 34),(R u34 Z1819 34)⟩,(R u49 Z2686 49)⟩,⟨⟨Z298,Z3825,Z298,Z298⟩,⟨(R u96 Z1238 96),Z5389,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R (R Z6794 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2985⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4785,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1412,Z5744,Z1412,Z1412⟩,⟨(R u48 Z2248 48),(R (R (R Z7337 u21 21) u52 52) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3179⟩,⟨⟨Z721,Z5056,Z721,Z721⟩,⟨(R u32 Z1573 32),Z6040,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2406 48),(R (R Z7573 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3380⟩⟩,⟨⟨⟨Z184,Z3647,Z184,Z184⟩,⟨Z1039,Z5236,Z1039,Z1039⟩,⟨(R u101 Z1901 101),(R (R Z6484 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z2781 u114 114) u117 117)⟩,⟨⟨(R Z347 u67 67),Z3858,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1307,Z5508,Z1307,Z1307⟩,⟨(R (R Z2130 u97 97) u121 121),Z6876,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,(R u115 Z3030 115)⟩,⟨⟨(R Z591 u10 10),Z4875,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1451 96),Z5801,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2292,Z7402,Z2292,Z2292⟩,Z3234⟩,⟨⟨Z763,Z5077,Z763,Z763⟩,⟨(R u96 Z1605 96),(R Z6146 u52 52),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),(R (R Z7639 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3706,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1143 u85 85),Z5266,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1959 101),Z6584,(R u101 Z1959 101),(R u101 Z1959 101)⟩,(R Z2812 u51 51)⟩,⟨⟨Z379,Z3877,Z379,Z379⟩,⟨(R u74 Z1350 74),Z5565,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2181 74),(R (R Z6979 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3092⟩,⟨⟨Z638,Z4927,Z638,Z638⟩,⟨Z1504,Z5858,Z1504,Z1504⟩,⟨Z2333,(R Z7438 u52 52),Z2333,Z2333⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5132,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z6288,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2478 112),(R (R Z7672 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3465⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3761,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1199,Z5301,Z1199,Z1199⟩,⟨(R u101 Z2015 101),Z6704,(R u101 Z2015 101),(R u101 Z2015 101)⟩,(R Z2866 u52 52)⟩,⟨⟨(R u74 Z501 74),Z4741,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1390,Z5671,Z1390,Z1390⟩,⟨Z2227,(R (R (R Z7112 u21 21) u52 52) u85 85),Z2227,Z2227⟩,(R Z3127 u57 57)⟩,⟨⟨(R Z666 u73 73),Z5007,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1532 32),Z5978,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2363 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3328⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5152,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R Z6404 u21 21) u85 85),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u115 (R u113 Z2614 113) 115),Z7698,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨Z158,Z3618,Z158,Z158⟩,⟨Z1021,Z5197,Z1021,Z1021⟩,⟨Z1851,(R (R Z6468 u21 21) u85 85),Z1851,Z1851⟩,Z2742⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R u96 Z1245 96),Z5401,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R (R Z6820 u21 21) u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2994 u114 114) u121 121)⟩,⟨⟨Z544,Z4797,Z544,Z544⟩,⟨(R u32 Z1420 32),Z5752,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R (R Z7342 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3184⟩,⟨⟨Z737,Z5060,Z737,Z737⟩,⟨(R u32 Z1577 32),(R Z6078 u52 52),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2410 48),(R (R Z7577 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3393⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3656,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1107,Z5250,Z1107,Z1107⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z6489 u21 21) u85 85),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,(R Z2786 u114 114)⟩,⟨⟨(R Z352 u67 67),Z3862,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1325,Z5531,Z1325,Z1325⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6892,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3035⟩,⟨⟨(R u74 Z605 74),Z4903,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1458 96),Z5819,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2308,Z7414,Z2308,Z2308⟩,Z3250⟩,⟨⟨Z771,Z5082,Z771,Z771⟩,⟨(R u32 Z1627 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R (R Z7653 u21 21) u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3439⟩⟩,⟨⟨⟨Z249,Z3713,Z249,Z249⟩,⟨Z1154,Z5271,Z1154,Z1154⟩,⟨Z1984,Z6640,Z1984,Z1984⟩,(R u115 Z2820 115)⟩,⟨⟨Z391,Z3881,Z391,Z391⟩,⟨Z1360,Z5575,Z1360,Z1360⟩,⟨Z2203,(R (R Z7056 u21 21) u85 85),Z2203,Z2203⟩,Z3103⟩,⟨⟨(R Z644 u9 9),Z4934,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1513 u85 85),Z5870,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u101 Z2338 101),(R Z7477 u52 52),(R u101 Z2338 101),(R u101 Z2338 101)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5139,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1650 96),Z6308,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z7676 u21 21) u52 52) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3495⟩⟩,⟨⟨⟨Z281,Z3765,Z281,Z281⟩,⟨(R u32 Z1209 32),Z5305,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2019 101),(R (R Z6719 u21 21) u85 85),(R u101 Z2019 101),(R u101 Z2019 101)⟩,Z2879⟩,⟨⟨(R u74 Z505 74),Z4749,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1398,Z5692,Z1398,Z1398⟩,⟨Z2231,(R (R Z7116 u21 21) u85 85),Z2231,Z2231⟩,Z3147⟩,⟨⟨Z671,Z5017,Z671,Z671⟩,⟨(R u96 Z1546 96),(R (R Z5984 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2377 112),Z7532,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3337⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5164,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1770,Z6434,Z1770,Z1770⟩,⟨(R u115 Z2626 115),(R Z7776 u52 52),(R u115 Z2626 115),(R u115 Z2626 115)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3633,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1029,Z5211,Z1029,Z1029⟩,⟨Z1864,(R (R Z6473 u21 21) u85 85),Z1864,Z1864⟩,Z2749⟩,⟨⟨Z316,Z3843,Z316,Z316⟩,⟨Z1255,Z5414,Z1255,Z1255⟩,⟨(R u112 Z2074 112),(R (R Z6825 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2999⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4848,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5768,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z7377 u52 52),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3207⟩,⟨⟨Z741,Z5064,Z741,Z741⟩,⟨(R u32 Z1581 32),Z6112,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2430 112),(R Z7612 u52 52),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3399⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3675,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1121,Z5258,Z1121,Z1121⟩,⟨Z1924,(R Z6510 u52 52),Z1924,Z1924⟩,Z2795⟩,⟨⟨Z357,Z3867,Z357,Z357⟩,⟨(R u74 Z1336 74),Z5541,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u34 Z2144 34),(R (R Z6947 u21 21) u85 85),(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R u115 Z3045 115)⟩,⟨⟨Z620,Z4914,Z620,Z620⟩,⟨Z1476,Z5834,Z1476,Z1476⟩,⟨(R Z2317 u37 37),(R (R Z7425 u21 21) u85 85),(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3258⟩,⟨⟨Z775,Z5097,Z775,Z775⟩,⟨(R u32 Z1633 32),Z6258,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2469 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3447⟩⟩,⟨⟨⟨Z257,Z3724,Z257,Z257⟩,⟨(R Z1172 u21 21),Z5284,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1997,(R Z6664 u52 52),Z1997,Z1997⟩,(R u115 Z2830 115)⟩,⟨⟨Z403,Z3886,Z403,Z403⟩,⟨Z1375,Z5586,Z1375,Z1375⟩,⟨Z2212,(R (R Z7070 u21 21) u85 85),Z2212,Z2212⟩,Z3108⟩,⟨⟨Z652,Z4940,Z652,Z652⟩,⟨(R Z1517 u85 85),Z5883,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2344,Z7499,Z2344,Z2344⟩,Z3320⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5144,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1654 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2487 112),(R (R Z7680 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3501⟩⟩,⟨⟨⟨Z288,Z3773,Z288,Z288⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R (R Z6736 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2946⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4758,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1402,Z5706,Z1402,Z1402⟩,⟨Z2237,(R (R Z7308 u21 21) u85 85),Z2237,Z2237⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R Z694 u10 10),Z5032,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1556 96),Z6012,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2387 112),Z7538,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3352⟩,⟨⟨(R u115 Z980 115),Z5174,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6446,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u115 Z2663 115),(R Z7838 u52 52),(R u115 Z2663 115),(R u115 Z2663 115)⟩,Z3561⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30599 ok30599)
