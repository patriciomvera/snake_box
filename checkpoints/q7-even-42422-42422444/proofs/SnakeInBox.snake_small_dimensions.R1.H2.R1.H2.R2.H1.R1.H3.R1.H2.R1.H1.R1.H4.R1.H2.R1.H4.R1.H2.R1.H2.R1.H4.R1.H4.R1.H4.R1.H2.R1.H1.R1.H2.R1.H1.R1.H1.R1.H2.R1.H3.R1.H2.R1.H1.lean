import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s17217 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 1062957274266173508) (lf 2113542) (lf 2113542)) (lf 16443220149) (lf 999920078253867210) (lf 3318163)) (node (node (lf 113811198697611) (lf 9224281854147646013476) (lf 113811198697611) (lf 113811198697611)) (lf 17114325167) (lf 909383) (lf 9371756731943835041836)) (node (node (lf 1351717) (lf 9224480015829785559082) (lf 1351717) (lf 1351717)) (lf 8043708269824413548682) (lf 8523817079) (lf 74774173515784)) (node (node (lf 95119232770189) (lf 1098993765584846930) (lf 95119232770189) (lf 95119232770189)) (lf 120410953392339) (lf 3195139) (lf 7231862345302922264590))) (node (node (node (lf 2617368583) (lf 1098989369820086346) (lf 2617368583) (lf 2617368583)) (lf 105015642742935) (lf 14832803997) (lf 3375481)) (node (node (lf 7674638256168252850312) (lf 882796793812254758) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1663171) (lf 1126029664986939562) (lf 17248206952)) (node (node (lf 25841275035655) (lf 1126007667170279492) (lf 25841275035655) (lf 25841275035655)) (lf 130305886871749) (lf 1702429936633724986) (lf 1107967981101432844)) (node (node (lf 1433647) (lf 9224480056511715786868) (lf 1433647) (lf 1433647)) (lf 1098999269854716114) (lf 3178773) (lf 891790798927478798))) (node (node (node (lf 900812294115631236) (lf 134150485868654) (lf 900812294115631236) (lf 900812294115631236)) (lf 16711622809) (lf 17114587343) (lf 878300894926897196)) (node (node (lf 819742003801809042) (lf 1125991174495862822) (lf 819742003801809042) (lf 819742003801809042)) (lf 5839069255) (lf 1974385) (lf 675618018558066696)) (node (node (lf 92919941079177) (lf 1098987168515031110) (lf 92919941079177) (lf 92919941079177)) (lf 114912858300559) (lf 139105067245789) (lf 882782500161093644)) (node (lf 855780147877691534) (lf 9076798002144061571222) (lf 3457321) (lf 1062927584767868942))) (node (node (node (lf 7526974222789667537028) (lf 7453250307880231714852) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16980091067) (lf 1876163) (lf 7600833264370896437278)) (node (node (lf 761885) (lf 909820590599782442) (lf 761885) (lf 761885)) (lf 119310502125765) (lf 2056435) (lf 9076545756577952743432)) (node (node (lf 837765199746654346) (lf 1107996566927245386) (lf 837765199746654346) (lf 837765199746654346)) (lf 14027448525) (lf 115457138711704186097745982) (lf 1107962482066784268)) (node (lf 12550840467) (lf 16711885013) (lf 3342663) (lf 91269532287014)))) (node (node (node (node (lf 1204363) (lf 1126007669049475140) (lf 1204363) (lf 1204363)) (lf 1098981675520925860) (lf 1126021967331868874) (lf 3490145)) (node (node (lf 927837190414786698) (lf 90167336304676) (lf 927837190414786698) (lf 927837190414786698)) (lf 1564857) (lf 581671) (lf 9298113875234985246772)) (node (node (lf 160532187676709) (lf 7748542345840383574084) (lf 160532187676709) (lf 160532187676709)) (lf 1679437) (lf 1144050661371822262) (lf 1098953083654619144)) (node (node (lf 97318390243469) (lf 1099008059235991656) (lf 97318390243469) (lf 97318390243469)) (lf 8929206034056095482002) (lf 3293443) (lf 747675610851360782))) (node (node (node (lf 13745036271623) (lf 1062964970847567954) (lf 13745036271623) (lf 13745036271623)) (lf 3825639449) (lf 6376087631) (lf 3187075)) (node (node (lf 1728659) (lf 7748542329347709157414) (lf 1728659) (lf 1728659)) (lf 1459212463857270853) (lf 139104396091597) (lf 91270270533670)) (node (node (lf 100617059377319) (lf 9224480030123436720196) (lf 100617059377319) (lf 100617059377319)) (lf 130306155323589) (lf 139105067032763) (lf 738667312084975628)) (node (lf 61026049810447) (lf 1761367) (lf 3408153) (lf 909805197436993550))) (node (node (node (lf 11476770955) (lf 1126035156840169590) (lf 11476770955) (lf 11476770955)) (lf 16845873339) (lf 1056861) (lf 9298140877041540218896)) (node (node (lf 963870386419851410) (lf 1125991174495911974) (lf 963870386419851410) (lf 963870386419851410)) (lf 12027664488512367419398) (lf 111225898279994892218925104) (lf 738672811387944968)) (node (node (lf 828759099802173576) (lf 9224434995226674561094) (lf 828759099802173576) (lf 828759099802173576)) (lf 122609439694991) (lf 139105067049149) (lf 891789699415851020)) (node (lf 11879702701) (lf 5973401685) (lf 3309867) (lf 747687708163620900))) (node (node (node (lf 7527046286980976582788) (lf 7453367401470543560740) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12684992669) (lf 16443613413) (lf 6641602578033813061672)) (node (node (lf 10551960982613844549646) (lf 945849387618811946) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 972891882211819656) (lf 1675405039931916340) (lf 7305793433487435923464)) (node (node (lf 1053944579064422538) (lf 1098989367538335818) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 14027432137) (lf 9445881521099733975230) (lf 1125976880844750860)) (node (lf 16308953235) (lf 16711884953) (lf 3244363) (lf 1125991176375058470)))) (node (node (node (node (lf 9463472261) (lf 1062958373777801286) (lf 9463472261) (lf 9463472261)) (lf 101717107859607) (lf 6241820701) (lf 3457393)) (node (node (lf 9346855575561) (lf 1098968476817408036) (lf 9346855575561) (lf 9346855575561)) (lf 1548465) (lf 62129453998121) (lf 7896161328929044070458)) (node (node (lf 99517145063557) (lf 9224281871739832057924) (lf 99517145063557) (lf 99517145063557)) (lf 59928551710733) (lf 66528440393833) (lf 6051171644292049518604)) (node (node (lf 130304812884133) (lf 137447141654632) (lf 130304812884133) (lf 130304812884133)) (lf 5704933445) (lf 3449251) (lf 8707628892800135020558))) (node (node (node (lf 110510650499205) (lf 1126015365630869586) (lf 110510650499205) (lf 110510650499205)) (lf 12416639145) (lf 6375989279) (lf 3309947)) (node (node (lf 151738242007064) (lf 8707809049979369701414) (lf 151738242007064) (lf 151738242007064)) (lf 125908377215173) (lf 8855504637150434525356) (lf 10805428328)) (node (node (lf 12215238823) (lf 9002920943954426413126) (lf 12215238823) (lf 12215238823)) (lf 130306960629901) (lf 9372081034555501134010) (lf 747674510937079820)) (node (lf 105015105904807) (lf 12618104422856315822150) (lf 3326235) (lf 945833994456023054))) (node (node (node (lf 13624500363) (lf 747687705076613156) (lf 13624500363) (lf 13624500363)) (lf 138001528610987) (lf 1827025) (lf 6641602569237720039448)) (node (node (lf 972878685320454280) (lf 9002893906963499352106) (lf 972878685320454280) (lf 972878685320454280)) (lf 117661570228418) (lf 1153054011597390000) (lf 82472499740680)) (node (node (lf 163831125213227) (lf 9224480031222948347974) (lf 163831125213227) (lf 163831125213227)) (lf 999913480378728590) (lf 9445872513900345000124) (lf 909804097522712588)) (node (lf 11879686313) (lf 8120901705) (lf 3350935) (lf 90170020659236))) (node (node (node (lf 43433863553039) (lf 9224254832549881741348) (lf 43433863553039) (lf 43433863553039)) (lf 4228243487) (lf 16443547813) (lf 7379508371979579588652)) (node (node (lf 270367) (lf 1098971775352242218) (lf 270367) (lf 270367)) (lf 181424653697099) (lf 136905641205941) (lf 9002902895471056437256)) (node (node (lf 24741897609229) (lf 9224471026222716846154) (lf 24741897609229) (lf 24741897609229)) (lf 14027399313) (lf 1056893) (lf 882787999866716174)) (node (lf 133053122248850) (lf 8255135827) (lf 3457359) (lf 93468555542570)))) (node (node (node (node (lf 13221601413) (lf 945866982489210954) (lf 13221601413) (lf 13221601413)) (lf 16577454263) (lf 14832853197) (lf 3277173)) (node (node (lf 97316510998665) (lf 765703203097755686) (lf 97316510998665) (lf 97316510998665)) (lf 1450145) (lf 15906726059) (lf 630578723279699976)) (node (node (lf 1026915284316102788) (lf 1062957271447568452) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 100344237589254090412032012) (lf 1153058410315055288) (lf 891795198987255820)) (node (node (lf 8707655931444491223180) (lf 1126029657402884204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 134704738771141) (lf 3211529) (lf 882783599672721422))) (node (node (node (lf 110512261177481) (lf 135249997512808) (lf 110512261177481) (lf 110512261177481)) (lf 12416622745) (lf 14967070879) (lf 3359103)) (node (node (lf 118208171548823) (lf 1062940778773151782) (lf 118208171548823) (lf 118208171548823)) (lf 8412670170696942895236) (lf 8523751535) (lf 141303753916526)) (node (node (lf 57727112224777) (lf 9076743949046417866822) (lf 57727112224777) (lf 57727112224777)) (lf 43435743043599) (lf 68727732084845) (lf 7305676342096147333132)) (node (lf 855780697969082534) (lf 135804116164807) (lf 3260709) (lf 78072708399118))) (node (node (node (lf 1207006484530167821) (lf 9076545771971115532324) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 8389107741) (lf 1712289) (lf 8855211860285916020764)) (node (node (lf 155037179789342) (lf 891806192090267690) (lf 155037179789342) (lf 155037179789342)) (lf 99135164195684672269221896) (lf 16846348531) (lf 6125057697579801018376)) (node (node (lf 129205167038635) (lf 9076743951245441122378) (lf 129205167038635) (lf 129205167038635)) (lf 5436465229) (lf 69827243729007) (lf 9076743917160580661260)) (node (lf 16174686377) (lf 14564384969) (lf 3227973) (lf 1125990076863430692))) (node (node (node (lf 113810124972175) (lf 7748542328248197529636) (lf 113810124972175) (lf 113810124972175)) (lf 12819292335) (lf 974953) (lf 7896017206044386557996)) (node (node (lf 1319071) (lf 1107978974741250090) (lf 1319071) (lf 1319071)) (lf 113813212455051) (lf 9298276040563618513076) (lf 945830695518486536)) (node (node (lf 59926403915789) (lf 1098993765584797778) (lf 59926403915789) (lf 59926403915789)) (lf 1522266157846528083) (lf 2105597) (lf 82472902443022)) (node (lf 7852171301) (lf 138003676356819) (lf 3293523) (lf 891820488425783364))))) (node (node (node (node (node (lf 1138821) (lf 107762206752836) (lf 1138821) (lf 1138821)) (lf 16443154597) (lf 1126021967399051474) (lf 3375457)) (node (node (lf 113811198828687) (lf 945846088681275428) (lf 113811198828687) (lf 113811198828687)) (lf 17114325151) (lf 909351) (lf 8043591159733843034158)) (node (node (lf 1315079681447624741) (lf 891820485338775620) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 8634004080183119200394) (lf 69827109511255) (lf 1098953083654569992)) (node (node (lf 130303739125925) (lf 1108000964973805650) (lf 130303739125925) (lf 130303739125925)) (lf 8043744303020015894674) (lf 3227907) (lf 7453223274187839537166))) (node (node (node (lf 4764852231) (lf 1107996569074843722) (lf 4764852231) (lf 4764852231)) (lf 135802505322663) (lf 16980353229) (lf 3424633)) (node (node (lf 7674638256168252833928) (lf 9002893904764476096550) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1728707) (lf 1941613) (lf 10805756014)) (node (node (lf 2751782919) (lf 1098986069003452484) (lf 2751782919) (lf 2751782919)) (lf 112713566560397) (lf 140204713140443) (lf 1125982379610947596)) (node (lf 34637770743847) (lf 1098997070630109380) (lf 3277077) (lf 9002902898769591320590))) (node (node (node (lf 900812294652502148) (lf 135249997512814) (lf 900812294652502148) (lf 900812294652502148)) (lf 1531963) (lf 14966972575) (lf 6641602564839673528336)) (node (node (lf 963857191877664914) (lf 1062940778907402278) (lf 963857191877664914) (lf 963857191877664914)) (lf 4899528711) (lf 62129856946281) (lf 7231763262812585050120)) (node (node (lf 101716168335497) (lf 1107994367903989830) (lf 101716168335497) (lf 101716168335497)) (lf 114912858267791) (lf 139105067245757) (lf 9076680866765797359628)) (node (lf 7583703087) (lf 9076770979996205891734) (lf 3162411) (lf 1098956382189502478))) (node (node (node (lf 7527046280383705464964) (lf 7748398213060121411620) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12685058221) (lf 1990891) (lf 8043564129339985739806)) (node (node (lf 103364831715468) (lf 9076707904856236048426) (lf 103364831715468) (lf 103364831715468)) (lf 110514274869385) (lf 1990867) (lf 765686710423339016)) (node (node (lf 1053944579064430763) (lf 1126010965705162826) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14027448521) (lf 115457138711701987074490430) (lf 1062926485256241164)) (node (lf 16308936851) (lf 14564368537) (lf 3457353) (lf 1062940781591756838)))) (node (node (node (node (lf 1597579) (lf 909835986446925894) (lf 1597579) (lf 1597579)) (lf 1499191) (lf 1810525) (lf 3539297)) (node (node (lf 927837191354318991) (lf 1107975676206317604) (lf 927837191354318991) (lf 927837191354318991)) (lf 1564849) (lf 8121098345) (lf 9371900851529957670964)) (node (node (lf 99517413531813) (lf 909834883848290372) (lf 99517413531813) (lf 99517413531813)) (lf 44535388921925) (lf 1117028513516011702) (lf 1107960283043577864)) (node (node (lf 130304007577765) (lf 1108015258624950376) (lf 130304007577765) (lf 130304007577765)) (lf 1744981) (lf 3318163) (lf 9076545759876487626766))) (node (node (node (lf 22541666164743) (lf 115458788147282) (lf 22541666164743) (lf 22541666164743)) (lf 3825541145) (lf 6376054863) (lf 3219847)) (node (node (lf 3557007385) (lf 909818391173873702) (lf 3557007385) (lf 3557007385)) (lf 178125984563269) (lf 139104127393965) (lf 141298385141798)) (node (node (lf 100067236446375) (lf 7748542346939895201862) (lf 100067236446375) (lf 100067236446375)) (lf 130306155323533) (lf 140204578791611) (lf 9076536751577721241612)) (node (lf 91277957943850287122137102) (lf 65426781003847) (lf 3473689) (lf 9002920913168100835342))) (node (node (node (lf 13624254603) (lf 7231871364596804927524) (lf 13624254603) (lf 13624254603)) (lf 138001394393259) (lf 106390194915959185433296928) (lf 9371927853336512643088)) (node (node (lf 10330573028833030774792) (lf 7748515309948968140842) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 963883583378350274) (lf 140753663525072) (lf 747680010642702344)) (node (node (lf 828759099802157192) (lf 1107994367904038982) (lf 828759099802157192) (lf 828759099802157192)) (lf 122609439662223) (lf 139104664527037) (lf 9002902897670079692812)) (node (lf 11879702697) (lf 5973401673) (lf 3326251) (lf 765702106673135652))) (node (node (node (lf 1171471) (lf 882795693897973796) (lf 1171471) (lf 1171471)) (lf 16980091053) (lf 15906676933) (lf 6641611587432091074604)) (node (node (lf 999903581619609750) (lf 9002956957358282653738) (lf 999903581619609750) (lf 999903581619609750)) (lf 972891882211803272) (lf 1675407238955171892) (lf 882780301137838088)) (node (node (lf 1417261) (lf 1107996566927294538) (lf 1417261) (lf 1417261)) (lf 16174948557) (lf 1153061709118423230) (lf 9224470992137856385036)) (node (lf 16308986003) (lf 1794139) (lf 3293515) (lf 882798995519864874)))) (node (node (node (node (lf 11074084997) (lf 108861718380614) (lf 11074084997) (lf 11074084997)) (lf 135802102669479) (lf 6241755165) (lf 3482023)) (node (node (lf 82209907356971112272592904) (lf 1107975676206366756) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1548449) (lf 66527500509225) (lf 8855419042361449857082)) (node (node (lf 99517413499013) (lf 8707809066472044118084) (lf 99517413499013) (lf 99517413499013)) (lf 44535388872717) (lf 113643749955258445950943320) (lf 6272532573176966791180)) (node (node (lf 130303739076749) (lf 1108019656671527016) (lf 130303739076749) (lf 130303739076749)) (lf 7852433491) (lf 3482023) (lf 7453367389375915655182))) (node (node (node (lf 92919001325701) (lf 129752439292008) (lf 92919001325701) (lf 92919001325701)) (lf 12416639129) (lf 14967070935) (lf 3342715)) (node (node (lf 151738242203672) (lf 945847188595556390) (lf 151738242203672) (lf 151738242203672)) (lf 8412670172896167502018) (lf 9298240007368015970476) (lf 17247879272)) (node (node (lf 1384489) (lf 9224281872839343685702) (lf 1384489) (lf 1384489)) (lf 1695823) (lf 9298289549712696230074) (lf 8707610877302113878028)) (node (lf 96218744414351) (lf 119311441748167) (lf 3359007) (lf 9076743918260092289038))) (node (node (node (lf 909820592747806859) (lf 8707610890496253411364) (lf 909820592747806859) (lf 909820592747806859)) (lf 16845856939) (lf 1810649) (lf 7822194189957278826520)) (node (node (lf 3959676957) (lf 9076680883258471776298) (lf 3959676957) (lf 3959676957)) (lf 1646665) (lf 16577896691) (lf 1062931984559210504)) (node (node (lf 163831125229611) (lf 945866979402203210) (lf 163831125229611) (lf 163831125229611)) (lf 999913480378695822) (lf 9445872513899808129212) (lf 945832894541742092)) (node (lf 11879686289) (lf 5973286937) (lf 3440961) (lf 1062939682080129060))) (node (node (node (lf 9961593105863934074886) (lf 891802893152731172) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819325111) (lf 15369543845) (lf 7527082324569524437036)) (node (node (lf 270365) (lf 1107978974741200938) (lf 270365) (lf 270365)) (lf 181425459003467) (lf 139104664461525) (lf 9224263824355973709832)) (node (node (lf 59926403964965) (lf 9224480033421971603530) (lf 59926403964965) (lf 59926403964965)) (lf 16174948497) (lf 1056889) (lf 909809597630988302)) (node (lf 133053390684306) (lf 8255135819) (lf 3162451) (lf 1062942980615012394)))) (node (node (node (node (lf 13221798021) (lf 111060741587018) (lf 13221798021) (lf 13221798021)) (lf 12282290327) (lf 16980353243) (lf 3309941)) (node (node (lf 6493974569610265067656) (lf 765703203500408870) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9445588753034933305504) (lf 16846250187) (lf 882782501436162060)) (node (node (lf 1026919682362613892) (lf 107759522349124) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 130306155323595) (lf 1153058410180837560) (lf 945838394515800076)) (node (node (lf 8707709976289488486540) (lf 1108019656671527022) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 134705007206597) (lf 3326221) (lf 9076680867865308987406))) (node (node (node (lf 110512261243017) (lf 129752439308396) (lf 110512261243017) (lf 110512261243017)) (lf 16711622837) (lf 14967038159) (lf 3383707)) (node (node (lf 118209782161559) (lf 91266847932454) (lf 118209782161559) (lf 118209782161559)) (lf 8412670172895966150788) (lf 69826572574799) (lf 675616919046422536)) (node (node (lf 89464347826477860678582280) (lf 9224317901636362715206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 61028197556239) (lf 114852675792889672121417788) (lf 765688909849247756)) (node (lf 792729753094504590) (lf 118211661586583) (lf 3309861) (lf 1098956382189453326))) (node (node (node (lf 112709673787531) (lf 9224119724561060380708) (lf 112709673787531) (lf 112709673787531)) (lf 12685107381) (lf 9445732885817342951584) (lf 7896161312436369653788)) (node (node (lf 1286173) (lf 9002902914162754109482) (lf 1286173) (lf 1286173)) (lf 99135754527527676485877768) (lf 16577880275) (lf 7748380183268449107976)) (node (node (lf 129204227498123) (lf 1062960569982451786) (lf 129204227498123) (lf 129204227498123)) (lf 5436465225) (lf 69827243663455) (lf 1062926485121990668)) (node (lf 12550856885) (lf 16711885015) (lf 3260741) (lf 765703206184763430))) (node (node (node (lf 113811198713999) (lf 909817291662245924) (lf 113811198713999) (lf 113811198713999)) (lf 12819292319) (lf 860231) (lf 8043591158634331406380)) (node (node (lf 1319069) (lf 1125993373519167530) (lf 1319069) (lf 1319069)) (lf 129207314784459) (lf 9150688575524852891828) (lf 945830695921139720)) (node (node (lf 90673421238059478307651596) (lf 1108000964973756498) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 185823237144659) (lf 2105593) (lf 1098960781980893198)) (node (lf 12416622757) (lf 138003676356811) (lf 3342675) (lf 909834886935298116))))) (node (node (node (node (node (lf 1204357) (lf 1098986071285203012) (lf 1204357) (lf 1204357)) (lf 134702591025317) (lf 1126021967399051466) (lf 3440993)) (node (node (lf 783713206245908618) (lf 945846089083928612) (lf 783713206245908618) (lf 783713206245908618)) (lf 96718788214909369626001440) (lf 974919) (lf 8043735278220454035508)) (node (node (lf 160531650773029) (lf 891820485741428804) (lf 160531650773029) (lf 160531650773029)) (lf 8634058123378647646346) (lf 8121147479) (lf 1107960283043528712)) (node (node (lf 103915460059277) (lf 1126015363751723090) (lf 103915460059277) (lf 103915460059277)) (lf 8929188018558074372242) (lf 3252619) (lf 8707601871202370748430))) (node (node (node (lf 4765048839) (lf 1126010967584358474) (lf 4765048839) (lf 4765048839)) (lf 135801968320663) (lf 14832738461) (lf 3473785)) (node (node (lf 1237139) (lf 891803992664358950) (lf 1237139) (lf 1237139)) (lf 1613893) (lf 68726792233005) (lf 91270270484518)) (node (node (lf 3154436103) (lf 1107993268392411204) (lf 3154436103) (lf 3154436103)) (lf 121509793849485) (lf 140204713140411) (lf 6125057699778824273932)) (node (lf 25841409253391) (lf 1098999269653364932) (lf 3293461) (lf 7748542316153569624078))) (node (node (node (lf 900812294652559497) (lf 137449020801134) (lf 900812294652559497) (lf 900812294652559497)) (lf 8254873643) (lf 17114587295) (lf 8043591143241168617488)) (node (node (lf 963870386017198226) (lf 1098969576329035814) (lf 963870386017198226) (lf 963870386017198226)) (lf 47834057990151) (lf 111225898279995991999184976) (lf 639585921259388936)) (node (node (lf 97318121808009) (lf 1062958371093446726) (lf 97318121808009) (lf 97318121808009)) (lf 122609439695047) (lf 139105067180253) (lf 891789699013197836)) (node (lf 3288703017) (lf 9076798001593970114710) (lf 3244331) (lf 1107963581578461198))) (node (node (node (lf 7527046286980976582794) (lf 765702103988781092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 12685058205) (lf 1925315) (lf 8043591150937750011934)) (node (node (lf 120958896832669) (lf 945849387216158762) (lf 120958896832669) (lf 120958896832669)) (lf 119310502125705) (lf 2007157) (lf 9002776794681489833992)) (node (node (lf 1053937981860438154) (lf 1062960570116702282) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 16174948559) (lf 1153061709118619870) (lf 1098955282677874700)) (node (lf 12550856851) (lf 16711885001) (lf 3539273) (lf 91269532336166)))) (node (node (node (node (lf 1597587) (lf 945864783465955398) (lf 1597587) (lf 1597587)) (lf 12416639143) (lf 6241869901) (lf 3285391)) (node (node (lf 927837191354310794) (lf 1062939679395774500) (lf 927837191354310794) (lf 927837191354310794)) (lf 1564833) (lf 7047028777) (lf 9298140896832749518900)) (node (node (lf 95119098552453) (lf 909834884250943556) (lf 95119098552453) (lf 95119098552453)) (lf 59928551710789) (lf 1144050661371592886) (lf 1125974681821495304)) (node (node (lf 130304007577741) (lf 134148204118120) (lf 130304007577741) (lf 130304007577741)) (lf 5973385299) (lf 3326211) (lf 9224119712466432475150))) (node (node (node (lf 40133852274697) (lf 1098993767866597458) (lf 40133852274697) (lf 40133852274697)) (lf 8120639513) (lf 8523604055) (lf 3244411)) (node (node (lf 5704491033) (lf 909818391576526886) (lf 5704491033) (lf 5704491033)) (lf 178126521434181) (lf 9298240007368016167116) (lf 1107976778603741222)) (node (node (lf 11678318759) (lf 909835983359918150) (lf 11678318759) (lf 11678318759)) (lf 130306960629957) (lf 140204578660539) (lf 7231871351402665394188)) (node (lf 97318524510375) (lf 103367511432038939215151174) (lf 3244315) (lf 945833994053369870))) (node (node (node (lf 11476787339) (lf 7453232293481722200100) (lf 11476787339) (lf 11476787339)) (lf 12819325099) (lf 1827037) (lf 9298239956233342550032)) (node (node (lf 828750302635278472) (lf 882798992432857130) (lf 828750302635278472) (lf 828750302635278472)) (lf 113263121064130) (lf 140753663525040) (lf 882787999464062984)) (node (node (lf 1400875) (lf 1126008766681956422) (lf 1400875) (lf 1400875)) (lf 8191291231262545068174) (lf 9445872513900345131228) (lf 9076689873965052117004)) (node (lf 11879702673) (lf 8120901719) (lf 3391789) (lf 882795696984981540))) (node (node (node (lf 25840603766799) (lf 882795694300626980) (lf 25840603766799) (lf 25840603766799)) (lf 16980091037) (lf 15906676901) (lf 7600842279266732589100)) (node (node (lf 999903581619609742) (lf 9076743933653255077930) (lf 999903581619609742) (lf 999903581619609742)) (lf 1663051) (lf 139104664576213) (lf 9076680864566774104072)) (node (node (lf 26941055131685) (lf 1126010965705211978) (lf 26941055131685) (lf 26941055131685)) (lf 14027432081) (lf 1153061708849987774) (lf 738672811790598158)) (node (lf 102266796671122) (lf 67626072694859) (lf 3342667) (lf 891806194774622250)))) (node (node (node (node (lf 13221568645) (lf 1098987170796830790) (lf 13221568645) (lf 13221568645)) (lf 12819292327) (lf 8389369885) (lf 3506545)) (node (node (lf 79724190736521) (lf 1125990074984284196) (lf 79724190736521) (lf 79724190736521)) (lf 1515697) (lf 16846266603) (lf 9371927876426256826426)) (node (node (lf 810742502202318980) (lf 945863681269973060) (lf 810742502202318980) (lf 810742502202318980)) (lf 51132458639373) (lf 113643749955258445145505848) (lf 8707502790911056789516)) (node (node (lf 130304812884109) (lf 1099008059236008044) (lf 130304812884109) (lf 130304812884109)) (lf 7852433477) (lf 3514795) (lf 882783599270068238))) (node (node (node (lf 110512261111941) (lf 10067230824) (lf 110512261111941) (lf 110512261111941)) (lf 16711622839) (lf 14967070927) (lf 3391869)) (node (node (lf 151738242203676) (lf 9002956955159259398182) (lf 151738242203676) (lf 151738242203676)) (lf 7822338331541218279556) (lf 9298226494919463764140) (lf 135250735710312)) (node (node (lf 22542605918217) (lf 945864780378947654) (lf 22542605918217) (lf 22542605918217)) (lf 61028331806795) (lf 9372076526007534436538) (lf 747674511339733004)) (node (lf 105015105904783) (lf 135804250415303) (lf 3178789) (lf 9224317870850037137422))) (node (node (node (lf 42333143965709) (lf 747687705479266340) (lf 42333143965709) (lf 42333143965709)) (lf 1126004373065261226) (lf 1810641) (lf 9371927857734559154200)) (node (node (lf 6107389981) (lf 891806191687614506) (lf 6107389981) (lf 6107389981)) (lf 57729259987013) (lf 16846332147) (lf 82472499789832)) (node (node (lf 102816082665643) (lf 8707809069770579001418) (lf 102816082665643) (lf 102816082665643)) (lf 999912930287337614) (lf 9445872510601273245884) (lf 8707809035685718540300)) (node (lf 16174686381) (lf 8120901657) (lf 3522881) (lf 90170020708388))) (node (node (node (lf 96216999387275) (lf 8707755005684329529380) (lf 96216999387275) (lf 96216999387275)) (lf 12819325103) (lf 1099008066820014244) (lf 7600869300864496861228)) (node (node (lf 270361) (lf 1125993373519118378) (lf 270361) (lf 270361)) (lf 181425459019851) (lf 139104664461493) (lf 909801898902110216)) (node (node (lf 33538124898317) (lf 1062964968028962898) (lf 33538124898317) (lf 33538124898317)) (lf 1728595) (lf 1056881) (lf 82472902393870)) (node (lf 133053390700690) (lf 138003542139091) (lf 3227987) (lf 93468555591722)))) (node (node (node (node (lf 1006706695) (lf 1062960572801056842) (lf 1006706695) (lf 1006706695)) (lf 16577388711) (lf 14832804045) (lf 3342709)) (node (node (lf 7674566190327676371080) (lf 7748515307749944885286) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1614019) (lf 16846250155) (lf 107762206908484)) (node (node (lf 1026919682631049348) (lf 1098986069003403332) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 114912724082829) (lf 2056315) (lf 1062931984827645964)) (node (node (lf 8707709974640019669132) (lf 1126034055449444462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 9003002018649834406084) (lf 3244303) (lf 7748524301755060109326))) (node (node (node (lf 756688309946753156) (lf 1108015260772515948) (lf 756688309946753156) (lf 756688309946753156)) (lf 12416524441) (lf 17114587351) (lf 3473791)) (node (node (lf 118208171532435) (lf 1098969576328986662) (lf 118208171532435) (lf 118208171532435)) (lf 1630279) (lf 69826572574767) (lf 6124949611188743929864)) (node (node (lf 97318121824421) (lf 1062958370959196230) (lf 97318121824421) (lf 97318121824421)) (lf 100949364644900102929432590) (lf 114852675792886373586534460) (lf 9224137725765430362124)) (node (lf 855780697969082510) (lf 135804653068487) (lf 3326245) (lf 1107963581578412046))) (node (node (node (lf 112709673787525) (lf 7231889378995314442276) (lf 112709673787525) (lf 112709673787525)) (lf 12685107373) (lf 1925349) (lf 6420241643651337650206)) (node (node (lf 237581) (lf 9076689890457726533674) (lf 237581) (lf 237581)) (lf 99135754527527676485861384) (lf 2023667) (lf 747672311913824264)) (node (node (lf 102816082649227) (lf 111058057232458) (lf 102816082649227) (lf 102816082649227)) (lf 7583965257) (lf 69827243663423) (lf 76973196771340)) (node (lf 12282405011) (lf 14564384921) (lf 3293509) (lf 909818394260881446))) (node (node (node (lf 96217938911371) (lf 909817292064899108) (lf 96217938911371) (lf 96217938911371)) (lf 17114325175) (lf 860199) (lf 8855247897879028072492)) (node (node (lf 1319065) (lf 9076897056040585953322) (lf 1319065) (lf 1319065)) (lf 129207314800843) (lf 9298262528114529304756) (lf 9076743914961557405704)) (node (node (lf 97318390292645) (lf 1126015363751673938) (lf 97318390292645) (lf 97318390292645)) (lf 185823505580115) (lf 2105585) (lf 6125057700878335901710)) (node (lf 16443187381) (lf 138003407855819) (lf 3359063) (lf 945863683954327620))))) (node (node (node (node (node (lf 1597573) (lf 1107993270539960388) (lf 1597573) (lf 1597573)) (lf 134702859460773) (lf 1126020867820241098) (lf 3473761)) (node (node (lf 927828394321764490) (lf 9224317882944665042980) (lf 927828394321764490) (lf 927828394321764490)) (lf 1564861) (lf 974887) (lf 8855392017465150701620)) (node (node (lf 160532187643941) (lf 9224263857341322543172) (lf 160532187643941) (lf 160532187643941)) (lf 8634058124478159274122) (lf 1144050661371822294) (lf 1125974681821446152)) (node (node (lf 130303739125901) (lf 129749754937448) (lf 130303739125901) (lf 130303739125901)) (lf 8929206032956583854226) (lf 3260675) (lf 747675610448707598))) (node (node (node (lf 1122313) (lf 115458788098130) (lf 1122313) (lf 1122313)) (lf 9076653869361651826838) (lf 6376087639) (lf 3506553)) (node (node (lf 14161207443) (lf 891803993067012134) (lf 14161207443) (lf 14161207443)) (lf 46734412161093) (lf 139104127639725) (lf 141298385092646)) (node (node (lf 10846928735012546469894) (lf 1126007667170328644) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 130305886871693) (lf 139105067163835) (lf 7305649320498383061004)) (node (lf 61026049810471) (lf 1098999269854716100) (lf 3326229) (lf 909805197034340366))) (node (node (node (lf 9597722763) (lf 1108019658819027060) (lf 9597722763) (lf 9597722763)) (lf 12685107371) (lf 778333) (lf 9150566924451595370512)) (node (node (lf 963870386419859607) (lf 1107976775717994534) (lf 963870386419859607) (lf 963870386419859607)) (lf 5839052807) (lf 111225898279995991730552880) (lf 9224011622776840503304)) (node (node (lf 101716168319113) (lf 9003074066341757288518) (lf 101716168319113) (lf 101716168319113)) (lf 113813078204559) (lf 139105067180221) (lf 8707754992490189996044)) (node (lf 7583703057) (lf 1777753) (lf 3260715) (lf 1125977980356378638))) (node (node (node (lf 7527046286980775231620) (lf 9076563786369625047076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 16980091061) (lf 133056612303042) (lf 7896161313535881281566)) (node (node (lf 1302559) (lf 8707809052178392956970) (lf 1302559) (lf 1302559)) (lf 119310502109321) (lf 68727597867061) (lf 9224137723566407106568)) (node (node (lf 1053944578930204810) (lf 9076861044835752968266) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 14027448465) (lf 1153061709118619838) (lf 1107962482066833420)) (node (lf 16308986039) (lf 14564270233) (lf 3162443) (lf 1098969578610786342)))) (node (node (node (node (lf 106662426919044) (lf 108861718331462) (lf 106662426919044) (lf 106662426919044)) (lf 12416639127) (lf 6241869853) (lf 3375473)) (node (node (lf 1187857) (lf 9224434976534976888868) (lf 1187857) (lf 1187857)) (lf 1548473) (lf 66528037642313) (lf 9298239976024551850036)) (node (node (lf 125905692598437) (lf 9076707919149887209540) (lf 125905692598437) (lf 125905692598437)) (lf 42336231399437) (lf 1144050111280234678) (lf 9224479997138087886856)) (node (node (lf 103915460010125) (lf 135247849963624) (lf 103915460010125) (lf 103915460010125)) (lf 64327135158341) (lf 3350935) (lf 7748398200965493506062))) (node (node (node (lf 9740205152083120300038) (lf 1108000967121354834) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 12416639157) (lf 8523604047) (lf 3277179)) (node (node (lf 5704687645) (lf 945847188192903206) (lf 5704687645) (lf 5704687645)) (lf 178126521466949) (lf 9298240007368016167084) (lf 909835985037639750)) (node (node (lf 12215189671) (lf 909835983762571334) (lf 12215189671) (lf 12215189671)) (lf 130305886822541) (lf 9372081034555501134042) (lf 7748380185467472363532)) (node (lf 97318524477583) (lf 12617996333166656897094) (lf 3293467) (lf 8707809036785230168078))) (node (node (node (lf 13624270987) (lf 7748380198661611896868) (lf 13624270987) (lf 13624270987)) (lf 16845889723) (lf 1827033) (lf 9298275985030361579536)) (node (node (lf 972878685320454294) (lf 882798992835510314) (lf 972878685320454294) (lf 972878685320454294)) (lf 117661167575234) (lf 140753663295664) (lf 891795198718820360)) (node (node (lf 163830319906859) (lf 9224471024023693590598) (lf 163830319906859) (lf 163830319906859)) (lf 936862535504150670) (lf 9445872513900345131196) (lf 9224263826554996965388)) (node (lf 16174686383) (lf 5973385241) (lf 3408175) (lf 909817294749253668))) (node (node (node (lf 43432789811215) (lf 9076680879959936892964) (lf 43432789811215) (lf 43432789811215)) (lf 8523341883) (lf 16443547845) (lf 6862999537914772619308)) (node (node (lf 8191210140627843072142) (lf 93465871188010) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 50033081294923) (lf 139104933028053) (lf 7453376393276635529224)) (node (node (lf 26941055131661) (lf 9076897073632771997770) (lf 26941055131661) (lf 26941055131661)) (lf 16174948553) (lf 1056895) (lf 747680011045355534)) (node (lf 133053390700724) (lf 6107586635) (lf 3539277) (lf 945849390303166506)))) (node (node (node (node (lf 11074117765) (lf 1107994370051588166) (lf 11074117765) (lf 11074117765)) (lf 12819292311) (lf 14832853205) (lf 3178869)) (node (node (lf 114908697059469) (lf 9224480012531250675748) (lf 114908697059469) (lf 114908697059469)) (lf 1515681) (lf 15906726091) (lf 9298239996915272777818)) (node (node (lf 1026919682631073957) (lf 9224317900536851087428) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 59928551661581) (lf 1153058410315284664) (lf 639588120282644492)) (node (node (lf 8707709976289488486564) (lf 1108015258624966764) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 134704470319301) (lf 3547567) (lf 8707745986390446866446))) (node (node (node (lf 92919001391241) (lf 134150485868648) (lf 92919001391241) (lf 92919001391241)) (lf 12416622761) (lf 17114587355) (lf 3416479)) (node (node (lf 87421443301523) (lf 9076743931454231822374) (lf 87421443301523) (lf 87421443301523)) (lf 8412634141899923931268) (lf 9298240007367613317292) (lf 141303753916520)) (node (node (lf 57727112241189) (lf 945864780781600838) (lf 57727112241189) (lf 57727112241189)) (lf 52232104534087) (lf 2072701) (lf 9224119711366920847372)) (node (lf 105015105872015) (lf 119311441649815) (lf 3227941) (lf 1062927584633618446))) (node (node (node (lf 42334217805837) (lf 9002758795676143108132) (lf 42334217805837) (lf 42334217805837)) (lf 1548349) (lf 1777873) (lf 6641602571436743295004)) (node (node (lf 155037179789340) (lf 8707755008982864412714) (lf 155037179789340) (lf 155037179789340)) (lf 57729259970569) (lf 2007283) (lf 1125982379342512136)) (node (node (lf 96218878664843) (lf 945866979804856394) (lf 96218878664843) (lf 96218878664843)) (lf 1712209) (lf 2089087) (lf 945832894944395276)) (node (lf 11879653521) (lf 14564384981) (lf 3178821) (lf 1107975678353915940))) (node (node (node (lf 96217938927759) (lf 891802893555384356) (lf 96217938927759) (lf 96217938927759)) (lf 17114325179) (lf 909417) (lf 7822230229749414133804)) (node (node (lf 270353) (lf 1098971775352291370) (lf 270353) (lf 270353)) (lf 120410416455883) (lf 139104664330421) (lf 9224281838754483224584)) (node (node (lf 59926403964941) (lf 115456103743570) (lf 59926403964941) (lf 59926403964941)) (lf 50033618231379) (lf 2105599) (lf 1062931984961863694)) (node (lf 1482805) (lf 138003542139083) (lf 3277139) (lf 1107978976888799274)))) (node (node (node (node (lf 2617319431) (lf 111060741636170) (lf 2617319431) (lf 2617319431)) (lf 16577388695) (lf 16980353237) (lf 3252619)) (node (node (lf 7674638256168252850316) (lf 882796793409601574) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1630403) (lf 15772246187) (lf 10805756008)) (node (node (lf 1368103) (lf 1107993268392362052) (lf 1368103) (lf 1368103)) (lf 121509793849541) (lf 1702428837122097210) (lf 82472768225292)) (node (node (lf 8707709976289488437388) (lf 1126035154961088622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 990910679573217476) (lf 3522833) (lf 891790798524825614))) (node (node (node (lf 900803498022609028) (lf 1126029659282030700) (lf 900803498022609028) (lf 900803498022609028)) (lf 16711622825) (lf 14967038111) (lf 3506559)) (node (node (lf 118209782210711) (lf 1107976775717945382) (lf 118209782210711) (lf 118209782210711)) (lf 47834058006599) (lf 8523735087) (lf 7305541231908302716936)) (node (node (lf 101716168335525) (lf 108859033976902) (lf 101716168335525) (lf 101716168335525)) (lf 114912858300615) (lf 139105067245805) (lf 882782499758440460)) (node (lf 855780697969049742) (lf 135804116066455) (lf 3211559) (lf 1125977980356329486))) (node (node (node (lf 6346382602072256233604) (lf 7305676355290286866468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12685107357) (lf 1990885) (lf 6641602572536254922782)) (node (node (lf 499741) (lf 9224263843047671382058) (lf 499741) (lf 499741)) (lf 114912455614661) (lf 16846315731) (lf 747672312316477448)) (node (node (lf 129205167055019) (lf 1098989367538286666) (lf 129205167055019) (lf 129205167055019)) (lf 7583965201) (lf 115457138711704186634616894) (lf 1098955282677825548)) (node (lf 16308953269) (lf 14564368585) (lf 3342661) (lf 945847191279910950))) (node (node (node (lf 113810124955787) (lf 9076707901557701165092) (lf 113810124955787) (lf 113810124955787)) (lf 12819226783) (lf 974959) (lf 9150395803058917769260)) (node (node (lf 1319057) (lf 9224471008630530801706) (lf 1319057) (lf 1319057)) (lf 120410416439435) (lf 2023543) (lf 1062924286098735112)) (node (node (lf 103915460059301) (lf 1062964968163213394) (lf 103915460059301) (lf 103915460059301)) (lf 185823505596499) (lf 3162371) (lf 6272631653468280750094)) (node (lf 12685058213) (lf 9224371956933029675210) (lf 3473751) (lf 107762206703684))))))
set_option maxRecDepth 524288 in
private def p17217 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x81409f86108c5711cc3154a5f86da028252ec13d0259296e18682aa94b305cc52c49c5938a0b3252cc139020929362428479127e22240b983ef149a28ec52bc60d14ab0bd4529c3a906660b42528c3ef059a0b3c19983a9149f0bd44f1860c947b28f419982cd05a60aac2ec85df134e16f451c46178b0600044d385b502a204241218616949b17d42f989a70b6a28e2525c9c90b75292613585548b0b04c409781a102661612522c2d306660b322c2c585029d290e10d8130947f1384052821b03e928f60b9830d05e228ee2f385ed0b6a163c51cc1051467053c09981a10259289e14e84d5146528260fb816b0239281e1c7837a93eb11cc15d49d788e6006c15d49c586660bc2315c01b023918a626a89d68c330c44178461783ee07ca306c3ef06fd180625b86048ae31064201453b8ae214ea2e8c575144d15be11b89f48a2b15cc28a45138ae6144a2afc56f0abd15862b78560812703dc04944c58aea1312264c5750991032e07a80ca8a7b15c429e458d8ba216322d8c5d10b61169e2e885a68b3717442cd45af8c0216ba2d2c6010b49182e30686188b4718342d145998c561662303c6290c2d112e305844a8c0b181c22546038c0a112a2bfc603089500062bf80008b1b163400045818b0200022bcc29d138915de2bb8a4289ef15e427b49dd81fe29124d2c0ff14111ae607e8a3a8573006c15c4637853a28fa2d9c2a11479055612e81548afb0a742d9457b8aea18da15bc29d140d028e07f80a2813b03fc04e409b81fe026a050c0ff014103ee14e82b6813f03fc04f40e381f6038a181c2a1060503be07c80ee81d703e407544cf8afa133a266c57d0999132e2be84ca856b0a7415a42bb853a0aea1c2c2a307090ace14e82b2859f0a7c16742cd853e0b321c3c2a3070d0e261518388860f0a8418340d181fa0342067c0fd019d0c061508300860b0a8418245558af2155228dc57b0a3515b62bb856c8a3315ec28c45178af6145a318c0a7134903b607c80ec8ad715dc2b545698aee15a22b3c5770acd15962bb85648aa715e42a945518af215422a7c5790a9d15362bc854c8c13012435c40bb81fa02ea2eac05113b90d5623c88ba850b0a1422586090ba90d3e023809500c507061aa8451069d06ee0dd828b038117ae0268a388a43148431885ea8d7312640c381668b0f161c0004695836604c2309c6b308f21ae20f3c1b308ce079c09845ff89761a52039c09100e517c62f886130bfd18be306862e948f00cc0a546638ab21482319c3f305e9172e10d80c889e714844ec837e80e3172c29085d10c6501be03780710cc513b627684f308cd29160e9809e948710dc2b64a4186d2106422d44c78aea131a504c371013d13de27b841f0aa105560aa8a088a77096429d40bb817608cc51d4a3f88d60ada2d9c46b057503a622585b301d128f6025830094770f740674a39836605a22c9c07d026110362c982ac85df10341774a37853e005417182b6946b134c2334a3388de119a518c29f08cd28be1228150945b0b8c01f4a2b80a2003a514c04d001d0ae623982b8944b15ec2bb821d1449170630985c0944f070c264463b809e003a2d9c6030c7616ca50dc47109f11846238811a8b3f06cc09645978b2e167a2c9ca1b020912de2c98610896712dc22e84b28c4b18942f1c6130bc5289626e85089447005c0074a218022003a50fc013001d2876025800e8c6f071c1af84c88c6b18dc31a4a1b8b76177630085dc806b00d40074a1984aa07ba50bc45f136928561bf85f7800217dc30685869427269c2fa4a1187760b42507c1f9021128361f6837c891b123415645d3850a14542c885d29417112c2b186390c05100613280e581f603921c1c383080128260e4819a869b0f7c1d042f7853a0d8c21a8a07069a116c17b83df057513462be84d0940f105c20c82ba869b0d8c1a6845a940b063c14d438387060e1426f8404940711f439f4623853a0ae21a6c2e1069918262cb860a8b23164431145cd8c6e17322cac5950c12112a31cc63b0c71221e44383ef1101187e2fa85ad8c3e16b2500c049001d27fe12784e1042a07ba4fec495096927ee127821509c207d24fcc495096127de26c846693eb098c0e8829a819b03f406649f3892a119a4f8c29f001d27be23c887e937726ec0a849ed88d6119a4f5c215053527a6270846693cf04f414d49e585e6278e2e285f48c63180431849e1893a119a4efc49f08cd167630f859c93bb0a8424f830693b71274129816885df0bbc18c42cb853e0b2a2b1c56f0ac527662fa862d8c3e18b24ebc47108cd17f626e84668bf318ec2fe42d1853e0b422c5c37d0bf213ac2c5861a937f26fc17a45838b0600024e2c0471389163e2c785ca93ab17242c4c0010b1616224e9c2f50bd326ec0a945c58c3e17a22c2c5c5020a16142db45bd8b1e16f24e8c2a100320c8c15d49cf8b6a170a4e6c5d70be526b600089ad0211168631485a09397037406b49c98c0217e24e3c60d0bed271600c800e9387037405a45b58c5216d24e0c2f3137f00042f4861f0b0526f64db82aa937717244dcc6010bd526de2f385d78c52175a4dac0a903e926ce052800e9363041c4d7c001135b16d4314857e935705e418880dd00b126a6023800e934f187c2e249a588ca118c1dd83888b7f18ac2df49a3834e054a1bcc3a906f1) (ReplayFast.packedGroup 6 0x10d420b836308b52cf624f8b1f0baa2cee16682d10d0f10cc3434b39830611b425a4b37887e2982599c01703022ac45968b3302392cd61f68a709667096c0e5829a9663047411b8118965f004c0a3811a85570b5c1554b2d8302005c558823702392cae2d885ec96530dbc2674b27802605045914b25883a116a591c11904c6046a590c3bf01892bb6236849902fe0a440b38003023a099c5764b1f80a20c0a502c01314092c76284850f07b6146a58dc4410ad52c6612f805e962f08fc0a54b15888215b2589c23d01812c1e58385ea96230eac52741c1956e0702343c3d90d0d2c3e4f1837e961b12642334b0b8496059a582c12d160a05a218fc31f05c2116a584c051093e2ad4583c12d160b05941398b0384622bfa580c16915fe059205fc27b088607041a880ef06c602fc1674ab7893e2ada57fc1d104ba0a6a57ec39505592bee1be85a70bf52be607f80fd00262be255ec0f901fa2af257cc14100792bd607f80f915e92bde57982ae95eb06cc0424af3939a0df2578c4af0962099c211855095df0d940e784ce95db12d42578aeb86d6133a574c36f09952b9e27081f295cb080c0f74ae389c207c2570c047012a00441a7806115bf09a40724add847e146a045c08b15b710fc05f827b01d52a9e1908aa6895709ac255855295b30f641f380c495af135c10081ee95ab0efc1684a9f87d2146a53dc32f14f52906024816504ea059a345c06700c2074c05046138c262a7a343c61314810bde30982f68adf184c2b7445b8c26116a14dc613053512e634584b90d0d2b4e4e4861a95a3292c1be4acf828204ba566c177029d2b2e26c89e0959317141784ac780360462252c62d134e0544252851e958b09140a9461782e6185a561c3bb07112b061f9824513a52afe0728064957b086c060434f80220d3a301c3ef06f916462c88602937726ec1794abb8612019a55cc55909e52ade028816680bb01740514ab580a205a2559c04b06460c0a558c181002e0462557c0130282010a556c013155917a62f482f0955b050408c4aab83f2041a2e1c2ab0bae170a512c46908cd18f64ea81528c27184c512863c950f04cc0b5810480e301c40a941878932061c02481648d6702a41c446a788da119a089c005022607ca31ec6a70c7a1aca353c4770d4d1aae1f6837e8d4f11f435546138d4e184a35bca870be91a9e23f84770d6d18f624186a6896f12dc31e4aa9828204b2553c497060508d611a8518953b000c04f809d03ae010a53fc01b01f506ee0dd81bd039604ba530c27f01d9285e01d823d01a11b3600f86cc9423023404389eb839a028a367c01f0d9d27160ee81148d630bac22883c08d431a8434f829a8c63166c2f643f587ba0342040c47f01010d564ea8150810311e41c38081002e1d7418881770036246c35886b3138a0d541fa8a7f029e068455340818102246c18686b10d6627141c384a309fe0d541fa8631154e068453f81528c631ac435984df048618c40548a61151607d44fd81fb13d62aac556829a8c63090c26f845d08e202a450b8a8b13f609f454e8a8d089a15b2040c387138a0a8c26f847308ce1ac435983f5155220d415180a707762844318800f059e020417b4aad83920462555c9eb02592aa635886b3138a0e1c1aa8aa7825a04c409f89eb827a02a453089ea954b04fc106812e954707440cd4aa181d6023254fc26303920a6a54ec5350a62106c5464a9b871e13aa51ec2e302911cb6188830d0e590aa615485d90b8a0bc41998a3d05a1298627081ff14c12a661f180ce952f0d941664a95803e1632549c5c505e52a460528802951f080c0f84a7587b210fc1e04a4d802e26a2154c2a905a60b3c51ec3a914e928ee1bd89e785a60ea416749c588f20d544f389768a0b0c2415d438788fe0e1c280c47911110fe618682ae80d3160c53985c507f10196034800300c90e1e1c383f5890a0e5e23c893e870f0d540b98a4d08f20e1c48d830d14790e1e23c80a90d621acc26f84ff070e0e2c1cb898d03f2283c51d85850b6e16e44d3860b02a2053c27484eb0486068428285010a6e04b4118827d08ba27140a5828b0522074410486810cf210f42b6427d8a6614c413e8576870f137c1c2838707660fac1fa82df059a0ccc51d82f4951b099c2aa4a8b815207ca526ca4d151311e44bb49c5946e0b8c18489c4950f269c0a84a8585c60b3a541c061039209a40cb4a8194c60aba53fc5c914fb17744dc82ab07f3291417843f587ea0fe422d4a7b803203ea53cc46f01f50d56243835494ef175c1554a7586f617d42f985c50bae0bc452282a894e7298c15544d186d61342538c2f514cf278c1be4a4d88fe29345334a4f87de293a537c9e305e929b62cd85de94cf121c5334a6b802a0b8c3114a6985be0b3209ac1350209299e23f835494cb273c0a74a638bae000252dc1a5029d279e23c89e6940b050408a45118a2213a24f3c9e7090a24fa4f3ca4d09fe279c50283ef14a218342fa85fb0b8a0bcc17a830906220c34199875d12360b4400b82e305c227d43808375074211342c683c1003a02942bc87b8940b1ac43598471040627fc1f78a510c1a0b4c2fa85f30b8a175c1798a5b0622246c3ae801b040a184408e813d1409279e27086b10d660ea441a80a5043628fc06289fb025e07c4124823913cd298612481f2840b)) (q (ReplayFast.packedGroup 6 0x303e22e8b0783662c1c34a4c0d825a04c4118814a8d1f14e4261868e9817120423d891a8bb70e3c2ed46898a721a22525ca4b155530261298166980f11ec3ff4ba387de2e8a602c47b1035300e2c682c0937f0fbc4df4a83812a00140048a83069d2d6e5ad82ae9803010401e4bff926e11dc49a4bfd890211ec4bb4bfb88fe25ea5fcc1cd05352fde10e869497eb11dc4094bf3814a203a5f8c21d0a152fbe052847b090220d25f6c27f01d52fae5cf887790e611dc43b4be98a6a09f2549ca930bb1033610e85848083033406783e70081109622f845d030a2e6202fc05f00c6109407243318662116a3d9c7ad08f21eca5f3c5dd139228ee51d82ac83c300240f0431d80960c7422d833f06052f9622f845d049a07d413c816897c7091c13181668ae30c1c18184330ae12f861a2831c94bf017c52f806697bf098c0cb423b8476146a5eec21d02e616125edc21d02552f66099810696f70fb45bd41e188ba078411b816704c60822192c2790c250c7618e832497af09cc5ea43b388be0eca172c2e5059d2d9e22a8b6705d50ece1d98b6b07092c4e1088b13025d2f5613a81308287050c14d43a7889a113c1d34bd388aa115c1d341438426050c09747c58466033a3dec7bd08fe11e43dc47bd8f7a11dc3e24bd18bbe0aba585c04916152f3e140856a831b06540c6829a979b120424287c4978702a45e14bcb8f6211dc3d64327864e2bbc259460787de29441be82d31399123624685f28b6b1f0c23b87ba892716d42eb8607020e0ab424984e897931e7424087b0978f1e843cf4bc587de0bca3d0c48108f61ee23cfc79f08ee1e82246c5b50bae12345554bc3843a07c2204c21b08110b062fd85df06f60b041564bc1854a11d24d1c24513451e1e3c38bbf890611f43dc4789882e107418247878f1211dc3c34bbd882e116a5ddc47d0f7527061f789c0874b17dc5b643a3874a114c1d14bb986120aba585c18516150c96192845a95a72b4c2744baf87d62eba5dbc30316772cec1834baf86120c125d4c0db02d6019a5d1c5f706f90d7e2ba835e8ba703d42e94b9188da2ed22c8c0f50b212e1e0258ba296ff0d6c5c8455582821552294c4950a5118462388610966709d4599431f85be0c7a582cb05026127d64fa830296f30d845d44b6f84622dba5b8c32116fd2c260d8812c94bb2c240984359835a2972177c35905dd191624c8644944b125c5124b4388e22e1a359c4e30d65078e00281e29607013c5bc4ac3814e2b0a57ac04b16052b960268af4957b029455e453b89ae2b9220ac4150a752a7e24f8bae8c0311b4300452d84ee14b207fc04f01fd0a0e2368b7081df0a0c07743e587ca2b72120c241153d29ee14e8b42895711ac53d4423884612aa55ac49f1569285e1f38a16936b138c4da4a7f88e629fa545c4e31515277e15089de976b12640c18117023a000c002801302ca11140f84bb385ae0ab25a7c12f026204fc09e8b4e97630d9c04f4baf80a20c125d6c26b1757107c2a94b0b893a2c2a5d4c45508ae0d8c07d82b508de0e82204c0a503e1101e204844d080d2e9e11281308d07135c27d466587a2123c28a4601802e064c08c452d8a5a10dc2b5457b877e0b3a29ec4150a79137e26f846686bf0d7c300857a8c8b060c0b1406d8cca19140368682974b136c1dc8388961f2c3c17945d3845a0f542e945918ae608b41ea85910a292e8e191801915660c145b082f701f52e865b5845a973f11ec2408888833f07240cf4b9d859a0b445cdc2d307522d925ccc24703e600240b34b9782e204125cac483091211f449f4b53939e2d4a5c9c3e301a12e461e5842b08952c7e24f8b1e8737074c051439987320e6c22d4a2586420c124e7c2cf06c60b42084c9cf0211134e2698a24971f005415a4b8d86ca133a5c5c01d067626fa5c4c5ed05e9176e15685db138e2e12288c38f0a212e1e10184d709f92c0e19183008c2309cc08e8b030c212e161c8837c85730a7415c4b83802226a25c0c3ed13b30df44ec851e96ff2a9c21a83048d6b1ab423e86b496fb080c3084b7b8a72162a07fc0ff01f22de61a3808696ef14e41ca81f909d52dd626b81f096e714ac2b545998b321602294c327009612cc294830496930d9c5a44237846e08bc0974b71802e064c08e437f87e20dfa0cec03d00860dc44ee419983320a440ce4ac980460ce4564858296df0a54147822f02360454236819a878b010c01e83d906e2116a1e1c3c5089e0f0a222c231039604a40a440ef888a03ba5b6c3f106f92dae1ef83d7059d2da62878509076a146a0f1c45f03c604725b3c44d08aa0d420c5c19103160a6a0c4c189031e0a6a5b2c37b139b2734156408b81160b4227bc26709ed2d8e02381b7010a09ec0984b61809e0d1c1814a9796522a5c26742eb859a0b441ec82ea95df073c5778b2905992d7e24d89f696bb08840984b5b8b4e177a5acc36509952d5e239811a8aab004c2aa8b55846604ba557c0490302059a2aac03d134a2aba29ac54f0aaa113420d856d0a692d4e17582ce96a3059c0b4817f02fa2d3e0d8829a969706045a54b4d830611b42584a3588e228d25a5c16502ce29045994b49839a01ec04f4b47871e2bda5a2c49f050209dc55a4b4387ca0f8415c4b41893e09e41398ab4962b0a0458a4b3f84c2059a4fac01b08e627d41828a7f07be) (ReplayFast.packedGroup 6 0x11fc445422b846e184a0f2c2770ad905ee19d82f080c7018c0bd41c589360c720bdc57b15a904ee23b80a51915031e0638ba700c62b542218a608243126c26f40df8a6e2d0a04bcbf5101d00ae0528bef0056203c5f780a5012d032e1f7830d1525025e5fa802b814a00aa031cad5018e020c5d3402b918a0de40318c3b072a07e4648869f18ea2f9c62485a70b7a163c30d80b50166270c5078a9b09d2037c115802b038a0f5406585a90b5618d42e685c1082a05ec09d81211589018e1bc88c508be11746468391012e018c63a8be70b4e16f430d889108d2319c0fc869f141e124c4e18a9b026605ac2f98537025a04bc5b68327043a079413e8722832f11fc41d406380c632341c88097060a008409cc4770fc9025e646839106f2231409c80970c0e231461c81f90d3e2f9c099861b025e144410e88228273018c646839106f2231409b80210d3e163461c85df117226fa04bc3910da5018e60c8379191a0e441fd8063118a310c2468aaa80c723140028009054a1ddc40e83ef1526065c184830f004e04e416b8bb30e3a10342ec816b0b8a018c04b82f487f70fec646839106f223146088b97091a1dca1fdcc8d06f223143ee83fb0eee1dbc23481370d3e1dea3eecc8d07220de4462847d0da71f8c3ee84690fce12362468602832f04043bb86d315260c2418781970e392e5e4488aab88d2319a34fc8c5155616f463a437997822e5c1fb8391118a206c1fd877506f20c1401087e118ea16f42c78a390fe10c1622e80090b1a0c121bcc391118a0a941bc8021003a1f846158c810d3d30ae2518c2a8d3f1a7c41c86d1190a29721bcc58d150217ec2ef8309055a0de454f4bc1918a30f45e084770fea05cc5f087e5019a31fa5e0cc3d054a128c462810108ea2f045cb839108fa11dc35187e514ba312400e86d518fe321610e8143048e2b5a61ecbc118330fec23b877897c300845f04bc1991e2e5e0548c8d186523160528bc1118a11b44488b96918b2f044628b96978302942518c85187a139464883f7103631d41fd8bc10eea20d42c68021003a11fc3f086d1183220e2648c0a91865321625182a5191a31d464284e508ea323c1fd84770ef2163423e801d08f21f9436a8c191085323e1fb8c42990b11dc6424c8d88ee322e054882a991302a440c4c8788be0efc2854c858faa11c442043f787220fda448c4771075223644686a7112122364468471132915ee6428ba6844b007436440c7844a0efc063857a990b08941df857b068a2984063c12f142e031a641c839190311fc41a4c7f88f2210a63ac39118a1319e23b8840918b11dc3ea488988f22222456c47d115922f623e88e491732914156425f84be038a448c46911210f9616783e50a15222623f88888c4b319c45c4515918a22f216dc5150c4a0b6a442c47710e5220e442833188ee220a195c32b0661308663a8c2092a711f44a94c7d82e6053a63dc1f703dd28ce0b8830f14fa16ec2e48a3298f323a423b88e498ef11f446a47bb861e29f23dbc7b708d21eea63ac30d14f9250649e846912810d2e1a5834308b531ce1de834b05a131c6241847d12ed24d623e893498df22bc636c477116531ae1698a5090ab214423b885495c310fc04348c588ee2312541c38f1891025e1998096832f00140048a83069e2b8404a844d00c2021413480eb0516065a04bc09705d52a4e54982ae98d3120c23e898698cf11dc4614c658722181a631c333170b0fbc5378b8494af17ec2f683ef14ad31861c88ba2828706b40a1437985a60de251cc173147131262c68c508f4f1e9c3d44a6d890611f44ae47a788ee1e9a0a1c1b1028524b623e892c87d70c5c06e8a6d055d0c162fd85df15020ab418482d3060a0de616783eb06f1307e62488d497c3162460f43fb88ba002462a43f7861a0aa218ecbe107f60fdc18e4c5f80720b3253bc2d314ed22b62418888915722ac23b847d115922ae455848312b92f861838be10609226e62e847708fa226a62ec8ef0906226262dc47708fa1cd262cc4830eb9315e62588a498ab03fc59d4c53868e03fc59e4c518bf6177c51d4be787222f9a627cc4d17432e844444c4d88ee11f442a4c4b88ee11f44534c4988ee23625d0c48310a12d8622e800916c10ed61da82ce96c31e245d042e5876a0b9259dcb61068e2cea611c0a91845311e0528c459036310e23b881e98830e4c1be49ab861a2792318c311135618c41794b898672306c5c44c3f814a1fea602c0a51809262623d883292332464237846b131130f63e88471106d30ee4198469106d2c6645c84691179183658c805e858b0b14306497988f6261a4bac97508d225e261cc81d08d220824adc95b08d2257a4f2c3ef13ca180e1c7860296b70c5c5ad89c2986f11ec4ae42c3871e0b0a02cc17700b129b65368058986b02944144c33814a209a4d6c171135930c6234875e985f02943f7471b8152029438d4c2d888603aa615c10108e9301e0528c0698530e441618c0296cb05c406642c7862e2a02161c2c705862d925cbc83308da1f42519ca33172d2ebe5c28baf055d309e23d8826984b052408a4c23814a1ff2610c1730b76172451c4c1f8b92296a608c009182124760118588923324742348918983b04c4118812c9837008c2c64c19843a2b3a60bc5fb170930561098130982707dc0834c1195ca))) (q (q (ReplayFast.packedGroup 6 0xf5c592459d864603ea039c59d00e52aae0b88be092db0e3c55545cd802e25b21afc3630b9903de07b835e82430a840904b5f85422d7a1bcc2a106f1155614a8554955b01345564bc188f6312a5d7c4db17852eb624e8c0896e3125c5b84a2d802a28b25d3c4830d892e760d387c293530a7c4d44b7788ee1b7a515c2a1145523e623b847911f12c1e0e8826b033525ae23b896a95cb2b940268b06918f11dc23c88c6917f2ddc45f4b9788ee1f1a556c1b315ca30545564b7788fe22ea47ac47d11e92bce5728af296b711fc36f4b4b89061c2a4d7c483133d04d64d781349677004c08d4af9809a059a579c04d181d2ab62cf81b312ce2c02555c5fb0bbe2eba31dc2a10c752a7e1a382cc9537013c62a49fd8a7e27f2348c0a50f9d199e052880a8cb71a4432d80d30ccd205e05288168fdb02943f64a93890a252e23d88f2872f0e5c4a5477788fe1dda544c1f717b12a1e006832681eb03cc07a80b092db046c08e813f0311259e11181b702610fe61f683f892cb04c4284850b087a2f3a1fccaf307f116a62d4896c9267120c4a6483d92961dde23b8942832f30a40528197012d16f623b880e83d70fc449941e388062a7a0cbc7770056002454380a5032e078c24f89df09ae07ac0b3816b18ea16f42888a0f108e11fc42045118fae11fc3ea41e3814a00340158777032e2a1c288849908ce135c00481eb02ce05ac63a85bd03c6283c632882083c731943e7419780561ddc0528a8700c6078c0cb883c83c7003424c818303c6119a288c5110666018c632896512cd2a1e3bb8a87001a126401585fc950f00ac3bb84dd13be02940318c65103929de1018b7d023a051c0c4824f14e3086429d4a67871e0fda51dc43d0ac91dde3bb8c651475295623f87f694770294015800d147611dc40d8c83092e17f251dc0a50056003440f8835092e17f44be4a398ab201c241fc20305051fce0d08ac48eef018c015800d0a2231d4199858f170a02943f9883b103a0d1c1bc87770c0e20fa41ec0a51079273627c8b2f13991c8e39188ec92f725ec23b8982912f11fc44b483988ee20e2445c89308ee222a50ac1a90c79187e30f89ca941300842c649bf890e11f44df49cd87c214624dfc483131d1cce18787328e0b1c1423f870092cb11fc4b24985990625f623b8c7e904711fc4114967970a259a4afc49909a51bd624186f491f7120c4c848e589061bea034c30f00d123261f78a6717891d4623e87509183232423b88c0918b0cec59a48b9871e314245bc30f055121461f687e98b1a28542f68a548fcf0e3c51d47dd8a0221023edc4770fe11e360c9834e8ee7003438ec4d913e5169e63585a68c1711f4301c4831069176e2c78a568b730fc42ed45a7871e27343014585861e1c7222cc39107ef14441f6833314e107a6052882e82a7029441140638152018a091c1a718f9018e03180a503d222da031cc750b7a0fdc05281e900c600ac0a989df09ae07ac55b816b141e04142c681230fcd054e63a858f07ee14441a38391014a0034015837903d2116424187db00c605cc0a9814f03521e3222cc3f70a220d1c05281e90b4e1f920f4c0a5001a00ac1fb837900c6214422c81e913be16e426e84d70c161f7423f882e88b32144006802b07ee0de403182a50b0a11fc23b897b014a087422c81310ee606842db89a712fa2b14472458590a2018c47481730b0a08743f44851814a0fdc031851118ea0d1c2de885103d21fd423f87730fed22de64584830fbd219e21e856a90a3163c2de8a3889f7213c23f84fa909f23e423c88ee906f120c47047e38fc61fa654489828fc711dc5fd47dd93022ddc4c241e98056277c0f481eb025e2a1c55b477389ba087409781310266072c0de810717ae31ea391c47f11d11b4e1a382d08d4b11fc47d469f89062672280c477106d13ee23b88f289d3047c23e8c5c894b11dc4af4153848a0fc40a98b6d075217d42f982cf094a29da07fc47f10b1018e274806301fe2152182c47710a1018e1fb802b00c6277c26e80ff09f611dc1824459826204bc1a38c73036e0b340758b0300721162031c0ff07ee13ec28080628c3702943e5406388fe1f2c03188668a0313ec09d8c750b1e0fdc288834701fe00ac0068379014a1db430387d889f70fdc07f87d500c6140444944bf88fe219a0a9c3f106fe13cc2fa89a7097e054a07fc3f709d204ec07f839109f6186c24f800900561a7c23b87310d4a2d2a34fc6a916961cd230dc0ff005600342888c75068e163c05283790fca1e1c3ed87e90c0f06a456245d988421a2a2d5c4770e6103fe002802b063a0dd415280a501fe31d42d584770ef21b5426fc01d09bd116600482cd05d61154228845906d22edc180849b080503fe07f85d88b571b442d587748bb300241a38b3b059a0bac24d85cd88aa11441b4840306010fde09d83f7188d17061c882a88b5700742c644fb8056001427d431d95f20c722d4c47712c515ee23f887e89d304ec27484830af602942d3c7790042137a2bdc3470a230e445ce44fb96b628241f544e98276120c1c880cb014a207a26fc3911891124e0c0811c891b12740b4441587e60bca09dc0a9027630ca206c47f116d0fee27d8bad09f10f56241884e830b06140b04379893627a2193c4e113c10c765938aa902822ab4097811b039209e411b829a860b) (ReplayFast.packedGroup 6 0xe741c08c3881ef114422a8463092e15ac1ff83810a0d02be03c8457051e235a03cc26704d609b432b828f00f2104433b80af0cfe0f8446b40af84d6098413380f70d0209b432b8079081e19ec208867716c2104c3398449088e102c12b8291050e0d3c32f843908b60f7c1f18651015e08b433886790a0619bc137848f0cca174c31081c7038618e4321866b0ac601dc25d81bd0cea0b3c0e040f784d6099c136865700f2103c33d8287086e12a203cc26b04ce01e4340885f050e15ac136826b04ce195c130866f0a46194a03cc26b04ce320433e885f07ce19c43a3845b00f20f8433f848f07ad01e642f874708b60f1c135826707ce19c4640867d06ba322c136865704c20fa433f848f083601e4216851280f3128c0798291050e165405680f70c2a190c26285d1097619ac33a8079169218240de43e987d202aa20dc26b04ce217c136865704c219bc2af841b08b5157e135826707ae0984337826f07ce19c41e88c810cfa0d74645826d0cae03cc229841f0a2719e41ee80aa883f10b428185950c7e189c2af85130a3a13942a643d784d6099c1f38671190219f41ae885f083e0f5c22d867907c610b428185910ca11ae605c86b89917099c13585750cfa320614884ce90bf09ac133826d0cae098442f866e91af13bc28d402d804e00b4068865087cf09b413582670cae0984337874707ce217c22d48758ca213bc12043e784ce09ac13683e70cad217e06980d50cbe10e433d474784da09ac133865704c219bc20dc41b0ca7035433d44d18ad61a021f3c3df07ce02aa254c5230ad50d3e135826104ce19bc13680d30cad09a606980d50cbe19ec21c80ec815f19f425484d0815b034c33740ab815619440568676815702bc055865280230044023834f04d2018219ec42b06791c9e393874711ae05e439c472790ea1c9c0bb885e91ab235446b84c311b11d1e0b981710e8d317e098827f050e310c11b8c3d03ea135c09780c101920f74104814101a130f612d82750535303e08e811b03da2f565ea8afe845709e411542f7954e11ac51282f70c6d2fe64e88b6115e92f16191861291a30ef4168466d861e2322330c3950726232a32ec39111a116ae2e485af01ad07560ea84ce80f716ac39a40798cc201e403d865c8cc3198403b866c977b12742b54071848a01c2158c2b107ae0b3a5dbc43b01f60d84592434b86960f1462f8086970f126c54d461183ea07c45eb825b05350ece22f8ac307760eca07cc0f90c2108ae07c822a96e303e45fc4b2581f22c921ebc0f907ad0c9607c832496c303e45e2468381f21a0a53bc0f914ed173607c85cc865703e41954b5181f22eda0a1c0f902850d2e07c834a969f03e45b041c581f207120c6c0f903190e6607c8398967b03e45a74b3381f22e1a0c4c0f903112c3e07c8b50831703e40c543c581f20f12343c0f90d0d2c0607c8b0095ff03e457f4b0581f22cca18fc0f9063d2b1e07c8b3c94bb03e452e49f581f22c12309c0f913e915be07c861285ef03e417b44ad81f215ba22dc0f908b50a6e07c829a876703e41688435139e0e141d98bbc856703e4190846b0afa0acc00182e105be2dc4512845b083612b425a81d516512af61f68b0e93fb087c60749ed809e2dc2119c0c30466034235ac473158d1ab62358321154e000c07d46a9802a18ea351c321092e12b2350c46913f916660dd8130853316344b6407380e6160a14bc495053a27b2149c4d90a150a360c18c3c81f303e414b829305320a3435184770d4103f6270825303e903e605280f901fa320435a8abd014a322c35486ac805f166401746a988fe1aa2647c39115011ad62438abd0d69323623584b482bb12740ae827c8c6f0c8431b4c8b81f203f46404c8589b231fa640c21f018131fe24a86a6826b007c09a4c7b89ba07c2635c1d10291319e13b8254951f135c5474c5d847a1ae262ac41d0741314609f81fb16ad312e21d83c0989329ec28c4683988604c413f829a83a7080c2388682808b11cc00d814503a60112623c21d188704bc0e581308d6715b42bb843d0d652b7e26e850911460f6c11d4a7983ae028a1ebc3d7083e116a49dc27904ea0a24143820909ae07d22a8c2670aa110862108ade92570e7c53c83a08ac3092457341eb898e07ac49544c787de0fcc49d433d857e0cf225bc4bb098e12dc2b04c3d88da04625fcc27917f130e62b58506986701240c0816097c705f40a281188c23135c101861083a7074c08c4afb88420e824e1c39315f6270a192c22f175a0c944ed442588ba01245f18424922f135c0f94911843604ba484c7a507e61ed2443c88707de0fc44884887922e0fcc4844879910e0fcc1f88878817f02fc2218a610261079e24f82a10bd62bcc0f34c2d893e014412681b102d12d5e00d8b569857001408e4b3989322ce260cc051093e0592257c46d095d30561018471022d2c7e26e83bf043e143a20cc419080d2c4e0528b129147137410e850e8b9702942e5489d916a22741c988a2916b0e541c888b487870f0c1e083d9059903ae05280ea8833100c20c8b1e982305fc0ff816708ba118c08e800503e502160428c2d0111303e26e81f498131374270856697f7086c09546118c2207ca5f3c3b701a203025f0c4b1095a2f661358bcf883e15425e2c41707ae10cc22d4bc3861e0bca592c62301f6)) (q (ReplayFast.packedGroup 6 0x95e14f821f09ba27f412b8466844716342f085ed04de0b02109c3ef171508061118213053507f60fe820105350e2638881770f090e16190846b0c6e0f7c15d4383800a076c16743818bba27243f3437787e2187c5b64373945e09142d5436b95a2283a1b3c2391531051614d8189028a04520c3c46d0c122c140c3413982721f82128c25105350d8e023809501090a3624c828d005a2d321b0c21b1886317c14d429395aa0efc1498b1b0a190d76270825313b600240f94089810e2fb4044435b86b620141c8882c86b70e4c1ca87fc86af26341c9897680bb198432e88ea806300c402e434f814e138c10d834103e10b5616a8afc8683096c4da433d867e29a218dc9ed009e0e641a08aa683a72a3c11a81d284b7096c5eb8c4306350cde1c981f90b150c6e11b829a86330d8c1b8808685df117c28584f103e10b761a0830285b30b3c62582cc84d7117c097811b025a08ac08c422792ce310c14d41dd836e2d720dcc2a1143904a6113813d053503be1458215029102b63528900810309ac1408c09154a02042b588670ace113c10e8bf10a3611c41018c2b151d0206040852d04d60a040dc852b0a4a072c0568c47025e2c5405c830700060452056c0ad01020a040dc81cf04d614ac29284af03961ad460a8c47025e15b458a86b30172086c21e811505a2005c16c40ad8102094c14081b9039e09ac2958525095e072c60a81af048606840568c470d6502b605680ef090204a4474895712fe0ce418685e8825325e461b833907de26ac4e988f681df03bc24087a881df12043e087b113561f0a071c79908ee1e52056c6b5181502061408aa5181209ac09481ff04060a6c0e58359035e1ad40ee81f5043a086c2b68567162a1acc16e80ef087a0e9c1bc811905a2001c00b8c7f05b202b407182ef0f2e1e6c040879285df1fec19c880716221ff2071c8cf08ee2332056c6b505ba046400b800718fe0b6407180ad05de1fba056c2dd0232001c63f8017015a20bc40c8081105102b662283ef015a2e245a3877a85b31fe44058815015a279440641dd83ba310a094c1ef03e604a416c42ef8722196c1d587f684d70a0455281c9053609ac0c5818902aa15bc604811303de087409485770ace2c8c22e853283730924129829b154a06e216ec45d08da2fa216cc00513890b261688a6917f103e627080f8856b000c15a82f9059909be164837705e909b61dc8269871209661c282d1139e10d420b8b6b08b5095e23182d10a1e110413b8b7283bf09d457f41c5809607120edc43b1649071e139811d023608c457f41c388e60c720e0c49b144d03e612980d383e6034c0fa40f7853a003a079c33b061e0bc2069c22f156a2adc5a0856e8173076c0ef827c816f1194230816702ca047459881cb187902be53080c8815b0c342c240ab83ea07b423184ad02cd024e118829a811f0d6c19e4083850e0a440de407985c60b32032c54f04d62cfa02ac0f9151d00de12c853c805b0764594402784d6099c130826d051e19bc32b80f300f20d5c22b802d0cee104404180550c860dcc1b8836706da19f433886750ce615d415380ab019e034405b8027006e181433485e309220b7202ac02d00f2099c135826d04c2023c143828f0cde195c04186770822115c1ab80f30156033c0688027015a19f41b7836506d619c45c786750ce6019415380b700aa1a6c049844a815b02ac147845701a2009c06782870cde020c33b841106ae03cc2ba80af00aa19cc1b483610ce219d405b857f0c0a17e42f180ad0cbe02e433c82bf05b20e441d740b7885610c433c80b90cbd02be2ba8677082211441ab845501e61904049844b01a60354134865f0cf602e405b8679070610ac1a08674810719dc1e783c90ca219e406986b90cbd00b603c826b04ce020c33e836f0ce200b41e883d310ea19fa016c26d04d6099c32b8079010619f41b5867308260dcc321805506ca19d4032836f0ce2115c1ab845501e60984337828f050e00b404985ef015e179415282d905de0c6415f867b066e19e422583810d32005449540af850e099c13582610cde09b432b807906ae020c33e83730c860dac339805508260a3c22b836f0ce200b404983650cea11540798bd3073e13bc33f857308962dfc2148679070219ea049c597012601ac134408384d60984133866f04da195c329807908ae1154136826b04ce195c130866f015e19fc041851d0a8e150c291868104de0704339841301ee19e41c083a083830d5c1b6836906c2190c3388675038e123c21784b6810709ac13380af0cfe01e4228835708aa0a1c041836d06d20d8432186710cea071c1e8848f03821534251831b09920ffc3078375070217e433c82bf08560eb427f85030ad21a020e0c07908a21154202826b04ce020c32082fb09d9020e1358267015e01e4228845504da195c3398413010607041c084028383152c13582670cfe01e422882870cf2134407bc3cd0aea01e41ab845504da09ac133865701e60984337826f0a0610b420f8a0b091e12ec33883630ce9020e136826b04ce195c3398413015e19fc2ba84c100f211441ab845501e609843378291050e153407b85690d0209bc0e084b10932125c1ff83810cf20f34281842d069e282c32f84bb097a19d43358083037907062358bd281ef130422b845108aa03dc5f0845f08d6) (q (ReplayFast.packedGroup 6 0xf8c165805b008a030c03f8bb08733004c02a426194c62eca12cc50904ee14ac5de8c66825302a427183bb04b22b0a077c20308e2135c547823501de086c094826103e509b626d826c84b7096c0f8408f8796023a15fc1a7034a0e62047c42b057e023c2f883b0888311042b2445b8876116a258c95107e224e2257c18315f10cfe4f18a0c8177125c6464079802a28dc03c82e3150a00ac19f80bb007d0dbe1308baa86cb0d941b786ac895711ac24b8be0895329fc4eb81c307be0ba2252cb8d0d5a1332134c4e3015209a217bc01900960bda226c44d089e0e82119c2330191128e3d784c30f59124606e8372891f005400740f7802a03da246c1a7147104ee09d8019037111d600b81b8851730b414d419f8522074455f40a38332067c24640898112028c4f5828b15410b7602782dc8173099c05c4389848a0fc42794317862e0e221f5c17707d50e262e18acc82f30e2438981790efd040e0b98a65020504f609e813f05350e1624c8ae480230254008431b809e0c841c28a2505760adc18d83a085870b0c6014411803a1042237c62318aa03ea234c013023111962a2854108e9040e0b9810288a306b40aac247053501d6395847f0e5101061c78ad3140d00f6164820d088e00ac22f807515520504009803d02aa07fc5b8804082ab28140aa81f2839b0b040e682df18b510de23c8436839b0b040e684368087087c021443788ee1d9a0e6c479058101d60158461143d00f655481410079010e0158b210482321a01ec003008600f403a81cd13490b0662c87310eba0b7c23f8760854f1d8423f875c8447088c15382c0814f119421b80a70f6e11a4237444b861e10c2053c465087a256c48c84610056123c00f84511706112c1878025128230ec053843112e9123e244894108df10f44ad8919091e31844ba443d887a25042378919091e31d44ba448f814e30ea237c45d08de1edc54d8941087b10f42238c3a88df1634234c02108cb30ec2238b1888a31c0c23486fe889730c43ad444784360b2221ec489163110de244894088630e441ebc3ef15ed0f3e230845f08ba22321dac3cf03e10d9e1f1836715321f14144828f15c609521a4c46909fa12d41c58bb8866f0a2c19b431f90e611b449e42fd867606a44e942df843a0b26621802b08be184411b81f080b30c4406e805883c31584571820d053504ee015800500120c8c4e883af027616cc51b8b6b05be0d1c1a285d908b504ee0158b3305fa0b2206ac02b001227441d78ab30f120f7c1a4845a80cb0784015800500120b34468831f08b60adc180402b805611cc03280d5014a1f4206ac0d500ca00ac239847708f231343ea80c711250356015847317de019443b4027804e153a032c0d517de01940528bf481ab01945f78bf280cb04ec1da806501aa00ac23780a50fb901961eb80a500ca1f6a1ebc0a500ca1fd21dac0a5005611ac41980a5005611ac448433783ae0212181c3030ede007c3604303804210da032c30308fa029403287e508ee0c0e0328303014a1f82181c0a50c05078617083b480cb00ac235800908de117422f847303c227d40d681b1087a019405280a90606111c015846b086220ac015846b03f23244418868f18690c0e015846b001211bc22e845f08e607844fa81ad036210f403280a9000a0f1457980a508620cdc1818345169e0f5c225802b08de11ac420883b108a07e41c98688889700ac237850103f20e4c25c4337805611bc23584070896210441d8337108a07e41f785390d19112e015846f089611dc1f78a5105c61dd419d8213081e1c0a225c02b08de11ac19bc8251042207429c83f1066d112611e8b54888f00ac237882c887b2eb412981ef041a087413e829b0a92292221bc01d0d9510d6144814a88632ba45ac82cc885f0b3421d83c506a10f9e252896880570f9c0158a90885b11e4469442988ee200a20fc4791249106e493847f1251105e24189148827292c620441186222702207ca6f1881102e2ed8a2e81ab0e4c0fc8173141e0da42dd85b70b4a269c05a80d502a1101605287ea87cf11dc1f3440383620a6a1ffc005001218321f4c48312350f9e01587ff00562fbc481891b090611fc44f80c7123d08061008b3c860f0c1c43643d7968a15aa183c47710d50c0e166845d00120b44183868706050f4e00482d115c2022211ac4f909fa0f8411a43cf84b607d21e6cbe701910f260e481cd00bd0f1e0d78201044d071e0f981c718f5076e00a8a8505c60f140ed82cc878b2de45344129846204a21d3c21d15bd0a0e238828286d70e9c3154257814a095a173c01505cd0da61c9836a81df0a2407740b7801602da016c473005900c61b48030838700540e142b3892e0aca1d9c46b0d450ebe00c859c875b004c5f1432f848e304218ec0130639029e05383b28507005c53b41938a1610f4284402d89560cbc0c98601050600b44fc83a687572bbc09643a78d6a006c2be8a7f09ee00b4259439d802628aa146c01b051a29fa01fc63b0542003c01f804b1539021e0028009011a021c18c839d13d50c660048319142109fe13f827901810e261c4817102e61c520bcc17102f21e4204ec03f08b60f7404f809d03ae0f121cfc47b131d0e761b680fa87331f0438b83170f310d0614082750a61079621e81e485cf0b9c15c83e3007d09be5d7821d0681) (ReplayFast.packedGroup 6 0x123e261802b0d51039614f82e301ca123a2bac4db189d0d7e166835f05d515ce2fa862d0cc515c6425856d07f2214a039c01d00e515b61c8884a844b08943b6456988ee2e8221ccb9f1109006600c8a008833086c34a4233893e01442ea85710832113c21c82328acf21740cb886287130e24437456583fa2dd22b1c49709a515864ea8acc8abf09141bb43898ab20e2221bc6d108ee1b5220fc41f0e1d0bd61f685591572294c17a42a7886e0a9a26ac70508f213522a6c49d15c915260948bca8a7f01a429f409d802a0b8c0948a85013a0b322a3c29f190910ee2e28bc2813b10ec16c8457013905460b881508a870c3c2e0454188fe23ba291c3ed061e148c4f38abc8a7f04a43ab409d87ba114c04e453d8a062582217c01505c610bc167453382521eec3aa453182461492157c89d055d14be444888a8a5b209c23c882e8a3b1474470452b8e5a1cca293c1af066e04b2292c8a108ee227a249c0170925110651d844105a10d8e24b8a9a812b02541e98b6306660d8c0d08ac08a470c3c4de8bc28a4311fc23c88348a3b11fc471451b92d62582289c47d11f5143623e89208a1720e4421450388fe140a283c97308f2258a281c47912b91406411881e89f3243423f890e886b310c0978435037513de24186d489e711dc3e844f18dbe11dc36e442988521ffa277c4871695108624389ae883f11e4383436d823631ac08e405b853e0b8c51b8a2d001e0db402d8a9c87a3107c210426d8fae0f443e94129815209b44df812883c311fc3fa40b9841a08540f080b9053509a61ac829b03fe091c5454129815204a4136897d04d1135623b870a883f11dc20f44c988e6130a262c8c7117d12be00b805487a30e1c3e540c388c6030a1dec21d07790d86052836081e32a9407842db87a20b6a0aec4c902b90966015825889570a7c215419f83ae067a252c32109550cde0e5833687930a441e440878056021a0e3c4dd038d0c6e235831a88a306c4228403d88da00f21dfcb29094907864fd81e0843f126425740bb864202ea021c21f0085095e14f895e816f0efc12b4007800e02da233c02b0ee50b260158be481e30b2460740e981e203a2210c91f08fe246a1dcc42110890d3e52a87f484d309a41a783b9117d0d3e054826d069e320a21ec47f0fad108623f884880c310840304343868629a2216c0a50fad0ffe05286c887fb02943e643e9812a0ffa1c1c8030af21c7a1b3c0a519110d262448c7685ff007c47242f9809a070217bc48912590b7623e8c58856b120c244890485630bc44db82ae821331f40b98108814f120c0534293930e0e1c4c7424188fa246a0f2cba307160aec18489c0838313842624179885a233209bc47d121504d61298ae6807f00fc4564121891224d2072c02b0705029e23e87008147120c39d403f8912126c5ca8a9b172a00fc02880a3038a2c2c05380e50242048a072c45708a6006419180e50d15048601f8121032e03e2053c0a3172a029c0e240a3972a126c54d803f023e028a091c47d07d104162418487124900fe5ca849b153613a45ca803f038a04840538105024604d42c484830b761e6436287b905ee29643e04135803e04ec3614123804206942c485c908fa31f4241891b05ee261a082c04b0936041424186c50f72007c16b81350b1a29cc0b5817312da0c243e086a10f85041624d82a1004228242c4896d0b920b7423e8b5f08ce13542438992814f0b944df403f972a2e1c01f80a7003e00845d340a789d22e545c3811f0b121724241847d0f0e296c0b8875c807f2e545c3803f014e01e60108bbe807f126c15081c109860cf41718015150a117c01582cd001e00fc1a282f905fe0ad41208079056214bc299827706ce0a4c0f240a7972a2e1c053847d02f1029e0908b95170e16242e484e90b1a177c2fd87e7014e2eec16e8378814f13a45ca8b8709360a8426a846705ba041409b80a702461ee216ec1a518fa11f421e41798e7e23345558794820b16242c689b10b76177c0fb810502d605e429f834881ab0c8c16e80d486830de401580f8814713840514209803e1ba2051c0510936094c5d689db039206fc143828916820d0405181ef0a7e0822090c48308fa24fc4bb83fd024200ac5d28487131d13b610781f082870a7426e821d09da0b24098812f0bfa25940d8814302be2b5c0f78add074e113c2b544ed843a1374623812f162e2592271c4490295136e2cf8af3036601342618c0d14860cda1dbc26f076d134605282ca864b065c165415d892a138412980fd13f62b9c0ae83248993087407e425b814a138410d825b147d12b60248a2082bb08dc0ae812d095a058a0aec1ad02ba151c14d42f58a420bd2262c32501f9087e052821e85df17dc506421f877e087c177825685870e3c16144bb897603f2261c015150a0b8c5db82cc89830ea435544bb950e12ea25ec527046912ee270832500160c9a192c253064a07ca25cc0fd001a12d225bc30f150112d607e802b064d040e0fb810288570b244f443c581822cdc06243bd826213740408b6887772a940c58c14876f087426e829d05be04bc62381db0bfa052c1478237047e030c0f743b185be17f2165c4dd043a0ed20c9c01505c6064a12cc00503270b3c1e283bd1649030e0c9825880870efc021825680ff11cc00a82e314d628dc23783b705ce))))) (q (q (q (ReplayFast.packedGroup 6 0x9740a583e916ca1d3a03bc0110062199c014403182da01dc01480a508f60b142e48031043a04c40d08ac50fe100c601880be80ef00a4602801183ce00a4052819700221fe40cb8c06802300a45f5802b000a0c6c0b88077019a035419189d108c60e2c00880dd11b22514122815081bb0e2c1f88b6d0bea16b44d381a7041d033603b81710052001418d8beb03321c9c06688d902ce1d22066c00506360fc4066873908fe03741b488dd11b6259c623821d09ba07f426688d503de097c32c40cd819a11fc0b440778052001418d8171005605cc06a832313a2118c1c5801107e22db42fa85ad134e01dc0d3c005001209145178ba901ad05ce5f580a509021fd4052883b02e603341f88173090a0dcc06e876680ef121403b41718052001418d8beb02da253446f894902e603341824011988e08744b2812f047e089c008814a82db00a40528481108905465b681730d6d02b65b68a13145d01de4a588dc80d7140c28d403f890a267a01bc245034e0bd40a88740805300a401ac419009a06cc34a859f183a085419b8b010536118c12381f304c60582018c0310902250a018c485101d00a601482cb0fc500a612b8031080e0b2c220803f006e01ac1f780ad00521fd4521821b03ba06bc09785650266104c47b402987de1fa452882cb14aa0b2c14f8a43043607740d7812f0aca04cc50b8413018223f403e80770ab200d4325865500521b92035c2cb0a3900de08f82cb00d60cc41f7835f048a102c0b88a5702e605b42d8858f01b2035c56281a104e204b4521813308260dc40d585cf0c6a00dc4ec839107050dc652b858f158a0684073824505ea1c840238579011a318c403435f86620b2c1dc83ef0596290c10d81dd035e04bc2b281330826268423f899c86630b2c1988501048a0fc41658a43043607740d081af025e159456281330b8e104c317896f0cc625a2198c2cb0a0d00fe12b803f10ca2254018887d14ae163c56281a114861f52182c47f12a10b164dc89c90b120b1431942f9890202fa176c2a10ac509b6240847b11dd095e165823282e305c4248423381d208963bb8396841f11fc46e41a78e8624a40b88a2e82d312c446e895109221d3207fc0dd01fd059e06e817101ff0fc41b940f7859603a62408485073d032e2408982813b120404e40bf890a210a04ec485130501d622a8457074100fe24085770662120c21c8075007e027406580e910961df405f833b170903a624e84e104a60a7c518842b030a00ac13e846503e6057427a8a8c817f02fc01f8075093a10e442681850af5032e24e825305f217ac0cb884a813b032c21c80bf01ee10bc0658075013a03a412d82130d9103de426887b076e27ba074c77d04b61db2065c03f00ea1274270825302ce17ac3e440bf807e0d0403ac483019600fc21c829f01d203fc1af80bf032e03dc16584ad0a8601d205fc2ed0f020cec52783a905a202fc2e587cc81ff03a417680cb087210bc07480cb01ee001401580a503ca03fc1ff40f781d20bb40658879087202743f48a5101ee089207fc01d0ed903de521821b025e285c1e2409d8db2084c3be403f807e05a41ea403f8906027401f843900861f2402182cb032e1f3204ec0ff013a096c288403f8ad200fc04e8439076e138414b825b01ed05a604e825b09e503de13687ce807f027421c803f01ee03fc02187c881ef10e404e849b04b6061421e40e98196027421c80f702d22134434819701d105a60b484f2830b0a7c1d84169808603fc0528a2b00a2127c52e8b5104360f141a2812f006605a207bc43901ee21341db857a81ef13cc04e8051019610e405280f704660d1402880a501ee0c140b4c0a514ba086c1e28a6108920f32065c4830195059e052804d02d2059c0fa81f3036a083c2b740cb88720274629887907860ff40d380cb010a212c2b880ff04ae299c42b4085809a06cc293859f0d2a294460e82150536021412383710072061453c40cb90b621c41c283910196223a0d3c0430832216c0d3824307550ff64268bf70af50f0e21c857501390eae425856d07da15c450686090bea10ec392409d813a0cc21c6c0a514e90d7e42d856d118a1df204ec09d189d069e42c856d075502261a3804f091e04ec044409d813a069c30d835e834f069c21c43898b1e1fcc60641a7834e02940cb83fd0fb20edc12282f50859069e16581a70fb21f5c12282f4834f0b2c52b858f148606845628896813b10e40d3809d0f0622044308879035209140388a390aae1f3c58f887e813b069c21c8389013a159c1db84be813b065c05283fd076e02721c4c2cb097e069c19a82cb0fb21db43eb824503520fc451c409d827602743ec876d0d92091400e8a1486bf0b2c25f43358436290c0dd8bd7127607b217ec21b086a290a0d3c439034e1a4405280090da60d1c1e9830107860bf421f80870acd0c061a382cd076e0874097803906bd0bf636983a9068e065c1e1843f010e0e244384087868e123c09d8086834f0b2c018888110c221fc43c855900e2068452187ce80630b2c31d8a9b0da60d1c0278463059a0ed41ec821b15b60f042938b03086600c418040e9859615ea070c3ed034e09144d1807115820bf42e4855d0ab60cd42d789c901ae03645b680e1071a03a21d5c57316d907661d581d9152d15f61f98bc31656272a2bbc1291109) (ReplayFast.packedGroup 6 0x24e2055c2cb105e02ac476403f893e17f201bc023006713fc3f14023806600c40cb802305962f32011c031032e0b2c0118033006200fc60d8037182d00fe2408032806f0fc401f40238062065c165803300622f3424080bf0046065c07c89fb09c2247430b85bb090a210c4cb8a3f081200dc0fb81bd039e07244d685290ecd02fe0cb80f9152500ce018819705961ef41128031006602fc0a680d4817f065c05f84d7076a033410d87f6817f065c05f83810b762614521821b078a04bc2248133020e07dc0f68bd708a206ea05fc84711fa290c10d83c5145606b40978449148d00ce01880bf0065030e10d8984817f05340cb8335130900ce01881970066135c1da80cd04360782019c0bf0062065c06b8a83003a11fc01980c30fe900ce0cb8a5d158e28ac1a28a6101b20fc42dc8b4705a60c240f1845305b2086c1e28b13025e00cc06840d9908a1c3410d83c5006604ba06bc47f108223dc055ca4304360f140288c2d025e112405540cd876a083452e845101a502fe12d8984806300c405f8c0a813b309c268809c817f00c405f87a101d2137410e8c47026204bc0de813304ea24740f785bb182502fe05f80e9006102fe10e829d096a050a01dc3c5025e00ec528403180621e7c01880e300620edc3de4097864e00ac0e04031812e00c405bc4d1102613442de4097844a00c605f8097019a0b7c05b821d05960edc09881a1110e035c61180311011035e10e812f0262311c0c284dd0362057c0f7823703fa2da443383e4819b033406ac0c3130903361e889851486029410d8447035a0f1409781db09c502fe04b80bf07a202fc26e818505be02dc10e849f026204bc0dd813317ae07bc0fb81070b6e03344048803134e181a066c7eb0187029419a40ab88a202aa05fc0bf076e05340618984817f0edc05f84fa81870bf422384c2817f0edc19e8051158e03944c280a5011b086c0464097812e096c21440af853e13844f080af0056057204bc0bf04b6025a05fc25b076e2612057c4e104a60c9c24e84b504fa00ac10a853504ce2b9a014c3b306ca00a204ac339004616341118ac8811b04c41e2844901a2113c1ee80ae80330a7400c408b972e1efa017c01d012200ba042c4770e0501c60948224802300340948232801b00440068071092a02140c287e2810b00440388495001a13840c284ab052e28c401580b9035e04b40eb808b066602141e8808d07220ac2046c011001a01c424a818509c20a5c2558a31005602e40d7808507a204b40e881d906120c3c25981cd0a8a067a042c00d002201c424a8185012901c6008800d0a9a2e1c046807109b2259c05f888305960614623821d001200140428131025e07bc0d0813303ee08dc5ef8107053616ec13280c312aa244c2998abb14f9030e0318109119502fe0068071018e023406180bf032e2002061c00d00e2031c008808d0a9a02fc0cb87eb0022003403880c3017e0a7c01589f709b208740428131025e07bc0d081330205030e04680bf032e0c1a05fc2cb00e102565c3806a811b00341db8071802200345c3854d04b61404038884f04b625f414940718022096c23f8838801b00442a68011012a01c4015800d09c227ca038c09500e21fb404a807117d60234052881717ba2042046c071012a00ac00883790119025603882cb0449023623f892f070e2512038c26d01ee01c4008800d00561c740744085843a04c40978249018608fc1e3407181ee2fac05280e917ba262201bc40915122fea014c0bb03aa0eca008c01100522fdc3f14029802200a40048071006e029429380851196018c473872318e6259c10e84dd0ad60332042c08d006e00a40088071110602146118063080e00240528527105620644148a3307e611fc38d81e918e6259c10e84dd0ad604c409785090a1e08fc1ed8095078e02fc416835b074609940fc8684811b00a400880a5106102160388011006e00a40528363184601de031882880e3004463c8011005200dc038802b03b6001400480a5076e149c60681a1036e20c41228ac50b9216bc4dc881907e62b0420a80d701b20ccc18480db01ce0b3416882bb06320b841e0844d00ce135c0fe8a310942129c0ca8235143100de0088bfd17fd00460148197002201dc01b8c53014a2fdc04284f8806f00440148009011a0294293803718e6259c0c2821d09ba15ac25080cd825e1424287823f163a02564b3821d025e08fc14d83db014a31740988c7301d613740158005001207f456b854b03b2052c0ef84b309fa10741a540378052065c03b81790052065c0088077011a029420d83070012149c06a80cd14ae02542c7803681ab03341c48a56819b065c61f408d80ee0044014819700120d1c36982cd07520f6405283d306020f0421f808d0342106c1bf85fb0b1e2b143f540bf800a0024195818d00cd01de00884db00520044038802b03b6002403b80a5076e149c60681a1017e295c2c78ac5069d02fe1f8851d103e091451c815280ef00a400883b7014a0ee2038c343068e1b4c04382cd00ca0e32018c197080a01c461f401180222fdc112802900222fdc05282f880230044018807703d602fc112821d0262068460f8071958a01c42e485571392130445140bf80522fac008803103d6253446f847f12a2311c10e84dd025e04c44b28133047e104c1e3894f15ae)) (q (ReplayFast.packedGroup 6 0x120c25b8768812f065c02a8013002e0e4404b8025003e1afc08386f2812f065c02a8017011e122425b874e80ef018c02080dd012e005c41f8055014a122403b880c812f018c020809701be038400980dd05fd038606e8055014a1c6c41882450af9037e241853e80c7010401c80fd00c6005c02a80a50a1a1a740708a9080c7018c06f850d0406001448b824300260fb4047801f0d9a010c376848d0dd5037e101847101ba015408e80a51406221c0b584911011018e031801301be023c244890681bf0094104408f87da080c00289170486160c177862d0716037c28f4063840611c406e8055023a0294443816b0912057c48340418296010403180170206023c0cb8391135204844b887ab00420e92090c04100c6052c04781030906005c0cb89a90f52042650488b8811f023c081c041029602cc1c880e509060fdc4ce40e594ce144a059c0390245018e23e8063008226fc021881a811f00e409b40638082052c031808f0166041c07240b3811e0e4445b876a811f0e442418a67116e1da2031c14b0072018c241892280c7120c0ae89268083052c01c812105ee0ad41c881450082253c08182ef07f20c24010801f128e1e8c3c686f08083005c499839102020fb40848b3502060bbc1fc8063090e17d42f9830b090611f40108125063e269c2d085d7029e2bf40b5808f023a07dc02080b3045a0b6a0a2c391004a0b0c177869e8243052c01c82f7056a0e440908145129e1dac01284b6828b0e4408382ef004a1d2a090c3910586120c090866d0e9d048616181070e9103f601c80dd082d032e0fd8b2e812f03740904039823e122401c809718ee00b600d8b7d040618ac0e884d700aa11cc0164097807220dc23980cb0986025c01c88f507da11f447880630dc5032e01c8348812f00e4030c0dd117900e6244801b08e6047c0a5815500aa135c5be8203014a18ac0e88039101600b604b8a1b07f6108c0168a3701f900e6101862b09ae11cc065814d00362df40658147040618ac0b580550012135c23980dd098e05a4016818f028a0fec62482190a76090c4dd830901f60aec01c806082d303742638933040618ac0b5847d09221d120afc4910e31032e00d8b7d040618ac0e884d700aa11cc08f80cb012e03f401683fa8197080c315816b00362df402a80a509ae047c0af802d0195057e315801b08e605461fd823f06d9032e06e84c70d9e006c23980cb02a21bca065c0cb09221afa07ec203003611cc07e836c82ab006c14e80dd02aa02940af8169136601fc17b416982aa05a402189be82d3057c0a584890dde24c406e81eb00c5057e0aa815f01ba029414e801b136601fc5ca415f82aa052c244815f0086108400d8473019613ba0afc15f0de6253c0b3c3ef00c5057e00d847301961bc40aec39302120bbc2fa8125134e2b12065c01f019505565368b95029611cc261848308fa2644428801f0da1054e00f86d682a3006c23980cb1265025e11f8a3d012e31220a6c08d146e29ac21189cc81fb0a245b780fd0a75052e06e8c7081972a5417785ed07161414065414383f60a6a07ec255051e09540ff80fc808f011c4d941158bbe0b5205ec63b010e02f4369410987da3102032c34700ca18ea083c30f02070e4419f80ca81fb0a4412e8c2481ef008400f86c681b3009406c40ef849a0552075c17d0232072c0b040e989260604024842508ba117c08a8a4102ca07c411881450889039e57884cf15d611542a88b3881cb11f43af40e3834a2e7206ec1291729036e241847d023e22ac63489ab13190366010879c81af007c13040d58096126c5e240cd809a27c2065c3ed05e5030e241870c817f10fc3694089867a022202dc2a50a55005600a805a816f2a941de40af828203ba055c12905b102765528268812f04a412c4065867a019204ac9bf09890236094819280e3155401140118022008a006c00d0045018e54a85fb188100fe0118c4e806f0acc25283bf00520a445e74033834a1582011c03700660edc0118bea806f00cc01b802304de220a01bc02300660c941834033804614ba018c27508a20952011c02304de03a4011826f00e1008e01b80330f6212040198037007e1ed401187a500621e7414f809d09ba087416f82cb0262018c0d08909080e1ebc58687b103761e3c0ec8bd70502091456085ff0d2500fe0198037011a2f22019c095006600dc01f4095890a00ce01b8033017e02540198037004600c404b809d09a208740c282cb106220ac098806306760684560882909321fba04ec037006625ea04bc8190086256204ac03704b62034046c033006e008c018803b04b620bc04682cb08ce1fbc6108828811b096c40c4033806e00ca01dc29f012e002401d40378062065c16580370f7900ee16584e101fa094c24e84bb15ce09f427a80ae806f00c401b8095013900de01b808d015600c40cb82cb013a00ec285409d8062065c165809c811b00dc04640ab816e20f2046c031032e0b2c046850a806f00dc27f822509fe027401881970a4200ee10d803b14850276011806a806f13fc0188197006e04c40978c43029611241e28984806f13fc06140238046027401b403f984e1344065403780460a840188037017e00fc01581e900c617f424b8c34807f008c01f814d05960cd4417403f854202ac0158c2f007e07a205fc80d09a2) (q (ReplayFast.packedGroup 6 0x18a055c12901ba018a051c8a9061a22c204fc461063a003204cc29f0002287c36d4005954a137410e8c7b025e07bc002802b17aa047204bc1ff040613741d3809703e9020610183a7010204c2049caa516e204b201ec141154a023c0978a05007a08540c4403b82822442018cbc7004600ec01887bc80cb2d4c35880aa80632a9416582df016e0014018403b80ca026401d829f0046080c31489ff012608742cc409388e2080c4ff85cd09c2027c0028b7d023a024c58382350a75027e101847109c2245c25e8a8e80cb2f1c04f85b500ca028a053cb6705d60d44227845b16a50196011806517ae085429d40a38146027c2da80230a92015405281970ee1028e011809f0b6a00141658a8f015e08541dd4031840600c408e40998132008a04fc09f178d028634183cc813f008c2728099816e1ef204bc08104ee04f45ed4093849e092409e408f82822cea044caa501120d64077408986b219145768402807309d401c4041818203241fa8239008101de1088076810f0d64028832f154a0a2a008c023155a004203ccb0f04960942019cc01033a00cc4ee40778442062a033c129001a11b418e4031843a14ec098825d0061019600d820503161ad431582070279018e03188a708f622ea031cbc109022292030c78b003a1b8202fc9bf172a0166021860a808f0e3c45b4041847a045a01cc1cb037d00862708062801302940104001937e00040048547172900860fd84ec8013000400483410041009624d82a10c510086000800909360a8431489bf09d2120c012803900820024000849b02022e545af804305ca2a6c0e2804700421de2023c2410b1a160c64788b9134e0afc1e78acd0ec9009606e80090082004c01c848312ee260448a8025008620aa012c025126e163408a40398082002400080dd01aa00e45ca404189060024000849b008201645ca804304822a6c08f80470f0d016606e848312ee260448a86fb072a035a020c009000211cc1bc400980021384020849d04a6013c02f84710406245c29d835d0012001413c80eb01262df2027c1ff02fe2e62020c4e90002017c08f848308fa052c4558b9518d226fc52b859b152a016438082830eb900de1f789c28003000401b84d708e2277c01b820308e2135c0008bb508fa120c01b84d70002080c238849301ba047c020804f18e2048c4558b950a26148c3ae40578406245c547847109ae08d41b7855308a6074a020c20309ae2e442388013075a032c08e817f07f60a6c020824d14e21462027c471003618ac0a88b56806f000401b805f01ba013c02b40378002127c15080dd137e13742fe802b006e034c121847d0906144c1608c7106ae0dda02fc05f01ba018406d8c7080c3047c5ca84c90a61017e06e805798e211f4241811f115626340b38700809f11b424c818300260eb4073811c806f00b4015845d002606040248425155e03a402f816503f6026461e403388ae033a016c01703020124197802d08ba00ac164816501d20f240a1402d80920cbc0c0801709262cb4558805f03ae0a6c1268c33036a297c0508455080100a614d824d042e07d2000c00109d1007e00d80288003047c0a5801f002e000402a8197172a00b429840018002052c00f8033023e00dc0cb8530808f04244204037800211d400f40338276012c191801701ba11cc4e883af07be2bec033816b0c26013c57a834d08aa11341c582a106a6011c05684831089007e289814b000200dc01980570026048c030801f014d01861c882dd058e26fc1768c6880af080c2388055023a065c501816b01fd00de019811f005a2e52019c001029600cc5ca803701ba00e403c8060806f037401c80130c76065c091402988e60c8401482bb17b20daa019c0570066007c061403380022e540a580570066163404384dd0906018c3b4892700ca2662019c01b006e01dc07b84830ed2266401987c6810f121c24181051172266a02bc057137d01de05e863b011202fc043405782962e54021805700c2007c27b406587220b1a031c2a1092e1a9a030c48308fa263408f8a830a61015e5ca80430296000408f801b006e0194181805d03ee120c2c6861d08fa015c3b2899501c6158202bc39300ad01763158b5703a22a8c147814880af13ac29c8986809f0bec15b80fb069a0aea022ca7b0475010622983e10aa62d0a012c2a1004a0364406804f136500e60098473067a0b8c2478a6b08de0b9c1f18045013d00060008837007202cc020819700aa004c00b80010722015c39e805d0dcd015e1c8819700aa005c02b405d861e2a545e840398166010400080dd0072017403088ff0912039446f406187ee0d2202bc3ed141a17d42e28bc30145010603080018072010403181370002005c02a819700ed000601c804100c604dc101808f032e0e4402a8a8f122e004c1058243012e305409987510002007c1bb86f680030e442c0858700020d542df85a3138e175c0ba816f0912049c07a81a3191e0ab41be837b062a0c4c02b82d30752109c1e580b1016a0b3c11486af0509025e020803900c604dc0cb8203122e090c02a801302d60d5400f86f4811f03744a9407786ce0152031c0410406135c0318077032e01545478917002e004c1218097011e007c06f8043083e0e442388b810a6e08d206fc01f02a6041c35d408f832e015400b8391011e) (ReplayFast.packedGroup 6 0x22aa024c03f005e01340248001009e145406f839100b60f5a027c02d0b4e0042026c001118200b405e8010805f00fc024803f072200bc00180010abe01ea019c02d00660042017c02f009230a422c80108093000400a403f80be02bc00688548007001c44d811f000611e408f80dd007d000e2a08002807f23e4001401f853a125c269801e8007000c06e88f280232e540578011001a315a01ec03d180207fc0498ace8023004403b403583fe033a001c003113100ce54f8b9b0da500be02b88aa805b0af4011c0ad00230374119400f825e04cc09881a100e62914017400b815e070c0064009835e06dc14d4007800e26fc0014007800e01640014007972a000a002c12900c9000e011800300aa008c004800701120012003c03500110016003804f001200143f14007804600cc016806300160044003800e8067002401f8032801f16a4007870d0ed210444cc400f842611dc3834007802201241f38023000e01340048b27005a0fc4024806300e22e2c0424007809a008c0048007011e124c028400780060134004802306b2001c007806d053604f4034406d8046002410a8b3c80a3008c00480a90092018c008806b00f201c2024c0630016013c0018023001201341ac8011080e0124249808f023a046c04d817f0a9e04f402380110006008c004804d023a014408d817f027a01ac0d8813f0a2e0fc403683f1016e01bc207404980c601fc0018007001e01240fb83f10726103c5bd833b13861d8a003c003009a008c00480c9000d01fe0048011000a01aa031c00b0012008c1ac8003099a013c02680110b6a1ef40548051063a047401681f704ce018c3d3808b07da01fc4e1871480ff0e4c5bd4063880e1ec43d787b50946242429c8696801701340058acb00c501e603584d5067600742c685ed054e11dc23f8619131501c64ca870908221d92005c003009a008c004800b00f204fc11b811a80c71274004802306b202e425c40338006003c024800901420134011814108d2018c0194069966208bc0ab812a809f008c02780088007000c004802306b22a94197829b03620934584810d02c10196053845700c9018e011803b001100ce0388032809f027410a824d13690136004804f0362117c22e800900460d64552804c809f008c004845f08ba0d6460e812d0262043c0b18273009b013c14d4023801200d4011401980360152004c0111156018c00a800918ca14c2004c01900c6002424c846b01620252004c07b002a002400888ab07de18c431240098012215200ac0ab18dd00260318101009a002400c8101009a002400d80cd0f0e01a4080804d0012006c066807f0d9611cc535801501962a6203fc101009a002400d80cd0f0e02ac03484f100360a7c03f800e80d30044455801d13820c2414680690622084c39a40698426230a026c0ab002222cc071872f00d2039429880a301c21e1c026809901ce179c2eb82ab115d039e00888ab015601a40728531014622cc3ef82f106662b5420640e19156007407986db0bce175c07082ae81cb0a7c055801b019a003c3c3801d0fbe1b6c03fc0e100fd01a605580e30e5e004445588b300d2006c06687870b1a0cec2f6817b0c320c2414688b080d302ac071872f002222ac034853081c70a7c0248017001d020614e801b001d019e040806680830204020409981020262070c0810731037e04084ae819b02040664035810200d205cc08101710056040801481bb020416540db81020f1203fc08100fd036604081b881af02041e640d5810209fa069c081038d033e04080f080ab020402a40c5810226a2060c0810c7502ce0408ad881430204514409f8102031204bc0810181003e040800e810f02040fa4011812e004463780ab0023127c0438010812f01841ba8087001901860568095008604e202bc08108e901460be80a0808f0a24059403f8546027a01cc08103d9001604080350046001410e8096805702042bc4029810227c200cc081003100262988009189e00a4040829f149a01342a1839108620c2402d8b39043e14dc1218b8103821cda014cc531155002601f8039030605fc0c0817d02520a7c0048047005222ac02d802b116a2322015c081053e080c51a813500ad00a6040829f00a20e7407c802b060617f414c80570a29002604087870252010c00484d70a2a22d401488ab073a2a0c00e8b5b00c100a602d82a8801302040048028808f0204231815b02b2044c0074039807e1e1c0678047007222ac00e8c6080731e1c023801d093e014460c8ab70072305414c8514808f011c4558081073a13c2023c08101a60e6428a804700f5034e22586bc819f020401f829f0092288a064c10b025e08ac09640c38f5a1d4c01786f8817f0a54147819b166101e61ac849d00f102a61ac8200814b110c21f82d0814305fc10040818152028400680a501022612050c05f014a04e2040c005043a0202015c02b00ef0004031402b800211cc292800100560e74629805108e214540948787093e01dc45786dd003a0a6203bc00100560e746298787025211c428a8077003a2dda03bc051093e0a646364067825200340c8806700ee04bc09f80a0817b151c04a40b78c92139c32340b580ea12a2059c28704f61a0a058c29f0bf9001e0038118815f02a409482570155028e455830f0146061c39740ad972a)))) (q (q (ReplayFast.packedGroup 4 0xe2c03a8b9305d2025c04f812f0262031c1d4813300fa161c4e3837b0f66003c23c80c2804302bc01e800d00420ae403a841d0049008600380af001a006c01e8473002e02fc04080490166034404b81310d0601f40414017815e0034024801700ce0084194832d004a0ae405982e8804b02bc024800d003611cc226834d07422c941f1809e804302bc00680b513ad005e057800d003611cc3158b31002e099c1b04017815e001c00684730092010404080bb0b26014a002c023007e00840128017000a00bc05780dd043614b2017c0310026137c019400f815e1bf40078758800b00fc0108017025e004c0178005004500be009812f027e008c06b80a5008e03b2002c0030262068401880dd00660074007863d048600e4088800501b20a9a00bc021007e00940118003009204c40d0802f009a0b5c0278017062e11dc23c80dd132e0e441b1803a802f005c06e82a6809f00bc05787e308ee031c415404d802600ce06e84d4805f005c06e82a701ba00bc1c88033116e14f2017c0dd005d012610d803d81ba261201dc8b700d500be05787e2802f005c0628022802700ec0094025804a0082009caa50026050401e402581ba0f42010c531007e000401788c1009222ac01080af0002009445a80030002015c31283eb00f5008600088c10042) (ReplayFast.packedGroup 3 0xc01f8001000a002400d802301821e1c0078473011a1b7c28a8b5f1182007c461853911760cf4265805d00161cd40fb804502ee0244013864f09161932007c00500120252005c39b14f21ad2004c0af001200640064009815e0124006800b154a004c0078025026202bc006801b0092005c007813d154a002406a8031003a10da007c0af0092003400d80cf154a1ad4095826b0ade09d4043400b815e003c0248131005600340058021025e009406d803c804b285c5c982b8804302bc628800c801f02bc0068013001d005e05780350019003e00380af0092003400d8473007a020400b80bf004229fc4eb82d30166)) (q (ReplayFast.packedGroup 2 0x2401f8001001e11cc0168011011a13c401f80050012001c00d802d002203143c38473000622ac00e81e4800f00fc000800500120052001c005007e00640018005001e00fc2398023011a2d7c00f80090002006c06087870016001c0d480430c4a01ec181856080170014011803f0036012c0144007800e) (q (ReplayFast.packedGroup 1 0x404002803f003600b400880010012006428a8473001e034c0fb801308ee002c0038003115600dc39a4013807e000400780050012010c3f0400b800a) (ReplayFast.packedGroup 0 0x5f00c20004057800c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17217 : (runProg 6 (evenMask 217) (s17217,get4 s17217 0) p17217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h11 h13 h50 h51 h57 h67 h74 h77 h89 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s17217 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R Z7357 u11 11),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,(R u89 Z1340 89),(R Z2343 u77 77),Z3756⟩,⟨⟨Z342,Z7545,Z342,Z342⟩,(R u96 Z1607 96),(R u51 (R u49 Z2587 49) 51),Z5442⟩,⟨⟨Z883,Z7687,Z883,Z883⟩,Z1919,(R u51 Z3004 51),(R (R Z6870 u116 116) u119 119)⟩,⟨⟨Z1127,(R Z7827 u119 119),Z1127,Z1127⟩,Z2110,Z3319,Z7085⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7374 u11 11),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1403,(R u112 Z2387 112),Z3858⟩,⟨⟨Z404,(R Z7593 u119 119),Z404,Z404⟩,(R u113 (R u65 Z1704 65) 113),(R Z2731 u119 119),(R (R Z6272 u11 11) u116 116)⟩,⟨⟨Z942,(R Z7758 u116 116),Z942,Z942⟩,Z1956,(R (R Z3131 u53 53) u57 57),(R Z6930 u11 11)⟩,⟨⟨Z1148,Z7852,Z1148,Z1148⟩,(R Z2185 u74 74),Z3412,(R Z7141 u119 119)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7392 u11 11) u119 119),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1458 96),(R u112 Z2435 112),Z4320⟩,⟨⟨(R Z559 u67 67),(R Z7622 u116 116),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u51 Z1773 51),Z2840,(R Z6732 u11 11)⟩,⟨⟨Z1018,(R Z7784 u116 116),Z1018,Z1018⟩,Z2007,Z3190,(R Z6997 u119 119)⟩,⟨(R Z1200 u119 119),Z2238,Z3512,(R Z7163 u119 119)⟩⟩,⟨⟨⟨Z295,Z7504,Z295,Z295⟩,(R u96 Z1549 96),(R u113 Z2509 113),Z5214⟩,⟨⟨(R u13 (R u10 Z678 10) 13),(R Z7663 u119 119),(R u13 (R u10 Z678 10) 13),(R u13 (R u10 Z678 10) 13)⟩,Z1846,(R u113 (R u89 Z2937 89) 113),Z6816⟩,⟨⟨(R Z1089 u81 81),(R Z7806 u116 116),(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u112 Z2058 112),Z3235,(R Z7025 u116 116)⟩,⟨(R u89 Z1286 89),(R u112 Z2280 112),Z3651,(R (R Z7326 u11 11) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7361 u11 11),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1359 u74 74),(R Z2347 u77 77),Z3762⟩,⟨⟨(R Z349 u67 67),(R (R Z7553 u116 116) u119 119),(R Z349 u67 67),(R Z349 u67 67)⟩,(R u96 Z1644 96),(R u51 (R u49 Z2591 49) 51),Z5636⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7741,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1924,(R Z3047 u115 115),(R Z6878 u119 119)⟩,⟨⟨Z1133,(R Z7834 u116 116),Z1133,Z1133⟩,Z2135,Z3325,(R Z7103 u119 119)⟩⟩,⟨⟨⟨Z146,(R Z7378 u11 11),Z146,Z146⟩,(R u32 Z1425 32),(R u48 Z2403 48),Z3866⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z7605,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R (R Z1733 u33 33) u50 50),Z2774,(R Z6434 u119 119)⟩,⟨⟨Z967,Z7768,Z967,Z967⟩,Z1962,Z3141,(R Z6955 u119 119)⟩,⟨Z1164,Z2189,Z3433,(R Z7148 u119 119)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7397 u11 11),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u89 Z1499 89),(R u48 Z2463 48),Z4896⟩,⟨⟨(R Z564 u67 67),(R Z7629 u119 119),(R Z564 u67 67),(R Z564 u67 67)⟩,(R Z1787 u33 33),Z2866,(R Z6765 u11 11)⟩,⟨⟨(R Z1040 u116 116),Z7790,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2018,Z3194,(R Z7005 u119 119)⟩,⟨(R u96 Z1229 96),(R u48 Z2243 48),Z3524,(R Z7307 u11 11)⟩⟩,⟨⟨⟨Z299,Z7523,Z299,Z299⟩,(R u96 Z1559 96),(R u113 Z2553 113),Z5314⟩,⟨⟨(R Z749 u11 11),(R Z7669 u119 119),(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z1869 u116 116),(R (R Z2970 u50 50) u57 57),Z6839⟩,⟨⟨(R Z1094 u81 81),(R Z7812 u119 119),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u112 Z2067 112),Z3260,(R Z7033 u119 119)⟩,⟨(R u89 Z1296 89),(R u112 Z2287 112),Z3665,(R Z7331 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7365 u11 11),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1394,(R u48 Z2361 48),Z3829⟩,⟨⟨Z354,(R Z7561 u119 119),Z354,Z354⟩,(R u96 Z1649 96),Z2647,Z5732⟩,⟨⟨Z923,Z7747,Z923,Z923⟩,Z1934,Z3054,Z6887⟩,⟨⟨Z1139,(R (R Z7839 u116 116) u119 119),Z1139,Z1139⟩,(R u10 Z2145 10),Z3333,Z7113⟩⟩,⟨⟨⟨Z180,(R Z7382 u11 11),Z180,Z180⟩,(R u96 Z1444 96),(R u48 Z2410 48),Z3871⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z7613,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,Z1752,Z2783,(R (R Z6658 u116 116) u119 119)⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7773,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1970,Z3153,(R Z6965 u116 116)⟩,⟨Z1185,(R Z2214 u11 11),Z3449,(R Z7154 u119 119)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7495 u116 116),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1507,(R u112 Z2474 112),Z4953⟩,⟨⟨(R Z617 u74 74),Z7649,(R Z617 u74 74),(R Z617 u74 74)⟩,(R (R Z1817 u67 67) u115 115),(R Z2892 u116 116),(R (R Z6773 u11 11) u116 116)⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7796,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R Z2027 u119 119),Z3207,(R Z7010 u116 116)⟩,⟨(R u96 Z1238 96),(R u48 Z2259 48),Z3613,(R (R Z7314 u11 11) u116 116)⟩⟩,⟨⟨⟨Z310,Z7530,Z310,Z310⟩,(R u32 Z1580 32),(R u113 Z2557 113),Z5433⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7675 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2987,Z6853⟩,⟨⟨Z1101,Z7816,Z1101,Z1101⟩,(R u112 Z2074 112),(R u48 (R u32 Z3280 32) 48),(R Z7058 u11 11)⟩,⟨(R u89 (R Z1304 u81 81) 89),(R u13 Z2314 13),Z3684,(R (R Z7337 u11 11) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7370 u11 11),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u89 Z1399 89),(R u112 Z2376 112),Z3847⟩,⟨⟨Z391,(R Z7572 u116 116),Z391,Z391⟩,(R u96 Z1655 96),(R u113 Z2714 113),Z5955⟩,⟨⟨(R Z932 u81 81),(R Z7754 u116 116),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1946,(R Z3103 u116 116),(R Z6923 u11 11)⟩,⟨⟨Z1144,(R Z7845 u119 119),Z1144,Z1144⟩,Z2176,Z3352,(R Z7133 u119 119)⟩⟩,⟨⟨⟨Z186,(R (R Z7386 u11 11) u116 116),Z186,Z186⟩,(R u96 Z1451 96),(R u112 Z2431 112),Z3880⟩,⟨⟨Z545,(R Z7618 u116 116),Z545,Z545⟩,Z1762,(R u51 Z2792 51),(R Z6696 u119 119)⟩,⟨⟨Z1005,Z7780,Z1005,Z1005⟩,Z1990,Z3163,Z6973⟩,⟨(R Z1196 u119 119),Z2229,Z3493,(R (R Z7159 u116 116) u119 119)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7499,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u32 Z1535 32),(R u112 Z2485 112),Z5098⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),(R Z7656 u119 119),(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,Z1840,(R u113 Z2930 113),Z6793⟩,⟨⟨Z1077,Z7801,Z1077,Z1077⟩,(R u48 Z2032 48),Z3222,Z7020⟩,⟨(R u96 Z1245 96),(R u112 Z2273 112),Z3635,(R Z7319 u11 11)⟩⟩,⟨⟨⟨Z335,Z7539,Z335,Z335⟩,(R u96 Z1603 96),(R u51 (R u49 Z2577 49) 51),Z5437⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7683 u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1901,Z2994,(R Z6863 u116 116)⟩,⟨⟨Z1114,(R Z7820 u116 116),Z1114,Z1114⟩,(R (R Z2105 u9 9) u33 33),(R u112 (R u96 Z3306 96) 112),(R (R Z7064 u11 11) u119 119)⟩,⟨(R u10 Z1327 10),Z2333,Z3704,(R Z7353 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7358 u11 11) u119 119),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u89 Z1342 89),(R Z2344 u77 77),Z3758⟩,⟨⟨Z346,(R Z7546 u116 116),Z346,Z346⟩,(R u96 Z1608 96),(R u51 (R u49 Z2588 49) 51),Z5516⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7735 u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1920,Z3005,(R Z6871 u116 116)⟩,⟨⟨Z1128,(R Z7828 u119 119),Z1128,Z1128⟩,Z2131,Z3321,Z7087⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7375 u11 11),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1404,(R u112 Z2388 112),Z3860⟩,⟨⟨Z405,Z7594,Z405,Z405⟩,(R u113 (R u65 Z1705 65) 113),Z2734,(R (R Z6278 u11 11) u119 119)⟩,⟨⟨(R u51 Z946 51),(R Z7763 u119 119),(R u51 Z946 51),(R u51 Z946 51)⟩,Z1957,Z3134,(R Z6931 u11 11)⟩,⟨Z1159,(R Z2186 u74 74),Z3417,Z7142⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7393 u11 11) u119 119),(R Z191 u67 67),(R Z191 u67 67)⟩,Z1466,(R u112 Z2436 112),Z4800⟩,⟨⟨(R Z560 u67 67),(R Z7623 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u51 Z1775 51),Z2841,Z6738⟩,⟨⟨Z1023,(R Z7785 u116 116),Z1023,Z1023⟩,Z2010,Z3191,Z6999⟩,⟨(R u32 Z1210 32),Z2239,Z3517,(R Z7167 u119 119)⟩⟩,⟨⟨⟨Z296,Z7505,Z296,Z296⟩,(R u96 Z1556 96),(R u113 Z2515 113),Z5230⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z7665,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,Z1848,(R u113 (R u89 Z2939 89) 113),(R Z6823 u116 116)⟩,⟨⟨(R Z1090 u81 81),(R Z7807 u116 116),(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u112 Z2061 112),Z3236,(R Z7027 u119 119)⟩,⟨(R u89 Z1290 89),(R u112 Z2281 112),Z3656,(R Z7327 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7362 u11 11),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1360,Z2348,Z3764⟩,⟨⟨(R Z351 u67 67),(R Z7555 u116 116),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1645 96),(R u51 Z2633 51),Z5637⟩,⟨⟨Z920,(R Z7742 u116 116),Z920,Z920⟩,Z1925,(R Z3049 u115 115),(R Z6879 u119 119)⟩,⟨⟨Z1134,(R Z7835 u116 116),Z1134,Z1134⟩,Z2136,Z3326,Z7105⟩⟩,⟨⟨⟨Z149,(R (R Z7379 u11 11) u119 119),Z149,Z149⟩,(R u32 Z1430 32),(R u48 Z2406 48),Z3868⟩,⟨⟨(R u10 Z471 10),(R Z7606 u116 116),(R u10 Z471 10),(R u10 Z471 10)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2780,(R Z6436 u119 119)⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z7769,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1966,Z3146,Z6957⟩,⟨Z1173,Z2203,Z3436,Z7149⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7491,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1501,(R u48 Z2471 48),Z4897⟩,⟨⟨(R Z590 u11 11),Z7645,(R Z590 u11 11),(R Z590 u11 11)⟩,(R Z1812 u115 115),(R (R Z2887 u116 116) u119 119),(R Z6766 u11 11)⟩,⟨⟨(R Z1041 u116 116),(R Z7792 u119 119),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z2021,Z3202,Z7006⟩,⟨(R u96 Z1232 96),(R u48 Z2247 48),Z3525,(R Z7308 u11 11)⟩⟩,⟨⟨⟨Z300,(R Z7525 u116 116),Z300,Z300⟩,(R u96 Z1560 96),(R u113 Z2554 113),Z5418⟩,⟨⟨(R Z773 u77 77),Z7670,(R Z773 u77 77),(R Z773 u77 77)⟩,(R Z1870 u116 116),(R (R Z2971 u50 50) u57 57),(R Z6844 u119 119)⟩,⟨⟨Z1095,(R Z7813 u119 119),Z1095,Z1095⟩,(R u112 Z2070 112),(R Z3261 u119 119),Z7035⟩,⟨(R u89 Z1299 89),Z2295,Z3668,(R Z7333 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7366 u11 11) u119 119),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1395,(R u48 Z2363 48),Z3830⟩,⟨⟨Z375,(R Z7562 u119 119),Z375,Z375⟩,(R u96 Z1650 96),Z2648,Z5743⟩,⟨⟨Z926,Z7749,Z926,Z926⟩,Z1937,Z3073,Z6889⟩,⟨⟨Z1140,(R Z7840 u116 116),Z1140,Z1140⟩,(R u10 Z2146 10),Z3335,Z7129⟩⟩,⟨⟨⟨Z181,(R (R Z7383 u11 11) u116 116),Z181,Z181⟩,(R u96 Z1445 96),(R u112 Z2428 112),Z3872⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R Z7614 u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,Z1759,Z2784,(R (R Z6660 u116 116) u119 119)⟩,⟨⟨Z989,Z7775,Z989,Z989⟩,Z1977,Z3156,Z6966⟩,⟨Z1186,Z2217,Z3460,Z7156⟩⟩,⟨⟨⟨(R Z244 u77 77),Z7496,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u89 Z1510 89),(R u112 Z2477 112),Z4959⟩,⟨⟨(R u13 Z621 13),Z7650,(R u13 Z621 13),(R u13 Z621 13)⟩,Z1818,(R u113 Z2921 113),(R Z6774 u11 11)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7797 u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R Z2028 u119 119),Z3208,(R Z7016 u116 116)⟩,⟨(R u96 Z1241 96),(R u48 Z2260 48),Z3616,(R Z7315 u11 11)⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z7533 u116 116),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u96 Z1599 96),(R u113 Z2558 113),Z5434⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7676 u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2989,Z6855⟩,⟨⟨Z1102,Z7817,Z1102,Z1102⟩,(R u112 Z2076 112),(R u48 (R u32 Z3283 32) 48),(R Z7060 u11 11)⟩,⟨(R u89 (R Z1305 u81 81) 89),(R u13 Z2315 13),Z3697,(R Z7338 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z7371 u11 11) u116 116),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u89 Z1400 89),(R u112 Z2377 112),Z3848⟩,⟨⟨Z400,(R Z7574 u119 119),Z400,Z400⟩,(R u96 Z1658 96),(R u113 Z2724 113),Z6063⟩,⟨⟨(R Z933 u81 81),(R (R Z7755 u116 116) u119 119),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1953,(R Z3104 u116 116),(R Z6925 u11 11)⟩,⟨⟨Z1145,(R Z7849 u119 119),Z1145,Z1145⟩,Z2179,Z3380,Z7135⟩⟩,⟨⟨⟨Z187,(R (R Z7388 u11 11) u119 119),Z187,Z187⟩,(R u96 Z1452 96),(R u112 Z2432 112),Z3881⟩,⟨⟨Z548,(R (R Z7619 u116 116) u119 119),Z548,Z548⟩,Z1763,Z2795,(R Z6715 u11 11)⟩,⟨⟨Z1014,Z7781,Z1014,Z1014⟩,Z1993,Z3182,(R Z6978 u119 119)⟩,⟨(R Z1197 u119 119),Z2230,Z3495,(R Z7160 u116 116)⟩⟩,⟨⟨⟨Z277,Z7500,Z277,Z277⟩,(R u96 Z1546 96),(R u112 Z2487 112),Z5172⟩,⟨⟨Z671,Z7657,Z671,Z671⟩,Z1843,(R u113 Z2933 113),Z6811⟩,⟨⟨Z1078,(R Z7803 u116 116),Z1078,Z1078⟩,(R u48 Z2035 48),Z3225,(R Z7022 u116 116)⟩,⟨(R u89 Z1281 89),(R u112 Z2274 112),Z3637,(R Z7320 u11 11)⟩⟩,⟨⟨⟨Z336,(R Z7540 u116 116),Z336,Z336⟩,(R u96 Z1604 96),(R u51 (R u49 Z2578 49) 51),Z5438⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7684 u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1905,Z2996,(R Z6865 u119 119)⟩,⟨⟨Z1119,(R Z7821 u116 116),Z1119,Z1119⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u112 (R u96 Z3309 96) 112),(R Z7065 u11 11)⟩,⟨(R u89 Z1335 89),Z2335,Z3706,(R Z7354 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7359 u11 11),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1348,(R Z2345 u77 77),Z3760⟩,⟨⟨(R Z347 u67 67),(R Z7548 u119 119),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1642 32),(R u51 (R u49 Z2589 49) 51),Z5633⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7737 u119 119),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1922,(R u51 Z3007 51),(R Z6872 u116 116)⟩,⟨⟨Z1129,(R Z7829 u119 119),Z1129,Z1129⟩,Z2133,Z3322,Z7090⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z7376 u11 11),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1406,(R u112 Z2389 112),Z3862⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z7599 u116 116),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,Z1712,Z2754,(R Z6426 u116 116)⟩,⟨⟨(R u51 Z955 51),(R Z7764 u119 119),(R u51 Z955 51),(R u51 Z955 51)⟩,Z1959,Z3135,Z6946⟩,⟨Z1160,(R Z2187 u74 74),Z3418,Z7145⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7394 u11 11) u119 119),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u13 Z1486 13),(R u112 Z2437 112),Z4833⟩,⟨⟨(R Z562 u67 67),(R Z7627 u119 119),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1783,Z2861,(R Z6744 u119 119)⟩,⟨⟨Z1027,(R Z7787 u119 119),Z1027,Z1027⟩,Z2014,Z3192,(R Z7003 u116 116)⟩,⟨(R u32 Z1212 32),Z2241,Z3521,(R Z7168 u119 119)⟩⟩,⟨⟨⟨Z297,(R Z7508 u119 119),Z297,Z297⟩,(R u96 Z1557 96),(R u113 Z2516 113),Z5242⟩,⟨⟨(R (R Z720 u74 74) u77 77),(R Z7667 u116 116),(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,Z1853,Z2946,Z6826⟩,⟨⟨(R Z1091 u81 81),(R Z7808 u119 119),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u112 Z2064 112),(R Z3258 u119 119),(R Z7031 u119 119)⟩,⟨(R u89 Z1292 89),(R u112 Z2285 112),Z3660,(R (R Z7328 u11 11) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7363 u11 11),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u89 Z1388 89),(R u48 Z2350 48),Z3823⟩,⟨⟨(R Z352 u67 67),(R Z7557 u119 119),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1646 96),(R u51 Z2638 51),Z5645⟩,⟨⟨Z921,(R Z7744 u119 119),Z921,Z921⟩,Z1930,(R Z3050 u115 115),(R Z6880 u119 119)⟩,⟨⟨Z1137,(R (R Z7837 u116 116) u119 119),Z1137,Z1137⟩,(R u10 Z2140 10),Z3327,Z7106⟩⟩,⟨⟨⟨Z159,(R Z7380 u11 11),Z159,Z159⟩,(R u32 Z1432 32),(R u48 Z2407 48),Z3869⟩,⟨⟨(R u10 Z472 10),(R Z7608 u119 119),(R u10 Z472 10),(R u10 Z472 10)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2781,Z6442⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7770 u116 116),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z1967,Z3147,Z6961⟩,⟨Z1175,Z2210,Z3445,(R Z7152 u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7493,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u89 Z1503 89),(R u112 Z2472 112),Z4899⟩,⟨⟨(R Z612 u74 74),(R Z7646 u116 116),(R Z612 u74 74),(R Z612 u74 74)⟩,(R (R Z1814 u67 67) u115 115),(R (R Z2888 u116 116) u119 119),(R Z6769 u11 11)⟩,⟨⟨Z1042,(R Z7793 u119 119),Z1042,Z1042⟩,Z2025,Z3205,Z7007⟩,⟨(R u96 Z1235 96),(R u48 Z2248 48),Z3528,(R Z7310 u11 11)⟩⟩,⟨⟨⟨Z308,(R Z7527 u119 119),Z308,Z308⟩,(R u96 Z1561 96),(R u113 Z2555 113),Z5423⟩,⟨⟨(R Z774 u77 77),Z7671,(R Z774 u77 77),(R Z774 u77 77)⟩,Z1871,Z2978,Z6846⟩,⟨⟨Z1096,(R Z7814 u119 119),Z1096,Z1096⟩,(R u112 Z2071 112),(R Z3262 u119 119),(R Z7054 u11 11)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z2312,Z3670,(R Z7334 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7367 u11 11),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u89 Z1397 89),(R u48 Z2364 48),Z3831⟩,⟨⟨Z380,(R Z7563 u119 119),Z380,Z380⟩,(R u96 Z1652 96),(R u113 Z2712 113),Z5746⟩,⟨⟨(R Z930 u81 81),(R Z7750 u119 119),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1942,Z3077,Z6896⟩,⟨⟨Z1141,(R Z7843 u119 119),Z1141,Z1141⟩,(R u10 Z2156 10),Z3337,(R Z7131 u116 116)⟩⟩,⟨⟨⟨Z183,(R (R (R Z7384 u11 11) u116 116) u119 119),Z183,Z183⟩,(R u96 Z1446 96),(R u112 Z2429 112),Z3874⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z7615,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,Z1760,Z2785,(R Z6666 u116 116)⟩,⟨⟨Z992,(R Z7776 u116 116),Z992,Z992⟩,Z1980,Z3157,(R Z6967 u119 119)⟩,⟨Z1188,Z2223,Z3488,Z7157⟩⟩,⟨⟨⟨Z262,(R Z7497 u119 119),Z262,Z262⟩,(R Z1516 u77 77),(R u112 Z2478 112),Z5050⟩,⟨⟨(R u13 Z628 13),(R Z7654 u116 116),(R u13 Z628 13),(R u13 Z628 13)⟩,Z1821,(R u113 Z2924 113),(R (R Z6775 u11 11) u119 119)⟩,⟨⟨Z1070,Z7798,Z1070,Z1070⟩,(R Z2029 u119 119),Z3210,Z7017⟩,⟨(R u96 Z1242 96),(R u48 Z2261 48),Z3619,(R (R Z7316 u11 11) u119 119)⟩⟩,⟨⟨⟨Z329,Z7534,Z329,Z329⟩,(R u96 Z1600 96),(R Z2574 u116 116),Z5435⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7677 u116 116),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2990,(R Z6859 u119 119)⟩,⟨⟨Z1103,(R Z7818 u116 116),Z1103,Z1103⟩,Z2083,(R u48 (R u32 Z3284 32) 48),(R (R Z7062 u11 11) u116 116)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z2327,Z3701,(R (R Z7339 u11 11) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z7372 u11 11),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u89 Z1401 89),(R u112 Z2385 112),Z3849⟩,⟨⟨Z401,Z7590,Z401,Z401⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2725 113),(R Z6255 u11 11)⟩,⟨⟨(R Z934 u81 81),(R Z7756 u116 116),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1954,Z3105,(R Z6927 u11 11)⟩,⟨⟨Z1146,(R Z7850 u119 119),Z1146,Z1146⟩,Z2183,Z3385,Z7138⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z7390 u11 11),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1456 96),(R u112 Z2433 112),Z3884⟩,⟨⟨Z551,(R Z7620 u116 116),Z551,Z551⟩,Z1765,Z2796,Z6718⟩,⟨⟨Z1016,(R Z7782 u116 116),Z1016,Z1016⟩,Z2002,Z3184,Z6981⟩,⟨(R Z1198 u119 119),Z2232,Z3496,(R Z7161 u116 116)⟩⟩,⟨⟨⟨Z286,Z7502,Z286,Z286⟩,(R u96 Z1547 96),(R u113 Z2507 113),Z5208⟩,⟨⟨(R u13 (R u10 Z676 10) 13),Z7658,(R u13 (R u10 Z676 10) 13),(R u13 (R u10 Z676 10) 13)⟩,Z1844,(R u113 (R u89 Z2934 89) 113),(R Z6812 u116 116)⟩,⟨⟨Z1082,(R (R Z7804 u116 116) u119 119),Z1082,Z1082⟩,(R u48 Z2047 48),Z3226,(R (R Z7023 u116 116) u119 119)⟩,⟨(R u89 Z1283 89),(R u112 Z2275 112),Z3639,(R Z7324 u11 11)⟩⟩,⟨⟨⟨Z340,(R Z7542 u119 119),Z340,Z340⟩,(R u96 Z1605 96),(R u51 (R u49 Z2579 49) 51),Z5439⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7685,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1911,Z2997,Z6867⟩,⟨⟨Z1122,(R Z7822 u116 116),Z1122,Z1122⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3310 96) 112),Z7082⟩,⟨(R u89 Z1337 89),Z2338,Z3716,(R Z7355 u11 11)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z7360 u11 11),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1351,(R Z2346 u77 77),Z3761⟩,⟨⟨(R Z348 u67 67),Z7551,(R Z348 u67 67),(R Z348 u67 67)⟩,(R u96 Z1643 96),(R u51 (R u49 Z2590 49) 51),Z5634⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7740,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1923,(R Z3046 u115 115),(R Z6873 u116 116)⟩,⟨⟨Z1131,(R (R Z7833 u116 116) u119 119),Z1131,Z1131⟩,Z2134,Z3323,(R Z7101 u116 116)⟩⟩,⟨⟨⟨Z141,(R (R Z7377 u11 11) u116 116),Z141,Z141⟩,Z1411,(R u48 Z2402 48),Z3863⟩,⟨⟨(R u65 Z447 65),(R Z7601 u119 119),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1723,Z2769,(R Z6428 u116 116)⟩,⟨⟨(R Z957 u17 17),(R Z7765 u119 119),(R Z957 u17 17),(R Z957 u17 17)⟩,Z1960,Z3140,Z6950⟩,⟨Z1161,(R Z2188 u74 74),Z3420,(R Z7146 u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7395 u11 11),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u89 Z1497 89),(R u48 Z2456 48),Z4895⟩,⟨⟨(R Z563 u67 67),(R Z7628 u119 119),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u51 Z1785 51),Z2865,Z6747⟩,⟨⟨Z1029,Z7788,Z1029,Z1029⟩,Z2016,Z3193,Z7004⟩,⟨(R u32 Z1221 32),Z2242,Z3522,(R Z7169 u119 119)⟩⟩,⟨⟨⟨Z298,Z7510,Z298,Z298⟩,(R u96 Z1558 96),(R (R u113 (R Z2521 u81 81) 113) u115 115),Z5292⟩,⟨⟨Z724,Z7668,Z724,Z724⟩,Z1859,Z2959,Z6828⟩,⟨⟨(R Z1093 u81 81),Z7810,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u112 Z2065 112),(R Z3259 u119 119),(R Z7032 u119 119)⟩,⟨(R u89 Z1293 89),(R u112 Z2286 112),Z3661,(R Z7329 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R (R Z7364 u11 11) u116 116),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,(R u89 Z1389 89),(R u48 Z2352 48),Z3826⟩,⟨⟨Z353,Z7560,Z353,Z353⟩,(R u96 Z1648 96),Z2645,Z5648⟩,⟨⟨Z922,Z7746,Z922,Z922⟩,Z1931,(R Z3051 u115 115),Z6883⟩,⟨⟨Z1138,(R (R Z7838 u116 116) u119 119),Z1138,Z1138⟩,Z2144,Z3328,Z7111⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z7381 u11 11),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u96 Z1440 96),(R u48 Z2409 48),Z3870⟩,⟨⟨(R u10 Z478 10),(R Z7612 u116 116),(R u10 Z478 10),(R u10 Z478 10)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2782,Z6571⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z7772 u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1969,Z3152,Z6964⟩,⟨Z1180,(R Z2211 u11 11),Z3447,Z7153⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7494,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u89 Z1505 89),(R u112 Z2473 112),Z4901⟩,⟨⟨(R Z614 u74 74),(R Z7648 u119 119),(R Z614 u74 74),(R Z614 u74 74)⟩,(R (R Z1815 u67 67) u115 115),(R (R Z2891 u116 116) u119 119),(R Z6770 u11 11)⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7795,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R Z2026 u119 119),Z3206,Z7008⟩,⟨(R u96 Z1236 96),(R u48 Z2255 48),Z3538,(R Z7312 u11 11)⟩⟩,⟨⟨⟨Z309,Z7529,Z309,Z309⟩,(R u32 Z1576 32),(R u113 Z2556 113),Z5432⟩,⟨⟨Z775,(R (R Z7674 u116 116) u119 119),Z775,Z775⟩,Z1873,Z2984,Z6848⟩,⟨⟨Z1098,Z7815,Z1098,Z1098⟩,(R u112 Z2073 112),(R u48 (R u32 Z3274 32) 48),(R Z7055 u11 11)⟩,⟨(R u89 (R Z1302 u81 81) 89),(R u13 Z2313 13),Z3679,(R Z7336 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7368 u11 11),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u89 Z1398 89),(R u112 Z2375 112),Z3842⟩,⟨⟨Z383,Z7566,Z383,Z383⟩,(R u96 Z1653 96),(R u113 Z2713 113),Z5864⟩,⟨⟨(R Z931 u81 81),Z7753,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1943,(R Z3100 u116 116),(R Z6897 u119 119)⟩,⟨⟨Z1143,(R Z7844 u119 119),Z1143,Z1143⟩,Z2170,Z3339,Z7132⟩⟩,⟨⟨⟨Z184,(R (R Z7385 u11 11) u116 116),Z184,Z184⟩,(R u96 Z1450 96),(R u112 Z2430 112),Z3875⟩,⟨⟨Z539,Z7616,Z539,Z539⟩,Z1761,Z2786,(R Z6668 u116 116)⟩,⟨⟨Z993,(R Z7778 u119 119),Z993,Z993⟩,Z1988,Z3158,Z6970⟩,⟨Z1191,Z2224,Z3491,(R Z7158 u116 116)⟩⟩,⟨⟨⟨Z267,Z7498,Z267,Z267⟩,Z1519,(R u112 Z2481 112),Z5089⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),Z7655,(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,Z1834,(R u113 (R u89 Z2928 89) 113),(R Z6778 u11 11)⟩,⟨⟨Z1071,(R Z7799 u119 119),Z1071,Z1071⟩,Z2030,Z3211,(R Z7018 u119 119)⟩,⟨(R u96 Z1244 96),(R u112 Z2269 112),Z3632,(R Z7318 u11 11)⟩⟩,⟨⟨⟨Z334,(R Z7535 u119 119),Z334,Z334⟩,(R u96 Z1602 96),(R u51 (R u49 Z2576 49) 51),Z5436⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7682 u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1899,Z2991,Z6862⟩,⟨⟨Z1105,(R (R Z7819 u116 116) u119 119),Z1105,Z1105⟩,Z2084,(R u112 (R u96 Z3300 96) 112),(R Z7063 u11 11)⟩,⟨Z1307,Z2329,Z3703,(R Z7341 u11 11)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z7373 u11 11) u119 119),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u89 Z1402 89),(R u112 Z2386 112),Z3854⟩,⟨⟨Z403,(R Z7591 u116 116),Z403,Z403⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2726 113),(R (R Z6270 u11 11) u116 116)⟩,⟨⟨Z936,(R Z7757 u116 116),Z936,Z936⟩,Z1955,(R (R Z3130 u53 53) u57 57),(R (R Z6928 u11 11) u119 119)⟩,⟨⟨Z1147,(R Z7851 u119 119),Z1147,Z1147⟩,(R Z2184 u74 74),Z3399,(R Z7139 u116 116)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z7391 u11 11),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1457 96),(R u112 Z2434 112),Z3885⟩,⟨⟨Z557,(R Z7621 u116 116),Z557,Z557⟩,Z1770,(R u51 Z2805 51),Z6722⟩,⟨⟨Z1017,(R (R Z7783 u116 116) u119 119),Z1017,Z1017⟩,Z2004,Z3189,(R Z6995 u116 116)⟩,⟨(R Z1199 u119 119),Z2235,Z3500,(R Z7162 u116 116)⟩⟩,⟨⟨⟨Z294,Z7503,Z294,Z294⟩,(R u96 Z1548 96),(R u113 Z2508 113),Z5209⟩,⟨⟨(R u13 (R u10 Z677 10) 13),Z7659,(R u13 (R u10 Z677 10) 13),(R u13 (R u10 Z677 10) 13)⟩,Z1845,(R u113 Z2936 113),(R Z6814 u119 119)⟩,⟨⟨Z1083,(R Z7805 u116 116),Z1083,Z1083⟩,(R u48 Z2050 48),Z3234,(R Z7024 u116 116)⟩,⟨(R u89 Z1284 89),(R u112 Z2279 112),Z3641,(R Z7325 u11 11)⟩⟩,⟨⟨⟨Z341,Z7544,Z341,Z341⟩,(R u96 Z1606 96),(R u51 (R u49 Z2586 49) 51),Z5440⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7686,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1912,Z2999,(R Z6869 u116 116)⟩,⟨⟨Z1126,(R Z7823 u119 119),Z1126,Z1126⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3317,Z7083⟩,⟨(R u89 Z1338 89),Z2342,Z3721,(R (R Z7356 u11 11) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17217 ok17217)
