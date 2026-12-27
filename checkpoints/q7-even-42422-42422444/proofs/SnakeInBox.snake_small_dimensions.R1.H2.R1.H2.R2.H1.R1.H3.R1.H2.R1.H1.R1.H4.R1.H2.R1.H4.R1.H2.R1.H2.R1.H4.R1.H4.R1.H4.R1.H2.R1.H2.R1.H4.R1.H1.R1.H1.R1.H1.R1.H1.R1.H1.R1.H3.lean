import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16167 : Store4 := (node (node (node (node (node (node (lf 1589410) (lf 8781289767206029213708) (lf 1589410) (lf 1589410)) (node (lf 12685107381) (lf 1107996566926999602) (lf 12685107381) (lf 12685107381)) (lf 2007157) (lf 878297596123529256)) (node (node (lf 116560313385109) (lf 7748524301755060109326) (lf 116560313385109) (lf 116560313385109)) (lf 40136939708425) (lf 14093889002893308969022) (lf 927840490224205876)) (node (node (lf 3154452519) (lf 909811792090644506) (lf 3154452519) (lf 3154452519)) (lf 1744981) (lf 3457357) (lf 1144031964036055126)) (node (node (lf 32439284441139) (lf 115454224252966) (lf 32439284441139) (lf 32439284441139)) (lf 1761439) (lf 756694357796782104) (lf 2550431777))) (node (node (node (lf 42333143965709) (lf 1107962482066341900) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309023) (lf 1062957271447568452) (lf 4228309023) (lf 4228309023)) (lf 69827109511255) (lf 981891932425502760)) (node (node (lf 1269787) (lf 9224065672569438814228) (lf 1269787) (lf 1269787)) (lf 113263389532354) (lf 3547567) (lf 1116992774085738550)) (node (node (lf 33538124898341) (lf 9076743924857162055706) (lf 33538124898341) (lf 33538124898341)) (lf 12618104419557713788998) (lf 3490145) (lf 6420178585559972954128)) (node (node (lf 31339772796967) (lf 1071972167417741350) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 954870333587488792) (lf 1062957271447273505))) (node (node (node (lf 96217938927759) (lf 78067876003854) (lf 96217938927759) (lf 96217938927759)) (node (lf 499745) (lf 1099009158747635816) (lf 499745) (lf 499745)) (lf 16712122612) (lf 954870334929666092)) (node (node (lf 85837127663781805736280076) (lf 891794094777843732) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 129756131049668) (lf 3490079) (lf 954873083104755784)) (node (node (lf 25841409253391) (lf 137447141097508) (lf 25841409253391) (lf 25841409253391)) (lf 5973385241) (lf 3383707) (lf 6862945487022662680606)) (node (node (lf 16711622839) (lf 134148203626538) (lf 16711622839) (lf 16711622839)) (lf 68726792233005) (lf 954852741669879836) (lf 9002677715489687502856))) (node (node (node (lf 96766755176584) (lf 1098956382188912654) (lf 96766755176584) (lf 96766755176584)) (lf 178126521434181) (lf 1144052310303523002) (lf 954858789453594670)) (node (node (lf 1302683) (lf 909811792090546202) (lf 1302683) (lf 1302683)) (lf 1071970524325265550) (lf 3350935) (lf 963883580894396494)) (node (node (lf 3288702993) (lf 945866977925742628) (lf 3288702993) (lf 3288702993)) (lf 138003407790235) (lf 819744752043212816) (lf 74769206878216)) (node (node (lf 138001528610971) (lf 1126030756914511914) (lf 138001528610971) (lf 138001528610971)) (lf 139654084813006) (lf 878304192522305566) (lf 1071931485487185928)))) (node (node (node (node (lf 40134926016521) (lf 9224065668171392303116) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685058221) (lf 134148204068914) (lf 12685058221) (lf 12685058221)) (lf 68727329169461) (lf 878301994170105896)) (node (node (lf 14429905049) (lf 8781559984283183562766) (lf 14429905049) (lf 14429905049)) (lf 110514274869385) (lf 140204578824383) (lf 981883685752750132)) (node (node (lf 57727112241161) (lf 1098962979258777626) (lf 57727112241161) (lf 57727112241161)) (lf 64327135158293) (lf 3359063) (lf 1117024659922944112)) (node (node (lf 31339638579237) (lf 137447141163046) (lf 31339638579237) (lf 31339638579237)) (lf 1144034166482518174) (lf 783715955561054232) (lf 108856349065249))) (node (node (node (lf 95118293082253) (lf 8781713105571002810380) (lf 95118293082253) (lf 95118293082253)) (node (lf 8523341855) (lf 9224281872839343685702) (lf 8523341855) (lf 8523341855)) (lf 136905775538391) (lf 1144021519011135528)) (node (node (lf 3959676955) (lf 891794094777729044) (lf 3959676955) (lf 3959676955)) (lf 44535388921925) (lf 3440913) (lf 918836589504331834)) (node (node (lf 33538124849165) (lf 9224434971037418749978) (lf 33538124849165) (lf 33538124849165)) (lf 16577650899) (lf 3482023) (lf 6346391613663047041048)) (node (node (lf 135252682408119) (lf 130849266532390) (lf 135252682408119) (lf 135252682408119)) (lf 974959) (lf 1144003925751349272) (lf 5460866824533992112136))) (node (node (node (lf 113261375783055) (lf 909805195020763150) (lf 113261375783055) (lf 113261375783055)) (lf 1564857) (lf 16712106168) (lf 1080958479508570156)) (node (node (lf 846763051944411276) (lf 1125981278890770452) (lf 846763051944411276) (lf 846763051944411276)) (lf 61028197556295) (lf 3309861) (lf 981894680869027912)) (node (node (lf 91277957943850287122169870) (lf 115454224252964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 67626072694859) (lf 3506559) (lf 6641611579735509680158)) (node (node (lf 12416524441) (lf 1071964470836232234) (lf 12416524441) (lf 12416524441)) (lf 139104127393965) (lf 1134996726765027356) (lf 74770146426888))) (node (node (node (lf 679963) (lf 909805195020812302) (lf 679963) (lf 679963)) (lf 1026937276696404162) (lf 114852675792886373586534460) (lf 1080959579020197934)) (node (node (lf 1302671) (lf 84665751126042) (lf 1302671) (lf 1302671)) (lf 5436465169) (lf 3473729) (lf 1135020366734786638)) (node (node (lf 7583703057) (lf 115455700910116) (lf 7583703057) (lf 7583703057)) (lf 6241820749) (lf 918823943845543952) (lf 891789696731193356)) (node (node (lf 137451705688218) (lf 1126007667169984562) (lf 137451705688218) (lf 137451705688218)) (lf 111225898279995991998988336) (lf 954852741804097566) (lf 74773770420232)))) (node (node (node (node (lf 110512261177481) (lf 909804095509135372) (lf 110512261177481) (lf 110512261177481)) (node (lf 16980091053) (lf 1108016358136594482) (lf 16980091053) (lf 16980091053)) (lf 139104933028021) (lf 900827139132686376)) (node (node (lf 14362787992) (lf 8781713106670514438158) (lf 14362787992) (lf 14362787992)) (lf 13490503816) (lf 1056895) (lf 1135006073083625524)) (node (node (lf 12349472937) (lf 7748515301152875118618) (lf 12349472937) (lf 12349472937)) (lf 117112149942421) (lf 3391835) (lf 1144050655733727352)) (node (node (lf 64324987412501) (lf 1098986069003108390) (lf 64324987412501) (lf 64324987412501)) (lf 1876163) (lf 837759151089598488) (lf 6979633185))) (node (node (node (lf 112160656195725) (lf 693632410490978318) (lf 112160656195725) (lf 112160656195725)) (node (lf 17114325179) (lf 1071965570348154950) (lf 17114325179) (lf 17114325179)) (lf 136905775308983) (lf 837764099630121004)) (node (node (lf 120409073885339) (lf 882786895388786708) (lf 120409073885339) (lf 120409073885339)) (lf 59928551710733) (lf 3424537) (lf 981891933633462330)) (node (node (lf 130304812884109) (lf 2818883620) (lf 130304812884109) (lf 130304812884109)) (lf 16577650887) (lf 3449251) (lf 7527028270378879615000)) (node (node (lf 3825655833) (lf 1126030756914511910) (lf 3825655833) (lf 3825655833)) (lf 581671) (lf 878294296783290396) (lf 639585920856735752))) (node (node (node (lf 82209907429036952849072136) (lf 1098956382188896270) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515697) (lf 69827243499579) (lf 1144021519279570988)) (node (node (lf 103364630315148) (lf 1098959680724336660) (lf 103364630315148) (lf 103364630315148)) (lf 12322920481182758551566) (lf 3309867) (lf 1144024267454660680)) (node (node (lf 130854635831471) (lf 891820483057057828) (lf 130854635831471) (lf 130854635831471)) (lf 12765696388745191374874) (lf 734172510832263184) (lf 7896017198347805163550)) (node (node (lf 34638576115755) (lf 945866977925742634) (lf 34638576115755) (lf 34638576115755)) (lf 1135037413527748780) (lf 774708756708950046) (lf 1071931485487136776))) (node (node (node (lf 46731190542357) (lf 1098956382188945422) (lf 46731190542357) (lf 46731190542357)) (lf 5839118407) (lf 1139548161054703804) (lf 819754099167117364)) (node (node (lf 270361) (lf 945840589646413850) (lf 270361) (lf 270361)) (lf 7583965257) (lf 3178821) (lf 981901280086278228)) (node (node (lf 16174686383) (lf 130849266532388) (lf 16174686383) (lf 16174686383)) (lf 6241755165) (lf 963859940119330832) (lf 1071934784021995534)) (node (node (lf 4094124061) (lf 1062958370958917682) (lf 4094124061) (lf 4094124061)) (lf 132507124990128) (lf 1080953531370700830) (lf 882780300735184904)))) (node (node (node (node (lf 109962438246537) (lf 891789696731267084) (lf 109962438246537) (lf 109962438246537)) (node (lf 4228341807) (lf 7748542345840383574084) (lf 4228341807) (lf 4228341807)) (lf 9298276040563618513076) (lf 954855490918711336)) (node (node (lf 10330573028833030774792) (lf 9224480000436622770190) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 181425459003467) (lf 3350935) (lf 900827140072210486)) (node (node (lf 32438747504683) (lf 9076689881661633511450) (lf 32438747504683) (lf 32438747504683)) (lf 117112082825364) (lf 3375457) (lf 6420151563962208682000)) (node (node (lf 103366442524820) (lf 945866977925742630) (lf 103366442524820) (lf 103366442524820)) (lf 1597603) (lf 918841536568459288) (lf 134148203560993))) (node (node (node (lf 25840603766799) (lf 7748326143371455447054) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226783) (lf 9076870052035007725642) (lf 12819226783) (lf 12819226783)) (lf 1117028513516011702) (lf 918828892922937388)) (node (node (lf 119859250970779) (lf 1098959680723795988) (lf 119859250970779) (lf 119859250970779)) (lf 130305886871749) (lf 3359007) (lf 1144016570873266234)) (node (node (lf 129754989961356) (lf 3355787300) (lf 129754989961356) (lf 129754989961356)) (lf 5973401673) (lf 3416479) (lf 9371702677753190219800)) (node (node (lf 8120639513) (lf 115454224252970) (lf 8120639513) (lf 8120639513)) (lf 66527500509225) (lf 837759151358033948) (lf 666607514997129224))) (node (node (node (lf 792713258540826760) (lf 909805195020779534) (lf 792713258540826760) (lf 792713258540826760)) (lf 1663171) (lf 1144052860663513306) (lf 900815593925050414)) (node (node (lf 10551816850933027127310) (lf 945840589646364698) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 13893197967) (lf 3424565) (lf 981896879892283468)) (node (node (lf 3288719405) (lf 108858631045156) (lf 3288719405) (lf 3288719405)) (lf 14698569883) (lf 878294295977984016) (lf 8043735271623384268840)) (node (node (lf 67623924883483) (lf 135247849914410) (lf 67623924883483) (lf 67623924883483)) (lf 62129856700463) (lf 810737553727979550) (lf 891787497707978760))) (node (node (node (lf 117108525703317) (lf 1071934784022134798) (lf 117108525703317) (lf 117108525703317)) (lf 117661570228418) (lf 14093889002893577470062) (lf 900818892459933748)) (node (node (lf 160531650773029) (lf 1098962979258712090) (lf 160531650773029) (lf 160531650773029)) (lf 50033618231379) (lf 3162443) (lf 981902377450422358)) (node (node (lf 11879653521) (lf 107756703268902) (lf 11879653521) (lf 11879653521)) (lf 2089179) (lf 734172511369134104) (lf 882786895388745748)) (node (node (lf 8389107765) (lf 1126008766681628722) (lf 8389107765) (lf 8389107765)) (lf 16846332147) (lf 1144003926154002462) (lf 639588115450806284))))) (node (node (node (node (node (lf 1122313) (lf 9076437672385918910476) (lf 1122313) (lf 1122313)) (node (lf 12685107373) (lf 1126010965704917042) (lf 12685107373) (lf 12685107373)) (lf 68727597867093) (lf 810740302842593320)) (node (node (lf 116560313417877) (lf 891790798524825614) (lf 116560313417877) (lf 116560313417877)) (lf 57730333745223) (lf 140204578889967) (lf 954862087988478004)) (node (node (lf 1384489) (lf 945840589646479386) (lf 1384489) (lf 1384489)) (lf 48933972369477) (lf 3408207) (lf 1135026963804553306)) (node (node (lf 3691421747) (lf 6979731494) (lf 3691421747) (lf 3691421747)) (lf 2089167) (lf 878294296514854936) (lf 2818867233))) (node (node (node (lf 42334217707533) (lf 1125976880844259340) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 1071964470836527172) (lf 8523341879) (lf 8523341879)) (lf 69827109511223) (lf 1080956280485314600)) (node (node (lf 32437673631771) (lf 81366410887188) (lf 32437673631771) (lf 32437673631771)) (lf 119860459299010) (lf 3244301) (lf 1144014371850010678)) (node (node (lf 24741897609229) (lf 9224317877447106904090) (lf 24741897609229) (lf 24741897609229)) (lf 1540295949653041234) (lf 3514795) (lf 6641539514444890226704)) (node (node (lf 65424633258023) (lf 1098993765584617510) (lf 65424633258023) (lf 65424633258023)) (lf 974953) (lf 981874339165716504) (lf 1098986069003108385))) (node (node (node (lf 113811198713999) (lf 78068144439310) (lf 113811198713999) (lf 113811198713999)) (lf 401441) (lf 136905708437688) (lf 963864889196724268)) (node (node (lf 85837127663781805736230924) (lf 909808493555761172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 112713499443340) (lf 3522847) (lf 954873085252239432)) (node (node (lf 61026049810471) (lf 107756703334436) (lf 61026049810471) (lf 61026049810471)) (lf 5973286937) (lf 3408255) (lf 7379454321087469649950)) (node (node (lf 12416622761) (lf 135247849472042) (lf 12416622761) (lf 12416622761)) (lf 139104396091621) (lf 954870333855924252) (lf 693629112761401352))) (node (node (node (lf 221205) (lf 78068681359374) (lf 221205) (lf 221205)) (lf 178126521466949) (lf 114852675792889672658419804) (lf 963865988708352046)) (node (node (lf 105014032031887) (lf 945840589646381082) (lf 105014032031887) (lf 105014032031887)) (lf 5436465229) (lf 3375425) (lf 981897979403911246)) (node (node (lf 7583703085) (lf 111057654333476) (lf 7583703085) (lf 7583703085)) (lf 1126020317460381850) (lf 837759150552727568) (lf 74769341095944)) (node (node (lf 104466222637210) (lf 891820483057057842) (lf 104466222637210) (lf 104466222637210)) (lf 139654084812974) (lf 900809546275553310) (lf 882780298319118344)))) (node (node (node (node (lf 40134926082057) (lf 76969169682444) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058205) (lf 137447141605426) (lf 12685058205) (lf 12685058205)) (lf 139104933028083) (lf 837761900606865448)) (node (node (lf 14429905055) (lf 8781596013080202592270) (lf 14429905055) (lf 14429905055)) (lf 13490503876) (lf 17114783983) (lf 981891933230809140)) (node (node (lf 57727112224777) (lf 1107970178647736346) (lf 57727112224777) (lf 57727112224777)) (lf 64327135043605) (lf 3424599) (lf 1135039058432458864)) (node (node (lf 33538661834789) (lf 945863679390810150) (lf 33538661834789) (lf 33538661834789)) (lf 761889) (lf 878297595049787416) (lf 129749620129825))) (node (node (node (lf 112710479126669) (lf 666610813532012558) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819325111) (lf 945864780378947654) (lf 12819325111) (lf 12819325111)) (lf 136905775538359) (lf 783720904101576748)) (node (node (lf 6107160603) (lf 945837291111481364) (lf 6107160603) (lf 6107160603)) (lf 51132458688581) (lf 3457297) (lf 927843788759089210)) (node (node (lf 59926403915789) (lf 9224443978236673507354) (lf 59926403915789) (lf 59926403915789)) (lf 1761491) (lf 3506545) (lf 6420178589958019465240)) (node (node (lf 1515577) (lf 1071986461069115430) (lf 1515577) (lf 1515577)) (lf 909351) (lf 734173611149213724) (lf 639585916293333000))) (node (node (node (lf 113261375897743) (lf 78072305188878) (lf 113261375897743) (lf 113261375897743)) (lf 1564849) (lf 2056315) (lf 1116987276527599660)) (node (node (lf 86321998758028) (lf 9002902902068126203924) (lf 86321998758028) (lf 86321998758028)) (lf 43435743043599) (lf 3326245) (lf 1080973872671359048)) (node (node (lf 131403519221903) (lf 6979731492) (lf 131403519221903) (lf 131403519221903)) (lf 50033349713947) (lf 3539327) (lf 6862999530218191224862)) (node (node (lf 16711622825) (lf 1062958370958917674) (lf 16711622825) (lf 16711622825)) (lf 1135039063399366860) (lf 1144003926019784732) (lf 882780298319003656))) (node (node (node (lf 679987) (lf 945833992576647182) (lf 679987) (lf 679987)) (lf 1026937276964839618) (lf 139105067245805) (lf 1116988376039227438)) (node (node (lf 1564831) (lf 882790193923702810) (lf 1564831) (lf 1564831)) (lf 5436448841) (lf 3506497) (lf 1144027565989544014)) (node (node (lf 11879702701) (lf 1071972167417741348) (lf 11879702701) (lf 11879702701)) (lf 8389369941) (lf 918841536031588368) (lf 78073982910478)) (node (node (lf 1548349) (lf 909835981346619442) (lf 1548349) (lf 1548349)) (lf 111225898279995991730552880) (lf 963859941058854942) (lf 1098953083654127624)))) (node (node (node (node (lf 110512261243017) (lf 1071933684510392332) (lf 110512261243017) (lf 110512261243017)) (node (lf 16980091037) (lf 1126034055449444402) (lf 16980091037) (lf 16980091037)) (lf 136905641074869) (lf 918826693899681832)) (node (node (lf 14362787998) (lf 9003083042754686468110) (lf 14362787998) (lf 14362787998)) (lf 13490487432) (lf 1056893) (lf 1144013272338382900)) (node (node (lf 11812544648) (lf 9224254827052323602458) (lf 11812544648) (lf 11812544648)) (lf 134704470319253) (lf 3440987) (lf 1144052854756982908)) (node (node (lf 64324987297813) (lf 945864778902454310) (lf 64324987297813) (lf 64324987297813)) (lf 1876131) (lf 878304192119652376) (lf 130849265991713))) (node (node (node (lf 112161729937549) (lf 693632410759413774) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819292335) (lf 9076870049835984470086) (lf 12819292335) (lf 12819292335)) (lf 140204310192311) (lf 878304193461829676)) (node (node (lf 102265185861787) (lf 945837291111497748) (lf 102265185861787) (lf 102265185861787)) (lf 44535388872717) (lf 3375389) (lf 1080966176089964602)) (node (node (lf 103365905588364) (lf 3355754532) (lf 103365905588364) (lf 103365905588364)) (lf 1761479) (lf 3187075) (lf 7600815246673852039192)) (node (node (lf 3825639465) (lf 107756703334442) (lf 3825639465) (lf 3825639465)) (lf 66528037642313) (lf 774708756574732316) (lf 8781289765007005958152))) (node (node (node (lf 82209907429036952849055752) (lf 78068681326606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 104466222612656) (lf 140204713140443) (lf 810743601377476654)) (node (node (lf 1302559) (lf 84665214205978) (lf 1302559) (lf 1302559)) (lf 12322920481182758518798) (lf 3326251) (lf 1144024269602144328)) (node (node (lf 130853696299150) (lf 945863679390810148) (lf 130853696299150) (lf 130853696299150)) (lf 12765696388745191309338) (lf 734173610343907344) (lf 9371720700947792756776)) (node (node (lf 32439015923739) (lf 1071967769371164714) (lf 32439015923739) (lf 32439015923739)) (lf 1957999) (lf 878296495940796446) (lf 1098953083654012936))) (node (node (node (lf 46732801155093) (lf 1125977980355821582) (lf 46732801155093) (lf 46732801155093)) (lf 963883583378350274) (lf 139105000128700) (lf 878301994975412276)) (node (node (lf 270353) (lf 84669375004698) (lf 270353) (lf 270353)) (lf 5436416017) (lf 3227973) (lf 1117009266760155220)) (node (node (lf 11879686313) (lf 137447141605412) (lf 11879686313) (lf 11879686313)) (lf 8389369885) (lf 981874338628845584) (lf 1098956383061966862)) (node (node (lf 8389107771) (lf 1071965570347876402) (lf 8389107771) (lf 8389107771)) (lf 16175186096) (lf 1116982328389730334) (lf 1071931485487693832)))) (node (node (node (node (lf 109962438312073) (lf 1071933684510441484) (lf 109962438312073) (lf 109962438312073)) (node (lf 4228341791) (lf 9224281871739832057924) (lf 4228341791) (lf 4228341791)) (lf 9150688575524852891828) (lf 954870334661230632)) (node (node (lf 84628054252200188107194376) (lf 693635709294297108) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 181425459019851) (lf 3449251) (lf 927841589735833654)) (node (node (lf 163830319906859) (lf 9224263834251578359834) (lf 163830319906859) (lf 163830319906859)) (lf 134154714497172) (lf 3408225) (lf 6862873421732043227152)) (node (node (lf 134153036562613) (lf 1071967769371164710) (lf 134153036562613) (lf 134153036562613)) (lf 133056209371298) (lf 927831143637172248) (lf 891820483057057825))) (node (node (node (lf 43432789811215) (lf 8781343811501069385742) (lf 43432789811215) (lf 43432789811215)) (node (lf 17114325167) (lf 9224480033421971603530) (lf 17114325167) (lf 17114325167)) (lf 1144050111280234678) (lf 918841537910636588)) (node (node (lf 1286173) (lf 81367216242708) (lf 1286173) (lf 1286173)) (lf 112713566560397) (lf 3408159) (lf 918844286085726280)) (node (node (lf 1433647) (lf 108856349114404) (lf 1433647) (lf 1433647)) (lf 8120901719) (lf 3441021) (lf 7822320290746845429784)) (node (node (lf 12416639157) (lf 6979731498) (lf 12416639157) (lf 12416639157)) (lf 1941613) (lf 900809546141335580) (lf 7231790284410349322248))) (node (node (node (lf 79724123619464) (lf 945833992576614414) (lf 79724123619464) (lf 79724123619464)) (lf 1728707) (lf 1144052860663513274) (lf 900827139535339566)) (node (node (lf 1288063580436160526) (lf 1125984577425539098) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 16040714439) (lf 3359035) (lf 981896882039767116)) (node (node (lf 3288719401) (lf 1062958370958917668) (lf 3288719401) (lf 3288719401)) (lf 16846119115) (lf 774708755769425936) (lf 7379508373079091216430)) (node (node (lf 94905178124558541550665754) (lf 137447141605418) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69826438094895) (lf 878300893987373086) (lf 1071931485487153160))) (node (node (node (lf 117110136316053) (lf 1098956382189010958) (lf 117110136316053) (lf 117110136316053)) (lf 1646665) (lf 115457138711704186634747966) (lf 900827139937992756)) (node (node (lf 160532187643941) (lf 1125984577425588250) (lf 160532187643941) (lf 160532187643941)) (lf 1089988771796639938) (lf 3293515) (lf 1080981569252753494)) (node (node (lf 16174686377) (lf 115454224187430) (lf 16174686377) (lf 16174686377)) (lf 1794207) (lf 878287699444989976) (lf 945837291111456788)) (node (node (lf 4094009373) (lf 945866977925742642) (lf 4094009373) (lf 4094009373)) (lf 16443662547) (lf 774711505823563816) (lf 639588115719241740))))) (node (node (node (node (node (lf 22541666230281) (lf 693631311247785996) (lf 22541666230281) (lf 22541666230281)) (node (lf 12685107357) (lf 1126015363751493682) (lf 12685107357) (lf 12685107357)) (lf 68727597867061) (lf 878300894658461736)) (node (node (lf 12282224793) (lf 9076689875064563744782) (lf 12282224793) (lf 12282224793)) (lf 57729259986953) (lf 17114816759) (lf 954870335466537012)) (node (node (lf 22542605918217) (lf 84669375070234) (lf 22542605918217) (lf 22542605918217)) (lf 64327135158341) (lf 3457359) (lf 1144034163059310682)) (node (node (lf 3959857203) (lf 130849266090022) (lf 3959857203) (lf 3959857203)) (lf 1695903) (lf 774708756306296856) (lf 3355738145))) (node (node (node (lf 42334217805837) (lf 8707754992490189996044) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243487) (lf 1126007667170279492) (lf 4228243487) (lf 4228243487)) (lf 66528440148023) (lf 1116985077504344104)) (node (node (lf 50029859676187) (lf 81367216193556) (lf 50029859676187) (lf 50029859676187)) (lf 119860593516738) (lf 3326221) (lf 900822190994817082)) (node (node (lf 59926403964965) (lf 1071941381092343834) (lf 59926403964965) (lf 59926403964965)) (lf 1540295949653041222) (lf 3539297) (lf 6862900443329807499280)) (node (node (lf 16577405111) (lf 1108000964973576230) (lf 16577405111) (lf 16577405111)) (lf 860231) (lf 981891931351760920) (lf 1062960569982205985))) (node (node (node (lf 95668115996815) (lf 78068681310222) (lf 95668115996815) (lf 95668115996815)) (lf 96718788214909369626001440) (lf 136905708437688) (lf 981879287706239020)) (node (node (lf 86322065875085) (lf 945837291111596052) (lf 86322065875085) (lf 86322065875085)) (lf 129756131049612) (lf 3178789) (lf 963880282359513160)) (node (node (lf 61026049810447) (lf 108856349179940) (lf 61026049810447) (lf 61026049810447)) (lf 8120901657) (lf 3441023) (lf 7600815249972386922526)) (node (node (lf 12416622745) (lf 137447141163050) (lf 12416622745) (lf 12416622745)) (lf 139104396091597) (lf 963859940924637212) (lf 74769341120520))) (node (node (node (lf 417813) (lf 882783596853936142) (lf 417813) (lf 417813)) (lf 117111747322053) (lf 114852675792889672658288700) (lf 981880387217866798)) (node (node (lf 10671579279) (lf 1071941381091803162) (lf 10671579279) (lf 10671579279)) (lf 5436465225) (lf 3408193) (lf 1080977171206242382)) (node (node (lf 3288670225) (lf 1071967769371164708) (lf 3288670225) (lf 3288670225)) (lf 6241869909) (lf 900809545336029200) (lf 74773770280968)) (node (node (lf 137451705696443) (lf 909834881834975282) (lf 137451705696443) (lf 137451705696443)) (lf 131957436039342) (lf 918823944785068062) (lf 891787497708077064)))) (node (node (node (node (lf 92919001391241) (lf 882782497342259212) (lf 92919001391241) (lf 92919001391241)) (node (lf 16980091061) (lf 1108015258624950322) (lf 16980091061) (lf 16980091061)) (lf 139104933028069) (lf 878304193193394216)) (node (node (lf 12215107736) (lf 9224317870850037137422) (lf 12215107736) (lf 12215107736)) (lf 110514207752328) (lf 140204310388927) (lf 1080962877555081268)) (node (node (lf 89462576903014139050622984) (lf 1125984577425653786) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 102762974726248130400518164) (lf 3473751) (lf 1144046257687216240)) (node (node (lf 29140480991253) (lf 107759119400998) (lf 29140480991253) (lf 29140480991253)) (lf 663585) (lf 810737553325326360) (lf 134148203511841))) (node (node (node (lf 112711552868493) (lf 8781316789903305113614) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325103) (lf 9076743949046417866822) (lf 12819325103) (lf 12819325103)) (lf 140204444672215) (lf 810742501865848876)) (node (node (lf 50031738740763) (lf 81370840072212) (lf 50031738740763) (lf 50031738740763)) (lf 59928551710789) (lf 3490065) (lf 963872585778118714)) (node (node (lf 90673421238059478307602444) (lf 9224470999834437779482) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14430134471) (lf 3252619) (lf 6862900447727854010392)) (node (node (lf 3825655861) (lf 1099009158747635750) (lf 3825655861) (lf 3825655861)) (lf 974919) (lf 878288799225069596) (lf 639585916427550728))) (node (node (node (lf 82208726765350394861289480) (lf 1062927584633061390) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1548473) (lf 69827377979483) (lf 1135001675037114412)) (node (node (lf 103364630364308) (lf 9002956945263654748180) (lf 103364630364308) (lf 103364630364308)) (lf 61028197556239) (lf 3424553) (lf 1117002669690388552)) (node (node (lf 131404458745999) (lf 129749620244516) (lf 131404458745999) (lf 131404458745999)) (lf 67626072694811) (lf 734170311808974864) (lf 7379508364282998194206)) (node (node (lf 16711622809) (lf 1071965570347876394) (lf 16711622809) (lf 16711622809)) (lf 1135039063399366828) (lf 756694358199435294) (lf 891787497707962376))) (node (node (node (lf 1220629) (lf 1062927584633110542) (lf 1220629) (lf 1220629)) (lf 1630279) (lf 139105067245757) (lf 1135002774548742190)) (node (node (lf 270367) (lf 891797393312661530) (lf 270367) (lf 270367)) (lf 7583965261) (lf 3522881) (lf 963886879429279828)) (node (node (lf 11879702697) (lf 1098993765584617508) (lf 11879702697) (lf 11879702697)) (lf 6241820701) (lf 927831143100301328) (lf 78073982959630)) (node (node (lf 4094124085) (lf 945864778902454322) (lf 4094124085) (lf 4094124085)) (lf 132507192107185) (lf 981874339568369694) (lf 1125974681821003784)))) (node (node (node (node (lf 92369178460297) (lf 1071933684510408716) (lf 92369178460297) (lf 92369178460297)) (node (lf 1564735) (lf 1126035154961088562) (lf 1564735) (lf 1564735)) (lf 139104664330421) (lf 918841537642201128)) (node (node (lf 1253401) (lf 9224443971639603740686) (lf 1253401) (lf 1253401)) (lf 1663051) (lf 1056889) (lf 1144021519816441908)) (node (node (lf 12349415560) (lf 7453376403172240179226) (lf 12349415560) (lf 12349415560)) (lf 134704470204565) (lf 3539291) (lf 5829855753602429288464)) (node (node (lf 93091568025198314593337380) (lf 108858631045158) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1990851) (lf 900809545872900120) (lf 3355787297))) (node (node (node (lf 112161730035853) (lf 7305604285601620901902) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819292319) (lf 9224480031222948347974) (lf 12819292319) (lf 12819292319)) (lf 1144050661371822294) (lf 900814494413422636)) (node (node (lf 119857371906203) (lf 81370840088596) (lf 119857371906203) (lf 119857371906203)) (lf 100344827939109294114947084) (lf 3391773) (lf 1116994973108994106)) (node (node (lf 129754989985965) (lf 107756703236132) (lf 129754989985965) (lf 129754989985965)) (lf 2023639) (lf 3375485) (lf 7822176175558769311768)) (node (node (lf 3825639449) (lf 108856349179946) (lf 3825639449) (lf 3825639449)) (lf 66528037642281) (lf 783715955829489692) (lf 666607514057605128))) (node (node (node (lf 79724190736521) (lf 882783596853903374) (lf 79724190736521) (lf 79724190736521)) (lf 1614019) (lf 140204713140411) (lf 819750800632234030)) (node (node (lf 1288047087694594062) (lf 84665751076890) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 13893198023) (lf 3391789) (lf 954875284275494988)) (node (node (lf 130854635823246) (lf 107759119400996) (lf 130854635823246) (lf 130854635823246)) (lf 14698569931) (lf 878288798419763216) (lf 7822338313941447966760)) (node (node (lf 67623924949035) (lf 1126010965704917034) (lf 67623924949035) (lf 67623924949035)) (lf 69826572574799) (lf 783715955963707422) (lf 74770146443272))) (node (node (node (lf 46732801187861) (lf 891790796242960398) (lf 46732801187861) (lf 46732801187861)) (lf 113263121064130) (lf 139105000063164) (lf 837768497676632116)) (node (node (lf 29140078370853) (lf 1062934181702877210) (lf 29140078370853) (lf 29140078370853)) (lf 7583965201) (lf 3293509) (lf 1135023665269669972)) (node (node (lf 11879686289) (lf 1126030756914511908) (lf 11879686289) (lf 11879686289)) (lf 1794263) (lf 1134996725959720976) (lf 81366276644884)) (node (node (lf 4094074925) (lf 1098987168514752562) (lf 4094074925) (lf 4094074925)) (lf 16175169712) (lf 1134996726899245086) (lf 1098953083654569992)))) (node (node (node (node (lf 1155085) (lf 1125976880844193804) (lf 1155085) (lf 1155085)) (node (lf 8523341883) (lf 945863680867319876) (lf 8523341883) (lf 8523341883)) (lf 9298262528114529304756) (lf 963862690173468712)) (node (node (lf 10268876937) (lf 693635709831168020) (lf 10268876937) (lf 10268876937)) (lf 120410416455883) (lf 3482023) (lf 963870386754863158)) (node (node (lf 163831125213227) (lf 9076707896060143026202) (lf 163831125213227) (lf 163831125213227)) (lf 134154714382484) (lf 3440993) (lf 6198817656675055681552)) (node (node (lf 134152768102548) (lf 1126010965704917030) (lf 134152768102548) (lf 134152768102548)) (lf 16443613413) (lf 927848735823216664) (lf 891820487016497220))) (node (node (node (lf 43433863553039) (lf 9076491716680959082510) (lf 43433863553039) (lf 43433863553039)) (node (lf 516129) (lf 9076870056433054236754) (lf 516129) (lf 516129)) (lf 113643749955258445950812216) (lf 927836092177694764)) (node (node (lf 15944730714125) (lf 1071938082556952596) (lf 15944730714125) (lf 15944730714125)) (lf 130305886871693) (lf 3440927) (lf 918844288233209928)) (node (node (lf 26941189349415) (lf 6979665956) (lf 26941189349415) (lf 26941189349415)) (lf 5973385289) (lf 3506557) (lf 7822320292945868685340)) (node (node (lf 12416639145) (lf 129749620244522) (lf 12416639145) (lf 12416639145)) (lf 68727060930605) (lf 918823944650850332) (lf 7305577260705321746440))) (node (node (node (lf 96766755192972) (lf 78072305205262) (lf 96766755192972) (lf 96766755192972)) (lf 1613893) (lf 1144052860663316666) (lf 918829992434565166)) (node (node (lf 10671579279) (lf 84665214222362) (lf 10671579279) (lf 10671579279)) (lf 13893165199) (lf 3391803) (lf 1135019267223158860)) (node (node (lf 3288719377) (lf 1071965570347876388) (lf 3288719377) (lf 3288719377)) (lf 14698504347) (lf 783715955024183312) (lf 7600959377255090946100)) (node (node (lf 94905178124558541550600218) (lf 1071986461069115434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140203907735727) (lf 819744752982736926) (lf 1098953083654029320))) (node (node (node (lf 117110136348821) (lf 1125977980355887118) (lf 117110136348821) (lf 117110136348821)) (lf 48933166964805) (lf 14093889002893577470014) (lf 918833290969448500)) (node (node (lf 160532187676709) (lf 882790193923768346) (lf 160532187676709) (lf 160532187676709)) (lf 1089990970819895490) (lf 3342667) (lf 1117010366271782998)) (node (node (lf 16174686353) (lf 108856349179942) (lf 16174686353) (lf 16174686353)) (lf 1761487) (lf 734173610880778264) (lf 1098959680723755028)) (node (node (lf 8389107757) (lf 1071967769371164722) (lf 8389107757) (lf 8389107757)) (lf 16846348531) (lf 878296496611885096) (lf 639588116256112652))))) (node (node (node (node (node (lf 40133852274697) (lf 693631311784656908) (lf 40133852274697) (lf 40133852274697)) (node (lf 16980091067) (lf 130849266532402) (lf 16980091067) (lf 16980091067)) (lf 66528305913909) (lf 819747502097350696)) (node (node (lf 14429708441) (lf 7748542316153569624078) (lf 14429708441) (lf 14429708441)) (lf 57729259970569) (lf 17114816751) (lf 963869287243235380)) (node (node (lf 57727112241189) (lf 1062934181702942746) (lf 57727112241189) (lf 57727112241189)) (lf 46734814781461) (lf 3391829) (lf 1144034165206794330)) (node (node (lf 1482805) (lf 135247849472038) (lf 1482805) (lf 1482805)) (lf 2089119) (lf 878296495538143256) (lf 8657453092))) (node (node (node (lf 1207006484530167821) (lf 1062926485121990668) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8523341871) (lf 7748542346939895201862) (lf 8523341871) (lf 8523341871)) (lf 69826975031351) (lf 1144006675268616232)) (node (node (lf 3959660571) (lf 882786895388770324) (lf 3959660571) (lf 3959660571)) (lf 1679437) (lf 3375377) (lf 900827140340645946)) (node (node (lf 59926403964941) (lf 1125984577426096154) (lf 59926403964941) (lf 59926403964941)) (lf 14430134471) (lf 3457393) (lf 7379400274593406222360)) (node (node (lf 16577454263) (lf 1126015363751493670) (lf 16577454263) (lf 16577454263)) (lf 860199) (lf 1135014318682636312) (lf 1098993765584617505))) (node (node (node (lf 113260302041231) (lf 891790796242845710) (lf 113260302041231) (lf 113260302041231)) (lf 1564861) (lf 16712122552) (lf 981891932693938220)) (node (node (lf 103914386186381) (lf 81370840186900) (lf 103914386186381) (lf 103914386186381)) (lf 129756131000460) (lf 3227941) (lf 963880284506996808)) (node (node (lf 61026049777679) (lf 111055640870948) (lf 61026049777679) (lf 61026049777679)) (lf 1794139) (lf 3473791) (lf 7895963155152276619294)) (node (node (lf 16711622837) (lf 107759119401002) (lf 16711622837) (lf 16711622837)) (lf 139104396091565) (lf 981874339434151964) (lf 74769609555976))) (node (node (node (lf 417819) (lf 891790796242894862) (lf 417819) (lf 417819)) (lf 1026932878649893058) (lf 114852675792889672121417788) (lf 981891932828155950)) (node (node (lf 12819095707) (lf 1125984577425555482) (lf 12819095707) (lf 12819095707)) (lf 7583965263) (lf 3440961) (lf 1117005968225271886)) (node (node (lf 7583703081) (lf 1126010965704917028) (lf 7583703081) (lf 7583703081)) (lf 6241869901) (lf 900827137522073616) (lf 76968230133772)) (node (node (lf 137451571470490) (lf 107759119401010) (lf 137451571470490) (lf 137451571470490)) (lf 139654017433774) (lf 927831144039825438) (lf 909801896485994504)))) (node (node (node (node (lf 110511187435657) (lf 891789696731217932) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992669) (lf 1126029657402867762) (lf 12684992669) (lf 12684992669)) (lf 139104933028053) (lf 900812295390167080)) (node (node (lf 14362591384) (lf 1071934784022577166) (lf 14362591384) (lf 14362591384)) (lf 110514207752328) (lf 17114783935) (lf 1116991674574110772)) (node (node (lf 101166882300040) (lf 7453367395972985421850) (lf 101166882300040) (lf 101166882300040)) (lf 134704470319301) (lf 3490135) (lf 1135043456478969976)) (node (node (lf 64324987412517) (lf 1071964470836232230) (lf 64324987412517) (lf 64324987412517)) (lf 12987084339227268874272) (lf 878301993096364056) (lf 137447141048353))) (node (node (node (lf 112711552966797) (lf 9002677718788222386190) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819325087) (lf 9224317901636362715206) (lf 12819325087) (lf 12819325087)) (lf 140204444672183) (lf 819749701120606252)) (node (node (lf 102815008792731) (lf 1098959680723779604) (lf 102815008792731) (lf 102815008792731)) (lf 42336231399437) (lf 3408153) (lf 981886984287633466)) (node (node (lf 130304007577741) (lf 9224480007033692536858) (lf 130304007577741) (lf 130304007577741)) (lf 16577650899) (lf 3424633) (lf 6346436649659320827928)) (node (node (lf 3825655849) (lf 1108016358136594470) (lf 3825655849) (lf 3825655849)) (lf 974887) (lf 756694358065217564) (lf 639585916695986184))) (node (node (node (lf 82209907429036952849072140) (lf 1071934784022020110) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548465) (lf 69827377979451) (lf 1144008874291871788)) (node (node (lf 103364630364300) (lf 9076743921558627172372) (lf 103364630364300) (lf 103364630364300)) (lf 61028197523471) (lf 3162411) (lf 1135017068199903304)) (node (node (lf 104465417232526) (lf 137447141163044) (lf 104465417232526) (lf 104465417232526)) (lf 67626072629275) (lf 878285499884830736) (lf 7600869293167915466782)) (node (node (lf 1531963) (lf 1126008766681628714) (lf 1531963) (lf 1531963)) (lf 1080994217999302828) (lf 878294296917508126) (lf 74773770305544))) (node (node (node (lf 29139004497941) (lf 1071934784022069262) (lf 29139004497941) (lf 29139004497941)) (lf 47834058006599) (lf 139104664527037) (lf 1144009973803499566)) (node (node (lf 270365) (lf 909811792090578970) (lf 270365) (lf 270365)) (lf 5436448785) (lf 3547567) (lf 981901277938794580)) (node (node (lf 11879702673) (lf 1126015363751493668) (lf 11879702673) (lf 11879702673)) (lf 8389369933) (lf 954870333050617872) (lf 78073983025166)) (node (node (lf 4094124077) (lf 108858631045170) (lf 4094124077) (lf 4094124077)) (lf 16175186156) (lf 981891931754414110) (lf 7748515291257270468616)))) (node (node (node (node (lf 109961364504713) (lf 76969169731596) (lf 109961364504713) (lf 109961364504713)) (node (lf 4228341815) (lf 8707755023276515573828) (lf 4228341815) (lf 4228341815)) (lf 9298276040563618513108) (lf 927833893154439208)) (node (node (lf 10330573028833030774804) (lf 9076897040647423164430) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 50033081294923) (lf 1056881) (lf 837769597188259894)) (node (node (lf 101166882300040) (lf 7748524308352129875994) (lf 101166882300040) (lf 101166882300040)) (lf 134154714497220) (lf 3318163) (lf 6346364587667236257808)) (node (node (lf 93091568025198314593222676) (lf 1071965570347876390) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1990819) (lf 900827138058944536) (lf 115454224187425))) (node (node (node (lf 1171471) (lf 7453178238191565750286) (lf 1171471) (lf 1171471)) (node (lf 17114325175) (lf 9076743951245441122378) (lf 17114325175) (lf 17114325175)) (lf 1144050661371822262) (lf 900827139401121836)) (node (node (lf 119859250954395) (lf 1071938082556919828) (lf 119859250954395) (lf 119859250954395)) (lf 100344827939109294114897932) (lf 3490077) (lf 1135009371618508858)) (node (node (lf 129754184654988) (lf 130849265991716) (lf 129754184654988) (lf 129754184654988)) (lf 5973401685) (lf 3391869) (lf 7895963151853741735960)) (node (node (lf 8120639541) (lf 111055640870954) (lf 8120639541) (lf 8120639541)) (lf 62129453998121) (lf 810737553593761820) (lf 666607514191822856))) (node (node (node (lf 97316510998665) (lf 891790796242862094) (lf 97316510998665) (lf 97316510998665)) (lf 1630403) (lf 139105067032763) (lf 837765199141748782)) (node (node (lf 1288063580436160538) (lf 909811792090529818) (lf 1288063580436160538) (lf 1288063580436160538)) (lf 16040714443) (lf 3457327) (lf 963882481382768716)) (node (node (lf 1450033) (lf 1098986069003108388) (lf 1450033) (lf 1450033)) (lf 16846119123) (lf 756694357259911184) (lf 8043699242826365239336)) (node (node (lf 67623924949019) (lf 1126015363751493674) (lf 67623924949019) (lf 67623924949019)) (lf 69826572574767) (lf 878297595452440606) (lf 882780298319020040))) (node (node (node (lf 99516339658901) (lf 909805195020877838) (lf 99516339658901) (lf 99516339658901)) (lf 117661167575234) (lf 139104597409980) (lf 878304193998700596)) (node (node (lf 1315079681447624741) (lf 1071941381091835930) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1728595) (lf 3342661) (lf 1144030864524427348)) (node (node (lf 16174686381) (lf 3355787302) (lf 16174686381) (lf 16174686381)) (lf 1794255) (lf 1144003925214478352) (lf 81366679298068)) (node (node (lf 4094074909) (lf 1107994367903711282) (lf 4094074909) (lf 4094074909)) (lf 16577896691) (lf 1135014319085289502) (lf 639588115316588556)))) (node (node (node (node (lf 24740957921293) (lf 1062926485121548300) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228309039) (lf 9224317900536851087428) (lf 4228309039) (lf 4228309039)) (lf 2023543) (lf 981877088682983464)) (node (node (lf 101165338624136) (lf 9002704743684521541652) (lf 101165338624136) (lf 101165338624136)) (lf 981897982156300482) (lf 3514795) (lf 981891933365026870)) (node (node (lf 163831125229611) (lf 9224281848650087874586) (lf 163831125229611) (lf 163831125229611)) (lf 65426781003847) (lf 3473761) (lf 6346391609265000529936)) (node (node (lf 134153036538004) (lf 115455700910118) (lf 134153036538004) (lf 134153036538004)) (lf 15906676933) (lf 954852741401444376) (lf 945863679390810145))) (node (node (node (lf 43433863667727) (lf 9224065669270903930894) (lf 43433863667727) (lf 43433863667727)) (node (lf 1056831) (lf 9224480037820018114642) (lf 1056831) (lf 1056831)) (lf 136905775554745) (lf 954857689941966892)) (node (node (lf 85837127663781805736280084) (lf 1125981278890704916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 130305886822541) (lf 3473695) (lf 927851485340483656)) (node (node (lf 34637770743847) (lf 130849266024484) (lf 34637770743847) (lf 34637770743847)) (lf 8120901717) (lf 3359103) (lf 6420223629252828135454)) (node (node (lf 12416639129) (lf 130849266090026) (lf 12416639129) (lf 12416639129)) (lf 62129722466349) (lf 927831143905607708) (lf 666607518621007880))) (node (node (node (lf 96766755192968) (lf 1071934784022036494) (lf 96766755192968) (lf 96766755192968)) (lf 46734412161093) (lf 1135045111048782010) (lf 927837191689322542)) (node (node (lf 12819095707) (lf 84665751093274) (lf 12819095707) (lf 12819095707)) (lf 16040714383) (lf 3506491) (lf 1144026466477916236)) (node (node (lf 3288703017) (lf 1098987168514752548) (lf 3288703017) (lf 3288703017)) (lf 16846119067) (lf 810737552788455440) (lf 7896107282434980642868)) (node (node (lf 138001394393243) (lf 1126029657402867754) (lf 138001394393243) (lf 138001394393243)) (lf 132507191861423) (lf 837759151492251678) (lf 74770146476040))) (node (node (node (lf 98966516727957) (lf 8781532962685419290638) (lf 98966516727957) (lf 98966516727957)) (lf 57729259987013) (lf 14093889002893577404478) (lf 918841538447507508)) (node (node (lf 30239724216359) (lf 891797393312727066) (lf 30239724216359) (lf 30239724216359)) (lf 1089990970954113218) (lf 3391821) (lf 1135024764781297750)) (node (node (lf 8855234388183685070992) (lf 111055640870950) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 2089175) (lf 878288798956634136) (lf 84664811528218)) (node (node (lf 8389107741) (lf 1098989367538040882) (lf 8389107741) (lf 8389107741)) (lf 16577880275) (lf 783718705078321192) (lf 8707502790911056789516))))))
set_option maxRecDepth 524288 in
private def p16167 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa9255fc05500292af61d28982929709fc3e749339296042449940fb860e063407d4abb82de094a55cc17702fa00ca55bc37505492ad6100819a956721e452cc06b111529460768a50910729644418856955b02c443dc205019920d61be82a4905f019c41b883b059220d2415c16f00bd04c6415882f031a21ea097c131025e094a415c18f032620aa53fca7f10bd0eae1d5884090d7050c43543ab8756213a53fc3a7111d220e1d3888294b30ec41d2885c89f7075409284fb14b1297e0b8814e94a3124453f41b181e206c204dc341013511a60768a50842f085c23443fb87f6297a542c16915590e8615c8a84818307f4060413986e604e208ac3a1062a09a2089c11504a2044a553c20f154d0e7e0e6844883cf0e7c0f34aad85ea013c2568aac956305ac0a7446983da06b42344aaf82da12be119814e813701c404d830d0a0e12ba556c16907d10af615e82a292af0c3c1fd82fc8a331464457c50b064506c60d8853101b5229e45388af060e255a453c3050612229a3c8c12301f11d960e2807b013d1d8e3c88765020e1d8a3c8c10502161e42555c21300f20342554c01b00bd2a9e01780d0954b08440b5813295470ff42304aa1851209da54fc1370c712a1654284df86ee0a8a0eec21b03ba137c06c49fd89060f82259c4b3017d07fe11480d8827307fc2324137826e093c09c487782d20bd41f542ab8072089406d42a985520aac28c411782da045a28ac20d0a290a4e1498276859f21dc4fe82cd059e27aa4fec9fd059627ca43bc87910ea0b2443b4a9d82de010c02e445d88ba11841fc847695370f841f38a9982e20fd254bc9ef0502279a54ac00d013d2a4e0e4808c95230ddc1be82fe951f0b0c1e74a8d870a0e1c1f34a8b87be0fcc170817d070a01121efc3df02e20fca544c3e100860f8a4cac43113290cbe19783ff05f512de0e5844881830dcc01283c1018212dc2334a8782c60fa2542c2b905412a0e10883c908e907a60e6809e83cf0afc133419f83ce091c0f4419d833e09340ce4a5184522942540c22908fd29fe11484ec8953001c25444b3896629f625c80d694f70e441c98000865b0cb417f4a798c46189c1eb85fe94ef19bc1ea866894eb149c2a34a73857a0a82538c1c1088d29be10280ce94db05c41f84a6b8026072404f4a698466299e0df81a894cb012c023806182de0182492c0671249298e0f1846085330ab414c4a6184b6000245cc30511712916522847e87530f940be804887470ea41d14a5d841a11da4cac1c108890a6614c834705fa0c04131451d87420c3c13543a3875e14741d683a31329147652e832d0a3a0ebc1d1899e94bf0c3c17d4a5d875e0e8c13c82db1351202e093880a894b129427b451d875e147229cc10501f114c6260824489bf130426f452d8a0a0e3a294c09d003514960d48523837e023a08dc141023507860ef81e104a5147e10980d08a3b01ac1d189828a370314041450f801e017a261c0ed098512d607784b4856f0da415b40c181de030205fc0ef017d030e07780c288fb124423e447f892211fa23cc49108f111ee248847a809b03cc026443d892a10f2029c0f300a5013e079804e813703c404d446589261192231c49308c5119e249846687d3125c1f444e18a46143a260c5230981129627084a48a0b14a428245018a52140226bc52909ad142e298850a8a2314e428844ff8a7213fa26ec53909b9128e29684a2871f147c1c745198a3a0e3a275c51b071d13a628c838e848b13ac122446989d2091206ac0ed01a9035e07680d681b303b406c405181e6014206dc0ed01b507e60fc846884cf095413342a184b20a82135c25504d50bee12d82fa85e3125c178427784ae09da13ac25704e90bf612d82fc854b0964152429f84b20a7a151c2590545133629884cc89db09141c7852509d9138e271824489df091427784ec82ab0374023415382a6092c0aa42618602098217fc25b05fd296e06e80b88a1b1414294850c94b3049408e4a5781ba024a52ac0dd009523060ba805c8a7b05f402f452b842611d21f5c49707d5145620a8472856f097c17582b68987035c1a88515098511a6249836b081211a2273c18f03262302256c52b0a4612b204cc0f1013112de29e8523096d128625084c2812f06dc077834500de025a258c531096112ae2738244863b099418e44a981e2026c02984b10a6212a224ec49d0955145625085148a83027414844b98a8212e2264c255073e09aa07dc263099203ea293c49d0a4d14de29c85368a2f098c27b84cb01f9132626484f58a2e13d213cc25704f112d625a80c28a430e3c290830c94a30e3c528847c94a70e3c2408a5192de146229fc53f0a8214d2527c205149b08ac1294a4b84a209240a74a4984ca0a32272c4e5048909a612a8268948b29141224a4784ae0002297c3fd0869149625085248937126c29744b5871e12d429c851a89ab14e426a45218a36141e29c8506893f127c290838e948b138c4b7c5410a7d259e4b7834b12cd14ce0eb89b289b314c426c450987fa0e6a104c209033513e611581e289b7150426d427384ae09ca240c4910901134e29c84b489331504284429b8932134a08fc29b09f2047a265c499099513ee07e84cf098b14cc26244f989a2145c27d44f18532098c27c853309e1290e05e802685e30bc40b383b707d5) (q (ReplayFast.packedGroup 6 0x23c238dc63904be18fa38cc013021d1c5e00f80210c711af61c98137079605dc099423d85c608f235dc44b03c917de02087630f0204243b045e182d20142188c3110b09175e1bb82788ba702d410281e48b9f027404745ad842603322d3c5a70f921f4c0c887b48b4f169c3f581930f71169e0c7818d0f8116963fa87cf031e1fa22cec3fd158516661bb82fe8b17248c0ea89028b0f01a4502458592ee0bea2bfc6bb0d7a0e6a2bdc0e514c914fe04781bf013d14ee0ce8674873b0e7450044db828218aa233c06f0e750e3605a81e2865f132414542d390b2217c1648856853f07640ea88d48487113c23e853f08c9090612089151452289a120c241145e0d3c48b424186960d2448d423d852e0d9c275820f8a220d4a064c26f05a501f61c68243047a0f541f58a7508fd010603e804101da03bc2d585ad000101f604280ef01e201042bc857b0001010626d8241046a01f407880410376082c1298783019205d429d40c989b6090410580f101e601f43c182350376094c2cc832f0afd010626d829f0482161c064858709b603c4079820508ce083c26d824100fa03c402085848b0f083c26d807d01e2161c1278205095e16122c3c2410b16083c26d829f046a01f4078858704a614ee29a853b02de16660b680148b17136c14f824104a209340de8ac10193037444380c88b0f02bc53745858a6a14ee29d858b000115fe38c871702321c6a107c4db053e090411a820f065e094409944db810a090214fc241010a03c4079829f00aa119a14fc241046a01f407884db0052015c01587830b9e094c1098a7b06f60e1429a829f0b0e00042c284af0afd161e07885990b4a161c2d3859d07a20f0414b87a48b9f01f412084db00ae1e0c014823501e214d42e78001029e14ea2e7ca4b0b1716142bfc1190b1114ee2c381190b1514d62c885930001136e07880f308cf153c2a68000848303b4078857f013a09021c5c233157509062eb851f0482175c07680d1041e174a139c175026509060df87950e56003c00685d7011206fc29d807d01da0e2c10282410e9a1d443a581190e922a743a782730bc10e2e2eb80d0848303b412085f50bee0002120c20501da09043a080f50eea01943c24241840a091c38f80a10716090411e81190b9e119c29a84db03b61c8c07a87750f161e3c0c8878d03520e741fc8419085e116a391c0ed0e861cfc3a38a9d04e61d142f0c26f0ed2048c3c445cf81da07543c280f50b9a173c00045d78e5614ec0df87290e46031c03e80ed00ae293c12982330e5a178408c85d68e5b03b403e80010e4a04642ea472981e603b401487288e43083c0ba8715805204ca29dc7150a760154395453b8a761c82395c0f301da1ca2390c0ed01e215fe2bf857d00011c7e09281270ecd14ee04e80ca832f14ec26c81968e2b1c5404e87150e3e1cac03e80cb00ae1c840df8a4f01da1c8c08c87258bbe1784000472381da174e2e885d300011c8638f80cb0e2a015c39181bf01da094c11987208e471c7c065805701da091c0a787218bae1754000471f81e603b438f87770e491c7e395871500fa027407680f30e3e04643908aaf0e3a0334105877b0e451cae07980ed0e561ca62a9855500011c5607880f301da1c54394872b841e00a4067472981e603b4078871500fa1ca43bb872d02321cac119816f029d1dee07a877f03a61e123bcc20503c50c2601488c0860f00ac1624305860a1e7c3bd830b0f4d0c16182877906121e8a182c305060e1df23cac20b03310cbe107825302e60cba3c1c0af0eef081427c407d80fa1e5c0358794865f05d400a407d8f2a0cbc3bb807d0f2a027404083130f32063c3c1477780fa1e5412d80f100ca1ddc04e858d000101f63ca807d065f01943bb407d84b603c4077809d065e01f42bc8000865f02740dd80f101da0cbc5308aef0af9243e04e807e91c7089406c48e183762932446c37908b5221e067807e907320e4443834f1119236646c88e106960d3450d48e1943e0d3c50c48d9922624441a4890e91af238446d88d90692235a470c967069e0d344b048b9936223941a7899a916722cc4d388e3069e2662459c8b3069a0d2447048b3933a239a458c8b31316264418488b09167268c45c88b293470c2c18389a295f307b40d984e295ef01dc0664af582fa0172579c23302e2094a578c417041a0662577c23503512bb61c182a495d7067c0f2822f01692ba606280b495c30dfc230497786ea0bf246ec97711ba01ac195897a91bb25dc5708977072e0bfc1ac806711b92b9e1bc82fe95cb19e4340826f0d0d2b8e059837b016d2b86035897a93930aec13349799392051c4bc49a1828205144d049bf8282051c4df41b1844206c204dc36d013511a6248846895bf03140594add838a066a1aec35d054929ce10181e2947711ac22c4a0d869628ea500c46b07a120865008a0d14e6208256dc17b07e12b661a589d494530d345144ad788d60f2a56ac1bd0351005e00d801702f204424efc1d713bd047e1a481d5023d126624c8324933b0d2c4ce4ad389022b4606d84a18942152a567c1d511cd25060e981d71281257e0c8895e84c309ec1304acd849604d2565c33105b609e2564c1d7139d2b1e0be817b00312b160e08448894b12940134ac3890611823c8c1070f212b0602e801481ef131407b436186c2) (ReplayFast.packedGroup 6 0x5ec0be81570e8201043c6862b0cc617fc330855d0b1207d419b81b301e6021404f85d5000608a412284ab09c2133419283b102190106248850902fa093c0ab8741044e02dc042809f00060104022804d0366140429081f501ea10a427784cd0a9604342408143028e210a290c5d10556156a280c1b3092212e42608af90a92221423e86bb0c6101360bd817d049e055c2fd85010aae173425f8039093a013400e801f01a216ba284c3f508de094a280c17d02f6155c15585cc816f0e5c17d8393011e2a341c280e106f60fcc1f782790b3616b415283f90b46093c0bd83c504d620941ed80b711720e6c2c044ed8b2a111a233ca9b07dd01d603a87a3050e0a044ac40758f962554084893480e703d43da80750e7a01cc393407580ea119a238c7bf0f4a1ed2215c2eb06d21482214c491044e12aa206c40d036b008c0da440d86d20bac3a9872f092201cc29041b586d20bac0da82b70e7213fc24884ea8817124452243fd81e21ccc39a87310e6e097c137879a871f073422341cb8396044215ac491044e13b2096c0f306d20bbc01183fd056a0cdc3af81f502590ad601182ef01e60e3c24f849d0a02221402782b50eb600dc01e829505c21d721fec369067a0e3c28082b687ef089c40443c387361f343ed439b820a041c3f94091881602441fe83c3049e0fdc1cd847687ef0244205840d0a110f0e048840b0fea1422048c40b07860fdc214842b01210c2e185873b020e22c2048c39f0121104645588cd031e23121e1c41108e20e6e1e1839a88e30fd41278470882310341cd440b88220e6c20584408887110c1b383690eb1110e3ab83650ea9104620687f504a2110a0e3c1c70822066a468c22908f9231e1d888dd0735230613f860e915b0ddc1bd804a87f30fe451d48a7813a0232194c35906511da63b48aa0914b27f41f38171095d228e3ee82390165227e1a6834f13a12266034888a910f22c4082830a910b057c0fa82449057003c41541f9840223820cbc40903f201d40cb4877848e093c0a7485b808620aa42cc1bb0352091c0cd41a5872e16540d28438904b0a2c00d4819849e09440cd4811823224f2407c17b037a094a406c48307c5032617280c8901300fc1ed8ad2900b0724087471f900a1c7c40447a987962a941e744d5840e094a010c02100de1ea2256c877095a1352290c33d04be1482403c40f08911fd61e183f48fd7108423e433f881e11120dbc33f036d146617c85188bc3099c00c89c903ce0c1a1f4c1cd08890bb617683e889cb09bc19244d585ea1782254c4d50952272c095881889ab256c4078127127512a60928123104906d603982f3036a12a2096c0f509ca1354096432987fe0ca417f47e986f6023a3f2c85b134225ea3f1c147028621ca3eec201045a094a3ecc06700c622922cac1c1039a12822a6c79f0b2a15323ebc7d7020e29040c78a068faf26b40c789848c93122c1f0416782ce057c32447d38cbe1b941eb86ea8f9f0cc413c41ff8a9213040ff47cd9352042c49b47c58faa1f740c787c48f93001c30747c19266041408589828b2b00242ca47b99146042445647b7820e1f223d3c1070fae09fc3ec47a5820e1eda3d1c7cd12961f2a3cfc005001615923ccc37f08b10d061a083430d811e5e3c787e30fca09fc3f4478f952e0a1414389e28f1b17fc07a862a8f1716ec2e2826f0b7d1706039806f0b8112ce0f880a309651e0e19982788f0316cc2db85af0b8e03d405b44a181220e0404641d183a212823bbc1bd0eed1d0e0bd87428943074c0ea843d81ae128423e4407892e059c27141b7880e06dc21e477d80ee06623bdc781070a0df404987810ef60b7c1bb8383070a0df43c1839705fe1df43c5814300d628f23bdc78106ee0e0c1c2837d0f061df41cb8093011e1e2c0df8141035208ac05c84610ef51e2e1cb808f0ece06fc0d4822b0cae02e423081d303aa24ba3c1c7830f13024c047822b14cd1e0607580e90f0203ac3b3804a8f070e5c23080b90f051e06199832b0f0201ac1d889f68f030ec451645d3833e08b42e940eb8efa0e5c1d880eb06ea0e041bf878102a60f840b8814f045a118405c87890e9a0ccc48c4789866628d23c1c77d142a1d34485478181d60ec43c0833311091e06075837f07ce0ec43be81410cbe0b341998a3281d70ec43be839704f222140a080eb0cbe0b3451983e7090e0de451a82ff0cca0d24516477b8efa22643a6883c81d7054c3bd838701d61dfe52f83e08efb23741d389d88ef7023c3b3809307ce06fc3bbc23703511dd60b6814e8ed30df413a4767811e29a40494763872e1612193c397064e166413c457980ea01cc2bc470f8e1e1bd420386908ec30e5c1c9819d038a2bc21d9c6230c4a0ecc307475181ca02d402580b306be08b410381e48e9f1ae41ed8656816f235c57580b6853f0a7c3a7430b914e254c4b6830b11551d3e4a7894111b500c609b820300610ac61dd812b05622a7a3a6c34f03b21aba018c03102ea04d23a5c89f031a24223a4c20302651d1e0e48035006205cc3a2c00d021d1d0e0e481108e771cec0c6819314111cee39d88d08e8308441e3817702690b46171829705a11cfe0c981d90ce91cee0c788c68e5b05ac0a8472b95b2275a394c8ef069223c2391c71f1046074c404471f83b2075440342ad901a0ab4408458b8b16))) (q (ReplayFast.packedGroup 6 0x11e423485490aaa03cc24f412d8cf61a1433f86950bb60cf4175836908d1024605b8457085a010412a825b0606072c12b828b04b20ab4026874108820e7c224841f104a020412881c107e60f4c096867b0d0a19fc34a8673060a0cf41758369012104b612d8255025a0adc1858305067a185422186290c120bac048c223012102de0e3804104b20954156825b060602dc0e5874104ae0a2c0268285003205f41fa846b032a279c4aa89c7144a0754319867701ea18320cac1c70396010412b825505160a1400c817d07ea11ac2ca844707e6122c284825b0606065412c82ad0e8201341ef8233046a0f9c1bb80b9078e199c34586210db6191c37885ef0e0e056c0fa81b305d60da419e8a50850b071c200804104b20954156825b060602dc0e58195009a095c1608341050a10343d1428584b60954142806b0fdd0a1612a825702160a1430d86050c2a1e6c3ce818d08550d060358a1c838f010412c8255055a096c18180b70396095c145804d073e112441280810382071c1ef86850c0a221c3f84303881e0c5a05bc1cb032a010412b8255051601343a0842908ba02dc224830302fa006403a40b7839a070405b430387ea11ac23783f3008201340ca81cb0e82117412d8259088e1424245830315e608d41f383770172235c36d825f0de10c0e0e58041009a096c1ca825906060f7c21d896312d225cc1ba834906811176214845d01ea1a1412f867e88bb190412f863a8853186c12f8614881b095412b8285050e254205bc25504ae209403a80b70c090f7e1818195009a01041ca840d08ba121c1ef80b9070e0e04546842887bf0104181804d032a0e541bc837507be10a2243c25b04b20f1c1b1834088bb0e54216846106ee0dd41f38429887610a2216c485090e10a6223825107e50f1e12d825504ae09641e3440d86060654020804d02e20fcc1ee83df87be0e3c25043df84b609541ca825704b210ec1c083750b3a02e41a083c791b209fc12043418d161ac40c0869e860701040ca825704aa0a2c1ca82c1104a00640e6839f071e05f41f98509091a0cd421d42c184aa095c3cb41958082095c12a828b009a1a9c33d82c10d3206040ca839f096e209430887c10b4a1edc3e241958082095c12a828b009a19ec35382c10d3206040f6840f0d86072c200825704aa0a2c33d8699035a096c1ca839104b218443e0834107ea0f141e3857f0c6e03d44a18785032a25244a387870606136415443418c2205c40be865b003203fc3ea42c18082095c12a828b009a19ec35381c114e211240e58611058205dc0b8817d0c6e196c00c80f50232204449881090f8d0b060e0840c816f095412b80750f4602dc2c142b784aa095c32080710c35072e0bd81ca838f006c12a82570b4e04b43c780b70b1e06042c9412d84b60954361830b0c2102de12a82570f1e002c30681810c11008600d85c30d86168436a86850c3615bc00580208123124452940418082013610681c6808302442ca83970082111c4038081010602dc0268381010a10ea026c595088e201c04180b701021124200806d025a2b2c15b828b009a1a0c34986790bb21244076842b0cfa0f1416082d715350ade56583930a8209a2026c595088e2b2c05b8213100e1124145834107be0df41bb82d7009a0ab61e282c0809b0e5c21d83d30426107c2ca804d0e8210a41fa847508ba092c0be8ab90896078c00c80a1085a0aac27f84ab056e191436c8573055a1b22255c6c100e218fa155c543097611e42fc866f055615da15bc36509fe14441a882f90c861b5c3628571055b03d401182ad056d10b631386190c3a110c30f85cd0bfe089c17c84c2885316541f6840d834e14221a0c7630802107c0268741072e119c1f383c508d60fb457982a10a1210ec116837501720d0420687050db21bbc2f686c9092203b4215440d91b2235c07a871b0c690d0631386190c1e185c221861f0b9a184c305833d05c61144234412d810602dc109841f009a1d041f983ef0496055c0b8817d07760f1423584c91572079406780b906ee0dd413c832f048a04b431386170b9a0fdc2ff42458d261a042ec83f70ca504b600c8279072e0e4c0d9810d00ea18d436886c10aca15fc32c8491044e04b2086c78d01ea174432783f70c7902de109848509160de41c3848f0a5607941f983c501722ae4067404180821654223842d085e0e1c049407181ea01d2020c09100820e5c276807101e202542ca804d0e821124403840105f604340ab824f02e205f400a808f151a0e14070837b07de09e42d682a507f20eec1e282910f020d0403780b70c0618642ab8613081a183a086c39705f610ec0788095009a1d041c983f507e614241dd83c508d611bc5658233045608d4135832f07ce20941a0837705be0b5c05c8aa90b5a1e0403780b70bf6180c30c85570c26183c0b081b4816f1e7c238407189da10c41c080b680df01bc0388682816f02540464041812213b405b839f066a010205bc091094213b42ca843100821122026c17b022101061cb84ed0876107c2ca840f034e14240be81710082157c34386830d2616343298337010a089c2ec82ab101212f4340850b06ee0c8c17c8688808314240b8817b02fa055c3a080410c9e189c33785770b5207d407a81b301e6021402285f9044a0aac01c84b90ed6138a020c4910a12) (q (ReplayFast.packedGroup 6 0x8a446880a10a92130406d8037155e071c2d685cf022501462978031009a16541cb843b083e112c39285f90b56179c2ec821d042611f4129896f00a21734407817302da05e44fe85d1009609ac2ea8553007a01f608c886e80a3055c248821d15f203cc2fb807d0aa605f42f84041872e10ec297808f0062115c026841f089602ec020812d017e0594392821d08fa151c24e80510272020a0b2c41f089608a446880a30a921aac26083f701b6195c01b88a502a504e62ca8806817f112c20f8041011e09e42978397087609dc39281f1043a11f42a1854709a61274028806d0b9e02fc1b8836d0bca29242f440518bce07a45358003001e17342a9804705d20594452815300a200f42ea412d806214bc2ca87010bf204b419b88070ded04b622b86b90146086c22581f10e02035c25d84dd03b612f4285841f018301ac191404180821c042fc86b90dd61b4410d80a304de0ce406b83250a1612f2020c12d00821a9406085e2825b17ac35680c1814609da020c33901821c942f3821d04de010423e40c1867209dc46880a30a8a1aac28584e4806314bc1cb843b083e112c22d8459045600c41bb8279025a02c40cb813901821b3c37f85f50dd20ce4137804111a104e62d585c50f1616ec4688339008102c60588778818314bc1cb845b08b210ec115859500620ddc13c819706e603bc0968491083e112c06088d10a8614dc09c8401089103062f585e70182178a0cbc595072e0e4c1af81e3040211241458265083904b61cb84590a5e10ec2ca845b0456023c018837704f2107c38085f90e261bac076849306be078c539824f03d60804102864f0d26172c1b980c10da21c6431381b301ea04b40cb86f704ca0a2a096c3bb077a0fd438640c1867209bc172849909d100c61cb843b0a5e165422d822b08b2107c2258031025a093c0f180a1016209ec13f82770c9e172c060871284f7179436f8277845210f2096c12d07a60e4c2978595072e116c22c843b045600c41e8815107e20ddc135c7d304cf29dc1ed83d90e1904b613e852f072e116c21d822b0b2a1164018839307a204b41af81e3049e0fd413b412d8a5e16540968449072609ac133844b0a5e0e5c22d843b0456165422c803105060f44047841f08020c541f781e9155a003c177837706be011c0f1815303d60aac29b84650b92193438585750dd219b401283bf007a2a12096c44b0a5e0e5c22d843b0456165422c8031025a0a0c13d82ad07260f441cb8201040a107401a83190b9e0a4c14786350d9e16ec01283c110510a0e2ca85e50c721b740fe82b5080212dc55a82c084ff17442fa80c10b5509f61cb835708b109ee2978595089104b613e852f0b2a04b4224427786ee27f2096c52f0b2a0e5c22d8459087608ac018808f083e04b2018ca73040602c435e812f006104b6200827b04ee0e4c133839708b2116c225839d025a0ad413f83390dfe190c1e08a170506288215ac6df0dba08a454085430a9214dc260813901ae16f4050877884ff0bac1b4836f05de1bd403c8aac825b0e4c13d82670ba217d42f585e507820ce43d0812c84fb14bc1cb843b0b2a116c1158449080209ec13b841f08960ad41298111149e07e40f58203073a00d416082ef04fa0bac2e885ab0bea12a401283c104fe209a175c2eb01da11a43278713078204b213ec27b04ee09f419c84a90c850bbe1b783710b910b062f286df0c2619f431c80ed045206cc15bc15f08150ad61cb843b08b608ac22c824f055b0d7c0f14259892e1254384407580ea096408581051319096612c87f0850b137c170425b847608b422d42598f4e1e8a12bc0ff07b2217a12ac0ed01e61c7211ac22b0351088e3d687b1020e1eaa039c47100e61ee20e6c039111d071e2e585b507ee16fa0dac88d08bd06560bb83f283232b4423d412d89260bac1b784eb0a6e118a093c3750125047e4d280eb146d02de11683e6815f1fdc093884c81370ffc17f409188d60b12039c105021622d2038c96d03222522020c5450a160c92010c2cb023d002e1d88240800f02dc103804104b20954156804d0e82096c12b828b03960c0c03884730802024400c8033025a02bc040851f004201cc003819514e1001e00586050ab218242c185b1035a001c04d4195816e081c0388473087e0104026825504b60c0c048825705161d0423a81cb003202bc0408259055a00cc28f802100e60cf409683bb085e10c4115850902ae0fb4545800b0c0a18542fe83fd036a1562005c25504ae01d400587a70fe1002e004800b0a9d02be0e680af071d04b600c820708e6095412d8303032a10fc09680af813e0cd4041819f015e024c0d381e4825b00cc00c825504ae04b20cac0330032095412d830304ae0e3c096c0810a3e01cc214845d00e901ce04080190cf618dc308856700e600142cb4091816e081c0388091088e09240f2409182fa0fcc05b820700e211cc0208395087e122c284822b045a10ec1be83e680e3010412a825b0606072c12b828b016e0964156804d0e82112c2168457012211ac54c83f507de2a6c546815704a205f41e9837d088e006420f812d00e20adc361407180320e541c881c700e218dc2bf86110cb6159c36986c703ea06cc07982ef066e0ad2038c33d00e2065417582f30ad5071e1b483650db501c612a82570c5201c432841958922) (ReplayFast.packedGroup 6 0xe5c1bd838708c104e62bc85c10b3d04261e18139126e04244b84185848e2b32087c813103604944144025821e009431c416587262b5a0aec1930b6d030637383b50dc902ae06080ab0df90306060870108461a720adc15b0e120edc366415b876a0ee436541398fa20e6c3ed40f38c4a155c2c086130c3e0d140794025821e00942d9410f8272007c08741398aa2008c2de40f381e608f2096c6230c0e182c3018497042d043e2b480258e2e00942ad410b82f21d12083c05302d2057433440c385a20d9c296403d8186175401e8552818700fc01d855c8137041c42740318062024a038c2810c1d01b60a8815302de011a018c523006208dc24281a880a30144084810b10810146425810510b90106028806d0082214a036c141028a2612028c8dd137e218a020c14310f100c6036804100e21c04114805100620e5c22587670126023c33181bf046a116c35681d30232035c32184c10e82152437d83d708fd01b602080710e0208a404d805100620e5c46e81a30d3a023c0df823508b61ab403681850d0d01b60df81a9048e08d435688590efa066420a85c500da1bb41b684b280e3026c03883af11b901c604d8031072e1d9c049808f037e08d40d4845b048e092c038846b026a0e3c061810f08421ae408c866e821f1ad408c866a80e300c4049808f037e06a41258215046a1d9c028809b008203b41f4885901de01c408781390922108435a866b0c4a074c096413981da1ae433787110c4e074c24a812d82b629f457c4071813600c404783e90126216407781bf072e08d423085d700a2173c1ab8071063e0436086818d031e232a086c95f115101c62088071031a1042077c69308421a3a028c09b075a0142061c64f0842192a060c421084a1a8a055c711084e1a82028c051013600c41cb87670126023c0df82350352116c23082470496175c4da8945015619bc210866b07d211ac4f88135024a18aa055c97d136a050c0a089f310ea0b7c1f3405180620e5c05587670126023c33181bf046a116c23086ad0bae26d44be81190286190c02889f2815700c41cb80ab0126023c0df823506b61182055c0310ece0104060866304da1c04114844b018600fc37082e107a62a041bb85490df2130405580d681871c04114844b10c6214c0a18ad11501030601883970ece024c047804b037e08d409640bf83862ad204dc0930062026c4e189870082112c3b3808f037e08d40d48215017e02a406040bf811e06fc0d48247042a08d4485827701ae02cc35c84bb0efa137434981ed03b5026e0188789072e026c17d80410062112c032806700d6233c490827701661ae4047818500ee1a4a04dc093072e026c22d80410062112c04781bf03520cfc10a8067017d030635c8657028605040c840bf84ee035c3808711097a0cec28580c0813700c43c4407d8312062c2054041808217a42fc85eb00620e5c22587670126023c2ea81bf044e08d422d8725067e17cc210833b0fd61514285832300d6261c4e18143023228442e880518e820f8a020c031072e0144020878908c1014601883970f12116a020c5eb066e17e4248844b08ae1c9410e80410be610843f585430a8a15242698507093606dc2ec808f041a0c043b081c500da01dc0cd85ab080211ac07781f106da127c061830d003a0acc12e82c70bc90106018838f011d00c61cb841f087600c402080510bd601f42f48377066e0e5c22584610bda081c11581e306ca0be40508351115e144a03ec041006214bc1cb843b081e0ddc230809b040e08ac0f1831b016a01e4047405180820ddc20f8397087614bc2ca803100820144119808f021a02fc22584610136081c0f180a1016a09dc03e410d84660e5c225837708c2081c0f1838b15e6028413b870d05ea15da05fc397087614bc2ca8051046603b4018841f089602fc230820703c62bcc05082770e021c14386833706ca125c28c40bf86ee0102028c52f00620144236839f011d014602080310a5e16541cb843b083e112c08680510272115c11581e304a6028405a808f02ae02fc13b87050cde189c112880f02f2035c38680450aee12ec25f82e100720bd4288849d052a013c1a9801d06ca2aac37b413980820e5c096c37708c1014602080bf0a5e00c40868051008a00dc0268595072e10ec20f844b000e04b41bb8aa2825b03b411581e304a602840ba827701aa1a4c337870d0c9e13040d98225092e2212086c007101902fe02080310a5e0e5c21d841f089609b4193837708c208ac0f180a1016a023c13b87010cde089406b84bd0a160c9419b807d8dee103c03c831a80a314bc0188041000e0b8414280ed008214bc018804d072e10ec20f844b053a118411581e3014202d413b86930cde1c340d98225092e035c26088850c9e0f24017813680830e241cb843b034e00c422b852f009a16541cb843b083e112c020805101da01f405f8491045223442a4896f0982036c01b88a502a6071c122821304a6055c08683f70d562be430b410d8cae2be42ff40bf883e1ae437586930b96189c10d81ed042606cc05f874115e6193c337804b021a00fc08c8842817f1bac07689fd0e1a101c25c80db006e00fc0a9866e80fb0144018852f0b2a0e5c21d844b017e1ae437585cb0426094c407817302da27f4135864f0cde012c01f807c817f0e5c21d841f04ee)))) (q (q (ReplayFast.packedGroup 6 0x3042ca80590312012c00d80390c56175432a81390cd61e340fa8495039206c42c440398082063c01c40f18312012c00d86530d021764338862d0d1e00f4076822102b2125447184bf0972135c27181fd02421a440a4845507b61a4a060c059004a02840c4804b00362ad40f0817902fa026c0608039007a063c34686810ce2095c301403d807a213a01cc0391125030631585d50caa194c2ff866901da08840d681f5080e12e406c409b908a01043c6865280b300941b081890096006c0188217005a016402082150baa197c110837f02ca00bc3e7820708ee04e407883bb01362ad40f080f302fa06b413380c08137062402580410062085c1bf866f0baa088432f82510356165402e80c10cd600741668423104101660c4802d042e0094025809b039e060405980f3033a20641058add033603140e18ac100b1026e0c4802d004a006c04d85d50cae08840ef8135027203c406081ab035a2ad407940f18c5607d407880bf01e504e600d862b02ae058c1f98668826b195c0b28189042e11540db826a81e318ac10b804b03f607d42da80f3033a206456e805f018a2b02060c1890baa03b4018844b08160dfc337409b831200b4012801b0062112c0e2821f0272026c2e8815901e2173407f81af11ba1e4c49b812108160302078c01b0312174410b8031089605e40f081ab0b2a07240e185f30afa03cc24a80f103ea138c4b7813501830dfc2fc409b838a06240168217004a006c01f863d036e056c0f085950136185c07f80c11351056e0e2821702f2206430b80f301fe03d449b41398bbe00fc355410784162bda012c025005d026e04d8112819f2b74046409b801a0232017c031072e0dd45704025813600bc0c4801b00620dfc0b2820703c6092401283350889009613581db00960e5c21b802510f6033c019853d013a1282012c04b006a2bd410b80250271026e017803106fe05941358207078a11da017c031156e00bc13a81890096085404d802d02ca012c13a82150136081c0f18249156a060c079c6530d0200fc2ec409b80ce20ea017c02f040e0592017c0310312006c0f1824904962ad404d80f3005e09941958316805f062400d802f00f20232079c1890096006c0418081019e03cc287803281e706240258031072e00ac1ba821705fa2aca04dc04b019a00bc18e876301e6026c10b40f3913220ea017c04b006a017410b80251001006e0c48031072e03cc01781750052006c1be837506fe059423080b50422078c27c822d0096026e02f800f011900b62ee869b007e195200dc189005a05dc00d815b002d00b6079802f005200b40bb821b00aa0624018874706fa0dd41bf8165013602d43a083e504d6041c4928a06843700c42ca8335088d085616780410cbd05de0bb8031072e0854396822d04760dd42304215805e05dc42d809b042a1d040b24215805e00c41bf8a888137026c0a94177805e05d40bb805e8413071408482018c2e00fc2e64177831200c40b4c37d009504b613a812d02d205dc1408855030b050c432417790ae050c43341698d960f6435f415b837a0232096c7af02861eb2083c15b0765026e1cb8ab104b612243a083e0807b210c0a18840807321c40a18860805f06240178173022206f4549402f82ca1d04018812d02d200bc124818508d61124104837d031200c4023815303e209ac1008176805f059410880f3031200c41cb81f1007200bc1ba80b514c500e60b4872d02ca1d0409681cd01e606240da801503e209ac00e8031072e0a841ba846114e602840448333036a000c10a8107094e12e401e865f0bce00e4471403d808a00f4169809b111d0856022855d042a15b2083c10705d20bd437242158ac203fc01e82d283e30dfc01841cd86fa00c20b4c1650e8206240b4816b15620f941c183e282d70b7c023416982ca1d04018848906fa0f8209aca8108f617cc21185dc825b0594108874101e600740c482550aae188c0b481f102d604d41dd846b0792073430983d305da2a1429380371562292c257822d041204b20f8c62305ea05a40c485cd089617fc01c804f094e25bc25c81f108aa114c305861f015a238a0f8ca791502189a0e6c1650e8206242e680f3003a00c41dd81cd0bfe054c1be8046839b188c2ab8039150a0f641be8616836b011c0a98109042a014411140b1872e1164058845a82ef0df40e640f3826e03cc1e4816580620e5c1ba879881e70e5c079874102ee1d240da40f3826e062401883970726112c1e581650f5208440f88133008a092c0b9837d06ea0dfc1f2846104d6078c05080b501e62aac3b18ab3042f00f42f3856d0072197a079c3e501e6265404640f3802a096408480f2842b00f40e2865e840300f4447809b10bd073634080c10fae25c2004c045003211240e68a7902b608040e286530cb2157400485a4840301443d841cd803207340ad83c312e1073602285cd0aae17fc1d981cc83e3084413941398ff21ff40d18802821f04dc400881b021e136c40a406f827201bc2db40f381e6185a086c10d13ea139c4a241ed83c60814100807e83b71a6c32a83db0d4501260ba816b0091071e0a583a8838b051c0a288dc836f05f41f9406f827201bc2c64031806206261cb837b070e062422c822f040e03840f140eb935e03ac51c41978a9a155c3e4858083171e3c3e0860e8313) (q (ReplayFast.packedGroup 6 0xd8c2e340f180060e5c05340bb854e03c425180ba81e3000c4e28989129e131c3c88a0a8177000c486802713d203ac1cb8a431192029e1888586804f029c1538003129e03ac486898900c62324078830104c6145c27984f7030e128c26580270a7202ec48787ec81e30e5c001890d00d2161450240a7800624340cf8069140a1d8c0018069140a03ac18080a7055e280c1aa82a2814f1aa413180a7094903ae4e28123129d036e06d80eb13be23d2075c1d503a624a206dc9bd141e076448340d9886a2b1421d40cf87a61f940a3886a818714fc04940bf817e26d456488ec817f030c05f81d913f1030e47f81d5123502fe0eb81d3139d02c627e80b0816f02dc0ec81d511f902de29988ea813306e404c40b189ee0a62057c22d09a9000630085ff0001026e1c38379017102460488a05069e27ea048c34b069a280a03fc07f01e2215203fc979028205144c7407d8e461c7c40b81d71039016612588a2809f07cc1214039807200f2022c2e1042900c61148190805f06cc442402d86020482012c2890ed1007e11480da803706344274011847208cc04640038006073400f803106ea0dfc1fc84668007073401280370022000c00d81890062112c1bf80cf02a617fc2ea865f0cd2085c135866f02ce0b9c54085470a4e0bc41f58659076a0424335800f0b2a111c21884a0804b00c41be8011003e006c0c48031004a00b41ba837f005e0fe4022804b045a01b2022c1530c5609ac4278891024a21ba016c0250022007c00d818900620dd41bf8165005e02c441a83f914da0fc431585d50096197c337824b02ae05f411481e30aba028417480d9097e1274027801d012201140164025803e0624018805902320dd41bf802f016e009441a83f9045a0c1c0b8816b029d016601880cf03120164025814d038e0f4c018844b07ba0dd401780b103c6094c050859501850166018802f019e00941168a5e808b02bc02281250ffd0046018813b004a0734008803106ea0dfc01781cf003e0fe40c4813b0096006c225805907de09aa02cc85f02020162016c84310d221b415887fa802304ec0188011004b0df41bf83e68023071401b801f003600c4008837d06ea0dfc41a83f900fa0cc41d180ea8023000c46e8053038a04ec00f801b031200c41be837506fe00bc1fc820101fe041401687e10022174401f863c8023085c01b8025021e03d4079805703f1000e00f801b031200c41cc83970726112c081807f000604ec1be837506fe00bc025883507f2073c56d826b00b2085c0bc805f002209d403e88c7139901f602981411356266c4cb8125059618f202cc041007a2244437885f0ee2049409f813d023a193c267807d01ed014e0e28058808b048c095886c800700c4001835b1069000e0c4809b0baa006c315807f003e00c4225837d06ea0dfc32f83f90cde08a456d866904d6058c173847f0a8e12742938003150e0efc32e40038226000c0588165003e024400e80530aba05e401581110492011204dc07f02da0544124811080ff00c41be81f1003e00c41ba83f91535007e00f83350061007e03f81f1013604a400f83d3031200c422580bf005e0df41ba8165019e0f9c23b817b045a053c1e28111026a078a04dc24701350486090870f08061a3a05fc595088901fe094801f031201fc05f84830eee023205fc01f016e00ba03fc07f005e04a400f8189039207c454a816b0e860f8c1168774816f00c41be80b1016e011203fc129005e02fc03f8129013a044a094c1291032067400f83d3031200c4225837d06ea0dfc0b2802f0162033c1f38a5d009a1f7456e822d029e0f140f68135806e0284061c0c30bca1b7c0ff8a808253007c1e9801b031200c4225837d06ea0dfc0b2802f0162033c1f38477045a05c41e2825303c6053c00381ab014200dc06181290cf9030e09a80c301b212fc26085050a9211fc37582d10e0904d62f385ed06ce0b4414b820f0a05030e076823f0452088437587110e0a1a8c17180c3037e0d142d441298bca18e436f861301da07d411482b68243102438741198062033e1be837f07c101160c48045006102c60b28207005d026e10980b0803f059406782510492093400d839308ee007c04d811881831a041ed8652813705440c4803106fa012c02e802b008b0dd41c6802e803f033c126847704a209240a8801f037e06f4018837f0182006c0c4801502420f141be8045042e09ac0da809b109e224c0c786028243033c128801b072604661f983ce819f00c400f81190496033a08cc01f0232094c115802e8233007c0188247019f0cd40d440c180620e5c40c81bb10b207e40cd8433041a116a02cc93f028224da012c12b0246277200fc03106fa062400f806d045a00ba00fc01b0312012c01280a100b20304067862b0baa197c32a855d01da0884174816101b212fc25c849d009e007c2da808d0232194c0fa81ad09c61dcc3b7818f0ed5033e0608059004a02840c4804b0036112c020803d0072033c0ef808d15ba1a042ec86710c5a157c076822102b20ba447184bf097212740278123025223743b681a109c5033e025803d0072028405980cf02320232067c6750bb2033c316411984162b72060c0c1005d03c60c2887e819f07bc08c81dc8183062401280590142077c06081ab0b2a048406780f08243062402580590756) (ReplayFast.packedGroup 6 0xf4c2b186b30c1600ec02883b5095903c606d8003033e0e5c17f86af016201a432b8143091603d206dc01101a6024c0df8003033e1c943b381a9046e02f2069c003033e0dec3578011008202c41c386b90d560e5c043808504f21ab421d86970482109c06d80d3141a28fa06dc83d05962472069c74d069a28da020c397010e0bfa008c003033e010406980f100220f9c06d86ab0e4a195c3a7837b0d5e22e407a89e113a60d3c47b40f58006067c0a0883b11121d3444a401182a600443bf40db81e2010406d83e7016d03c61c3837f011d036e012800301e2237407b81d713aa21cc3f180da81a7010401280d3011e02341ba837f01960f9c05e80b701e203d40eb80f791de20cc0e280da81eb237400188fb0fc602b433240f1804a000c0e981d5123e239c41f814301b70b3432f40b7804a000c05b81d303aa24aa065c15310ee292c57983e0817b000c0cf86ab0cae0f9c3a7803f1076222444a874d10dd019e03380248177075c41940b7804a000c47b81d713c102c600180b10e5223ea058c89f00061caa03ec06b0b1501a60018363004a067c45988dd0d5e074c5674041854a2adc3f4402780e61efc3de88c10f75009603e80250276009c02080bd06f20f9a013c025027622b403e402580fa0dd403e83770006067c013807d0bae0094150806905160aec15c81370c6202c449c880b129902c605889bd0256205a058c1250246207a034c0270006067c35580250d5a01f42eb86a504de23fc034835513d9009e03e8397016202dc05e837b0196009c21a8766804f00941508279004e036c0b880f1000e09e4001819f017602a2078c28b05720fd205dc003017e03ac22780bb0dfd03ae380826f0da1036e03e837b07c201b411980928197000c05b80bd04f202fc32f82710cc502f61bb807c816f0dd403e40b186f201f2053c65d0cc2097c32c40918cbe198c137865880fb00940138003033e0e641cb8393016e029c04886af00fa0764463407d8006067c04886af01620094151802711d201f43228a830e06113c57687048123009c01280b7014e024405e834d0762260203ec0030246049403e82bd01b502de16a82a4814f009404880270006067c47f80bf13da0d343574091872e20d417f40638cde19942288656804b00941bb809100c6009c001819f072e0df417f80f10d5e02fc16e82db0082054c332409180c627ac193809080c700941cb8a9100060d8c04883b101d50096001802506c6024407583b100c502460018363033e240405b80910d5d018e0138003033e03c43578783017d00960138003033e009405380cb01d6018c357834f064e23fa075c0270006067c46f874d11b9018e1d3806281970e5c19689ea814f00941cb80a7016e0e641c988c7004e000c0cf874d017902de013890103b226da053c0250006067c35783b1004e25fc1a788de804b0bdc1a3837906f60dd41938763004a25fc1d889ea804b000c0cf80250d5a02fc1d28063804e26ec0ec8904804b009c1808063004a000c0cf8397014e107c21a8595100e0a2c05480bb092602dc39286a501da09bc19c83210a160aa427840bb8006067c35b86cf04de02fa05bc00304e202fa054c6ab0dd6113c37440a7804e000c0cf80a701521aac375844f084e1084374869b0dce070419f40a984e20ebc4be40a78ef6261a031c025004e000c0cf80b711fa27944d986ab0e9a0d8c1ba83270d5a278c137828b0d4900960018397004a018c4a380bb06c60c440754063804a018c0138003014e0d8c07881130f82187a053c025004e0e5c1888585061e067407580a905fe032c05340eb86f60dd406140b180060a7c49c4063804e000c0cf83970f861f7c3f3874d03b20d8c1ba831107f6169c29d4025804e000c0cf80b100c602ec07580250e9a01a44dc40258176000c0cf802701e21abc0018025017a02fa078c349069e240a075c027072e0c444ab82ff014e0674065c0cb01d61a24228837f0d2503ae05380270006067c0c989c10e9a1d2a065c0270006067c3578675069e064c48440bb804e000c0cf8397120226dc0ec86af01220c444ab88c3033a032c4ff40638162009c001819f072e0d8c1bd837506220c9c1fd819d0176018c48089b711861cfc4ff40cb832619d205dc19d0006067c05f810d0ce9018e05d88e900c622ea05dc0270006067c05d81d9017b0ec446f40bb833a1aac3568675059609bc09886a5008e003c04740b180060e5c46a80a906c60c443ec40a9804e000c0cf88d512721d344a340a7804e000c0cf889d0e9a22ea02ac3e70089009e0018027017a2812013c0a90006029c0138823072e0c9c19580e90b32023c0258093008e06fc02a81170fda0a340c540a9800621f400180b1140624340cf8397064e0cac4fc82ff0b320b2c1bd86ab0152179a058c0030162283c013882306aa0af2058c003014e27a40138823121a032c50280bb000627144a78125131202c450180eb10fa046c26884cf09ea131407c80fd0a72040c0c387ed013a14a4130808081d70b641aa82a48163000c4e2894f024a26241cb80b109960a6c07c85390236040c3f6887d013a2afa065c003017b01a448640a7800624341cb80a70006243405dc0631191009e001890d129e0074075802713d202ec07888c9019602f42d9813701ea1474509819d02b903d61d080030122))) (q (ReplayFast.packedGroup 6 0x1f3c3248291065e0a2c1e482bf0026003c033815302fe094c07382171105004e01280050006020400a80d10ea2017412581e515c500362ca8025000a000c276811302221f3c009828b04960cbc04082bf03ca034457140018006013c23a8051081e01342ca8025000a0e4c13a8269002e1d8c00e8053000e19240008103022600340888067049605cc0b6804503ca0f3c15382c30a36038410b80b906f209ac416884f10fe03ec4454001804a192400e839304d209d400280650586009c3d483cf009209cc00c800101c20824020c12d008101962ca80050a3607a407083350032015c04981a704a5014e1c7801680770084014c0651059008601280f3004206343c688bd028222da010c00312ca014c4ae897512d6008449f401b803620b2013c39302662a3a00ec02506ba001200bc4ed009a01442078081009e0074068839304d2009413a800308ea165400280170226001c324802700ce054c0148a83025e0004073848f041206d401d804080cf00940aa800480530094324811304ea00140a9817f04a6039c24781b5042e00ec02085fe804f0e4c0158029079d00760268051081e02041c98269004a09d42ca800500de005c089800700e61d4401386170b0216bc30c86030c1e188c0cb82e506860db40fb849700b6007425a406386ea023a027c04f00090146002800308e6013e109820715c500961be8025009e081402840238abe18b4011867c80a3001407083770169013e002800301c20094049822b03c9010603f8109009e1ecc143860e80030e4c13486590002029c03a402d805a0104341404f82121fcc51180711461010e125824f03c90106016870f080a1bca017c6870cea1a0c32980ef0d261a44016821906d6013a012c00506ee0e1405c40118006092412681e4800b00141d38010800b00140128003005e074c0ea89268077188c31383d50c2d00be0028025000623cc0eb89da803f03043494011800a009446e81d300f5002e13780c90a1a0c92002c003033e001400886b90916002a008c00b0022000c0cf8005083e0f4c01b80e90e4a08a45694005800a03a400840058006067c00286b9003e0dfc3b3401f8016007c008400580160044002801f85be012a002c003033e1c9400880370076010434b801f097a12c42608229092203b400582330ece052c0d48ad5011209342ca81bb0c1614d435a8675068a02640178097000a18c42dc87150ac50106001819f0e4a08a400583d3002200dc2138423003e1ab435a84c10b2a15240b4816b00860dd415280a48077000c0cf87250452002c1e98011006e2b4a005c01101d200ec0058093002203a401f400b8006067c01d8011072e0b6416e83770b3201a400586ae807f012c119806c8077000c0cf837f0d720e041be803b0cae01b412586ab007e0f541f986b2807f000c0cf803b0cae0df41c0806d04661a5c124837f0d721c941148375106a004401b80a50a92130400f403b802204ec01d808b02d100ee09d80110006067c01d8591010e05a201dc095094100460338011007e010401d8833000623ec46e819f06ee2bb416b88f7028e018a020c03f00220b5c0a9403b807e019c008804100fa00ec028407d8006067c32b8141038a0b5c472404180ce00440128003033e20fc41881d50cae050c16b883a807f019c0088003033e0ddc02086af007e20dc41f8349007620e201fc07d007e000c0cf80410cae00440a0803b00d101f6001819f00220ddc02086af007602c2020c01106ee019c001839700f601441968040807f019c008800302a600fc16d80bf076201ee0128003159e2372020c3b1017d00fe001819f00220ddc357815300760b6c005806880770e5c5484011804a000c008803b007e01f403d894103a6075c020836306f61d8c2f380a30b7e041c03c8681031a22fa03dc07d007e000c03d809106c602c43714091800623ec4698025033e0e5c3b180910d021454054832b15cd02460c6818f11360c4c47c407b80fa00ec0018011004a075414f883f11ce050432f8877149602442c58763015a01ec1898681031e24b2056c02500060664450818d0d010246035802480fb00ec0018783017e00fc012807d0122075441f82cb123d024641982cb11dd01f600181d303ae2754165887280a30094001807c80831b8c01f803b002200940e980ad016201042f3403f807e0a9401d802500060d541bc837b06ea1bac2f382790dc202fc04980cb07ce197c05b80cf038a0c7c0e880bb10e500fe152803b00060dd413c837906f602fc04980cb07ce02dc135803f05160e841f7403f81d60f6c048403b8006067c355803b054a014432b802506aa0de41bd83e70e9e1c9401f8a5880a300ec152837906ea00ec152837b017900ee069803b06ea0de402880bd8196024a028c03b00060de41ba85d7033e034c39286ab004a195c1f3803f105d00ee028837f0022000c0cf86af0d56034c39286b9017a08a40a98a4b01960f4c1f08697014a1524260803a814b000c0cf86af004a0e5c23f8481089a107c0d184230d6e22cc35a833f05f900ee52588770452000c0cf801f01ae00ec05285630b7220ac29e810b0a520332028c003033e034c392809300a2032c05e405181b6000c0cf86ab0d5a0e5c17f86af04f2090413786a50022034c04981bf0e4a10bc35a80f102a621dc4158af3155e) (q (ReplayFast.packedGroup 6 0x22003cabd000e25f2004c993074a267a003c003074e0ec44f74005945600060008a608007291c000c00500120004070809280030094006800b01960f9c000824b00060fcc1354003802602140028001045602cc0df8007013a091c0cc802500160034065800904f2007402a838906b20f9c00882170e42042c0104001801a00240038013000a021404e81bf00020e5c1c981a9001e02cc0018795002900460058025001209e400680cb07ce001c009801d00aa0274014400380260214002800f0166002400680250016032c13c8007003a015404e83e70002000c1c98011154e0c240ca83cb042e09ac015803c8023001c009809d000a0094004800d010a0e241ac8319001e02cc00580cb04f2007402a83e70006004412780d100ae00cc10b8265057e00f45638030802300241cb800d002606fc0d48435000a001c012808507120d6404e831b0826003c059800b019609e400e805507ce00041c9825302220fcc063826b079a017408782c50042006c011400f8012003400981bf004a002c0658279000e007402a8005010a0e241ac809d07ce000c02181f903ca080c08883f304d600ea006c013037e00140428379017202d40218a4e800f003c0048013000200141cb8393034a0044003809f002e003405c807706f2005620e80d8800f010c0088009001e06940098017013e024c0038a4f01050046004800f034a009413c800b002600140018765013e01e400e8017004e003405a809300860de411584af00be0f9c02a81e5042e080c01e829100262014012800904f2002c008878d007204541f9804080230094004827900162b940358880801f00240098005001e038404980c3037e08d403c800c801f00241cb800b002600040128005072603843b38093018606fc11a852515be003404d824704960064099800f0efa0f9c4028217082e00b4017885100721e32007c01300020e5c1c981e907d201dc20e400980260004012800500060e5c1c9838106ea0dfc05c80b50022010c2e9820507ce1df400a801f006a1074007880507e60022007c035066a003a01ac00b004a005413a801306fe0dd41c08003000a02e42e983e7003a007c10b803d008a02d4102804300f20344195831903ce0fc4018c26b0057006c44a886f09f62242007c00b004a005413a837f06ea0e0400180050172174c1f3801d003e085c01e8043002202d452788a7001d007e009801d00160dd41c08003000a02e42e9802506fe0f9c00a8275008a004405a82050efa010c000839300be0174390810b0bc22ba401583d1066a0cac1f8831904d60084007884e802b004c1ba83810006001405c85d30086002c01280150a1e085a00ac013003a002c1ba83810006001405c85d3004a0dfc1f38333008a0cd400880b5040a1df40218a4f00020e5c1c9803d003e027c57480790e92005420e83e9005a21840d18896803f002c0098333004a0dfc1ba83810006001405c85d307ce007401e832b066a004405a82050efa00041cb8393013a003c18d838f0831003e002801307020dd405c8011016a08143be802506fe000c2e983e7001600041cb8393083a0fa4098802d003e224a005c025000a000c005838106ea012c2e980b88017004c012800504f2002c07280670096003c0b7857b14ae1d9c0d280c30716001c56f80c50106080c52480348017004c0008025000a011c0248595001a039403380b90096042c1bc8767004a012c3908037072e107c21d803f07160f4c0f5820b009a124c02880530016178c36886a5089e00c2024c047000a0e5c024843506f2296a024c025000a013c02480e30095012602782330091013e0098049037e2bbc2924047808e00940028003072e037452a87670ba60de421a40478086004401b8001004a00140508003008e03940e5804b045a01b41ee87dd03ca0f4c0f58203009208d420f804d09260144029800b0cf2178c368860f009e18d2029c025000a028437585e70d02185c027863c80a3001405085eb0e021a1c321861d009f03b406a82290366057c298404d804a1ba436786ff00170ce4005404994ae0012021c0030085011e012800500060394023804b045a174c0368379151100f6012884f007a212442382c90cbd009e19480048027005c002800300c602d405c820500250066012805b00c2012a009c1e504560232006cae3000900060068001070e0de400940018002005e0708004800300340098001072e0dd421a85250125004e0028003016a02e410981e4801b00140068013011e0dd405c822b0941005601281db0c5e2004091886e8027037c002400d800a037c001824708e611d41258001004a001400680150026006405980b901a20dd41bc835901260c6411981e700960f9c00b4019849200540098003048e11d41258025000a02bc11582310096024c1f3832b06ea0c6405a80d103ce005e00783f3042e09ac53f4013802a0074001824708e6092c1248025000a0e5c03c83130ea202cc05a80af0456004a00ac01d0006091c239824b0492009400283970726106c3b1876100ee01643a880b3016a07e4009c23106ea10e405583e704f2047c0358044801b092c1248005072e0e4c04f8007083601e405980b506ea08ac0494007800a01dc05980b503f2049a000c595088e0134028840f009e000c23a8001001a001c2ca8025000a) (ReplayFast.packedGroup 0 0xc00083a7076227bc0358001074e0ec40024001800201ac00340018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16167 : (runProg 6 (evenMask 217) (s16167,get4 s16167 0) p16167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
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
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h67 h69 h75 h82 h83 h85 h89 h110 h111 h116 h117
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s16167 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z6897,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73)⟩,⟨(R u96 Z1546 96),(R Z7710 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2946,Z4260⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z7138,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1822,(R Z3236 u47 47),Z4438⟩,⟨⟨(R u51 Z943 51),(R Z7436 u89 89),(R u51 Z943 51),(R u51 Z943 51)⟩,Z2136,Z3675,Z4690⟩,⟨⟨Z1255,(R (R Z7581 u83 83) u89 89),Z1255,Z1255⟩,(R u112 (R u111 Z2434 111) 112),Z4058,(R (R Z6349 u82 82) u83 83)⟩⟩,⟨⟨⟨Z262,(R Z6990 u89 89),Z262,Z262⟩,⟨(R u32 Z1578 32),(R Z7754 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z3005,Z4296⟩,⟨⟨Z618,Z7201,Z618,Z618⟩,(R (R Z1920 u69 69) u117 117),Z3339,Z4502⟩,⟨⟨Z1100,Z7472,Z1100,Z1100⟩,(R Z2210 u47 47),Z3762,Z4770⟩,⟨⟨Z1362,(R Z7614 u83 83),Z1362,Z1362⟩,(R u113 Z2556 113),Z4096,Z6549⟩⟩,⟨⟨⟨Z334,(R (R Z7082 u82 82) u83 83),Z334,Z334⟩,⟨(R u32 Z1634 32),(R Z7837 u116 116),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4344⟩,⟨⟨Z695,(R Z7239 u89 89),Z695,Z695⟩,(R (R Z1971 u104 104) u110 110),Z3465,Z4562⟩,⟨⟨Z1160,(R (R Z7511 u82 82) u85 85),Z1160,Z1160⟩,(R u48 Z2255 48),Z3881,Z5197⟩,⟨⟨(R u96 Z1446 96),(R (R Z7640 u85 85) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2754,Z4162,Z6761⟩⟩,⟨⟨⟨(R (R Z405 u80 80) u104 104),(R Z7104 u83 83),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z3157 u117 117),Z4394⟩,⟨⟨(R u111 (R u75 Z763 75) 111),(R Z7415 u83 83),(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,(R Z2026 u104 104),Z3613,Z4626⟩,⟨⟨(R u32 Z1215 32),(R Z7539 u82 82),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2341,Z4002,(R Z5973 u82 82)⟩,⟨⟨Z1508,(R Z7684 u85 85),Z1508,Z1508⟩,(R (R Z2834 u115 115) u117 117),Z4212,(R Z6825 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6945,Z160,Z160⟩,⟨(R u96 Z1556 96),(R (R Z7720 u89 89) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2965,Z4268⟩,⟨⟨(R u75 Z548 75),Z7148,(R u75 Z548 75),(R u75 Z548 75)⟩,Z1848,Z3252,Z4450⟩,⟨⟨Z999,(R Z7441 u89 89),Z999,Z999⟩,Z2146,Z3716,Z4710⟩,⟨⟨Z1309,(R (R Z7587 u83 83) u89 89),Z1309,Z1309⟩,(R u111 Z2453 111),Z4066,(R Z6365 u82 82)⟩⟩,⟨⟨⟨Z287,Z7027,Z287,Z287⟩,⟨(R u32 Z1582 32),Z7775,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z3028,Z4312⟩,⟨⟨(R u9 Z630 9),(R Z7206 u82 82),(R u9 Z630 9),(R u9 Z630 9)⟩,Z1925,Z3394,Z4518⟩,⟨⟨Z1112,Z7482,Z1112,Z1112⟩,(R u111 Z2227 111),Z3830,Z4922⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7619 u83 83) u116 116),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u51 (R u49 Z2586 49) 51),Z4118,Z6714⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7087 u82 82),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1644 96),(R (R (R Z3104 u108 108) u116 116) u128 128),Z4354⟩,⟨⟨(R Z718 u80 80),(R Z7247 u89 89),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1989,Z3495,Z4570⟩,⟨⟨Z1172,(R (R Z7515 u82 82) u89 89),Z1172,Z1172⟩,Z2312,Z3885,Z5222⟩,⟨⟨(R u96 Z1456 96),(R Z7648 u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2780,Z4182,(R (R Z6795 u82 82) u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7110 u85 85),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R Z1762 u66 66),Z3184,Z4406⟩,⟨⟨(R u111 (R u75 Z768 75) 111),(R (R Z7423 u85 85) u89 89),(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,(R u48 Z2039 48),Z3617,Z4642⟩,⟨⟨(R u32 Z1221 32),(R (R Z7546 u82 82) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2359 48),Z4014,Z6065⟩,⟨⟨(R (R Z1518 u85 85) u89 89),(R Z7696 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2864,Z4226,(R (R Z6833 u89 89) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z6951 u82 82),Z186,Z186⟩,⟨(R u96 Z1560 96),(R Z7728 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2985,Z4276⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z7163,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R (R (R Z1869 u104 104) u108 108) u116 116),(R u48 (R u32 Z3274 32) 48),Z4462⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z7446,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,Z2171,Z3735,Z4726⟩,⟨⟨Z1317,(R Z7594 u83 83),Z1317,Z1317⟩,(R u113 Z2509 113),Z4078,(R (R Z6425 u83 83) u116 116)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7069 u83 83),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1602 96),(R Z7783 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3035,Z4326⟩,⟨⟨Z654,(R Z7217 u83 83),Z654,Z654⟩,Z1934,Z3434,Z4536⟩,⟨⟨Z1141,(R (R (R Z7489 u82 82) u83 83) u85 85),Z1141,Z1141⟩,(R u111 Z2232 111),Z3861,Z4943⟩,⟨⟨(R u32 Z1419 32),(R Z7629 u83 83),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u51 (R u49 Z2591 49) 51),Z4128,(R Z6742 u116 116)⟩⟩,⟨⟨⟨Z378,(R Z7092 u82 82),Z378,Z378⟩,(R u96 Z1652 96),Z3121,Z4368⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z7280 u116 116),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,(R Z2001 u47 47),Z3524,Z4586⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R Z7522 u82 82),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,(R Z2318 u47 47),Z3978,Z5241⟩,⟨⟨Z1477,(R Z7660 u85 85),Z1477,Z1477⟩,(R Z2785 u117 117),Z4194,(R Z6802 u82 82)⟩⟩,⟨⟨⟨Z472,(R Z7115 u85 85),Z472,Z472⟩,(R u51 Z1782 51),(R Z3206 u128 128),Z4422⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7427 u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2047 48),Z3632,Z4656⟩,⟨⟨(R u96 Z1236 96),(R (R Z7553 u82 82) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2363 48),Z4026,Z6153⟩,⟨⟨(R u32 Z1522 32),(R Z7700 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2890 u104 104) u128 128),Z4238,(R Z6842 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6973 u85 85),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1574 32),Z7741,(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2994,Z4286⟩,⟨⟨(R Z590 u11 11),Z7172,(R Z590 u11 11),(R Z590 u11 11)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3328,Z4476⟩,⟨⟨Z1044,Z7459,Z1044,Z1044⟩,(R (R Z2184 u108 108) u110 110),Z3758,Z4737⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7605 u83 83),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R u113 Z2520 113),Z4088,(R Z6481 u85 85)⟩⟩,⟨⟨⟨Z308,Z7075,Z308,Z308⟩,⟨(R u96 Z1606 96),Z7813,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z3049 u115 115),Z4334⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7224 u83 83),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1956,Z3460,Z4550⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,(R u48 Z2247 48),Z3875,Z4951⟩,⟨⟨(R u32 Z1432 32),(R (R Z7636 u85 85) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2648,Z4146,(R Z6753 u89 89)⟩⟩,⟨⟨⟨(R Z400 u80 80),(R Z7099 u83 83),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3152 u117 117),Z4382⟩,⟨⟨(R Z748 u47 47),(R Z7404 u82 82),(R Z748 u47 47),(R Z748 u47 47)⟩,(R u111 Z2018 111),Z3566,Z4602⟩,⟨⟨(R u32 Z1203 32),(R (R Z7533 u82 82) u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u111 Z2334 111),Z3988,Z5398⟩,⟨⟨Z1486,(R (R Z7676 u85 85) u116 116),Z1486,Z1486⟩,Z2797,Z4202,(R Z6809 u83 83)⟩⟩,⟨⟨⟨Z498,(R Z7124 u89 89),Z498,Z498⟩,(R (R Z1817 u67 67) u115 115),(R Z3232 u47 47),Z4430⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7431 u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2084,Z3661,Z4674⟩,⟨⟨(R u96 Z1244 96),(R (R Z7568 u83 83) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 (R u111 Z2430 111) 112),Z4050,Z6193⟩,⟨⟨(R u32 Z1532 32),(R Z7704 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2924 113),Z4250,(R Z6888 u83 83)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z6899,Z141,Z141⟩,⟨(R u96 Z1547 96),(R Z7711 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2958,Z4262⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7139 u116 116),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1826,Z3248,Z4442⟩,⟨⟨Z989,(R Z7437 u89 89),Z989,Z989⟩,Z2138,Z3682,Z4702⟩,⟨⟨(R u9 Z1257 9),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 (R u111 Z2435 111) 112),Z4060,(R (R Z6353 u82 82) u85 85)⟩⟩,⟨⟨⟨Z263,(R Z6991 u89 89),Z263,Z263⟩,⟨(R u32 Z1579 32),(R Z7755 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z3006,Z4298⟩,⟨⟨Z621,(R (R Z7202 u82 82) u83 83),Z621,Z621⟩,(R (R Z1922 u69 69) u117 117),Z3375,Z4510⟩,⟨⟨Z1101,Z7473,Z1101,Z1101⟩,(R (R Z2212 u11 11) u47 47),Z3763,Z4771⟩,⟨⟨Z1375,(R Z7615 u83 83),Z1375,Z1375⟩,(R u51 (R u49 Z2577 49) 51),Z4102,Z6557⟩⟩,⟨⟨⟨Z336,(R (R Z7083 u82 82) u85 85),Z336,Z336⟩,(R u32 Z1639 32),(R (R Z3100 u116 116) u128 128),Z4346⟩,⟨⟨Z697,(R Z7240 u89 89),Z697,Z697⟩,(R (R Z1972 u104 104) u110 110),Z3467,Z4564⟩,⟨⟨Z1161,(R (R Z7512 u82 82) u89 89),Z1161,Z1161⟩,(R u48 Z2260 48),Z3882,Z5198⟩,⟨⟨(R u96 Z1450 96),(R (R Z7641 u85 85) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2771,Z4164,(R Z6782 u89 89)⟩⟩,⟨⟨⟨(R u9 (R u1 Z411 1) 9),(R (R Z7107 u85 85) u89 89),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3179,Z4398⟩,⟨⟨Z764,(R Z7416 u83 83),Z764,Z764⟩,(R u48 Z2032 48),Z3614,Z4630⟩,⟨⟨(R u32 Z1216 32),(R (R Z7540 u82 82) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R Z2346 u110 110),Z4006,(R Z5977 u83 83)⟩,⟨⟨(R (R Z1513 u85 85) u89 89),(R Z7688 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2835 u115 115) u117 117),Z4214,(R Z6829 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6948 u82 82) u89 89),Z161,Z161⟩,⟨(R u96 Z1557 96),(R (R Z7722 u89 89) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2973,Z4270⟩,⟨⟨(R u75 Z557 75),Z7154,(R u75 Z557 75),(R u75 Z557 75)⟩,(R (R (R Z1865 u104 104) u108 108) u116 116),(R u111 Z3254 111),Z4452⟩,⟨⟨Z1005,(R Z7442 u89 89),Z1005,Z1005⟩,Z2156,Z3719,Z4714⟩,⟨⟨Z1312,(R Z7590 u83 83),Z1312,Z1312⟩,(R u48 Z2464 48),Z4068,(R Z6381 u82 82)⟩⟩,⟨⟨⟨Z288,(R Z7042 u89 89),Z288,Z288⟩,⟨(R u96 Z1599 96),(R Z7776 u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z3029,Z4314⟩,⟨⟨(R u9 Z631 9),(R Z7208 u82 82),(R u9 Z631 9),(R u9 Z631 9)⟩,Z1929,Z3395,Z4522⟩,⟨⟨Z1114,Z7485,Z1114,Z1114⟩,(R u111 (R u75 Z2228 75) 111),Z3831,Z4923⟩,⟨⟨Z1413,(R Z7623 u83 83),Z1413,Z1413⟩,(R u51 (R u49 Z2588 49) 51),Z4122,(R Z6734 u82 82)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7089 u82 82) u116 116),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1645 96),Z3105,Z4358⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z7262,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,Z1990,Z3496,Z4574⟩,⟨⟨Z1184,(R (R (R Z7516 u82 82) u89 89) u116 116),Z1184,Z1184⟩,Z2313,Z3886,Z5236⟩,⟨⟨(R u96 Z1457 96),(R Z7655 u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2781 u117 117),Z4186,(R Z6796 u82 82)⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),(R Z7111 u85 85),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R Z1763 u66 66),Z3189,Z4410⟩,⟨⟨(R u111 (R u75 Z769 75) 111),(R Z7424 u85 85),(R u111 (R u75 Z769 75) 111),(R u111 (R u75 Z769 75) 111)⟩,(R u48 Z2041 48),Z3618,Z4646⟩,⟨⟨(R u96 Z1229 96),(R Z7548 u82 82),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2360 48),Z4016,(R Z6115 u82 82)⟩,⟨⟨Z1519,(R Z7697 u89 89),Z1519,Z1519⟩,Z2865,Z4230,(R Z6836 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z6955 u82 82),Z187,Z187⟩,⟨(R u96 Z1561 96),(R Z7731 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2988,Z4278⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7167,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R (R (R Z1870 u104 104) u108 108) u116 116),(R u48 (R u32 Z3280 32) 48),Z4466⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z7452,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,Z2172,Z3737,Z4730⟩,⟨⟨Z1327,(R Z7598 u83 83),Z1327,Z1327⟩,(R u113 Z2510 113),Z4080,(R Z6433 u83 83)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7070 u85 85),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1603 96),Z7792,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3044,Z4328⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z7220 u83 83),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,Z1937,Z3451,Z4538⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u111 (R u75 Z2233 75) 111),Z3866,Z4944⟩,⟨⟨(R u32 Z1424 32),(R (R Z7633 u85 85) u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2645,Z4130,Z6744⟩⟩,⟨⟨⟨Z379,(R (R Z7096 u83 83) u89 89),Z379,Z379⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3134,Z4370⟩,⟨⟨Z724,(R (R Z7399 u82 82) u85 85),Z724,Z724⟩,(R Z2002 u47 47),Z3525,Z4588⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z7524 u82 82),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,(R Z2319 u47 47),Z3982,Z5326⟩,⟨⟨Z1483,(R Z7663 u85 85),Z1483,Z1483⟩,Z2787,Z4196,(R Z6803 u82 82)⟩⟩,⟨⟨⟨Z475,(R Z7117 u85 85),Z475,Z475⟩,(R Z1812 u115 115),(R (R Z3207 u110 110) u128 128),Z4424⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7428 u85 85) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2048 48),Z3635,Z4662⟩,⟨⟨(R u96 Z1238 96),(R (R Z7556 u82 82) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2364 48),Z4030,Z6159⟩,⟨⟨(R u32 Z1523 32),(R Z7701 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z4242,(R Z6870 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6978 u85 85),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1575 32),Z7747,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2996,Z4288⟩,⟨⟨Z591,(R Z7190 u85 85),Z591,Z591⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3333,Z4482⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7460,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,(R (R Z2185 u108 108) u110 110),Z3759,Z4740⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7608 u83 83),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R (R (R u113 Z2521 113) u115 115) u117 117),Z4090,Z6533⟩⟩,⟨⟨⟨Z309,Z7078,Z309,Z309⟩,⟨(R u96 Z1607 96),Z7817,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z3051 u115 115),Z4336⟩,⟨⟨Z671,(R (R Z7227 u85 85) u89 89),Z671,Z671⟩,Z1957,Z3462,Z4554⟩,⟨⟨Z1148,(R (R Z7503 u82 82) u85 85),Z1148,Z1148⟩,(R u48 Z2248 48),Z3876,Z5014⟩,⟨⟨(R u96 Z1440 96),(R (R (R Z7637 u85 85) u89 89) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2734,Z4150,Z6754⟩⟩,⟨⟨⟨(R (R Z401 u80 80) u104 104),(R Z7100 u83 83),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u113 (R u65 Z1705 65) 113),(R Z3153 u117 117),Z4384⟩,⟨⟨(R (R Z749 u11 11) u47 47),(R Z7410 u82 82),(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,(R u111 Z2020 111),Z3589,Z4604⟩,⟨⟨(R u32 Z1206 32),(R Z7534 u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u111 Z2335 111),Z3990,Z5511⟩,⟨⟨Z1489,(R (R Z7677 u85 85) u116 116),Z1489,Z1489⟩,Z2807,Z4204,(R Z6814 u83 83)⟩⟩,⟨⟨⟨Z501,(R Z7125 u89 89),Z501,Z501⟩,Z1818,Z3233,Z4432⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7433 u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R Z2133 u73 73),Z3668,Z4678⟩,⟨⟨(R u96 Z1245 96),(R (R Z7571 u83 83) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u111 Z2431 111) 112),Z4052,Z6205⟩,⟨⟨(R u32 Z1533 32),(R Z7705 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2927 113),Z4254,(R Z6889 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z6934 u85 85),Z158,Z158⟩,⟨(R u96 Z1548 96),(R Z7717 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2959,Z4264⟩,⟨⟨(R u75 Z544 75),Z7143,(R u75 Z544 75),(R u75 Z544 75)⟩,Z1828,(R u111 Z3249 111),Z4444⟩,⟨⟨Z992,(R (R Z7438 u89 89) u116 116),Z992,Z992⟩,Z2144,Z3684,Z4706⟩,⟨⟨(R u9 Z1260 9),(R (R Z7584 u83 83) u89 89),(R u9 Z1260 9),(R u9 Z1260 9)⟩,(R u112 (R u111 Z2436 111) 112),Z4062,(R (R Z6357 u82 82) u89 89)⟩⟩,⟨⟨⟨Z267,Z7004,Z267,Z267⟩,⟨(R u32 Z1580 32),(R Z7758 u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z3009,Z4302⟩,⟨⟨Z622,(R (R Z7204 u82 82) u89 89),Z622,Z622⟩,(R (R Z1923 u69 69) u117 117),Z3380,Z4514⟩,⟨⟨Z1102,(R Z7475 u116 116),Z1102,Z1102⟩,(R (R Z2214 u11 11) u47 47),Z3764,Z4773⟩,⟨⟨(R u75 Z1396 75),(R Z7616 u83 83),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u51 (R u49 Z2578 49) 51),Z4104,Z6609⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7084 u82 82) u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u32 Z1642 32),(R (R Z3101 u108 108) u128 128),Z4350⟩,⟨⟨Z702,(R Z7241 u89 89),Z702,Z702⟩,(R (R Z1974 u104 104) u110 110),Z3488,Z4566⟩,⟨⟨Z1164,(R (R Z7513 u82 82) u89 89),Z1164,Z1164⟩,(R u48 Z2261 48),Z3883,Z5200⟩,⟨⟨(R u96 Z1451 96),(R (R Z7642 u85 85) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2774,Z4166,(R (R Z6793 u82 82) u83 83)⟩⟩,⟨⟨⟨(R u9 (R u1 Z414 1) 9),(R Z7108 u85 85),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1749,Z3181,Z4402⟩,⟨⟨(R u111 Z765 111),(R Z7419 u83 83),(R u111 Z765 111),(R u111 Z765 111)⟩,(R u48 Z2035 48),Z3615,Z4634⟩,⟨⟨(R u32 Z1218 32),(R Z7542 u82 82),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2349 48),Z4010,(R Z6005 u116 116)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7689 u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R Z2836 u115 115) u117 117),Z4218,(R Z6830 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6949 u82 82),Z184,Z184⟩,⟨(R u96 Z1558 96),(R Z7725 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2983,Z4272⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z7157,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R (R Z1866 u104 104) u108 108),Z3255,Z4454⟩,⟨⟨Z1010,(R Z7443 u89 89),Z1010,Z1010⟩,Z2162,Z3721,Z4718⟩,⟨⟨Z1315,(R (R Z7591 u83 83) u116 116),Z1315,Z1315⟩,(R u48 Z2469 48),Z4070,(R Z6389 u82 82)⟩⟩,⟨⟨⟨Z289,Z7049,Z289,Z289⟩,⟨(R u96 Z1600 96),Z7780,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z3031,Z4318⟩,⟨⟨Z634,(R (R Z7209 u82 82) u116 116),Z634,Z634⟩,Z1930,Z3397,Z4530⟩,⟨⟨Z1121,Z7487,Z1121,Z1121⟩,(R u75 Z2230 75),Z3854,Z4926⟩,⟨⟨(R u32 Z1414 32),(R Z7627 u83 83),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u51 (R u49 Z2589 49) 51),Z4124,(R Z6735 u83 83)⟩⟩,⟨⟨⟨Z374,(R Z7090 u82 82),Z374,Z374⟩,(R u96 Z1648 96),Z3108,Z4362⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z7275,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,Z1993,Z3510,Z4578⟩,⟨⟨Z1194,(R (R Z7517 u82 82) u89 89),Z1194,Z1194⟩,Z2314,Z3974,Z5237⟩,⟨⟨(R u96 Z1458 96),(R Z7656 u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R Z2782 u117 117),Z4190,(R Z6797 u82 82)⟩⟩,⟨⟨⟨Z459,(R Z7113 u85 85),Z459,Z459⟩,Z1765,Z3191,Z4414⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7425 u85 85),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2044 48),Z3619,Z4650⟩,⟨⟨(R u96 Z1232 96),(R Z7549 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2361 48),Z4018,(R Z6123 u85 85)⟩,⟨⟨(R u32 Z1520 32),(R Z7698 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2870,Z4234,(R Z6838 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6967 u83 83),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1572,(R Z7732 u89 89),Z1572,Z1572⟩,Z2991,Z4280⟩,⟨⟨Z565,Z7169,Z565,Z565⟩,Z1871,(R u48 (R u32 Z3283 32) 48),Z4468⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z7453,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,Z2182,Z3741,Z4734⟩,⟨⟨Z1329,(R (R Z7599 u83 83) u116 116),Z1329,Z1329⟩,(R u113 Z2518 113),Z4082,(R (R Z6449 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z7073,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1604 96),Z7796,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R Z3046 u115 115),Z4330⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7221 u83 83) u116 116),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,Z1948,Z3452,Z4542⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7491 u82 82) u83 83),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u111 (R u75 Z2234 75) 111),Z3873,Z4945⟩,⟨⟨(R u32 Z1425 32),(R (R Z7634 u85 85) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2646,Z4134,(R Z6750 u82 82)⟩⟩,⟨⟨⟨Z380,(R Z7097 u83 83),Z380,Z380⟩,(R u113 (R u65 Z1695 65) 113),Z3135,Z4374⟩,⟨⟨(R (R Z746 u11 11) u47 47),(R (R Z7400 u82 82) u89 89),(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,(R u111 Z2014 111),Z3528,Z4596⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R Z7525 u82 82) u116 116),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,(R u111 Z2332 111),Z3984,Z5383⟩,⟨⟨Z1484,(R Z7666 u85 85),Z1484,Z1484⟩,Z2795,Z4198,(R (R Z6807 u83 83) u89 89)⟩⟩,⟨⟨⟨Z478,(R Z7119 u89 89),Z478,Z478⟩,(R (R Z1814 u67 67) u115 115),(R (R Z3208 u110 110) u128 128),Z4426⟩,⟨⟨Z894,(R Z7429 u85 85),Z894,Z894⟩,(R u48 Z2050 48),Z3639,Z4666⟩,⟨⟨(R u96 Z1241 96),(R Z7563 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 (R u111 Z2428 111) 112),Z4042,(R Z6177 u82 82)⟩,⟨⟨(R u32 Z1530 32),(R Z7702 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z4246,(R Z6871 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z247,(R Z6981 u85 85),Z247,Z247⟩,⟨(R u32 Z1576 32),(R Z7748 u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2997,Z4290⟩,⟨⟨(R u75 Z593 75),(R Z7191 u89 89),(R u75 Z593 75),(R u75 Z593 75)⟩,Z1899,Z3335,Z4490⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z7466,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,(R (R Z2188 u108 108) u110 110),Z3760,Z4768⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R Z7611 u83 83),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u113 Z2553 113),Z4092,Z6535⟩⟩,⟨⟨⟨Z310,Z7080,Z310,Z310⟩,⟨(R u32 Z1630 32),Z7828,(R u32 Z1630 32),(R u32 Z1630 32)⟩,Z3075,Z4338⟩,⟨⟨Z676,(R Z7234 u85 85),Z676,Z676⟩,Z1960,Z3463,Z4556⟩,⟨⟨Z1149,(R (R (R Z7506 u82 82) u85 85) u116 116),Z1149,Z1149⟩,(R u48 Z2253 48),Z3878,Z5150⟩,⟨⟨(R u96 Z1444 96),(R (R Z7638 u85 85) u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2749,Z4154,Z6755⟩⟩,⟨⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z7101 u83 83) u116 116),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1712,(R Z3155 u117 117),Z4386⟩,⟨⟨(R u75 Z761 75),(R (R Z7411 u83 83) u85 85),(R u75 Z761 75),(R u75 Z761 75)⟩,(R u111 Z2021 111),Z3591,Z4614⟩,⟨⟨(R u32 Z1209 32),(R Z7535 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u111 Z2336 111),Z3994,Z5609⟩,⟨⟨Z1490,(R Z7678 u85 85),Z1490,Z1490⟩,Z2822,Z4206,(R Z6815 u83 83)⟩⟩,⟨⟨⟨Z504,(R Z7127 u89 89),Z504,Z504⟩,Z1820,(R Z3234 u47 47),Z4434⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z7434 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R Z2134 u73 73),Z3670,Z4682⟩,⟨⟨(R u96 Z1247 96),(R (R Z7579 u83 83) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u111 Z2432 111) 112),Z4054,Z6221⟩,⟨⟨(R u32 Z1534 32),(R Z7708 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2930 113),Z4256,(R Z6890 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,(R Z6935 u89 89),Z159,Z159⟩,⟨(R u96 Z1549 96),(R (R Z7719 u89 89) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2962,Z4266⟩,⟨⟨(R u75 Z545 75),Z7145,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1834,(R u111 Z3251 111),Z4446⟩,⟨⟨Z993,(R Z7439 u89 89),Z993,Z993⟩,Z2145,Z3708,Z4708⟩,⟨⟨Z1307,(R (R Z7586 u83 83) u89 89),Z1307,Z1307⟩,(R u112 (R u111 Z2437 111) 112),Z4064,(R (R Z6359 u82 82) u89 89)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7022 u116 116),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1581 32),Z7769,(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z3018,Z4310⟩,⟨⟨(R u9 Z624 9),(R Z7205 u82 82),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1924,Z3392,Z4516⟩,⟨⟨Z1105,(R Z7478 u116 116),Z1105,Z1105⟩,(R u111 Z2226 111),Z3829,Z4911⟩,⟨⟨(R u75 Z1405 75),(R Z7617 u83 83),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u51 (R u49 Z2579 49) 51),Z4116,Z6641⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7086 u82 82),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1643 96),(R (R (R Z3103 u108 108) u116 116) u128 128),Z4352⟩,⟨⟨Z705,(R (R Z7242 u89 89) u116 116),Z705,Z705⟩,(R (R Z1976 u104 104) u110 110),Z3491,Z4568⟩,⟨⟨Z1167,(R (R Z7514 u82 82) u89 89),Z1167,Z1167⟩,Z2295,Z3884,Z5202⟩,⟨⟨(R u96 Z1452 96),(R (R Z7646 u85 85) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2775,Z4170,(R (R Z6794 u82 82) u85 85)⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),(R Z7109 u85 85),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R Z1761 u66 66),Z3182,Z4404⟩,⟨⟨(R u111 Z766 111),(R Z7422 u83 83),(R u111 Z766 111),(R u111 Z766 111)⟩,(R u48 Z2038 48),Z3616,Z4638⟩,⟨⟨(R u32 Z1219 32),(R Z7545 u82 82),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2350 48),Z4012,(R Z6045 u82 82)⟩,⟨⟨(R (R Z1517 u85 85) u89 89),(R (R Z7691 u89 89) u116 116),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2839 u115 115) u117 117),Z4222,(R Z6831 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z6950 u82 82),Z185,Z185⟩,⟨(R u96 Z1559 96),(R Z7726 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2984,Z4274⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z7159 u116 116),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R (R Z1867 u104 104) u116 116),(R u111 Z3256 111),Z4458⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z7445,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2170,Z3722,Z4722⟩,⟨⟨Z1316,(R Z7593 u83 83),Z1316,Z1316⟩,(R u48 (R Z2471 u47 47) 48),Z4076,(R Z6397 u82 82)⟩⟩,⟨⟨⟨Z293,Z7050,Z293,Z293⟩,⟨(R u96 Z1601 96),Z7781,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3032,Z4322⟩,⟨⟨Z647,(R Z7212 u82 82),Z647,Z647⟩,Z1931,Z3433,Z4534⟩,⟨⟨Z1137,Z7488,Z1137,Z1137⟩,(R u75 Z2231 75),Z3860,Z4937⟩,⟨⟨(R u32 Z1418 32),(R Z7628 u83 83),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u51 (R u49 Z2590 49) 51),Z4126,(R Z6736 u85 85)⟩⟩,⟨⟨⟨Z377,(R Z7091 u82 82),Z377,Z377⟩,(R u96 Z1649 96),Z3109,Z4366⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z7276,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1996,Z3517,Z4582⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z7521 u82 82) u89 89),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,Z2315,Z3976,Z5239⟩,⟨⟨Z1466,(R Z7659 u85 85),Z1466,Z1466⟩,(R Z2783 u117 117),Z4192,(R (R Z6800 u82 82) u116 116)⟩⟩,⟨⟨⟨Z471,(R Z7114 u85 85),Z471,Z471⟩,Z1770,Z3202,Z4418⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7426 u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2045 48),Z3620,Z4654⟩,⟨⟨(R u96 Z1235 96),(R Z7551 u82 82),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2362 48),Z4024,(R Z6127 u89 89)⟩,⟨⟨(R u32 Z1521 32),(R (R Z7699 u89 89) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),Z4236,Z6841⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z6971 u85 85) u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1573 32),Z7736,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2993,Z4282⟩,⟨⟨(R Z588 u11 11),Z7170,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1873,(R u48 (R u32 Z3284 32) 48),Z4470⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z7454,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,(R (R Z2183 u108 108) u110 110),Z3756,Z4736⟩,⟨⟨Z1333,(R Z7601 u83 83),Z1333,Z1333⟩,(R u113 Z2519 113),Z4084,(R Z6465 u85 85)⟩⟩,⟨⟨⟨Z300,Z7074,Z300,Z300⟩,⟨(R u96 Z1605 96),Z7801,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R Z3047 u115 115),Z4332⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z7223 u83 83),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1950,Z3456,Z4546⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z7497 u82 82) u83 83),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u48 Z2243 48),Z3874,Z4946⟩,⟨⟨(R u32 Z1426 32),(R (R Z7635 u85 85) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2647,Z4138,(R Z6751 u83 83)⟩⟩,⟨⟨⟨Z391,(R Z7098 u83 83),Z391,Z391⟩,(R u113 (R u65 Z1701 65) 113),Z3141,Z4378⟩,⟨⟨(R (R Z747 u11 11) u47 47),(R Z7403 u82 82),(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,(R u111 Z2017 111),Z3540,Z4598⟩,⟨⟨Z1201,(R Z7528 u82 82),Z1201,Z1201⟩,(R u111 Z2333 111),Z3986,Z5385⟩,⟨⟨Z1485,(R Z7672 u85 85),Z1485,Z1485⟩,Z2796,Z4200,(R Z6808 u83 83)⟩⟩,⟨⟨⟨Z497,(R Z7120 u89 89),Z497,Z497⟩,(R (R Z1815 u67 67) u115 115),(R (R Z3210 u110 110) u128 128),Z4428⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7430 u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2083,Z3641,Z4670⟩,⟨⟨(R u96 Z1242 96),(R (R (R Z7567 u83 83) u85 85) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 (R u111 Z2429 111) 112),Z4046,(R Z6185 u85 85)⟩,⟨⟨(R u32 Z1531 32),(R Z7703 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2921 113),Z4248,(R Z6887 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6987 u89 89),Z261,Z261⟩,⟨(R u32 Z1577 32),Z7753,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2999,Z4294⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z7199,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R Z1919 u69 69),Z3337,Z4496⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7467,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2203,Z3761,Z4769⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z7612 u83 83) u116 116),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u113 Z2554 113),Z4094,Z6541⟩⟩,⟨⟨⟨Z320,Z7081,Z320,Z320⟩,⟨(R u32 Z1631 32),Z7832,(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z3082,Z4342⟩,⟨⟨Z694,(R Z7237 u85 85),Z694,Z694⟩,Z1969,Z3464,Z4558⟩,⟨⟨Z1159,(R (R Z7508 u82 82) u85 85),Z1159,Z1159⟩,(R u48 Z2254 48),Z3880,Z5194⟩,⟨⟨(R u96 Z1445 96),(R (R Z7639 u85 85) u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2750,Z4158,(R Z6758 u116 116)⟩⟩,⟨⟨⟨(R (R Z404 u80 80) u104 104),(R Z7103 u83 83),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1723,(R Z3156 u117 117),Z4390⟩,⟨⟨(R u75 Z762 75),(R (R Z7412 u83 83) u89 89),(R u75 Z762 75),(R u75 Z762 75)⟩,(R u111 Z2023 111),Z3595,Z4618⟩,⟨⟨(R u32 Z1212 32),(R Z7536 u82 82),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u111 Z2337 111),Z3998,Z5611⟩,⟨⟨Z1502,(R Z7681 u85 85),Z1502,Z1502⟩,Z2823,Z4210,(R (R Z6818 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z7133,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,Z1821,(R Z3235 u47 47),Z4436⟩,⟨⟨Z941,(R Z7435 u89 89),Z941,Z941⟩,(R Z2135 u73 73),Z3672,Z4686⟩,⟨⟨Z1250,(R (R Z7580 u83 83) u89 89),Z1250,Z1250⟩,(R u112 (R u111 Z2433 111) 112),Z4056,(R Z6293 u82 82)⟩,⟨⟨(R u32 Z1535 32),(R Z7709 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2933 113),Z4258,Z6896⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16167 ok16167)
