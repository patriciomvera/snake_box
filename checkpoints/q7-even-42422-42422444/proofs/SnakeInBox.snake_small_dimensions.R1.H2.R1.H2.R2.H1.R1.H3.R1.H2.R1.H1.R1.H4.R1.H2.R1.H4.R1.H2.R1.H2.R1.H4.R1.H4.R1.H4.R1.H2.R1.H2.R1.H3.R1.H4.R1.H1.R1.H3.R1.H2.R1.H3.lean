import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s38748 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3309861) (lf 9224416963235979001894) (lf 1138821)) (node (lf 8560118009301034123400) (lf 8855419025868775440412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 120410416455883) (lf 8855392030659290234956) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892519) (lf 7453178234893030866952) (lf 1892519) (lf 1892519))) (node (node (lf 7527046280383705464964) (lf 3408225) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550856885) (lf 7600842277067709333544) (lf 12550856885) (lf 12550856885)) (node (lf 14027448521) (lf 909815644542287880) (lf 14027448521) (lf 14027448521)) (node (lf 7584211049) (lf 7231862344203410636812) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905055) (lf 5829855753602429288464) (lf 14429905055) (lf 14429905055)) (node (lf 11585104751533025091610) (lf 9298077842039919706156) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901719) (lf 945844442769276954) (lf 8120901719) (lf 8120901719)) (node (lf 1117028512710705334) (lf 7453367389375915655182) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1318945) (lf 8043483061248158040088) (lf 1318945) (lf 1318945)) (node (lf 1515697) (lf 8855355988668131672116) (lf 1515697) (lf 1515697)) (node (lf 14832738461) (lf 1157540566109143108) (lf 14832738461) (lf 14832738461)) (node (lf 140204578824383) (lf 9003056027753991962650) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 9076743947946906239044) (lf 40134926082057)) (node (lf 97318390243469) (lf 8855211861385427648542) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 9150666037728258162766) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835670185) (lf 7748380183268449107976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 113811198713999) (lf 3342697) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443220149) (lf 8043681228427855724584) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 1157515273583230988) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 7453367388276404027404) (lf 2007157) (lf 2007157))) (node (node (lf 50029859676187) (lf 6346391609265000529936) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107381) (lf 9150666019036560490540) (lf 12685107381) (lf 12685107381)) (node (lf 16711884953) (lf 747687706754334756) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 9076743918260092289038) (lf 2056315) (lf 2056315))) (node (node (lf 99517413531813) (lf 9371765728147973521432) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 9298086854736732602422) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070879) (lf 1107996569813041226) (lf 14967070879) (lf 14967070879)) (node (lf 3187075) (lf 9224119724561060380708) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900812294652502148) (lf 3522881) (lf 9003056054142271029322) (lf 900812294652502148)) (node (lf 61026049777679) (lf 7527109338470707314718) (lf 61026049777679) (lf 61026049777679)) (node (lf 8117504253868195217548) (lf 9372081014206750490710) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 200119438671916) (lf 9002920909869565952008) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564855) (lf 9298239969427482083368) (lf 1564855) (lf 1564855)) (node (lf 134705007206611) (lf 738678859104550926) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 9003056020057410568204) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073868939) (lf 7379472327789397770256) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228243487) (lf 7600959373956556062766) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439131) (lf 1071946882073083940) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067163867) (lf 8560027925209495666714) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 161631833538599) (lf 9371657643955939688476) (lf 161631833538599) (lf 161631833538599)) (node (lf 126458200178888) (lf 8855392020763685584954) (lf 126458200178888) (lf 126458200178888)) (node (lf 1827025) (lf 1157559260625666158) (lf 1827025) (lf 1827025)) (node (lf 3293453) (lf 9002956954059747770404) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1207006484530069517) (lf 3359055) (lf 9224480037820018114642) (lf 1207006484530069517)) (node (lf 7583703087) (lf 9150566932148176764958) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 141304022384673) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735759) (lf 7748272099076415275020) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147990681) (lf 3219847) (lf 12147990681) (lf 12147990681)) (node (lf 12416639157) (lf 7379535393577343860780) (lf 12416639157) (lf 12416639157)) (node (lf 1540282755513507922) (lf 1107963582316724238) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 69827109511223) (lf 7231862345302922264590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12684861581) (lf 7527172381168909221904) (lf 12684861581) (lf 12684861581)) (node (lf 516129) (lf 9150539919346505515054) (lf 516129) (lf 516129)) (node (lf 6241869909) (lf 1157540564095877158) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 8781532969282489057306) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89464347826477860678582280) (lf 8855220867485170778140) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13490495625) (lf 8855365006862502707272) (lf 13490495625) (lf 13490495625)) (node (lf 16443580645) (lf 9076428662987640897544) (lf 16443580645) (lf 16443580645)) (node (lf 3473689) (lf 9076680881059448520742) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 11074084997) (lf 3227943) (lf 9076897053841562697766) (lf 11074084997)) (node (lf 163831125229612) (lf 9150666010240467468316) (lf 163831125229612) (lf 163831125229612)) (node (lf 120410282221707) (lf 8855419052257054507084) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129453998121) (lf 9002704737087451774984) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 1523894) (lf 9297942731852075089960) (lf 1523894) (lf 1523894)) (node (lf 16174948557) (lf 945830697196208136) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 8781388846397831544844) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14362787992) (lf 7526956208386795044880) (lf 14362787992) (lf 14362787992)) (node (lf 16845856923) (lf 8855364991469339918380) (lf 16845856923) (lf 16845856923)) (node (lf 8120901705) (lf 1157552657918656538) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393817) (lf 9002893891570336563214) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 270353) (lf 6346391613663047041048) (lf 270353) (lf 270353)) (node (lf 2105521) (lf 9298140896832749518900) (lf 2105521) (lf 2105521)) (node (lf 6376087631) (lf 1157555959272161348) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099733975230) (lf 9076870025646728658970) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 84122371432581) (lf 3522869) (lf 9076843027138708570180) (lf 84122371432581)) (node (lf 96768634421388) (lf 6641611579735509680158) (lf 96768634421388) (lf 96768634421388)) (node (lf 5167996941) (lf 9372062995410194464846) (lf 5167996941) (lf 5167996941)) (node (lf 9150634525732254580904) (lf 9076545756577952743432) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 113811198828687) (lf 3309933) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 9150503887250951602216) (lf 12416622757) (lf 12416622757)) (node (lf 14631485651) (lf 1157532865769537548) (lf 14631485651) (lf 14631485651)) (node (lf 68727329415253) (lf 9002893890470824935436) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959676955) (lf 7526983229984559317008) (lf 3959676955) (lf 3959676955)) (node (lf 12685058221) (lf 9372062976718496792620) (lf 12685058221) (lf 12685058221)) (node (lf 51133398212635) (lf 882795695575695396) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732068443) (lf 9076842997451894620174) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 99517413499013) (lf 9372080980121890029592) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377247941) (lf 9372062982216054931510) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587343) (lf 1071972167417741345) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 8781532974780047196196) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3227973) (lf 9224444004624952574026) (lf 13624254603)) (node (lf 131404458746023) (lf 9150422816960100646942) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028331806795) (lf 9298276025712291807322) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574799) (lf 9002956938666584981512) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 3342709) (lf 97316511015053) (lf 97316511015053)) (node (lf 2023607) (lf 9372080988917983051816) (lf 2023607) (lf 2023607)) (node (lf 16443416787) (lf 882794047180668942) (lf 16443416787) (lf 16443416787)) (node (lf 139104664461493) (lf 9224479999337111142412) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981886983818403978) (lf 8043555114444149587984) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819325103) (lf 9371846805035894243374) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066907) (lf 1098968477689872420) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 9224110711864247484442) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 126456052383911) (lf 6420241642551826022428) (lf 126456052383911) (lf 126456052383911)) (node (lf 15436792014) (lf 9298140900131284402234) (lf 15436792014) (lf 15436792014)) (node (lf 2105565) (lf 1157562559563251828) (lf 2105565) (lf 2105565)) (node (lf 3293455) (lf 9003056033251550101540) (lf 3293455) (lf 3293455)))) (node (node (node (lf 112709673787531) (lf 3227987) (lf 9224471046013926146158) (lf 112709673787531)) (node (lf 7583703081) (lf 9298239963929923944478) (lf 7583703081) (lf 7583703081)) (node (lf 16040714383) (lf 1157502079175065608) (lf 16040714383) (lf 16040714383)) (node (lf 140203773485231) (lf 9224011624975863758860) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990661) (lf 3375485) (lf 12147990661) (lf 12147990661)) (node (lf 12416622761) (lf 9297996777246626889772) (lf 12416622761) (lf 12416622761)) (node (lf 16577667287) (lf 738678859909857306) (lf 16577667287) (lf 16577667287)) (node (lf 69826975031351) (lf 8781388847497343172622) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915343) (lf 8855364976076177129488) (lf 52228882915343) (lf 52228882915343)) (node (lf 466977) (lf 9371909855430677545006) (lf 466977) (lf 466977)) (node (lf 8389369941) (lf 1071947981584711718) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 7748542322750639390746) (lf 2089087) (lf 2089087))) (node (node (lf 92919941079177) (lf 8043618171436002656284) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270217) (lf 9150566955237920948296) (lf 14564270217) (lf 14564270217)) (node (lf 16443547813) (lf 6124958618387998687240) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 8781559997477323096102) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 13221601413) (lf 3457321) (lf 8560199085085080240196) (lf 13221601413)) (node (lf 1417261) (lf 6346436652957855711262) (lf 1417261) (lf 1417261)) (node (lf 129207314768011) (lf 9298239989218691383372) (lf 129207314768011) (lf 129207314768011)) (node (lf 1621357445551554600) (lf 7231862342004387381256) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863667727) (lf 3228003) (lf 43433863667727) (lf 43433863667727)) (node (lf 1387141674337476644) (lf 9150404808059149271080) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 16174948497) (lf 1157560353292206088) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731607728) (lf 7231871351402665394188) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10330573028833030774792) (lf 5829873768000938803216) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124077) (lf 9150539918246993887276) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 1157559254988521498) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 8560199055398266290190) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 8043492068447412797464) (lf 1319057) (lf 1319057)) (node (lf 46734412161093) (lf 9372080995515052818484) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 1157562556342026308) (lf 8523604055) (lf 8523604055)) (node (lf 1056895) (lf 9224480007033692536858) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187370117) (lf 3440955) (lf 9224471022924181962820) (lf 110511187370117)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 9298239993616737894484) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 8560172030501967134728) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354318991) (lf 3244399) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65425170161703) (lf 9150539916047970631720) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 1157552656979132428) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867061) (lf 8560199054298754662412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421711769739) (lf 8855148803294062952464) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091037) (lf 8855256906177794457646) (lf 16980091037) (lf 16980091037)) (node (lf 67626072694859) (lf 945846087204503585) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243696187) (lf 9224443971639603740686) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 1026919682362613892) (lf 6862900449926877265948) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 954875284611965060) (lf 9371846811632964010042) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 778273) (lf 1157559258746617938) (lf 778273) (lf 778273)) (node (lf 3514795) (lf 7748542328248197529636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 909811796654784651) (lf 3490121) (lf 9003056058540317540434) (lf 909811796654784651)) (node (lf 1071953480082833550) (lf 8855355976573503766558) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14027448523) (lf 9372063014101892137072) (lf 14027448523) (lf 14027448523)) (node (lf 1648386740367253582) (lf 9003083039456151584776) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 97316510998665) (lf 3375481) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655833) (lf 8043564137036567134252) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 1157536164438687758) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982748852) (lf 7453178238191565750286) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10478020867438799962124) (lf 6862972500923845558288) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 12819292319) (lf 9298077843139431333934) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855771) (lf 1157562554194542628) (lf 138003407855771) (lf 138003407855771)) (node (lf 1144052860663316666) (lf 8560036932408750424090) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 57727112241189) (lf 8043555121041219354652) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745161) (lf 9372026955618059157562) (lf 57730333745161) (lf 57730333745161)) (node (lf 2105553) (lf 6051162634893771505672) (lf 2105553) (lf 2105553)) (node (lf 3457297) (lf 9076897052742051069988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 86321394720901) (lf 3490133) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702673) (lf 6420241649148895789096) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 1157503178686709768) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 7453178237092054122508) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 98966516727940) (lf 3506557) (lf 98966516727940) (lf 98966516727940)) (node (lf 16711622809) (lf 8855337969871575646252) (lf 16711622809) (lf 16711622809)) (node (lf 16577650899) (lf 1157516374034399258) (lf 16577650899) (lf 16577650899)) (node (lf 13798732086116386258998) (lf 7231871352502177021966) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 86441664369572614550798350) (lf 5829873772398985314328) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564857) (lf 9150666020136072118318) (lf 1564857) (lf 1564857)) (node (lf 14832853205) (lf 1157559255793827878) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227999) (lf 9076707896060143026202) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 97318121808009) (lf 9371783744745506291740) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 9298239987019668127816) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 8559928836122088685576) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 8560235097389424853030) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1122313) (lf 3195179) (lf 9224281871739832057924) (lf 1122313)) (node (lf 499757) (lf 6862963501421172195358) (lf 499757) (lf 499757)) (node (lf 1053962173263995018) (lf 9372081008709192351820) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 128108474212521) (lf 9002749773083725561864) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365067) (lf 3178857) (lf 87420906365067) (lf 87420906365067)) (node (lf 1515701) (lf 8855274917277769089064) (lf 1515701) (lf 1515701)) (node (lf 7718215763) (lf 725164211797442572) (lf 7718215763) (lf 7718215763)) (node (lf 7852679251) (lf 8781397853597086302220) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416393353) (lf 7379400270195359711248) (lf 12416393353) (lf 12416393353)) (node (lf 8389107765) (lf 8855419034664868462636) (lf 8389107765) (lf 8389107765)) (node (lf 16711885013) (lf 1125988427864424474) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 9224281842053018107918) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1315079681447624741) (lf 6862963498122637312024) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 9371846809433940754486) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523603999) (lf 1157552661139882058) (lf 8523603999) (lf 8523603999)) (node (lf 2105599) (lf 8560036937906308562980) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 9002956974950468698186) (lf 110512261243017)) (node (lf 3154436111) (lf 8043591150937750011934) (lf 3154436111) (lf 3154436111)) (node (lf 121509793849485) (lf 9150666042126304673878) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533741) (lf 9224254817156718952456) (lf 8389533741) (lf 8389533741))) (node (node (lf 26939175854093) (lf 3375473) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515703) (lf 9150566937645734903848) (lf 1515703) (lf 1515703)) (node (lf 119311307530437) (lf 1157560353560641548) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936103172250681396) (lf 9002956940865608237068) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 120409073885339) (lf 6420223621556246741008) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341883) (lf 8043618181331607306286) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 1044925280483049505) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13946297033705831219258) (lf 6125057707475405668378) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 1324087980348211239) (lf 8043492070646436053020) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14430101705) (lf 8043708259921224646714) (lf 14430101705) (lf 14430101705)) (node (lf 729121) (lf 1157559260223012968) (lf 729121) (lf 729121)) (node (lf 3293449) (lf 9076707901557701165092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 9076870056433054236754) (lf 42334217707533)) (node (lf 1450033) (lf 8855364983772758523934) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 141300398063649) (lf 14966972619) (lf 14966972619)) (node (lf 1648386740299874350) (lf 6051171644292049518604) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252833928) (lf 3473785) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 9371729710346070769708) (lf 8120639541) (lf 8120639541)) (node (lf 9003002018649834406084) (lf 1157555955648282638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 9002704740385986658318) (lf 2023543) (lf 2023543))) (node (node (lf 10537361549) (lf 8855220860888101011472) (lf 10537361549) (lf 10537361549)) (node (lf 17114325151) (lf 9150512897748741242926) (lf 17114325151) (lf 17114325151)) (node (lf 9224371956933029675162) (lf 909818389160312865) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615733) (lf 9224119719063502241818) (lf 8389615733) (lf 8389615733))) (node (node (lf 57727649128485) (lf 6715398554930970476572) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 8855355999663247949896) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892581) (lf 7748263089678137262088) (lf 1892581) (lf 1892581)) (node (lf 3391763) (lf 7748515307749944885286) (lf 3391763) (lf 3391763)))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 8043555127638289121320) (lf 16174686381) (lf 16174686381)) (node (lf 7583965257) (lf 747686057956655112) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762365821102) (lf 9002704739286475030540) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 116560313417860) (lf 3441023) (lf 116560313417860) (lf 116560313417860)) (node (lf 67624059232283) (lf 7896125292435443646508) (lf 67624059232283) (lf 67624059232283)) (node (lf 1827031) (lf 1157532866709061658) (lf 1827031) (lf 1827031)) (node (lf 140204310192311) (lf 8781397854696597929998) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 122606218076303) (lf 6641530511643681980440) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548473) (lf 9372062977818008420398) (lf 1548473) (lf 1548473)) (node (lf 14832804045) (lf 1157562554328760358) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186097745982) (lf 9002956948562189631514) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6789194545579406164104) (lf 9371864809538799108124) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 9372081006510169096264) (lf 181424653697099) (lf 181424653697099)) (node (lf 1958119) (lf 9224011622776840503304) (lf 1958119) (lf 1958119)) (node (lf 3178789) (lf 9224317884044176670758) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 1130628) (lf 3326245) (lf 9003083055948826001446) (lf 1130628)) (node (lf 8560118009301034107016) (lf 9150566931048665137180) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 129206509478091) (lf 9371900864724097204300) (lf 129206509478091) (lf 129206509478091)) (node (lf 1908841) (lf 7748326140072920563720) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3440993) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12483739828) (lf 7895990182247599030312) (lf 12483739828) (lf 12483739828)) (node (lf 16174948559) (lf 1157536164036034568) (lf 16174948559) (lf 16174948559)) (node (lf 7584211025) (lf 7453223273088327909388) (lf 7584211025) (lf 7584211025))) (node (node (lf 12215107736) (lf 6346364587667236257808) (lf 12215107736) (lf 12215107736)) (node (lf 12685107355) (lf 9371864818334892130348) (lf 12685107355) (lf 12685107355)) (node (lf 5973385289) (lf 945840592800858138) (lf 5973385289) (lf 5973385289)) (node (lf 1144050110474928310) (lf 7748515294555805351950) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 270367) (lf 8855139800492854706200) (lf 270367) (lf 270367)) (node (lf 1515681) (lf 9150503893848021368884) (lf 1515681) (lf 1515681)) (node (lf 16980353181) (lf 1044942876494856260) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 9076843004048964386842) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1188989885655154697) (lf 3359023) (lf 9224317900536851087428) (lf 1188989885655154697)) (node (lf 103915460010125) (lf 9150359766565317345310) (lf 103915460010125) (lf 103915460010125)) (node (lf 5167996997) (lf 9298239990318203011150) (lf 5167996997) (lf 5167996997)) (node (lf 9150666052579048063176) (lf 8560036922513145774088) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 96217938911371) (lf 3178861) (lf 96217938911371) (lf 96217938911371)) (node (lf 1482917) (lf 9298059825442386935848) (lf 1482917) (lf 1482917)) (node (lf 119861130461395) (lf 747686058225090572) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867123) (lf 7748515293456293724172) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3959660571) (lf 6420178585559972954128) (lf 3959660571) (lf 3959660571)) (node (lf 12685107373) (lf 9298239971626505338924) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 1157516374705487908) (lf 1794139) (lf 1794139)) (node (lf 69827377979507) (lf 9224317870850037137422) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 125905692598437) (lf 8043618169236979400728) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377215173) (lf 9371900852629469298742) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038159) (lf 1157560357721391178) (lf 14967038159) (lf 14967038159)) (node (lf 3219847) (lf 7453367401470543560740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294652559497) (lf 3547567) (lf 9076843030437243453514) (lf 900812294652559497)) (node (lf 91277957943850287122137102) (lf 7600896314765679738910) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989769868) (lf 9150666044325327929434) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 200118633070636) (lf 9076707886164538376200) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 9372026945722454507560) (lf 16577454263) (lf 16577454263)) (node (lf 14832804051) (lf 1157515273717448718) (lf 14832804051) (lf 14832804051)) (node (lf 136905641205941) (lf 9076842996352382992396) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 837756402579759242) (lf 7527046280379342618640) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8523341871) (lf 8855337970971087274030) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139083) (lf 1071946879925600292) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163835) (lf 8781388854094412939290) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 100617059377319) (lf 6346436651858344083484) (lf 100617059377319) (lf 100617059377319)) (node (lf 14362984648) (lf 8855401027962940342330) (lf 14362984648) (lf 14362984648)) (node (lf 2105567) (lf 1157560360137310318) (lf 2105567) (lf 2105567)) (node (lf 3326221) (lf 9076743930354720194596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1207006484530167821) (lf 3457359) (lf 9224471042715391262824) (lf 1207006484530167821)) (node (lf 3288703017) (lf 9298140884738121613342) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717199) (lf 137449759055994) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735727) (lf 8559928838321111941132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474329) (lf 3244411) (lf 14295474329) (lf 14295474329)) (node (lf 12416639145) (lf 7527109346167288709164) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 1157560353694859278) (lf 14564384979) (lf 14564384979)) (node (lf 66528440148023) (lf 7453223274187839537166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939724) (lf 7600977371862391160848) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1056831) (lf 9298113871936450363438) (lf 1056831) (lf 1056831)) (node (lf 6241869901) (lf 1044926383820439590) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245789) (lf 9002893898167406329882) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 89464347826477860678565896) (lf 9371729701549977747484) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 15638077641) (lf 9298086864632337252424) (lf 15638077641) (lf 15638077641)) (node (lf 15638241477) (lf 9224002615577585745928) (lf 15638241477) (lf 15638241477)) (node (lf 3490073) (lf 9224254833649393369126) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 13221568645) (lf 3309863) (lf 9224471006431507546150) (lf 13221568645)) (node (lf 19998818348) (lf 9298239962830412316700) (lf 19998818348) (lf 19998818348)) (node (lf 129206375243915) (lf 9150566957436944203852) (lf 129206375243915) (lf 129206375243915)) (node (lf 66527500509225) (lf 9076491713382424199176) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 3539297) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 9371729708147047514152) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157540562082611208) (lf 14027432081) (lf 14027432081)) (node (lf 132507192074417) (lf 9002749775282748817420) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14362787998) (lf 7600743184681767469072) (lf 14362787998) (lf 14362787998)) (node (lf 1126004373065261210) (lf 9298086849239174463532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973286937) (lf 1071945232335880218) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295513) (lf 9076680867865308987406) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319071) (lf 6420178589958019465240) (lf 1319071) (lf 1319071)) (node (lf 2105505) (lf 9150666023434607001652) (lf 2105505) (lf 2105505)) (node (lf 8523604059) (lf 1098986072023400516) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099197104318) (lf 9224443978236673507354) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 92918464454789) (lf 3359031) (lf 9224416979728653418564) (lf 92918464454789)) (node (lf 103365905588364) (lf 6862972508620426952734) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448837) (lf 9372081009808703979598) (lf 5436448837) (lf 5436448837)) (node (lf 9150666052579047833768) (lf 9224119709167897591816) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 783713206245908618) (lf 3342701) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16443154597) (lf 9298077839840896450600) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 1157536164304470028) (lf 1744981) (lf 1744981)) (node (lf 68727329415221) (lf 9076680866765797359628) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 6107160603) (lf 7600770206279531741200) (lf 6107160603) (lf 6107160603)) (node (lf 12685058205) (lf 9372080991117006307372) (lf 12685058205) (lf 12685058205)) (node (lf 67626206978075) (lf 1157532867380150308) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732068411) (lf 9224416950041839468558) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 125906229502117) (lf 6346391615862070296604) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311429) (lf 9372080996614564446262) (lf 125907840311429) (lf 125907840311429)) (node (lf 14966972575) (lf 1071972170840522834) (lf 14966972575) (lf 14966972575)) (node (lf 3416479) (lf 9002893903664964468772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403045515) (lf 3293509) (lf 9224471026222716846154) (lf 10403045515)) (node (lf 131403384938639) (lf 9297996769550045495326) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330891) (lf 9372063002007264231514) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574767) (lf 9076743914961557405704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697059469) (lf 3211639) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322663) (lf 6862972516317008347180) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 1157532865903755278) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 6051225688587089690638) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952621706) (lf 8855211853688846254096) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325087) (lf 7600977388355065577518) (lf 12819325087) (lf 12819325087)) (node (lf 138003676356811) (lf 1157559255659610148) (lf 138003676356811) (lf 138003676356811)) (node (lf 138004481663163) (lf 7231871359099246788634) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 126456052433063) (lf 6862963500321660567580) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646665) (lf 9371927876426256826426) (lf 1646665) (lf 1646665)) (node (lf 1810593) (lf 1157562559697469558) (lf 1810593) (lf 1810593)) (node (lf 3375377) (lf 9003083054849314373668) (lf 3375377) (lf 3375377)))) (node (node (node (lf 95118293049483) (lf 3277139) (lf 9224480056511715786868) (lf 95118293049483)) (node (lf 7583703057) (lf 9372026940224896368670) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297806) (lf 639585916092006408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407411798191) (lf 6051225687487578062860) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14295474309) (lf 3391869) (lf 14295474309) (lf 14295474309)) (node (lf 12416622745) (lf 9371783753541599313964) (lf 12416622745) (lf 12416622745)) (node (lf 1777879) (lf 1157515274522755098) (lf 1777879) (lf 1777879)) (node (lf 13798732086666477846614) (lf 9002749776382260445198) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 52231030431771) (lf 9372026932528314974224) (lf 52231030431771) (lf 52231030431771)) (node (lf 401441) (lf 8855419035764380090414) (lf 401441) (lf 401441)) (node (lf 6241820701) (lf 1071947979437228070) (lf 6241820701) (lf 6241820701)) (node (lf 69827243729007) (lf 8560199061995336056858) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 128104447402149) (lf 8855274910680699322396) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012041) (lf 9298140907827865796680) (lf 15638012041) (lf 15638012041)) (node (lf 15369543845) (lf 7231763262812585050120) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 9002920926362240368678) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1351813) (lf 3506473) (lf 8781560013969997512772) (lf 1351813)) (node (lf 401453) (lf 6862945487022662680606) (lf 401453) (lf 401453)) (node (lf 1053962173398221003) (lf 9372026965513663807564) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1621361843598065704) (lf 7453223270889304653832) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1215997190170869775) (lf 3260771) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1387172460931514421) (lf 9371765736944066543656) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1728595) (lf 1157562552315494408) (lf 1728595) (lf 1728595)) (node (lf 1153054011328954544) (lf 7453232280287582666764) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10330573028833030774792) (lf 6346382602065745772560) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4094124061) (lf 9298113870836938735660) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 1107970178647597082) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 8781559984283183562766) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 8855148807692109463576) (lf 1351717) (lf 1351717)) (node (lf 1459212463857270853) (lf 8043618185729653817398) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 945866983227408458) (lf 6376054815) (lf 6376054815)) (node (lf 1056893) (lf 7231871364596804927524) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261111941) (lf 3506491) (lf 9224480030123436720196) (lf 110512261111941)) (node (lf 3288719375) (lf 9150368773764572102686) (lf 3288719375) (lf 3288719375)) (node (lf 114912724082829) (lf 9372026969911710318676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250187) (lf 8781532959386884407304) (lf 16846250187) (lf 16846250187))) (node (node (lf 927837191354310794) (lf 3285391) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1396149973103861798) (lf 9298113868637915480104) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 64327403610181) (lf 1157555955514064908) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528305913909) (lf 8781559983183671934988) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102815008792731) (lf 9297870661063897497616) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 9150404811357684154414) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 945846092506480676) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 9076897040647423164430) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1026919682631049348) (lf 7526983236581629083676) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026932878649892996) (lf 8043699252721969889338) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 761937) (lf 1157560358258262098) (lf 761937) (lf 761937)) (node (lf 3547567) (lf 8560199067492894195748) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3539273) (lf 9076843034835289964626) (lf 1155085)) (node (lf 1071961176731410574) (lf 9298077834343338311710) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 114912858300559) (lf 9372081028500401651824) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740367253550) (lf 9076870015751124008968) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 8855220876281263800364) (lf 8120639543) (lf 8120639543)) (node (lf 14832804037) (lf 945844441963970574) (lf 14832804037) (lf 14832804037)) (node (lf 1135043461982617780) (lf 7748326143371455447054) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478164998020239958042) (lf 7379481334988652527632) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325175) (lf 9371864819434403758126) (lf 17114325175) (lf 17114325175)) (node (lf 138003407790235) (lf 882796790993436705) (lf 138003407790235) (lf 138003407790235)) (node (lf 1135045110511911098) (lf 8781397861293667696666) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 26940786663433) (lf 8855211860285916020764) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593321028) (lf 9298276008120105762874) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1712289) (lf 6124949611188743929864) (lf 1712289) (lf 1712289)) (node (lf 3490065) (lf 9224471005331995918372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 7379472340983537303592) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 725164211529007112) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017742) (lf 7748326142271943819276) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 116558702772356) (lf 3359103) (lf 116558702772356) (lf 116558702772356)) (node (lf 1531963) (lf 9150485875051465343020) (lf 1531963) (lf 1531963)) (node (lf 1761491) (lf 882790193923629082) (lf 1761491) (lf 1761491)) (node (lf 140204444672215) (lf 7453232281387094294542) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613844549646) (lf 6198808653873847435288) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564849) (lf 9298239972726016966702) (lf 1564849) (lf 1564849)) (node (lf 14832853197) (lf 1107976778603741222) (lf 14832853197) (lf 14832853197)) (node (lf 69826975227967) (lf 9224281848650087874586) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101716168319113) (lf 7527172387765978988572) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 9372026963314640552008) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 8781289765007005958152) (lf 1908967) (lf 1908967)) (node (lf 3359007) (lf 8781596026274342125606) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 22541666230281) (lf 3244331) (lf 8560235113882099269700) (lf 22541666230281)) (node (lf 368653) (lf 7527046288075924013086) (lf 368653) (lf 368653)) (node (lf 1053962173398212746) (lf 8855392031758801862734) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136905372803273) (lf 9224110701968642834440) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96216999387275) (lf 3211625) (lf 96216999387275) (lf 96216999387275)) (node (lf 16443187381) (lf 9150422822457658785832) (lf 16443187381) (lf 16443187381)) (node (lf 6107619411) (lf 1157509776025010188) (lf 6107619411) (lf 6107619411)) (node (lf 8255365235) (lf 9002758782482003574796) (lf 8255365235) (lf 8255365235))) (node (node (lf 1269787) (lf 7600761199080276983824) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 9150566939844758159404) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 1157562553523453978) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 8560235084195285319694) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 160531650773029) (lf 7527046284777389129752) (lf 160531650773029) (lf 160531650773029)) (node (lf 178126521466949) (lf 9298077847537477845046) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 1071967769371164705) (lf 14967070935) (lf 14967070935)) (node (lf 2105597) (lf 8781397866791225835556) (lf 2105597) (lf 2105597)))) (node (node (node (lf 756688309946753156) (lf 3440961) (lf 9076743951245441122378) (lf 756688309946753156)) (node (lf 7449468967) (lf 9297978755151535980574) (lf 7449468967) (lf 7449468967)) (node (lf 114912724033677) (lf 9298239994716249522262) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583932461) (lf 7748542312855034740744) (lf 7583932461) (lf 7583932461))) (node (node (lf 44531361898509) (lf 3408241) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577405111) (lf 9298140890235679752232) (lf 16577405111) (lf 16577405111)) (node (lf 134704738771155) (lf 1157562552583929868) (lf 134704738771155) (lf 134704738771155)) (node (lf 13724918087124272185396) (lf 9076743917160580661260) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 102815008776331) (lf 8855193839290336739344) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309039) (lf 8855274920576303972398) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 1044925284308811812) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946306040905085960250) (lf 7231862351899992031258) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 1324087980348211239) (lf 8855148809891132719132) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 15503843529) (lf 8855364999165921312826) (lf 15503843529) (lf 15503843529)) (node (lf 106390194915959185433296928) (lf 1157560359734657128) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326217) (lf 9224281854147646013476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 9224444009022999085138) (lf 42334217805837)) (node (lf 3288719405) (lf 9298086841542593069086) (lf 3288719405) (lf 3288719405)) (node (lf 16040714443) (lf 141300800765985) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735787) (lf 6124958620587021942796) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 679963) (lf 3506553) (lf 679963) (lf 679963)) (node (lf 3825541145) (lf 7527091331768779194412) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1157559254183215118) (lf 1761367) (lf 1761367)) (node (lf 69827109511283) (lf 9076491716680959082510) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12684861595) (lf 9371729694952907980816) (lf 12684861595) (lf 12684861595)) (node (lf 516157) (lf 9298086850338686091310) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 909818394999078950) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 7453367395972985421850) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112224777) (lf 6862972507520915324956) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399365) (lf 9150503904843137646664) (lf 14027399365) (lf 14027399365)) (node (lf 1925349) (lf 8559919828922833928200) (lf 1925349) (lf 1925349)) (node (lf 3375385) (lf 8560172046994641551398) (lf 3375385) (lf 3375385)))) (node (node (node (lf 112711552835717) (lf 3539291) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 8855211866882985787432) (lf 11879653521) (lf 11879653521)) (node (lf 5436416017) (lf 1157516372826439688) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762097385646) (lf 9076491715581447454732) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282224793) (lf 3506559) (lf 12282224793) (lf 12282224793)) (node (lf 8254906427) (lf 8043699245025388494892) (lf 8254906427) (lf 8254906427)) (node (lf 2023639) (lf 909815645750247450) (lf 2023639) (lf 2023639)) (node (lf 1144050661371723990) (lf 9002758783581515202574) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12819095695) (lf 6862891440528599253016) (lf 12819095695) (lf 12819095695)) (node (lf 1548465) (lf 9372080992216517935150) (lf 1548465) (lf 1548465)) (node (lf 16980353237) (lf 1157536168062566468) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711701987074490430) (lf 9076743924857162055706) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8560118009301034123428) (lf 8043708243428550230044) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1486237360290627659) (lf 8043708269816829296716) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911015) (lf 6051225685288554807304) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8781695105466144456742) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 9463472261) (lf 3162407) (lf 9076870032243798425638) (lf 9463472261)) (node (lf 3959808045) (lf 9298140883638609985564) (lf 3959808045) (lf 3959808045)) (node (lf 113813212455051) (lf 8855401037858544992332) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 8559982879317617229832) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 3473761) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1491124) (lf 8855220874082240544808) (lf 1491124) (lf 1491124)) (node (lf 14027448465) (lf 945830694041690120) (lf 14027448465) (lf 14027448465)) (node (lf 7584210993) (lf 7748371178268217606156) (lf 7584210993) (lf 7584210993))) (node (node (lf 14362591384) (lf 6420151563962208682000) (lf 14362591384) (lf 14362591384)) (node (lf 16845873339) (lf 7822347323339725979692) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 1157540563290570778) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 8560172033800502018062) (lf 2039929) (lf 2039929))) (node (node (lf 270365) (lf 9371648634557661675544) (lf 270365) (lf 270365)) (node (lf 2105529) (lf 9371864822732938641460) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 1157552660737228868) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 9224416956638909235226) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188989886728896521) (lf 3391797) (lf 8781695121958818873412) (lf 1188989886728896521)) (node (lf 846773498580074636) (lf 9297933719155262193694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 42336231399437) (lf 9372026966613175435342) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063144) (lf 8781397851398063046664) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 113810124955787) (lf 3195245) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443154597) (lf 9371846801737359360040) (lf 16443154597) (lf 16443154597)) (node (lf 14363033811) (lf 1157516373094875148) (lf 14363033811) (lf 14363033811)) (node (lf 66528306159701) (lf 8560172032700990390284) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 6107144219) (lf 6641539514444890226704) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 9372026947921477763116) (lf 12685107357) (lf 12685107357)) (node (lf 51133398278219) (lf 882795691481792545) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979483) (lf 8781695092272004923406) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125906229469349) (lf 9371864807339775852568) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 9150666024534118629430) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587351) (lf 1157562556744679498) (lf 17114587351) (lf 17114587351)) (node (lf 3252619) (lf 7748515306650433257508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597722763) (lf 3178821) (lf 9224416983027188301898) (lf 9597722763)) (node (lf 131403519221927) (lf 8043618172535514284062) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989720716) (lf 9298239996915272777818) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 200119438377004) (lf 8560235080896750436360) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 82209907429036952849055752) (lf 3178869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499303) (lf 9298275998224501112872) (lf 1499303) (lf 1499303)) (node (lf 134704470319301) (lf 747686058359308302) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 9003083041655174840332) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981871590655615114) (lf 7600833256674315042832) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8523341855) (lf 9150485876150976970798) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 1157555957124677668) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 9002749782979330211866) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 127005338443943) (lf 6420223628153316507676) (lf 127005338443943) (lf 127005338443943)) (node (lf 15436726472) (lf 8855419042361449857082) (lf 15436726472) (lf 15436726472)) (node (lf 1826977) (lf 1157562559160598638) (lf 1826977) (lf 1826977)) (node (lf 3211535) (lf 9224317882944665042980) (lf 3211535) (lf 3211535)))) (node (node (node (lf 86321394720907) (lf 3162451) (lf 9224480049914646020200) (lf 86321394720907)) (node (lf 3288702993) (lf 9371927861033094037534) (lf 3288702993) (lf 3288702993)) (node (lf 16040845519) (lf 630578716837249032) (lf 16040845519) (lf 16040845519)) (node (lf 132507191861423) (lf 8781289767206029213708) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14295441541) (lf 3277179) (lf 14295441541) (lf 14295441541)) (node (lf 12416639129) (lf 7600896322462261133356) (lf 12416639129) (lf 12416639129)) (node (lf 135804250415315) (lf 1157562552718147598) (lf 135804250415315) (lf 135804250415315)) (node (lf 69826975260759) (lf 7748371179367729233934) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302559) (lf 9298077826646756917264) (lf 1302559) (lf 1302559)) (node (lf 499745) (lf 8855401021365870575662) (lf 499745) (lf 499745)) (node (lf 8389369947) (lf 1157552658723962918) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606779068) (lf 9076680874462378754074) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 97318121824421) (lf 9371765730346996776988) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 9371873840927309676616) (lf 14027399305) (lf 14027399305)) (node (lf 15638241445) (lf 5682236760618164142088) (lf 15638241445) (lf 15638241445)) (node (lf 3522841) (lf 7748542329347709157414) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1155205) (lf 3326247) (lf 9224480013630762303526) (lf 1155205)) (node (lf 19998916652) (lf 9372026939125384740892) (lf 19998916652) (lf 19998916652)) (node (lf 129207314800843) (lf 9298140910026889052236) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098120) (lf 9224065665972369047560) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 43432789811215) (lf 3162467) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864357) (lf 7379517376979811090472) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 1157552656710696968) (lf 16174948553) (lf 16174948553)) (node (lf 132507191877809) (lf 9076536751577721241612) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 8043465042451602014224) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 9371873825534146887724) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 1157555956453589018) (lf 8120901657) (lf 8120901657)) (node (lf 66528440295481) (lf 9224254820455253835790) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319069) (lf 6641539518842936737816) (lf 1319069) (lf 1319069)) (node (lf 9445588753034933305504) (lf 9298239976024551850036) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087583) (lf 1157559257807093828) (lf 6376087583) (lf 6376087583)) (node (lf 9445881518900173848766) (lf 9076897047244492931098) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 110510650499205) (lf 3359035) (lf 9003083072441500418116) (lf 110510650499205)) (node (lf 103365704188044) (lf 7600842271570151194654) (lf 103365704188044) (lf 103365704188044)) (node (lf 6241755205) (lf 9298140914424935563348) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052578913616040) (lf 7453367386077380771848) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 927828394321764490) (lf 3162479) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1499191) (lf 9371864816135868874792) (lf 1499191) (lf 1499191)) (node (lf 48933972369477) (lf 945844441829752844) (lf 48933972369477) (lf 48933972369477)) (node (lf 64329148440629) (lf 9224254819355742208012) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 50031738740763) (lf 7822131135164449013776) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091061) (lf 7600869301964008489006) (lf 16980091061) (lf 16980091061)) (node (lf 52232909905995) (lf 909817295487451172) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731871803) (lf 9003083042754686468110) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 810742502202318980) (lf 6420178592157042720796) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125908377182341) (lf 8043681238323460374586) (lf 125908377182341) (lf 125908377182341)) (node (lf 17114587295) (lf 1071972168693039186) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 9076680879959936892964) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 3342661) (lf 9224480033421971603530) (lf 13624270987)) (node (lf 855780697969049742) (lf 9371783745845017919518) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197556239) (lf 9372081016405773746266) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 9224317867551502254088) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316511015049) (lf 3252619) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577388711) (lf 7527055302971760164908) (lf 16577388711) (lf 16577388711)) (node (lf 14564368581) (lf 909805195020738574) (lf 14564368581) (lf 14564368581)) (node (lf 134705544077493) (lf 6125012664882062114830) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1286173) (lf 9297933711458680799248) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 8043699246124900122670) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855819) (lf 1157560355171254308) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663447770) (lf 7453232287984164061210) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1384489) (lf 7379472334386467536924) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 9150666026733141884986) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105561) (lf 5239505895649074839560) (lf 2105561) (lf 2105561)) (node (lf 3408145) (lf 9076870031144286797860) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112710479093899) (lf 3293523) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 9298275992726942973982) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 725157614459142152) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 6125012663782550487052) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295670941) (lf 3416479) (lf 14295670941) (lf 14295670941)) (node (lf 16711622837) (lf 7527172396562072010796) (lf 16711622837) (lf 16711622837)) (node (lf 14967038163) (lf 747682203089248282) (lf 14967038163) (lf 14967038163)) (node (lf 13798732086666477846582) (lf 9076536752677232869390) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10551960966121102983182) (lf 9298275985030361579536) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 96718788214909369626001440) (lf 9298140893534214635566) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369933) (lf 1157555957258895398) (lf 8389369933) (lf 8389369933)) (node (lf 69827243663455) (lf 8781559990880253329434) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 128104984289447) (lf 9150422815860589019164) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 9371927884122838220872) (lf 128107132035269) (lf 128107132035269)) (node (lf 1099005867796758692) (lf 7453124191697502322696) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473693) (lf 9076707902657212792870) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1613957) (lf 3522857) (lf 9002920942854914785348) (lf 1613957)) (node (lf 3020201997) (lf 9150341752166807830558) (lf 3020201997) (lf 3020201997)) (node (lf 981897982156300426) (lf 9298276018015710412876) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132506789388489) (lf 7748371176069194350600) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1216014783430656015) (lf 3309923) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 7379535391378320605224) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 725157614727577612) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 7748380185467472363532) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253513) (lf 6420169578360718196752) (lf 1253513) (lf 1253513)) (node (lf 8389107771) (lf 8855401020266358947884) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 1107970179386490906) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 9002920913168100835342) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078370853) (lf 9297870665461944008728) (lf 29140078370853) (lf 29140078370853)) (node (lf 1459212463857270853) (lf 8855337975369133785142) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 1157540566511796298) (lf 8523604047) (lf 8523604047)) (node (lf 1056889) (lf 7453232293481722200100) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110511187435657) (lf 3350935) (lf 8560235117180634153034) (lf 110511187435657)) (node (lf 7449485359) (lf 9297942726354516951070) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849541) (lf 9298276022413756923988) (lf 121509793849541) (lf 121509793849541)) (node (lf 137454927306954) (lf 9002893888271801679880) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (node (lf 1396180759832100919) (lf 9150548923247225389096) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 64327672045637) (lf 1157559254048997388) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 8560235083095773691916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558603) (lf 9371657637358869921808) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228341807) (lf 7527109347266800336942) (lf 4228341807) (lf 4228341807)) (node (lf 67626072694811) (lf 945846090358997028) (lf 67626072694811) (lf 67626072694811)) (node (lf 67627683373115) (lf 9224470993237368012814) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1368103) (lf 7600770212876601507868) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 8855355991966666555450) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 761889) (lf 1157562557281550418) (lf 761889) (lf 761889)) (node (lf 3383707) (lf 8781559996377811468324) (lf 3383707) (lf 3383707)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 9224416987425234813010) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 9371864810638310735902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730831) (lf 9372081032898448162936) (lf 16040730831) (lf 16040730831)) (node (lf 1648379043718479918) (lf 9224470989938833129480) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252850316) (lf 3424633) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639465) (lf 9150368781461153497132) (lf 3825639465) (lf 3825639465)) (node (lf 16443482325) (lf 1157540562485264398) (lf 16443482325) (lf 16443482325)) (node (lf 1117027413064843444) (lf 8559982882616152113166) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 85837127663781805736280076) (lf 7527055287578597376016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819226783) (lf 8043708253324154880046) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 882796797234806822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1144052309766652090) (lf 9002758790178584969242) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 31338833174537) (lf 9297933718055750565916) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101460473106039078920) (lf 9372062984415078187066) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9445732885817342951584) (lf 7231754255613330292744) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522833) (lf 9224480012531250675748) (lf 3522833) (lf 3522833)))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 7527046293573482151976) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 738678858701897736) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762366017710) (lf 8559982881516640485388) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 116560313417880) (lf 3383707) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124059) (lf 9298059827641410191404) (lf 4094124059) (lf 4094124059)) (node (lf 16577650899) (lf 882794047985975322) (lf 16577650899) (lf 16577650899)) (node (lf 140204444672183) (lf 7748380186566983991310) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671579279) (lf 6346382606463792283672) (lf 10671579279) (lf 10671579279)) (node (lf 1564833) (lf 9372026949020989390894) (lf 1564833) (lf 1564833)) (node (lf 16980353243) (lf 1157560355305472038) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634747998) (lf 8560235090792355086362) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 128104984289417) (lf 8855355975473992138780) (lf 128104984289417) (lf 128104984289417)) (node (lf 50033081294923) (lf 9298276015816687157320) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 9002650693891923230728) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 9002956955159259398182) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 40133852274697) (lf 3260715) (lf 8781596042767016542276) (lf 40133852274697)) (node (lf 4094009381) (lf 7822194193255813709854) (lf 4094009381) (lf 4094009381)) (node (lf 1679437) (lf 8855419053356566134862) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 7231871349203642138632) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113809185431691) (lf 3228009) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058213) (lf 9297996775047603634216) (lf 12685058213) (lf 12685058213)) (node (lf 7718264915) (lf 738667307118895116) (lf 7718264915) (lf 7718264915)) (node (lf 7986896979) (lf 9076545758776975998988) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080612379) (lf 8043483056850111528976) (lf 2080612379) (lf 2080612379)) (node (lf 8389107757) (lf 9298140892434703007788) (lf 8389107757) (lf 8389107757)) (node (lf 16711885001) (lf 747687700647411745) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 8781596013080202592270) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 160532187643941) (lf 8043555118842196099096) (lf 160532187643941) (lf 160532187643941)) (node (lf 117111747322053) (lf 9371864823832450269238) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 1157555959674814538) (lf 14967070927) (lf 14967070927)) (node (lf 2105593) (lf 9002758795676143108132) (lf 2105593) (lf 2105593)))) (node (node (node (lf 900803498022609028) (lf 3473729) (lf 9224317903835385970762) (lf 900803498022609028)) (node (lf 7449600047) (lf 9371765731446508404766) (lf 7449600047) (lf 7449600047)) (node (lf 121509793800333) (lf 9372026971011221946454) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389238829) (lf 8560199052099731406856) (lf 8389238829) (lf 8389238829))) (node (node (lf 26939175854089) (lf 3457393) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 9371927866530652176424) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368595) (lf 725164211931660302) (lf 14564368595) (lf 14564368595)) (node (lf 13724936101522781667380) (lf 9224317869750525509644) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 120407194820747) (lf 6420241635954756255760) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228309023) (lf 9297996778346138517550) (lf 4228309023) (lf 4228309023)) (node (lf 121510733439179) (lf 1157552658589745188) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140459) (lf 7453223280784909303834) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 161631296618535) (lf 9150296715071022415900) (lf 161631296618535) (lf 161631296618535)) (node (lf 15503909065) (lf 9371873833230728282170) (lf 15503909065) (lf 15503909065)) (node (lf 1827037) (lf 1157562558757945448) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 8560235096289913225252) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1206988891270283277) (lf 3293515) (lf 9076897078030818508882) (lf 1206988891270283277)) (node (lf 3288719401) (lf 9371873817837565493278) (lf 3288719401) (lf 3288719401)) (node (lf 13893197967) (lf 141302814277665) (lf 13893197967) (lf 13893197967)) (node (lf 132507192090831) (lf 7231763265011608305676) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 18388500506) (lf 3539321) (lf 18388500506) (lf 18388500506)) (node (lf 8120639529) (lf 8855256905078282829868) (lf 8120639529) (lf 8120639529)) (node (lf 65426915254355) (lf 1107963581577830414) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440377431) (lf 9224065669270903930894) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14832345243) (lf 9371765723749927010320) (lf 14832345243) (lf 14832345243)) (node (lf 516153) (lf 9371873826633658515502) (lf 516153) (lf 516153)) (node (lf 9224362949183415074970) (lf 1157536166049300518) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389615709) (lf 7748515301152875118618) (lf 8389615709) (lf 8389615709))) (node (node (lf 57728185999369) (lf 7527055294175667142684) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564270277) (lf 9298077857433082495048) (lf 14564270277) (lf 14564270277)) (node (lf 1925351) (lf 8781280757807751200776) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 8781532975879558823974) (lf 3408153) (lf 3408153)))) (node (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686377) (lf 9150359772062875484200) (lf 16174686377) (lf 16174686377)) (node (lf 7583965201) (lf 882794046778015752) (lf 7583965201) (lf 7583965201)) (node (lf 9372022478413690945710) (lf 9224065668171392303116) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708441) (lf 3539327) (lf 14429708441) (lf 14429708441)) (node (lf 67624193450011) (lf 8855355984270085161004) (lf 67624193450011) (lf 67624193450011)) (node (lf 1777753) (lf 1157536165243994138) (lf 1777753) (lf 1777753)) (node (lf 1144050661371723958) (lf 9076545759876487626766) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14966579343) (lf 7526974227183351070744) (lf 14966579343) (lf 14966579343)) (node (lf 1548449) (lf 9371765743541136310324) (lf 1548449) (lf 1548449)) (node (lf 14832803997) (lf 945863679390810145) (lf 14832803997) (lf 14832803997)) (node (lf 140204578889967) (lf 9224317877447106904090) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8560081976655523119240) (lf 8043744272225569259548) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 181425459003467) (lf 8855365009061525962828) (lf 181425459003467) (lf 181425459003467)) (node (lf 2023655) (lf 6125012661583527231496) (lf 2023655) (lf 2023655)) (node (lf 3227941) (lf 9003056034351061729318) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 1122437) (lf 3211559) (lf 9224443984833743274022) (lf 1122437)) (node (lf 163831125229612) (lf 9371927859933582409756) (lf 163831125229612) (lf 163831125229612)) (node (lf 129207314784459) (lf 9298122895628379537484) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642281) (lf 8781343808202534502408) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980976582788) (lf 3490145) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1523892) (lf 9150368779262130241576) (lf 1523892) (lf 1523892)) (node (lf 14027432137) (lf 945844441561317384) (lf 14027432137) (lf 14027432137)) (node (lf 7584161841) (lf 8560027917512914272268) (lf 7584161841) (lf 7584161841))) (node (node (lf 117659959279768) (lf 6862873421732043227152) (lf 117659959279768) (lf 117659959279768)) (node (lf 16845889723) (lf 8043708252224643252268) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 1044923634571608090) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393833) (lf 8781532962685419290638) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270361) (lf 6198817661073102192664) (lf 270361) (lf 270361)) (node (lf 1450145) (lf 8855364995867386429492) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 1071964474259128388) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106302) (lf 9003083049351756234778) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1188989886728962057) (lf 3424565) (lf 9003056050843736145988) (lf 1188989886728962057)) (node (lf 103365905588388) (lf 9371720695450234617886) (lf 103365905588388) (lf 103365905588388)) (node (lf 6241755211) (lf 9298276019115222040654) (lf 6241755211) (lf 6241755211)) (node (lf 8855486620552901755048) (lf 9002758780282980319240) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198697611) (lf 3244397) (lf 113811198697611) (lf 113811198697611)) (node (lf 2007221) (lf 8855355982071061905448) (lf 2007221) (lf 2007221)) (node (lf 14631469267) (lf 882794047046451212) (lf 14631469267) (lf 14631469267)) (node (lf 66528306159669) (lf 8781532961585907662860) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 50031738724379) (lf 6862900443329807499280) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091067) (lf 9298276000423524368428) (lf 16980091067) (lf 16980091067)) (node (lf 67626206978123) (lf 882795697723179044) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827377979451) (lf 9003056021156922195982) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125905424130181) (lf 9372026936926361485336) (lf 125905424130181) (lf 125905424130181)) (node (lf 125907571875973) (lf 9372026953419035902006) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967038111) (lf 1157552661676752978) (lf 14967038111) (lf 14967038111)) (node (lf 3318163) (lf 8560172045895129923620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10403029131) (lf 3195205) (lf 9076870052035007725642) (lf 10403029131)) (node (lf 131403519221903) (lf 8855274911780210950174) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 9372026973210245202010) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 8781596009781667708936) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 16577388711) (lf 9372062974519473537064) (lf 16577388711) (lf 16577388711)) (node (lf 14295916741) (lf 1157516373229092878) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461525) (lf 9224470992137856385036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 981886983952629915) (lf 7822194185559232315408) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 9298059828740921819182) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356819) (lf 1098968476816801825) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578791611) (lf 9076536759274302636058) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 126455515512999) (lf 9150341751067296202780) (lf 126455515512999) (lf 126455515512999)) (node (lf 15436792008) (lf 9150566947541339553850) (lf 15436792008) (lf 15436792008)) (node (lf 1810641) (lf 1157560360539963508) (lf 1810641) (lf 1810641)) (node (lf 3244303) (lf 8781695104366632828964) (lf 3244303) (lf 3244303)))) (node (node (node (lf 95117487743115) (lf 3195219) (lf 9076897093423981297774) (lf 95117487743115)) (node (lf 3288670225) (lf 9150666011339979096094) (lf 3288670225) (lf 3288670225)) (node (lf 14966972559) (lf 630578723279699976) (lf 14966972559) (lf 14966972559)) (node (lf 140203773485263) (lf 9002650696090946486284) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14295670937) (lf 3342715) (lf 14295670937) (lf 14295670937)) (node (lf 16711622839) (lf 8043618180232095678508) (lf 16711622839) (lf 16711622839)) (node (lf 14564384979) (lf 738675003700289562) (lf 14564384979) (lf 14564384979)) (node (lf 69826975260727) (lf 8560027918612425900046) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 34636696870927) (lf 9371864802941729341456) (lf 34636696870927) (lf 34636696870927)) (node (lf 466993) (lf 9150548926545760272430) (lf 466993) (lf 466993)) (node (lf 6241869853) (lf 1071947978161569825) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204125884) (lf 9224254827052323602458) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 101716168335525) (lf 7600896313666168111132) (lf 101716168335525) (lf 101716168335525)) (node (lf 15638143177) (lf 8855419050058031251528) (lf 15638143177) (lf 15638143177)) (node (lf 16443547845) (lf 6051171642093026263048) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 8560199068592405823526) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 11074117765) (lf 3424553) (lf 7748542345840383574084) (lf 11074117765)) (node (lf 19998916654) (lf 9372080982320913285148) (lf 19998916654) (lf 19998916654)) (node (lf 120410416439435) (lf 9150666036628746534988) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361844068098088) (lf 6125057697579801018376) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43433863553039) (lf 3195235) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 8855256902879259574312) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 1157559253780561928) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011731804368) (lf 9224110704167666089996) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1261056277933719577) (lf 8855121781696298680336) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094124085) (lf 8855392013067104190508) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 1098966830100152346) (lf 14564384981) (lf 14564384981)) (node (lf 66528306077753) (lf 7748542316153569624078) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319065) (lf 6862900447727854010392) (lf 1319065) (lf 1319065)) (node (lf 1613893) (lf 9372026952319524274228) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 1157560357318737988) (lf 6376054863) (lf 6376054863)) (node (lf 2105473) (lf 9224470999834437779482) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001325701) (lf 3391803) (lf 9076897070334237114436) (lf 92919001325701)) (node (lf 846773498580074636) (lf 8043564129339985739806) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5167947789) (lf 9150666041026793046100) (lf 5167947789) (lf 5167947789)) (node (lf 16846282987) (lf 7748515291257270468616) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837190414786698) (lf 3211631) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 65424767508519) (lf 8855392010868080934952) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995625029) (lf 1157540562351046668) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 7748542315054057996300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107389979) (lf 8043492064049366286352) (lf 6107389979) (lf 6107389979)) (node (lf 12684992669) (lf 7896026214343152943150) (lf 12684992669) (lf 12684992669)) (node (lf 67626341195803) (lf 1157536165915082788) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243696219) (lf 9076870019049658892302) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 1026915284316102788) (lf 6641539521041959993372) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1026937276964864197) (lf 9298059835337991585850) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778329) (lf 1157555960211685458) (lf 778329) (lf 778329)) (node (lf 3482023) (lf 9224254832549881741348) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624369291) (lf 3457353) (lf 8781695129655400267858) (lf 13624369291)) (node (lf 1071961176731410598) (lf 7600977379558972555294) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12322920488879407095822) (lf 9298276037806919712880) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826438094895) (lf 8781695088973470040072) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059465) (lf 3277175) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655849) (lf 7600842279266732589100) (lf 3825655849) (lf 3825655849)) (node (lf 16443449557) (lf 909815644944941070) (lf 16443449557) (lf 16443449557)) (node (lf 1135043461982748884) (lf 7231817309306648477710) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 33537051025421) (lf 9371720687753653223440) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292335) (lf 8855355985369596788782) (lf 12819292335) (lf 12819292335)) (node (lf 120410684874907) (lf 1125990077601628196) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663447738) (lf 7748380193164053757978) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 22542605918217) (lf 7527046286976412385308) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 9298239979323086733370) (lf 57729796874249) (lf 57729796874249)) (node (lf 1777825) (lf 5682227753418909384712) (lf 1777825) (lf 1777825)) (node (lf 3440913) (lf 9224443983734231646244) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552835723) (lf 3424597) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 639585922534457352) (lf 5436465225) (lf 5436465225)) (node (lf 140203773452463) (lf 7231817308207136849932) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670917) (lf 3441021) (lf 14295670917) (lf 14295670917)) (node (lf 16711622825) (lf 8043681230626878980140) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 747686059164614682) (lf 14967038163) (lf 14967038163)) (node (lf 13798705064518622036022) (lf 9224110705267177717774) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10551960982613844549658) (lf 9372080975723843518480) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1564861) (lf 9371927869829187059758) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1098969576328445985) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663423) (lf 9002920919765170602010) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 128105521160359) (lf 9297996768450533867548) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 9150666034429723279432) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 7748272096877392019464) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 9224281855247157641254) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 13221798021) (lf 3162411) (lf 9076707919149887209540) (lf 13221798021)) (node (lf 368677) (lf 6420241643651337650206) (lf 368677) (lf 368677)) (node (lf 1053955576194228362) (lf 9372062994310682837068) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136904835899593) (lf 8781388844198808289288) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1216014783430770703) (lf 3342691) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622757) (lf 8043618178033072422952) (lf 12416622757) (lf 12416622757)) (node (lf 6107603027) (lf 1157503178955145228) (lf 6107603027) (lf 6107603027)) (node (lf 8255348851) (lf 8560036924712169029644) (lf 8255348851) (lf 8255348851))) (node (node (lf 14563877001) (lf 6862891436130552741904) (lf 14563877001) (lf 14563877001)) (node (lf 4094074909) (lf 9298122878036193493036) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 1157560354500165658) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 9076707889463073259534) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 9371657641756916432920) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178125984563269) (lf 9150485880549023481910) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 1044946175029739594) (lf 6375989279) (lf 6375989279)) (node (lf 1056881) (lf 7748380198661611896868) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261177481) (lf 3375425) (lf 8781596046065551425610) (lf 110512261177481)) (node (lf 4228243495) (lf 9371729702649489375262) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 9372081013107238862932) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533773) (lf 9076680864566774104072) (lf 8389533773) (lf 8389533773))) (node (node (lf 9346855575561) (lf 3342703) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 8855419032465845207080) (lf 12416639143) (lf 12416639143)) (node (lf 12544308438262711230532) (lf 1107974028415385612) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13724936103172250681428) (lf 8781596011980690964492) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 120407060603019) (lf 6346436645261274316816) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341791) (lf 7600896323561772761134) (lf 4228341791) (lf 4228341791)) (node (lf 67626072629275) (lf 1157540563961659428) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445950522) (lf 9224480000436622770190) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 30239724216359) (lf 7822131141761518780444) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026937276964839556) (lf 9298077849736501100602) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 729169) (lf 1157555961688080488) (lf 729169) (lf 729169)) (node (lf 3211529) (lf 9002920925262728740900) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 9003083080138081812562) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 8043708244528061857822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448463) (lf 88521021857818) (lf 14027448463) (lf 14027448463)) (node (lf 13503584177088541343790) (lf 5682236762817187397644) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7674638256168252850312) (lf 3449251) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 9297942734051098345516) (lf 3825639449) (lf 3825639449)) (node (lf 16443416773) (lf 1157552657113350158) (lf 16443416773) (lf 16443416773)) (node (lf 1135041811574325428) (lf 8781343811501069385742) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164998020239958028) (lf 7600842263873569800208) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325167) (lf 8855364992568851546158) (lf 17114325167) (lf 17114325167)) (node (lf 8191345281055680184474) (lf 1157532867514368038) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 9076545766473557393434) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241161) (lf 9371720694350722990108) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 9372080998813587701818) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2900082) (lf 7453115184498247565320) (lf 2900082) (lf 2900082)) (node (lf 3358995) (lf 7453367402570055188518) (lf 3358995) (lf 3358995)))) (node (node (node (lf 112710479126669) (lf 3391835) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 7822194198753371848744) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 1157515273314795528) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 8781343810401557757964) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 116560313385092) (lf 3408255) (lf 116560313385092) (lf 116560313385092)) (node (lf 8254890043) (lf 7600977387255553949740) (lf 8254890043) (lf 8254890043)) (node (lf 16577716439) (lf 882790198017556506) (lf 16577716439) (lf 16577716439)) (node (lf 136905775308983) (lf 8560036925811680657422) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 105014032031887) (lf 6420169582758764707864) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105535) (lf 9298276001523035996206) (lf 2105535) (lf 2105535)) (node (lf 14832853149) (lf 1125991177113255974) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634616894) (lf 8781596019677272358938) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128105521160329) (lf 9298077833243826683932) (lf 128105521160329) (lf 128105521160329)) (node (lf 1486237360290627659) (lf 9372062992111659581512) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577847527) (lf 9076437670186895654920) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 9076743931454231822374) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 40134926016521) (lf 3309867) (lf 9002956971651933814852) (lf 40134926016521)) (node (lf 3020201997) (lf 8043555122140730982430) (lf 3020201997) (lf 3020201997)) (node (lf 5436448843) (lf 9371927887421373104206) (lf 5436448843) (lf 5436448843)) (node (lf 132506789159081) (lf 7453232278088559411208) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 3309929) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548469) (lf 9371783751342576058408) (lf 1548469) (lf 1548469)) (node (lf 12470512453668972429395) (lf 738678858970333196) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8255332435) (lf 9224119711366920847372) (lf 8255332435) (lf 8255332435))) (node (node (lf 32437673631771) (lf 9371648630159615164432) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107741) (lf 9371927868729675431980) (lf 8389107741) (lf 8389107741)) (node (lf 14564270233) (lf 747687708901818404) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 9002956941965119864846) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 160532187676709) (lf 8855211858086892765208) (lf 160532187676709) (lf 160532187676709)) (node (lf 125907840344261) (lf 8043708257722201391158) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587355) (lf 1157559258209747018) (lf 17114587355) (lf 17114587355)) (node (lf 2105585) (lf 9076545771971115532324) (lf 2105585) (lf 2105585)))) (node (node (node (lf 900812294115631236) (lf 3506497) (lf 8781695125257353756746) (lf 900812294115631236)) (node (lf 7449468943) (lf 7379535385880762466334) (lf 7449468943) (lf 7449468943)) (node (lf 990906280989769924) (lf 9298276023513268551766) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 200119438671948) (lf 8781559980984648679432) (lf 200119438671948) (lf 200119438671948))) (node (node (lf 44531361898505) (lf 3482023) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819292327) (lf 9150666016837537234984) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 1157509776159227918) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 8781695091172493295628) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073901723) (lf 6862963493724590800912) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 9371783754641110941742) (lf 8523341879) (lf 8523341879)) (node (lf 138003542139091) (lf 1071946878649925665) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140443) (lf 7748371185964799000602) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 161631833489447) (lf 9297870667660967264284) (lf 161631833489447) (lf 161631833489447)) (node (lf 15503909071) (lf 8043735281518988918842) (lf 15503909071) (lf 15503909071)) (node (lf 1827033) (lf 1099009161767583854) (lf 1827033) (lf 1827033)) (node (lf 3244301) (lf 8781596025174830497828) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1207006483456327693) (lf 3342667) (lf 9224471030620763357266) (lf 1207006483456327693)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491851) (lf 141303619682337) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735783) (lf 7453124193896525578252) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10537345157) (lf 3187075) (lf 10537345157) (lf 10537345157)) (node (lf 8120639513) (lf 9371765739143089799212) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907539) (lf 1107974028549603342) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511255) (lf 6125057700878335901710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121506572230797) (lf 8043618164838932889616) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 8855392014166615818286) (lf 516145) (lf 516145)) (node (lf 9224371956382669815962) (lf 945847192018108454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615677) (lf 8560172040397571784730) (lf 8389615677) (lf 8389615677))) (node (node (lf 89462576903014139050622984) (lf 7600842270470639566876) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15638012101) (lf 9371864833728054919240) (lf 15638012101) (lf 15638012101)) (node (lf 15705358564) (lf 9002641686692668473352) (lf 15705358564) (lf 15705358564)) (node (lf 3424537) (lf 9002893904764476096550) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7526974222789667537028) (lf 3375457) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 7379481348182792060968) (lf 16174686353) (lf 16174686353)) (node (lf 14027448525) (lf 1157532865501102088) (lf 14027448525) (lf 14027448525)) (node (lf 1974385) (lf 6125057699778824273932) (lf 1974385) (lf 1974385))) (node (node (lf 14429905049) (lf 5756068777307456864272) (lf 14429905049) (lf 14429905049)) (node (lf 8254873627) (lf 9150503889449974857772) (lf 8254873627) (lf 8254873627)) (node (lf 5973401673) (lf 945840589646340122) (lf 5973401673) (lf 5973401673)) (node (lf 1144050661371592886) (lf 9224119712466432475150) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8191210140627843104910) (lf 7600761203478323494936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 8043618184630142189620) (lf 2105533) (lf 2105533)) (node (lf 16980353229) (lf 945863682545041476) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824415) (lf 8781695098869074690074) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8560118005452542083208) (lf 8855401011470265925660) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 181425459019851) (lf 9298086866831360507980) (lf 181425459019851) (lf 181425459019851)) (node (lf 16577781927) (lf 7231817306008113594376) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 9076843010646034153510) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p38748 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x370434c90832169447e2f18385071206d42f581fb0f3e1e74340823b16e22a1456b860b169e0e7c5a1511d836a1e7c1c4838506fe36bc2ef85eb0bc634dc0fd82271b4e42de0e882170d0229ea855c7a707f606d43cd879907120ddc2ec874f05e6093c85b8daf047641cc40d87a5112242e46d8911d2156369a88ec5f1210d444e0088437076d42de1fd879b0f321d3c2ec879d216e444a88cd1190411446e10b9119833e445e87c8816a22b036c6865113a2261a6406d8d10a2270bcc2eb88910f4a206c06d90a3041d4446258839a81df03bc001486d90fa21b2887c5d7112621ae459886aa21b0f7c311510b8476082a884c5d7220f201c470888ea20b07440ce510384820702880cdc70962363a3d3c3fb0f361e642a687a70e9d43fe00980f8a1fb10a487850fb898a1b3a87cc8df0ff11ef646f87bca1e3439c1fe4b63a0fe2162544c79d0f36132436747a785e6148c1c4837f16c617645448d9d21e21e9c1088227041a433c40d8dc10f4a224485385fd1b85431602280ae8f4f4314106881f0f4e21741fe8429084632cc6c48011098e0eda862c21b042e32cc8628d44a1e336742e885c9083a0ff442e87a7103e083c11c8cd9219b110c872843e95132d8c1798523151142363748b78951342342fe8a88a1971a8c61150ab8d02432a544c5d91512433c0da83770712093c2ec85f307120dfc11d9073219a42ac40f87a710ba0ff41ff844d08462b5c853822b1b1a439466d50cf8f3a1e6c15286d0a193225485dd0eb07fd2a262ec81b506ee0e24127823b20e6206c3d28891217642ac2f890ef151142ee839881f0f4e217411d837f0712089c0da8377049e0ff456bc79f0f36433c56b509b9122429a5b1c377036a0e2412782f30a4617442e485df21762d8c2f285e3087e4324878837f0712089c3cf879b213634ba87bc42321eb0ff4879d0dd072d43c683990e921db207c875c87d10b943261bf8389044e1e7c3cd8d2b213708ec84d4b63836a0ddc1c4824f0a464304875823b20e6206c40f87a50f4e224442e90ef21d243b42f38b63219143be69781d11b3143b669581d11b0943ae29185e90bd608ec839881b103e1e943d3889110ba2d8c6cf8d8d21d3108c1fe4b638f3a1e6c3cc90a721d22ddc2eb90cd0d4a1bec2508b62a1d31e743cc90e90bae433435486fb09422d82874c6a30bad432e3cf879d0f36432a873c85d0bae1e9c44a4a89836a0ddc1c4824f0f3e1e6c1c2837f044e07ec11d8a85151218e453850c99a9607446dc50bb8bbe367417985230f3a1e6486481b50f3a0e241c2837f1b8642ec1fe84231b1217ac2f385e3044e35140fd8dc11b6e085c38381d114f942ee6e1885910ba1e943d38891103e429c85a85e91b810fee3cd87990c660fec85d8750a1c71e8c40390d1a1a60a2285dd0bb0a4606d41bb8389049e434444887a5103621641fe84230852438c11d82391b1232cc66c90e5802242ba871d0cf0415438621190df87fa0e6c86ec85521af237c42250d1a17617242e185570a4606d41bb8389049e17742ed879d0f36434486b83fd10aa1e8442290db1b86429c6e086cf095613141cd8d88a1b71e743cc90c8a1b3011406380aea1af1e743cc841d084610a46c48cb300220edc25084c50df637048538dc2a1ab0ab414450d18a460a2411d90d10f46201c869c2ad0381434640c885704160ff4867c79f0f3618ec31e8b72a17717242e18557036a0ddc1c4824f0bba176c3ce87991b3a08ec85d90ab219313d437d50aba156368a85dc88f11221e8c3d288071036082c1088217043634bc655800f051206bc15681cd037542ae3cf879d0f3617442e4838906fe429c6cf86cf0da2131421f82a51a5e089c84dc217159a2b5e56b863715a50fee31985dd0bb61e743cd879905e61d2c1fd86fd213636746d19073102e206c3d087a50ff222448538d9f0da20a2c15290a91a5d426e2ed82f306ee17743cc879d07f61bf485581b50712093c85d90c9047641cc40f87a710ba42f4845909aa19b1e7c3ce879b1b8e36ec34090cb8bae2dc43518b72a1930bcc2ed8dc11b86429c44887a51036083485a8211218f086c65990c5801e430e15181b2a18308ec83990bf90321e8c40381bca17b1e7c3cc8b6b16de19241ff50bb8bb642e63ce879b216f0a9c36850b5a0e60834859c2171a8942c600290af808a000a856c423073542ae3ce879b1a2e428c107881710361e843d287f91122429c68886d105160a9467590a9842e067a853c6950bad428683b820e87f70a0417983fb20f2422c85050a590360832851c23b1a19428611d9098a13f175c840820ea13b233440d509b8a66421a84ccd0d1b3a14cc6d75079855a0bcc83c820ea12f1a5484ac7a5212722442eb4b2d8f3a1e6c5968b590d622d6a848c21b08522bea1fdc5db0f361e7436882c907f6422e27984a887f70fec8458d9487f706d41bb8389049e1e7c3cd8799210e42446e090730476207c5b58b6d16de1e9c31b864910ba0fea848c6990f3e1e6c2eb88910f4a206c42c820d07fa423e31d863d1889423644887a5103641ca845cd9d1b3e422683986992105421e6d88db31b5e1a54842d0732107175c840c81b20ff2334448507d847641ee8399079838241de40c907591c2201a839c23b041d41c611d8db6a0df36bc11d8d60a0db11e413486090d11) (ReplayFast.packedGroup 6 0x7ec1008009000505a63cc879f174e1e6c5d58adf0f321e7c5d3879b1756476c3cc879d175205a44d082df030e47745cc85090f3e2e9c4f283d900f2257413591df23b10f664f287990f3a2ea43cd8bab11aa1ac45be816913420b7c3cf8ba723ba2e64302850908f217442e4838906fe1114117838f032606841ec8a9310a609a40f18a3d8f66205246ac7990f3a2ea40b489a105be1e7c5d391dd1732181428484790f362eac3c785d10b921c5431b88d9173a1ebc42789e507b223541c7844493cb1e640b489a123ba2e6400c801d239e25720b4ca3d0f321e7c5d3879d175247745cc86050a121e6c5d5878f07120dfc8f78ba301ce038c5be89e506320b6438a816911a608bc3d5819323152e8e51e87990f3a2ea43cd8ba3175547be3cc879f174e1e6c56f8baa97471ac40738b7c95bf18e456f48d580a61e643cf8ba70f3a2ea48ee8b990c0a142423c878f05be1c5446a87ad02d2061c3e789e500ea257413580c482d3014c3cc879f174e1e745d491dd17321814284879b175605a431b895d00f22e7251ec7990f3e2e9c3ce8ba923ba2e64302879b17562e8c3578a3d002a0ed48b285e71b7128f63cd879917561e7c5d385d10b9218dc5ce843f088a012431c8a3d15bd47763cc879f174e1e6c5d591dd23b547b600a83b6a3d711148f4c04923cf003400151dd8f321e7c5d3879b175617442e4863915be477421f8445009228f603d800282d31e6c3cc8bab063e15bc3cf8ba708fa09ac0c4879d17521e3c1c5871511a623543d587ad0fd21f3c4418155018216ec08d81690112465451e51dd8f361e645d583a10f3e2e9c31c8adf07120dfc8ee822aa3cb058c8f1c04f0005478606291df8f9e1eb43ef8110a3bb01bc00151d980a601e44ae818923b1476e31b8b9ca3b311f406251d78a6e36528eac7dd021d474e46988eb91da23aa8e8d0830419473e2e8838b071201e406c51cda3960e6a3d0c7a10ff2067a8e5c84d2393200c0cf51c7a24606fa8e2c801238721f442547e58f661f928e0c8ef0f5a209c14951bf824e1cb468d51bd8ade055a8ddc3972373175c422867b91be223233cc67b0bba19e28dbc309051146d634d85d6a36717a48674c0b8f3e1e746058637188546c6025814aa35f0b2437e51ad8bee19ca8d5c309028546a62fc83c8a34f05d40a250f5884a43d28d2c5d10b9a004400283f0a3471e6c3cc874d0aa20fea8d0c4f30791467e0258002a33b1e642d485d4a3370d2c09d817ea32f159c2c39196a33309d40d081f8a32f45b40ab519586ee170c0bf4135826a000a8c9c5e3076d46460238080a31f1e442b08733231b16ec3bb88f310fd462e4128294a313063419283470719461e2f281b0a30b09b41155183808e000a349c79f091a1a4a8c0cca719520e328bfc5c30b8a0e328bec79f0d2545ee41c836ca103175c840820aa2f31a0432a517789020f742ea516ba2d60db28bac1a1040545ce31a85dea2e31ecc445516f8f5a23528b6c5bb0fd223b444048878f62221c2dd516b906e23ce47a88f2a2d33f142998fba8a3b147438e51679a56349c1c651658bc60ed2310c6210e3d458e13a8329034245866508c9f0719353e6a78d510719457e0ab82950fd6457646b8826a2b717ac21f51598f0219d28abc62f229d45563458676a2a70a8c07850ed87f243b41065151857e0e325afcb5f100d441e2eb91070379453e2fc85dea29b17dc2ef47c7919a1f1a8a5c5eb0bbd45263be85f70e0520b647a882ca28f18bc2ef51458bf217cc7e3477b8f221dea8a1c8ed0fd120f63cb868906da22f445f883ca2831e4c3cb8640a27f131c253513d919a238a43ac5bb10ea23d443f513b8bd2177a45cc8f510e5218645c88f510c144e63209137902e228e46f88a2a26b43b41fe5133902e1e844518644a2631e84451863ea25f0aac0d950c98f3e1e6c3cc8c2b0c96308a5bac79b15ae2d425a9c79f0f361e645bd8b750c6e2d4a54dc38906ee18c41274a9987120dfc00b8011045d2a563cf879d15362a543028a9887f706d43cf879907120ddc1fd862f219219cc33a8469049944b626d82ad0215429644887a58f4a4292895c231041d44a611c820ea24f0a8c0d85125837a0674891d0f91009448608a80f28f531ea441050d390420e5c3d4884ca19317e41fd50b787fe42d6876820ea1571ea440647c591c21f12851c4f3021542260098002a10f1e7c3ce86090c162e92837c00b00052d7e47088668f4f43242eb47a3919a21621fdc79b0f320fec3a683fb0f361e643d390ab211242d43a787a31a1a036c6d748038f52200a3d1c2f316be06d483783770712093c3cf83850f4617842f48da703f634dc34081d115091e8e0da906f041e20643d188070f3a1e6484390d30df92d7e0da83770712093c17985c90b86155c3cf85cd216e136485185e50476036c6888cf91a1212c43408b5ea23b036c67550a3836a0ddc1c4824f223a1a642eb80db1122428c67587a5042e206c104511d86fe0e24113823b15ae447488fc2171a9544763cf8799223a2b6285bc5e10bd2036c1bf8389044e0e140da81fb0f3e33ac85b8d08a23b2b4c3248acd08022b3a85ad0ab07f6177a844c3fb211242ac2ef508987f61e9c855911d0f361e643a782f30bc6179c85a8db9211236da85ac2f30bd60dfc1c48227036a0ddc12785e7223e)) (q (ReplayFast.packedGroup 6 0x2f441c879b18a60c7c0c2878f06da486c38886e302d203ec535833705022f4205ec79f0f320d9c133826515862c943cc879d0f3e31443c7921b022a02f438a435f8f321e7c05c8b8f11a620e43cd8c53063e06143da879d18a21e3c2e8838b071203f407f8a6b02d20b4c19e836d2436045407380d9186625ac282826704ca1c545618b25017b180c8ba40b990721fd43ee879b0f321e7c629831f030a1ed43ce8c510f1e17441c5838905b22b7c4d387ad0b5e140461e80fd01fe29ac0b4833d06da05cc04480d512d602f43cf879906be02e40b980fd14d502f63cc879f0f3a31443d6850917e6140461e85af0fba2b7c4d382d910721fd43cd8c53063e06143da878f01fa03fc5358169067a0db40b98267017a2b0c01c8c688f5b1e643ce879f18a20b643cd8c530d621e3c46987150fba2b7c4d388811826180c3cc879d0f3e314416c879b18a61ac4145831f0ade06140a687b50f1e17442e485c307160e241c2811501b225ac02b8ba322be2fcc552847b040616ec0c9801321fe000c14a8c25104e131c3d687eb11de054c3b0811b0a5e311a8afc5d10b9a0fc400a839d01f1304e30187990f3a1e7c62882d90f36314c358831f0ade1ed41c4838522be04540c98c690406076c5614adf85b20614286810e8f6b1e6c3cc879f18a61e7462880530f6a269c0c3850d05be2b7c0068c130005488e3ce8799244317fc90748118fc222fc4085203830e480a87dc79d0f3643ea90fc8d70fbd477e2e8838b0712028406b4adf941a15bc8ef8adf021d20ee41d836ca3e30e2c02291f0988f1c842ac8c46a43b178c311521788d219e28f0c18723c121c661980ed171d1ec63d8887090df179431147b580a600343cf87990f36314c3ce8c510ba217241c58003008a011c0248c13232a283453581850ade477c3f587ad10de486c3da921702d247cc07f843f187a0e3c26b8501096e30ca90dc79b0f321e7c629879d18a21abc3588c3301ce2e3a3f9c23f1ad91ed63cd87990f3e314c18f856f030a1e3c2e485c3067a486c0aa87e70fde1ed43d887f311e205bc3b0858d0e42156c623521b867a1e643ce879f18a20b4c3cd8c53063e15bc3c785c90b860484623855b0e420fec3b082b311d2486647a882aa42f1e6c3cc879f18a60c7c2b7838b232a29ac3ce8c510f1e17242e18d1119b604840b38c470ab61c841fd87611ae223a416287b502d220ac16982b298271e6c3cc879f18a601b40358c1312cd45b68b68154984b1e7c3cc85d10b920e2c1c4837f08821024026804f080a311c06a8163232a30944b58a0d14d602340908cbea42b236c909c8890fc541c68388d64a423362411d8d56a39f18248e7424b8f3e1e642fd824b0ce9483e16686fca3bf0c7c0ab4aa58f3e1e64552860523bd2a963cf8799154a2fca8bac389070a45d2581c607160547962e4838b06fe4794079520d8fbe235c44147d1895603ca3d7c7af0fa1482e3d9887aa41323d43f95207813a000a902c5bb10fe1ed43f9816ea32700548c9520382262b7c0ab520191c2232a8fdc38b0396040c05191faa3ff0ab437851fd87160f2408280a523f704c48ca51f98ba20e2c1c483c5007a019404e80d4a3ef1e743cc91aea3eb0b1414251f392ce46cc3168c16a3e3011c8ca50a5822a042260bc79f0f361e6460b90a518a547be0248002a3bf182c56151db8bd206c28eccd8f0846368a552c607154947563ce879b01c6038436951cf803e32328e2c79b0f321e7462a879f18a617442e683f117f2181400e8c8ca37b1e743cd879918aa1b8c620518b8b761c548b78882a14b18ec5954c178f3e1e6431b8c138c7a2c9236ec6dd0bad300e1f783b297bf0e6c5d4d1c503391f563d987d4970b073c6b24b03803632324b3c9670c5a476a556c385040627e60028002934b175c17990a492cf0a8c3ce8799182e1e7c6098967155a181c5d1800f0f3630645c281b10d6217a42f28db892cf064c3cc879d182e1e6c60c879f18261e3c4b38bdf0a12181431c8b0303422e14358831905b21c5446987ab2315259e3cc879b18321e7c60991d90f3227e401c89a5006e259c3ce8c170f36306435891d493f32e8c00787990f3a305c3cd8c1913f21ac43578b851806068452ac0ed0ba20e2c1c48087010a011406b49f99746003c02981930f3a1e6460b879b183217441c5838914aa259c06b8045175227e4042856f063e06845c282d922bf06148af4ba997461e643cd8c190f3e304c03a8ba894ab1e643cd8c190f3e304c8e7879f0f32304c23e826b03122e8c02981930f3a305c3cd8c190f1e2e1418c82d923aa269414a8825104e1eac3d687cd10721fac060836d14aa46f44fc4a5581121e743cd87990716056407191950da629540b38d10a3ab1e743cc8c170a1a0b643cd8c19063206240c98295104a1eac8ea51dd8a1a044a8edc7990f3e304c3cd8ba918310aae2f482ab002606ca8eccb85239f06845d4c63916052e9e2f2879f0f3a17d40f5862497470dfc1c487990f3e304c3cd8c190c7208ac5814b9d8e9e36f25b1c5d716c60fe25ccc39716fb47140cd4adf8fd223b43ee4a938f5e22f20d4c38906fe2a4c0d48005045d2a4e1c4837f000618b40d0803f00ce08aa316c38906fe089a315c62d0bb218aa4f2c8bf109d2686007800292bb005c46ac00b0405214e1c4838507b3) (q (ReplayFast.packedGroup 6 0x35c4b7847d0312275c3ce8c550f1e17342e18377174e0fc462883b91882140487d817f026204ec07d813d141e2f5c37f8c4d0626311c05b9196a1f717ac5d382950f361e64009800300f217441c4838b006a035c4b789d70f3a315405c8a6f02160b3462380b701162dec0e18ac9036206bc30380e7196201bc1db4c51974e180414a87990f3617441c4838b006a035c4b789d70f3a315461583c901fa13ec537808d188f336c66b870719c50a563cd87990026000c03c85d107120e2c01a80d712de26a400e801b17f22b2414a860103d6471462883b921f6070c8fd8c4698a347f4623c0f301e20e748ba8156852b1e643cd85d107120e2c01a80d712de06243ce8c550a1a0b7c08787df11ae1f3c3f18889118201e400d8ac9003a2fe40098003017211f4135878f0b860e141bb82010c060f7c34482950c8e314c12a8b7b21f609042358049194901e601a8079174e179462383df08ed311e03c85f3102213cc4eb8c8f0f3e1e7431281cd18f631446488695237a306688481be902b225c2eb481198fe275c647879b0f3217342e48c8b09b212c461b407993ae323c3cd87990f3a315405c8389070a32343038707159232449108200806b064c3cd87990f3a315405c801900f2475440a8037006a2b244d4860705ba457c0c3850d1022044a40ac07907c201dc8ea801900261e6c3cc879d18aa02e44b788150c0e2b2445ec03913520b7c28691e1052b014c3cd87990ba2172414a8445141e015c60c48158f321e6c4b7818900f201dc8ea801903261e7462a80b90f1e311c3238689117a230c45f88430fc220548af8ac9007247744d4515f85ba078a623c07907d6004c2d981e9022a00ea2d9cdb719ae1e6c3cc838906ee16cc6b240798032004c3cd87990f3a315405c878f07120ddc5fc84790c0a14241eb88511112230423b8cd700f225bc01f826b03d21a246b286470b6709048af407988ee1e6c3cc8bf900260e2c2e8838901aa21bc2d985eb00f121be00985d10b8613cc00183c3078e01242dbc5f908d501e600982d9076601a403c80ef036516ce05c879b0f321e7462a860513ae17342e48d8509b230dc3cd87990722311c60c44778f3e1e742f9886e886f10dc024807e852b0e2c2e4837f052901de00c879b0f321e7462a80b9071617441c485b70b6611f423b896f1832035401b803500f201dc0298ac913522cac50782dd0636480a8eec2df23b9475605c879b0f3209a41358ac9006e25ba8dfccc30f361e6431682171655457e12a8b7aa1f71e6c3cc8c2b01722dec326879b0f3230ac3cf8b7b0cf2023c66c47d391121f4a629c26b08fa0302088c187022131463ce87990be21bea623c069000530f68d28002960725bc5818ac8986736642ab8d090a663132612c0391351275e2e885c923e642e42ec85db0bce275c8f4843e9827135c00a83b497e7001c0014bd18bc22e8e2f885de971f085c69e4a9f808e479a205c40b23e62a7c592c01500052b7e27981049587002c1f083b2953f1744506c5c90889281e2f390fa93e3061c16f850d021e485438a47ef91121fba4f1c5f307e1275e2e885c90bbe179c22249a78c0217cc2fc8d6d0d023592438c871140e27c409689c090e321c45268121179525ae68686811a11253e01680d8923f0a9c14345af873a1112205c40b009a16ba3d9c12d1a351eb63d987f688171eb41c48377123e16bc0ab8409080a102c41282530b920dfc1c5816301721e6c3cc894f141e18e44eb494f871646542e8838901aa02e43cd8799129e18e44b78b7b185601540478c96929f02e43cc8b0d15b2289c58f864d0242343248fc38906fe46cc11748ef87c200fa469c0b90f3a1e645ea8607153d21c6093811f14c921162f385de90731a0405c47dd8f321f744f1482785fe0832412c79f0f321fa62fc86728fbb1e6c3cc8b7b16de46fc59f47b5824e346a3d6c04f0b5d1eae3d5891f00b6253a3d5c05700b2275a2d7c5d10b92110c8f9436787c200f205cc37f0f6a17241c587990f3e02e45068367000e0a560b1829500050d9e2d787b506ce1eac65a436786ce1ed42e4879b0f3a17443d686d309ae11123d6c7990f3e02e450687b50b921eb48ea83670ba203b48f284428f5b1e743cd80e901d61b4a3d5c3670f321e7c2e8838907161ed406c896b0b5e172464780b719b61eac00a84448f571e643cf838b0f6a17241bf80b9141a467c0b143678f6a0e2c3cc879f23e616bc65a85d1071203644b58c8f016e336c1b381568b5f1e643cf80b9141a1e6c629879d18a21abc358887086cf17243da837f07161e643cf80b9141a058c0258389211208ba1afccfd0852326a05ec845073502ee1bf83770c660c2a05cc0b90f561fa405d87990f3e1ed41bf8389017a08bc10d8b2485b317ac1da42958ba217241c4837f009e05ce115844302af305c4b340bd832602e43d588250f361e643cf8c53063e1e7462880bd05462e3a05fc04d000502f635882d9052902ee3cc879f0f36314c18f856f030a055a05cc7990f3e06143ce8c510fba02e44d3850d05be043a05cc7b50f321e7c2e8838b071202e44b5811501b102e63cc879d0f3e31441af8c3d0a0222043fa879b18a615bc0c287b50f1e02e41ae82d302d203ec08a8a6b0b2616ec0b980bf017631a205cc8d30f321e7c05c8b8f0f3a31441af8c3d0a02) (ReplayFast.packedGroup 6 0xfcc2e485c30ab60dfc1c581630f3e1e645bd835f05fe14dc5dc8bc513d22f2c573864900b632ca615c04b008a17743cf879b0f3217ec2fb86790462028c56483fb0e9e1d3465282f30a4610a489a820e95930fcc2e4837f02e61744221879b0b860ddc185855b1592304c6128c2b0e4a1ccc5db4c2b8f3e1e6c604863918193096571873315f5304e1f985c90b86156c2e884431976346c848821b15c604b450d4ac987e617242e1855b0f3e1e6c5bd8ac906be0bfc29b8b85978a18e45e44ac987e617242e1855b0f36082c40d88cd1122300c1fa8ac90a6e2e12601cae70e4e2c725bdc42919752cae5fc838906ee17e41298cd916f6011c6018bf907120fcc2fc837704a633645bd8047197e17242e1837f16552dee1f985d10b922dec2218c970476086c2148acc97f32f94022804717f2300e1fd8b7a97f32f940228047197e17e41f985c90b860dfc1bb8b2b8616156c6728b2b05fe14dc5dc4be587120dfc1154be1a26a08323dac7b517af193c32680b88f6b1e7c3ee86491676278439987b49757343429b8dc49723343417f8dc4970b346c68b8531214e34145038d1092c725544b1809112512dee3008cc6968321c42ff8b338ed6368a595c79907120ddc66c8cbf19ca14dc30085fd04aa338c3b580b90c9a2dba581ccbb0ba217242218429119529763cf879914ba29643258a2c959314dc64d879b0ba217242208cf9084a259c507c72517fd28362ee89d78f361e643a781410e9926a615190fe92df3034604863915f5232e4b3879f0f362ff4460c64915ee18e45ff48bda3e21e7c3cd8b5714b2308c045896900d2019c5fe863d161121ce5a08be50c962f82437c79f0f320e241bb86790ce617ec1264113830a0b6c089484f8d8e177a425c27701a920ae32a83f921d622d2408c59f0f191fde599908d16cd1fae40388af119606ec32986070dd9046608c80f68fc70b04144834b02051f8624385730ba91f7e2ed8c128d131e5c34447db891e03523ddc27704551c2600585e3180516ce2de85c10885161e0b7853924161fda23bc013230d0d6e26484a686670b7c28685bb241a043a159c0cd03e200fa01ac2b3001a42bc01a42b387120dfc159822b02ad0ace2e88a0d006a00540018045009a05ce2e885c907120dfc0b9415188860ec209ec2a323e901e63cf879d0be60f7c90e40778bfa436a01ac077006a46fa03bc79b0f321e741c585d10b860e241bb807900ee0fac06b896f027a05440bf80fd01f62eac37f91bd192202dc14aca9f1971054603c807707d60e2c3cc879b0ba20e2406b896f06ee29bc0458b7b049a1e6c3cc8a6f00f217441c4838b00ee0fac06b896f011a30ac1dc82c5021504f601a8385071201e403b83eb0f321e6c4d485d10716035c4b783df027a204400d8ac903f206d405b879d18aa143416f81890b860ddc162810f1756040c3ed87df02fe23d446b811b10561fac159835b066605445eb8133141d04f63cd87990f3a31544d4850d05be01e403b83eb017217441c4838b01ae25bc23e826b031217cc301878f0b860ddc24984f32342043c62081050fb61f8c0bf88f5111221cc46084e10d12161c3238c4d0a9e11aa09dc00d01ed01de03c879b0f321e7462a80b90276181c564803507120e14101803307c21e643cd803712de475403b80190f3a22f462a413b80f200d43cd879907120e1469e813b135204546468203027a2e14564413b8f361e643ce8c550a1a04ea09ec03513ae36e43cd87990f3a31541c483850c02488c1628dbb03921c241018c25027704f400c8077027504f601a879b0f321e7462a80b9071617441c4838501ae080c581413b8f361e643ce8c5505be275c6dc80351a7a31741e580b90f1e323408991d507c21f8c6c2888911b6204c46087130d121a5432385b30bae06d444a888d03c221f446f884b0ff20e5c31d819a80f31e6c3cc879d18aa02e45fc84790c0a142403c83d7109e22fc3f0813b18ba04f44d482df022504f63cc879b01721e7462a8bf90c0a01e409d8115191904ee3ce879f0be6188c2f183c713ae17342e484f310221364003811501e647e400140798f361e645fc803513ae1e7462a80b90f3e0e2c2e885cd0b920e241c2801901ae25bc0c4826b016e007400f89a91592080c2f983c7078a188c27980fd01fe176c2f18a6f17561364169833d186e01e46548cb5096232ba03cc0b90f361e643ce8c550c0a11e401a85d10b92170c1bf8377001a460c001862d00922cac23585570c8e1d3441e830b06222f5a01ac79b0f321e7462a80b9071617442e485c30712004c01a80d712de01e4001813b17f211dc3028cd7016e32c44379183009230cc6d3413b852a043403c89d70f361e643ce8c550f3e0f2c09e85f30bca0f7c31281cd0276336c66580270f7620d442683990d660a8c5c8413b8f3e04f42f2879d0be618941ef813b07960a54086879b0f32004c00180790ba20e241c5803501ae25bc0c98377016e311c8f88a6f049a022c5bd4c47839a275c3cd87990f3a31541c28377195232d401387bb106a21341cb8399083a1acc0ab9163172104f609d82950f361e64009800300f217441c4838b006a035c4b7879d18aa02e42e6838507e208042f58ac9036206bc30380e719ae0edc05b806f196104ee14a879b0f32004c0018079017217441c4838b006a)))) (q (q (ReplayFast.packedGroup 6 0x1e7c3cd8bab170a2b9a52ec5d9141b00441d949cb97220bfc11d860119e125662fc8dc5047618046bc495786fe0e241158227001e0504001486f8f36259c5db872517651f762118cf88b6f2f3c31d8bb6828317743cf879b0f320e2c2e885c307120dfc1bb886f011217e412985b70e9e1d348cd81410092103c20480d50456055c4ac879b0bba1e642db874d028215340248a0d07f61d3c17985f9182e35b46d7820d0bfe206c6e188cd0d3a424a0a0c5b7141a0fec0a087b38c0235722dbc38910de02241bb85f904a605043cf85d10b921ecc023804f195616dc6ce823f0fba110c5a9821b159d1f765f287b28f6b1e6401a8b6f0e5a2cfa3d9c38910de02241bb85f904a61e7c3cd838b0ba20dfc18587b314ba012406a87b5080a103c300815715d62bdc11f8b3d10de17e42e880890f6629743da860100920e241bb8253080a103c1bf830b071603540ab8af716062bac11f844705120ab45a091028f6b17241bf838b0092058c04483890ba203541bb830b232a094c3cf879b16aa10244e5823f0f6a1f74567895713be2cdc62080551975272e2e4837f0716058c6868b91182e272c50c812115cd2d561bf838b01120e242e880d506ee0c2c8ca82530f3e1e6c0ab8aeb12b308fc5678959166b2d5c31c8b5a92b319244ac808d14612b3e5698649159d2bae2e4837f0716058c5c88cb3182e2b8c4e58057127d29763d9837f06ee0c2c1c4886f011217e4129814119fa16dc6ce8da500a208fc57582ff15ae01b459a47b390de02241c4837f0f66304c2db47b398560dfc1bb830b071621bc0449195071217e4129879b0b9230cc0248163188e1f7462687b514ba2d6c5aa87b3166d31363cd8dc517222caa3dac7dd0f3e1ed43248b6a988f08442fc886f047e08e46e28b911ada08342ff881b1b86233461bc69b212530ce1bf837706160e2443780890bf2094c0a08d9d00a201ac5754c2b8b92170c1c4837f0ab6304e024822a967b2cec31c8b3c9683202c43e87c9012e2d0409687331a352d063cf879b16d618e45b64b038436329257bcaf704722b5c5664af78f3635e46098cf0828321bc044879b0f320e241bb83f3168217e41298c2b008e28340a08c33186e05cc60b823f16062d745ad872516a905ce3cc8af7161905064378089071230ac0238a0d06ee0fcc2fc825316821e6c0a08c3302e630dc57b8c171606310411f8b36988308143938b5a95ef17441f985c908861e7c57b8b09159e192c5644c379856011c2e883f30b92110c1c4886f01120ddc2fc8253089a30dc5648c1704722b32619cc2b17cb011c5f24c2b90de17e45a085dd0f361e6461583fb0e9e1d341798523186e0ffc42e887d103e083c11f8c32986f1134619c6011ad930ae1c4808906ee094c1f985c90b860dfc185855b185630cc59b8bb9047e2eaa619c3f30b92170c2ad838b011246542268bab148a024459c4c2b87e617242e1855b071602248ca879b0f322e4411f844d14ba2d745ad8b550f671c9c3d9486f8f361e641c585c90b860dfc1bb886f168230cc022804b009a02940b18cab19fa18046ae83fb0616156c6d28c37185621c261bcc33008a2f92619c86f168217743cd879907120dfc1bb8cd10092013c202840f192e32fc3a6822b19ca0c2c0ab8c2b8436304e17f8c030e4a2ba25a0c0010bb21e7c2e885c907e616dc022804b014a029c30083bb17ca110c46083b307f6355c65289a7084a086c57e4a0f8852086c5f048c187e617241bf81730ba2110c3cf879b0b860ddc185855b141e23045a08bcb176b2ed45fcc639176d2f2e1f9835f0a6e2dea5a0c79f0f362e12460ca0f0ba20fcc2e484430f3608144608b510e4e304a507c3f30b92170c2ad879b141e0d7c5bd85371805283e1f985c90b86156c2e88443184a304a460c3f306be0bfc5bd45b78ba2170c2db486f8bba1e7c3ce879b0f32283c4378045009601346558bcb043623046ce8b4107f61d3c6ae82f30bea17fc1068d991b46206c34088cd01722c8444886db0bad2f2e026804b008a17742ec879b0f320e241bf8211044a23045a083fb0e9e357417985ff041a433c6d1881b212e367a5a0c04d1b3a012c67e85c906fe0e2c02281630f32170c1c483770616156c6d28aeb049e028c5a04aeb99fa369417f85c90b86156c3cd8aeb0ed6368c2ff8d5d04762cae59c872516792bae3cc80b90fba19345de48c199fa1e7c3cc837f06ee17ec33c8d5d04620fec1858da505fe083c871881890df283c2ee879f0f361e641c585d10b920e241bf837710de094c66c8cd10092013c06a8c9702c62cac10d8bcb15d61d34204815711822bf2575ccbf0f320dfc1bb8ce506160bfc5658aeb0c9e2b925e5c79f0f321eac56b864f0c962c22595c37f00920e241154a0f8bba1e7c3cd87990ba217241f98bf9165601142218c2b141e1d3c3a682f30a462f2c4b383fd10ba21f440f820d041e305c327864b17f9305e10d8cb297970e241bb8bcb0c02093a5e5cac907e62f2c0b98ad70c9e18f48644bfb83d206ba5e5c79f041a207c43e885d07fe305c324864f15a52b262148cb2941f30ac2e4837f0716011402581630ba20fcc22185c307120ddc185855b1796259c5fd8bab141e1ed4327824f014617fc5644a0f8f3617441f985c90886259c5078b0297f7259c3cf8c0917662fec3248b909797) (ReplayFast.packedGroup 6 0x35d46bc876b14ff02e45bc86071515201e47380730c0217e43f983d909b602241bb838904aa17f42f985dd0f361e6422383bb10b235946dd86e3055a07044068807106a238445b88190cb244a43b582f31739239e03986010bf21fcc0448377071209542f981410ba217346db8859000600545db482185021b421ecc601071217cc0a0838507b2208241cc55307f5208603986010bf21fcc0448377071209542fe85f3028217743cd87990b92170c54183bf077a21646b28db71b76369c34e8a7f089a366420d88210e9e15641448003020220e2410c52305e62a1c8948553104236f441a876b11ce1cea53fc5fd0be636ec2fc8db70c023594039808906ee0e2412a85dd0f361e6453f8b5c950701cc044860106ee0e242fc82550bfa17cc2ee879b0f322da45418d651b6e36ec53fc76b14fe36f242cc79d10b130ae2a9874c985307348834c138f3a304a543c37f06ee0fec1854a7f93961d3a42cc85916822a1c3028a7e98272564550cab90c0a2a8259ac79f0f362cd25fbc6cf1b811fce11c87f290a705044294be585460a1a5dec2a305092eee21190f08ff3067c33dc5d70cf61fe25dbc00707e12ece14586d097571ff40cd4b97972e475c6824b978a6a14c467e4abd8f3a1e6405c8c4b0c0e2af25cac79f0f3602e4622872717892e163578aae91231a5c3ac85d70e7244f444848738f3e1e644394b67919a22c2471c69b0ed6238a5b2d075108d2d568dc839a968b368c3b58156960717242e1855b0f3e1e6c6ce8bab159225ba55bc3cb039a18aa552cd091b3214dc1ff48e38e7642544714a8581ce041a014c00d071617441c4802892b31e7c3ce8be71886182c55b48598f3e1e7454241c598522d643258c2080e717f430087990bba1e6c039874f07120ddc55285f9049e2d1418483fb19e235d458187990bba1e6c3a7830907f617cc6b2874d0a4605042ec879d0a9a35744298959088e07141ff828110b21b44466909b1ae125660a080030be617442e680af09e612941e1802d074a0fc20e2c7990bba1e6c3a685230e9e0bcc3cf879d088e0eec1df90b712b21fac32586e903892d164e58d6c9607036c6b04af7888e08c433c4aa58f3217743cd80730e9e331c4e5c30907f51fde3cf879d0f36272a3f5c79d0f3202e455287f70c122fda0e2c6e1187101ce30080730bf207141c48377049e17cc2fe8af719ca336466b8cc719c62d1411d869b0ed60ab458187ea95ef05042ee845d15ee106a5a2c5fd0be61e743cc8cd919ae331c671823b0ed61b8c05c8b79077a18145a44a838f3e1e745414b418c0e18245a24a8596e22a143058b4280e70dfc1bb830b165e01ca59ec69f1b652a0e5b38a830c0e2d92039c07306fe0ddc1858b3385920a22546c23b1655253e5eb879f0f322eec3258bbc80e70e241bb85f9049e0dfc18581c50f3201cc6728cd9151a32fa039c1410bba0e2c2e885c90b860e2422e841b082e02bc2ac84f300060f0c039894e965f0b141444aeb90421cec41a88e6952302e401a8a8f8c6e259a546c2ff198e338c11d876b167d224e44985d6805300a406c49598f3e1e744ac9087172a181c5cb49598f3e1e745478a910c0a2a3241cc14115d60a1a0e2c5f9038a36946ce89590bea17fc6cc88391b452b1e179828892b317f42fc8d9d1aba08ec1c48377049e36940a0879d0f32368c3b580b916f217cc5a08d98838b17f40e2485d8e4e1c9485b47f78f3a1e645528ac6838b18040e247b58ed6196206fc0df02051b8e3ce87990dc507160e285f9166617cc3da46e38fee1b8c37086df165d1b8e3cc879d0fee05a43718b68903705d405947b58bf20e241bb824f167a206c42e869b0f6a2564179909e9683181c4298a8a90bb17e41c48377049e2cf440d8dc30f6a2564179820f103e21f442e90bd0a62422c6d947b596aa216442e88cd10fa224440f87b5041d22be47088ae903717e41c48377049e2cf48388b41103620e63b58838903705040018b4107120ddc1278c37119a206c42c8b5512b20bcc1068c17042e003c6a24b558a462bdc5a9c44707fd2d066e1823b1ae92cf62f98dc51af208ec6e585d90f3a1e6c1c4838506fe0ddc6de8b3d12b20bcc107881b119a1ff444890a71b921b448d9828b220a353a59ecdbd1af208ec2918af7088e0ffc42b88e1115e45e257bc141016604fc57b4b3399ca3364671876b017217cc3408cd69663371c6d98a071b1d2bde0a08af6965744240e04b0391c2223e44785d695ef0a1c0ba800315d703a40a149cb989e2b043058bf0934f1ccc396803492b305040ba814a8f6b175c398c7310e5600d23d9d1b51b7507163d985c90b86156c1bf837706161e6c2fc89591b4a33f417f89a71b32071459587b4838b36741c48377049e07142ff8b3311a5269e6ce838906ee17d42f8824f134e368a4acc9590bf217242e1855b06fe0ddc185879f071217cc30085fd049e1ed4626876b1b76345c34082ff15ed269e3b587b492b317e46e2837f06ee0c2c3cf838912b217cc3008dbd049e1a0459d49598bf2371468d85c90b86156c3cf879d07120ddc2f986010bfa36f41278dcb0d022dac05c8b71025a1b7c3708a3116ca04045984957883a0ff23d9c5f912ae367411d87b292af17e42e485c30ab60dfc1bb830b0f3e255c4ac89cb15d608ec30089a719e22bde29b8bc495d7)) (q (ReplayFast.packedGroup 6 0xa9c8af51638dd6183c3b4867f0c76458c33952398bf6072c0e382ad0de21da433e8675090648e291ec6ef055a07240e686130c1e0f2c31d923ba2c60f1247bc6f10dde1e4419c870d060220b4417908d11ee16c43bc523984fa45f291bd093213a48dc1188b2f041d48de2fd91f4a46b21148df8e8aa3ff1da48ff52338dda31363078769189948c642283e11c1148be0ed819aa45b21141f08ddea4570ab40e55229842e424c84e820b0462223487c85fb245145de2119177073548a60e39227839a066a912c0db1efd488622383c8a3bb427487c91dca43b1f0440f521b878a48561e58396a14f082c1fc86430462429a906c1cb039208c40e69202a417111c1e25203841647f688b819aa3f71d8c3a951f9846219fc33b51f789560ec28fac2c503952cbe1798b2ea3e7108c879d0f307f147c616291b6a3cb212444a8644a3bb066c10591d7839a475611881c6a38b3a1c8dfc011230546f6383888f24021bba888c62f0bf244ea0afc15f22ea44448a7c0db1ea544462eb91c30c5e036c8a79110a36b0ab45de51118c5e17e489d85df1eaa17ac8888f4aa29f036c2118f4b0bd6453a343c6870426190a8cdc5eb076d466640d8a8b04620bcc1075197854a457a8cac6ef231f0ab48db51878dd618343b4867f0ce545de24a83fca2eb0a8c8af5171843610a432248f58e0e1adc31b860c82bf23d42eb90eb111e480446f8f9b02be036c79c415f861246dc8af82ad02be1bbc38382a71f39057e26d815f1cfe17e421483c922c7111c1fc48f591be23d28afc309050d44d600b81b291eb3e641518287061223d287fc04702b2052287dc42907f1438e33b867f0c8533b6007918296a71da437549f1a36e33b247ac0db1ea123be10688bf85e622fa476c62f0bf2314433e852316a5238614587f891bf085c466d093213a08343fc88c785e623161458286917f0a1c459c28b033d229e0ac800d01f1226e54988809113148c85e45878306161a43ec339231d0cce0c383328227141c0894119800e046243cc79513e1210e00588ee8c431e7431047158f2a1c52389c7950e2505560c2815482a706140a947778f221dda3bcc7910ef11dd63c887748e231e5438840c583120312060c1890181043e0c3810e8ec31e4c3b04829908620a23f8c8430fe121464448878906b222442847c3906a1f0a3e0c87d0f811ee643e87b890c722fc43147d991da1f6243bc8ed10ed20be476882e81bb23d406e48999166231a44ac8cd114d1efe46687be9117238444d47b791c21eda442c8df1189220e46f88988baf22542eb45bb911616ea440c8850b7521fe44185ba907f22042dd47d790fe16ea1b6c83f06d903763eb80dc8fb31f6406e416d830605b20b7c18302dd05c60c181708187062406148118f32204228ec79d0a39212e0c8884a8fb706443ed4437802210da16cc01705b10ace00482b298a7062462950db8316466a867c2e9233143265eb90c881b3064406c40d38322034a06bc19101ad03560c880d482c706340b146918f3e1a42347c79f0d1d41b63cb906c8ecf1e6c3b3471f8f3a1c7a3c6c7990f191c763ce871c8e371e7438d47198f3a1c620bfc18b02fd1e2e3cc878a8f131e643c447878f321e1a3c2c7990f091d963cd876491af17e433b83c10cfe0f2c306480f91ae203a85ec7570ea5429e33f84470ced21061b685bb22e221020afc0471a46347c26d85f907920f1c223846507fe0fe4291842302923e4c0af9176a12f074484ac217186542460db819a906f0db4180882d106d423641b836ca10f0db44218840a0ff05d405650718bf211a41e44cf9808a031c0404c518c5e1d52626c67f0ce9312e234881a916307440df481b8096206a12bc5d720fe22c2128c25106e6095a5d0c423072d2e7e255839882d31e6c0b48ba10e4a2e7a411c8f51045311e3b58da4988300342224b3d8d362cf2619c67b0335223644685d698571d3429187a6976f1a8c3558b8a817b237c05e4b9d837e0ab41424b6980e647da5aec7591b712d6606f8144958f10741fc4aa380e6177a545c1752361239600291828f931e6c3cc8c2a8f6712c41cc46dd90fa1f221ecc2a3054e17b20a0c69b102901ce36e860102820e241bb8073011209341ec85dd0bf217cc2fe87f31aca36ec8d188e50f6636f2541c2ad158d0506301838906ee01cc044824d07b205042e885cd0bf21fcc42c83bd000612941d28bb695031e743cd8bf50e4a2fa21c5c38b0ba20e2406b800501a920363038aa28f670ab40e0880d106a1eca53fc7070ddd239e0eb81be91cb0f6444bc4f30dc51ece44b87b2919f22cc467485391662392403c00301ca04121ecc3d90dbb18042f9885287b301cc30085f90fe60f640448377071209542fe85f302821774473880714fe1b746dd8a81089a368c20d883915051b762f986010bfa01cc0448377071217e412a83d90fe6239c40386dd14ff1e743cc8d651aea2a045ae8a7e9507201c47380730c0217e43f9808906ee0e2412a85fd0be605042ee85d10b922a0c36e8dbb10b22a042268da3082e000c8d283a108892a063cf879d15022d643038b568dbb201c47380730c0217e43f983d909b602241bb838904aa1e743cc86e3055a440c4068835112e2a2c5ae86dd16f12d763cf879d0dbe19245b84a8b8f3a1e645ae86df16b12a0e3ce87991aca) (q (ReplayFast.packedGroup 6 0xe5c23cc3fd0336190c25684af08de41b4296889a85eb0cd487c90d71146067c0cd83970c860c3c16a825d08f220f20eec2d303ba348424a82f483ab1a0444785d7212622bc875909d112a194c1fe820f0c7e1da429182f30eae1d420e9c88f2126441c83a909d03a6082c10c81d49a73223c849888b115e427444a83d491ef1ea4105483180160f841da47b187b60f1224ac49504760e3c390888f0bae424c45790eb213a225406d820f05e608f41fc83fd088e113429184b70d020a442dcc5f307be0f1225bc63f0ca61d5c3b4875085233d045458ee6847b08ec849909d04160864109820f0bae21b406d888d110a223c4579075084e18ec31e8655047a194c1fa8791093e441c0e08301059e1b844198831105a1ec48ae908d052216e435c84b6892b136c11d888f0bae424c83a88af21d64274105821304324a2c26f84dd11ee1e5c34086830c7634e424a83fc91ef194c37481c085eb0bd469080db0bae43ac47b85f30bc60f7c1e284471a870fe420e84290766004474448f79e86424c44a909d111e48043908fc7236e46fc1568e89043610a48b8820d0d0e23da17acd211a7e350c26d84dd09be223c2eb909320ea43ac84e8895232a3a24008918321ca3d0c7748533047244a41fe91070382082c17a8427083e098c947519588524a041fc85dd244145960e7819a9a43085c849909d041608ec44690f90bae43ac06d88f50be6178c1ef83c5088e0fe420e842915860ecc008819b039e377247ac21721264274105823b111a43e4447907511ea490a68ec23f041515b6005916483bb0b4c46f8f9b25360e3c2eb90eb01b63ce40ee8f990be60f7c1e2844707f210a48df8e7e83bb0b4c7cd85d721d64a7406d8f392126225484e888f240222bc4458d211a3a1a0411e91950ada0f54109821907f20ff4224852503b94a76296844b07fd46563859194a537348468e838f09b6137426f928b1f32223c2eb9093111622bc875909d112a0f546a9528b8be64a2a1eac6810ada08f4109821907a9354e1fc83fd088e113429185331aa63b7a1eac42707a908f611e87730ca515b6340820d041619043218335046a15b418a83d5883e077642088810e1a2794306860f03ba0f5294cc011076d495e1fc864d0c8527c6383860c892b149494781c085a7125416989f124ad4a5e107929585e6434292bd257245b424c84e922d041d495e92b8239046217bc3179293078a19dc30a85dea527111c23492891dc14a4611c81c083ab109c20f928f038206fc11b81d510814a3e15882af1081495e10b888f0bae424c446920121d6427487c820d04160bcc92b823111da1da4848d0910de1495e26d9256a51b00541d94863889e218c440528b87be0f1a6a9d1991e7127c68a0849485a7354c24a85ef05a627c41e28447251245047c9528988462d8a8a0c62f22ed27c61e583df1f2620be8dc8ba085a7085c44785d72126223490090eb213a225487c80db041a082c8a082f3046223b43b486f10dd60b4c15683350e42067c0cd830f04ba0c044f8882ea50f178c00891650766143c2bc85d4a3e7144c38d482f905e45ea45dd06d0ec223ac45d51778bde4a126a9c49509ba137c26d85ef078e46a41e583df088e175c849888d23e6470c875909d112a43e410b83ff07f245dc106820b2282067c0cd8525083e354c187833504ba0b5442052858bc6177a941c115000e0102920c5331e9547ce8f98f92a1bb43741fc44958c8e12540af5235a12608e484e820aa46308e453fc1cf220d125692085d721d618bc849909d112a4a044479075111a43e447a849514fe036c90085f90bbe17b491a8e6b001a0a9c0018287008a48c291ad1b722be0c2415686c90de21da43a74a7f89b618bc2fc91a90bbe111c2f683ff07f2148c29984231e76457c18486c90ea5125644790752126427444690f911ea18bc2eb90eb112a4a04900849501b617e44228a7f1e8a39ac38386ef055a439414492319d960bcc8944a7fa36e0ab453f9234892b223c849909d111a43e431785d721d62254940888511161252916ca83165523d60e88217116206641068283855a0a2c1798282892b136c31785f9078e46a442283cb088e0ffc1fc8533092a23d49168f45249248c2916d1bf246a4924916527d8736125c1fe52418bf2175c849888d238643ac84e90f924fa4a0c1e283cb01b62e847d38f5f042e4902941c44708d20fe42118fa724f63c1293ec62f0bae43ac849909d112a4a0444690f901b649f2940c21b085249d493fc52307f949f693e8f411cea085c105823921ca3b5293ed15f051646fc8548e86a4f7085c93cc239041549de8728e76a4eb083432282f3217949ce211927187f249be223926d878a49ae1e58ba0a4d310a42118ced1d4d23de18a88f6a4cf005c932c41d09ae466a92fc0170bd6084492f9263839a06ba930c5fb0dde458c15681cd0391452e317914aa4bf107431d83b30796184292ec0170bd610748cd83b309560f2c47a525b83d206b292cc7070d75495e8d484470935495609e9236860b0c1414352538a6643c2928c44716c544d62f59134a49f148407b524d85e60832925c5fb048a07940e3449b89360ffa923c0b700c148de91b9246a493085c9175247a48a036c8f88f42a48b424c84e8217165f2cbc10652439efe49060cf828b22bd313662686eaa47f) (ReplayFast.packedGroup 6 0x17ec919823104164984914c4db0ac346a41e3844707960fe431d860c83331c8410b92290332158480e41dd879607345cc4199a452085c0cc81dd209d066610b888d21f2424c84e820b04620834179923b0bb2071c0e68287051606620eec5f503b948ee849888d0f4643e49248e470c022b0c1f0841d247548ce2fd81c7039607341569232a3ef1e943fe51878ed20ab43764dd1842e07724abc2c5241910f68e1843c8b6701148f3451b894e0ebc2918956819f327c0e681d71ba2002c020803f07660ed428d80cf0af216cc2ea4e1984724a548944d438c5e4a02476c4231177424c2eb87a32386161e1fe84df8a4610f2158c8df03a60ac421192890bae111c8e183bd1f7e0e5c1e584f3078510f625384ab07350ef621185f924350ac645d88df23ee424c84e87a3112a0ac47d48d411a8a137c2ec85dd25023a240088587077a29741da83c3087a10ec25c87c789da17521decd451a820f741ed83bd1aa612a22c3c5d9088e0eec6a144dfa342111c1ff8523232a0ee425442b183a61c842fc84df2342223c83a90930f4642743e3844725260fe41ff82392252109c0e08097056204b42c6858689bf424c3d185f923f617e48ca90930f46427444a862f250217e4942841d247a223c900888b07960f8426f83c909b6461c38388ed0c7618440eb8e191ba2179c262929891db17e4317888f2402222c84987a3213a083410582f3046223b43b486770cfe1bc40db861089bf111c1dc84dea47b18bc8d18d3b1d0e00441d883dd07b6354c84551f783a63e940e98fbf0bf218bc849888f0f46222c90091f707f2111c1e283c907960f7c26d8fbd230e1c1c4228fc0a3ef074c20e84291d0a00448fb92378bc648861ef83b2a3ef074c2148e85002210744468885111e222c849909d1f7e17e43178fbd108a3f0438392210c7618f430686b7079647da910c20b047247168728ee49177237c0e98f971f3622ec8e28f92a4374a242eb84472386486a8ffc551094d471621185f9238a47ee1fc91dd888e46828e2c5f910aa435c935919589e60f1a261c4c3094d22ee0e98f971a46347c31791771f32424c3d1909d112a4a0473f8011111e480444585f9117646541fc8447078a0f241e583dd07b6136c27691870baa1c1c25f843d1f3a179c1db51959a3e348c20e863b07620f2c30687071f3a179c26283b6876317e41e28465076122ee0e98f971a46347c31791771f32424c3d1909d112a4a0473f8011111e480444585f9041a082c85382f304621074476877f07620f2c1ee83db0baa354c8fd84a91f3a136c1dc8707230d0ec62fc83b1078a12fc25c84550ba9158621190930bae22343d18895238643e41fe86450c860e5c1cd819f0336158418c86b51175457626d84a8a12345946f74fc98c5e3f1e2f785de9ad71da486a86f09acf228c4464d538a7e151c2ea4d49870e0df40c68191044e021a563c447158e0eca1b7c7530ece0dbc3c64d479fb208e47814d21898e129247ac4c50949137e1ff85230951074e0e984df1137424c2eb87a3238649f2148c3cb0789074e14888df03a5137e46f82910846074e26f91f103a520f6300842305a6424c447909d0f4622545b3888b24024a7491e870b07a9137e06d8f3a8523074c14885f507be0f1422384df16c520b6311852d89061a4226fc5e30937107494642918936086c29680db03a6180414888df21261e8c1fc8447078a0f2c26f888f11161a040ea91d70c21126e24d852d03a61804256452d8936074c3008291071e237c2149093111e0b4c3d1888b24024a7406d84df247a1e543858d3919ce46fc64e44dfa38a3d0226ec6010e0e48f2169d093111e42743d188952402082c106823105e6072c15686f10ed2193c32582d307fd126e0e9860109b60f2422390930f46126a257cfc91a8e352469c44ad911e175c849920121d6427444a83fd04160834322852304620bcc3ab81cb23fe1d4217ac62f10890b4e29187510eae1902157c6810c210a4691b81d2848b17d412281ed038d084e2f085de83bb424c8ee888c83a7074c0ee82f5095a1c8416984af0476075414880db111e175c84988af240243ac84e889507fa0fe4105820f0a46084c10d821905e612dc3cb86490de20ac41578301105a423467390ff19390a4626d823b0bae424c875909d07fa0fe410785230a66111c22682f3079217cc14841d385ea1c8416981dd095a12bc211823d08463494694823b09b6137426f8d391f4e17cc1e383eb03a63842257cfa908464a242eb9093088e43ac84e83fd0a4614cc7a184af0416083c10d82f321fe3a22257c23923323ba2256c2f5042e223c2eb9093111a4804875909d112a43e4105820d05e612b41fe86450a461d5c3a8876921220bd42eb90eb095a0fe41fe8533088e0b4c26d88f50be60f22256c21705ea424c84e820b047608e4118888d21f245942eb90eb03ba0b4c21484231d4e3c1c7198045018e02bc055844707fe14cc0ba8f6085eb077416982f51f363e4c21185d7212643ac84e8d52892b190c31f82190ec10bd60ee82d3042e0bd42eb909321d6427444a820b24ae108c2148e9108f3036c54f8f4a85eb085c6b5815f1ace3f743018423092a11e410582f5111911e6211881f102e470c87590f911460e6c1cb847907f112562118217041a43b440f8817238643ac87c88a30736))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc3c683090ea9434606590d10012223c83a923aa4df17e42ee80cb002e467c868d093213a1e8c44a928121a1312e11c8231189649bc94e923d01b63d8294ec0cb251a49dc849888f0f46036c83a888b07f23dfc22383c507960f8470381d7037e184c15687071f0e4a6e1528284a4ef10a406d9276a51b036c76b526f819644449379297251a108c94490930bae111c3d191c3078a0ff41e58533072612c476c52978c5e11a41e283c90cee1444349848d07e209f413f8009007603f4058528d81b63b3a937c0cb222218bc85380170bd610741d9926b0cee11a4447888d01b6222c4428d28a4d7005c2f5869304fa09e40d74d299daa497476c4c4b847234a491e82310196312c783804b2111312e0658c4b0bae424c875909d112a350c919cced1cb934a611c82310196005c694923324cf424c44787a320ea0fe422383c507c2467c91dcf251be6075c8c781bea467005c11c888f111a222c4429267233e47ee792925d1e5943468c18e649a4b005c20e919b09ae3492694c0cb0c5e34a4853c0170bd6424c84e87a3112a0fe4853844704220f1433b81af1a7309f43494d2988524444447888d11162214692d089153e012c733925d1cc5327e0a68062958f206c7a548f78852108c7488ef1105b003c857474384360182347c7430dad146e1e584db078d12be10d924683a708ec94b419991ee217a067c3f90c761952065c0cf019618040e9819921261e8c8fd9093213a082c5b3863b23ba1952067c0cb0c0208c40e582ad0332424c44787a32402146c0cc80cb0c0208c40e381cd019e074c46f84231a52349c6958d2507a2021c7d343d18846223c445909316ce1a04157860f079614241e28d39088e1dc432840cf91be0664849909d0f460f44105821b095e0fe40ea8447089a16e406744af8332424c84e83d10416086c447920111162d9c3d1838f019618040e988df0c7619543298447089611343c885b9078a0f241e583dd07b6136c067860d09ba1c2c2578d39140e13140c0923a87a30664447920121261e8c06586010462072c15683d10a370fe427ec4470c9e0f2426d86f087a31b640e980cb0c02066484987a30462071c0e581cd047e223c4458b67071e237c323842907a2180c34082af0c1e0f2c2848707078a111c1ff86510a461dc425384c5095d0f4606785e307be4a2c2dc851b0942180425384a9097213141dc927d019e178c0f6882c819f3b9c8728e868197074c84987a301960ff4291908a8197032c0cc909316ce42740e988df08463e4c6938d2b0476082c31d8655089611340678fa7076317cc04340cf884634946948429111e222c69c870b0c1a0f441d88e1081970664447907521261e8c84e88df0196083c17980cf07f2075422385b921a23e62067c19921264274065820b04362d9c0e988df0c8e107431d86550ca6111c225844d07ea1e44563868f0b72237c8728e8711be074c8728ca1193a327c1c78199111e222c1f98d3909fa1c2c919860f07b6033c52ec5d907891a3e1288cc11cb2330c52e83df07ba0f6c3478d5316d548ce94f84bf2535297652e83c4958f06648498b6701964274105863b0caa113446f8ac71dbd032e0cc9093112a1e8c0e988df046208ec11f8edf1a46347c56383f907fa495c22385230436129c73f84bf09724314065929a958f10a48728e7e8adb1ea445b41d391be074c2b68f970c02175c8e18ac71f4a47169379288958f0664447888b21262d9c3d1909d11be074c2b68f970c0234c469a838f238a082c10d8e8500222b1c7de868103aa1954223844b078a34e41e5870b0c1947161c78199111e480444590930f46237c0e9856d1f2e18046988d350462071c0e581cd055a471426d82d30dde1bc410d864f0ee23a141fc8011158e3ef43858d38a38b4a2c1e38fbd07960aba2b6c1990476237c0e985d7238615b47d28423251207542238fbd1a9317cc936456d91be074c0cc823b2106082c10d8e85041e0bcc44790750ada47126a0c5f3078915b686a91028753148c89f42b187de15b20ccc3a911be06641588601247a3ea43008d451a82424c3d184c7094e4a7c29183db24160ffa363c57b0ecd021e27991a1078e120404343b19d0242c477043ad8e0e48ca1d4c2b10332237c84985d70f46470c1d483ad0bf649841d884ab215a4a8a1d8c4a72542148c87443ad856217ec0cc862f0bbe0ea42f6888f2402424c3d1909d24d61b1c946875309520bcc26d820f046248e21d4c2b10bf6066431785df212642743d188951a86237c94e84bf09720ea41d683a3251a0f146a483b0a53b4a7431784a70a460ff41ff841d088e20941e2929f074e35266a48c9ea54717ec930862f250a349c69584f3010f0f1c25483e71aa5020e043800101054a866938d2b253f129c25284e31aa54a7622a87b0a537354c2ea929989da12a294ac5a50f1920463a9874f06a62042949c7550e9a0c9c3b3528f865a1d9a946c52309420ffc22391a8a4fb0b9c38d526b89e61292930c45507c60f12921c523094d4676223845507720ffc1f885230a2e128a1d8c4550c5e0ec48ce879b0e9948ee6a984a683330ac40e981991f7e17ec91d8fa5247b175c94491c324dd48ee31785fb03a621147e09093213a1e8c44a8d431d0a004491d8fbd158f178c1ef8ac7078948ee383888f2402222c84987a3213a) (ReplayFast.packedGroup 6 0xaae065862f2276137411c888f2402222c84987a3213a08c44168dd31e121c1c15582f3041a158426d8c4d036e1bba6e9c4692341137684987a3213a22546a185d7238608c4416862f0196137400780091ba617ec0e381a70bbd374e74892771ba513762fc84dca187430c00144dd8bae470c84987a309ba108c94483fd088e148c25384ab07260f2c35c50c39d22011477844dd8196430c11880cb0c5e424c3d1909d111e4804445882d09ba3f7c38382ab05e60834279856085570aac8c38288a24f467c8c18e5ca187424c84e8dad8bd236b269cc15f1a72032c009882d0472424c84e87a3112a350c2eb91c320ae161e2118586a0af3a948578f049a7308c40af882d0c5e032c888888f2402175c8e19093112a1e8c2fc84dd1fb63ff42119289088e19f433b91a90d721da433f84db079618fc37586af072513762fc81c7247207a426e84db233a0f1a26ec6771a721ae2155c62f0cfa19d43aa874f08aa14fc8be837b0ecd032686c90c501920802122c0170bd6449a0bbc2970719057e065817702be0914155904f0bca415c7f99093213a082c61484dca0af17940f5908109bb084410d81af001e3ada155c24502be05dc0659093111a42743d188850416083c108821b05e63adc00782ab1fe6415c80e842307fa148c61484dca0af003c2f590e88557032c122815f02ee424c84e820b04363adc007820f05e6084444688850bae470c3d182ab203a108c93b83fd1c8e148c0f484dd835e06b42ed85e905161d4c82b875722d50aae84987a3111e222c92f83f9088e084490086010792136c26e82ab20ad429e00981ae8d7317e41e24245a18618bc0af80cb105a1ae42f285ef22c609140f58ba7214e08628b1c5ef247a3f62682d1c324d91ae6416815f02ee032c35c81cd21264274105916303d217ec44792011116175c8e190930f4644448e28d05203e49dc7244d058bf634128e2c5d72386471480d5163911e480444590930f463fc47ec9289088e18bc2fc911123523fd426d91628d7320b40af81770196424c2eb909d0f4622548e1820b041e350c10882f30d72222600780091d6a376493b8ea28d732234442888f240218bc0d781ad0bb217a414586b9038e0724156888924771d543a78575251d22263b486710de2136c8d446b99fe23fd47ec870708461ae444490f0a453086c1054d0589ba1c1c9144caf995e32b41c64d019a0a34041c65199889e218434451598c5e09248ac517f8e0e184a0afc15f218705dc916415f82ee057c0659093213a082c10880130bca430a8b5c7070d7143a661490e8a2c71c1c8b1514b891245f2874c1af04224202853c2490392084c00990a6a1a3086c84050a7836206bc1708329071a063c2e5818d0b9e1364079429d853a0c120afd25502bd17d6211889a843317d410c4dad854a4a7243ac8750a7136ae0659093213a0a8c6d4c0170bd64a725a9d0d91c41235e8c18eb48e1b45d40654585a3860e5a294c53321d10c3610890c282ef08c406583f302ee17cc10c8529061a36ac6d78ff304723c742c2923d203916162f280170b724a2c1ef845708ce0b641d992870af2110a294c0cb046205dc2f98219061a14a42c282390e19218e24183c48e1b14a42f990930bae42743d191c301b61c341fc83fd088e148c1e283cb17423c1c8cc8f608e1b036c21192691ec116162f9923d1fb914a62f283f3002e16e494583df0b460b641d98579095b11fc1d6c44321ca11aa186c0cb057f17947e4421983d6071a0bbc23102ee0eb482790930bae42743d18895238608647f982391e3a0afc80e9289088e2e841e583cd078a391c2ee90d925023ada15fc177075a08647f982391e3a424c44a87a3213a08c406585eb002e0afc1fe83f90a46111c18685dd250249d491d8eb6861b424c3d183f9088e1624447888b1b5a413c6d492671eee0f1429483cb07c2391c0eb86130c221c2c2388862857f10a48728eb6843305dc1d68dad209e36a411880cb0c02071c0e581cd03ca079c10c8423057e407210cc6010462072c15681c7039a223c900888b212622543d1872107fa0fe43438589088e0f141e483cb09b6184c25686f10e1a08641a1916b0ef10afe00b85eb111a2214447888b212642746d78dad1b5236ac20e8427083e497492f919b0766415c106851709a20f2c1ed83350baa184c30885850e1a1c2c1308841061a0afc8bf43ad8462032c31785f92222223c4459201075a06d411c90a7252e351c78d8f1f25121c1c22388d70cfa136c5a950a7911a2214447888b0bf217ac00b90a7083a0ecc935867708d2312e78d925d1e3d0eb60659111111e480444585d72386424c44a85f90c5e20b41d684232512111c1e283c90cee19f41e584db0cfe1da41c986eb247218fc3578ff4905b032c2fc914a875b3f6480d83ad203d05de11880cb21a249540af8239189617642ee817724de20b492990930bae42743d1889523860ff41fc92810a66111c7bf8f611cee43647039277879a2e82929d2531dad20b621484231e0e20b4753526fa4aa032c946927724dd4a760d9828704224932937c017212642743d1889501b60ff41fc92810a46111c73b92752477431486c80c9042206bc0d982e90401434692a85f91896057a0bbc5f90bba08e4065926f24d2434402582310db2424c3d183fd07f2148c22380b302f2)) (q (ReplayFast.packedGroup 6 0x2d4c74a483d911e222c2eb91c3212614e45b38895213a032c80d8d7f1afa3f6478186810476012c32a81d50416112c20e842907aa084475188890e161c36040860f018e075c71746c78c0213f4118922a85a700248cf41d38196128c0e982d300261b1c10d815f212614e45b387a30c021c3406784470792136c06d883d03aa39d48578ed4907b108c7af8cf319ee20f2386c601111e480484987a30462071c0e581cd055a13f41fc863b0846424c5b387a307fe194429987911ebe33cc1e846c7a126427459742d38196128c0e9801302be223c90090930a722d9c44a87a3213a032c30082d304361b1c10780cf05e6111c1e484db0e1a12de1fe8523096e1924428470d8846000c02592328d8f0b4c10d860102be223c44590930a72032c11886c7038d0b4e300815f111e222c8498539112a1e8c84e820b05a608c492b84db038e108c1e381cd07960abc8cf8f0483a7057c44790752126427425180cb0e1a074c447888b0bae470c84988950f46312c22380db1ea23d2c1518681084649dc4f886431bfa084400481b293e317642f483c50796036c7a88f550d0227c2625d28924820ffa428d18f0de11b1e0e686c7000520b647b83f88e7f1e8c1fc44a38946057c84985390196005c2f580030e7e20b4108821b035e07340f588510f8e3a540228ef490a3036c3e388339cda0114766482d802e424c44a87a3213a17ac1059257083a488239fd0930a7222543d1909d002e17ac023804b0e7e084410d81af039a07ac72d87c78476441a39fc20b046208ec92b82190852396a251c15f212614e4447888b0196005c2f580030946084410d81b3035e073436387c7008a1cfc06d8eb50d02183c15287071d711cfe39f82a50d02183c3838e788f8f1f1c06d8f1b0d02183c15287071e3d1f1e76a82a50d02183c3838ed88d8f046c023804b0e7e1a0430791970e0e399a251c0cb002e000c0af90930a722234442888f111622543d1909d0416495c21486c7094601143e380db1d6a49746d482a51d711f1e39f8da924ba0a9473c44a38196005c84988950f4642741059257083a466c29c888d110a223c44584a309ae036c625477f8ec21d8e475917a8e7f398c0258e748d8f057c84988950f46427410592570a722234442888f1116032c2148d248a732d9c3d1909d089a08fc256c0cf0415128e4468885111e222c84988950f46427400b820b047e495c9328d2882bf032c009815e87530b140e4430d8956490a0afc3a90196057c2f29093213a0c3410643a981960bcc5f2430187fa049c03141e7898a466a0f2c21b23a105de2f285b925160f7c2d182d9076612fc256415f82ee032c36c81e50bba079c84985d7213a1e8c44a91c32502057c0078009002e377493b8ea682bf079436c80cb02be05dc0f39093213a17743d1888f240217641d4820d042206cc14584a307fa148c14e8dad060212a462683072529128e4468885111e222c849909d0846497c31e8dad22d640b21d4c1e50196057c0bb9093213a1774447920105e60c0636c8dad050e0a2491d82ad10221da439f915d0de1079e2ee81e7001e3afc849909d0f46225494041e78bba079c2ee9093213a1e8c44a92811d7e000c0228f25225218047fd41e785e6424c84e829d1b5a0a1c144923b10220d4c251876683cb079484987a308460ff42eb91c309be057a0f2c0cb0026424c84e81770196079c107820d0462086c1808d871b123a9c0f280031fba011411c8f068603424c3d1815f0d8e0ea41fe41e783ce2234442888f2402424c84e817702be032c17983011b5a0a1c144902d05160ab438386ef0d76136c25584a486031b1c84987a307fa148c06585eb05e6223c900909d02be0c0410582110366129c25484bf098a136c9478d6b0ea10c0684987a307f20ff42c4889502be124c3908205066a19142b28315025e0c0429c885110651b1e0f3888d110a223c4459093213a05dc0af80cb083a10a492f925d2336082c26282311d8a37046df81e521ca400c11c91fa83cf05dc0af8dab11da40920f2c1c70396079c0f244a38b7a1e320f2c1e5094514762f5821103660a2c20e863d233612ac35e44a3853a4542155c5eb098a0b641ee83db0a3a354c36784a30ec61f1a0bbc0cb0c5e05dc2f28fc68493434475241778556057c0bb9093213a083c91685f905e6223c90085d72386424c44a87a30c5e092421183fd0a461d543a987690eae18fc25484a709b612ac375860507250926065862f22760bcc4479201105a0a74144828705c248ec3cc87810efe1c1c7ef8d8b24960e320bbc177055648b20bbc5f90556057c31780cb227605dc2119093213a1e8c10783fd05e6148c3a9829d0d8d05de41680cb0c5e0aac7ed924b21264274107817704921e048ac867d090645f22b0c051000513762d5817e82ef36146c182f3053a05dc14342ab82be032c69c801309ba08e484987a30bae470c11882ab0b0e176484987a3213a22546a1888f2402222c416862f01960a746d680030ac2011475487070efe374a2b0c0cb21261e8c84e88951a86449c4479201111618bc78487070ac2374e62685230a7e0ffc3b384470e9e19e4179867f041a183c1089262989b1d34363c6c7094d0aae84987a30bae470c2c382aa8eff1da437586ed09b60ab42548749051115863b4877f0f021bac376817f2259) (q (ReplayFast.packedGroup 6 0x1a5434c8dbb217701dc6d350a79b46367c840c6950bad41ee86b8816a0af17242e184a10aa940b68dc83929ffb07440cd91230379228685588a09f8f0ab4792c28b05093b663a7874d0612155a0ccc19907f12aee6ca8a071b3d2a763838d9e91a72a7446989a715792a763cf879d0f362aec4d38725179e2f4c3038a9c95771e6c5ca8ed90c0e2aec3938a969db31e743cd8c490e4e2f1a598c69716612ec68418208975f269c3cd879917621c945d74b318d361a7c59846eb8e0e1baa762c54f211531563ce879b0f32175c44691c321f20e6c0cf84b10d661ad46468c549d7f472c1cb4e6380e61e7c3cc845b0ce52bae575820e9ba7214c40e4dbf80e61e743cc869b241e371a6d6cb691b8536ae9118d609b5317342e484a109b1362e12081bc9b0f1a64258849e9b072cf46bfcd6f1b9135f65b48dca9adf1a5434c8dcb00ee36d26b5d0b108d5352611d81bc9a73350c6e580771b6a1a6469c4d438d2a34e68d98dc89a5342743d1820f17ae0ffa692d1fd04192cee3cd8b950c962cec59c438b82ea02aa06cc5d1071203541c59182805b00b406c4cf791d620fa014c1750096467c0818029015533ce8dc83989677192c59d4ccba176207a556c7071b810716556879f0f3a1e640e24ca98c922dca376c6ed119e224a46ac9a7041905462e885c907120e1416c88d502a12cee3938b6c966f2cec59b4b3f89f60f2259dc79f0f322cec59f4ca780e64652646cdb30ed636d259dc649167531ee6de876b1b7531de1e6917e989b01cc8fa4c4b862a43b261ed1c7033530ce447888b0c252de608080b096a708fc11d8cc690e71e7c3cc8872969308ec8404b2fa1260bfc5634b0d8df6368a3e7c1e9038d030e06182df0a1a1f3c90f811095b31c8c39287a6958f42741074aad97ae1e7c3ce879916e219245bc49f78f361e6440f90eb13e30ff4291874c91ef19245a748f18f461c8c84947298e521cbc01a488980e6222246bc79b0f320e5c42491c30f46175c1fe86970a461d346e2488983a207340e38d6c90e721645678ad890b32f5c3cf87991612192c58648518f3e1e644398bd7168619245a4483d842a30ca416c7a9041d1dc66918d3d1a8a08ec42c470d80e6031c0e3870d18ee348c0eb8d3c8e1b1c3464681d118f51c360e781db1ac91c2e1c48aac8d8f011461e45f592ce1c941fe453985ce1c7228ec00101aa034c13d804089fb15f425bc32502c512b62b8855a8947005c1d943b1865e08aa155c2730d210926529811f13ed06ee28b850f078105de00883b4819303240af80cf019605dc0078009055608ec0dd824921264274105821b1952329c1d841bb84761a040ea9093111e10a45b390751116375432981d703750aae0658177001e03240af81e7019e355c6aa88f71d22086c0f583b11fb507ae3408d670c85079e226823f07a9074e6648ccb0ba905de064815f0196424c84e853902ee082c10d81d30bca43a486141d382be424c84e80cb019205dc10782f30416086c108888f111641d429c8b6703a6415c34086530ed206ec0e681af035a176c2f4923a837706ec370860e83a7032c0af80c902ee424c29c8fdb11ee07520bbd0930a7222543d1823b11ee495c10d90c28193057c0658017019e191c1f981770192032c00b85eb2126223c84e90750416083c10882f3035e07340e990d50375074e064815f21264274105821b07aa113406580cf03a6075477b90e51d2d03261f980cb019e057c323801702ee08fc11d82310bd61c84849888f213a1e8c44a888b03a60fe492b83fd088e112c224864d17ae084410d863f035e06cc2b281cd05d2079c0f582ab092a032474b44958e0e183a155c63f0f263ff424a8d6f055e183c4788509110d07ae00b8dac83cf1b646628ef70556183c3838efa83a72234442888f1116424c84e8017083a10a40f381d303d6083428e925f1ff907ae00b841d233612ac0f382f3050e43941458e9724b23a6a0e9cefb24ba3bda067c0cb03a607ac06743d5a12642743d18b67095907ae0f5821904621794849909d0416084485343d1850e0a1417982ad20f502ce05980ad047b09c406c40cf83a6175c8e180cf2512111c6a440cf819e057c849909d0196074c2f284a31fb208ec105821b07aa3a8a067c5f502be424c3d183d116ce427410580cf088e086c06581d30bca128c2f983c909b6036c11e8f4b1cde0f5600790e8847b057c84987a316ce427410580cf041e0bcc4479201112a12dc0af90930a72032c0c98721047a23da1e8c15f212614e43d184a3019608c411d8ef1105a111c06d8ac683a7128c0af81d30e1a0f4421183d503aa13f21ead289111e480436343d18e1a057c25181d3111e222c8498b67112a427480d8d7f1afa1a041ea8d7d1afe0f4227ec60123890f5632a81d5088e112c1ea870b0c020a4430643d18462223c90090930f4618040e581c7055a073427e83d107f11c360af84a303a6175c8e190930a7222543d1909d107a1c34211928907fa111c42881d5041e04bc7ba470d911e222c2eb91c3212614e45b38895213a032c80d8d7f1afa3f6478186810476194c0ea820b0ee2107421483d504223a8c444870b008a1c3241ec15f0946074c2eb91c3212614e444a87a3213a032c41e84232512111c42881d50416086c44488d690a3108c118823b24ae3bd47f8821b24ee) (ReplayFast.packedGroup 6 0x6a41bf8389044e00bc05c80290b1614240bb879f0f361e3c2e885c9179a00142218bc3164629ec4cf8afd0aca070c0c38475110e2b7447d833f17ab1b843bb4bcd805e0f2c03983c50ba2170c01e80a1178311ac33585de805f0f2c03983c5178207240e5802f00062ca42ef4bc3842e086c6504bc1879601cc07f83c6976717241bf80450096058a594c5d10b8619ac053846a835307a400481af035206c2505c79f0f36308c3518b628ebf00245fd40298c0a02e43af86db00e61e743cc8029235e368a014c75f00e618142ef80b90db605dc1e58b691b96282c5948dc70c5e457422383ff10be1ea43cd879900521d441798b97841a085c8d98d4c8053370c03985d10b92170c223846b07fe215c1e388af094219542ab8231047635d41628028965302e436d80730f3e1e6c3518699188a36cc25083c6941702e436d879f0f3a1e6c2e885c916361b3c21f91d91b8e1a8c608477b87120ddc127879f1b1a35c46e0842304762d3a3afc60507961dec449888d0bae21ac45190eb0c7e1d7c5e983fe8ebf180c1e587f7083a463c3cf879b188a01cc6bd839118620f1c26d84a10ebe36523bdc1770c1618141e5860300e617442e1877b083a18f45058a67153a35ec1e6842f190632ac1e285df0c5e35aa54ec423102a175c3d490eb04160ffc8c38bd71b11299e6d284231b211dee87883cb0ba217243bd843f1636456425580730f3a1e643838da30df6136c2638d951413443c24f477b8c1618141e5860300e61e7c3ce879b18122a9c449918f10d635ec1e384db0ebe365403b84a10d9e2a746d1475f8f3a1e6c24f8d870ac712ac5cb417787961e743cd872102ee02e42b187270e4a1c8c3ae875f0eb21dec5048a67165243c45cbc6cf1b3d2ca63cf85d10b9210fc44690d7181202e4039879d0f3212ac82b86fb180a1b7c1cd8d8e94cf2c6c26b8a66963717442e483b5075e00442214a67a1e2367a504c0b90f3e1e742e885c90b86310c5e68c0f0ab604e409f8443023628245338053068a166454ac1550fcf2ca43f3477b8ac61d640bb83cb0f3e1e7420e863d0ef62c8454a8a9907652a561c4837f044e46cc58d477b8ac605dc05c87250e4217242e1837f06ee1dec08d855b06162e523bdc603079605dc20e85630c7a182c505875901721e743cd877b0b2a2e5c2118a951766367a5cbc0b915b235ea54ac603079605dc20e85630c7a182c50580b90fba1c8c211842f19561fe44ffc047211234ba3bdc603079605dc20e85630c7a182c50587dd152a142423a875d0f1e20fc3bd914313fd2a5662c842318b51f763ee8cfc94171e7c1d98a99231e29ea4ffc721079605dc05c85630e4a1d743af860b14161d64039879d0f3627fc2118d9f0d9e415c1e349ff817201cc3cf879d0f361e646bd8d8d08521b3c0aa90570df627fc36f91d894171074301879f182628048c78155085e10a46bd477b8ac61d74284878f08ea1f5c90488870eb205dc3bd856302ee02e4392879f141604cc09c8a5f068a05ba505c60b083a158c3ac817701721c9439387210796180c3cf879d0f362a545ca918f23b21b7c5e190570d9e2f041c88d8c8ef7236c47d80b90e4201cc36c871106ba1dec32391728ac705dc05c87210f3e1e743cd878f0b92170c6278509157615546228729134e162c5cb888d179e046c451863f0c8211d42b18ca7141604cc5ea8a68994f061418d805b22d92f560c1834524092ca6904816e8f5b1eb42dd4b1b9b3e108c6c64abb8796329a0bbcabb02ee181434086390eb218dc5ea8b290e4a465c390879d0ba217242e1838906fe46cc1138b1b15fe10fc503855496531e743cc838906fe2ca411391b3232f23546e04bd58e421e743cc838906fe0ddc398872317aa2ca44b3830b045601ec8c1515d80e60f125e9c073241505de55d86050e420f2c301879d0f3617442e485c321a2457410886810c76305421f817717a6155462487290a6220548498daf0f521e8c8954bd3895617442e4879b0f3a305421f895d071e281c5e98b31102a223484988850f521e8c35b912b1b8146568838d70a2571e7c3cc83f907fa111c4d3912b0cf12f4e39080730f3a1e6c3cc8389070a1bec37e90571892269c5e98281244606cc0fd515d8f3a1e6c390860300e61e642e885c90d02457460a8645087e22541c7817721261ca45988c4920ae1bea8aec41d084645748c7c95d076545763cd879d164e0e241bf8d8922ba089c46a81a10d2e1b4c6c648d5902a424c3d487a311aa461e3cf879904162bdc1ff515d895645746c686970d6e458e442888ca2bb1e6c3ce8b2707120dfc3688c0b8342089a55dc6050c121c841e580730f3a1e6c2e885c9157635ec21f83cd19060f1c6058c150c760e4461a905718921ca440a8893100622640cd86b71a5e45468d98d9e98171c843ce879b0c721d6431b8aff1b3e259c3928c0b20ae06a43694abb8c0a0f2c3018abb0eb245446cf87eb09ae05da55dcabb0c0a0f2c30190d1112622640bb84ab0d6e456626b8d9e92bb0e241c2895c82ef05dc0a84abb8d3e1a5c55d51518e421e742e485c30e4a18e43ac8d9f140e155458d8a9909ae0ed2896cd7107f6372286ac79b0f3243526dfc6971b7d42d685a83f8a24f00548cf50e983a206f286ac74d0e9e148c17990b6a1a30f2c3ce879b0fee18243028ac4a187)))) (q (q (ReplayFast.packedGroup 6 0x14d460142958e422adc5658c8d0ed62cf43cd85cd0b92170c1c4837f0ab20a546e38759166e178c2f28d8f09b212c41138b12966f36ec3408d670c810a562f38d8f085e0a52565c0b90c6e00d255bcb3d0f3e1e74565876b006a1d6459b85e30bc217946c68d4b111a43e486b819b156e0e5a59bc0b90d021e743cd896b0bce17a46c28d3d111a43e486b819f07360a2c568c4ab0da52b2e59e88be92d702e401a868116b922fe44681eb114636ec32285e10eb2371a41cc2350bb61e6c3cc88390e9a25ac20c8b69083a372c59b8d51035222fa4b5c6470b860e241bf8377009e01340248d1b02fe0c2c6728253197608ac11f821b142e2b2c0968ad0917f36d46e5869d03d636f42f185e11b2231546e4483990721f2411a8b691b962cdc6a88db50d3a223484990f9213a06a445f896a966f36d43cf879d0b9a17242f585e90bca364426c8dc91b7a12c43408707185d25ae0d4820c90732da411a85db0f361e642e485c30ab21d3c41c8b3712d6420c179823507120e141bf8377041e083411f821b042e33546578d37009a26824b5c2f3166e2d5c4b585e9111a424c87c909d01b601cc6788ceb042e066c8eb820892d70bcc3238073170e223c849888b213a036c684896b19e2344424a81cd23aa083a5c3c5e521264274106821722392cde59b869d16af036c68b4b378f3e1e741c4837f1b661a546d885e10bd2369c1138d370d02085c56cc0b90db62c82505d10922051f262ed87c892d33394671876b017200d4340875919ae178466d494f842e2e62428c72514991f364a78b36846b06dc2798234884f18ec5fc441f8992129211ac4a9081e153c25285c306ee201c22e817e834301345f940c180e61e7c3cd85d10b860e241bf837708d6094c0e286810172308c5ab8ad9046a2d4c4288bfd083e109c214863d10e6222411380d712d203043e681c711d606845c386b106321d82428c681038a1e743cd85d10b92107421f8a0b19b6179c3678029073a21425eac5d107120ddc12985c308d62f5411f8b3497ab10745e6c23f03312e7e3ce879b173e2fda0b9c38906fe08ac0b98b35043608fc6594bc187120dfc115844d182e250c0478acc973f1e7c3cd86950d322b74340844d2196071256ecdc300ee36ba55dc0730f3e1e642148abb197618bc33a823121a92aee34b888f11aa222c92f8bc294fb1a5c84990f1213a269c1074a0d84362c02505c79f0f3a282c610499f8f361e648498a9d213a148c10682f3134e1d44533493b8f3e1e6c5ec863917b922ce31d8b94911301cc1c4837f04622164113822b0f9e43645a9483f8d9e2e7c6bd482d838e35723eac63d04151dd63cd87990b92170c76c41b780e646820bbc3cb02ee06dc3b88da50f3a1e6c1c4838506fe0ddc8ae84470eea2d8c42a8d391afe43e46a781a911661b423bac3f91b491dc66d2841d14ce28345bd460f80e61e743cc86fc836f0d0c0db4233802608ba0dbcabb036e36bc3b880290796183c92a838906ee093c1198bd316c64a2420e8ac9141a4842307c6030f3a0e241c2837f06ee1a7434c8dc31b82488c8d9824f044e35140fd8217111229f20dbc771157600a41e5879f0f3a1a0405c860f0faa06dc9118db3058a1b9c5d241b7879600a455d87710c1e1f5434081b70f3e1e742e485c3244647c42ab87751a2d1f56340879f0f3a0e241bb824f16e208ec3cf879d07120dfc6b086991ae246cc1138d23042e2c82307c0730d022f4c849888f0f462d9c44591790c1e08c40e681c70476358406d8cf107f24a242149211237e32923bac53318851dc61e580291b3a2aec6ca81b709472da46d141b78d3a0326039868117a6424c4478b67111648041e391790c1e136c11881cd0dde071c0db8d5d251203221a1c073228d09963f98cd884671e7c3ce879b16ee2dc431b863922ba111c0cc402f80e61e7c3cc862f046619ca014c265005e181405c80290b1605dc1e586030f1e0e241c284a318c234e46bc87710402324c868856506851dc66d28073079e49441e244a38a461e6c3cc875116d20c241fd8d7523661c1c89643cf883a2b0c5334343902a42ac284860b079e221c88381bf11f60d0c5ea433f8482441a132c3cb00e60f140bb8605005e180c1c4838503f6182c3cf837f044e29ec0d483cb06ee08cc12782170ee108ce039879f0f320e241bb84690c5e093433a41a987120e141bf8377042e353a017c605017200a42c585090c1605dc1e5860300e61e7c3c785d10b860e241c2837f078a00bc0d48203044e43440e38a7b0aca0c748ef8bc31276014c0c4847b04ca20fc2dd888711d61f5447d876101821c1c04487750c8e11aa0d4c3cb00e60f142e885c3189a2f046268231079601cc1e2844702ee11a40d48da51a720f546e241a9879601cc1e28469189a08c422380290a4618143cd87990ea20bcc0d48d9d0caa20b445b41a98f3600a429187990ea20bcc62683cb00e60f142348231088e18141078819103e22bc875865507f2107421184a31b11031e0399172805f00bc1e5860500e606a41e28447017200a42c5850902ee1e7c3cd87990f1e17442e18389070a0dfc1bb8227067e001c01e8add018e11ac32386750c5e36946308d4f19ca085c5918ad3133e15941a1823305be1de447d88fd110e421c20f8c4a95bb0e242e8920701a90cfe1e586050c16) (q (ReplayFast.packedGroup 6 0x17942f485eb046a1e7c3ce82951af6367c6cc868115662bc431e8adb0d461aac59081ab17152bc66cc8d9f1af61e7c3ce879b0b9a172462787071b4601dc6ca84d9096230c256dc0bd0bd635ec2e885c922b617a46cf85e51b321a0455985db00e61e6c3cc863d0eb236943a782f321264274104882d846208ec4164ab38f3e1e745548c0f154e1a8c357860b20590a562e880bd0b92456c2f285e90bd608d42ed879f0f3a1e6c3cc82951b723614211896721862da46dd876b1b7a1d3449d8c11181e2ab436f8da9180924ee3cc879b0bb61d3429186490eff439c1fb42958bd217ac05e879f0f3a1e6c2e485c30d020a542118d8d0efe313c38391d900ee1dd46c08d910aaa14c4622477f884617ac2f48d8d017a176c3cd87990c7a1d64533874d0a461dd48ec869515391dd62ed80bd00ee1dd214ac6810172174405e85c922b617a42f580730f3e1e743cc878f1552303c55382dd0c162f6414a8c5f0726300428285690efe371c38886fb11b60ee45fe85950892221a3bfc2dd0ed61dcc36d81eb063a098c3bf43939b1a17342e484ab09b20e4c03b91c31b8e1b6c2eb42958f3e1e7460785cd0b921c1c55686a30d5e1364446807721ae0e4c6c74235817a176c039879d0f361e642e885c91b3a0a546db82351b861bec49d85eb0bd2456c6c48dc108462aa43ac8dc50e9a1d3c2918da905e62ab431c8be0955b1e7c3ce8c0f0d5e3002554c79f0f3a1e6c6088aab0c0e3052042c04702b2021249dcd45042e0a5411a8dc31a8a24ec6e287c91b6e02f42e485c3134a234c03b855492771e643e485db0f361d3c17988a5842e474211ac2951b6e1e7c3ce838906fe22942f585e71b821c1c11a893b0c7a18dc4cdc227164124ee45282950f9236dc2f58d45111a22142f38dc10e0e1e743cd8ac522d606543168b26846b0a546db87c9114a424c3d185e71b821c1c3ce879b046a0e7c49d8dc50eb243445fa493b817a36742ed879b0f3227c211ac2951b6e22942f38dc10e0e17ac3cf879d0f360e241bf8234914b0a546db87c9017a36743cf879d0f3617442e48d89087e108c45285e91b821c1c60a8aa9181e223431c860921ae2bfc1c981ab0d6a2e0a452c0bd1b3a362421185d10b9210fc14a87c91b6e1e7c3ce879b1a8a17b444690f921ae42b41cb84ab21a21b4c14587f9033a18e43058c0e8f9302f46ce85db0f3e1e743cd85d10b920e241bf87c91b82179c2f48d89087e108c4b388a50db608d660a8235181d229605e85db1b862b7403b869f0eea37123f9c93b15d91f2634c86950d2e36bc6e18dc52446468c6b64295817a36742ed879f0f3a178c2f0862b1b1237041e5842311ad08d631c822715fd02f614a80bd0bb608d43f987c91cc644523f9ce631b8908d62e487f306fe0e2411385eb0b9a08d42f484d90346179414a80bd0bb6398c3cf879d0f3636246e08db709621d646188c350c0e2aca43ccd670c8920e634e85d68fe702f42ed8e6316d2370c45287f30bc6179c5568db68fe70a542ed8e63017a2da46e1869d0fe620e43cf8d8915e621e457e8b15085e32cc449804910d6105c20c83b90a462bc41c8849e90f32bcc2ed8e63017a3624452829516d2370c34e87f310721e6c57c91e9196610bc4b386e1111a2b6c86b80ff07360e5c4cd84b10c0a21e257ccb170c6e2be2579c5d10b9247aa452c8390f3e1e743cd85d10b922c9c590863715fe47ac14a85db1cc602f45b48dc30d3a229444690f910721e743cf8b210f362c9c31b8aff1b6e17ac1cf8d4515e62b56304819a914b20e42ed8e63052a02f411a879d0b9a17242f185e11b1213646e084b1162120e605e85db1cc60a5411a85cd0b92085c6a285eb0bd217946c484d91b8236dc25888390e0e36b241cc79f0f3a1e6c61a8639185d1fce05e85db1cc60a5411a80730f3a1e642e885cd0b920e241bb84db0df6370c1e483c708ba33641298839042e35142f585e90bca362426c8dc11b6e0fc425887070f9e1fcc5b048398bb6398c05e84db00e60a543cc879d0df6370c1e4869d0f3620e436f8acb12ce424c200909d0e9a2c7c10689a71b8920e62ed8e6307120ddc26d8073017a0a543cc879d0df6370c1e4845d04a633641e383cb0d3a2b543f9888d038e220c0e686190c2636da14ac0bd046a176c7318dae817b08d441c8295017a22943ac8b871b61229605e8295046a22943408da70bca2d72452c839017a08d43908035191a229414a82110bb617242e18389070a0dfc1bb863f083a086c10b8caf1a6e01240078419010a05642ac4b878bd22d7610b8d36817b2da45c38839017a1a0405c876b046a1e7c3cd85cd0b922d745fb85eb09b244046184bf7817a1a0441c80b90ed62c4c14a4b5d817a1a0441c80b90ed62d7414a4b87907202f434080b90ed60a543ac8b691b8e2d762f48b13842e353205ec839052a2c4c2f085e5017a1d6488f40bd907200d43b585c9162617842e682350bc6136434f82950f3e1e6c5b48dc71b1e12c4618888d0c7602f25abc0350f3e1e6c6548b5a962720e458986a112d61dac5b48dba96270a546dc85e9171d22963ce80730f321bf41568839046a229483a8d670d2e36c46d585e10bd2369c4588d36956f2254321429596d220e439082350bb61e6c1c4837f06ee2adc20e8acb0ed6323414a8419009e01241858d170456) (ReplayFast.packedGroup 6 0x6ac11a80bd0f3e1e742e885c9019210fc0ec831d0bda18ac30580b90d4a1b1c6078bfd0772301436f8dc70eb21a8c1d38dca8d8f02f421191d91b1a1dac34a856914cd1a96039879f0f3a1e642e685c90df601dc1dc84d918422ff460d84230d5e3632305c6390c6e174405e85c9087e182a18ec1d90ba202f42e480c9087e074c11a831d0c7218dc305c9670b2b192c0cc431d8bc20c743ba87990f36176c3a68523017207642e880bd0b92032421f81d303561e7c3ce838906fe165431e91d90ad21b6c4cd459581721e7c3ce8c0f154e0fdc42a87a321ae424c36d8dbb0c16363a18ec0b90bc207642e880bd0b92032421f81d3035608d43cf879d0b2a31ec18e80bd0ed61c8c39291d90efd165605c85e10ba202f42e4843f0f3e170c03b85550b2a36146de84230e4a30222cac5c9017a170c03b855500e61e643ce86fb0172174421f879f0b2a1c9418ecd9114ce35446078aa7063a182e30583968b2b1e7c2ca8c1c83b32da40ec4595877225620ecc235017a368c0ec85e11b321a0405c8c47089708d405e85e11b321a0405c85db0f3e1e743cd87990e9a1d3c225869d0dce1b9436d8d95174a2be461c444b846a02f46cc81d300e6424c5b3882d22f1076605e81ab1a5e03246bd879f0f3a17b46cf90a70c562e0c8e183cb16ba18f41cb40c9835602f411a879f0f3a178c2f381d9089634bc6cc8d9f0eb236945c187751b461c1c55f8b870191112e0ec80b90bce074c0d582350bb61e6c3cc844b1a9616546e4874d0e9e148c1798217199608322cac76b16d2371a225c23503a6178c2f381d908961d642ca8d6f2126205444a8b67100645e411881ab1aa2178c0e980bd0f3e17442e1838906fe089c0d48643245e29ec5848b7b192611ac38688428b2b176c3cd87990e9e0c243cc879b0bb61d3c3a680bd00e617242e1855707f601dc2b486950a0a2b6c6ba45698f321e6c2ed8c2a8a0b1e7c3ce8bb6889736e43ac90c31b7a0e9e3cc879b0bb61d3c179874d0a460e8e694909283b3179c2f181d3017a08d42ed879b0f321a0431b8d991b721d648618dbd0e9a148c3bf41d3846a01cc22381d3074e0764547839f078907661d381d30bce178c0ec8447035601cc22583c5073e0e8c1f0850521ca15a46dc8cb108522ab22b4c79f0c5a43942248bc308522bf2282c79f154e18f43168a7a88970e9c0e985e70bc608d40ec844d088e06ac3cf879d1986335c66d915d07460f845c28c70874f074c2f1823503b211345eb8447035601cc3cf879b07120ddc01a8b570c922b041e2839f074e0f846088429085a000c224804504a5112665081db18d110b666b8393a1ca32c20e9c235017a1e7c3cd85d10b9210fc0e98967085a192460841d3872617442e4823503b2113422385cd0b860e241c2837f06ee108c21481d323021b1c8ae442d846a174405e85c9087e2a3c05c81ab03b2111c2ed80730f361e641c4838506fe0ddc1e283cb085a459c1cb884923861e8c2eb872313e23542216c5d1017a172421f879f07120dfc113821715f90c7616e86a11092470c44a85d70c861c8c36d831d032a2e043668c010ad214143b091d30e210e4e2e880bd0b9210fc0ec81ab046a1e7c3ce86030bc218ac1f583cb085a2a3c2e880bd0b9210fc224844b088e0e241c2837f06ee0e4c8b38d4b08462c5a1c9c5d1017a172421f879f07261a945538aaf084616521c9c0b90ba202f42e4843f0f3e1e743b98423181e2c5c1c947738bb601cc3cd87991b1a1d646c883c91b521d32352c79f07120dfc3528c010c7a089c58746a58f3e1e743c785690b2a108c6078aad05ba141462f918a8b7745bc43f45959b1a2ab435486b50c7a1fe2216c44700e61e7c3ce879b006a19246278ac118220f2421183f51a56363463f8c45039e36a46ab8c310d4a37420ecc235088e06ac05e85db00e61e7c3ce879b0f3217442e485c318b634bc56880350c9216546278ac1078a0f2c5c3843f1af630442178cab03b236642f083eb1b3e320c0e78d5d039210ac61886b309622e346ca8a9f0502129c3a7855a885702f46bd85cd0b9212ac26c839900ee470c85341d98f3e1e6c2e880bd0b9210fc608842b085a1e7462782dd0c0607642f685bb09561b341cc8b8d1092065444a86408b771a843cd879d0f3e313c01a878f18621b4c282828b110e16ec46d87110db61dcc3fc821d210d2e1e05e85e307c236640ed8c8295a302f40d58d2f088e08d43cf879d15a2178c2f38d991b3e1a048ae83a307c2320c5c2c1db170a2afa568c235017a17442e4843f15a22a3e3248a8e95a302f40d58d2f1af617442e4843f0f3e1e745688d9f0bda18ac1e58b170c7a2d745c1c6990d2a2d866ca80771b452d7640a888d1006435c0cf86b507312c5e3cf879d181e0e5c35191b895a302e405e81ab1a5e35ec2e885c9087e111c3cf879d0bc23664568863d043e2a9c6078cab03b6182c6418397000a470c58b85d695a306ac1c4837f044e02f42f08d99017206ac6978d7b0ba2172421f80730f3e1e743cd8afd164229ec217860b19560f148d28b17111a1fe486b828b15a20e6258bc0bd0bb61e6c3cc85c90b861c8c36d8da51b461d3403b91830aad2c563cf879b006a19245914b118f6a1a6c12b4af989420a043694af3a3ba0ffa56dc28103910a5605380028357174405e85c922b6))) (q (ReplayFast.packedGroup 6 0x73403981d301be094c8fa41d38b92170c2ad837706fe0c2c1c48227070a2f0c2058b0301de074c6c88b7b1732353a0e9c76b23b23092077cb451b4902861628102810303241c4837f0102068c1134081817a02046ce80c9039a17442e485c3014217ac2f485e522b606946bd8d9f1b321a0410e81d3085e223465588830c220f34641915d01be11aa050c0bd010236742e885c91a5e085c0a890cd017a020469782171b3a03240e6879f0f3a1e6c1c4838501423664101868101be08d45918b2101de32aa0a8c5d10b860e241bb846b04a621ca077c0bd085e35ec21685e71b3d037e0028cf8814302f40408d2f042e03240e685e11b3e066c87c8b831119020606481cd017a17442e481510bc617842f2843f01020dfc1c482270f3a1e6c6e08d451b12108c10b8b0108562bfa040c1510bca178406481cd00e60e7c21183c5088e02046a5821703360fe487588008103108c2f2837f0712089c2e880bd0b92178c21f81ab0ba202f42e1846b0b92178c21f89670bca0dfc1c4822701920ddc5e1804501de192c31c8b75049e02a405081c30106037c040439f82a217941bf8389044e174405e85c90bc610fc2f0838506ee459c6c6821703560e141bf838906ee459c10b8d8d017a0e7c4cf40ef8ba202f42e485e3087e1e7c3cd821d182203bc556442d8d461ac41e9442b8d621abc5ef41ab92ce1e7c3ce879b16022bfc57e86a30c922d8a0a8c1510bd2179c2158d4503563622215c42d0d0210aa216c1510bd2179c69e81ab1b0910ae0648389070a05442f485d1017a17242f3843f0c5a080c3cf85c306fe0ddc05c8235084610a48b39181042e001467c846b04a6222456741ab82a217a42e880bd0b92179c21f84230f3a1e6c0d586d3051610ac4b380c9039a176c3cc819d10021ff487c90eb112a10b43408649111a0fdc29187290e9a36f2216c2350422190a215c0c9039a1f246a283d38cf606720d5c0c902a217a40e684ab0356351410b8b7d215906ae0a885e70bd218b425584230ba202f42e4843f035608d60648389070a080c05e879f0ba2170c1bb8afd1786001467c846b04a6232c5eb8b4e8357174405e85c902a2179c21f842312ce192486e90ac82a3032405e85d10b9205442f5915b034a06ac6db8db91b0a108c4b3821d21862da449d8c7a835703240a881a50ba202f42e4915b034617ac0d582351b12108c1c9c21d052a18143f942958f3a1e6c60a863915fd08d60d580c902a206942e880bd0b92456c0d385eb0b860e241c2837f06ee1a048ae846b043a108c21490af230108763cf879d0f36304460786b1170106ae2e880bd0b9205448ad85eb019237040d5868103d21dea0ecc68103a71e7c3ce879b0a0a2e343538c4e83571e7c6c68c8f0d02108c1e68bd882a305446a580c907120e140fd81ab1b7e1f240e685db0f361e640a88dc90e9a1d3c29182f3042e34a45d5415181920e241c281fb035636fc10185ed001602f42ed80730f361e642e885c30d321a549118db31b961d348ae83c7000611ac250804502a106ae06480bd0ba2170c0d5915d088e11ac1c4838506fe0ddc5b1842922c2011438541ab842e223487c9227019302f43cf879d046a074c064803503b21a04325821d035618ac6cc842307a506ae0ec821d0c7608d406480350c961a040e981ab052a108c1c983d39b0a179c6dc90c307a90e4e21185e30bc20fac6958d8d18fe0e4c1cfc6971ade1a543ba8d8e8727108c40a8569100636448b2876b1aae0b769118d8e852b0f2c0ec821d0c7608d4064868103a606ac05e879d0f3634bc6cc85e30bc235ec6cf8b830856175c40a91c310060e640cf84b10d66365461383b90949087611a81d90d0202f43cf879d043a36642f185e10c5635ec6cf83cb072e2e0c8dc421d846a032401a81d90c961a0434281d3035602f4039879d0f361e643c785d10b860a5418e8bff16a22aac60a846b077202a416e86fb180e294c36f85010b22060c1a28d4d1b761c4c2f083eb11a2237464888f3210e073c3bb821d1aea36fc45f431d817a17442e4839f087d0a560648035046a076432581d3017a1e7c3ce879b0ba217242e1862b052a309c60a8ac516ee2fd4235843f0756028401f91cf12d90a563cf879d0c56032401a823503b2192c0e980bd0f3617442e485c3063a2f745f18b47087e0eac14a846a863b08d40ec86810356317406480350c961a0c0e980bd0f1e142418e883513ca236c1c985e71b72430c849893b0f4636f41fb876d0a4e22021c9c0bd0f3617442e4843f0bda2aac35082dd0e290c763cd85d10b92170c1e983d7071e10fc5ff8b51155611ac050801f12c9076606481d3017a01cc3cf879d0f361e642e885c3189e308c560846b05ba022418e86d90df60ee43158bf10fee14246cc871311b227941c981d918210e4e23a842307a50c762e880bd0b861e6c3cf80c903a6308c235879d189e00d40d582350b920c742f385e1087e30448ec876b0dbe299c61d844b0772108c3fb8d84863b022405e879f0f360e241bf81d918220e4c18e8053085208bc697821f16450e4e3cd879d0f3e313c01a80bd0bda476431586df077230ea18ec0890f361e7c560879d189e00d42f1831d07c20ee461d842d0dbe35340ed8c90863b178c3fb839283b302f42e885c9088610fc1cf80530bc61fdc21640c983a6) (q (ReplayFast.packedGroup 6 0xddc126879f0f3218d433c824b1b2a0c740e08809213a074c894431d80ee368c15688968497369401980730f3e1e742e485c309261a7c2aa823516560ab43078da30dc60ee43118d991682441a11ac79f0f3602e45b9872516d502f66688d5d04721e6c3cc83fb061246dc3a782ad0c5e36748818809215642741058217102a34bc040cb8322a100e65e4811f140900ce01c80bd094602f401c87990f36176c040874f1b4a1a6c84180bd007200cc3cc85db00e61e7c3cd80810e9e369433a8231041e074e10582ff0436085c67e89ff1955020601c85db006602f404081d319a2092c4e58d5c83a71e642ed82f30f3e01cc01986750462083c84e9093007202f43cc85db00e61e7c01980890cea0e241bb824d1706367c2f48d2f042e255a040c0bd0072176c3cf879900e600cc339808108d23342040c089007202f46d282f30bb61e7c3cc8073006619d4118838906ee0934911820f1b46427461b40398bb61e7c3cc8073006619d41188673088e02f42e885c921aa00e420e915b010100e62ed879900e61e7c0198673088e19d411890d5046a00e4040c19907f206a442f87a9041e269c39890f0807308d42ed879900e61e7c0198673088e19d411890d5007202f418e81a914ce082c0088081103e074c68d90eb07fe14cc89f8db4863b0dfc1c48235044e00e42ed879f0f3201cc0198675046219cc22380bd0f3a1e6c188831d0bce17842118acb0fba3614695885d2306085c8d28b23164e181457a439387120e1400291a504061faa18ec31d0bc61e642ed80730f3e00cc33984470cea08c41888039017a2a7c3ee431d8f32176c039879f006619cc223867504620c4411a80390bda02046758d11042e1a5c46a43118a6e0bfc85b42358bb61e64039879f006619cc22386750462435401c85eb0bd2179400781d3046a02f42ed879900e61e7c0198673088e19d411890d514ce00e40e9879b08462b2c6c6885d0d2e0c44622863b11a90c4601c80bd0a6e0a568c187dc846b176c3cc80730f3e00cc33984470cea08c486a86470f3a1e3c0cc83f912ce084442a885f11461ea41078311067207646308dbd1b921a1c077858b0ef223f4843870f043b0a5460741d985e6269c06441d3817a17242e191830ab503263cd8967181a1c9c437408186fe0e242f582270022021201cc5db0f3201cc3cf80330ce6111c33a823121aa02042e485c3017a00e42ad85d10886074c06481d901dd032604080c883b302043cc85db00e61e7c0198673088e1ca45b141d38bb61e7c3cc8073006619d41bf9184834b048450d40ef8f3e1e6c4b7408180721e642ed80730f3e00cc339844716f62f2c0d383ff0bce10a465a869721cd00e601c81a70bce02042148cb48103069c2f187990bb601cc3cf80330ce6111c2148abb196100e601c80bd0ba2172422180ef01020322077c37f071208bc3cd8bc31601020605e85d10b92110c4b3872301dd00e605e85d10b92110c2ed879f0f3201cc0198673088e17ac2f485e5034e259c01c80811b72372455481a38e462d8a040c081007202f42e885c9088617ac0d38aa90eb203262ed879f0f3201cc0198675046219cc2238cbb04360662040c5eb034e17943cc85db00e61e7c0198673088e36f434b8b62807317ac0d385e50bd202f42e885c908861e6c0d180391b7232c46de8759141900e60d281a30bd6069c2f280bd0ba2172422185cd007202040f483f101921a5c07741a787120e141bf83770852108c8c040ef8f32176c039879f0066494433940c996f60e4a040c1a7233e0e242ed879f0f3201cc019867506ee093201cc1cd0bd217ac2ed879f0f3201cc0198675046219cc2238d8d08460fe442b885520ea435c93b8c8f03d206f46b84033806603242e680810c3217442f583f103d206940d385e9017a170c0e9846b00721c848cf83fb225a35746b68d6503b20e9a01cc0730f321e7404085cd0ba2032430c80330bd6074c1dc86fb017a00e41f881e907120ddc12781a703460c7400185d10b8611ac02580a51606230407741d3806603242e680810c3217442f583f103d20e241bb824f006e069403983c903a62de414241d3819200cc03981a703a6000c11a91a1043908d62ed89d6843b00e404080c90b9a18642e880330bd60fc405e81a503d217a45b4838906ee093c0d1831d039a360c10e896916a603bc2268b2d2329087604080330bd617a41e580bd0bb636746e08d891592235a0e9c0c9006600e40d380bd0ac100e601980c90b9a020430c85d10bd60fc401c81a5034e068c2f4831d017a01cc2e485c301be11ac07b91a109b100ce1bf8389044e020406483850c32080c01b8033063a0f2c0e680bd07c208740e991911786467c0a841d3817a03240e6808107960e141c4861904060f8410e85db0f361e640e9874f05e608d46cc8d2f055e085c3d2889c846b03240408619017a1e643cd85db03a61d343a782f30a4607341e583850712080c1f0821d1a52227411a82af171d08d605e80c9039a02041e583850712186410183e1043a1e643cd85db03a61d34291874f05e634a444e803306fe000c2f68227006e1e7c0a8820d008a2ecc40f89f7081643ac1ff86491296274c3088057196108766ce8d451b12085c2118b9883a72da405e837706fe03240408619070a0e2410183e10bda089c0fd831d0796) (ReplayFast.packedGroup 6 0xcc85c429580662a220dbc1d7037905a61dc8c3e82af00cc25591ec819306dc01780c90a62148c39489a7006605dc390879b052a424c447909d0f46222c10681570022068c4698baf039a184431d82af084e44ac1ce84a71b5d055e0db80c90ba21724221803315860c741c4837f04560e145e18017035e08040ab838906fe08ac0198bc3036600bc1fa85d10b92110c4d3852300e61e743cd8725074e0a040b480030396177c5948c26874f1e7c3cd85b682d30e241bf822b00662f0c0d980730502000c91181cb0bbe02f459486e102d10c761c4837f0456269c29180330f3a1e6c1c2896710de1c945548c151602257410182010366488c14080bd0dc22e6a14ac0c90e5200bc3cf879b0ba217241c4837f087e0a540d3822b12ce1c945808c1121262d8c84e87a30c9244ac60b42958ba2172421f80c90a46269c01785370e420c7400781a3052a21ba1c9c4231b010c762e885c9087e06dc0648729134e00cc0bb87210f360e241c29093111e4274445820d063a07341018611000a068c213431d836e0324291803302ee1c843cf879b06fe0ddc469830b008e000c8d2839315021c944068bf0819300bc39080730b92170c064855b0aaa01dc18e83a70d36424c3d18af2874f00bc21491d9237e32e218ec077005e0ff442f87a921e21a6c34b8731172e371a064c02f0f3617442e480c9087e0c741fe896711e2303218ec0c9005e0c742118d810d3e0eb454e82f311650c760db8721005e03240d3803302ee0c740d18b9500ee1a04211863b1b122cc446a431d8f3e1e741c48385234a00140078be917ce080c3038aa08193032489f831c83470dfc1bb918306150326390838906fe0ddc0d180ef019210ac11541a3836e102c0d187210ba217241bf837708860e741d3842b11a5068e0198177005e01cc3cd83c517d6111c0d143a7805e00cc1c4838516360f8410083a721e110ae8df830a874f00cc3ce879b074d102e01981b702ee00bc3ce879b0f320e241c28abd12ce2fb41ce83e121e208041d3c6cf1b7d0c765658033083a2b0c0db802f08520c742558b1b076e005c8d2895d153211245e18a78863b0e3c017803300e61e743cd879907120e141bf837708520c7465783a7075a1a5c59887230dfa36c44108bc8875b076484943a787120e141bf837705fe46fc680431d805e01cc34f910f093e136c1e484470f4d076689e909d041a18f439c41b7805e00cc03981d9088e0f2426d831d075a0e3c215842d083a10a46588011076e12ac0db8da7074e127c434909d227a102a216c3ad071e10ac18e90f1005d10ae34f90bb16610eb618e807303b2111c1e283cb005e43dc6c2431d80e6076422383c5005e17442e683f50a6214dc4d387291b4e342403b831d07e207944728cb0863b1c843cf8799140e36e43ac803518f636dc33c823114f9076601781d907f22a9421184291b0a46fc65841d9805e1c842e485c310aa216c42f88a310a61ea418e85551b4e1a7c298840b075a00bc2e885c9087e361421181d8875b00bc6d385310d3e0eb439383a722e232c2205c739041a1d645c791b31b710e9e17f83a6875b17442e48acb0e76259c17f8443074f46fc684431d8f4601dc61b8dba85a718bc412426584620662063cb5304c902f610d8cb881031ea4106402f806601cc2e885c90b8602040638d7b005e0f8456183ad078900be641831d1b3e031c6bd8a071b2a0b4c6cc803302ee00bc91191b31b4634bc34e81db017a30ca18ecb83010236741698d990d0200cc0bb802f111a220c30687072446368a063c0811b3a0b4c6cc8681006605dc3cf879d0f3617442e6838f063a367c5c180c707e22fbc5f886af19e5031e18e8d9f018e34bc2e885c9071e10fc0408d9d05a63664340802f00e60e241bb87cf03d20024559842f195642bc129431d818e46cc69740c785a636640198177018e200c18e8d9f00661e743cd86d1073f0a2c854431d871e02046ce82d31b321a0401981770d422e0c2eb888d2386220c1cc860d0d5e2bc2169c0791af600bc5d38d2f00661e7c039879d0c460f2c31281cd018e200c10b819a810300bc039879f0f3202040e38675039a18bc6d2831d05a636645d390951a5d0b4e3cf879900e6020433a862f1b4a00cc0bb831d005e071c0e6888d1106184c25180bd8bae470c01981770f3a1e6c3838d9f0d9e135c3ce80330f3620fa040c03300e602046cc85df068619ac6d2831d017a06dc6ca40bd9b4a08c401785c90b86124c40a85550f52083c17988d303860a22040c02f006601cc3cf879d0c4a2e9c0e18d2f042e4832017c08107120ddc12780bd08d201cc8d08081017a00bc6d2831d0462357401980730f3e1e742e485c30aaa441c0e686251b3243bc0eb88d319060b4c543431d8d3e1a6c5b0424b809641fa0e9c69b0bad031e019879d0f36213440a83991706158a040c0bd010235740e9823b1b390206125831d017a35740198073078a020406383fb009602bc00185d1071246940164081863a01cc1e28d5d00661e7c3ce8389070a0204312431d9aba092c6ce803300e61e7c3ce8389070a0c746cc86250c4602061f581cd03f20204883431d888e00cc039879f0f3a1e640bb868122f22d0c05c8b7116ce0ee484986db1619092e05e81d38f3e1e6490b40bd806601cc2ef80bd1b4a33446ae82390712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf40148b9915da036430383eb1b7900a60608025006601cc3cf879d079600a43118dbc81b30304012803300e61e7c3ce81cd0c4a102a067c0c1004a00bc533801116f50306060800d0182004c06080d9019e00cc5e18a8901820364067838906fe08ac0178157034e1e6c580879f15fa05a4019834300ee124c548815f03562a3c36d8b6282af005406040d98ba217242218011087d033e060800d01820e241bf82330182033c0ab80d882d31e7c3ce821c81b32da43ce8aff152200bc039879f0f3203641d18dc305a618bc33a844704c9055e0098bc2819f00bc019879f0f3610a40d3807915862a6400b83ad02ae32c42248177019e054631e863b1581033e53983a514ed03060b4802f006617242e18389070a0dfc1bb800301820114025822b019e10a41af81a7076e131c2ab8caf0a6603ba067c03300e6000c060804b0bbe0e4c1c4837f008a08ac5d98169152200bc3cf80cf2342422c052874b0492326c686821b01b1033e00180c100962da41c9838906fe01141158169152200bc3cf85c90b860e141bb855701de426406c821b017a32bc34e80ce81b310b457e40c187260302067c02f019e32e2060c00302d201cc2e885c307120ddc235825301b20fec06081c51522192c3248b4b0c6e2d5a06cc38906ee094c017837f23060364115815108522b5c564823f192d0306039838906ee094c0b4837f07f6014412a822700d646cc06081c5a3ea35b2060c05106ee170c0bf838904a617442358a91038a0b7445e80c084ab172403985d10b8611ac8d08557079213ec1c4837704a605a4548802f01de095484c8533074e07120b4c42702d217442e4843f00f200bc03985c307120ddc235825308960f248d08cd919ae13ec0e2868119c60e8c05c44278ba2172421f8443084e0b4a225c5d10b9210fc03c802f006601cc2e1838906ee11ac129844b078a0f248d08db7073a13ec5cf80cf1b8511d62cc83452319112e2268bd4885b19242ca442b804a00cc039879f0f3a188c5ed81771b79109e2e885c321ca0e4c235440b9b7a324c0ed8d5087ef1e7c3ce85d10b920e241bf8443045e08720d5c02f07120dfc6e38dc307ee003c11580bd03550fde017838906fe089c58981aa875b01e44ae4173911e222c157415187120dfc11585d10b860ddc235825302e6325c66c821b02a105ce2e885c9088600bc5e0817284931e7c3cd83ad176a1e7c3cd82490c72294408f89f4875b2b8c4e7811f143506960d289ce874f00bc6d983a38db6033a1c9c0330685030601780c1198e2e9c66b42dd805e1e7c3cd8bd7089a192416e8b73197e336c51889e107ea1a8c08f83a282bf00bc56e8dc10d2a057a16ec79f17ae23da12ac38906ee094c2e885c308d600bc65f8d0d089a08fc59a887283470234045819882d317442e490cc8193055462987af0fd902a629890f0804b009432385d10b92032403c843f00661e7c039879d0c460fac1c483850c4a1c8401785c306ee2a443b5816903f202a48ec81a700ee003c2aa83930a62093c0d18b3a815305a401285d10b92032403c843f15221dac019879f00e61e7431183cb0c4a073401787210b8602a416e855500ee363c6ba8397108e212483a87a3037a2f5c1fb40a982d200942e885c9019201e421f8a910ede1db432380330f3e01cc3ce8623005e1e6c3c7838906ee149c29b87251822305432586830c922d445ff825501520ee40448a53180e060c0b885010f590b7654886470f3e0e241bb8c090c96093c5a64169804a17442e480c900f210fc548876b174e05a49118d4c82d303245d385d10b9201e421f80330f3e01cc3ce8623079618940e687210b860e241bf8169044e03bc2aa807723b2253c6c740ef8f3e1e6c0778afb163a18dc58c4169819201e4019879f00e61e7431183cb005e14c4394816900ee20bc6c041698e52032403c80330f3e01cc3ce8623079647648dd8d8e81df08443cf879b211e03ba012c02f05ba108c1d680250ba217240648079087e1c843cd85c307120dfc11381691602085c58980770aaa0e9c69b42dd875a1e743cf80730066032431283890c460fac1c2802503f201e416e43ad8f3a1e7c0398033019218941c4862307d60e1401281f900f21a6c2058dd11a5505a606480250f3a1e7c03980330712188c01784230eb205a42e885c900f210fc4b3872507961c843cd837f044e03bc36784ab20ae0e541e48849088e1cfa0b4c0330f3e01cc3ce8623079618940e6894f1a950096064807900661e7c039879d0c460f2c0178ba723660eb4012816908170324017869b00661e7c039879d0c460f2c41741698d361e743cf80730066032431281cd0c4601e43cd87991b1a355c3ac8035111e441c83a8231037e19e437486e102d100968d980c9174e17442e48079087e00cc3cf80730f3a188c1f586250e4200bc3cd85cd0b8600946c78d8d00ee1d642aa84d91b0214c46068c45189230b431d86b3163a433c5c44025805e0324301807900661e7c039879d0c4618940e683cb0ba2172421f91b3084600942e885c9019201e421f80330f3e01cc3ce862307d61c84017879b0b86324464780770eb2155464583a78a623032012c4231742211c42487b70f46009c01285f50f3e1e743cd8c11074e30521d6cdc11b121a5c41743a785be143423e826b0e261a2454988d8863b) (ReplayFast.packedGroup 6 0x942ea4029871a0096012802f0c6600a2039c03914c500d609089ee8067095c32c402f805e009401980730f3a1e6c03c85df0c6200d403b87591b821b448d9828b02a2351405dd1f7033d01de01a8079006601cc2ef807707120dfc063822702a202f4012879b15d202ec3cd8b01004a18c406c800d196610bc00a8d8881b3478c01240c7806a01e401980730bbe01dc063821123a1031e01286310066031c20e90c710f1031e8d98dc100661e6c0638cb3182e2c04106842f102e36244428017076e06cc255828b0d79031e01280b98092268201ac079006601cc2ef802f07120dfc1798287017200d41518226806b0bcc012803300e6177c3188b91009e00bc4d3803502a2268460b4035806a0a1c012803300e6177c3188077005e1e6c60184070a9e36bc151828b004a00cc03985df0c62351418e8dc1018e1af48e488c8818f00cc25584b123da362205cc9a7004a18c43cc838906fe1d643938dc101722a448d980d8817b107443c4079806601cc2ef802f00f2269c05e87590e4a02e431c80251522100c063807707120dfc0ab91b301dd055e017807707120dfc4b58ba701df089c42c8bb0818f191c0178077006601cc3cf879d07120dfc1bb824f10e6089c8d9896b1ae2189411d8c28817b00bc03c89a70c8e01dc012838906ee02f4063824f02be100c5ba82111761031e05e802f00f2269c291864700e61e743cc80ef241e031a077c02f004a1e7c3cd838906ee08d45e78253017601348cf8175058a2d62063c02f006a1dac03b868118f62e9c5898bb0817b191c0398231219247d4012845d018d01e6323802f004a00cc039879f0f3a1e6c3cc838906ee177c07780bd0dfa488c156824f00f246cc0ab815f081a2db43258c4482bf43245ab4157805e1d64393907d1ae101e6323838906ee02f4911824f0f3a01cc3cc86fd055a00bc01985df01de0dfc113807910e6085c691823b03822d5c39390a0817b00bc01980730bbe03bc3b5879d0f360e241bf80bd1a9a089c589807910b2055c3ac87271b8e0824368881705161e820abc79b162a2c2a05ec02f01de1dac3238077004a1e7c3cd838906ee46cc6e3875902ae3114208840d21922d5c1278ba7166e000c00780bc82af191c012879b07120ddc340864b0c9231ec5d3824f16b610345b640ef8c8e00943cc838906fe0ddc05c8035152218e42018407183e2c7c5eb822716de46cc1278ba712d503661138639080e2c7a03bc02f0f3a01cc3cc80d90dfa1bec398869f0d2e1ca401280332446177c54d80ef236601dc6d840ef806601cc2ef837f0712089c3ce879b00f203bc0a887cd05021b4488f4151804a18c485940ef804a00cc03985df0c621e743cd88731b5e370436786d109420a045734079804a100c03c40d98d2e1a6c59e82951b8d01e620680ee805f009401980730f3e1e741c4837f005e01e46de80d91b96350c2ef86311b8a06a4113868115b103669118d790f3a01cc3cc802f0dfa0ab403c8dbd004a00cc3cf879b07120dfc2ef863115363714340823b03822dcc5b888090d462d9c6e486552366111c0d4822710e501e6019879f00e61e7431183cb0c4a0734017879b1afe34e403c86cf0da235446c884ab0516033e5d48398805f00cc039879f0f3a00bc6de862300f20f2c6c885d723860e5c2178cbb23d20092017c025005218c46e2802f019e37243838dcb2446183c6bc82ad1519033e019879d0f3646cc3688d5103522382017c025005218c46e28681005d030622e841a805f424c4478b67111618341e5915d17a611748bc823f19c900a60198aa2804b036406080250ba21724014843f00f236f420e802f0f3e1e6406781a902ad03662e885c9005210fc01280c11afe2da45038dcb0d3a36d2067c02f018200942e885c90052110c20e80731a7233b40bb8b628053030401280cf005200bc5bd8ced1a3617242e1855b01b6422c6da40cf818200940148a6700f236f4019877107960f3c6498a9107120e146a882030816033c91787fb21f2222c309888d004a030436d8d7c819f1e7c3cd815080530304012879f07120e140678d9102be00a40b48d79034e36f406c8d5103f607445cc8aa90c722a9a0d3c025018200bc01980730f3e1e741c483850c4a069c311416982be00a40608025019e3644548807302d20e5c86b81ab111a072436d82cd1b9506ae01280c11aa2057c01480cf1b2207340d48b9882d303040128d3902be00a406791bb1b21057e0608025019e3644039879f0f3a1e6c2e885cd07120dfc60a8c0f02d210ac31c83cb02be06ac1f8822703d20ea20d5c0c1004a00cc039879f0f3a18945d381cd173235420afc0c108560f2c3cd879d182a1e7c6078639004a033c6c8802f006601cc1c4838502be36f431281a787d607e469c882e82bf00940608d790796364406c8d5103a22e6206cc025018234e48dd40cf8182009406c80cf00660edc561815f042206cc10d8a55197505de68d844701b646846da415f8182009406c8d3900f236f4017879f0f32055e44688a30c861a046e285d7102a43ac3d4820b15ee0fe206cc0c1004a01e40198ac30f3e1e6c1c4838506fe080c2058aa7155618e41138a74819f030401280cf002a3642067c0c1004a0e241c2837f06ee033c0098d4e819f0304012800d1976033c3cf838906fe064c10f822f07ee)) (q (ReplayFast.packedGroup 6 0x63c4d1818d13d2062c52281810d421b143608bbf007215ac28383a2821f041c0c58a45006a06341be85d30b960e1c3cb87910f26318c5e2887100721cf4348917d0cbe05a2062c10706ba0ad417c818f134606344f4819112be062c52280350b9e0e0c0c0837d0b960e1c1b6917b10761f4c909811111d6203c5d6810f152e006c0898bbf05fa1d9c38f80390c06186c0f18bc5032611f431c80c515ce014c117410f820e0d7415a82f9006a043a1aec18b148a06341a2833d10e204b45c942b5831a041c4f4818b148a0df42e58317063e2dfc15a8038821f063c4d1818d13d206444af818b148a173c0c0836d22f6484c4758111175a06a417e8bbf0a0e043a088d2130a16044217ec6a10d7e00e42b7876085f306444af826704d62a5c30e8bc4856b1b043b3412d8b9e17141c183750dea1c74363927c8253174c1c386630d21044600e8110820f048c083412786fa0e1c60541218b8a0dd439e8bd10d8d041e0c5818d025226e2039d08d24320ad201ac5c503160dd40c7872100e61e2401a86f50de6041a01ac0730b960df439087650316063417c8035025a049c39689be806b1c842e283750f121b643c58191031a164c17e803506c6048448b847d08e627ac33089e6806b0d7428682df0b960df43908765006a1e4c297852b032206040c685d3070e16ec443860311b645f4388875b10821404090891704d627aa280c1910316249c1358a4685fb172c1be87210eca00d41ae85c506ea1e2c3c486d90a020bf22c9c18b031a292409089ec806b062c0c680348a0306440c6836302420d0448b89db08fa198c4f543638322062c493847d08e6291c3308a4286bb062c0c6818f12f604844c742fd86ba0d8c297852b0302143444388db0b250be639085c506ea01cc3c486d90b960df43b285d3070e063c280917d0df20be45e489a3178e0b7c28686e50fca043a17cc1910316060417c82fd0dce047c5308a63125e1ba452f46f9832206040c6818f13d22814501891d1302280417c82fd0dd31e4c16f850d04d6421c372c8dd0b271d6438845018e4217141ba80730f121b643c585cb06fa1d940c5818d0c061b9417c82fd0dd21404501811f14c1140637386d9032206040c6879505be143438988d111b2237490c8a93210e1c2c2dd8501023e165c2c9891d13f627f415a825f0ce21be44ec45018c8e06440c5892f0a02097c52f8663145d1c2e323819103161c2c08f892f0a0211cc52f866114ad1c2e3238191031a24742808473140219844fd46e98b960df4390876503160634374875d14091ba608f856f14c51b9e0c5818d031e264408f89808b771e5416f850d0b761c4a372c6470322062c0c0818d031e29144af8bc913d2268c5e387930ade0b7c286871311b2236c5498501178a19845dc859708e6221a30ec5d3070e18748be40738316063443885cb06fa1c843b280730dca062c522818d023a27a2039c18b031a1ccc39380728dcb062c0c68725006b00d4525407f802201fa371ccfb08523262370c223005d100e35784028dbf15dc0b146c78f1207143c644d185da1b1438f44cb8996134401746b1a3520c7435c46af878e12041e446a791161fea352c3e1078d1a8e25580f88d0f00048d3467b89624962335c5bf0b820f244f183c2852b0d1c0d9829523b5087623f80c70952087425346358c62106a316c30705860a22313d09316ce45e2312c5f307be178c3134621832206341be85d30b960e1c21f86198106182c113460f843e066a305c191031a003c03f45f58efa46b22f7c191031602b22eac1910316174622e80ac8b9b448c0cd45c98316063c56f45c38e2e1b422dbc7590d2e21e22d3c7e702a51656087921f1075164618f87608ad3178438b8628837306e42b1c2ad020515863a3878a8a4f0ba417081c88a430f3438383990856184a23bc2a308ed14261f583c4845b0a141908288845308a41bd822c8a0b0e041bc82e1045606b2280c26b08fa1a22277c2e304de070c10044a389460a241a5817f089713bc22544a386a204040bf844b8b4212a2224c5dd039607241428289069209bc17482a10051088e28b850f078d08861108223005110d61a985a50df21e32215d1c3113d109e026845d082d1046349886322f910362ff85de8817144c38c44078bd606c2201c3f1078d0d661ac85ad02fd0fee2ba876487ef0d4c3c543dd8eca1b5a1e7c59f0e921e221d6c673075319f4139917c863b166c18e43a78d02190a1d2c425072d0e8e67b8760872717e433b438d879a0e5a1c4c00903d20ca21c2c579005d0ca60d7832903610dfe27d810886ef002492d435f8b521e2a1a1c60103950c8e2a684a8863b144403c42dd889a0ffa169c43507ba00ba166c347052b0b8c132c275064600a212bc191031e002412b40a18316063c050425783d200ea12ac013031a063c8a942498bfa2cfa11ac18d031e03ca119c6010789087628785a3005d08262a684188407108c1fc41ef8a261c720e2c62f0bde084a0d5c4f5094906a61778620834f16941a986f90f1105de0bb805700b625020bbc9cd00b224620b4c2130ecd05860b0800d01e1057e2d390da82af086c3a1921d04150546290871e81df0cb42ef862f0ec903662a684a6818f15cc2bc84a6810f07bc15e81c8804b009404340bd804a354a03cc0250fc101de0129188805f) (q (ReplayFast.packedGroup 6 0x6c01a80c318a2342c3408d0706fa1d5431985db0bba1d44390810f03220e1c1ba8313024a159c08989350252094c04480c900a601541158a268253062c1be8387146e08ec1028cef144e086411341138ace33ec68586810d0a1a0c2e5837d0ece315c0c58181031e0ce42c5864b0c920f54053898b022628a43608a330db616ea053cd0b0c9233ec0c8818b070e0dd412980a7125617bc0228c990dc604a2053c38706ea094c68586811a0e172c1be8767014e04b41ef87de825b33ec0c8818b0ba6172c67a843f0c42108c4948c990253015421641259a161a046838cfb0d0a172c1be87670eae19fc62b818b03020e1c1ba818f1322299419c864b0c9228bc52b83ff0226094c42a8a39014e228c36091710c463264062c3df0c41030e00d818b031a051c2e283751a32030c062878b024a1cb43938a64824b214452240c5831606340a3801b1a32030c3ac8d0f006a18e41be8387024a04a45228a1914561c940628a4c8253062c1be83870e5a1c9c50f8a2f14ca03163378669018904960c5818d028e006c68c80c30eb2343c01a863903220df41c381290e5a1c9c4978a1f14ca01fc0928a568253062c0c681470036346406187591a1e00d431c819106fa0e1c522892714321c9403f8a4d148604963368667018b177c2f482268187062c0c68147003634642e5837d0eca00d40878c5714c6292c2b3873306261cd453780c305f6062c0c8893304d606041b687ef02aa015402b88788187063c0c5899505a20b7c51d812d14d901fe11881910316111c09240358036062c0c6814703220df42e985cb070e00d43b28d1900fe1a440618a63149624cc3998a6f025219840f181251469030e1c385d30316172c1be80350eca006c0c681471a3201fc8be86910b8a0dd43ac8d0f018a291439280c3149903162e2818b06ea1cb43938a6501871e2432d8bd080ff291c52f872d14d100d6087818b031a051c00d80c300fe1da401a8231025229643388d0b03521d5c32b8753116a22dc31990eb0f5233ec3ea83f8806b01fc061818b006a28b40628a30806b01fc061818b031a0df42e5818f02d618bc0b381e314b229a433680350ecd078e0c585d3070e45f4330811114b505ae03f80c3021e006c0c5818d028e17140c8837d0ba60e1c3488a4714b206a43ab87530c6605ac23541a99a16062c0c885d3070e1a444988769031a194445688a30c7e190420e80570422020c64c407f8186006c0c5818d028e17140c8837d0ba60e1c62887550ea21a443198757148e2964235807f146205ae0558205008a08ac510407f99f606440c680a702d6107421186e300fe33d20b5c3f922622152061c10f0036062c0c681470ba6172c1c38375088e06a40618c510eaa1a44685863314be29ac3278cfb14620fd4129816b14a1030e22381910316174c1c381e30d2245f409480b1197a030c499808f1469030e1be85cb0185078e2238191031624c4534873d03c628c4092c0b10249078e2e5837d031629a43b381911262297c0c78769031a08c40f18d0b0cde00d20f1c4470322063432988ad114618fc320841d00ae0fd41088413010639c20d4c4470036062c0c681470ba6172c1c3875702ce1a446858a5f0ea618cc67d83f5089a294465e816b888601142f741678eae03ba0a7d14302a5043e00d818b031a051c0c885d3070e26c44dc8911021e26ec348917d022226fc3968d190ea204a4330814e821f062c0c689b91362051c00d85d30b96043c6858167137e1cb431b86391a3226cc4d587530c6633ec221806f02d6111c22685ef197905ae2e28191031606342e989b5033211ac0b4c2310155059e0c5818d028e006c0878d0b0d02341c0c8891108fa09ac0c78971137226c462b818106fa172c3b2876702421c844e087550672162c32586490c6633ec1ea8113135e1b0436589bd136e143436d887c82270c3c16b8836821f06340c8818b1222006c0a3837d0b96043c4df876518a2044c337866d029f26b405889b5024b023c65e41138b960df43b2862f0ece06340c78035806a213c07a410f831606344dc89b1028e006c3ab872d1a3203be3178752806b1b24077401b806a04bc00d410797a21d9c3a940c58ba60e1c33086908073062c0c88927031a26c42e985cb00a6015c2d78a40806b006c0c5818d006a04944d840358256006e0c5818d020e291400d8bc5006a0d141a0887102522ce201ac18d020e27a40c58a450ba60e1c00d8bc50d2245f40888039063e15bc323818f134603145e3850d05be043c0c8895f006a060408988710b321de447d88fd110e421c239825f1772199459c41138ba60e1c348819112be062c52281810252198459c8bb904be165c239884082230df42e58765018707143b3401b831e041c4d180c5178e143416f810f031a27a40c8895f031629140c0837d0b960e1c135847d022200e43b287670186044c18b831b029e2dfc57391e10036302c54b40c3831e268c0c8895f031629140c6834502ce0d0419e887101862ce45c981210032006c2778a96822709ac2ca411184d6143416f831f022205ac2ca41118ade11f419940c5821e041c0c789a3031a27a40c8895f0316291401a85cf070606041be85cb056a031416d82d105ae2a5c5c98b7f0c3a04b45e2887108fa166408887670e3606a401c86d9175a15bc28584748223) (ReplayFast.packedGroup 6 0x43a219cc2ff20e50cde1a3830a86670fdc380431f87ce13ac1e3431b953e3b2a18bc4e7097a1292189c0ff050905ae2a6816b043b087420d430f8a32129217ec571005d0be640a90ab17390bc640a82ad215606fa16fc3eb078d0b6e27d83c685af0674359861285a7224c40a8b551132200c35e863d033d0b4624b90f0856b108c5aa429588b60922135c439005d098618e841a845f14541e0422784760f42012c5f3004908662f4829484130f6c16941ff8d2a45aa0fec69524b103be13080ee83c70b8c28241c38c5e4532053c5f1014d06e62b78590835307fc1c081fc82e318bc2fa416d809a1742042c00d0109021e2f8808682d718cc10441698bf24982062c34d0189059e28c84d082bf01342ea41558c020f220a9c5f30a11054630083c6829f0bc40a8412d869a0f3a094c3cd0731049e24280d4824b18042ef4121906a204a03dc69b00f504462af85bd0ab9043e08a90a502be040a083c2c9050903be3268688819309bc1a781c3049903163a4859f0f15030e44688850d7902c610a87f8810713c4254407b8ed61bc2037c3170b4d007626284a68037062c0c681470036007410b825519d1007600e803586fa0e1c037401d80f6014c00e801b031a00d40c8893f1292244c19b858d0ace0c4c54a407b803a006c0c5818d028e06441be85d30b960e1c64c822b043601ec22186e3128501ee0c5818d028e006c00e838706fa08ac64c821b032224fc4a4807b0e42244c1898567006a16341f980c880f706441be85cb0eca3464396894c803b006c0c5818d028e06440c7801d00f633ec05880010092020c64c8c73085e0d9c67a40b1883a06440c6837d0b960e1c1ba8419082a18cc31887651a320d7c30c8191031a0df41c38c990456015c10d87ab13a21c944ea40838092013464c80b7197901ee20e8191031a0df41c383f30dc6020c037c255044d00760c5818d028e006c01a81910ba6172c00e8211042e086c6748c99001e020c03e8045009232f467d915b011602340d783f910ae41d405081cd0316063c0dc8cee803b006c0c5818d028e00d42e985cb0162007467d84430346014c65e8045034632f40c8818b00de0ff442f87a902d2082a037c07b03461634037864280f722a445590eb0f520fe403f820a80df314c3e5920902d9007600d818b031a051c0c8838706fa0074115843719ea02c4037807b006a030c2ea8cbc818706340c7808b0416207c8e187d107350076058818b031a051c00d80350ba6172c0628445020e030c00e80bf197a02340778ae4803b063c4cc800b074231cc00e8ae0820f031464c818f133a041c05f800b074231cc00e8aee820f32f405b808d18e62c1c00580ef880a000a062c191031a0124006807c818700d42c6833707e6062c0c681470036030c65e81710fea21dc06280ef2266082a077c04d0322062c0b440c58aca1cb429d40c38036062c0c68147006a022c10588171146191439680c30c663462061c18b031a051c85e8d188163006c0c5818d028e00d41be8387016208ac4e78afb15c6159c2c683370626030c0628721019314ec43d87f102a503161be85cb0eca34643968b008187068c0b8814f0fe902c60c8818d06fa0e1c04182270c1601140248cbd034633ea053c5e10e2e188a01cc8af0ca500d600d818b031a051c08780350186029c01c80c501921cf42e5837d0ece06440c681110162084410b821b19d23264024800f00f902c62e7877d07061c740c8818b06fa0e1c077913b0bf619bc3368cef0c6a02c40248cbd045608e450b40ef9a0e0e0c0c8818b06fa0e1c67482271242288c30286071422049c0fd8c990bf6015c4228b9919e903262e5837d0ece342c34080c8818b00e405380c3006a062c0c6814700360312064c1211a0d03162e5837d0ece032406286e3025103162e5837d0ece03141c380ef2222089a077c5cb06fa1d9c062873d032206342e98125010503261088217043633a464c85e9001e44ba062c73d0b960df43b3867f0b8a0dd4685878d0d02341c2f885e10e2e188c06480c5042e44ec67440c999f6108c9428cf4818b342c67d8113025232f402280c48073043c01c8313018600d40c5818d028e006c0c880ef1a161d4c3198cfb020e032431b8113197a04a402285ef088e05a40cc412983160df42e985cb070e110c1158a1a822711345e640c98b8a06440c5837d0ba60e1c5318933144a159c115805301920224226846b14b5041e189819103160e1c1ba8639040a086c5318933146a159c064808904a503be07780c28073030c083862f0ea6044c06181070c5e029c3be818b0322249c01a810f003606340a385cf07060df42e587670222341c38e8a490c0a181c51f8a13024e326402b80391481049e024845b083500e60c58191124e174c2e5805300aa00e42228a190bce049c36a41138186029c083818b148a06340a3801b06fa172c67d81130ece04b40948a40825b18bc0c583f50846290c67a866d108904a631785d30b96049621f85f91089044e06180ef020f043c0c58a450ace064449380a7018600d40c68147003617142e985cb06ea342c3c686811a0e041c319873d19f6292c18f86370c7229048768443089a014c064410786fa172c08340a7818600d4087801b031606340a38c510eaa1d4468586330226293432580a71455044e0c5818d028e)))) (q (q (ReplayFast.packedGroup 6 0x61c08a890100e2262419787ba80e303840048183030e04540228137026a263c038874a826f0844070800903c606240c18187022a24040228181035a0cac04d898b040a04d44c7407180e20322070c1150306061c070813703be2622038c071236104de197822481c306240c18187022a240413b82711312262c102898f000e04d4022409b869e1402038c137000501165f98071030e06040c48183008a038408a8901019a026c4c58205131e0c941f3849083bf085c10d8c9c81c301c402281870312060c0ef890112420cbc07041df80e2011406683b10306061c08a898880e3045403840e18b6a0da41b2818903061b7c0b180e101c624bc2c18925125a24cc35a8253124e0d1c185872103bd094e35a85b506d20d9439681dfa3821d82038c1870312060c4808071065e01d43ad85c702c501c60c48183030e24041b5836906c216c40c08019131201c44c78205131603241a7827104a609344c38647036a0adc0148331065626544c6819503be203c1bb8ce711f20bfc3bc8639132e198c4c940718306061c0c4890105021244038806500051d6e03a884a8e9708144c544fd80760b8c3a3449189fa001c07b42a5826a13f213fc49104fd086615282188e8f0cbc01482750e8d1d2613b827b03591d1e13b803a83d318040f4414780922fca076c2810952129c0768101028d130626084a687cf0b841f342bb85760a64142463b8c76082a39fc7b92386009c1cc810d095603da39dc0f101ee15f40b14449858e112239cc5f30bbd0b36142828703620b340d94737839e4492398ced31e1e14dc79145358e621cdc299853520311cde8118537201d1cc67b38f5d0a623d6a394c7291e923cfc2988f3c8e5345a429b85351f61101e00b84068d1b3f5c2178e928ccb19947fc8f4f0a6e3f92332c6650a6a14c47a646658d1a3d62155c4830cca0aaa393c2c90e0506ae0d584f505922a14083472590ae1c8e45787b48e2b1d647a247138b06058a13fc27f01a9086610c8286843b177410e8418863b0c741da4711884a0ff218ec3b7063a129a387c59d005d0e161da83b30a1e0e12386c3e310c6188a385c239047e3fca375c049009e39aa1c4c5e1071111ae024846a8cf71a5433d415f809a057a0b5c63302d51b2634a86ea8b8717842e146058bc21b22274c5fd09d10aa600982a881df11c4077436780160d9a297c04f0c09147e027852e863f17cc18f42df8be60b7a16dc5fd05b508be28f822e82b305640a146f984763cb237ac04906b91bce13e84108de32d9409446e983a230f2373c45b23510e262f8815307d60e2228ac0070a291986026845d0cc11b9622e83c88c0b18cc302452f8c6614ba371c21708462f8236dc62904fa1a42364c7170d9d1b1e2d287848d8b1dac57546c1891e0fc235fc2391e391af6020803d0d6709ec0fd46078bfa181a107c23f041d1a9e212821517c11436145850d0da91a362998fee8d1314e436a46859f221a743254683885e0e5a21bc437033519c611d86368cdf0bfc894466d8b4a1e2a334c84d10be49ca330c3c502be0f221afc35f0df514ae145852a87131c5c053862904fa14b203dc893119e01ea12bc633083507a612b81e884c31c5c36a415f82be1174130842684db1c5c37d41e987121f3c0f4875f039206c4136834f0a4e00a232fc46902a5195e1a6878c8cab1b5c36782ed03dd09ae319826a86bb18c41ae465387960f0a328c6330bbd192e7bd869b1ef9190611d90730ada195231fc4fb20e118f62ec84fb0e0113be217821f09dd18ee89b86428c6f085c10546218846185a30ec6a7055d18662338457005d185e8e190eb24e1182e22687a68c0f13dc23283c88c0b154c20c45078856141a2fac6c90e9d17be226882a84d711ac2a5854304d515ae0e8823b0ad511ae20d846b083113a627483e9078d10061a7824c8467106c119841686bf1c041a9835e84671004119831d02a91756173871e81bf107406f45d182e20ea434686928b9f17442f285ce8ba317447a045bb8b7617942f490408ba317847a245cf8bd23e022e6c7c1100116ee7db85e11f6516be2f485e71e75169e10d820c8b2b16547e085eb203d16562f485e71f49164e2c98fc10bca41422c9c5e90bc23ef22c8c591203e178c82845918bc2179c80d458b885e087c031456f8efa1d520f0c1d10c1d048609081e08ad71734874456584f6049a2afc03b0fb601022aec27922f914ee83681e1147a230a0ecc2ff03b114be2a9841a8a571d5c21c4515816a00fa286c7050c250aa60f982a90359142e145819c8a13176c2ec83ac8a0f074415742d783b60b5a0eec03d03ba00ea277c5d7212622348e1889521f213bc1cb4437886e190a273d22f09ce0e5a282cab710911406138802889df2b5432143a98bb617643be83a902e1139e31d861089a33c2434c8f0288fb1674256447583a2073c6f8426b809209ac0178451082d11ce2ed85d922a911ae22c826a88870bb438f443fa37204a203ec18d032201f221cc19f0c8a10de44a87fc88671d6439c43638bb20d8a216c28b05a5101616491b687ef0d5c37e43e7868e00a2135c43304d50f5622c84ed0cd50f461a383d0879f17641e743d186920d0a1e7c4e3044612921d1c53721e10e860c7818d01e10db63b4873686c71df437e435d88b6106c35884168683185c380433d8476) (ReplayFast.packedGroup 6 0x63410a820d103e205c3e090f902de31e411c893d142e272402b81a282df08540c8818f016e05bc923922f120624dc11c841d1ac600841ef81768123015412a838303220e1c0c7800b069e00ec1f780a103f501fe02a8255012200d40c8838706ea333c69680a1042a09346ad823902de3ff46408d9700160fbc1a7405580a60954048803500fa006c17981910ba6172c1c3837508820284126807f0302015422381dd030e356c64081a51a59061e212818683bb06446aa8c7d1a4e069611c816e830f06440c38d1f18ea08e405b8954830f08548764181870e0e0c0fc85cb0ba6014c220803518da33046628ccf199208540e7842514e901fe1c38375014209342e585d30122014c2208255006a01f400d82f30322062c0c681871982333c66482150d4e10940c08943159a06948768001028a01fa0c3c18f03160244082838706ea028412685cb0ba6014c220803500aa0ee4003834e812301f400d818b031e040c140809100020e8208fc1cf03ae34ea048c07d00360dd41be818b031a051418586330832106c001818f020a174c2e583bf0bbe0eac620407d8322062c1c383750142077403e804d0156061c056407d8b92062c0c7807d09b60412045c281074101f603e800700fa003405081dd00fa0adc045818b031e040c1568001031a02446368c8704724a4406d8c7302860bcc8504091831601f4000838706ea02841268191031a0df404882f30286047c06d8cbd04aa08e41128ce9193205be05b82151279047e1c18191031606341be838706ea334c6578d01047202dc48a811f124502460c5818f02060adc1c18191031a0df41c383750122334c6578239016e24544918951025a256c08e87d90b320d143fa816e81230ab40008523031606341b0823501b60a041538255002a050c64c8cf519d2343c0488d8686c31a741028cde846b148c1c1837d070e0dd412a823522c248c464a432b8472441a11ac18d031e095407a84ab093e219c83a809125223302048c86521f2023e10a9164811700041c38375049a148c0c8818b031a0df46af8d73198a328c63c80b701b633bc12a85530286089468f8d7705e6085449e892111c602446b4845b128901f60ee808b009201f2045c38706fa022c12a822481170e1c1ba80a1049a07748f180030812103c0458cd301b632f2045c05500b732b406d8c9880ab06440c5818d00b6258c0458acd00aa2772045c08b011e293a0eec0a10a4617140c5818d0b960e1c1ba818f006a17242ab855503ba46ac8db832b0096011c15682c9020a093426d8361046a12ac1b4836b19be32dc1b2885720ea4a421b2c52306c90dae255852306d632b464a869d093e2d7c948436b8a460dac34e8a0886d7334c129821504aa34ca1b4c38706ea09346af8d73198a328c34e849f10d21e8c1b2c3fd07fe111c02d43619b2636846ad8ccf0d3a4a44405886d093e12ac11a435990ae217c83a83518f523862102c205225101f601a807c869f06440c7803c82ef06440c6817713e6258402a8aec86631a54878432b800217140c5818d0b96006c0a18556861f17dc37e865b0c450ade0c5818f056d07be10d85b680b706440c581ef061e0cac02d8921012224f2195c1910316063448a809112210c3e0c5818d00b2023402b89aa83df0c3c02b81ee861f06440c6894500b6246a170c69b0d890ade164810284a749e4102d077252107be0c5818d13be022c4da41df8322062c23480ac83bb17142e58557061215520dec69516910656665820a831308e47fe418788c6093a0c2c2390379060e8b2911724f106060c8818f03b904de26684d3005d04ce1a6830a81c3178c31440d58a32493a064c42521bd028e2cf84a880ef1c740f7830e80e3072413781ca80cf0c9c18540658a26110a022c62f0a5900de1a88108805704540158045030a061c0c18971020201940c488ff000600dc4ba827700ce049c3ed83c2806f061c0c2802b030625c402280650006062447f8071006e123c4b9807704fe03544c1827112ee08144bd90db0b5a16ac14089850cf225fc4bc87490c92065469f4077830a061c0c4802b11fe01c401b818312e20114032800306a20344472806900920d640bf897d130a16842d5898112fe0fd4666807712ee0b1412640778462193c11c8d9b1ab217ec0e34071830e0614015818312e201140808065000601040648977040a25ec86d85ab078501960c281870012001411481df12e901160c281870056062447f8183066225c2015c04506a20194015832b03020b840148071019a094c0bf85bd02c501c60038071008a0cac0c3818905020d440c082e1005204dc3a380e0805701c40228187031201dc15b8325005604cc07080a317e504ce1a7802b856e0c941bd807700e201940228351030e062409980c901c2035401585c1000604c6098817e826701c40328132869f0114198c09917e50ade022807100ca03ec129c13117e504de137803a8267001c2af40fb800e1cea070c90512060814483407780e20194022835103020cbc03b80070e8d01de1c082250012078a038c0fb0089019602280fb000a42bc038806513f101c6002804506a2061c0c0818909fa00ec48182e3019224141028907026601dc1ac817f000609f42d085ab00da01244878679121a242c484864d07ea366a022c07111ca0112038c1890306)) (q (ReplayFast.packedGroup 6 0x1c0c2f8816682671df4099415b85922ccc2fe850f0bbd050e0ad830302850af616582bd005104ee003919e82730a6c150802881eb107c153828501fe0a9c143841f09920d6c07a813b027215dc25b44e58e7a4a1222cc45908a200bc28c84e48cdb01340c84609841e08fc3918818831700a40c581f1035914ee304853a88bf1704318845e8cd706fc331cfc70339196e11c90bf24f1196630081c68c9f352483b910a844b0f7c112464d8e5e1962325c7330cb100f608a803c84ab179c12a456d847e34742b691788c931ef486b80630736053435146398826105c0278558807b000401e445f88be0eb230ece111f4e075c7c94619806e04121bbc61906ee389230cc1cf03a2393a2fac57f0ec9174e3a283fa8a4f0b14038445788ae0f6c1e1436386c6070a104c4f3041112060e88490869b0a2438086ff0bee03120fcc7170bb61774053862904fa07e21a4c69f111901c61428071051105be228816e83971c0437e834d0cd901c603881cb0a4e0d221e8c3210c020f4403884808b9b178c11945cb853e0c120c3c5e50026061a250c42f043e47941cd4139894204e407a45c9809a05aa25fc4a9094e13b425f802e83fb1a548b181fc8b8b00542f582a3030e0a12240c52700510f562f3823286eb1d141ba43c78bb21b52135c481091e02b2112c5e3078e0f1413585e30449082611184030d5e0d3c84583d50a7a0822081c115020516d6151801a8b63144425244658516041a1b5c46506d50ed635283b5078916b615381068b5315f426c4401854e0a12139c62f02e219f413984008b3f0a9c2ccc287050a0bcc102c2ad0409163615181068b0f166c2ad40d581aa1c622c1c56f20be1a6c82e456f8d3e1a7483545678ace40c434f901e8acf1a5c34c90228183013406045618bfa13c42afc4a9094a0f24357859d0ae20822287c5fd07921c0c2d4834d0cce15820d2c049034913863eb88b909c108962d182248563178c00582df05622b0c0a9850f0af2168c135802e836301240b54187868e06cc0d882e3030d09b62f8826c8aaf13e422c83c28a5b38d4289c6950195110e2fb84428a1710bc10d86448a034a2c2dc83df076b168c1da44e5894e129429e84e5005d04d62f386d7002a0a1c07c8327026a1c4a27ec6950e0e30ca269c2811021072630081c8876b00541d983b508fe04da266c42f16a9132e217821f0871131e252852309564382231d1c308c512468e3819c887b2f841068523087a207a242c21523a111f62ec921a88e320043ab90eb24fe1d4a235c4f302ed119e8b186ba88c743ac2c3417782ee12a222ac5db050217d21b1c2850d860d8a227c35d094606aa224c4290b6d110e3be862f0ce90da63198368888311c48cc40ef88e219340778861089d0d4e183875506a60a2221bcac307c229721abc3570f1110ce1b9878885df178c886862505de106e8f9928a88330d1c0c3421984324a6a204c4670cd50fd610b821b1cd50fb6343919e87cf15e41dfc487005d0ee63858ef486930c841a4802881531a7c054424d8d3e09321d5c21f08520e863408436870f14241db4385843645c4396820c8707076c30e924886fb070483b820a86f717e48d043779ff6076c7cd437589421b5a1b5c455005d00de01b817e86d3150c20c4365a02a14cc7b1432f82ea050a119c015098e08ca076c551236e03b48af41558b3a19aa07dc60102aa1abc2ce802e80d7000408a80f100d60cbc07d436182ea04121aec1ab09ea2ccc09f84a8869f17cc8d0908b09e6009418f859d04ca1abc2a0802e868b113439283fe80731a0401c888e863b1a6c3b582ff04762baa17ec11502090b3617f8aea856f18bc2b7426b88fe0fb41d94265894a11f42544255898a08ca06bc6850d3e192a04fc5ab013e12140bf837301ae04543f1424d8a621e9a11bc6330cc108ce11984a4846b075c290401b80360b3210cc01b043108ce00d831c8137006c04d422580360e1209bc01b026d087600d821c8443006c224420980361b820efc01b0465077600d8618834b006c13541a3803611aa0b5c01b02d5065e00d86f48323006c1ae418f8036132a0c6c01b0d61062e00d8220830f006c132418180360822012c01b004902f600d80bc80f3006c03c402f803600ba014c01b005105e691d828682ef006c2ec83c90b3a1abc25283cf05f905be218816f0002105a0b7c3db086229741d940b3809605e4059411f8036002c1f084f307860f1c2ec811f076a422c063847f09721c3a0a2c5cd248d047e2ec83bb076502ee2f99284815714c41fe40a18d2e10ca048c4c9054e1b5a045c215041501fe291871080fb200c285406f842a47dc307405b85e6238a02bc81f11520834322872b0bad015617980ba806b047402e4021839e067200dc07d0036062c0c780350316063403e814500421724001800d00b500860508020806b00d40814021870e0dd402a824f0316063c081807d003600d40ef802080ab062c0c78021020601f400d8191015600d6000808a8043095401a807d00360bcc1c1818b031a0e1c1ba8091004231b466080a1042a09340fc8cc5041a073c40b8a791422270c53890f90b1a04ac2b3823700de065a010c38704aa0e0c04880a103f20dd4126807f00aa00d403e801b05e606440c780571a3e31d411c80b712722414010811f07be254a02bc1910316) (q (ReplayFast.packedGroup 6 0x4b622d85f90c6204b420983c50dce14441038579077d081e22d85f9025a18d41e286e70a2218c4209848707961074027804906420dec0468645052a13e41df8279060a15fc33f822b0c3618540d783d1073a1b4c1458206825b04b40468191009e0dec373859b0ab2171c22d85f9078a0124322863107b20a5411581af0bca142421984108457187c37941af835e0ca411541a7885e08ba096c08d0322013c190837b0dce116c2fc83c507960124318812d07a219fc3f48279034e1e0c144822d06150f461ce83f1042a10d21cece8507a2086c1ce4435885e0e721f8cebd1d7239cc3ac82172272209a1ecc29504f104b61ec837b0322023402786e70b3615642e3845b0bf218c41d681a7050a0a24150813302590f662fc863104250f462178e84873b14141cb4387836e47e4079435796ca0e3213cc08d08b617e431886770fd209e41ab432186420dee22d837a86e7151435a432188b618c41908413011a105c373859b0c7215c42bb85c70a46013c0248645052a0dcc8118ea31eba086c17f820d103a214c050901f054e03e21b9c45b0c62104c373859b0bf20f1404686450a560e1c1ab87890cee0dcc349432188b617e41e4841d011a116c2fc86310cda0f140c8829509f2065c2438321009e3c0c8118ea31eba086c17f820d103e205c3e088a3095e0e747174305860a0eb21cec153075a0d5c87143218bf214ac0c085a508bd0c161ab87890cee0dcc8a542eb805e11142cd841284b3480444587070d9218343b4867f0fd108be8699228811b116c2fc8631045e0234209854b0a860f143738511005e0f6c1f183d90bbd06360e7861c81e7075c308408d860a1074117845b0a3e19142fc86310cda0f141e484f909d60efc0cb818d090e0e740c085810afe0fc4109874d01e60bac2fc83c5079203fc07e84eb07e2023421a4207842e3afa046c7810c0617e41e2867507964684145864705e60c841e8822b00521ce412c868b054611cc118808d040e0e5c5638848840f3f6471787371f49023604685972232081c40f87c1238611041cb8e11248e3b822cbc2170436110674584b11d01023604680db07e9023650e8947161e2c142cb808d08810c1622d86450bf2065c1e286e70a22121c1f0839d060a00bc2c09120860b16f4222422f860a08ba1dfc3c5079213e41df439d8bf20f141ce8656845f17e4322822f08b606ec0d286e70a3e0c4c39d46df8436085c74046578bf20f142438579088919160008190845f116c28f863101ee03e411781a502c61b7c2c0841284f318c432b86e68457461411582790ced14ae22d85b88873085c21184390c8a0a2c45582870f524932130c2610a561812322c4230c891c8e1cd91cd10920a2c84e924d050d1c4e40f88170f82470c87c8061072e007c0cd443d8e1e0a2c14382f308791c3e0cf91cd100212ac875927f094d1c2e34a869d203d1c0634a85828dff1bac74146f7842e3492032c0650df919ae40190ab0cd51ace423884d20ea200c335c1d10cc7198c458463d800e0454098407d80fa0a12290d2830bb20f145f9803d013a159216bc88321f20f340ed82d70a4116a6446881521f242ac335432b83b614820a7c2c9029d09ee0e8832a83f7045439d402b80563192098c5d90445010608a803d008209ec04c81fb06e20ba409880f0844703dc07882230b510dfe1568c3c829f0dfc0a7863c8ba70f2c16d42b985721aca03bc4a70bc20a1c2e980768aa742b421191e4886b0a243a987510c5e10d209ac2a7026903a6000830922be154c07481488deb136c03d42a580020a8c07b8287054a03c2376c23b06f90b9e2788176812708544774035842a02dc8b282390ff620043e287c1006a024a03bc4a5050a1b4c17386f700ed163e2ec810705921a9a27fc5d900e113862c784ff09c1034e24580d285cb0b9417582848dc344249484159808e056236dc8330096011c72d46d7843618ea36ac7070d2a1bb2353c77d2292070c35386fc8da3172c01482990d8b0ae4142446188c200ba361c1d71a910ea623483a88c4f3eb42f4902e8ba3111c11886268adb1a1423485d08763085c2b642778482189a03ac27700ea0ec235dc6db0c450d5635d83551de11aee11c823f1fb91ad629e802e8a331b4436b85190a711ac60eb83cd0e7d16ae27d824905fa04542d580368bdf09042f74491839e124226ec0a509b9102673082151dc90f9e1f3839d081103ee2b8822301f5106600985e505462f9423b8285083206ca357c1db03391a9e3618064861f176c18746a38d2a46f21bbc19306ed02ce2e080b28d0f004c2da43b587c20ed209ac4d7026915be34c856e8a03178c28041e9801207a2130c5e104c1106617184188d0b11a435c45d3864e174a1f3c51707cd01ee34d807a8cfb1c5c2f086cf065a098233cc7010b4a1bf2292c8150f52347212ec2171002207c0cd819f041a082c16a825d051e0cd441b43158846085c86f90ad0a4a2124426909d112a200c106820b0c8a066c0cf833504ba0c543b082d50ec508962f982248ceb123c0694673885e055a32bc5a30b4a19ca241c4830cf90d5611d8f06849f0d5412745a1839e143e10a864e84df09bc12744b7847208fc7fd413f8b420d2c09f817e8783169432b43038c3a38c40e88e1c859717f427883c0818b0b2459984f5018a0a1425484a5069a) (ReplayFast.packedGroup 6 0x1ae27d814f02b5005e022809f002e002c00182a300d644d204fc09f008a005c020c00b00060f84020409f802e01141f78f71013e3d3200bc0cf002e01141518407226a09d410082e31779005e0228017044901f6156807c81a3102c27c8ab9026e125c55840cf9e7a3d3470081cf02163dc434e82f11ee2380479e8f2502163d340e7869d07a501b600a85e7054e247c26b80f9064a47b40368002808b01142c68f5b1e7a0b2408585ad1ede12c434c842d0509029606881f5007502760528bf2808b033c022809d02160024249800300120a8c08a813103bd02760228f6f1ee23cf404e810b1eb63cf47b58f4d03a2049c1e580cf02c32fcc020c03d25060ae45f98007214a040c27c8040824f1ecc215917e813b011404e8f70813f027c156810b0d3a4a0c0e68c18813f4a0c142810303ee07d414f802906960a2204ecf5b1ede042c34e80cf02a60fac5f99283022a027c01e81f703ea0b0404e82090052049c1458160813f2fcc081809f0079011606780451e7a05de0048218808b3dc47a680451ed607440bb810b0d3a3062022cf71019e178420082ad02161a7416f815307d617cc39c84db1126233c37787050c52188c0fa865d008a07aa067c2351eb63d341de8f6f059238040678bbd1e79033e16481cf021612c4142828b0ba6033a1dec5ad046b38047a68f711eb60ef479e91b507aa3dbc08584b1046a3dac1de8f3d0d3a223c83a81bf039a11da1eac3bd1e7a0f3e009821885f30a2c17c43bd82160e3e34e8305839e223c446907521f206fc181cfc7004108862f28ba28357176434340c58952129406282c9035645241f841eb9eda01ec7b941e989560a2c0fe4177855a1002085c10b1eb63da418285d90465054627884ed09c6179c2628329060600ba085c2211ed20e3c08583bd0c0207ac0a8817703d2100c28b84a4877b042c1108f6b1ed23d340f582af0bb217f47b8841f1ede129425582351c0200242da43638de2239a0f5c4f31ed1042e1108f6b1ed20d8c18285dd0c0217e42fe8f4d1eda3dc434d86951ee63dbc0f584f3211612942a384ab097600bc11d83a91c020f941e181dd1da2128c2cc810b0d96134a1d4c12916ca06da1b1cf3d04423dac1828601212e3d321a6c1dd07850c167b482af89e6157a110c34f1ed1082625882d2817b02f425f40a589f609242d580a505f9077e03581b282e712c40fe4167879a0c12079c58f0385014e02981731e79014e0798f430d42173c2f0805302ce37ec1108f3f0d3a3d1c30384e903be171c104869f1d960ea47a4420980a603cc7a182211e7e1a747a385af084602a47a482090efa0d8c79c84550b31088635085cf00a6059c6fd82e702ee0f3c2768f470d363d240ef81eb8a7e13020efc02f06d60f9435c40f38b5e108c35085cf0d0203cc5b183f91056059c42a823f1bf6228c7658643038f42c41fa40f38d42173c34085af0bb2111c2268ecb00a60f140b383cb1bf642c40798e6a82e71a842e7805302ce37ec2d785db0bb2023433081471e863b2c7358173088e0f141e5823f034d05ce2ec85db0cc23b2c0468f43047e16bc35085cf00a6059c6fd81471cd610bc0468f430d0245e445688a307ea190a079c3f50869014e35085cf0b5e176c2ec81eb00a6088479e808d0dd63d0c4fc888d0d0237ec44183cd01e605cc79c81cd03be17440e3422184423b2c2d782af1e860b1e2269288855f0ef42d742218b5e17642ed86611e7a108c23e41eb9cd616bc21786a10b9e08847a183f503d508860468f3d1cd616bc217847c84130b1c27f82210819059e0b38f3f0d323d142d681c882cf072427a81c90c0612a425281070592059c1a641c988823d1c34e8f3f0d363d241ea8f3b079a114400c81c91e8617e410441c988823d1c34e8f3f0d363d241ea8f3b079a11442558129108e222c34082af01e607340e48f3888a3129c06c852321ee3cf2220cf470d2a3d12036c58100da058a219c2150dd9108621084e0860310a410d819b100234943e090eb0601104e16385ff00e1104610a865a8213039c084415982ea05621f8c44b09590ece37d85d50e0505be1ed845102de0efc1d943dd9c4239140e88e148767176c1d943d988a611821e8c4f31a410f1e11f823b1de50eb632383ac877f000420b85dd07890eb611d83b886f3145c2d8436f86de109a196c32d0e3a0de417683dc865b0f1c19686ce860b1a04182437b81820dbe2ee86e4865b0cb43b2435f8bfa11641af43518436085c74242eb802247ba0d1c5bd0b8216fc2cd85a303460baa194c5e70caa15d400e4321842e196a182c1b7114203ca181c3db075e11fc3d8422fa5260f041b7415f8c66109c0af822e852b17cc1ef85e30d7502b609680ac84e317cc10940ad89e20f02016d19f0096206c0568271005909e62138573018108be22e855708620f0c275802e845710740544207805e02f494c41af802a0f8441880e70d7903ee30084a501f612a20cbd0ab06a1060e027854f0439023609680db0c6217e422d8645032e0f1414a8279045602341e484f9091a081c30a81af0322013c1fa81530cda04b413f852b045e19fc1e583f30392060c21a86fe830710d472b8e6d0306373a117c22902a6036c6ff8f3b1d9e39bc1fa80b7126e073c7a581c9858a0722103c5f9082210cc1d6418d860618740c681db1fb5))))) (q (q (q (ReplayFast.packedGroup 6 0x72a033c91f054e10042e182c300cd014e020816100a508ae2b6915682c305840ffc217059201520fcc5ad00d5071e10b80dc82c33cec00b81eb0b5a3d12029c053029e3d740b08f3e80cb041c16480650e4d05867ba81d1002e085c03f819a829f0104062c4f50189044610b856a80a71c8400b8053004a3d7479f8cff1a063de406ac42304ba470c87590ad072e080c1fe84b3096a11bc2c4887480a7010402980d51e7d037621182610956154c8e687570516170a06ac1c51eee0e2411d8e03018f085c31b911722c9014e02085e1174613241ad87410c09010600b805300823d5c0e380c71e9e03747ac81110cca0504401806d002a0a7c7a88f571eaa1c1c79c8dfd0352076c06a86ae81bb010400b8f5703f2031e1e8805280e7135c8c94041802e053c0208f911e8e3454689805300da3e340638f8307a23dec039829f1c1501ce34b88151006223c83a81b70d5e042c8b2833b00e5031e00b85cd1ef6031c0b08e0a818f1a5c68a8d13039e20540858a7f10060cec0ce819b00e70a3c146825b00e5010606381c7002e014c0a780dd092604440ff806d002a01040a08531100608ac14fc3e1049908ae0d48e091c0a1c1c0e8819d01ab2ae414580d48083010470641ff818e0e3c06e41c78a02014a0b0c22b0e1103760638053029e140406e81c7055e3dd47bc81d109fa0f2c0b083051c050376029814f018e140400e82aa81a3037484640c7829e014c00b8f49018e124c08881ff00da1a6c7a08f450a62424c3d1870707fe0ff4223841d079210dc6fd81a90f62075c06841ff802e01b47a28f490a620cc420e8015246d031e0a780531e7e031c7a08f490d3600747a287071126226438a81ff0d6e0a2c2558285094a0ab414f401d898a23d400e83290b0d031e79f814f00a63d2434d8017018e1c540a0888d21561ea445191711c3239ac8728eca818f178c26288f5003a166c2ad80c707be0eba0a7c14f05f20d0c1b88f8286ff0ab402a4343802e05c417c814f002e0d0c06586951f020dc60e8834b842e0d261bf805486870be40a7805302a23dd40e8834285f3053c02983490b9a3dec1a58f8d0d320ac417c434b85ea3e2410b910b102e43e48b282b11c150d26029814f002e05c400b85cd06920ac47014349839e0d0c2898f7886870bd47bb831584763524187d0770c6d0ae688b910a829f005c7a382af029d05460a888f4829f05c479f4053802e014c0a78f651ece3cec7a5830f05723d7c0e88349028243e4855866285733d9c7b2834921f20ae415e8dfe85731a6c15c430f829e0abc7ae407d828201f460c42f9860a382a15ac1d1069243e417c9104829f014c15a814e849b09341e243039cea38648588ed485d3109430b42b58926035c15a42d18a622eea15ec153049b111c12642b98606042a15ad23d002d0a462238290829f005c0a78f7b013e3d1a019c23b213e1e9c399803284eb42c41168e6c83bf10945aa414f80a6005c0a782751eb23d3c34d81de853f136c351427584ea0a7c155cf7501ae425a14fc09f04eb0abc79f418f902a1ea4401888f20ea0a1470c828b045a4414010818e829f005c029814f013e3d2434d84232512223422390d7242a35020a7c14f1e7d08d67bc8423042e16da0efd1dd2511071e34a869b1f1d053e06b8f7d026f108c10b8bbb10f21cb48e8405380a63d2c0a781371e76071c7af4053829e04dc0298f471eae3e0c0e3c2ad042e1ba2029c1df00a60abc7bd4053802e04dc0a781c700a508b621288ba838f005c0e3809f1e9d071e1568217013e1ba47ba407f8c422002029c2ad1e723cfc7a080531e8a110437086a32136223c76584db0f4641d44738dfb216212a403f8e6a80a7014c8a38f4308461a0411d85ef02ce18ec76581c71bf5053e00b814f045a05c47b2422d8e42005c0ef8d131a2a3d1c1168f8d096242b48e1825c845b345468987210d420806211831509320b420a7c137055a1c8400b82011a2634547a38f651ef6053c7ab81c5045a3e22100c137055a005c1008f4b1e76032c10b869506fa3d8c11d81c51ec1080609b82ad002e080411a80251e9d08d60658695046a00947bc4235838a027c7bb822d842e1bb204fc423013d0826179891e8403009479f41f982e23d3a0fbc0cb002d07b610b8055850a0a241458054831f3b5473a90b11c0904de00b8401026e063c7b28f8d03d712c434c82b483bf05c400b418f802e04dc0b8c69d019504de2008721002e04dc6898d151e8e3d947bd814f9f1a118c12e41378802005c09b85131ec504de00b84230196110434a82171ef20a14145870e82630fd48588eca8217073c60c41038516124204fc2170879005e04f813d002d021e38b85e30bfe4a2c081870d010e13dc0f6810b031e19f2081c5b90cb20aac312409f8206027a085c5ff057a00a41fb83428207104c00b40cf902a22346798803110612ac286819c813f3cf47b8810b0d3a491400b404585e62cca00bc045002e02662e28be4802f005c164822d019e011400580031666042c0988f6f0d323cf47a682bb022a043c08187e321ca137404c8029061639c401d827d042a2d2404f41318b5a005a070c5f10e2e2f440fc80e106e20b8c17486790dfa0c3c2e184e50f15049e1ef82da819f3cf400b8107051638047a681cf008a042c0368f6f0d320f4a04fc1711ed9) (ReplayFast.packedGroup 6 0x6920f3c351169207dc14585991e3e3c0c73086ad0d5612820d1c633034601ca056c0d906461534319808309da02b2039c0d703ce08dc03981111e3501ce039828b0b3101ce11d822d045e01244fc873700e63912117c0df1d6908b610a81f78572067a0f3c65101b2153411386cd227e17b206bc0d703ce023411b8f1d0472085c31b881721f2066c8b281cd1c8e0fac94141e78c66035c0d1c2130a9a4a1419180d9011a068c04180ad845e15ec3a980ad0e990726217872282670c3c87440d786e2035a085c1d11079037e0e8832081bb08540c440d7811a0abc8274019808202c400c82c90116063c0fb828f01ae0ad42fc8f7e81af17e47c540b1802e037c02080b104ee1a7416482d10392175c8758647011600643008f590cca238c13b869d111a43e417986010bb20ff40f3841d02162b0c1438dfd05161aba058c0df002e006404582c9008208b42fe80d701623e4413685310c163b6c447907503a208ec41e81b704b502c605880d703a2223c83a8d8b111a43e4182813305e6037429888e281bb183c06e427591c60bcc099c1d105e20a22058cf850a62035c7c2823b05c20d141798ed5050e247c1458133016242c473a422d8032022c16480410e5208b47a48f410ed6016c144891f055a1b547a2408b803201040458275051f063c34e85fd0bf23e220f6c2c503d909d604582c90082037c34e827504ef17f43008f5684eb09b4088822c84db17f47c1422d8bfa3d1a06fc0190082037c00c8f3f059204447ba41f78bf23d0a0c7c5f91eed042e3008f4a81bf18047a7408b8116010430085fd03ee3d5a065c88f012341d419e408b8116425c1648017008217f40658f828117005c02085fd01963d1a00cc0c50082008400c808b0c023d5c34d8f588117006406f808b0042010400b86011eae3d6404883d11e95024644686010bb202446fe83cd03b60b5c13640918c0217e47a98275029e3b3200cc0410bb208cc010808b01be074400c8f671eca01f634d807c80330084020808b01be07442ec85a900323e4434b80911f190066020802101be022c0e885a90d36042c00c85f91f16005c84584f30a46129413283c3095612b41e583990896211c42490a320ea1e8c15691030e220372085c021008217e47c580df0116005c1818e0c81bf01042ec82db008217e47a186011e7200847a48f470d36005c045888d2126435c3d180df1d960a3c6fd83cd105d037e34d844d04ed022e16480410bb2037c00b802105923d04020808b0bee17ec7c28f830d363d440c782ad02161b84116408b85923d040108f85008203147c1869b028242ac3d4808b05a318047a8408b9efe08ec045830505d908b676a8e05216208b473a428fa16239ac21284df0e2109b60678f5484b739ec8588e0a84ab111c0e5c65319e5037e1198f5e817b08542128722804301042fe802080e7072c874402181be01042ec80170c02008404f82d08043005c02085f901be0b242ec82f9062a0954039832704da17642b58021042a096c1478831158612e421d80bc864f3e0c34a8f8084ab0dc47af8f7f098a095441880111c0a168473a4315802e027c06f41cb83962012010c23b039e06dc40290c121f20bcc462802086070f34283927685f3176417c82331ebe0744182827b107a37fc76790b11cdd0be611683052126223c84e9075212e0bb61818e0485b708cc79d40df8082037c0e4c6011e71037e00b82c901be0102098c4b9040d037e7a085d90bfa17e47a180df039237ec3408131083a108c5618f3a826308ec2f781310c75037e7a085f901be3d0a168c2331e950246048835b123e0c9c1fd429b85361b12164c5f300810aae0cb869510290a860cb8814853f08545a4428f9cf21a5473d428d886608541bf426d9f121a547c3407380e63d9212dce0b0d2a3822107c71b24fa0bb414241c78d321a747c6414f902a1ea444788af047e083c305844d0c9501de29f84c280e71a547b14053854e132403b40418a4e0102022c2ad00f5010600b804100a6053c0ea81c703f23ce40398f590a623d547ac8217008a02861068dd30141079e34f85311ea6182c05484251cda1b6c8f341d580a6005c0a781c71e9609847ac414f80a601040a781c71e72085c0ea825b1089053e0298f39029e01047a580170846085c310881f115218dc1d3864304623d4c33f8442838f014c02080c51e9d053e02980411e72053c7a781c71e96085c03681d59eaa1a6440a87a9008a08320e3cf4f1ea2005c0e381eb1ea9071e0e3801681bf223c83a823b1692079c0db81d504220fd476580df1bf5096e2f384d7054e1a3c48f40538082014c0fc423585e60db2099cf851f02381434b8304824f0d641ff4103855a040a039c07309ae19f42fa860480a7014c093804081c30ac41ef80e081bb3b7412d8e0c80cf073c18a40538082014c03585ad0081014e02980dd09260104099853500cd058638b823502c1019e7b380671ec62ccc17988908267014c06e8133008108d6138824909f6199c1364133802e04cc11a82618d3e0b4211ac1eb1f1d04ce38b8161020e2ccc16482a102661bf206ec0dd008203147ae40dd802e03740a78f3f1eea108c33586b310be49c206ec01700a601040a78f3f01ba3df20adc2c909f60b6c1a0815a81bb085c06e823484b742c473e41cba1f244120b0cb330592)) (q (ReplayFast.packedGroup 6 0x1cc002808b22be0a2c1848139166605c479741398476446c31b40fd80e6001404580ed00e6001404580e31e1e457c8db830905160ab407e8217033e1fec87c9075111a070434e869904623c5c78a82c308861a2c09c40fd855a3c4c11d81c121562ccc07e8f16823b12c434c82d281c701cc002808b22be0a2c88d927a80ef455c8274027889a0fe2002c0e3000a01cc03b81cf09e6129408d908b0a8e186408680e7055e17e429184a3050a0ab40df880b0f7243ac01383cb0786111c1ff811d1e2501de071800500e606d40af8ded069e06a423a8df100ee31ac6378493062e1584235908b09e6081c6fb82330a46129420f846d1bd612ac6fa87190d2a1c1c5aa8c33156a10843d341e786b6107c029891f054e0dd2071c15f000a01cc0da834f0352031c071411d89e612940f3810481c706f40fb834f023606d40e48e4f06ee128c062831709e6428c72984a5083e041429c8e5101c61c1c4e3811d142907de08d84a3055e13cc2fc84a5020a38fc0f3c0e7044d0726226807e837b17e415741918c5e1df42fb84830885057e002811b006f422c2798115025a151c01b412d89e60bf2074c77d0c5e0adc3a785750ecd029634c901480ff08e415a86dd21d6025c09583fe806b17c42b4400581b601cc1368035000a0dc478d40059e1e085c2f980050a0237bc781807f22c9023e3d48668800b001408a87e3014a1b42028d157207d00d6039803501b601447878e610852023c6f783e105623c6c0e881e70c1e3c7440086b921d6111c87d408f9cc2073c180405181b600d403980e9045e046c0968429011e014483781f6825b037481a40e98bc60ac47e480e91d6e019c6ec40e981d210a4047828d1c8d03a6146903680d706d40e783dc807f1a7434c8f32806b01cc08d803501b63a8c8078f030852023c0748e2e806b01cc06d80351cc23abc2cf8eb9007e17b403591571d763adc34a82c6807f17cc0ad815f1d7500d606d8073023600d47878425043e04b401f85ed1e36455c0e883ab1e3900fe2f9831f02b6185c1078801007e4242096c91f05e6058c6f781cf0ded00d6039811b01b600d4096415f8d2a48f201fcbf3000e0fac0a9803d0aca00fa01ac425006a17cc30b81459002207c049412d885e023c71d80e980a22fca01ac11b00a22fcc01a81f680e7035c03940bb8c6604b413880ac80e702ec039819105ae03a479f40bb80e606440de80ba809f013c5f940bb838e3cfa039c0bb01d202ec2e480bb00e606440a2815f1eb905160398191017618cc0a28e730cda0b140a38f771eea380c11d8166828b18cc10a866d058a3ddc2b58f74817702ec0d880730322071c10b82d08177071c05d408f843e051404740bb832201cc0e4863301ae39cc7698f5d01ba02ec7ba41c9838e01cc0c883f505a2153425384ab02f6072472b42d182f63b4a0c8d1e90321096e34c82d08323096c074825b03220be431982f10cda3d1c7a1869d07ea2d2212dc1c703220be4765859f1e8a1a64150419184b60a3c0c8425b8322096c074c0e9233d040e8af8103236d096e0c882f90c66096c178866d058a39ec73b8e750d3a032a168c4b10999096e0c882f90c660b4410a804d17e6096c0e7850f0606078437487fb055a222c200866d05e23e247b08c771f0d0c0e3368f7e84b73814336856b1c0d079617981e4838f013c18a4191838e0be40c8804f011a096a0c8c2f9062a064412dc25b1cae37942d08ed684b708e4181825b1b9d0c560748002838f0be45f9804f000204542e5873b05160a9c04685ab062a071c15043159cae08b476b430f842a48d2181c21502f50be624982d685e317f4330407987d201e2176c5fd0ca10b6e0468ee885af06f403982d701b6057c7d242d780e618cc16880db1f7a02342138fbf083a068470a83570d850b4631982c58be619820ded1e903790ae611d8a8d1506427a0dec1bd00e6036c772859f1f8201ac1558fc2837b01cc31980db011a17cc138815b1f7e3f047e1835103790ad6405881f1c31031e11c80c6851f0134592427f839e09de10a834884df17dc353426d842e05ea12dc1cf061e0612109c217246907de72280dd1bb106de34a87c6833b19c472341819e360784730417b86fe094a083c10716660a2c179911882c7001c0b1403f807e09fc315407381b601ca0afc6330182152c13c845d084e057c0c083c282c7172c15381fa821f119411640fd8d3a2052039c07301ae17e42f980fd009a0124087819d02f5043e0da8eb51e3608542088253039e0f74156810e81fb17cc2fc81b50c66046c8f381f703a203f42138369082e09440bd8213088e0eb46c5880b0dba025c08e85cb17e6058c0d489c481fb074420e80fd1d6e05ec307821508ba1fec40090750f82018405a8bf3015e391c11881b681fb067407e823b0ad608546ec81a5834a1cda07ec6330182152c13c845d036a03f401783e909d60f0a0cec1d10426362c40290f9034a0672109c4090ad507de2f985f9036a3ad48278215221608ec40c87c503ee107421384171e36111c1dd8411012a02dc0e6928307b907de5f98b251c8a1c4c80d417b9d6e037478e40fd88ba0f9424583c302da02bc07e817b04de010a0f3ce61043e0e82087c10f051106961458226834708ec53f40d78a9a422a039c651034601cc06b8633042608dc2f181e7063e) (q (ReplayFast.packedGroup 6 0x544155814a82a30074093813f82a20ab4144908b027e428a0a8c1510d2a1b820a8c6e101be1a6c831414f89e6422c25284ad025a02720a5cfd3032e0502098c69701be4192093c3f3069d04768359067047211340198127023a1cd43d4912882471a6c505411d889a217c45b864d05b90076037801c82131a5c0a740f38d363cd200ec44f003a03cc15783d1211617e47788fe11fba148c16e87a32136079c7ef40f389e6131c845401d889e007202cc4a50576107c25e871f06660eca00ec0eb07e60474079810f021200740a885e700b223d426284e3065903ce27982af211612942fc852309560f44079411d81d623b408dc10f00a7132420f84e300a610041538688822309543d3401d821e0074084410f821e402434d900a821f1a5c34a900c82133f8c34d8fe0819f076c1e680ce8207109490d40f3911a1e9c86b844707860f2c1cc8ef10c163f72075c5f3055d02b604680ac81c302341af406b832601aa062c2690a7502ee2f98160810f021c070409f8be60bba04ec59b02a9025e24980ba812b17cc0ad408b86ba031203fc6d90e0101de218816e8057064c015406f8c02149a02cc5410981014634c8fd0808f00ac03b8fbf00a23b942268241005601cc15a807f024e1b74875808b0a46025404b8027236e0c240b282ad02960df4023805880a3014401580771f7e08ec0b38e150d02108c85883510c7501460158077013a3f0c7d2806f00563f0c7df8603036a089c02882a71c2a3f040eb81b6813b180c0fc405980b23a1203bc0770056027477282b5238649dc70a809f236e2394156835104a5027e0158077013a3b9415a91c30bf2027c7e192771c2a01cc045807f088e167c8d4811509f23f0426d87e302fe158c351409f8b32180c0da877d04de09cc1408447056e148c093409d8d0a0f2c23480770c5e00ac2d98e85084a0e5c424909d245208c41ce867f072501de8ab85f90c5e180c0158fa50b2a0bd42898fc30efa08ac0bc8ee50b320a04137406f8a261652028c299035d00ae028809d00de01cc076808b0056001415784f30bf2129405e807703a20c0404f85b31d4d01de2fc809f204901be028809d00de00ac002837103f2413c03b90530bf203ac2d98eb481d705140df86950c42164206ac26b00590276088809c817b422c29f84f308ae04c204ec051013a00ac00280d5211614fc29184f3047600ac0da80bd042a065422383c306f2081c1ed83e5031a143a06ac4f3094a12ac845853f08d607e40f385b3062e08cc7618ec11d4a077434a81ca813b0014015806f0b660a3475a405180a2027406a800500e603ac10a81bd0b663aca075c6e9055a0a14279810909490356037800500e640dc0fb800520e2136c34283cb08d218bc03780730b663abc0f082150ff61ba412c82ad080240e204ec11100a301bc039802b000a40d423580510b660a34758408f809641ba037c06f000a01cc592804b02bd01be047806f000a02742d9827f071e3aaa04ec0050b6602746ea8007233e06a204ec09d042a0744692883d05e61a6434e891f205d0276015800500e638c4003919f02bd01be037808f80e610140af406f811e01bc0158005013a06a4025915f06120a2c153815917e637846ef81731bb5027600281a90096048a037c02b000a01cc037901103a216cc750860f042a1fec2b590751116404c31785f908d21a1431f83cb202e45fc1c390151c5a001c8cf816280df01bc047c0730206057a037c02b000a01cc03784050116023c2d9809d1bad023e08d810f013a03cc71f406f8056001403980db0116012c037830902b22fcc6eb406f809608548af828b054e067c3ff889917e638f4721867b1c8100ae0378005005615448ff919f01d60fb201dc215084a4732015c00500de012c592803b005601bc081806f22be0a9c14585cb061201cc71680050b66023c6ea80e9045a38ca015c03b00de01cc015810302361c8471d8c89190a457c15380d51c9100ae015810300dd00b60ba802c8057047403780050096046c390915f236e048c15385f30b6600ac6338ddf0c42097208ec06f00e6457c14582a7023a39020cec6991c81052644d812f8932127486f4123842a0c2421281c1028a148c3e08c9f029101be280806e80c7048c03140fd839e0d2a037c02500dd023e2968e3680df00ec039808b01fa06a4002806f1c5e073c18085b31d4501be2f98005035201cc045806f0c5e11a434291570c2a1fa433b8781025d01be2f9808f00de019c2d98eb6811f023c0ce412f848e1b42037c1cf00de04bc0e042018e9a0f043a9403b807600120fac649102d02f605e830d038103f603981a901fa085c02a82ad187a073c0fa41f7a0e213cc31f903a83eb0d3c71d40fd800a197c03981a9000a42c40fa828d01f906fe40a8803037d07d61a790368077001c08a87e30da207d4066803a83831c4442a885f21f206fe3d48092835301cc0afc0db011504e623a883d1b9903f60128eae807b2fcc0a983eb007a159494140e39d461a64754400581fa01cc002808b22be46dc076828b055a038c2408073000a022c1848f111e3605c45998f2881fb03f403980050116457c18480ed0516038c09c862f22ee10140af8f03042e108c21c8471033d057e39081711e16338466e81eb040104e603980050116038c8af828b01da057c09c8f1c82bf) (ReplayFast.packedGroup 6 0x1674059412581b60102091d0530d36415208fce4d0d36392a03fc07f0b061a5c830411d9d761a6c75e411ba1d6009a08bc1711dd90446588829119e5040e0818e84812b02540fc4037847e00da082c21b1d0502f605e881a81f700c47d840f581b60062075c0db0161039e02683d904ad039634c869f1fa5038609a82a709ae229c03640658eb22ccc11a806481b344a483b818481af036c00b40bd847a092a056c6970541028e212889a813b000c02080b1031d025e2fc8ed680fb1094054407b842a1492038c215041900de29883448063011c0158fbc804b1a0436b4021888e42d2001c00309e61294010845d06de00dc1f383c2804313cc2528003004a00c427984a50952008403d403189e612a425285710042000c08f803100e100de279800308ba0dec01b836e80f70f4404e84ac806313cc001919f06c2045c018834c80e312b40be814e804b05d402588068043000c2799071004a035c25284ab01ea01c42b0807b005600847da8fb91f6601f47db407b89e6035c038802501ea000c838856101f6129425580bd00f63f9c7f68feb0d2a175c8e181291c3e42c40108e93010706fc7ca407ba02e404c7eb901500fa4042038c02100e203d427984a5095612a42918025000615848388083005616cc0648e891d0e3a2c11d8e8d03fa1a5403d408389e6000c25284ab0952148c07d856111da032404186950b663a72041c4f301f6000c2d98e9a80e313cc00190710ac2009407d84a5095602f407a802100e200ac7d38fa91f563eb403ec70704761a54233807b918e427a038cf931fc23f7c34a81bf0b663a42033c53705fe283a02cc3051ba9014e22383cb1a81011610d8b4880730f341c140038042000a01bc3c30a8a01e200ec42f0b09000e1e88003008a00742b08eec803b014c00e808d000600dc02280670bfa13c404180390a8a0162033c07d011a3cbc033812d1bed014e2278003008a01bc77e4045803a000c03e808d0db201ec16d804500e63bbc05180530ed606d4128823b146e3b2c095831c808b000c03d801d05b6023476f860101f602b403884db008a3bba03dc01d000601ec04b80530d36023406c8ed7060a20546f987a9028e209c10a8e6481b31a6c1829093213a0a7c19c8e57028e379204bc003006e007403d808d1e62019c6fc814709e639a416f82150ad63caa03dc01d000600dc7628097011a01ec0378ef880f71a6c40a880301b2238c29184a909b601ec156839f0509036617982ff05123b3415686f501f5025e0378efe80070074001807d09e6041425280e70b3101f676284a28007000c037807d089e3e7a03ec01d000601bc03e8ec51e7101f6001801d01ae01bc7d0808d1f361dac34d908b0a4608fc166400381d6000a029cec5003900e604b85f309e2020c252853d01c20b2c0dd80d88007007476280390006014c25180df089e3e0c85182ff0409014e001803900de00dc00e8ec5089e00740468f57200a0bfc11f811b213d000e01c80370006037c22790648073014c34d82a1003a3b14029869b00de007404680391ea212dc597403980a61a6c00e806f011a20543d480391ea6209c072821523de3a6201cc69b0ed608fc01c40538db200dc0018053027d000e03e806f006e0074046900709e60abc84584a5030612ac072800323de103c74f83c3042a0f2c68e907b0731028e36380a30f0901f6037807d089e3f8406f902880fb01bc01b801d011a0d5403e869b102a427c0cb82ff1d8a3d2a03ecfe301be40aa01bc0d7003b06f400e84f3089e422c07d852300fa3ed47718fa31f723e5401b8fbb0d36238c5418a0a806f007427980fb1f2a0d3c7d984a509563b8c12083a91c2603b401b407d89e603ec00e844f069e04448238fe9207e00ac0e8807d20910446845852309e603ec1a7844f003a044478b80051de63c64788869b04e9044627984a5095603ec00e844f069e044407683c7023a04940918fed01be410a092cfef01be4112091c69b04aa2c4208ecfd701be4042088c4f301f6113c00e84a302223fb4015814e8223128c85182ad09e6129425580fb003a044408e826507860f2c1cc8847238641d40e991031fdd047600e834f09e603ec25190a3055a044425284ab00563f9c01b802b09e6007470f841f06563faa088cfd70056048c80c40e580020abc10e854509e60392084c5f31f31039625280e50c3103661f18372815b153431984930c020494173832301b2080442780ac800b3bcc0028ee28197111c188406989a6146200ec021003900be1f08ac306ce000c24580690a3900862358686803b0074017802b004203b425184f3004a0f4485184a51dce3b8415684ab06c600dc6f34021837a0074017802b01da128c01081090195008601780ed07e600740e48020821300ac27982af214612948a282ad09560d8c0968e1681970f447d4402f889e04240de8127005e3bb47748eef1dce1a6c279908b094a148c25588e305e60a1c14581fd1dd623d40888ee0805f049c08481bd003a00bc79780531e523cdc7998697019503ce1799084805f049c0848053003a0fcc0799093060a1e8c279908b094a148c2558571023a15241ff8111088e0f0c1bc802f07b60f946f5411d89460f440a740f38d2a03ca084c109024e014a084c1bd02960074093811d02623f340848fd4826304c4150414b803a)))) (q (q (ReplayFast.packedGroup 6 0x62c34a82bb1e4100fe15180130d3200fc0688df480eb3c6c34c8f268087000c34385e9002600bc05282a30b962f941838085015a03d40c582a905ca07cc08c80f10afa01d426c8517008503d62cc90af1bdd02b6040868705460a141568be5060e172c2f480130d3203d4858818b05520aec10880ac81eb16648578df4810b004c04086870bca021405282a3050a0ab48af819301d603d42cc90af1e3503d634c80db0b9d02b6129803e814b0214343808100260a8c5f2828522be0bcc15680a501d602b4343842300260a8c2e58be501020bcc8af873b0bd2045407a869901b6382207acdd901e7086c0fa85a6815b004c0408687010a17a41518285055a457c5f282f3014a03ac056819d1c7503ae47386b1101502962f285e90326029421180eb0d323b042e780e38a66283a052d0350d3216ea042c0030d0e17a40408013005e1c2c15185cb17ca0c1c04280a501c61a6481080d11c5d038e15185e90026064c31380d11c69029601780810d0e17a41518285055a2f9417985e501e6004c4738809213a44a485784d0810b00bc04086870bd202945f282f30546457c07180850d320d9450740a5814a403a079d02700061a6480d40eb80263ad41518be5043619241798817041903a634385e9010200bc38580850d3216348174085805e020434385e917ca0c1c15185cb0e161794009902105761664113802909a240741238085088609f40d640e783620c8c0b582a306260a92069c2390df102b6151915f0b9602b2068c2bb031502065f282f3010102b600981fa81030a8c14282ad102a004c60c81cd035a084404040a18c6609c2042c44303221572017c003005e00ac04c80730a0203ec017802b013201cc0028015010901ae2de806a811f08ec35f406b8b7e039a017c00301320384035828f0a0200bc175808f051e002a047c0d3015901ae050802f0a020384047821700d60f84068868501a622345a490f9209e078475b40d181a203a40e8865b019103a6828869720a90346446923521f20602035c06b0691023e05080e10a0200bc06883e1011e1a6434f807f1d8e412c83185fd03a20eac06e83c520d211a479a408f87c2002c047868501d6223487c922503c2036c73b400b87c20454290800a81a30284017850101c20344069c09500fd034600a80ad233e223487c821722ca036c6e781e11c0902b644690f9042e084c8b281388143028401780e10159032678f86971e4502b600a90af012a460c03f809d0426229417f8f228143005485780e10a0200bc54f82170142085c5a481250bf2084c4528ed705fe3cc2050c6990d3e418c0c48f34810b467c07a402f813200ba036c6970d3e3f02017c005002a467c147806d000a025403f8015233e006439490e5010a028417f802e8143424c0ec90f0810b036c7e2402f820a02847db400b801600ba03fc56f00fd015e0378f968043086c02b4007800618f2002c00702960084003806f1dbe01cc0028095022d008600380211dde1a7c04280ad1dc601bc0038edf05b603cc48f40ad800e00840428eef0d3e14c4003806f1dbe247c17980ad210a3ba2056c91f05e6001c50780f91cb102160038eef0d3e01bc76f80851dc60ae416d4085800e3b8477584b11dde0fcc29880c91cb20034056869f00de001c76f8ee9210a2d2405482ff042210740428eca815b01bc2fc9183029d00ce25890e08043001c777869f00de3b7c07080211dd208ec849909d067248a47658a9f1cb100860038eeb1dde023477180070a621a7c87e88911cb20bfc18d40078006001c0378f97006601cc7d88031008e172c11c80d11f4a108c0568fbf22ae07142c985131f8618b415d80290c5e03a43be868b05e600843f440d180e63ec40188015228248dc7df841d015b046c15a403380de000c0038f971f8a00cc7d880ad0b3e3f02056c697011a3efc40a87a9067e282c1678d311a6a44a491a866f05ee0bec13180d08067001c001806f1f2e167c00180071f8a3f0434b80ad1f4a0fcc0378f97047200cc7df80d3153e2cbc04e40d38bf2040a056c00700063f140378f9701c202b47e04033889a00ca003c159000e01bc06d8f39038e10147ca81711f3d001e0ac806f0212056c7ca808d1f3608fc1288fa102be00040068007123e10042d682c11cfe383c1798f9f0f0e02dc3b5860905c2256c223852301a610520adcfa10a62056a07cc00d153e03e20adc0db1e72247c1798a9f141e39fa084c15900de3e847ce815b1f2a02347cd823f02c23e4c258808d1f361a7c0af8007012a383c7cf8111087e04220b0c15900de056c7ca806f02b200540afc0db23c63ce20adc15900de3e842988f9d02b63e4c25880c91cfe003406d91831e71056e03781591f420054298869f01b63ce48c190fd1cfd03fe2f383b481f317e448f8401054e0d1c185832501f203c426784d506d603fc1e441598b3e02540ac4051812a01420acc0510541055691491370a15054604a8fb8829f036c0ea414b80063b9209fc0952075049e34f8126826b393434b8e4882631a7c34e8f36814f19fc053412d87961452031c7c100c504ae10f842f00c104360ed83cd0bae205444691c31006220c27340f7885e08fc012405f842a1c4c68e4023895603e407b814d021a017c1c88022825346e41c640518d3a0142073c54b01cd049e34e90328167) (q (ReplayFast.packedGroup 6 0x64008802d003a00ac75e81371d5d007600c805108ba054c029821500860f141e5801d0289014e0468003007e3adc75a823b06a23ff2028c0190056000c0188215028a010c174903d0d3604fa021c02b000617f42f985f9024615ac082402d805600b406d80350086117402680bf01a20c140df8dcf1bbe011e0ba881b0496026c2004043805600b401a80db060a20543d480890006039c02180a300e20bcc07d40438096000c6f18dd7012a020402185311bc2016c6ee403589321a7c34e8035028a03d48e1839b008e0e6420e845d017e0f2c1df4047812a413201ac003006100b6001802d060a0422016c02b000603f46ec811f005a05142fe845d23860f141e58682805b000c6ec811f1c7610940a285fd0c2d004600c8011005a00bc01a88e500a2011c8f480db007e0b24767827b1ebd011e00c8011005a42c401ac02f008e003406d9095039e460c6ff402d802200640168051006a00bc0158053042a0a7c08592351e0e3c14786808d057a3c02029c051006a00bc72e827b007a3a92028c02f008d00b600c8011005e00b410a88cd008f00ac0018046805b00d4017802b1d5a1a7c40a87a9005a3a9c19c813b1cdd00b6342846907ca036c0168e6e806b00bc01a802b00a2085402981cf107a104434f8f0c80a738e46f5869f246901460158ead1baa397434f9230806b00bc01a81cf04ee00bc0158ead0d3e016201ac03f005606d471c8dd50d3e085414f883d23a238cc0c682ff0d0a11a40b4802d1bfd004600c80110056000c028803511ca014c0179023203a3d7480d82ff0476054c1f5909f088e159c07280a70c81014e01a88e5002200ac001802f204640747ae83390122206201ac0110056000c017901d1d4608ec14f82150ace039408c856b039a406c1f5803480a30064008802b000600bc80e8e2f0346011e04a80e4808b0254082401180220114046802b000600fc0da88e5013a42c4023802f2046403c80d8d470196054a023c045216200fc04688e5013a00ac00181d1005e408c78182ff01b100460228003008e01440088e2f018e3c0a008c01101fa000c1128e4480a3011c001802f01be3c0a023c0450056000c02390e51c5e406c0e790950006408c2b3869b0175011e022868520e21444234860321ca1b0486282310265011602280470bf200ac001805100a60854036901b1e060fac2089235039a159c01a80e480db17e4046800301fe0ac406a405380063a8c1588eb480a300ac00181d100a203740858f0301fe0322028c02b00a501160238003008a01440e7802f1d46104478140539cc208e4018910680a300ac001803f1c5e045c72280f3010e047a022c05100a6011408540539cc2011413d40519bb203746f74047800602340158685008e197c1f09023201e3a8c80d821503a2042c0f08d250ffa1cac44a9170808f000c015802f1d4638bc10a81cf187a20f415684010acd01160e7802b04ee00c604a8102803300fc0028019009a479c01f80050062011c05f804d08ba2fcc02880d1008a247c1799085008e00fc002804d00622fcc028845d011a00fc002922d01b608c440d8f42808b023401f8e8b008a3f2a028c03f011a01cc001869f01e23f3c0428e1a808f00fc002804d23ce00c4046803f00e601b434f802f01663ea2018c03f000a013404680031f7e00bc2d98bf31f4a3a140428e14803300fc0028031008e16cc028803f01c6247c1798019210a3ed200cc0e300a2247c179908500a6038c01f8e8900fa0062071c03f00a2038c74180451f69038e01f805300a20ae474480eb1f95014601f80050b661a7401f815100a2247c1798401055a1a7c83e8019923e0bcc01f8e891f9e48fc071801880a300fc0284053807e014c01782b91f5102ce01f86df169101b601f802f1f5d014e34c80530d3a00fc01785ad1f59014e01f802f1f55011e0188047007e16cc0024047807e001406d80b3003100c601f800301de3efc11d8003007e3ec4916803f000a16cc001802f1f4a00c4036840120f2247a018c03f00063a14212803106a2011c029819881df00fc00286850796000c7d8802f1f4a16cc023c03f000a02247428425074a43d487988490b12427444a839d034e0e1407780471f89046610a9202822f37bc1878dd8821306fc6ec40d39bde1a7c6fc40c981921a7c0694105a0b61a6c82c4103823a1a7c34e8ec881f7010c6f640f98056084c09b8f2281eb109409740f3826a1a7c34c8e5481e33a1434f8e8e81cb049c810869b2045026e0a1829b013501660df805880db01b40728fc48177000c05d902081d712c40ef40e9852e078c14240e7802e039c2128dce81cf005c0548e0c81ab40d4828844920a9034e34c8f3481a312c46798b55079610741df40c3872a146c24f40b380960202056c0951c9501d62148074814b1a5c3ac80c2810b08ec10d81a70ce6007c327408182ea1a1423480d480ff02f4245824a807f000c01f8013010208642c6807e80eb424c878909d112a0e12021ca8b009605d4197815d0aaa166c17e80b2807f010c0738013010a42bc042801301021a1c2f485e5054616640748285055a2f9418385cb00ea03ac01f40858026010c05f801301021a1c2f485e500860a8c2cc80e917ca0bcc03a80850d32398421780f2810b399c046842f01a60094796403f8546004c01f8def1e3e) (ReplayFast.packedGroup 6 0x2c40208f528097038400b404787f2009c22386b91fe500be1e78016805701bc0158047005e001a023c06f0056002c002808d1fe60eb410a81190416017c0e6881f1c421f048e18061025a0e5a017c06f0056002c002821502263fcc2fc802c80372a7c74a401580060006000801501323e8200ac0011ff201dc74f80db1eb22c9404a850101c2012c806802f2002005c0058015042a20f400d81db09b61a9471540158bf201ec80340019fc63fe40338a9f1d3e0004003808301450006027845d00da00040018ff9002a3f8c02d801701b6011c7ac404f802a3f8c0408e9f009e38ac00580b7011a401c11f8672809f000c7fc804f00c9005600a806d80da478c7ac407f849601fc05e848f077d016e0018ff9010212c402d40838d3a02548064081800601da028c00f0315011634c8050805f00bc022407d807e001a02dc05b1ff2036c7ac8081000e478c02780131f4201f4679408181463a7a03ecff9096201f4715407780ee3fe203ec07d00ee3a7a03ec42f0736212442687bf100604ac00f860e80ef036c54f8f5880db000c03640679ff2019606d8f5880bb1a74094405b8d321a5c7fc403d8006015a01bcf4f00760e8a011c219002d006e35191d105061fe200bc0031fea036c7aa801b1f3a0a8c8af900b00b600dc7ef8ced1d361094055885b10d6215486b87bd10ae1edc298858d007a004c00b90030bf2467c00582230186045471380b70045016e0038017011a400a028c01b1f3a17ac00b9003007a1a7c0e1900a806f006c04c8f9c805b0ba40a2401b91be000c7fa80950079005e00b800300b5005e7aa80171f3a006c04a810f153e3a6c10a8065009600b4118838b016a005c7ce8215021e20548e887c305e601740a6832e805b005c7ce8215020e082c087908280373d5400b802d01da10140038ff502e2402200bc01700063fd406d91751ea9005e009900b0036001c00b800b215e467c74d80671ea9006e00b800b009a422200bd00b00063fd406d8f5500261634804803723c6001a006d1e31e9d001e00d800700a23f5a003c00d01ae247c00383091fde1a7c54f820908323e542428e92800f005c0038f94802f3f9c04a8fed0d3a01dc70f80db002e23942778e92801b00347f54077821a3f9a032c52500150036006806501ad00360288fd709621a640068e9300a213347eb406580ca2a7c7498699050a0a1c0418187000d01968c180511fae0a8c7ca828b09623a4c7eb82150d1a4732028c01b01c23fac34c809911be3e52003c099000e0f3c7f54007800e006e0018fe4800f01443508fd71fce12c4032843f1c3e0024003801a80cb0a2c0fe80951fd9014634c86951fda022c7f2403b88463f92019ce2121623a52005c0031dea0144779800b1de2019403e80db1d9a00cc2988eff22be0a2c184852309622f9487f80050076396a032c00b1de2014477980031dea036c766923f010e3bfa028c0031dea014477880771dfe1a7c849909d00ca47a472d406580063bd412d807d123e0bcc2d34051802a038403e80511dfa01dc77f806501021194052408180ee3bfc2559113076e396c20e81ee80cb000c77a80771dfe1a7c449885301c201f40288efd0bb2178c032405181c21b64028807c80ef000c0428ef48017038403e8501012a3bdc77e80031dea1a6436c870700a2002c40a888d1de637a4401888300ee184c1e58099000a1abc145808f1dfe457c040408f80063bd412685d9093602a203bc1cd03b6091400240519dfa000c77a86990d42023477c80511dee1c1c4468883001637a403b83cb0d02183203bc0031dea1a6444688830d0212540e681db000a0b640f4840680a301dc04680508017002c0018ef5153e0202043c0031dea14c42d6808721d61c4472d8a9f0a523b32043c0031dea20e477e4085838e020606d8ecc80fb01bc0088efa805700fc015800480e73d2c06d8fd8808317e4020406d81b63fe202dc0db1fe9016601f807280a70d4c0144051813e0a54348838108350116070803c80871a7446f403d8d3a1a64804403584323fd2018cfe71dee0684711402d838e3d5200ec0db00ad004600c8011003a00b401882a1006a00c440a87a900860c140a3808d005637e46f98339028e00f2021c03500620234022804301b6014414f804f1dad01460278e56808b073c0d1883d1cc9010e6e6829f1be500d601882a1007e00d402188e501b602c404b8040808700c401a80db060a00f654f8de4806b00c40218035008a042c051803d1e2101160158e69026e397a021c031060900d66f680a31b9900c6136802b012a04c2016c01d000600b4018808d011e48b2018c02d003a00640088213000603e4787402d803a00640188035011a051c01640358062007400c80110086239401f809d000600ac1368f231e1e1cc417f86e2805b000c047802b006a01142cc828b0e6e393434d802c808b06946f74043800609b407e8dee8063007400c8043008a000c046808f005600c410a8119041605ec0e887a91e46032478d814107123c82022c01d0086023400c8003005600d401882150a1e073c0bd80d28087007400880190056000c01882150086000c10a814505d205ec787401d8b66007201ac003008900b600180ac803b0064008801d11be00ac01a401d8032004401681a100320044016801d102a1ea440180930006))) (q (ReplayFast.packedGroup 5 0xfc7a7882704220a8c0d985e51fe210fc2668e210057051c74a4025803a007c012807c804712c401140258d3e00fc0468013017e002c1e780170962036c0d5858d23c63d5c7a9823f0221007e001803f0026098400f80218d2e00d200fc003007e098400f80750035007e001826107e600fc01b401d80060044037801f000e3e4c211801d00ae07ac0548017247e000200fc01d000a2a7c09d801e803b01bc0088f390006004400e401f88ba01fc05f40158006007c00a807300563f6200fc00311be007c0ff8ff70d2a012a00fc8df01c2011200ac193042e00940168015000e010429490eb0041005601288df0d3e005434c8017003e064c8f480a100863a5a016c0250057237c34c869f002e48fc00a40258006007c74a8025000e051c0468e211fe600e47f8802b03fe3fda015c8df0d2a1a6c00b80a10101009610b8021000643ac10184470846085c00f8d050bf217cc7f98ff1022600e401980628043200440f88ee803f000c10d842f003e00840038025005a17cc7f883a7112a00c2012c01f0042019c003401f8006007c2178193043600943df909d112a1d0c2c5820b00e2142c12f83350e56005446391cd00ca06e447488230486022424c802a804b007c217821b10920e6c0328025006322ac3d4821b0ffa016c0cf40258ffa067c0cd82d5085e21241cb850b0c860c6483688c310520a4a00fc21b004a10bc2eb9093102a1fe48dd87c1112a200c321819b05aa031400f8742804b10bc10d80210bae424c00390eb213a225492b86368043085c1f9842f0c8e064c0248063009a11740128231015e02d409587bf0f821ff442490930042067c1cd80150d5a00f400b4025809210bc1058025034e1c4c1e58d4100610126217823f1a3a03dc02f811902ae069c40f881704ce11ec8e190f90736067c28182d502420f5a021c05900de023434c869d002e00f4005804300b2071c8a7404380b20ec407b844704923a7201ec0e1014218cc2138279007a16cc222403d846e1764319842708ba01340378489091600f40b6824f015d00f631980e100de0164021803d000a3e4c7cc804d084e0bb45f9841d1f3e0174707404380b201bc0248217045203840e3807305da010c176863300b2237c036805500d21d5c03b806b019a117421380c102da01e408083c280ef002c128823f02aa2b4c3408e96809307fc02480e100de01644fc81c70087000c039807b00ee3fc40218ffe80f7000c71080431c5101ce001807280ef033c1e6838300db000c7f9869d2009019e212814880cb1aa435684ca80c707b40054061885e086c34a908100c6474202dc8c700e1013e00182228083) (q (ReplayFast.packedGroup 4 0x449c79c4001803a04f4000801d000e000c01f84791fb1001e001803f1d22086c7ec80130432005c5f286991349000600e801b000e0024000803f0d3200ba000c013000e00fc0058023000601f401f800116aa107429784cd23d239b2005c0db000d002600e801b0006001c01f8001053a004c5f28687054608641798309060e179414280170d32175c8e891c30422036c0d68f5105c649dc01481f11bf9001e001803f00020034001803f000e0f3c00b86950b1a3fda003c0090006424c3d1803f000e007c74a800f215e002c01d8003007e04a40138ff1057e3fca00fc0030bae470c01f8425074a2d8c09483cb088e35047f84009800600fc710800702ee0a7400485d72386007c1d28e9517ca1a1c15183070bb2013c1728050803f000c01f8e21000e0f2c01d800321261e8c14e8009007e43c45b180470a46111c00583c521620acc2ee80e900a50036001803f0002000c01f80b91d2a0034710808d2112013400583b9016e19ca006c003007e00ac001803f00120034001803f0012086400b801f00c23fda00fc003007e002405f800b0c6608847f880f7011a3fca00dc01d004a007c03e8013004200b42558721054626a400d8287050a0c9419b401b80060a8c01f801b03ca0a1a010c003007e0082016c01323c6000c849909d0026) (ReplayFast.packedGroup 0 0x44037801500020264001800100de001400c805701b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38748 : (runProg 6 (evenMask 217) (s38748,get4 s38748 0) p38748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h53 h54 h74 h75 h85 h89 h99 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38748 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7622,(R u65 Z20 65)⟩,⟨Z1040,Z5183,Z1040,Z1040⟩,⟨Z1899,Z5798,Z1899,Z1899⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6785,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z296,Z3759,Z296,Z296⟩,⟨(R u89 Z1281 89),Z5332,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2061 112),Z5998,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2841 54),Z6949,(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨(R u75 Z557 75),Z4734,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R Z1489 u25 25),Z5479,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2248 48),Z6322,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3049 u121 121),Z7129,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z777,Z4916,Z777,Z777⟩,⟨(R u96 Z1652 96),Z5621,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2389 112),Z6544,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3252,Z7476,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3525,Z7752,Z161⟩,⟨Z1133,Z5218,Z1133,Z1133⟩,⟨Z1929,Z5832,Z1929,Z1929⟩,⟨Z2674,Z6811,Z2674,Z2674⟩⟩,⟨⟨Z336,Z3800,Z336,Z336⟩,⟨(R u89 Z1340 89),Z5377,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2110,Z6048,Z2110,Z2110⟩,⟨Z2946,Z6993,Z2946,Z2946⟩⟩,⟨⟨Z622,Z4769,Z622,Z622⟩,⟨(R u96 Z1546 96),Z5503,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2287 112),Z6351,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7156,Z3105,Z3105⟩⟩,⟨⟨Z920,Z5001,Z920,Z920⟩,⟨Z1751,Z5685,Z1751,Z1751⟩,⟨(R u112 Z2431 112),Z6622,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3318,Z7500,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3619,Z7805,(R Z191 u67 67)⟩,⟨Z1167,Z5259,Z1167,Z1167⟩,⟨Z1972,Z5862,Z1972,Z1972⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z6860,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z377,Z3831,Z377,Z377⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5413,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2168,Z6114,Z2168,Z2168⟩,⟨Z2985,Z7024,Z2985,Z2985⟩⟩,⟨⟨Z664,Z4803,Z664,Z664⟩,⟨(R u32 Z1580 32),Z5543,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2328,Z6386,Z2328,Z2328⟩,⟨Z3139,Z7405,Z3139,Z3139⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5072,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5734,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u112 Z2474 112),Z6692,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3378,Z7549,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3680,Z7832,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5304,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2018,Z5950,Z2018,Z2018⟩,⟨Z2821,Z6894,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z497 74),Z3868,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1440 96),Z5454,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2211 u11 11) u35 35),Z6163,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨Z3006,Z7085,Z3006,Z3006⟩⟩,⟨⟨(R u74 Z714 74),Z4859,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1630 32),Z5569,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2349 48),Z6424,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3181,Z7449,Z3181,Z3181⟩⟩,⟨⟨Z1014,Z5111,Z1014,Z1014⟩,⟨(R u99 Z1848 99),Z5764,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2550 113),Z6729,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3436,Z7595,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3501,Z7630,(R u65 Z64 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5187,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1906,Z5807,Z1906,Z1906⟩,⟨Z2647,Z6790,Z2647,Z2647⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5338,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2070 112),Z6003,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,Z6955,Z2865,Z2865⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4742,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u89 Z1511 89),Z5484,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2259 48),Z6328,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3055,Z7134,Z3055,Z3055⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4922,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1656 96),Z5645,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2403 48),Z6556,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3260,Z7484,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z178,Z3570,Z7757,Z178⟩,⟨(R (R Z1144 u85 85) u118 118),Z5222,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u54 Z1934 54),Z5836,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2678,Z6816,Z2678,Z2678⟩⟩,⟨⟨Z346,Z3816,Z346,Z346⟩,⟨(R u74 Z1347 74),Z5387,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6064,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2952,Z6998,Z2952,Z2952⟩⟩,⟨⟨(R u9 Z630 9),Z4775,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1556 96),Z5507,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2304,Z6363,Z2304,Z2304⟩,⟨Z3111,Z7161,Z3111,Z3111⟩⟩,⟨⟨Z926,Z5056,Z926,Z926⟩,⟨Z1755,Z5706,Z1755,Z1755⟩,⟨(R u112 Z2435 112),Z6637,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3328,Z7527,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3635,Z7814,(R u65 Z227 65)⟩,⟨Z1192,Z5265,Z1192,Z1192⟩,⟨Z1980,Z5866,Z1980,Z1980⟩,⟨Z2795,Z6866,Z2795,Z2795⟩⟩,⟨⟨Z382,Z3849,Z382,Z382⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5417,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u74 Z2172 74),Z6130,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2990,Z7036,Z2990,Z2990⟩⟩,⟨⟨(R Z669 u73 73),Z4808,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1600 96),Z5550,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2334,Z6391,Z2334,Z2334⟩,⟨Z3147,Z7410,Z3147,Z3147⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5088,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5745,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,⟨(R u112 Z2479 112),Z6708,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3388,Z7554,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z277,Z3701,Z7850,Z277⟩,⟨(R u32 Z1219 32),Z5308,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2022 99),Z5956,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2828,Z6900,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z502 74),Z3873,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u96 Z1450 96),Z5462,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2223 99),Z6294,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3018,Z7091,Z3018,Z3018⟩⟩,⟨⟨Z739,Z4879,Z739,Z739⟩,⟨(R u32 Z1637 32),Z5576,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2360 48),Z6434,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨Z1018,Z5143,Z1018,Z1018⟩,⟨(R u99 Z1853 99),Z5780,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2557 113),Z6735,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,Z7608,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3512,Z7742,(R u65 Z68 65)⟩,⟨Z1095,Z5193,Z1095,Z1095⟩,⟨Z1917,Z5812,Z1917,Z1917⟩,⟨(R (R Z2651 u50 50) u51 51),Z6796,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3769,Z320,Z320⟩,⟨(R (R Z1328 u10 10) u25 25),Z5360,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R u112 Z2076 112),Z6024,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2890 u118 118),Z6961,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z590 u11 11),Z4751,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1521 32),Z5491,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),Z6340,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z7146,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4932,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1723,Z5652,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z6568,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7488,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3593,Z7767,Z182⟩,⟨Z1148,Z5231,Z1148,Z1148⟩,⟨Z1951,Z5848,Z1951,Z1951⟩,⟨(R u113 Z2719 113),Z6842,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3821,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1378,Z5400,Z1378,Z1378⟩,⟨Z2144,Z6080,Z2144,Z2144⟩,⟨Z2959,Z7010,Z2959,Z2959⟩⟩,⟨⟨Z646,Z4780,Z646,Z646⟩,⟨(R u96 Z1561 96),Z5528,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2312,Z6373,Z2312,Z2312⟩,⟨Z3118,Z7169,Z3118,Z3118⟩⟩,⟨⟨(R Z933 u81 81),Z5062,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1760 u97 97),Z5716,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2460 48),Z6644,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3337,Z7539,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3658,Z7820,(R Z244 u85 85)⟩,⟨(R Z1197 u85 85),Z5281,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u99 Z2004 99),Z5870,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6878,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z391,Z3858,Z391,Z391⟩,⟨(R u32 Z1419 32),Z5426,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2179,Z6140,Z2179,Z2179⟩,⟨(R Z2994 u121 121),Z7074,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z692 u10 10),Z4815,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1604 96),Z5557,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2340,Z6400,Z2340,Z2340⟩,⟨(R Z3154 u121 121),Z7417,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z993,Z5097,Z993,Z993⟩,⟨Z1838,Z5749,Z1838,Z1838⟩,⟨(R u112 Z2484 112),Z6717,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3395,Z7564,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z284,Z3713,Z284,Z284⟩,⟨(R u96 Z1235 96),Z5313,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z5960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,Z6938,Z2833,Z2833⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3878,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1458 96),Z5469,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 Z2229 99),Z6300,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3025 u51 51),Z7097,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z748,Z4904,Z748,Z748⟩,⟨(R u96 Z1644 96),Z5581,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2375 112),Z6440,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3228,Z7466,Z3228,Z3228⟩⟩,⟨⟨Z1027,Z5147,Z1027,Z1027⟩,⟨Z1870,Z5784,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6742,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,Z7612,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3519,Z7747,Z141⟩,⟨(R u54 (R u21 Z1104 21) 54),Z5211,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R Z1922 u97 97),Z5816,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2670,Z6803,Z2670,Z2670⟩⟩,⟨⟨Z328,Z3793,Z328,Z328⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5369,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u9 Z2093 9),Z6042,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2901 49),Z6967,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u74 Z605 74),Z4758,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1532 32),Z5499,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2280 112),Z6346,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z7151,Z3099,Z3099⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4955,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5671,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6608,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7495,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3615,Z7800,Z187⟩,⟨(R u21 Z1160 21),Z5242,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1959,Z5857,Z1959,Z1959⟩,⟨(R u54 Z2749 54),Z6847,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z356,Z3826,Z356,Z356⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5409,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2164,Z6096,Z2164,Z2164⟩,⟨(R Z2968 u50 50),Z7019,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z654,Z4785,Z654,Z654⟩,⟨(R u32 Z1576 32),Z5537,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2318,Z6377,Z2318,Z2318⟩,⟨(R Z3130 u53 53),Z7398,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5068,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u99 Z1796 99),Z5727,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2467 48),Z6664,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3357,Z7544,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z263,Z3665,Z7828,Z263⟩,⟨Z1201,Z5288,Z1201,Z1201⟩,⟨(R u99 Z2014 99),Z5914,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6887,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z3862,Z405,Z405⟩,⟨(R u32 Z1426 32),Z5430,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2183,Z6156,Z2183,Z2183⟩,⟨Z2999,Z7079,Z2999,Z2999⟩⟩,⟨⟨(R u74 Z702 74),Z4822,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1608 96),Z5563,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2344,Z6417,Z2344,Z2344⟩,⟨(R u54 Z3163 54),Z7422,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z1002,Z5103,Z1002,Z1002⟩,⟨Z1844,Z5757,Z1844,Z1844⟩,⟨(R u113 Z2506 113),Z6724,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3403,Z7590,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z289,Z3739,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5322,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2047 48),Z5978,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2837,Z6943,Z2837,Z2837⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3883,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1476,Z5475,Z1476,Z1476⟩,⟨(R u99 (R u75 Z2233 75) 99),Z6312,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨Z3044,Z7103,Z3044,Z3044⟩⟩,⟨⟨Z765,Z4908,Z765,Z765⟩,⟨(R u96 Z1648 96),Z5585,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2385 112),Z6448,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3235,Z7471,Z3235,Z3235⟩⟩,⟨⟨Z1036,Z5164,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5788,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6747,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3488,Z7617,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3496,Z7627,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1041,Z5184,Z1041,Z1041⟩,⟨Z1900,Z5801,Z1900,Z1900⟩,⟨Z2628,Z6786,Z2628,Z2628⟩⟩,⟨⟨Z297,Z3760,Z297,Z297⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5334,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),Z6000,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u54 Z2843 54),Z6951,(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4736,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u89 Z1498 89),Z5480,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2253 48),Z6323,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3051 u121 121),Z7130,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4917,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1653 96),Z5622,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2390 112),Z6546,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3255,Z7477,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3536,Z7753,(R (R Z163 u2 2) u3 3)⟩,⟨Z1138,Z5219,Z1138,Z1138⟩,⟨(R u54 Z1930 54),Z5833,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2675,Z6812,Z2675,Z2675⟩⟩,⟨⟨Z340,Z3810,Z340,Z340⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5380,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R (R Z2130 u97 97) u121 121),Z6050,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2947,Z6994,Z2947,Z2947⟩⟩,⟨⟨(R u9 Z624 9),Z4770,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1547 96),Z5504,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2295,Z6352,Z2295,Z2295⟩,⟨Z3106,Z7157,Z3106,Z3106⟩⟩,⟨⟨Z922,Z5007,Z922,Z922⟩,⟨Z1752,Z5692,Z1752,Z1752⟩,⟨(R u112 Z2432 112),Z6624,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3320,Z7523,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3620,Z7806,(R Z192 u67 67)⟩,⟨Z1173,Z5260,Z1173,Z1173⟩,⟨(R Z1974 u118 118),Z5863,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z6861,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z378,Z3832,Z378,Z378⟩,⟨(R u89 Z1399 89),Z5414,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u74 Z2169 74),Z6116,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2987,Z7025,Z2987,Z2987⟩⟩,⟨⟨(R Z665 u73 73),Z4804,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1581 32),Z5547,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2329,Z6387,Z2329,Z2329⟩,⟨Z3140,Z7407,Z3140,Z3140⟩⟩,⟨⟨Z967,Z5073,Z967,Z967⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),Z5739,(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R u112 Z2475 112),Z6696,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3380,Z7550,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3684,Z7841,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1212 32),Z5305,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2019,Z5951,Z2019,Z2019⟩,⟨Z2822,Z6895,Z2822,Z2822⟩⟩,⟨⟨(R u74 Z498 74),Z3869,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1444 96),Z5455,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2217 99),Z6164,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3009,Z7087,Z3009,Z3009⟩⟩,⟨⟨Z721,Z4868,Z721,Z721⟩,⟨(R u32 Z1631 32),Z5570,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2350 48),Z6426,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3190,Z7450,Z3190,Z3190⟩⟩,⟨⟨Z1015,Z5114,Z1015,Z1015⟩,⟨(R u99 Z1850 99),Z5766,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2551 113),Z6730,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3437,Z7596,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3505,Z7631,(R u65 Z65 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5188,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1907,Z5808,Z1907,Z1907⟩,⟨Z2648,Z6791,Z2648,Z2648⟩⟩,⟨⟨Z308,Z3764,Z308,Z308⟩,⟨Z1307,Z5339,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6004,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2873,Z6956,Z2873,Z2873⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4743,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R Z1516 u85 85),Z5486,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2260 48),Z6334,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3060,Z7135,Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4923,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1657 96),Z5647,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2404 48),Z6558,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3261,Z7485,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z179,Z3572,Z7758,Z179⟩,⟨(R (R Z1145 u85 85) u118 118),Z5224,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u54 Z1936 54),Z5837,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2679,Z6817,Z2679,Z2679⟩⟩,⟨⟨(R Z347 u67 67),Z3817,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u74 Z1353 74),Z5388,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2136,Z6072,Z2136,Z2136⟩,⟨Z2953,Z6999,Z2953,Z2953⟩⟩,⟨⟨(R u9 Z631 9),Z4776,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1557 96),Z5508,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2305,Z6364,Z2305,Z2305⟩,⟨Z3112,Z7162,Z3112,Z3112⟩⟩,⟨⟨Z927,Z5058,Z927,Z927⟩,⟨Z1757,Z5707,Z1757,Z1757⟩,⟨(R u112 Z2436 112),Z6638,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3331,Z7528,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3639,Z7816,(R u65 Z231 65)⟩,⟨Z1193,Z5266,Z1193,Z1193⟩,⟨Z1991,Z5867,Z1991,Z1991⟩,⟨Z2796,Z6867,Z2796,Z2796⟩⟩,⟨⟨Z383,Z3852,Z383,Z383⟩,⟨Z1404,Z5420,Z1404,Z1404⟩,⟨Z2176,Z6132,Z2176,Z2176⟩,⟨Z2991,Z7068,Z2991,Z2991⟩⟩,⟨⟨(R Z670 u73 73),Z4809,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1601 96),Z5551,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2335,Z6392,Z2335,Z2335⟩,⟨Z3151,Z7413,Z3151,Z3151⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5091,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1818,Z5746,Z1818,Z1818⟩,⟨(R u112 Z2480 112),Z6712,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3392,Z7561,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z281,Z3703,Z7852,Z281⟩,⟨(R u32 Z1221 32),Z5309,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2027,Z5957,Z2027,Z2027⟩,⟨Z2829,Z6932,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z503 74),Z3874,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u96 Z1451 96),Z5463,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z6296,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨(R Z3020 u51 51),Z7092,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z740,Z4900,Z740,Z740⟩,⟨(R u32 Z1639 32),Z5577,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2361 48),Z6435,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,Z7462,Z3222,Z3222⟩⟩,⟨⟨Z1019,Z5144,Z1019,Z1019⟩,⟨(R u99 Z1854 99),Z5781,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2558 113),Z6738,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,Z7609,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3514,Z7744,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5197,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R Z1918 u97 97),Z5813,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6798,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3771,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R (R Z1330 u10 10) u25 25),Z5362,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R Z2892 u118 118),Z6963,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z591 u10 10),Z4753,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1522 32),Z5492,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6341,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z7148,Z3077,Z3077⟩⟩,⟨⟨Z883,Z4933,Z883,Z883⟩,⟨(R (R Z1733 u33 33) u50 50),Z5658,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6602,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7491,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3595,Z7768,Z183⟩,⟨(R u21 Z1151 21),Z5232,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1954,Z5849,Z1954,Z1954⟩,⟨(R u113 Z2724 113),Z6844,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3823,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R (R Z1381 u11 11) u25 25),Z5401,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2150,Z6088,Z2150,Z2150⟩,⟨Z2962,Z7012,Z2962,Z2962⟩⟩,⟨⟨Z647,Z4782,Z647,Z647⟩,⟨(R u32 Z1573 32),Z5529,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2313,Z6374,Z2313,Z2313⟩,⟨Z3121,Z7170,Z3121,Z3121⟩⟩,⟨⟨(R Z934 u81 81),Z5064,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1761 u97 97),Z5720,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2462 48),Z6648,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3339,Z7540,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z247,Z3660,Z7821,Z247⟩,⟨(R Z1198 u85 85),Z5283,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2007,Z5871,Z2007,Z2007⟩,⟨(R (R Z2809 u51 51) u53 53),Z6879,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z401,Z3859,Z401,Z401⟩,⟨(R u32 Z1420 32),Z5427,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2180 74),Z6142,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2995 u121 121),Z7075,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4816,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1605 96),Z5558,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2341,Z6409,Z2341,Z2341⟩,⟨(R Z3156 u121 121),Z7419,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z995,Z5098,Z995,Z995⟩,⟨(R Z1839 u35 35),Z5750,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2485 112),Z6718,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3397,Z7565,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z286,Z3716,Z286,Z286⟩,⟨(R u96 Z1236 96),Z5317,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5970,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2834,Z6939,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3880,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1466,Z5470,Z1466,Z1466⟩,⟨(R u99 (R u75 Z2230 75) 99),Z6309,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨Z3031,Z7099,Z3031,Z3031⟩⟩,⟨⟨(R Z749 u11 11),Z4905,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1645 96),Z5582,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2376 112),Z6442,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3229,Z7467,Z3229,Z3229⟩⟩,⟨⟨Z1029,Z5148,Z1029,Z1029⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6744,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3460,Z7614,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3521,Z7748,Z158⟩,⟨(R u54 (R u21 Z1105 21) 54),Z5213,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R Z1923 u97 97),Z5819,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2671,Z6805,Z2671,Z2671⟩⟩,⟨⟨Z329,Z3794,Z329,Z329⟩,⟨(R u89 Z1337 89),Z5370,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2096 9),Z6044,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2904 49),Z6968,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z618,Z4760,Z618,Z618⟩,⟨(R u32 Z1533 32),Z5500,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2281 112),Z6348,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7152,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4957,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5678,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6613,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7497,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3616,Z7801,(R Z188 u67 67)⟩,⟨(R u21 Z1161 21),Z5256,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1963,Z5858,Z1963,Z1963⟩,⟨(R u54 Z2750 54),Z6856,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z357,Z3827,Z357,Z357⟩,⟨(R u89 Z1390 89),Z5410,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2165,Z6100,Z2165,Z2165⟩,⟨(R Z2970 u50 50),Z7020,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z658,Z4795,Z658,Z658⟩,⟨(R u32 Z1577 32),Z5538,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2319,Z6378,Z2319,Z2319⟩,⟨(R Z3131 u53 53),Z7401,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5069,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u99 Z1797 99),Z5728,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u48 Z2471 48),Z6668,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3359,Z7545,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z267,Z3666,Z7829,Z267⟩,⟨(R u32 Z1203 32),Z5290,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u99 Z2015 99),Z5922,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2815,Z6888,Z2815,Z2815⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3863,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1430 32),Z5445,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨Z3000,Z7080,Z3000,Z3000⟩⟩,⟨⟨(R u74 Z703 74),Z4825,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1627 32),Z5564,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,Z6418,Z2345,Z2345⟩,⟨Z3165,Z7445,Z3165,Z3165⟩⟩,⟨⟨Z1005,Z5104,Z1005,Z1005⟩,⟨(R u99 Z1845 99),Z5758,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2507 113),Z6725,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3432,Z7591,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z292,Z3741,Z292,Z292⟩,⟨(R u96 Z1244 96),Z5323,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2048 48),Z5980,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2838,Z6944,Z2838,Z2838⟩⟩,⟨⟨(R u75 Z544 75),Z3885,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u21 Z1481 21),Z5476,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z6318,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨(R Z3046 u121 121),Z7104,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u75 Z767 75),Z4910,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1649 96),Z5586,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2386 112),Z6540,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3236,Z7472,Z3236,Z3236⟩⟩,⟨⟨Z1037,Z5167,Z1037,Z1037⟩,⟨(R (R Z1895 u5 5) u53 53),Z5791,(R (R Z1895 u5 5) u53 53),(R (R Z1895 u5 5) u53 53)⟩,⟨(R u113 Z2614 113),Z6779,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,Z7619,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3498,Z7628,(R u65 Z62 65)⟩,⟨(R u21 Z1044 21),Z5185,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1901,Z5803,Z1901,Z1901⟩,⟨Z2645,Z6787,Z2645,Z2645⟩⟩,⟨⟨Z298,Z3761,Z298,Z298⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5336,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2065 112),Z6001,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u54 Z2844 54),Z6952,(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4737,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u89 Z1499 89),Z5481,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2254 48),Z6324,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3052,Z7131,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4920,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1654 96),Z5624,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,Z6548,Z2401,Z2401⟩,⟨Z3258,Z7478,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3564,Z7755,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1142 u85 85),Z5220,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1931,Z5834,Z1931,Z1931⟩,⟨Z2676,Z6814,Z2676,Z2676⟩⟩,⟨⟨Z341,Z3811,Z341,Z341⟩,⟨(R u89 Z1342 89),Z5381,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6052,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2949,Z6995,Z2949,Z2949⟩⟩,⟨⟨(R u9 Z625 9),Z4771,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1548 96),Z5505,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2300,Z6361,Z2300,Z2300⟩,⟨Z3108,Z7159,Z3108,Z3108⟩⟩,⟨⟨Z924,Z5028,Z924,Z924⟩,⟨Z1753,Z5702,Z1753,Z1753⟩,⟨(R u112 Z2433 112),Z6628,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3322,Z7524,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3632,Z7807,(R u65 Z221 65)⟩,⟨Z1181,Z5263,Z1181,Z1181⟩,⟨(R Z1976 u118 118),Z5864,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z6863,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z379,Z3842,Z379,Z379⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5415,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2170,Z6118,Z2170,Z2170⟩,⟨Z2988,Z7031,Z2988,Z2988⟩⟩,⟨⟨(R Z666 u73 73),Z4805,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1582 32),Z5548,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2332,Z6388,Z2332,Z2332⟩,⟨Z3141,Z7408,Z3141,Z3141⟩⟩,⟨⟨Z969,Z5074,Z969,Z969⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5743,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,⟨(R u112 Z2476 112),Z6700,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3384,Z7551,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z275,Z3697,Z7842,Z275⟩,⟨(R u32 Z1215 32),Z5306,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2020 99),Z5953,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨Z2823,Z6897,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z500 74),Z3870,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1445 96),Z5456,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2218,Z6168,Z2218,Z2218⟩,⟨Z3011,Z7088,Z3011,Z3011⟩⟩,⟨⟨Z724,Z4874,Z724,Z724⟩,⟨(R u32 Z1634 32),Z5573,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2351 48),Z6428,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3208 u118 118),Z7451,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z1016,Z5137,Z1016,Z1016⟩,⟨(R u99 Z1851 99),Z5767,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2552 113),Z6733,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3439,Z7605,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3506,Z7632,(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5189,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,Z5809,Z1911,Z1911⟩,⟨(R (R Z2649 u50 50) u51 51),Z6792,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z309,Z3765,Z309,Z309⟩,⟨Z1322,Z5353,Z1322,Z1322⟩,⟨(R u112 Z2073 112),Z6008,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2876,Z6957,Z2876,Z2876⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨Z1519,Z5487,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z6336,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3061,Z7136,Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4924,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1658 96),Z5648,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2405 48),Z6560,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3262,Z7486,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z180,Z3589,Z7763,Z180⟩,⟨(R (R Z1146 u85 85) u118 118),Z5227,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u54 Z1941 54),Z5845,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2680,Z6840,Z2680,Z2680⟩⟩,⟨⟨(R Z348 u67 67),Z3818,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1360,Z5389,Z1360,Z1360⟩,⟨Z2138,Z6074,Z2138,Z2138⟩,⟨Z2956,Z7000,Z2956,Z2956⟩⟩,⟨⟨Z634,Z4777,Z634,Z634⟩,⟨(R u96 Z1558 96),Z5513,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2306,Z6370,Z2306,Z2306⟩,⟨Z3115,Z7167,Z3115,Z3115⟩⟩,⟨⟨(R Z930 u81 81),Z5059,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1758,Z5712,Z1758,Z1758⟩,⟨(R u112 Z2437 112),Z6639,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3333,Z7529,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3641,Z7817,(R u65 Z233 65)⟩,⟨(R Z1195 u85 85),Z5267,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1993,Z5868,Z1993,Z1993⟩,⟨Z2797,Z6868,Z2797,Z2797⟩⟩,⟨⟨Z385,Z3854,Z385,Z385⟩,⟨(R u75 Z1406 75),Z5422,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u74 Z2177 74),Z6137,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2992,Z7069,Z2992,Z2992⟩⟩,⟨⟨Z671,Z4811,Z671,Z671⟩,⟨(R u96 Z1602 96),Z5554,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2338,Z6396,Z2338,Z2338⟩,⟨(R Z3152 u121 121),Z7415,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z989,Z5092,Z989,Z989⟩,⟨Z1834,Z5747,Z1834,Z1834⟩,⟨(R u112 Z2482 112),Z6713,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3393,Z7562,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z282,Z3704,Z282,Z282⟩,⟨(R u96 Z1229 96),Z5310,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨Z2830,Z6933,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z504 74),Z3875,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1452 96),Z5464,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 Z2226 99),Z6297,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R Z3021 u51 51),Z7093,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z746 u11 11),Z4901,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1642 32),Z5579,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2362 48),Z6436,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3225,Z7464,Z3225,Z3225⟩⟩,⟨⟨Z1022,Z5145,Z1022,Z1022⟩,⟨Z1856,Z5782,Z1856,Z1856⟩,⟨(R Z2574 u118 118),Z6740,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3455,Z7610,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3515,Z7745,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u21 Z1101 21),Z5205,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1919 u97 97),Z5814,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2666,Z6799,Z2666,Z2666⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3773,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1333 u10 10),Z5363,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2084,Z6030,Z2084,Z2084⟩,⟨(R u49 Z2895 49),Z6964,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4754,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u32 Z1523 32),Z5495,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6343,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,Z7149,Z3078,Z3078⟩⟩,⟨⟨Z894,Z4935,Z894,Z894⟩,⟨(R (R Z1734 u2 2) u33 33),Z5668,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2409 48),Z6604,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7493,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3613,Z7797,Z185⟩,⟨(R u21 Z1152 21),Z5233,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1955,Z5850,Z1955,Z1955⟩,⟨(R (R Z2731 u85 85) u118 118),Z6845,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z353,Z3824,Z353,Z353⟩,⟨(R (R Z1383 u11 11) u25 25),Z5405,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2153,Z6092,Z2153,Z2153⟩,⟨Z2965,Z7016,Z2965,Z2965⟩⟩,⟨⟨Z652,Z4783,Z652,Z652⟩,⟨(R u32 Z1574 32),Z5533,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2314,Z6375,Z2314,Z2314⟩,⟨Z3124,Z7171,Z3124,Z3124⟩⟩,⟨⟨Z936,Z5065,Z936,Z936⟩,⟨(R Z1762 u97 97),Z5721,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2464 48),Z6652,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3341,Z7542,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z261,Z3661,Z7822,Z261⟩,⟨Z1199,Z5284,Z1199,Z1199⟩,⟨(R u99 Z2009 99),Z5872,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6882,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z3860,Z403,Z403⟩,⟨(R u32 Z1424 32),Z5428,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2181 74),Z6144,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z2996 u121 121),Z7076,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z695,Z4817,Z695,Z695⟩,⟨(R u96 Z1606 96),Z5561,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z6410,Z2342,Z2342⟩,⟨(R Z3157 u121 121),Z7420,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z997,Z5100,Z997,Z997⟩,⟨(R Z1840 u35 35),Z5751,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2487 112),Z6721,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3399,Z7566,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z287,Z3733,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5318,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z5974,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2835,Z6940,Z2835,Z2835⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3881,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u21 Z1474 21),Z5471,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u75 Z2231 75),Z6310,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3032,Z7100,Z3032,Z3032⟩⟩,⟨⟨(R u75 Z761 75),Z4906,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1646 96),Z5583,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2377 112),Z6444,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3232,Z7468,Z3232,Z3232⟩⟩,⟨⟨Z1034,Z5161,Z1034,Z1034⟩,⟨Z1873,Z5786,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6745,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z7615,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3522,Z7750,Z159⟩,⟨(R u54 Z1113 54),Z5215,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1924,Z5828,Z1924,Z1924⟩,⟨Z2672,Z6808,Z2672,Z2672⟩⟩,⟨⟨Z330,Z3795,Z330,Z330⟩,⟨(R u89 Z1338 89),Z5371,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2102 9),Z6045,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u49 Z2907 49),Z6969,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u9 Z619 9),Z4763,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1534 32),Z5501,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2285 112),Z6349,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z7154,Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4961,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z5679,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z6616,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7498,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3617,Z7802,(R Z189 u67 67)⟩,⟨(R u21 Z1163 21),Z5257,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z1968,Z5859,Z1968,Z1968⟩,⟨(R u54 Z2754 54),Z6857,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z359,Z3829,Z359,Z359⟩,⟨Z1395,Z5411,Z1395,Z1395⟩,⟨(R u74 Z2166 74),Z6110,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2971 u50 50),Z7021,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z659,Z4799,Z659,Z659⟩,⟨(R u32 Z1578 32),Z5540,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2326,Z6380,Z2326,Z2326⟩,⟨Z3133,Z7403,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5070,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z1799 99),Z5731,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u112 Z2472 112),Z6672,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3372,Z7546,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3668,Z7830,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1206 32),Z5291,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u99 Z2016 99),Z5930,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2816,Z6891,Z2816,Z2816⟩⟩,⟨⟨(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),Z3864,(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25),(R (R (R (R u9 Z429 9) u10 10) u11 11) u25 25)⟩,⟨(R u32 Z1431 32),Z5450,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2192,Z6161,Z2192,Z2192⟩,⟨Z3002,Z7081,Z3002,Z3002⟩⟩,⟨⟨(R u74 Z704 74),Z4848,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1628 32),Z5565,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2346,Z6420,Z2346,Z2346⟩,⟨(R u54 Z3166 54),Z7446,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z1009,Z5106,Z1009,Z1009⟩,⟨(R u99 Z1846 99),Z5759,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u113 Z2511 113),Z6727,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,Z7593,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z294,Z3756,Z294,Z294⟩,⟨(R u96 Z1245 96),Z5324,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2050 48),Z5990,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2839,Z6945,Z2839,Z2839⟩⟩,⟨⟨(R u75 Z545 75),Z3886,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1482,Z5477,Z1482,Z1482⟩,⟨Z2242,Z6320,Z2242,Z2242⟩,⟨(R Z3047 u121 121),Z7105,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z768 75),Z4912,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1650 96),Z5597,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2387 112),Z6541,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3248,Z7473,Z3248,Z3248⟩⟩,⟨⟨Z1038,Z5178,Z1038,Z1038⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5792,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6780,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3491,Z7620,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3500,Z7629,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5186,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1905,Z5805,Z1905,Z1905⟩,⟨Z2646,Z6789,Z2646,Z2646⟩⟩,⟨⟨Z299,Z3762,Z299,Z299⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5337,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2067 112),Z6002,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u54 Z2853 54),Z6953,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4740,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1505 89),Z5483,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2255 48),Z6326,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3054,Z7133,Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4921,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1655 96),Z5628,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),Z6554,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3259,Z7483,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3566,Z7756,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5221,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u54 Z1932 54),Z5835,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2677,Z6815,Z2677,Z2677⟩⟩,⟨⟨Z342,Z3813,Z342,Z342⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5386,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6062,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2950,Z6997,Z2950,Z2950⟩⟩,⟨⟨Z628,Z4773,Z628,Z628⟩,⟨(R u96 Z1549 96),Z5506,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2303,Z6362,Z2303,Z2303⟩,⟨Z3109,Z7160,Z3109,Z3109⟩⟩,⟨⟨Z925,Z5053,Z925,Z925⟩,⟨Z1754,Z5704,Z1754,Z1754⟩,⟨(R u112 Z2434 112),Z6632,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3326,Z7525,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3633,Z7813,(R u65 Z225 65)⟩,⟨Z1184,Z5264,Z1184,Z1184⟩,⟨Z1977,Z5865,Z1977,Z1977⟩,⟨Z2787,Z6865,Z2787,Z2787⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨(R u89 Z1401 89),Z5416,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u74 Z2171 74),Z6120,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2989,Z7035,Z2989,Z2989⟩⟩,⟨⟨(R Z667 u73 73),Z4806,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1599 96),Z5549,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2333,Z6389,Z2333,Z2333⟩,⟨Z3146,Z7409,Z3146,Z3146⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5085,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5744,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,⟨(R u112 Z2478 112),Z6704,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3385,Z7553,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z276,Z3699,Z7849,Z276⟩,⟨(R u32 Z1218 32),Z5307,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2021 99),Z5955,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2827,Z6898,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z501 74),Z3872,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1446 96),Z5459,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2219 75),Z6293,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3012,Z7089,Z3012,Z3012⟩⟩,⟨⟨Z738,Z4875,Z738,Z738⟩,⟨(R u32 Z1636 32),Z5574,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2352 48),Z6433,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3210 u118 118),Z7452,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1017,Z5140,Z1017,Z1017⟩,⟨(R u99 Z1852 99),Z5779,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2556 113),Z6734,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,Z7606,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3510,Z7741,(R u65 Z67 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5192,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,Z5811,Z1912,Z1912⟩,⟨(R (R Z2650 u50 50) u51 51),Z6793,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z3767,Z310,Z310⟩,⟨Z1325,Z5359,Z1325,Z1325⟩,⟨(R u112 Z2074 112),Z6020,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2887 u118 118),Z6958,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4747,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1520 32),Z5490,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6338,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3067,Z7145,Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4926,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1712,Z5649,Z1712,Z1712⟩,⟨(R u48 Z2406 48),Z6564,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3264,Z7487,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z181,Z3591,Z7766,Z181⟩,⟨(R Z1147 u118 118),Z5230,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u54 Z1943 54),Z5847,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2718 113),Z6841,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3820,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1369,Z5399,Z1369,Z1369⟩,⟨Z2141,Z6076,Z2141,Z2141⟩,⟨Z2958,Z7009,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z637 9),Z4779,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1559 96),Z5526,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2311,Z6372,Z2311,Z2311⟩,⟨Z3117,Z7168,Z3117,Z3117⟩⟩,⟨⟨(R Z932 u81 81),Z5060,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1759 u97 97),Z5715,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2457 48),Z6640,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3335,Z7530,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3656,Z7819,(R u65 Z238 65)⟩,⟨(R Z1196 u85 85),Z5277,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2002 u35 35),Z5869,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2807,Z6870,Z2807,Z2807⟩⟩,⟨⟨Z386,Z3855,Z386,Z386⟩,⟨(R u32 Z1418 32),Z5423,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2178 74),Z6138,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2993 u121 121),Z7072,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z679,Z4812,Z679,Z679⟩,⟨(R u96 Z1603 96),Z5555,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2339,Z6398,Z2339,Z2339⟩,⟨(R Z3153 u121 121),Z7416,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z992,Z5093,Z992,Z992⟩,⟨Z1837,Z5748,Z1837,Z1837⟩,⟨(R u112 Z2483 112),Z6716,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3394,Z7563,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z283,Z3710,Z283,Z283⟩,⟨(R u96 Z1232 96),Z5312,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z5959,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2831,Z6936,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z505 74),Z3876,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1457 96),Z5468,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2228 75),Z6298,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3023 u51 51),Z7094,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z747 u11 11),Z4903,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1643 96),Z5580,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2364 48),Z6437,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3226,Z7465,Z3226,Z3226⟩⟩,⟨⟨Z1024,Z5146,Z1024,Z1024⟩,⟨Z1860,Z5783,Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z6741,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z7611,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3517,Z7746,(R u65 Z71 65)⟩,⟨(R u54 (R u21 Z1102 21) 54),Z5208,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨(R Z1920 u97 97),Z5815,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2668,Z6802,Z2668,Z2668⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3774,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5368,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u9 Z2090 9),Z6032,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2898 49),Z6965,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u75 Z600 75),Z4757,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1531 32),Z5497,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2279 112),Z6344,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,Z7150,Z3080,Z3080⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4936,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5669,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6606,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7494,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3614,Z7799,Z186⟩,⟨(R u21 Z1159 21),Z5234,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u54 Z2748 54),Z6846,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z354,Z3825,Z354,Z354⟩,⟨(R u89 Z1388 89),Z5408,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2162 u10 10),Z6094,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2967 u50 50),Z7018,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z653,Z4784,Z653,Z653⟩,⟨(R u32 Z1575 32),Z5534,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2315,Z6376,Z2315,Z2315⟩,⟨(R Z3127 u53 53),Z7172,(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨Z941,Z5066,Z941,Z941⟩,⟨(R Z1763 u97 97),Z5723,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2465 48),Z6660,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3352,Z7543,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z7827,Z262⟩,⟨(R Z1200 u85 85),Z5287,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u99 Z2010 99),Z5895,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R Z2811 u53 53),Z6886,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z404,Z3861,Z404,Z404⟩,⟨(R u32 Z1425 32),Z5429,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2182 74),Z6148,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2997 u121 121),Z7078,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4818,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1607 96),Z5562,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2343,Z6412,Z2343,Z2343⟩,⟨Z3158,Z7421,Z3158,Z3158⟩⟩,⟨⟨Z999,Z5101,Z999,Z999⟩,⟨(R Z1843 u35 35),Z5752,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z6723,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3401,Z7589,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z288,Z3735,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5320,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z5976,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2836,Z6942,Z2836,Z2836⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3882,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u21 Z1475 21),Z5473,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u99 Z2232 99),Z6311,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3035,Z7101,Z3035,Z3035⟩⟩,⟨⟨Z764,Z4907,Z764,Z764⟩,⟨(R u96 Z1647 96),Z5584,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2378 112),Z6446,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3234,Z7470,Z3234,Z3234⟩⟩,⟨⟨Z1035,Z5163,Z1035,Z1035⟩,⟨(R (R Z1892 u33 33) u53 53),Z5787,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6746,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z7616,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3524,Z7751,Z160⟩,⟨(R u54 Z1114 54),Z5217,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1927 54),Z5831,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2673,Z6810,Z2673,Z2673⟩⟩,⟨⟨Z335,Z3799,Z335,Z335⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5372,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R Z2104 u33 33),Z6046,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2910 49),Z6970,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z621,Z4767,Z621,Z621⟩,⟨(R u32 Z1535 32),Z5502,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2286 112),Z6350,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,Z7155,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4962,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1750,Z5682,Z1750,Z1750⟩,⟨(R u112 Z2430 112),Z6620,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7499,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3618,Z7804,(R Z190 u67 67)⟩,⟨(R u21 Z1164 21),Z5258,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1971 u118 118),Z5860,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),Z6859,(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩⟩,⟨⟨Z360,Z3830,Z360,Z360⟩,⟨(R u89 Z1397 89),Z5412,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2167,Z6112,Z2167,Z2167⟩,⟨Z2984,Z7023,Z2984,Z2984⟩⟩,⟨⟨Z660,Z4802,Z660,Z660⟩,⟨(R u32 Z1579 32),Z5541,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2327,Z6385,Z2327,Z2327⟩,⟨Z3134,Z7404,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5071,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u99 Z1808 99),Z5733,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u112 Z2473 112),Z6690,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3375,Z7548,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3670,Z7831,(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2017,Z5942,Z2017,Z2017⟩,⟨Z2818,Z6893,Z2818,Z2818⟩⟩,⟨⟨(R u74 Z496 74),Z3866,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1432 32),Z5453,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2201,Z6162,Z2201,Z2201⟩,⟨Z3005,Z7082,Z3005,Z3005⟩⟩,⟨⟨Z706,Z4854,Z706,Z706⟩,⟨(R u32 Z1629 32),Z5568,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2347,Z6422,Z2347,Z2347⟩,⟨(R u54 Z3167 54),Z7447,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z1010,Z5107,Z1010,Z1010⟩,⟨(R u99 Z1847 99),Z5760,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z6728,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3434,Z7594,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z295,Z3758,Z295,Z295⟩,⟨(R u96 Z1247 96),Z5330,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2058 112),Z5992,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2840,Z6946,Z2840,Z2840⟩⟩,⟨⟨(R u75 Z548 75),Z4733,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u21 Z1486 21),Z5478,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2247 48),Z6321,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3048 u121 121),Z7106,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z774,Z4913,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5603,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2388 112),Z6543,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3251,Z7475,Z3251,Z3251⟩⟩,⟨⟨Z1039,Z5179,Z1039,Z1039⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5794,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z6783,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,Z7621,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38748 ok38748)
