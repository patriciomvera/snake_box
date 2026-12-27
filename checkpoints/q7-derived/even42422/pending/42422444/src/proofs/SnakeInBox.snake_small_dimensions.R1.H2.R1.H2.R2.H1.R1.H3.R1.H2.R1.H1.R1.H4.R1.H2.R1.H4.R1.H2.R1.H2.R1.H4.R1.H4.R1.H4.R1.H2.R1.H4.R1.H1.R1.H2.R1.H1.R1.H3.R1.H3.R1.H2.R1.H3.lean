import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25060 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 8043564126041450856472) (lf 2113540) (lf 2113540)) (node (lf 11879686289) (lf 738678858970333196) (lf 11879686289) (lf 11879686289)) (node (lf 16443449557) (lf 738668406630416398) (lf 16443449557) (lf 16443449557)) (lf 9445872513900345000124)) (node (node (lf 1187857) (lf 8043555121041219354652) (lf 1187857) (lf 1187857)) (node (lf 138001528610971) (lf 88521021145114) (lf 138001528610971) (lf 138001528610971)) (node (lf 120410684874907) (lf 1071941381091704852) (lf 120410684874907) (lf 120410684874907)) (lf 3359007)) (node (node (lf 1286173) (lf 8043618178033072422952) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 1126034055919255668) (lf 2105505) (lf 2105505)) (node (lf 1712289) (lf 9002956946363166375958) (lf 1712289) (lf 1712289)) (lf 3473755)) (node (node (lf 11745435815) (lf 8043699252721969889338) (lf 11745435815) (lf 11745435815)) (node (lf 61028197556239) (lf 1071931485487185928) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577380161132323012656) (lf 9003083054849314373668) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 9371765723749927010320))) (node (node (node (lf 1630375) (lf 9150404799263056248856) (lf 1630375) (lf 1630375)) (node (lf 103366442524836) (lf 1157507577135939598) (lf 103366442524836) (lf 103366442524836)) (node (lf 122609976631447) (lf 7305604285601620901902) (lf 122609976631447) (lf 122609976631447)) (lf 2105585)) (node (node (lf 46731190542357) (lf 7896125283639350624284) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 1157533966891794468) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 1098969576328445972) (lf 6241820701) (lf 6241820701)) (lf 3391789)) (node (node (lf 1302559) (lf 7600869301964008489006) (lf 1302559) (lf 1302559)) (node (lf 14430101703) (lf 6051171642093026263048) (lf 14430101703) (lf 14430101703)) (node (lf 16711999689) (lf 9002758790178584969242) (lf 16711999689) (lf 16711999689)) (lf 3342703)) (node (node (lf 12416524453) (lf 9372062994310682837068) (lf 12416524453) (lf 12416524453)) (node (lf 131405532684431) (lf 8781289767206029213708) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905641320661) (lf 9224281855247157641254) (lf 136905641320661) (lf 136905641320661)) (lf 6715317487938654404632))) (node (node (node (lf 13490266249) (lf 8043699234030272217112) (lf 13490266249) (lf 13490266249)) (node (lf 104465954168982) (lf 141297310679060) (lf 104465954168982) (lf 104465954168982)) (node (lf 8120901705) (lf 8781397854696597929998) (lf 8120901705) (lf 8120901705)) (lf 3383707)) (node (node (lf 1252047977422454807) (lf 8043555122140730982430) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4228309023) (lf 1157559255793827878) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 6051225692985136201750) (lf 8523604059) (lf 8523604059)) (lf 3473729)) (node (node (lf 1318945) (lf 9371873826633658515502) (lf 1318945) (lf 1318945)) (node (lf 181424653697099) (lf 5682272789415183171592) (lf 181424653697099) (lf 181424653697099)) (node (lf 16846250187) (lf 9224281848650087874586) (lf 16846250187) (lf 16846250187)) (lf 3449251)) (node (node (lf 103915460010125) (lf 9372063014101892137072) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 7305586270103599759372) (lf 14027448521) (lf 14027448521)) (node (lf 205616728162358) (lf 1098993765584617514) (lf 205616728162358) (lf 205616728162358)) (lf 7895918115857467949080))) (node (node (node (lf 112161730035853) (lf 6715326497336932417564) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416622761) (lf 141303619682324) (lf 12416622761) (lf 12416622761)) (node (lf 67626341195803) (lf 9002956941965119864846) (lf 67626341195803) (lf 67626341195803)) (lf 3277079)) (node (node (lf 32437673631771) (lf 9150422816960100646942) (lf 32437673631771) (lf 32437673631771)) (node (lf 499761) (lf 945864784204152902) (lf 499761) (lf 499761)) (node (lf 761937) (lf 747680004334469142) (lf 761937) (lf 761937)) (lf 3342667)) (node (node (lf 3020201989) (lf 8043618185729653817398) (lf 3020201989) (lf 3020201989)) (node (lf 14832738507) (lf 7305649318299359805448) (lf 14832738507) (lf 14832738507)) (node (lf 62129856700463) (lf 945846087204552740) (lf 62129856700463) (lf 62129856700463)) (lf 3383707)) (node (node (lf 855780697969049742) (lf 1157533965012746248) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361377491) (lf 7453232280287582666764) (lf 133605361377491) (lf 133605361377491)) (node (lf 139105067032763) (lf 9003083080138081812562) (lf 139105067032763) (lf 139105067032763)) (lf 8043537104443686584344)))) (node (node (node (node (lf 1409392645) (lf 6715425574329711493144) (lf 1409392645) (lf 1409392645)) (node (lf 20535754804) (lf 88520081621004) (lf 20535754804) (lf 20535754804)) (node (lf 48934106587159) (lf 1098956382188765198) (lf 48934106587159) (lf 48934106587159)) (lf 115457138711704186097745982)) (node (node (lf 44531361898505) (lf 7822230220953321111580) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004373065261210) (lf 909815645750247450) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191345281055680184474) (lf 90162772344852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3309861)) (node (node (lf 33537051025421) (lf 9298059825442386935848) (lf 33537051025421) (lf 33537051025421)) (node (lf 14228750536) (lf 5534653800828964536328) (lf 14228750536) (lf 14228750536)) (node (lf 1990891) (lf 738675004102967322) (lf 1990891) (lf 1990891)) (lf 3408225)) (node (node (lf 15503581351) (lf 8043735281518988918842) (lf 15503581351) (lf 15503581351)) (node (lf 114912858300615) (lf 9002902895471056437256) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974481) (lf 945847186716180518) (lf 1974481) (lf 1974481)) (lf 9371783738148436525072))) (node (node (node (lf 22541129293829) (lf 7527109335172172431384) (lf 22541129293829) (lf 22541129293829)) (node (lf 134153036538020) (lf 1157516373229092878) (lf 134153036538020) (lf 134153036538020)) (node (lf 999917878962176150) (lf 6125057700878335901710) (lf 999917878962176150) (lf 999917878962176150)) (lf 3227907)) (node (node (lf 46731190509573) (lf 8043744272225569259548) (lf 46731190509573) (lf 46731190509573)) (node (lf 12685107357) (lf 1098968479837356068) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 115454224187412) (lf 14832853205) (lf 14832853205)) (lf 3162419)) (node (node (lf 52231030431771) (lf 9150404811357684154414) (lf 52231030431771) (lf 52231030431771)) (node (lf 1477229061658452038) (lf 9002650693891923230728) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16174882985) (lf 945840589646413850) (lf 16174882985) (lf 16174882985)) (lf 3457393)) (node (node (lf 32438747504683) (lf 9371927887421373104206) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297806) (lf 693631310173995020) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 9003083055948826001446) (lf 136905641074869) (lf 136905641074869)) (lf 7895909108658213191704))) (node (node (node (lf 24740957921293) (lf 9150512885654113337368) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515577) (lf 90170758299668) (lf 1515577) (lf 1515577)) (node (lf 14564384969) (lf 909805195020812302) (lf 14564384969) (lf 14564384969)) (lf 3178765)) (node (node (lf 118209782161559) (lf 6715425577628246376478) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341855) (lf 108860308766762) (lf 8523341855) (lf 8523341855)) (node (lf 14967070935) (lf 7453178242589612261398) (lf 14967070935) (lf 14967070935)) (lf 3162439)) (node (node (lf 270353) (lf 9372026949020989390894) (lf 270353) (lf 270353)) (node (lf 129207314784459) (lf 7305586267904576503816) (lf 129207314784459) (lf 129207314784459)) (node (lf 16980517069) (lf 9003083049351756234778) (lf 16980517069) (lf 16980517069)) (lf 3219847)) (node (node (lf 1433647) (lf 1157502079175065608) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 693631311247785996) (lf 16174948557) (lf 16174948557)) (node (lf 16712114361) (lf 9224281872839343685702) (lf 16712114361) (lf 16712114361)) (lf 9297870665461944008728))) (node (node (node (lf 43432789811215) (lf 7895918118056491204636) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 747686058896179222) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 9224470993237368012814) (lf 67626072629275) (lf 67626072629275)) (lf 3473689)) (node (node (lf 1270046982769180699) (lf 7896134291938117009438) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564857) (lf 1157559257941311558) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 9002758787979561713686) (lf 1827033) (lf 1827033)) (lf 3359055)) (node (node (lf 98967590600869) (lf 8043681236124437119030) (lf 98967590600869) (lf 98967590600869)) (node (lf 121509793849485) (lf 9002749773083725561864) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648386740299874350) (lf 7453376408669798318116) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 6862891436130552741904)) (node (node (lf 8781505959783715618958) (lf 945830697196208136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 133055538430163) (lf 9224119711366920847372) (lf 133055538430163) (lf 133055538430163)) (lf 9372081034555501134010) (lf 9371702677753190219800)))) (node (node (node (node (lf 1237129) (lf 7822230218754297856024) (lf 1237129) (lf 1237129)) (node (lf 7852204085) (lf 1157536164304470028) (lf 7852204085) (lf 7852204085)) (node (lf 47834326425623) (lf 7305586271203111387150) (lf 47834326425623) (lf 47834326425623)) (lf 2105473)) (node (node (lf 82209907429036952849072136) (lf 9371765730346996776988) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124085) (lf 1157555956453589018) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 1071946878649925652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309863)) (node (node (lf 85837127537679366701088780) (lf 8855220876281263800364) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 630578717441228808) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 8781388854094412939290) (lf 1958119) (lf 1958119)) (lf 3514795)) (node (node (lf 26940786663433) (lf 9298140900131284402234) (lf 26940786663433) (lf 26940786663433)) (node (lf 122609439695047) (lf 9002956938666584981512) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 7453376409769309945894) (lf 2007157) (lf 2007157)) (lf 9298140877041540218896))) (node (node (node (lf 40133852274697) (lf 7600959361861928157208) (lf 40133852274697) (lf 40133852274697)) (node (lf 466999) (lf 1157533965415399438) (lf 466999) (lf 466999)) (node (lf 1777753) (lf 7748371179367729233934) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 10182981059645284720644) (lf 9371927859933582409756) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16980091061) (lf 141298384584742) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 909835981346619412) (lf 14832804045) (lf 14832804045)) (lf 3309875)) (node (node (lf 86441664369572614550798350) (lf 8855274920576303972398) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1646791) (lf 747672307484491784) (lf 1646791) (lf 1646791)) (node (lf 131956832010408) (lf 7453376403172240179226) (lf 131956832010408) (lf 131956832010408)) (lf 3211639)) (node (node (lf 163831125229611) (lf 9372081009808703979598) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465169) (lf 891789696731086860) (lf 5436465169) (lf 5436465169)) (node (lf 1117027414004367540) (lf 945864778902454314) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 6420178589958019465240))) (node (node (node (lf 9887797112474236461060) (lf 9150548914451132366872) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8120639541) (lf 141298384551956) (lf 8120639541) (lf 8120639541)) (node (lf 16711885013) (lf 1125977980355821582) (lf 16711885013) (lf 16711885013)) (lf 3293455)) (node (node (lf 84628054252200188107210760) (lf 8043591150937750011934) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 115459526115370) (lf 17114325179) (lf 17114325179)) (node (lf 14967038159) (lf 6125057705276382412822) (lf 14967038159) (lf 14967038159)) (lf 3293511)) (node (node (lf 1319057) (lf 9371765743541136310324) (lf 1319057) (lf 1319057)) (node (lf 128656686547147) (lf 6125012661583527231496) (lf 128656686547147) (lf 128656686547147)) (node (lf 138554573144268) (lf 7305658340891777351716) (lf 138554573144268) (lf 138554573144268)) (lf 3342715)) (node (node (lf 61026049810471) (lf 141296371138568) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 6125057699778824273932) (lf 1728595) (lf 1728595)) (node (lf 69827377979451) (lf 9003083073541012045894) (lf 69827377979451) (lf 69827377979451)) (lf 6641584554839210524696))) (node (node (node (lf 1216014783430656015) (lf 9297870667660967264284) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 67624059232283) (lf 891801246972297238) (lf 67624059232283) (lf 67624059232283)) (node (lf 138003542139091) (lf 891795194289242132) (lf 138003542139091) (lf 138003542139091)) (lf 3244315)) (node (node (lf 102815008792731) (lf 9298140884738121613342) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548473) (lf 1157555959674814538) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 1098960780235456534) (lf 1810649) (lf 1810649)) (lf 3277139)) (node (node (lf 1368103) (lf 8855364996966898057270) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 7453232278088559411208) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762366017742) (lf 9224263839749136498724) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6862900443329807499280)) (node (node (lf 3288702993) (lf 1098966828892192776) (lf 3288702993) (lf 3288702993)) (node (lf 51132995624981) (lf 1098955282677317644) (lf 51132995624981) (lf 51132995624981)) (lf 2072701) (lf 6641611576436974796824)))) (node (node (node (node (lf 1368207) (lf 7600878297068635340824) (lf 1368207) (lf 1368207)) (node (lf 64324987297813) (lf 1125988426924900364) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839052823) (lf 9002686725987477143566) (lf 5839052823) (lf 5839052823)) (lf 1056881)) (node (node (lf 7674638256168252850312) (lf 8855274910680699322396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094074925) (lf 747687700647411745) (lf 4094074925) (lf 4094074925)) (node (lf 8389369947) (lf 891803990382395412) (lf 8389369947) (lf 8389369947)) (lf 3244331)) (node (node (lf 103914386186381) (lf 9371783753541599313964) (lf 103914386186381) (lf 103914386186381)) (node (lf 179226167328839) (lf 8781280757807751200776) (lf 179226167328839) (lf 179226167328839)) (node (lf 16040911015) (lf 7305658335394219212826) (lf 16040911015) (lf 16040911015)) (lf 3211631)) (node (node (lf 11342766245) (lf 9372081006510169096264) (lf 11342766245) (lf 11342766245)) (node (lf 122609439694991) (lf 5682236762817187397644) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131061) (lf 9224263840848648126502) (lf 8121131061) (lf 8121131061)) (lf 5829873772398985314328))) (node (node (node (lf 9740205152083657170948) (lf 8855337958876459368472) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228309015) (lf 1071945231530573838) (lf 4228309015) (lf 4228309015)) (node (lf 5973401625) (lf 747675606287958030) (lf 5973401625) (lf 5973401625)) (lf 3449251)) (node (node (lf 47830836387863) (lf 6862945487022662680606) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 1157536166049300518) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1071967769371164692) (lf 16980353181) (lf 16980353181)) (lf 3350935)) (node (node (lf 7010483411371519295630) (lf 9371864819434403758126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1646729) (lf 945830694041583624) (lf 1646729) (lf 1646729)) (node (lf 2056427) (lf 9224263834251578359834) (lf 2056427) (lf 2056427)) (lf 3342711)) (node (node (lf 11068316686594672508940) (lf 9372081014206750490710) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7583965257) (lf 1125976880844013580) (lf 7583965257) (lf 7583965257)) (node (lf 8523817015) (lf 945866977925742634) (lf 8523817015) (lf 8523817015)) (lf 7379409281792660979736))) (node (node (node (lf 112711552966797) (lf 9372080980121890029592) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 108862456250388) (lf 12416639157) (lf 12416639157)) (node (lf 16711884953) (lf 9224263827654508593166) (lf 16711884953) (lf 16711884953)) (lf 3490065)) (node (node (lf 972878685320454294) (lf 7527109338470707314718) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819226783) (lf 141303619682346) (lf 12819226783) (lf 12819226783)) (node (lf 14966972575) (lf 7748371183765775745046) (lf 14966972575) (lf 14966972575)) (lf 3195211)) (node (node (lf 3557105701) (lf 8855401024664405458996) (lf 3557105701) (lf 3557105701)) (node (lf 12249052440094493458444) (lf 9002704737087451774984) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554572898476) (lf 9002758795676143108132) (lf 138554572898476) (lf 138554572898476)) (lf 3441021)) (node (node (lf 61026049777679) (lf 1157516372826439688) (lf 61026049777679) (lf 61026049777679)) (node (lf 185823505580115) (lf 7748371178268217606156) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936633724986) (lf 9224317903835385970762) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7527028270378879615000))) (node (node (node (lf 11745353871) (lf 7379454319987958022172) (lf 11745353871) (lf 11745353871)) (node (lf 8254873643) (lf 1098966829831716886) (lf 8254873643) (lf 8254873643)) (node (lf 138003676356819) (lf 84665214124052) (lf 138003676356819) (lf 138003676356819)) (lf 3391773)) (node (node (lf 119857371906203) (lf 7379508369780556333096) (lf 119857371906203) (lf 119857371906203)) (node (lf 1515681) (lf 1099009161767583854) (lf 1515681) (lf 1515681)) (node (lf 1777873) (lf 8781559988681230073878) (lf 1777873) (lf 1777873)) (lf 3424597)) (node (node (lf 161631296618535) (lf 9372026953419035902006) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535523139599) (lf 9224119709167897591816) (lf 44535523139599) (lf 44535523139599)) (node (lf 9372026984762097385646) (lf 9224281854147646013476) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 6862999522521609830416)) (node (node (lf 7583703057) (lf 141296639574028) (lf 7583703057) (lf 7583703057)) (node (lf 12544308438262711230484) (lf 9002902897670079692812) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 14020102025498824769596) (lf 7527055291976643887128))))) (node (node (node (node (node (lf 872488965) (lf 9150368770466037219352) (lf 872488965) (lf 872488965)) (node (lf 11879653521) (lf 1157515273583230988) (lf 11879653521) (lf 11879653521)) (node (lf 16443482325) (lf 747675606019375118) (lf 16443482325) (lf 16443482325)) (lf 2089087)) (node (node (lf 9346855575561) (lf 9297933718055750565916) (lf 9346855575561) (lf 9346855575561)) (node (lf 104466222637210) (lf 141297579278362) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003407855771) (lf 1098962979258581012) (lf 138003407855771) (lf 138003407855771)) (lf 3408159)) (node (node (lf 15944730714125) (lf 7822320299542938452008) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 1157562559563251828) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9445732885817342951584) (lf 9224443976037650251798) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539291)) (node (node (lf 12282306727) (lf 9371864826031473524794) (lf 12282306727) (lf 12282306727)) (node (lf 61029271330887) (lf 1098953083654062088) (lf 61029271330887) (lf 61029271330887)) (node (lf 1657395039200477232) (lf 9224443983734231646244) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 7822257235954015617040))) (node (node (node (lf 891803995751956616) (lf 9297978751853001097240) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 1098981675520925860) (lf 725164211931660302) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 118211661586583) (lf 7453178238191565750286) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 29138736029701) (lf 8043699236229295472668) (lf 29138736029701) (lf 29138736029701)) (node (lf 8389107741) (lf 909817295487451172) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 1125991174495322132) (lf 8389369933) (lf 8389369933)) (lf 3440941)) (node (node (lf 17044242358287) (lf 6863008546213539004462) (lf 17044242358287) (lf 17044242358287)) (node (lf 1035945575865450695) (lf 6124958618387998687240) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15503794345) (lf 9224119719063502241818) (lf 15503794345) (lf 15503794345)) (lf 3375473)) (node (node (lf 11342749833) (lf 9372081008709192351820) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297862) (lf 9002650696090946486284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905641320629) (lf 8781596026274342125606) (lf 136905641320629) (lf 136905641320629)) (lf 6862891440528599253016))) (node (node (node (lf 110512261243017) (lf 7822347312344609701912) (lf 110512261243017) (lf 110512261243017)) (node (lf 101167352037526) (lf 88521021014036) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973286937) (lf 9002758783581515202574) (lf 5973286937) (lf 5973286937)) (lf 3178761)) (node (node (lf 1252047979033067543) (lf 6715398556030482104350) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341879) (lf 1125991177113255974) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 6125012669280108625942) (lf 6376087583) (lf 6376087583)) (lf 3506497)) (node (node (lf 270367) (lf 9150548926545760272430) (lf 270367) (lf 270367)) (node (lf 181425459003467) (lf 6051207670890045292552) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175161549) (lf 8781596019677272358938) (lf 16175161549) (lf 16175161549)) (lf 3473785)) (node (node (lf 12684992677) (lf 9372081028500401651824) (lf 12684992677) (lf 12684992677)) (node (lf 16174948559) (lf 9224047653772882788364) (lf 16174948559) (lf 16174948559)) (node (lf 205617130815542) (lf 1126015363751493674) (lf 205617130815542) (lf 205617130815542)) (lf 8043492068447412797464))) (node (node (node (lf 918828892453732493) (lf 6862900449926877265948) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622745) (lf 137449758998548) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694859) (lf 9224317870850037137422) (lf 67626072694859) (lf 67626072694859)) (lf 3326231)) (node (node (lf 50029859676187) (lf 9297996769550045495326) (lf 50029859676187) (lf 50029859676187)) (node (lf 466993) (lf 1071965573770756166) (lf 466993) (lf 466993)) (node (lf 1056861) (lf 7305658333195195957270) (lf 1056861) (lf 1056861)) (lf 3391821)) (node (node (lf 3557072901) (lf 8855274924974350483510) (lf 3557072901) (lf 3557072901)) (node (lf 1679563) (lf 7453223270889304653832) (lf 1679563) (lf 1679563)) (node (lf 69826438094895) (lf 1071946878649974820) (lf 69826438094895) (lf 69826438094895)) (lf 6862873421732043227152)) (node (node (lf 1071961176731410598) (lf 909815644542287880) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1089990970954121427) (lf 7748380185467472363532) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 140204578857179) (lf 8855193843688383250456)))) (node (node (node (node (lf 2483134469) (lf 6862999526919656341528) (lf 2483134469) (lf 2483134469)) (node (lf 20535787572) (lf 141296639754252) (lf 20535787572) (lf 20535787572)) (node (lf 48934106488855) (lf 6051207674188580175886) (lf 48934106488855) (lf 48934106488855)) (lf 1153061709118423230)) (node (node (lf 44531361882121) (lf 8043591149838238384156) (lf 44531361882121) (lf 44531361882121)) (node (lf 137451571470490) (lf 945844442769276954) (lf 137451571470490) (lf 137451571470490)) (node (lf 9224371956933029675162) (lf 891802890870751252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3211559)) (node (node (lf 51129237069837) (lf 9372026945722454507560) (lf 51129237069837) (lf 51129237069837)) (node (lf 1671368) (lf 5682227753418909384712) (lf 1671368) (lf 1671368)) (node (lf 16242262246) (lf 7305649328194964455450) (lf 16242262246) (lf 16242262246)) (lf 3440993)) (node (node (lf 1035927981531660455) (lf 8043744288718243676218) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405666967755) (lf 9224263824355973709832) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 1071947978161602598) (lf 16846332147) (lf 16846332147)) (lf 8043681215233716191248))) (node (node (node (lf 40133315338245) (lf 7600896311467144855576) (lf 40133315338245) (lf 40133315338245)) (node (lf 1098981675520925860) (lf 88520215838734) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 972895731106496662) (lf 738668407033200654) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260675)) (node (node (lf 46732801122309) (lf 8855419025868775440412) (lf 46732801122309) (lf 46732801122309)) (node (lf 16980091067) (lf 1098968477689872420) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 130849266024468) (lf 14832853197) (lf 14832853197)) (lf 3195187)) (node (node (lf 34636696838159) (lf 9371765740242601426990) (lf 34636696838159) (lf 34636696838159)) (node (lf 12101460473106039095304) (lf 675614712372822024) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711753897) (lf 1071941381091835930) (lf 16711753897) (lf 16711753897)) (lf 3482023)) (node (node (lf 1342104577880981547) (lf 9298239990318203011150) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8781650092566125265038) (lf 738667307118788620) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 9224443984833743274022) (lf 139104664330421) (lf 139104664330421)) (lf 8043483061248158040088))) (node (node (node (lf 42333143965709) (lf 9298086838244058185752) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655861) (lf 90168610816020) (lf 3825655861) (lf 3825655861)) (node (lf 16711885015) (lf 945833992576647182) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 963870386419859607) (lf 6862999530218191224862) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819325111) (lf 141300532297770) (lf 12819325111) (lf 12819325111)) (node (lf 14967070927) (lf 7748326147769501958166) (lf 14967070927) (lf 14967070927)) (lf 3211591)) (node (node (lf 1319071) (lf 9372062977818008420398) (lf 1319071) (lf 1319071)) (node (lf 129207314800843) (lf 7748308125674411048968) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517037) (lf 9224443978236673507354) (lf 16980517037) (lf 16980517037)) (lf 3244411)) (node (node (lf 26941189349415) (lf 725157614459142152) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432081) (lf 7305604284502109274124) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410180837560) (lf 8781596043866528170054) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 9371657641756916432920))) (node (node (node (lf 43433863553039) (lf 8043492070646436053020) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 1157516373765963798) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 738672804676943892) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490073)) (node (node (lf 1270064574955225115) (lf 8043744273325080887326) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1564849) (lf 1126008769299300422) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 9224119716864478986262) (lf 1827025) (lf 1827025)) (lf 3162451)) (node (node (lf 11544101029) (lf 9371846809433940754486) (lf 11544101029) (lf 11544101029)) (node (lf 13758980237) (lf 9224110701968642834440) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058031) (lf 7748524313849688014884) (lf 132507192058031) (lf 132507192058031)) (lf 7895909104260166680592)) (node (node (lf 1071961176664227982) (lf 1157540562082611208) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133055538446547) (lf 891789696731267084) (lf 133055538446547) (lf 133055538446547)) (lf 9372081034554964132026) (lf 7379472332187444281368)))) (node (node (node (node (lf 1368201) (lf 7896017195049270280216) (lf 1368201) (lf 1368201)) (node (lf 3557072917) (lf 1157540562351046668) (lf 3557072917) (lf 3557072917)) (node (lf 5839151127) (lf 7453160223793056235534) (lf 5839151127) (lf 5839151127)) (lf 1056895)) (node (node (lf 82209907429036952849055752) (lf 7527109337371195686940) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094124077) (lf 1098966830100152346) (lf 4094124077) (lf 4094124077)) (node (lf 1810525) (lf 1098968476816801812) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 85837127663781805736280084) (lf 9371729710346070769708) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468220762757857351) (lf 7305541231908302716936) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1892551) (lf 9002749782979330211866) (lf 1892551) (lf 1892551)) (lf 3539297)) (node (node (lf 10920724719606218145800) (lf 9371927876426256826426) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 131405532717255) (lf 9224317867551502254088) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389599349) (lf 7748524314949199642662) (lf 8389599349) (lf 8389599349)) (lf 9371927853336512643088))) (node (node (node (lf 40134926082057) (lf 7822320290746845429784) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691307031) (lf 909815644944941070) (lf 3691307031) (lf 3691307031)) (node (lf 5973401685) (lf 8781388847497343172622) (lf 5973401685) (lf 5973401685)) (lf 3326211)) (node (node (lf 10182981059645553156100) (lf 9372026939125384740892) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12684992669) (lf 891803996489564198) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 945864778902454292) (lf 16980353237) (lf 16980353237)) (lf 3326259)) (node (node (lf 86441664369572614550765582) (lf 9150422825756193669166) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 13490512009) (lf 74769609424904) (lf 13490512009) (lf 13490512009)) (node (lf 136354878521512) (lf 7748524308352129875994) (lf 136354878521512) (lf 136354878521512)) (lf 3252619)) (node (node (lf 1417261) (lf 9372026969911710318676) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 909804095509004300) (lf 5436448841) (lf 5436448841)) (node (lf 1135041812513849524) (lf 1071965570347876394) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 6641539518842936737816))) (node (node (node (lf 9887797121270329483268) (lf 9371909843336049639448) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825541145) (lf 10804871188) (lf 3825541145) (lf 3825541145)) (node (lf 14564368537) (lf 7453376396575170412558) (lf 14564368537) (lf 14564368537)) (lf 3375377)) (node (node (lf 84628054252200188107194376) (lf 6863008537417445982238) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819292335) (lf 130852689133610) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 738672805079711766) (lf 17114587351) (lf 17114587351)) (lf 3342663)) (node (node (lf 1351717) (lf 7822257255745224917044) (lf 1351717) (lf 1351717)) (node (lf 128657491853515) (lf 7305604282303086018568) (lf 128657491853515) (lf 128657491853515)) (node (lf 138554573144236) (lf 7453232293481722200100) (lf 138554573144236) (lf 138554573144236)) (lf 3375485)) (node (node (lf 34637770743823) (lf 725162012505718792) (lf 34637770743823) (lf 34637770743823)) (node (lf 50033618231379) (lf 738667307521572876) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727731871803) (lf 9224444002425929318470) (lf 68727731871803) (lf 68727731871803)) (lf 6715371531134182948888))) (node (node (node (lf 1216014783430770703) (lf 9371657643955939688476) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341803) (lf 909815645481811990) (lf 4228341803) (lf 4228341803)) (node (lf 138003542139083) (lf 1071939182068416532) (lf 138003542139083) (lf 138003542139083)) (lf 3277083)) (node (node (lf 120407194837147) (lf 9371927861033094037534) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 1098989370558283850) (lf 1548449) (lf 1548449)) (node (lf 1810641) (lf 7453376400973216923670) (lf 1810641) (lf 1810641)) (lf 3293523)) (node (node (lf 30239724216359) (lf 9150512902146787754038) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679501) (lf 7748380183268449107976) (lf 1679501) (lf 1679501)) (node (lf 9372026984762366017710) (lf 7748542328248197529636) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 8043492064049366286352)) (node (node (lf 7583703085) (lf 1125988426656464904) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158293) (lf 7453376395475658784780) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025499227619420) (lf 6715398552731947221016)))) (node (node (node (node (lf 1630351) (lf 7822239225953552613400) (lf 1630351) (lf 1630351)) (node (lf 93091568025198314593222676) (lf 88520215658510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748167) (lf 9224047654872394416142) (lf 119311441748167) (lf 119311441748167)) (lf 2105599)) (node (node (lf 7674638256168252833928) (lf 9150422815860589019164) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074909) (lf 747687706754334756) (lf 4094074909) (lf 4094074909)) (node (lf 6241869853) (lf 909818389160312852) (lf 6241869853) (lf 6241869853)) (lf 3260715)) (node (node (lf 990895282853224602) (lf 8855364991469339918380) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 118211393167559) (lf 9224002615577585745928) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 7453232287984164061210) (lf 15503777959) (lf 15503777959)) (lf 3244399)) (node (node (lf 11879653543) (lf 9371873843126332932172) (lf 11879653543) (lf 11879653543)) (node (lf 131405532717199) (lf 6051171644292049518604) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528305913909) (lf 7748542329347709157414) (lf 66528305913909) (lf 66528305913909)) (lf 6198808653873847435288))) (node (node (node (lf 11342585993) (lf 9150485864056349065240) (lf 11342585993) (lf 11342585993)) (node (lf 3691307031) (lf 1157555955648282638) (lf 3691307031) (lf 3691307031)) (node (lf 5973385289) (lf 7305658328797149446158) (lf 5973385289) (lf 5973385289)) (lf 3482023)) (node (node (lf 47832447000599) (lf 7379454321087469649950) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341791) (lf 1071947981584711718) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1098989367538040852) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 8191075032088930599054) (lf 7822347324439237607470) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 1071931485487005704) (lf 1663051) (lf 1663051)) (node (lf 1925323) (lf 7748542322750639390746) (lf 1925323) (lf 1925323)) (lf 3375481)) (node (node (lf 11068316686594672459788) (lf 9372026973210245202010) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436416017) (lf 5682272791614206427148) (lf 5436416017) (lf 5436416017)) (node (lf 8120885303) (lf 1071967769371164714) (lf 8120885303) (lf 8120885303)) (lf 7526983234382605828120))) (node (node (node (lf 94568470151309) (lf 6198817663272125448220) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416639145) (lf 111061479538708) (lf 12416639145) (lf 12416639145)) (node (lf 1794139) (lf 9002920913168100835342) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 7969822190145161576584) (lf 7822257243650597011486) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325167) (lf 141304022384682) (lf 17114325167) (lf 17114325167)) (node (lf 17114587295) (lf 8781388851895389683734) (lf 17114587295) (lf 17114587295)) (lf 3244363)) (node (node (lf 2751766533) (lf 9372026952319524274228) (lf 2751766533) (lf 2751766533)) (node (lf 1495245659191222284) (lf 9224065665972369047560) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1957999) (lf 9224119724561060380708) (lf 1957999) (lf 1957999)) (lf 3473789)) (node (node (lf 131403519221927) (lf 88519813185544) (lf 131403519221927) (lf 131403519221927)) (node (lf 185823505596499) (lf 9224110704167666089996) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204713140467) (lf 9003083075740035301450) (lf 140204713140467) (lf 140204713140467)) (lf 7600815246673852039192))) (node (node (node (lf 13892837519) (lf 8043537106642709839900) (lf 13892837519) (lf 13892837519)) (node (lf 8254873627) (lf 1125988427595989014) (lf 8254873627) (lf 8254873627)) (node (lf 138003676356811) (lf 891797393312530452) (lf 138003676356811) (lf 138003676356811)) (lf 3440925)) (node (node (lf 981886983952629915) (lf 7822230227550390878248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 1157559260625666158) (lf 2105529) (lf 2105529)) (node (lf 2105561) (lf 9002920917566147346454) (lf 2105561) (lf 2105561)) (lf 3473749)) (node (node (lf 161631833489447) (lf 9372062982216054931510) (lf 161631833489447) (lf 161631833489447)) (node (lf 61028197556295) (lf 891787497708011528) (lf 61028197556295) (lf 61028197556295)) (node (lf 9372022478413690945710) (lf 8781596025174830497828) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 8043591143241168617488)) (node (node (lf 11879702701) (lf 725162012774154252) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 9224263826554996965388) (lf 14564368595) (lf 14564368595)) (lf 16980599029) (lf 7600842268271616311320))))) (node (node (node (node (node (lf 1409359877) (lf 9297942723055982067736) (lf 1409359877) (lf 1409359877)) (node (lf 3959873589) (lf 747686058225090572) (lf 3959873589) (lf 3959873589)) (node (lf 1098999269854716114) (lf 78068144308238) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 8523833455)) (node (node (lf 26939175854093) (lf 7600842270470639566876) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451705696443) (lf 891801247240732698) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003407790235) (lf 1125984577425457172) (lf 138003407790235) (lf 138003407790235)) (lf 3473695)) (node (node (lf 33537051025429) (lf 7896107275837910876200) (lf 33537051025429) (lf 33537051025429)) (node (lf 14295867593) (lf 5239505895649074839560) (lf 14295867593) (lf 14295867593)) (node (lf 1925351) (lf 9224470997635414523926) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 15503532199) (lf 8043708259921224646714) (lf 15503532199) (lf 15503532199)) (node (lf 61028197523471) (lf 7453376393276635529224) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974511) (lf 891803990382428198) (lf 1974511) (lf 1974511)) (lf 8043618164838932889616))) (node (node (node (lf 1122313) (lf 9371765728147973521432) (lf 1122313) (lf 1122313)) (node (lf 134153036562613) (lf 1157509776159227918) (lf 134153036562613) (lf 134153036562613)) (node (lf 999917878962176198) (lf 8781343811501069385742) (lf 999917878962176198) (lf 999917878962176198)) (lf 3195139)) (node (node (lf 46730922074117) (lf 9371864809538799108124) (lf 46730922074117) (lf 46730922074117)) (node (lf 12685107381) (lf 1157536165915082788) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 108856349114388) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 52228882915351) (lf 7600878309163263246382) (lf 52228882915351) (lf 52228882915351)) (node (lf 1646665) (lf 7305550239107557474312) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 891797393312661530) (lf 16712081609) (lf 16712081609)) (lf 3408241)) (node (node (lf 12416524425) (lf 9150548944137946316878) (lf 12416524425) (lf 12416524425)) (node (lf 8191291231262545068174) (lf 9224011624975863758860) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 9002956955159259398182) (lf 139104933028053) (lf 139104933028053)) (lf 7379400274593406222360))) (node (node (node (lf 900812294652559497) (lf 7896134288639582126104) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855785096552431766) (lf 141297579147284) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901657) (lf 9224119712466432475150) (lf 8120901657) (lf 8120901657)) (lf 3211529)) (node (node (lf 10671562903) (lf 7379481342685233922078) (lf 10671562903) (lf 10671562903)) (node (lf 4228243487) (lf 1157562554328760358) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 693636808805924886) (lf 6375989279) (lf 6375989279)) (lf 3522881)) (node (node (lf 270365) (lf 9371909855430677545006) (lf 270365) (lf 270365)) (node (lf 181425459019851) (lf 6124994647185017716744) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175161517) (lf 9002956948562189631514) (lf 16175161517) (lf 16175161517)) (lf 3506553)) (node (node (lf 11611185293) (lf 9372081032898448162936) (lf 11611185293) (lf 11611185293)) (node (lf 14027448465) (lf 6051225687487578062860) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 1099009158747635754) (lf 2039929) (lf 2039929)) (lf 8855148807692109463576))) (node (node (node (lf 1171471) (lf 7526983236581629083676) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 725164212468531222) (lf 16711622837) (lf 16711622837)) (node (lf 50033349713947) (lf 9003083042754686468110) (lf 50033349713947) (lf 50033349713947)) (lf 3408153)) (node (node (lf 50031738724379) (lf 9371783745845017919518) (lf 50031738724379) (lf 50031738724379)) (node (lf 96718788214909369626001440) (lf 1157555959406379078) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 7453232285785140805654) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3457357)) (node (node (lf 10773132750418941878276) (lf 9297996782744185028662) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13758980237) (lf 7748371176069194350600) (lf 13758980237) (lf 13758980237)) (node (lf 1648379043718479918) (lf 1098968476816850980) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 8043465042451602014224)) (node (node (lf 1071953480082833550) (lf 1157536164036034568) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119861130461395) (lf 8781397853597086302220) (lf 119861130461395) (lf 119861130461395)) (lf 138005018534075) (lf 9150341748868272947224)))) (node (node (node (node (lf 2483200005) (lf 7379508360984463310872) (lf 2483200005) (lf 2483200005)) (node (lf 20535787574) (lf 891801246301208588) (lf 20535787574) (lf 20535787574)) (node (lf 52232641470487) (lf 6124994650483552600078) (lf 52232641470487) (lf 52232641470487)) (lf 9445881521099197104318)) (node (node (lf 82208726765350394861289480) (lf 6863008536317934354460) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 137451705688218) (lf 1157540563290570778) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029609626) (lf 909817289648668692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227943)) (node (node (lf 51131384569883) (lf 9372080988917983051816) (lf 51131384569883) (lf 51131384569883)) (node (lf 1736904) (lf 6051162634893771505672) (lf 1736904) (lf 1736904)) (node (lf 958501) (lf 7453223280784909303834) (lf 958501) (lf 958501)) (lf 3473761)) (node (node (lf 1384489) (lf 8855419042361449857082) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 9002920909869565952008) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662547) (lf 1098969576328478758) (lf 16443662547) (lf 16443662547)) (lf 9371864802941729341456))) (node (node (node (lf 22541666164741) (lf 7896044216647034552344) (lf 22541666164741) (lf 22541666164741)) (node (lf 1499191) (lf 141296773971982) (lf 1499191) (lf 1499191)) (node (lf 999917878962077846) (lf 7305649321597894688782) (lf 999917878962077846) (lf 999917878962077846)) (lf 3285391)) (node (node (lf 10182836931263069331460) (lf 9150566931048665137180) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12685058221) (lf 1157559255659610148) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 134148203560980) (lf 16980353243) (lf 16980353243)) (lf 3227955)) (node (node (lf 52228882882575) (lf 7600896323561772761134) (lf 52228882882575) (lf 52228882882575)) (node (lf 14027399367) (lf 693629111150739464) (lf 14027399367) (lf 14027399367)) (node (lf 136355549855944) (lf 1098962979258712090) (lf 136355549855944) (lf 136355549855944)) (lf 3506545)) (node (node (lf 163830319906859) (lf 9372026966613175435342) (lf 163830319906859) (lf 163830319906859)) (node (lf 8781650092016033906830) (lf 747674506507747340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863572) (lf 9224471006431507546150) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 6198817661073102192664))) (node (node (node (lf 42334217707533) (lf 9371873814539030609944) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639465) (lf 141298250317844) (lf 3825639465) (lf 3825639465)) (node (lf 14564384921) (lf 1071934784022069262) (lf 14564384921) (lf 14564384921)) (lf 3211535)) (node (node (lf 13745439023113) (lf 7822230222052832739358) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325103) (lf 111061479538730) (lf 12819325103) (lf 12819325103)) (node (lf 17114587355) (lf 9002704744784033169430) (lf 17114587355) (lf 17114587355)) (lf 3227975)) (node (node (lf 1319069) (lf 9372080992216517935150) (lf 1319069) (lf 1319069)) (node (lf 1053962173398221003) (lf 9224047651573859532808) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16174915757) (lf 9224470999834437779482) (lf 16174915757) (lf 16174915757)) (lf 3277179)) (node (node (lf 61026184060967) (lf 1157503178686709768) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948553) (lf 7453178237092054122508) (lf 16174948553) (lf 16174948553)) (node (lf 2056315) (lf 9002956972751445442630) (lf 2056315) (lf 2056315)) (lf 6346436649659320827928))) (node (node (node (lf 1215997190170869775) (lf 8855148809891132719132) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 1531963) (lf 88520752709654) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 747680004065902612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522841)) (node (node (lf 1270064576834273307) (lf 8855419026968287068190) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1564833) (lf 1157562556476244038) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 891795194289405974) (lf 2105567) (lf 2105567)) (lf 3195219)) (node (node (lf 12080971941) (lf 9371864823832450269238) (lf 12080971941) (lf 12080971941)) (node (lf 1712333) (lf 747672307753074696) (lf 1712333) (lf 1712333)) (node (lf 131407143362735) (lf 8781541981979301953572) (lf 131407143362735) (lf 131407143362735)) (lf 8043483056850111528976)) (node (node (lf 3288719405) (lf 1071945231127920648) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 909804095509184524) (lf 1744981) (lf 1744981)) (lf 9298289549712696230074) (lf 7600833261072361553944)))) (node (node (node (node (lf 1630345) (lf 7379517368183718068248) (lf 1630345) (lf 1630345)) (node (lf 7852171301) (lf 1071945231396356108) (lf 7852171301) (lf 7852171301)) (node (lf 52232641372183) (lf 7748308128972945932302) (lf 52232641372183) (lf 52232641372183)) (lf 1056893)) (node (node (lf 7674566190327676371080) (lf 7822257242551085383708) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124061) (lf 1125988427864424474) (lf 4094124061) (lf 4094124061)) (node (lf 6241869909) (lf 1125990074983677972) (lf 6241869909) (lf 6241869909)) (lf 3424553)) (node (node (lf 85837127663781805736280076) (lf 9371765739143089799212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179225630408775) (lf 7453115184498247565320) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892519) (lf 9224110711864247484442) (lf 1892519) (lf 1892519)) (lf 3391845)) (node (node (lf 97318121824421) (lf 9372026955618059157562) (lf 97318121824421) (lf 97318121824421)) (node (lf 113813078204559) (lf 9224470989938833129480) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 8781541983078813581350) (lf 68727597867093) (lf 68727597867093)) (lf 9372026932528314974224))) (node (node (node (lf 9740205143287027277828) (lf 7896107267041817853976) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 450599) (lf 1157536164438687758) (lf 450599) (lf 450599)) (node (lf 5973401673) (lf 9002749776382260445198) (lf 5973401673) (lf 5973401673)) (lf 3350935)) (node (node (lf 1237015) (lf 6641584558137745408030) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 1157533967026012198) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 1098987168514752532) (lf 14832803997) (lf 14832803997)) (lf 3391797)) (node (node (lf 87421577519247) (lf 9297996778346138517550) (lf 87421577519247) (lf 87421577519247)) (node (lf 1712329) (lf 891787497707831304) (lf 1712329) (lf 1712329)) (node (lf 136355549610152) (lf 8781541976481743814682) (lf 136355549610152) (lf 136355549610152)) (lf 3277175)) (node (node (lf 24741897609229) (lf 8855419057754612645974) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 945832893064839180) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 1098987168514752554) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 6715326495137909162008))) (node (node (node (lf 95118293082253) (lf 9372026936926361485336) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639529) (lf 8657387540) (lf 8120639529) (lf 8120639529)) (node (lf 16711885001) (lf 8781541969884674048014) (lf 16711885001) (lf 16711885001)) (lf 3440913)) (node (node (lf 828750302635278472) (lf 7600878300367170224158) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292319) (lf 141303216980010) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 7305649325995941199894) (lf 14967038111) (lf 14967038111)) (lf 3457353)) (node (node (lf 3020234789) (lf 8043618184630142189620) (lf 3020234789) (lf 3020234789)) (node (lf 128657491869899) (lf 7453178234893030866952) (lf 128657491869899) (lf 128657491869899)) (node (lf 131957100478636) (lf 7748380198661611896868) (lf 131957100478636) (lf 131957100478636)) (lf 3391869)) (node (node (lf 61027123585067) (lf 1157507576733286408) (lf 61027123585067) (lf 61027123585067)) (node (lf 1522266157846528083) (lf 7305649320498383061004) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 69827243499579) (lf 9224471024023693590598) (lf 69827243499579) (lf 69827243499579)) (lf 6862945483724127797272))) (node (node (node (lf 11745239183) (lf 6641584557038233780252) (lf 11745239183) (lf 11745239183)) (node (lf 67624193450027) (lf 945844442500841494) (lf 67624193450027) (lf 67624193450027)) (node (lf 121510733373595) (lf 1125982378402168852) (lf 121510733373595) (lf 121510733373595)) (lf 3293467)) (node (node (lf 120409073885339) (lf 9372026940224896368670) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105533) (lf 1157555960211685458) (lf 2105533) (lf 2105533)) (node (lf 2105565) (lf 9002902903167637831702) (lf 2105565) (lf 2105565)) (lf 3342675)) (node (node (lf 1324087980348211239) (lf 9371900852629469298742) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1695823) (lf 8781397851398063046664) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 8781559996377811468324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6715398548333900709904)) (node (node (lf 3288670225) (lf 725157614727577612) (lf 3288670225) (lf 3288670225)) (node (lf 12544200349672429731860) (lf 7748524300655548481548) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 14020102025499227619388) (lf 6862972505321892069400)))) (node (node (node (node (lf 1368215) (lf 7896026202248525037592) (lf 1368215) (lf 1368215)) (node (lf 134702591025317) (lf 141296773791758) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 6051225688587089690638) (lf 119311441748119) (lf 119311441748119)) (lf 2105597)) (node (node (lf 15944596496389) (lf 9297996768450533867548) (lf 15944596496389) (lf 15944596496389)) (node (lf 8389107765) (lf 90170758348836) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 945847186716147732) (lf 6241820749) (lf 6241820749)) (lf 3309867)) (node (node (lf 8117414157133615939724) (lf 9371873825534146887724) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893181639) (lf 639585915219591176) (lf 13893181639) (lf 13893181639)) (node (lf 16175128777) (lf 7748380193164053757978) (lf 16175128777) (lf 16175128777)) (lf 3285391)) (node (node (lf 12416524455) (lf 9371927886321861476428) (lf 12416524455) (lf 12416524455)) (node (lf 131406606491847) (lf 6124958620587021942796) (lf 131406606491847) (lf 131406606491847)) (node (lf 68727329169461) (lf 8781559997477323096102) (lf 68727329169461) (lf 68727329169461)) (lf 6420169582758764707864))) (node (node (node (lf 13490069641) (lf 9298059816646293913624) (lf 13490069641) (lf 13490069641)) (node (lf 855785096552431766) (lf 1157562552718147598) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8120901717) (lf 7453232281387094294542) (lf 8120901717) (lf 8120901717)) (lf 3514795)) (node (node (lf 47832447049751) (lf 8043537107742221467678) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341883) (lf 1157555957258895398) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 1126010965704917012) (lf 6376087639) (lf 6376087639)) (lf 3408193)) (node (node (lf 8191210140627843104918) (lf 9150512897748741242926) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 50033081294923) (lf 1098953083653881864) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846282987) (lf 8781559990880253329434) (lf 16846282987) (lf 16846282987)) (lf 3408249)) (node (node (lf 97318390243469) (lf 9372063002007264231514) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 6124994649384040972300) (lf 7583965201) (lf 7583965201)) (node (lf 8523538487) (lf 1098989367538040874) (lf 8523538487) (lf 8523538487)) (lf 7600770210677578252312))) (node (node (node (lf 112160656195725) (lf 6346391615862070296604) (lf 112160656195725) (lf 112160656195725)) (node (lf 12416639129) (lf 111059332055060) (lf 12416639129) (lf 12416639129)) (node (lf 67626206978075) (lf 9224281842053018107918) (lf 67626206978075) (lf 67626206978075)) (lf 3277077)) (node (node (lf 972878685320454280) (lf 8043618172535514284062) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325151) (lf 909835987185123398) (lf 17114325151) (lf 17114325151)) (node (lf 778329) (lf 9002749780780306956310) (lf 778329) (lf 778329)) (lf 3260747)) (node (node (lf 29140078338053) (lf 7600896327959819272246) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027432139) (lf 6125057697579801018376) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574799) (lf 891802890870800420) (lf 69826572574799) (lf 69826572574799)) (lf 3506557)) (node (node (lf 131404458746023) (lf 141296371318792) (lf 131404458746023) (lf 131404458746023)) (node (lf 120410953392339) (lf 747674506776330252) (lf 120410953392339) (lf 120410953392339)) (node (lf 139105067229403) (lf 9224444004624952574026) (lf 139105067229403) (lf 139105067229403)) (lf 7822176175558769311768))) (node (node (node (lf 13892968591) (lf 6862963500321660567580) (lf 13892968591) (lf 13892968591)) (node (lf 67623924883483) (lf 738678859909857306) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356763) (lf 909811792090447892) (lf 138003676356763) (lf 138003676356763)) (lf 3473693)) (node (node (lf 119859250954395) (lf 7379517376979811090472) (lf 119859250954395) (lf 119859250954395)) (node (lf 1450145) (lf 1157562559160598638) (lf 1450145) (lf 1450145)) (node (lf 1777825) (lf 9224281846451064619030) (lf 1777825) (lf 1777825)) (lf 3539285)) (node (node (lf 161631833538599) (lf 9372080996614564446262) (lf 161631833538599) (lf 161631833538599)) (node (lf 43435743043599) (lf 909801896485928968) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9002956954059747770404) (lf 1974385) (lf 1974385)) (lf 7896026197850478526480)) (node (node (lf 11879702697) (lf 1157507577001721868) (lf 11879702697) (lf 11879702697)) (node (lf 14832804051) (lf 9002920912068589207564) (lf 14832804051) (lf 14832804051)) (lf 16980599005) (lf 7822203197156533583896))))) (node (node (node (node (node (lf 2483101701) (lf 9371729699350954491928) (lf 2483101701) (lf 2483101701)) (node (lf 168229171806260) (lf 1157516373094875148) (lf 168229171806260) (lf 168229171806260)) (node (lf 1761367) (lf 891790796242714638) (lf 1761367) (lf 1761367)) (lf 8523833439)) (node (node (lf 26939175854089) (lf 6862999529118679597084) (lf 26939175854089) (lf 26939175854089)) (node (lf 1126004373065261210) (lf 1157533966220705818) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675210) (lf 747687700647411732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522847)) (node (node (lf 51129237069845) (lf 9150485872852442087464) (lf 51129237069845) (lf 51129237069845)) (node (lf 14228750536) (lf 630578715964833800) (lf 14228750536) (lf 14228750536)) (node (lf 1990887) (lf 6125057707475405668378) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 12282355879) (lf 9371873833230728282170) (lf 12282355879) (lf 12282355879)) (node (lf 100949364644900102929465358) (lf 7748524298456525225992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194321) (lf 909818389160345638) (lf 16175194321) (lf 16175194321)) (lf 9297996761853464100880))) (node (node (node (lf 13745036271621) (lf 7379535382582227583000) (lf 13745036271621) (lf 13745036271621)) (node (lf 134152768102564) (lf 747686058359308302) (lf 134152768102564) (lf 134152768102564)) (node (lf 8191327264458147414166) (lf 9002704740385986658318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3219847)) (node (node (lf 46732801155093) (lf 8043735265026314502172) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107373) (lf 1098968476816801825) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 111055640805396) (lf 8389369885) (lf 8389369885)) (lf 3506477)) (node (node (lf 52228882915343) (lf 7896026214343152943150) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535120453641) (lf 8781289765007005958152) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712081577) (lf 909811792090578970) (lf 16712081577) (lf 16712081577)) (lf 3441009)) (node (node (lf 6789194545579406164104) (lf 9371909873022863589454) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8781587041621250719886) (lf 675616911396077580) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028021) (lf 9224317884044176670758) (lf 139104933028021) (lf 139104933028021)) (lf 7600761203478323494936))) (node (node (node (lf 1155085) (lf 8043708241229526974488) (lf 1155085) (lf 1155085)) (node (lf 104465886920854) (lf 90162369667092) (lf 104465886920854) (lf 104465886920854)) (node (lf 14564384981) (lf 891790796242894862) (lf 14564384981) (lf 14564384981)) (lf 3293449)) (node (node (lf 118208171548823) (lf 7600842271570151194654) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 108862456250410) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 7305604289999667413014) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 270361) (lf 9371927869829187059758) (lf 270361) (lf 270361)) (node (lf 120410416455883) (lf 675614713715015688) (lf 120410416455883) (lf 120410416455883)) (node (lf 16980467917) (lf 9224317877447106904090) (lf 16980467917) (lf 16980467917)) (lf 3187075)) (node (node (lf 846773498580074636) (lf 725156514947497992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 6125012663782550487052) (lf 14027432137) (lf 14027432137)) (node (lf 13872528070710125068344) (lf 1126034055449444394) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 9150296712871999160344))) (node (node (node (lf 25840603766799) (lf 7822131141761518780444) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 738678859641421846) (lf 12416524441) (lf 12416524441)) (node (lf 67626072694811) (lf 9224443971639603740686) (lf 67626072694811) (lf 67626072694811)) (lf 3424537)) (node (node (lf 50031738740763) (lf 8043699237328807100446) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564861) (lf 1098987171535028294) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 7748380190965030502422) (lf 1827037) (lf 1827037)) (lf 3490125)) (node (node (lf 99517413531813) (lf 9371783759039157452854) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738507) (lf 8781388844198808289288) (lf 14832738507) (lf 14832738507)) (node (lf 13503584177088541343790) (lf 1125990074983727140) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 5829873768000938803216)) (node (node (lf 1071961176731410574) (lf 945830694041690120) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 133055269994707) (lf 9002758782482003574796) (lf 133055269994707) (lf 133055269994707)) (lf 9372081034555501134042) (lf 9297915701458217795608)))) (node (node (node (node (lf 1171593) (lf 7600869289869380583448) (lf 1171593) (lf 1171593)) (node (lf 1482805) (lf 1157533965281181708) (lf 1482805) (lf 1482805)) (node (lf 5839151175) (lf 675618012249899022) (lf 5839151175) (lf 5839151175)) (lf 1153061708313116862)) (node (node (lf 82209907429036952849072140) (lf 7896026204447548293148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1548349) (lf 1071945232335880218) (lf 1548349) (lf 1548349)) (node (lf 9224362949183415074970) (lf 945846087204503572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260711)) (node (node (lf 85835946946058649289785356) (lf 7600842279266732589100) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1736908) (lf 6124949611188743929864) (lf 1736908) (lf 1736908)) (node (lf 23891705892) (lf 7748371185964799000602) (lf 23891705892) (lf 23891705892)) (lf 3490145)) (node (node (lf 22542605918217) (lf 9150566947541339553850) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858267791) (lf 8781596009781667708936) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315731) (lf 1125991174495354918) (lf 16846315731) (lf 16846315731)) (lf 8043735258429244735504))) (node (node (node (lf 22541666230281) (lf 8043618169236979400728) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655831) (lf 891801246435426318) (lf 3825655831) (lf 3825655831)) (node (lf 999917328870719638) (lf 7453223274187839537166) (lf 999917328870719638) (lf 999917328870719638)) (lf 3293443)) (node (node (lf 10182981046451145187332) (lf 9298140883638609985564) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685058205) (lf 91270269976614) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 137447141097492) (lf 14832853149) (lf 14832853149)) (lf 3277107)) (node (node (lf 86441664369572614550798358) (lf 8043618181331607306286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14564270279) (lf 738665108095533064) (lf 14564270279) (lf 14564270279)) (node (lf 136355549855912) (lf 1125984577425588250) (lf 136355549855912) (lf 136355549855912)) (lf 3539313)) (node (node (lf 163831125213227) (lf 9372062995410194464846) (lf 163831125213227) (lf 163831125213227)) (node (lf 7583965263) (lf 76968632680460) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461982863540) (lf 909835981346619434) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 6346391613663047041048))) (node (node (node (lf 9887652997286160605188) (lf 7896161310237346398232) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 3825639449) (lf 91270269943828) (lf 3825639449) (lf 3825639449)) (node (lf 14564368585) (lf 1098956382188945422) (lf 14564368585) (lf 14564368585)) (lf 3244303)) (node (node (lf 84628054252200188107210772) (lf 7896017198347805163550) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 141300800765994) (lf 12819325087) (lf 12819325087)) (node (lf 14967070879) (lf 9224065673668950442006) (lf 14967070879) (lf 14967070879)) (lf 3260743)) (node (node (lf 1319065) (lf 7896026217641687826484) (lf 1319065) (lf 1319065)) (node (lf 119860593524939) (lf 6051225685288554807304) (lf 119860593524939) (lf 119860593524939)) (node (lf 16980222125) (lf 747687700915863588) (lf 16980222125) (lf 16980222125)) (lf 3309947)) (node (node (lf 25841409253391) (lf 88519813005320) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948497) (lf 9002704739286475030540) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979483) (lf 9224317901636362715206) (lf 69827377979483) (lf 69827377979483)) (lf 6420223625954293252120))) (node (node (node (lf 1216014782356914191) (lf 9150296715071022415900) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 4094124075) (lf 141297310842902) (lf 4094124075) (lf 4094124075)) (node (lf 121510733439179) (lf 82466190835732) (lf 121510733439179) (lf 121510733439179)) (lf 3195163)) (node (node (lf 1270064576834289691) (lf 9150566932148176764958) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 2105535) (lf 1071967772794011722) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 909809593067323414) (lf 1826977) (lf 1826977)) (lf 3227987)) (node (node (lf 12081004709) (lf 7896134305132256542774) (lf 12081004709) (lf 12081004709)) (node (lf 1810637) (lf 7305658325498614562824) (lf 1810637) (lf 1810637)) (node (lf 140203773255855) (lf 9002902910864219226148) (lf 140203773255855) (lf 140203773255855)) (lf 6715326490739862650896)) (node (node (lf 3288719377) (lf 1157555955245629448) (lf 3288719377) (lf 3288719377)) (node (lf 48933972369429) (lf 945832893065019404) (lf 48933972369429) (lf 48933972369429)) (lf 9372076526007534436538) (lf 7895981166252251250712)))) (node (node (node (node (lf 1237135) (lf 7527091320773662916632) (lf 1237135) (lf 1237135)) (node (lf 7852171285) (lf 1157555955514064908) (lf 7852171285) (lf 7852171285)) (node (lf 6376054807) (lf 8781325797102559870990) (lf 6376054807) (lf 6376054807)) (lf 1056889)) (node (node (lf 7674638256168252850316) (lf 8043618171436002656284) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107771) (lf 1157562553523453978) (lf 8389107771) (lf 8389107771)) (node (lf 6241869901) (lf 91262283989012) (lf 6241869901) (lf 6241869901)) (lf 3195179)) (node (node (lf 85837127663781805736230924) (lf 8043618180232095678508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 179226167279687) (lf 7748263089678137262088) (lf 179226167279687) (lf 179226167279687)) (node (lf 16040911047) (lf 747682203357724698) (lf 16040911047) (lf 16040911047)) (lf 3457381)) (node (node (lf 101716168335525) (lf 9372026963314640552008) (lf 101716168335525) (lf 101716168335525)) (node (lf 131406606491851) (lf 639588114242846732) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 9002902911963730853926) (lf 68727597867061) (lf 68727597867061)) (lf 9372080975723843518480))) (node (node (node (lf 9740205152083120300036) (lf 8043681219631762702360) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 450583) (lf 1157540562485264398) (lf 450583) (lf 450583)) (node (lf 8120901719) (lf 9224110705267177717774) (lf 8120901719) (lf 8120901719)) (lf 3416479)) (node (node (lf 30238650343447) (lf 6715371534432717832222) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091037) (lf 909818394999078950) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 1126008766681628692) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 122606218076303) (lf 9371783754641110941742) (lf 122606218076303) (lf 122606218076303)) (node (lf 1777865) (lf 909801896485748744) (lf 1777865) (lf 1777865)) (node (lf 1958123) (lf 9002902905366661087258) (lf 1958123) (lf 1958123)) (lf 3309943)) (node (node (lf 90671650296583557193433100) (lf 9372026971011221946454) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436448785) (lf 1071933684510261260) (lf 5436448785) (lf 5436448785)) (node (lf 8523817047) (lf 1126008766681628714) (lf 8523817047) (lf 8523817047)) (lf 6862900447727854010392))) (node (node (node (lf 112711552868493) (lf 9372062965723380514840) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639513) (lf 17247322132) (lf 8120639513) (lf 8120639513)) (node (lf 14564270233) (lf 9002902898769591320590) (lf 14564270233) (lf 14564270233)) (lf 3457297)) (node (node (lf 972865490711134344) (lf 7896026205547059920926) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17114325175) (lf 134151224066090) (lf 17114325175) (lf 17114325175)) (node (lf 17114587343) (lf 7453223278585886048278) (lf 17114587343) (lf 17114587343)) (lf 3490121)) (node (node (lf 29139809902597) (lf 9371864822732938641460) (lf 29139809902597) (lf 29139809902597)) (node (lf 1679437) (lf 7748326140072920563720) (lf 1679437) (lf 1679437)) (node (lf 138554170245292) (lf 8781397866791225835556) (lf 138554170245292) (lf 138554170245292)) (lf 3416479)) (node (node (lf 61026049810447) (lf 747686057956655112) (lf 61026049810447) (lf 61026049810447)) (node (lf 185823237144659) (lf 7453223273088327909388) (lf 185823237144659) (lf 185823237144659)) (node (lf 1702428837122097210) (lf 9002956974950468698186) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 7379454317788934766616))) (node (node (node (lf 13892722831) (lf 6862945485923151052828) (lf 13892722831) (lf 13892722831)) (node (lf 3959775259) (lf 1157555956185153558) (lf 3959775259) (lf 3959775259)) (node (lf 122610245066955) (lf 738675003700232212) (lf 122610245066955) (lf 122610245066955)) (lf 3375389)) (node (node (lf 102265185861787) (lf 9372080983420424912926) (lf 102265185861787) (lf 102265185861787)) (node (lf 1515697) (lf 1098993768604794962) (lf 1515697) (lf 1515697)) (node (lf 1810593) (lf 9224263832052555104278) (lf 1810593) (lf 1810593)) (lf 3391829)) (node (node (lf 1324087980348211239) (lf 9150666024534118629430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 44535523139655) (lf 9002758780282980319240) (lf 44535523139655) (lf 44535523139655)) (node (lf 9372026984762365821102) (lf 9002920925262728740900) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 7600842263873569800208)) (node (node (lf 7583703081) (lf 88520081440780) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632852) (lf 8781541968785162420236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 114852675792889672658288700) (lf 7379481339386699038744)))) (node (node (node (node (lf 1630359) (lf 8043600154838469885976) (lf 1630359) (lf 1630359)) (node (lf 134702859460773) (lf 725162012908371982) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976631495) (lf 6125012664882062114830) (lf 122609976631495) (lf 122609976631495)) (lf 2105593)) (node (node (lf 29139004497941) (lf 9371783744745506291740) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 891802896977936420) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1071947978161569812) (lf 8389369941) (lf 8389369941)) (lf 3326251)) (node (node (lf 990895282853224588) (lf 9372026947921477763116) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14430052551) (lf 5534662808028219293704) (lf 14430052551) (lf 14430052551)) (node (lf 16175128745) (lf 8781397861293667696666) (lf 16175128745) (lf 16175128745)) (lf 3309935)) (node (node (lf 11879653541) (lf 9372026965513663807564) (lf 11879653541) (lf 11879653541)) (node (lf 122609439662223) (lf 7305550241306580729868) (lf 122609439662223) (lf 122609439662223)) (node (lf 7852433461) (lf 9002920926362240368678) (lf 7852433461) (lf 7852433461)) (lf 6641530511643681980440))) (node (node (node (lf 11342651529) (lf 9371846792941266337816) (lf 11342651529) (lf 11342651529)) (node (lf 104465954168998) (lf 88520752545812) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973385241) (lf 7748380186566983991310) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 1252030385236410391) (lf 6862963501421172195358) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4228309039) (lf 1098969579348983846) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 1126034055449444372) (lf 6376087631) (lf 6376087631)) (lf 3440961)) (node (node (lf 8191210140627843072142) (lf 9298086850338686091310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1486237360290627659) (lf 1125974681820758024) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040943819) (lf 9002920919765170602010) (lf 16040943819) (lf 16040943819)) (lf 3424633)) (node (node (lf 11879686309) (lf 9372081016405773746266) (lf 11879686309) (lf 11879686309)) (node (lf 14027448525) (lf 675616912738271244) (lf 14027448525) (lf 14027448525)) (node (lf 205617131094102) (lf 1126010965704917034) (lf 205617131094102) (lf 205617131094102)) (lf 7822131139562495524888))) (node (node (node (lf 112161729937549) (lf 6641539521041959993372) (lf 112161729937549) (lf 112161729937549)) (node (lf 16711622839) (lf 141300800765972) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 8781596013080202592270) (lf 52232909905995) (lf 52232909905995)) (lf 3211543)) (node (node (lf 1269787) (lf 8855274911780210950174) (lf 1269787) (lf 1269787)) (node (lf 516145) (lf 1157536168196784198) (lf 516145) (lf 516145)) (node (lf 778321) (lf 9224110709665224228886) (lf 778321) (lf 778321)) (lf 3293515)) (node (node (lf 3557138469) (lf 7896044233139708969014) (lf 3557138469) (lf 3557138469)) (node (lf 114912724082829) (lf 738665108498317320) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 909817289648717860) (lf 69826572574767) (lf 69826572574767)) (lf 3359103)) (node (node (lf 131403384938639) (lf 891801246032773128) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361361107) (lf 7305658327697637818380) (lf 133605361361107) (lf 133605361361107)) (node (lf 139105067229371) (lf 9224471026222716846154) (lf 139105067229371) (lf 139105067229371)) (lf 7895963151853741735960))) (node (node (node (lf 927837191354318991) (lf 7895981168451274506268) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 138001394393243) (lf 747686059164614682) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855819) (lf 945840589646282772) (lf 138003407855819) (lf 138003407855819)) (lf 3490077)) (node (node (lf 119859250970779) (lf 9371765736944066543656) (lf 119859250970779) (lf 119859250970779)) (node (lf 2105521) (lf 1126034058066739316) (lf 2105521) (lf 2105521)) (node (lf 2105553) (lf 8781596017478249103382) (lf 2105553) (lf 2105553)) (lf 3359067)) (node (node (lf 100617059377319) (lf 8043681238323460374586) (lf 100617059377319) (lf 100617059377319)) (node (lf 52232104534031) (lf 945830694041763848) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200723024) (lf 9224317882944665042980) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 8043600150440423374864)) (node (node (lf 11879686313) (lf 725164211797442572) (lf 11879686313) (lf 11879686313)) (node (lf 16443416787) (lf 9003083041655174840332) (lf 16443416787) (lf 16443416787)) (lf 16980549821) (lf 7895990173451506008088))))))
set_option maxRecDepth 524288 in
private def p25060 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eda0dece830246037c05a802b004e00a403280050006001c01281bd1d420ba44148ea30f5a2eac0cb8bac9d470be405a88409d4306f47418123016a009c01480050006001c0128661195e1eb474fcbab1d3b06645d64e998a72155a06ac0b501a93a5e29587c69d2b14e42aa4e7b82de2eaa501c1ff055a059c5018a01060539d605a8cae916f053c74584fb0605210613384a48cc3037c032814b0cc204e20dec12301be02d4013802900ca06f417482f110520a0c20588b50f5a098412d87b30bbf08143da41bd837a3a0c0808123016a009c01480870292020403280050006001c01288b705da035433087ad0bbe210402d45df85ce037c644822104ee1ecc2ef87b69083037c0b387b30bbe1edc0cc8e9c8bbf0a6c17382b905160b2c2ef87b50f92092c73a466181be19840728840916f037c05a8829195e090411b87b48447059c1568222916b098c133825d116a081445b41bd837a3a0c0028007192a321c73cc5390c9932f628d850a94ab0ab40ff8302837b06f4080808100b5211e65780df105229544238e9c995f053c06a4a5590523a6417980d50f6e0a940b7484783321eb2420c2ed00ca04ec16c84e9099e1364745880100d6211a414c14b02711fd629c850a8cc30bb4032813b059e0b6427484d91d1618b6415806b0fe906f6741812301be02d40158027005201940028025038206f417482f9050604e42058e9d032e1eb4252c8bb08af115c06b440b9172099c3db41bd837a070409180df016a009c0148065004a102c0b38e791d2a03543d6813b059e133c3ea80e50fc1102e0b68005081606f40e08e830246037c05a802b004e021c0a4806500060094414829501ca3a5c15c82ed01aa3a747508841094a045c33c86370d7a09dc6578a5505ca08bc05f865f0cc2189c31686d90d9e0d1474f83810a3639ea420c7bb197a2102750c3570686008436c86270d9609dc74fcca506fa0c5274ec277192d3a5e13b8a529053070406f8027010e052403280050006009474c82b905da035474b88290f6e1eec3d982cb05a2129414d87b50f96045c12586131d3719fc172863d0d8520a6176813b059e133c26c8829105e0cf44154e9783660d5c0cc8065000a009464b8ca31c160e040118e97193d3a661418e99027203543db4e998296053c3db4a51949e294418149098fce3a344844e959cf204e418187ad09f63a2a73cc14b029e1eb265ec4cf027529765578ab10605102e0d9810102460204002840b14ba32c61b2805c94bb329c13b80ef1d2a06ba326c5150a15102e24d80e51d060404040805d02460d940028e790366009c04481491936297465e81af0d2e00843138cb10c9a197c03980c1097e102a74bc53d1d0123164628e8d0f61389e713865e9d2b19cc749c71d0d353a460028c8c997b0d9464d8cbd194e075c7488cb894af0d5c1a04a5394a6295c1814e0b8682382c0d74e918a7a14642854e8f8a32062a746c14f08ae036a745c14f01b53a26713868a9d0f1b6c3774e859bd61b62741c029004e048c7354e818a2e142a327c2a31ce91036399864e8813103420484e49cff0c5473ec6cb0c4e1b641a04e7b8a1614f46554e7986ca329a73bc37300b939d630a84a705ca045c35e87570cf139ce17287290e561b02735c2331cd539c607786730c5a39be36e83448e971bbc399874a88d70dcc031440b8822102c23584e50dfe1d843834e6d86620c8a735c0bf0cc218b4347817a8dd31c8c3b086e89cd3382c1a14df9839e37e40d646b79bf2398a33dc2e50d7a18dc35081ba89c71ad435b86370c721af433d82e509c6045a0bac175017e1a3c733c71d0cc126ae310861d0c3626c42af89aa9ccb07440ec8a2c9ca7394c18a46d18e0a1b42731c1cf0361384600480ed0002384433846358c6a1a7a318c69d0c5f0004318862e9cc30d1470581b09cbf18d43494e5d8d260c6472dc6350da539663a4864c9caf08d4710ce211c893956310861f0a5a14bc192818d062a05e4729c6d10e0a1a42728c5110a59393e1f6830e9be737cc18a4e4d8a22142a725c40f1c930c641ed8e478d96389e3a486ec8db71ccc36d4e0d8c3a186c29c8e271c1a17aa722c2350419390e20289749c4f13d42768e27091214e47184e4186ca0c3a32dc7470cb503b608180ec92e3158c2af89709c7f08d42078e2e9c7b082c71683d88de71c143794e3b8e3a1bc271cc3470aa125de310861f0c3625ec4bb855d12e538de198852c9c6b06340bd4e3383a206b2718c6210c3a0d8c2a84e2f87b60834716c6f30e0a1ac2715c1d902f938a63a486aa9c4f14e430e861b0b1e38342f44e25820600240594e2382f61a2c31386ab0419081e11982069c4305f470ecdeb0d55081e70e82069c3f082470ec6ab0c4e1a2c0bd4e1b8c3e187417d82f5044216ba70cc215041519263a386489c2f188430e85509c2b1c743574e1380021b6c708c7330c51383e01e8098929716f44a549af8b7626ba706c2f505de0a0a705c69d0dbf1c1436f4e0986f6381e1a28e058632380e6fa86d89c0309dc1064dff836606b26fec18d02f137ee310861f0a5937e634b86270d1605e26fbc69d036137d63a486ca8d331ccc34c44238a12108c1f54df3864a14b26f8c1d11bca37be0be8ded8d2e37ae3a4868a9bd30dec18c4de794ee07445374de583a206c26f1c1d102f9) (q (ReplayFast.packedGroup 6 0x6161e0831d074a0eac29f8ea1030a0fd233ec02707a6046416c82d505ba00ac45a87a70cfa14ac2dc8eba8c5b046416e82d5059e0ae41e980c1004e00a40438149000a000c316879b0fd21f5474d87d28c5b046417381211cd618b2760c7a5107e209c40a8e9b8c260a5474d810e845f08bc1724e6b804e00a40408005000608840b3819900b639ac5d64ebf8a563aee424806b100518b608c82dd05b20b5416783d30056009c03282ab1d5a13643164eb386c60d4a755c32f0749197e1a3830e8c5b0f042918529066212e61d283ab0a7e15ca155c67d0c5a0814330411987a6052c05a802b004e00a40448149010201940028003000e0094414813f09ce13b426784d509b2136c15580f102320abc18184b90fae1fa43f087df0fb6184c09c806b0fba1f3c0fd86279cea047a25cc2af06060abc0cf8220823304643e887db0faa01ac10287cf0fa6061c12241199d66019408c81fd0cc218b410284b882330c0c08c867117550aae05a8065029604fc26d84d5099e13b427384bb07a6030401380290112052400280030556189c3cd87e90fc21f7c309849b027204443ee86770cf2190431b86ff0e121394204843708da1f942e685d50b9e16a43ea87e7054a1802313c0b500ca052c09f84db07a600ac01386270c26215c295883e8c4f3aac0038003000a021c01380b501820f4c1558065029604fc27684db09b213540908ebb045a02fc32f86270d563af610782089d773aec0fe87a7108e19f275dca5506060a3c040805b00ca2eac75a82c382921e9c327867d021e0b0c74dc22f1d353aae0018005004e00ac05a83d305560204032814b027e13b452a805b09b6136426a812100523aac116852b116a07240bf817517593aae2958835107e16f440a44b9848219f2155c0b500ca052c09f84db09aa133c25d83d3018200ac0138029011205240028003000e0aac42b8eab0fa21e6c3f287e10fbe0a6c25c48578c26185c42b4eb984f2083225cc49b021e10dc25c47138c7e1c4a755c007000600140408065016a20a40a5813f09da3aac26780fc9d6b06640f042ab816a01940a5813f09b6135426784ed09ce12ec0a48eb50fa21e6c3f487e10fbe0a6c0878613093619dc33c81390c8218dc3ee86ff0e12102423685cd0baa173c3ea87e705563ade2d286009d6b01940a5813f09b213b40408eab0a563ace45a8eb19d5a3abe0bf823c9d5b20544068205104d3aae0a58e7b03fe0a9c1814e7b80b639ea1e9c14b016a019401283d305d204fc27480d69c5338a432f4ea98c721cfa337c1110973139433c87570e110f4e0a580d4827312541e941179d36043a060c0b50056009c01480890292019400280df0246045c09c82e905e20be441484b90f321eb4130825b04d21ecc3da87c70c2e0814074866f0c4e197c060811b1d4f124c25784b50f861efc1e9c4bd07a539d6182805e908306040f044b985f202d401288408473185c10d86b50c6e1af411c82e48273045c09180df004e009473a81390f32053425c82e702363a9625a8ea3896e0c3a1fac5290ae504760a684b700b204721e9c43307a613941fa870f8e121bde3ab86f68bbf18f438784e48b6b0b343db82d30bbd12e60918027004a001c0018089010e00a406f81171cea04e43cc814d0f5a16d4157811b096a12dc25c8e830f761f243d782a10d4d3a8618e80228d47187430f87c90f8e127c1508595087a0fe40dd86f90e821a8a741ca030dcf016418745b5804a001c0018005029202240438029004e00ac06f8123022e39d409c87b90f5a1e643d98e830dce0a3c15982b70f5e1f2435387bb060a1efc2ce816f0b6a324a373c14d02360c0c25b84b903fe1eec3e487af053a1a9a2dac52b0b691a9e25181bb06b61a9c38886e69d3f1d843af4e83800a001c308861b0c3a187c3e587c90f8e0a742cb825104361ad431b86bd05ca0af416180e9017e19bc738c7490cbd0b1e308861b0c3a187c3e587c90f8e0b1c45cc29d04a2138e2cb84e28273009401380df022e39d405a8065029604e409d82d905ce139c26c811b0c9d22d63fb806b1061211e2dc85bd10a11f166bf84651af11e9e403806b109919f63f9806b103119c60cc8331004519863f8806b101d193e3ce806b0f4d138e10d82e50d6a1d5c35e41bd8c2e0fe437b86370e12105c27241178246037c05a8027005201940de85cd022e0ba4178882909c61eb4130825b0f661ed410282870815138e17882e904ce22d414388b8822f3a0c09180b5004e00a40028003000e00943308e750f5a045c74f446b8e6619c208bc025004e02d433081230056001c0018005011200a40de8e751d06021c23582e709c608840408149024602d43308e750f5a1ee4080816700c61ebc182829f0f7e128408b86790cfa18dc31d87250d4a06dc13e87b705a20b343e588c50c26075c29485810f89138e0038003000a0524043802700521eb401587b905de0b9c15c85cd0f660a6c29587c704a2193c271821b0f9216442cd860109661efa235c025004e198401487ad020202040328005000e39c4423846b054a3a82423c7ad02ce211a738c02700561ee401487ad010200140038ea308d60cc46458ea500c60d946468c8908d20df413e8e709d4b0a9c750cea1191111ae5248a4d060607fc2354ea382de07fc0e085cd01be294c1448ea184fa) (ReplayFast.packedGroup 6 0x1af42cb86370d6a086a165c1fd029a044440c824b078614ac4248617040a20ac15483030c3a0b2c42543c3859a0f0a1fac0b5101e046416ac813017a0444404426b80ce053405a814900ca0b443f8826b086213a427884fb0892115422787ff10061ff430b859b027206f4400849d0ff20b1e1a382d484d70f04033812b016a052429588030c2e094408c87ff058e09ac30e880505970a74271426b829a09ac28142c7895e12d440081390ff909ae26b85b7100d05fe0128007000a02240438027005603cc06080d5016a1ecc0bf81fd0b6a3abc3da8e97018205340798027010e0524002800704a208143db82a9060618743e4829d0b2e08e20bfc7b3016a052403282d1118a05fc218844908aa113c3e087c70f7e185c2cd8139037a1f0c24e84bb0f7505fe3d982c70782053408b87c10a561f1c30b817e823b04743dd417f82fe3a9c281417f89ae16dc3e54117878205342688ea50a0503560a680d482230b4c757410f82221222060c0f3018200ac0138029010e05240028003021e092408b817f0fae22ec43c826304d604ac47c82cb120d05fe124826104ce09a440687b90f4a0fd441d4117821e092407980c1016a009c014808702920014001802508b212843d6879b025601a43ed856f022e0a6c3e8825902fd15be30b86190fca14943f144a185f2115e05a845688b3043c17b82e9049203cc0608027010e01940028003000e098412d826704d211642508bab032e0782250c0811ced11660a481c108b2019c15f87990f660b2c3e344598f621e743f8880307eb04ac165c29b0c2e045a0cac06b00d21ec2087c0f3018202d40158027005202240a480050006009408781950fae22ec43c8e8b025a10c422984591206241c25086170cdd065608780f3018202d40138029010201940028003000e009474687ad00ce01a43e787db032a0b2c4fc8bab13ee05b40b5864f055a07ec07d831b859a0c0a165c007000a009405a8e8d0f5a1f6c0ca83c100ba0b2c17682ef059a0b4c07d87d3099612ac05e850308921f7a165c05b03f601742b780f6845f162c2854195816a290c63b8a4502da05ac0fd82ad06060b4c0bfc7d3017a1f7c0bac4490233134418d842c821f03cc06080b50056009c0438149010201940028003000e046408787b90f4a019c09580690fee20c40ca89f913ee0fd40fe822f02ea0c0c3f582a703c205fc756419580b606543d383d2832b001400382070cbe3ac20bac22f14061faa09dc2cd1081043e09d811901e6009c032819505da0bbc087864f01f60b34165410f821e02040ca87a702320014001800717560094013802b016a03cc16882d3039200a40ba47d58d960c5a3d3c2e700b6059c110467d8996140a0cac025004e00ac05a80f30232065416881c9021e001c00180050102081c02d8bab00523abc0bac1751d39133e227840485a30b4415c420783fe133a0cac10f041e04ec0798029010201940028003000e19f417e82ff03fe016c5d581950c9e2eb407d826d040d1ade0e786b68cfb133c02d89f913ee0c0c15280fb0c9f0f043274671889e0c3a267c167055a133a330c4ed09de0c0a161c4cb07820bbc17684ab068e0b0a32fc1ff000a001c1538eb5099d193e265862d0c9e0b522b7c3570366001413682a714a6382c2b7830306ca297a2b7c36514b50b4603580691189043e08c813b01e603040138087000a000c2b7810f059a03da165c2cb046e0702087c2ef05da019407c80f705a2043c1e0831d09960e9423a864f8cbe113c281410f821e184c3d3456f827603cc0028003000e15ba316c4a909560c3a2b7c08101ee39ec15381ff099e07144fc89f70605133e5268a49060512ee1e3831d099610261a383a487a70b341698eac85731ef403387fa8277046407980c10056009c0438149000a000c09d82b907a61ee403387f707eb0b6c16682d31d8105d6119817500d220621e9c025018200140038c77016a019433843c3840a20aa184c0bd1031043e15c81490c9e198414d810f0cf218dc35e82e504a23afa117c1fd053e043c33c86370d7a07840f3817f0ade205441f8613045d04ee0608081000a000c003813b148629145d48a5500b50b660e7817885ab0f04161ceab0a0507063da80670fe504ee5218c77148a2ea40b781ff03820c0a08cc0b5004a32ba088c3e507ce163c24640f3818202d40138029010e022403280050006052c1e980f305d220a409f84d509b2136c08880f102321fa43ef813b0557097c2db87e482771fa43ef85bd0fa5046617b82e900ca098412d88410555044605a806502960ba409f84db09aa133c27384bb05f60bc40a481190f361fa43f087df0c26126c09c81110fba19dc33c86410c6e1bfc38484e5081210dc23687e50b9a173c75b87e6823302d4032814b05d204fc26d84d904c2096c1348857027604620c2c5b7104104ee17b82e9033a078208cc64f0cc20a6c16140f387a602d4015802700520194012811905aa0b6407987d70f9e01ac3ed84d907820c741d58e8f004503ce316811905ba0b6416a82cf05de0ae41e9814b016a00ac0138087011205240328005004a19f426c813b01e6061441f88270fee205441b86130baa0c241e1850307ea1d7e2dc883a87eb11442258833027220d21e1c4c10c260f0c41c855f0c121d7c32087230b010c2625a84b70611))) (q (ReplayFast.packedGroup 6 0x7040a9861b0c4225e430e897d0c22011c0e2891503e60a840dd86a10d4a18dc31d87250eb617e427085828383070428485050c36187c31089790c3a25f430884f506020bd408f8891094e0a8c2fc87550c6e1c9412485ad1bf60c142ac896d02ce0ed447f81f70b05092617a82fb04490706284861b0c3e25ec30e897d12a216bc2cb824903810a3e142896684972c0c13c8ad88493188430e81ff047307141b9855883ff186c30f897b0c3a25f417d82f5045625442cb8aad042629820fec5790a0a15da0e0ca610c360bd427a8301023e224417d81bd104a027c1128950837b13ec18082fb01b2004406e4197823e22420cac58f023105fe576837b15f905d613c8e2e8277188430e85370aa104e61ed812d80021bc438e862a823b1d1c32141198c3a186c2f384831c19045e3498e5b062d04461198e2081eb0bfc177801d002e0782079c46307b103560ff8167034d030606082970526220a060c87d05422272044c4ed0c3612e2015c02b004e00a40438089029201940028007004a03cc060814d01aa0bec08880f50f5a1f5c03487db0ade045c3ee817f086213a4278844908aa1f7c3f280bd02721f4c3f082590fa2166c0de849d058e1f6208bc3c105f6053425a844f0a06135c26887e90fbe02f415587d281eb044405a814900ca096c07a811700d2046440a8831017a0b0c41a411984d2096c13082fb049202d408c812d027605d416a881d102621442cd823905321fbc17b82f105d2047209dc26904b6098417b82f105d2092440788191092210c2cd8239053204743f6412d829a101c05e82d510322024410843d0b3606f430b8493093a0f0c40b84cb058d046612d826105ee02d4227812d032a046440e8813040a04ec416419584b6098417b880f1032081409d882a825b113c25a826904b60bec0a680bd103220841e0850309ae128208bc25b04c21ecc3da8205022e102a08ec1e1032e1b9c0e3411780ca0bdc09d40f584b6044405a819503820ae407a8067017a1fdc0ba87fe81eb04440ca82b904b60704134826105f60bc412481490f721ecc3e38617040a102c09687bf087a166c11c82990f5e045c22487c1027206f43e1849d01ea047208bc3c1022e092c3e081390f8504b60ca82b90782096c0e082fb029a12d42278503022e135c3e085bd0f9504460a680b504ce0974096811111fa02f4482844d01ad04b6133814d016a1292088c14d08ad035606080f30056009c0148087011205240408065000a000c0038025022203543d687d700ce04ac03487cf0fb604b40fe89f9149a081e0e2816a83fb02d42b781fd02fe11243ef80bd0fa6061c75041fd855e0f040a684b5089e140c08f84d10fbe02f43e982d3060607ec73a412d816a1f4409686110c3a187c48488b90fc904b63e887d70782053405a856f025a1f740bf843109d2112422a87df0fca02f409c859b0fa61f840de82d3093e12743f387d9056e0d1c18183a903b609120bfc7dd0782092c0bf87e102721f7a096c7d7089e04b20bfc3c1029a13447518502825b1f5c1e0814d016a12d428184d10fbe02f43e982d3025a0c0c0fd84b5029a189a096c7d7051e0acc15b87cd12121a9c18287d8822303040a680f3016a00ac0138087029202040028003000e009406a812d0f72019c09587f703fa04441578207060605fc16d82d3107e205405e883508961d7a161c3210302008a135c14d0235081e17789f9040e0dcc02f417f855e07f40a6830305b60b4c41f881502fe1d7a0c2c3bf061505fe18685a90b9504460fe814d101a0f4c08883030c22187430f883d117220ea088c2a902223ab2096c025000e000c0028089010e009c01580f3018203540a680b502fe0abc166812d09f6112422a826b03fa0c0c16d82d307ea0b6c169818484d7019c05a806505a21ffc05e82cb038104b6034812d016a052404083090586184430e861f04d6116408c88491096210c21e831a88b302d4088861f0c360fd430f861b030b02f40c2882485ab206c05e884e84d70bbc13589f8858707f4157814d016a0c0c16d82d30a560b0c08c884d103216e442442c3855e05340fe830305b60b4c295885705aa0f0412582c307860fd640e884710a50f0e05e881b0272207a184c12d00ce02d40a4808105a204643ff82c30ffa10cc18486110c3a187c40288030637165424f84e50e1e0fe2184c3c10496200409c86170a56200a166c2cd02221ed418d861b0c3e0c243e5431b82221ed40fe82af029a0c0c16d87cb0a560c262dc87c6859b0524040806505a20b34224845505961f1c3e085bb0f690b361e081190f8214ac3e3861705861efc09c87c304960bbc3518e830f5d0b0e157814d096a0b0c08f42cb863a060c01142c38442059c73a426b840e39d2125c14d08b105fe0128007000a02240438027005603cc06080d5016a0524032817f025601a413582cb086213ec2248455089e0b3416a811103fa0534161881d10a2213c125859b040a08e4416828f06350b0e0fe814d017a208440d86170786166c09c8303037a207c24e82c3102d0b5605a884502220c22166c0b505a90b2e0fe80b507ea0b2c29581190222053425d881d10a2081441682a9059a0c0c30d85b910a512ee05e8821078612ec30d84a08977053418182db094316dc4124459895e19f21e1c2510c2e0a3c15b82e51046) (q (ReplayFast.packedGroup 6 0x18744e1861109ea0c0417d82f50436019400b801900f626b41d8808d129201e447a84c500fa0b7c0f8891f01aa256c2cb809f0b8e22cc39d811b0c82037c226407d8c3618840de8855028e011c17d82ef011e0a74160807c811b186c31081bd10aa051c02382fb05de07bc047829d057e01f6122805880f7086c00c80650256186c31081bd10aa1e54078861f1382095c2228147008e18744e1861100f601f447a8949058a07bc14e808f011a137c1db80cd00aa04cc1828681136619042ca873b0b8d0a7630d861f0c42270412b8445028e18744e1861105f6195432b86390c761cfc36085c705ca165c150895b01aa247a10dc61b0c4206f442a87950256064c27f852305fe0bbc252821b1082022210dc12b0c3618843ca861f138206f442a8445028e011c30e89c30c2226b40db894903fa01ac0f78a3b1462023c1c1837b0cae28d431d83650e1a015425184e4836f0bfc17788408327188430d861f09da0c04177801f003604fc47a8513064214b44db831d017226b40348a208257186c3108795037a21540a38047121600bc0fa812b0596064c31c8655012602341d88065135a0c74252419383ea00bc30d861f0c42270412b8445028e199c34a80d1016a06dc0c98171097106de310861b09da0c04177831d003626b44e6813f00d223d2095c61b0c421e5448581f5037a2154017861f1382095c2228147008e003c0088015002604ac04986550c72199c25c80d08257186c310861f09fe13b41d889ad0756144429740f18c3618843ca81bd10aa06dc07883b707620eec02a89ad132e0c7410d890b005e274400880130255086e310861b063a18744e1861f138213fc2768041094a0c14291807d06ca26cc1d185950ae60b5453041b78c3618840de885503de07d40f889491216247c0c0821b13a2004400a812b89722902078c61b0c421e5430f89c1037a215412b8445008e18744e182ff05f612ec0128031005e265c48584e1034e086c48f805f00b603c42ca8305136503c617a84f50602046c30e861b0c42270c15081530c3e27040de885504ae11140a380470c22171c39e873f025618dc31c88f50d421afc07881b705ca09cc4ca421b804a0bec17f861b0c4200bc48584e1034e054c30f89c104ae111430e89c30c220a7406a895b0b2e0b1c10d44e18c42186c276830105de006400e8181143a04fc4a4806711e90a7630e861b0c42270c27a830105f60bd4151829d052e22cc4ad8995023603540788019030223d450e8067129112ee0a380d30126199c3a086548257051c39f87450c7218f432a86bf0cd6023c172812b019d12e6310861b09f613b417d82ef085a09144db80bb00b10c86310861b09fe0c0417f8321002a0c7c4d68099132e1e5401880691399129630d862109fe0bfc18080990f2a13b41d883b7135a01541b283a48943075c55e449f86020bec27d80d889271c443354459956a2b2c0e88ae481bb165c06e40c589f613b418082fb05de0314745800f027d115e31f8702889b1a0409844318e46102e3b0868087eb14442b943d38b860f0e35583b58e921cc218dc3d71c5a0822184c68f1c2a0822171c46302e90b5628485ac85a3187c30e861b138a16ec4dc42cd89ca171c754870a8597188430f8534858f171c35a87570e790b0e19c830a85730b9435f86390e7e171a15bc6110e7a171a155c6210c3e14540cc852e849708fc09dc23500b1015609d80550c3a18842ac861f0496059c2a885050a5d04ee02a861d0c36187c4d089a312ae0aac2cb824b027605b40cc8afb15b2186c17f82ef03c62b040e8893884971874310824b0ab10aae310861f0c3a16bc284855084ab19e43ab866480ab187c30d89a10c3a268c02a859704aa255a02ac61d0c421564023861b133e184427f84ed05fe0bbc2a8813b0a7214ec15588a500aa1e340a481f9077a160c396863d0cb2023c03281e7075224e4035899a8557186c30e89a30c2213d427682f505de051425382a30bf21d7431e867f022a037c144848d130603944ce428f8c761ca212ac61d0c4215640e282fb05ea1644115424b85fe0bd40e342238e561b520ddc167045501660dd861b0c3e25ec310861d0aa2092c02c419783f20ef42c140dd853a17e202cc1970c4218740dd85510aa6186c27a830105ea088c06e889100b2047a06ec61b0c3e25ec31089790c3a25f430884fb06020bec25382a30bf207dc3aa82e304aa095c31b88ff104a1c9406e858300860ee44b542238c36187c4bd861d12fa13ec27a85910b2a390a0fbc2a3094e171c2fc873d039b1d5c3aa41978c4218740dd85510aa6186c30f897b12f225f430884f506020bd40e688ff04aa07dc111828f0b8e1cf439f86370c721d54393858309c20ef42fc87810546015c0cb428f8c4218740dd85510c36187c4bd824b887a11044ba830512d5088e30e861b0c3e25ec2c9897c839b187430f81cd03ff16341ff85ac839b186c0ff86210c3a06ec2a982fb039a088c4a841cd8c36187c4bd896b088218844bc83b90c3a25f430882ff05de165c12885c70a5a1454288873f15822bec31c87270b0607340f1892a83ff188430e81bb0aa6186c30f897b12fa0bec17a82ef03fe148c285858f044625442cb824b051d07fe2c681f38a46142a0e0c63f0cd906ee0dd85091c3607fa0ddc61b0c3e25ec30e897d0b26) (ReplayFast.packedGroup 6 0x25e1008096830f15940c0c3410dbe1c7a0b3c9291296250a099cded035504ae1df8408811f04c434087610ca619dc04782e10229047e1e384ab0a05045e30c858081eb16ac259860081b7053408f40d1889213441e08502811b04bc23684570d0d00f617d803d002e006417782450119024608b817a811b186c30e803d002e02244be82d109f613b421640898662188430f85130a5900fe2408424807b187430d84ed05de0c040468011027e23dc0a18013002a0094020861f011226641dc86210c2213fc17f803d0a6a1e5c01f81f910b203442c0855b075607a404840d18c3a186c30f89c504ae110402083b909f613b4394872d0e561c4433486d701a20cac20c8132811b187430d808913320c0427f84fb09da0bfc17d82ef01321e5c07a8021003e036c09f885911ee00c44e68067011a07a44a640f58c36187427f82ff060202643cb80890c42187c27682ef0a6a02341d58091030207a2048c61d0c3626c4020894d0ac206da044c62109fe024418e81670a220224310861f05fe0bbc420852e8123186c30e81870f2e26c4095809101ea06de30e861b136218844a681fd00d628ea048c61d0c3626c4048812b030e1e5c310830109f613b417d82ef01b604fc42c88f700d2273451d802f03fa06dc4864091825601041d7861b0c3a061c3cb81f90292184418084ed05de0094008813f11ee01a42c080910e5a064e3888658830f0c0427f82ff1c1d04ae30e861b008213ec27682ff05de156c2b0894d03d2061c00e8021025625f20b3c4ff09da0c741d5413d83f20ef40474133885a26e2095c42d05a1044e199830a81e31d74388867e8137026c458889f01ce21ca04dc09b11ca038c4c940dd8a26142a06ac0d504f609dc56d40d5950609e454b40c79ce6160a04dc0e501c223ca03ec53b1c6101ee13e81ae80870cc418640418c42186c27a830105ea0104021811f1165015629c85ea8087010430d862109fe0c0417f82fb05ea0bbc02180b500f6026c45b879510aa01f402a804b139203344fc407d8c36187c31089c105fe0bbc17a82fb008602d403d88b710aa13fc180804101361e5430e89c300fa031c2ca85971366256c1828997059600c44e480490376247a063c61b0c3e18844e082ff05de0bd417d8043016a01ec45b885504ae111430e89c30c2207da03ec4ff0082186c30f862113820bfc17782f505f6010c05a807b116e2154222830101361e5430e89c30546129c0a2861109f613b42c8807d0bf21d5431b8709085226dc2098417142627ac04584e480f7187430d86211386187c4e0861101e22154222825700f616440fb407b8c3a186c31089c3094e0a8c012807b1366031c07888550c3e2704222825701aa027c124895a81ab051406a40c7808602d4310861b09f613b418082fb05de037c09e88f501c6031c4dd407b80f6010c05a861d0c3618844e182a3094e187c4e0861109f613d4276830105f60bbc2ca843d0226037c09e88f501c626ec24684890b9a0f442fb87590c721be41fb80a101b9044e30d861f0c42270430e89c3008602d415184a709f60c0417d80dd087a051412b80a101ab034c12a811280f701ec06a86210c36046c4dd8481008602d4310861b09f613b418082fb05de003c00a813f084e23d44db80b901b901ee30d862105fe0bbc17a82fb008602d445b885509fe0c04020809b0f2a035408d89bb090213ec2768193084e01ec4db80b911e9046e22d80c58a763aca03dc4ed016a0bbc180813f0c42186c062801b003201ea06ac043016a188430d84ed06020bec177813d11ea03c406a885481e3010c05a849e818f031c06ec0d910a9031e30d862105de13b402180b5060204f447a84fb018d032631c86f907f1031e05c89b7010b0f74214407b89722152021c0430c6e1d5430e861b0c42270c15184a70c3e270430882fb05ea03742fc807b12b5010e30e861b0c42270c15181450082187c4e084ff06020bfc332873d0086256c0de8855088a095c06880cf004a028404d89b30f2a00bc018890b132e02140a98167123e01240f8830500aa0edc35340858c220bec17a822b0b22171a021c6bd0d06199430e861b0c42270c15181450082187c4e0861109fe0c0417f825101e2215408d84dd086e11044db8997093e031c06488f500b20b04172813300ca025c3ca812b0c42186c27d82fb05be07d4042890b0266010c47a80c71d1504ae30d86210c3e270408d8441132e10dc4db84dd0cca03c442a82510d7a1a0c30e89c305460514020861113fa031c06488f500b20b04172813303ea021c48580431391046e30d86210c3e2704128861d1386165c15b40f184a20514222809f019d035605b824100b101f630f861d03fd01ee2c8822480f314dc2b840758a6e15ca020c61b0c42010401e8017003201d403b894903fa01e46f38a6a80f3186c3108041037a215401e801b0032005c25c403d8c3e188427f830105fe026401e803b0a69010630d86210c3e0bfc1778795025601e40078011002a004c020807b129239440f4407b8c36188427682ef060204fc47a81bd10aa019c25c8a2080f3186c3108795037a21540c98079132e00c403d807d011b188430f8e5080fb27344f086210c3613fc27683ab13de0e144d6407b802e006425c89d480f304ac078861b0c421e5430f89c1037a215412b8445028e)))) (q (q (ReplayFast.packedGroup 6 0x165a312c6b90d65188e35c86628c231c1433a460f8e0a191a287c72b0a1d183639586e48c171cac35245b98eae16e2303c7570dc518063b086fe8bef1c7433945eb8e3a19722e5c7330c9516ee3a486448a1f1c5c28745b98e2a143a272c70d09c916de38584e48b6b1c2427245af8e0e1392172c6c305c9166e36082e48003188c00045978c6600022cac625000104be0a1812e8263050c098412b899604aa07ac61d01e9025e0a88096827b052409e41978c32065a04ac151012902660a88098827f052c09f40d7829e035a06cc14f01b1160630d860e8af3187c2e545778c3618322b7c61b0c15158630e86008a47083426f81ae8a370b9427287130d8913d635d82e489d70b9436386c489c70834270c1b109bf3a4c35743ad86860f641ab8e4e874f103c2318e4883d70eb427583a683cb079417581ea89bb13b427f83ab14760ebc02c44bb8b1a142a25cc325062d12ae2c98ac0894b0ef4272870d0e561ca40cb41cb8b1e142a02cc0590c3e186c0e544a1875e0dec51a449f8c56000212ac03d04a911360418070888337d4355441781fe048403941f5807e39520b3c7050ca1035620c8318807f144c28a80d5007d046646b80690ef9016630f861b023226bc02c41198b6e16f44b940d582ce141c2828118807f00fc288840909da13fc03283ab05fe0bbc0f081670a0a0bec06a844d075e110206ac2f505de0a1401f8511081213b427f806507560bfc0f0861f0c3603544968933126e16e401f8409082e05f434587490d2e07d4576838515f907d625082f505de0a2424f81f504fa0e1454344a195960e1456a449f88120bfc177806503c2188430d8931126e15740d88ad488af18a40004441847e1102226c48106a91106492861f0c3625042dc893c887b1c7439a44378e3a1d320b3c5130a2a059a0e5c1cb134d059e01f806509f613b417f82fb05de109411f851103d210240b34417956a0e1455e43af87720ebc57244098812073c0ec8ad48813128455843c786320eee6fa869687730e041c28ade875f0df457843338632159416f86cc85c3394c0be42df8e661c6a168c59315d10afe23182a19c260d1214ec4651c95092e234834484931814399871b0ad107fe0be81958c5e1a4201fc03f032a28b428a85130c36141c282861d1c1a179c242851105c107be0da81ae832b14540ca41cb92de16e44d241bd800206c434c8628836f10441c34195807e06dc28985050c36141c30e85e90bce116c288819505fe0bbc0f1862109fe13b417d82f5047e0a0c24283a3002e06f402c897105bd06561368abd032a2bd411a8e2f081e006c57241bd846a08dc53541b78c36141c282861d007e179c22d85e904da0bfc17d82ef03c228a47068195090a28dc51a81ff036e08fc51d82351c5e07440f785b712ed00fe288803f0a2a2b5456d8605049504ee2ec874b07b500fe14e8511037a0bfc17d82ef007e146c0f1823f0396006c17782fb047e28ec51486050275072e28d850509f613b451e82d1072a059c1aa8017090210a201fc515037a144414e82f505de0a1417f81e305420afc17d823f039613ec276860502ce00fc12441cb85de0bec11f82ff0a22078c17a8285053a06f419d81d10c0a28a4199805904f208dc0e58a6b068e04d609a80fe854328f416884fb09da0bec177823f02ce109424082a0857f28ec57e82fb05de08fc00b84fb09da10b415f432b88320e1a14ec51505390c8634f85d90d721d4214ec2ff05de14440f1832105ea0a240de833b05f608fc06a832b03960a7455e860500b208dc00b8a6a870f0c641c1c0010d961d2431243338a0a385a14ec2ef05f608fc28286210c3a08d471c829c83970bbc17d823f0c360ccc0e58abd0c0a01044c343338c3e186c49b89330b72248a0e5c2ef05f608fc310861103a2072c11a805912c6257430383af0b021ba41c3432b958a0b4472b432185ea0bbc14485110c360bfc51e8a3b03ce289428a827d14523994302893686031d243ea41bd837a28b428885150a260b82125c2ff05de0bec17a824b14b90b8617f82ef05f60bd452e8ad5159e13fc27d84ed15960e8c1bd801714de10b4122823b083225ba0dec1bd146a14542888af11572074417f82ef03c6144c16fc4fb09da0bec1778017085a09140b342d58c3a186c4a0893f0ba2173c73042d195fa074456241bd8a2a06f2165c6050ad10b1e20c823712dd059e30f861b02cd0afe5728a77083209e411b895e837b14440de861f0c3613fc27d84ed05fe0bec17781e3057e144c1d18017085a0914163816782ce0b2c2dc85b7124d0b2e30d861f02ce01642dd8944858f0bec1778017048a13b427d842d08b2186c17a82ef050a0b1c020860504f2261a163cabd14ee08d413c841912bd0b163a48718857f187c30d84ff09da2bf456281d10a260e8c576817f127a25042dc85b7056f39740be41bd85fe0bbc51e81ff1476079c30281bd03df186c0f789408543141c27d84ed07d603fc09a842c853b187402c89610b9e259201ec5d50ba600f212ac0410c3626ac2e889a88493186c01e89470ba624da10dc9110aba243a0ffc4ff09da06dc1d441fd9cd206ba020c5630ac201020faca9104fa2bf20f7c37b0a2628c20dece650a2a28a20ddc605013506de28284ff09da06dc28b83a4836f188430d82ff05de07f42b8851903c1) (q (ReplayFast.packedGroup 6 0x155201ec03d0cdd0c0e01e8470823f00f408f40d1807a0342178c03d0c9d0a3601e8502851700f4181422985160b9c146422784520bc411344fb8b7a15a217ac2f511e113b6071889c835719940d544dd8d8a0832255c935126e173c49744a186ca0b0a05fc6af1cce02fa22cc869016e1ea2204c86101721e821ddc48301f10ee642e88c101ca22fa190c3dd09110bfe034806704710bee192831485eb264407088ae85df09e4271413b8c0a04ea155c48106a507d634a807281130c9401fc37d1cfd00f601e81c9007e188430f861d05fe0bd417780890a5a0ce41dc85530aa206cc1b981c70556078c190837503ea2b2c4f08733141d07d617f82fb05ea0bbc0fa8a5d140e1ccc4ec43b9807a0bfc177853703c600640f343af8c8a37da190c03f0c42186c03c42d5831a1c1212ac5370a1508e6343834080eb0c840d8405983b205e2020c1cd0b6900f604480410c3e188401f852f0a5a016419c803d00ea285c4f78003157a063410dc23500fb06540bd4059807a01d403e8ae500822af402c8a3b0c3e188401f852f001e08e202cc3af0811010603a803d00fa187c310803f0a5e006427d84ed0306007421684dc807b188401f861f0a5a0c9403e84ff00ea13b41d1861d05fe0bd41dd8059007a0aac0e3855904360d5c020817f86f639fa020cacb154206d4507403d8c4200fc30f852d00fa016419c83bb0a5e063419284ff00ea13b41d1803d008205fc12a81d1062a277450582d18da6000c2cb42558c42187417f82fb05ea0bbc52e8a0713b2000c18a86c90d9a047434c86db006e0d041a28357009a116c2a881af0a720954562417f808201d4310803f0c3e14b4192852f031a0eec02c807d067200f427f84ed0746187417f82fb05ea0bbc49f893d03ea297416a8ac50a7208bc255404180ea188401f861f0a5a0c94297818d0776016403e8339007a13fc27683a30c3a11641dc893f127a14e411782d0807b188430e804106f62b2c55a89e1141e000c0bc86910d1a183c36f8699006e06b40d881b3009a154c1a18539007a05fa204c40903e90ee6565845905aa2bb202cc61f0c4200fc297852d00b20ce411cc6210c3a0bfc17d8239034d01661dd861f0c4200fc29784ff00ea13b403e83a30c3a0dcc2a88539003201645658a3115da0ee40eb82d480b313fc27683a309f60dec0c1801d085a01621ddc07d159e0eec0eb81d1146a006455c43bb80fa1d443aa81b3159e2b7c30f8621007e14b41928757157200642508315077606b23abc61f0c4200fc29782ff05f605c40fa81a7001e12823aac07d0ea22a94567862109fe01d427683a30c3a156410d81b506e6284210dc6210c36086a3a8cacf0c3e188401f852f031a187415581a3157227940e881790d221a3434c8dff0ab20dcc508874d800618ba10dc74d0436244a3a6c0410c42186c48d855f12391d2e29d874986d60d4203ac03f0c42186c03a47478a760d423a0c02103c91cfe227844706451cee2c7848307d10e0e1c183148e6b0c94298473380061c22398c5c50b811cae1bd83408e53074438e42d385a60902393c16b0e3f05b40d9820f0d851c7613b867882ef07440bb471b8352082a38cc631035d1c5e0e78e208e2b14f47264713880e1c4624186b28e1f08dc106466583661992075c49f0bee03aa386ca8d15160c0a26fc18d09bd1c2e11a820882ef08d40bb868d0d1e1a6470a81ad0c6e0822384c63103591c1e10b865289bf05b40b5820f0366082426f81ac8dd31064374426384c6036622980d88e0b083c0b64703887a1a3a37fcea90b8d1be620783168de3104c374c23b0cad08760d0821d02d9025e1e580968dcf104c36a43ad875a18ee34e86b10c751b961ab830e8d0f1a1c37046e3864a0c3236bc4190cad1b5611b86568d970dec06a46c7846e3802362ce15093d097e12f85788c670df431946c3835e12e626f820a848f12e41864243848e0ba412146338c660c52360c2771c891afe1ff830c811b130c04646bd86620c2a35dc45b080e1aca23cc2690af106960d2857888e311c423c85028d73295c18546b587fe0c3a359c58f07d51abe002849e8d4f0dec1a086d91bea37a2352c325060d1a8e74383d88d4314f4117469f87da1a4a34ac1670d391a4e09683d68d170ce418646878c6a06b2341c65719211a060eb81ac86270dec189467f800e18ba33ec23b02f919e611a84e28cef116c1a24675839e05f2339cdef035919be186830b088e12c4281466d889615e209ac26d026919ae0e687248cd30c941f6830c8ccf073c0d643ad8de61b7c23283ac8ccb06340b5466386fa38141a0465f86160c3c19283ed0cbb0c5c32cce4707ad195e06680050cab030c733849e8ca718bc35882088ca3165c37083408c9700142cb46478bb6142a1b8c371061d1916002862e8c870fcc10b831a8c8307240d6463f8106000c22b85cb00a518f613b85228c7709dc31cc20b035e18de10781b302dd18ce1a0862b864a0d5c185430186021652314c0ab014a189e1048e29018516fe30185be8c2b11941ed44e586fa0c620a1c117051e1392047c145011d02360a1808c83ef18540fb44a18ab612822e3c6170b8d04560a281148c13184c30445f58c2a17d2049c149012515fe30c857e8b0718642c140d3828e034a067c147019d17e630a85f88be718542f945978d72) (ReplayFast.packedGroup 6 0x13f417c8a89150212ac09383410db21b846fa8deb0c6a138c11c85450cce07445118a8f074216142888a850af237ca271c539036606d453e816b031a05e40e481d1151e161472681150bb6154a093c14b029a03ec5448a8114fe012409381b306ea14e417e82ed09c6078c2c285110ae2191c2a944e386ea05440a5807f0402288c1c08a8e824f052c0a680fb06ea049c02487d11526151434b8deb0a1a29f42718dfd02d5049e0a8814b0392073c093454582a2052c33381ad1446072403f44e38296053407d80490fa214e427e82f905e60bf417684e30a9e15342f685070b1e1c342bc82350a5e14b40c6832506622a14207809089c70dd429c84e28957052c0a680fb15122a04024853906ae1384255837509c70c2c1988a8506f62a3c2c285111c9a15442ed857089c306cc0da855514fa05ac294830a89570d5c5408a7f07eb14e4185832506622a1418a86cd0d3206b40e481d1151e023e2c28e4d022a176c2a840498296053407d8a81011e012427782ed0ade045629b858507e903d62868a7c8093023c0a5814d01f62a5427782f309ee0bb42bb80490ac203d40a5814d01f62a3c30281150956174c4a641158296053407d8a8f03ae0744511801914fd03d60a5814d01f62a4c54784fd05f215e430289bd0b2626fa078c39b0f8d023e0a5814d01f62a5413c80670092052c0a680fb15260724270820b042e290a033c4ef05da15ba024c0f50296053407d8a95029e164404780670a0e142413c88dd105e264c02482c9098e18144c68a8f077a03c42b987230392102c09780b709c5019e0a5814d01f62a5407a8591011e151413c8066820f0bf417681e10a32079a078c1f9022d019e0a588dd1326131c1648049131a07e41de806702621a14147858280cf052c46e82fd05da01940348067130a24bc2b681e68093053444b8049122e152c2a689911302129c151804b01e101260a68897029603ec083829f009215244c884a701e317e407881148a8b023c07a814b029a03ec2af855d0a16150c2a28107122d157e0a5814d01f609e454a455d8296053407d8993131a142c29d853715122a3c2af855d1cc1050e0fc83bd0285196629d8e4c85ff14dc72641258c0a170a047c14b029a03ec54a80f504f2049404781af0d32290c0048456811f09e40a5814d01f627fc04781c505fe29f22e8c53b07630dac1a942ff84f206bc34d8e150f4e290a047c9ff02a2052c0a6891910fa22fc03184c70592126c1ab836b1512382c17f83b1011d04960a5814d01f62a5413c812501e9124e1b989fe824b052c0a680fb0cb2041e0d98151029a018c4ff804d0092224a07ac14b029a03ec54a80f502a2052c0a680fb029e09e43b18769020e1de207ac2f30296053407d8a9502a21744249814f01ea09e43b18769024a1e0a2e8c14b029a03ec54a815105e6053c3b687650f0a1e4c2e887910ef603d4092878e8ef7053c0a88765029a1db40a580fb020e1dea32cc65906c62a2232cc14b029a03ec17c82f305fa0bb4231870d0b9f0ffc2c683e88927124c2e985cf0f11124e3c385d50f2d0b960d1816a8583103c09ec659063104a61c081d70471049e03f8a22824b02845214107813e290a067c125077a07e428d82e5020e042c0c98493027a048c067412583f204a4093812505ca064c24987e484bf052c46e814d05920b0404d896109fa13bc17687db04bd1fa62c885c68fcf052c0a688e101c6226a276c14b029a13b23dbc14b029a053c3d180e30f6d1f9609e8103019d1f8e45680e111dd1f8607084a711e11f0e0a5814d029e1f0c07087aa8fbf052c0a685d50ba20bd23afc14b029a173c276c4ed11c512be1b2874906a61d7c178830a86270dec186830f064a0d5c73e831284d712bc13547dd83ae15923edc56f0c1e1602201c40108060a323ecc381068a1f3c36c802b1cb201c23ebc2b503f6071a3eac5390bdd07d60fa81b08fa70d4c1df83548fa314e42c585fb0bd91f3e1c082a089b7136c2b747cd8a120faa3e5c365069d1f261fd830c8f8f14fc1aa47c18b7a132c1a947bf8a260cc429847bd82a2052c17e82ed00fe00640f147bb882638ba3dcc0cb003e10923dac14b029e1ef405d88e88f63104411986428f5f10441198e2e8f5b0c940c685328f5313f427b8405060d1e9e109820a8f4b05440a7818d005e01144e347a18b7616523cec1c502dd0c8625484c906411e6e297853108aa09942d185788f2b0df41c3442f84b205b2215c42f09d210aa2dbc3b7093a16da3c6c4db027d1e061b2830a8ec3070c0df828a85630ac407a475f872a0d423aec53f07360d423acc41107ad0f161e284cb07551d5e1b581c500bd1d560cc826502d91d4622a845106190b5e26b82d6896f0c3c1a9830b089e132c25483c10519047e264811e81b712dc06d4747896a036a130c16f04c205aa156c16b055a05b2399c19902d51b2623183da87530efc1d44039819a00e2359c47f0d65047e224811e8d2b0e041a2468783321454299466f8026274a327ca7f0206293a310c4111c91187e14280f68c3b134414642b388fe0d4a03ec23300f909ae159826a8c3715041a94085888e0212307c53d0a2208ba16bc2d70add16f61b187468aeb1f4447d80a110e9140e1b9830a89ff1614288820105b615c2100c5110b0a15d2030c06100ba080404c44718b0a))) (q (q (ReplayFast.packedGroup 6 0x50406081f103f2024c440810905ea15342fa88a3039a0edc25185b48183185c0a082b8813f052c0a6804901ea1f4404580670136225c43582bb005e0fd40a787ab04ae111430b8591028209c43ef82b9012705340a8876d112e01240f881f91102152c084408b81ea1f4402484ef02960534176808b012617540dd40938092022c072814b029e05340738799005e21bc12b84450c2e05443b380f50fa21644277814105da024c43283b7092e171c3a18745051e177c0cb84c110da026c2c285768127052c0a7814d0f3221bc12b84450b22171c0a6815102961d9c39e8743039a0a3c06088710a92065c436408b805e03d42c8804902a205343db87e7088a095c04587690126027c44985c70e7a1d0c0e6828f032e22642a484ed018312642f9409f8296053443184c302a21da43db8257088a185c0a083b7092e0b32049c14b029a022c43184c302a21da402487b7005e1f9c12b84450c2e03d42c8814108ba024c44983b70599024e024845d029605340458863098605443b487b7005e1f9c222861701ea16440a080930e7a1d140e685df077a22642a4854d09da03042fc409380921edc01787e704ae11143f480f4811701243db802f0fce095c222861702a2052c0a080e309361dc404584ed012611a4230809f11b2152425288de813f0edc02585b50c0e0d62049c14b02a21dc407a87d10b2201240a685c70e860a3c0cb88df0a92152c03188d90772013450c408b80921edc01787e704ae111407a859103ed00be07a87d10092052c0a6802f01261edc06980e300ce026c045875f013e236c0508a62813f052c2d488cb013e298a045c14b029a01243e8809301a6038c033809b0982184c0a8877109361edc2c881410b4a169c46d88cb087e0284127808a81a7012404987b70fa216440a8814b028205343b4886300ce130c04d8613021616942d38895110e125421f824f014e022e531846908ce296c1fb853b07621bf437b89f7038216d404580d28217052c0a688630592130c0a887690f6e053c276875f093217cc3a9875b1d3e0a3c304855b032e22642938525024e21da049c7d10b2201240a8814b029a053c07280e70ece1e64033809b0baa130415e809310e20a5c2fa87530eb63a7c14786090ab6065c43685270a4a049c42d40938296053c0a687990b4a169c433885f014e298a017c0f50fa2012427781510296053417680930f8600bc08486190ade026c15e825f0eda07e40cb810b0e5e1c940e68253052e0a440c988ae84bf186402487c30b2205440a5814101c20a543b981f9032e1cbc39284eb039a093c46885a705ea1f842fc42538b2205040a685f509d622bc12781938b4e222a085c27b009100be04980f50fa200ba084c14b029a22ac07088ec805f052c0a6804909de0bb42b7809b0f8605440a785850a4e14940228109022e00bc019878a8213052c0a6887b01c222f2049c0f50fa201240a5814d00ce026c04983a11319024e0a588dd029a012407a87d100ce026c263861304be05443c2814f105e225c0a081f9077a065c396872f03260424480852b12fe00c422180930216177a084c02f04a6024c08484ea874305443c2814f105e161429385251202049e022802f022f27cc30289ec81eb0bcc27b80f50ac2045c09382f50b260e841fac04907ea263a1d0c2f909fa15e217ac0490296053417a4127822e0bcc27b80f50ac2012427e82f90296053409380e501ce21c42c9857910dd049e08b82f309ee03d42b0804909fa0be427685930af21f9a08bc0f515fe0bcc27b8561009213bc0a5814d05da09ec093855b0b0a045c3af81bb8ade026a08bc151029a225c3c28991131a0a8c25385f903f20ef43358116824f2bfc02484ef02960534176857703762be207ac0f509de0bb429c858f09c103d6093853900920bcc17e8af701ea2aa427183a10a8a119457983b1038d0e8619883a08a8b2bdc02484fd09de052c0a68ae7084a103c454898b01c223aa271c12715ee0be427e85790a72012427185110b0a14b42aa833906620d8c4f88ae715e6001c20784650271138e0938af70a72012457c8eb315e6138c0108ae7053b0dec14e44e395f22afc3948ad681eb012409382f909fa15e417684e30a0e15142c2852f033203d22a2c2f909fa15e4271850709de0bcc176858100aa15140cc852f0a9608940b4454580920be417680f5847e2afc11a80f504ee2b5a093c2f909fa15e41798225024d138e29c84ef05da13862f78e4d0b01124e712865b0001049e024814b029a049c24980e501ce217c2cc886e8927052c0a683f50b322344070888a87eb052c0a687e2824f0124093898f0b322552093c14b029a1f9c2cc88cb01c6221a07ac049029605344b088d301c62232024c0490fa2052c0a680fb024e27fc549815107ea03d403143f58296053407d8127092503d60e280f487430be427e87d10af213bc17685130a5a16142a5858100a9049e0a5814d01f6049c02484f70742163c3e882ed05e60be417e870d09fa138c54983f5080a0c321fac4e10dda0fd41eb44e1864a1382271c413003a2992270cdf506620c5c54244ab881e197a1fac3f314850e8629c85ed0bde13bc17683a10a3216021d0c5390c8d023e29c808e824f049c0a5814d01f629fc024853906c60d34540837509c20fd2093c14b029a03ec53f80490fa2) (ReplayFast.packedGroup 6 0x19ae0d180448cc700bc17982ed050919861a181af0c8f116c136802e8bcb13bc0a5814d09ee122424385e501ed02e605c8ae3145e04a456340b985f2052c17982fd05da053c11c8ad314ba28ac536838103b2198c3fd80b9118d08e63238a39144e07441bd82388c8f0df40948239039e2aea229c283005d035e22980d68c8312c4202463d88a215e230ecc3d18820dec61d46198b0a144429846178a0a1542309c4b50809184620983d683f31d6433481f8855f0abc3a3460b8012165225cc2770972093a304c1d102f1181e2fd85390fa217a426684a9091117e613b869d0d62093c05ec15f041502de05b80bc8bef076c0cd818a89eb13d468a8d0f08c6343227ac7c508d2119c6b9446188c2369c68e84691b351186230846708c6346a230c4611a450a461ba85bc849b0a4412684f48beb08243558df500cd02c60668005016117ce2c285550aa20ad425985608be316341ff83e68377141c282835307d20fac25884470375177e2ef830c8bcf16a429945e38d8a082a08fc11f06c203441aa45df861e047c1f445db839e075c6d1444d881a11322eac2791c79042630c81088073001401c40e58a7603922e9c413027101ce039845b04da048407f45b788b603fa2d9c1cf077913b60b784ed02d504460e781108b57162c29c8cbc8b4f17ec2f340af8bd602ba2d2c199040d166e119863c8b2709dc73145838a2a15de2a0822e8ae70dd4069456d834605b22b4c5fb1d31157e11a86748abb161429645598a1a33d22a7c5fb0aa5152e1ba813c839b1b3c3698e151cbe1c2c0e68e4489ff37d46f5831509fe05e22a4c3550bc615c21afc54106bd097e2a0825e8a8b08ec33a43c38b6616b410785c504120f0c2e041ab881e06ac1eb86ed0dea37ac31281cd0e1514ae2e083250b8a14ca261c1d1026507361078205098506ae20781cd1c8904ce099820f04161aac3568deb0d3206ac0bc413382da05bc0c681b3026605e21e9c49f1c2a10dc10583d30bad149e11b87ba80b31a4402c42038bf6154204cc2030131149636286c089ff063439a44ed841e063470f44eb86ae065a271c2770949138611b84130635137629c822e89b7065471544c7846a38aa261ce3502d9130606680c2896f14a42ac44278c5e1a443588426894f122401741ff846607440ff419788ca1a8c0cb44a584661372251c1d70361126e1198492893309e426e449384f237c21dbc279076d12460e882790379050617684f705e60a1c0a0448f88c61f3a230c4651b41117629e81ca888736fc2c58dbc81df048c077849e887f1a640d9824e885f075c0de442782f60b5410443f783a206b4332817887a717c41e943f58a82072a1e9c20f0b650efe13b82331be10ef611981fe8773085c6b743b78c62398a1d8c217074308cc32942a5854a08921cfc21704110e3e091827703e90a4e1cf838f05190836149820c86d306cc320435f890a0d4a12bc62f04ad0d660eb870881df17dc07742f584ee379205dc0b101760f5a16fc2331c550b7613d8db6859b08dc09242c987e60f6215ec37d05410ae61be8e06828b09e40d840ad828a051c05642b38dc21caa10cc21909250a8e0fc8e470eb10a7e32d86a884b718bc13b825a85370fcc3ac4297842a084c65642959cb201ba149c0ef051f184435842718d62082a0e0c2170381097e242835484b71a740d742578d3a199a129c6030ad1093e13b81ae843f08cc0bd4201846e0f4a0fdc1d10e1107e6208831683ef103c18c41f18516198427e842680b705340a8805a839b38b41eb414386be050a0e0c277041506ee1aa87d30c3902f64a788c90172202205bc0bd119e02dc40940bd817a02ec3d941b988ca09dc71e419788ca0d0a0c9ce27018505a625484b106a5052613b86c51c31050e1b4828c8283122c017412784f6119c71e410d88221a4a085c12d07b104260a48142820b141c3cd40f5896e0d4204fc511013d024e1df809281cf096c21740e586c61f02071c3370f91034e29b8200810b132404240cf8a6e13fa064c5410565031e16e84da81830b743c6409f8b0a14ba04dc21f02d1024e1e0830a81171244273848e80cf106418b406383b238ac2b482df0d1901262568560808307ec0f0402f809205440a58141029a053c07a85910fa200bc04583f50c2e024c03188dd105e1e1403384450136131c020829f0536043408282a3122e25544c885ab0a9e26244c080c90b6d0106045814b00c623740a6804901ea1f44033809b059200bc1fa814f105e095c22281510f0a185c2c881410082245c0f882b88083022c03181410092052c46e81510f0a024c0a7882f005e0fd430b8257029a03d43e8806701360b2422280cf131a131c2c8854b0a9a0bd44c084a70bf20edc0204063812600bc04583f501ea164402487c3088a095c03181f705e9018e024808b028200bc1fa8093052a1f0c12b8151029603843b9814d01ea1f44033809b057a027c08486170a92152c47383b900c6012c0f88a190b3609f430581b8813f185c0fc83bd018d024e017808b07ea185c07a87d10b2201240a8814b028205340a788970eda1eac435844504ae019c04d84c701260a4c14b8291110222bc445854f0b56228c45386ff0b6d024e04f814b029a022c435804901ea1f44033809b098e225c15d802f07ea053c3d58257088a05443b686170b22)) (q (ReplayFast.packedGroup 6 0x164417c82f3044902963378a68814311fc1b1861a80d7032c51f821700d5027624080c480d702741f680cb090a29d451f80a100d627ea050c0cb00120004317865b0d6238941058a6504da00bc2418a7b04f229b2035c06b029a0544658802702dd027604e80cb090a29d451f814b029a053c10b80a50a7a02a405087b301c2202a054c14d110e032c53683bb04ee2992052c14d029e02a4052879e813b032c51f814d029e15d44448811013a17840a588cd029a2224065895301c3038407b8a648aeb032c10b8a3e8a7b09b4280c2170bc512160658a3f07e613dc2c884fd07a210140a7821710220534444809d042e0fcc09683d908b61784017406b8a1a299a034c23b00d601a40ec8a8e80d705440a5823b0d82048c034806b0edd00a6014817887c3032c37f43dd8196103c20c8a74867f032c20c8a64806f1e8401b432187da042a0cac19502f10b1e1b182c2850b002c0da8718847f2a1452c81031419012e37e804a847b05440a68cb080d305440a5806884431b941a141e98902121416341a7864a0c02095c2f305da11fc0d340cb8022007400b853d003e04ac55982350296053417982ed029e088435180cb03d219642c783e1005e03e414341e9945e2acc27781510296140417e82ed15c607a41d581d900d1088600f812b156608d44ef8a59000a194c1078213004e05bc54f40b981722ada0f9c2130ca507c60e7871c825707c419c853d05f2052c176814f025607cc1ee822083e714f417982ed034f00bc1dd8282825714f4190853d05e60bb409582830e760a12095c45b0a7a007c0f88017047a13bc17c814b09ee0bb40a7801d047e0c3c06583570256101c1f083bb0b7a1234013853905fe07cc2c0816b0bd20cfc2fd81a68747187c4e7432185e60bb401783e90b1e0a1211ec1f1064a272c50d800505f2052c176814f0b2e1b4c18b8407044308f406541f182960bcc176814f0bca198c1d180cb08a60c8418641a785fa0be40d382f3044205340a78ab714b62a8c4f181f1031e15d219fc37d09ca380c19f46a385f20bb411f467786c60c2a331c01d0a7a0be40a582ed029e08fc06580c507ba0c3230fc00313ed17961dd853c8bc309b42f1459b800e1b122b5c297153914f627e84ef0296053c3dc83a385f20bb411ec01d047d050611e8140868b116c08542c78282052c0a682f305da187a11ec22f0a82129a0a0c4ef028107f60c68044807f001400489c6804f00fc00c802683e3296c10b8af28397146412a4107943e07c44e54027820e009a08cc58f1cf1041e00e803e804f00fc01082ed05f2090438681b309fa13bc28082fd074a10b41a281c903ce041c29e81cb03fa009c50f8a7314da29d41be81ad081e0f1a013c6a3007e004c0a8814b029e08dc20c82c7047a20743be81190b2a009c4e541fd89fa13bc21682ed05f209040a8814b145e2b1c56e8a7115c208dc209811903f90d1617682f904821a8c01f82fb833214540c5423d9bea0ed42e085c5062e0c9434341fd8a4606b4136869d005e1b7c33b41f18cae286a05cc37d144d012e0e78ad28083199c6f68674807f010400b81b3007e2abc534804b14fe09dc127869b1c2a1c3a025ca69155e052c0a682370a4609b407b403f8e5a00fc538804b150a2b1c0d9859a80971cb401f8a71158e06cc17c814d05e60bf4176814f047a0eec11981f115c2148c209826d103a223c017845b009604e201fc041017200fc0a5814d0746198c07b82fb0296053407b826d08b606cc0a881fd035e0d5c34e86df068a14dc1ba807f0bc215442b585e48bc30bcc17685e10509198e1d1803f09de13dc33184890d5314f42c78e4c8747052c0a682f305da00bc07c828285f729b41dd826d08b61ebc56840b980821cb40a8814b15ba005c05c81c900fe0dd400789e314e6296c11cc64b0da6035205cc041159a37fc34e8a5b0c8a003c4f1404b813a2962020c72d09de14041d282ed0082034c01fc72d0d4606cc27782f902a20534179850105fa0bb41d181e30f7a071405c8acd15a629745158a090d5207644428777009600fa05cc6a3038a13bc280872d07461ef417e82ed03c606cc0a8814d047202e417d8ae3157628e450a837d039e1cba17dc0b905fa0bb40f18151029a1aa417d8a2713ea0744397c88500961dda17dc2fd05da078c0a8814d029e1bf40d688850ff61ddc34b804b1bea37ac5028a0d02f20bec3d2423989de14041d1872f15dd02e611c8a2f02522b8a01fc2fd05da078c277850107460be40a882f3029e2b345698a5d158e28ac35480b903b200fc00887fb0eee00c44ed472f829a053c56e8ab714660e140ec8257110a1fec04e8a5a80d324943ba80691185121e27782f309ee0bb41428487005d129e27782f309ee0bb4253472d8a261cb42f2c3bb0e5a13bc0a5814d09ee03e424385e50fe90eee0a5814d05e60bb41dd861e8e5b0bb427782f309ee0a0c017848d09121c962c787f48e4728ac5138a23077e287a386c4ef0296053417984f705da0a1401780f709191bfe11a8a688dfb0be417982fd05da1bf2351c151029a0bcc17e81c70d46017237ec1d703b22972360c12302961ed446a46ad8672140a354c37b070228ba331c4ef09ee123433146a385fa0bcc1b981c68cc318bc370869d0cc1129e14184a68d0b104409c40ef941227ec4ff827701dd) (ReplayFast.packedGroup 6 0x10a61e4803c88130fb40214403881e0f5a1f0c4630ba90ae622d82b887ab09e436143618e66066438f42e7879615520cfc19f02d5090612082e704490a5636886df0c65054604182950b29051e0a38150864711542bc431f87da13aa154c541020e0c1423d8352853f082414f80b0807305bc0b5820f031a02c43348038847b191411e40d581aa110438740db81fe03e415480da825712040958323060a0c7c1f2432386ba0d8418683fb0196107c1c88322869717443a584cb06d619dc049830f089e18b4065434986c61d7209fc0f9027e03f21a3c7131af10cfe2658475071a032a18ec47f07d1077e2a081de85b70b6c2b743038426085c68942fd87fa0c3a17cc5510fae1552179c18f05e308d411f42ed846a194a175c44901950b3e37983d484a309442e34131857604c209fc2cf027d0ac661f85db1b110a9e26c83a88527385471d843704160f642ce85d680f3161403c42918b7a031406c8676851b0fec065428b8a7e0a261b280e885070dec0e88e6084fb08ec20c80c284030804387425d8782032a123cce3081e339a122c27b0bc508fe1098e1e8457112c2ae421986e60c3a0fec18f000e06520fac1b500161c220f4cd13042e31da0f1cd65042e32220efc47306a5071e2c2855083770a9c14182eb038d061669f8d4508c635320a8c4390b69045e26584a907f6045c06580d90309053e720874907da152a0a6c14d16d2085c597414d842a084c59e414b866a0c2a013c58d07fe009a0a1c1cf03e9009e01383e681130c3c18683570111050672e8178804f009c2ef412b804e06ea08fc027023d045e0138292821f009c0a14107804e100a081c027095d03d6013876081d3009c07a403d804e00f206ec0270605034601380d081b3009c17840cb804e0a3205cc027051502de196835d061502961b185bd063a0c2a042c3950b7901fe33e8e8907ad01ee12e80d880d705ac0b6830b061a153429a84510b5209942bc4069856212da01fc37d0705009e013803f04da050201fc03f050e01aa02dc4070097144c736402789de0bcc27b82ed004e012c0f4404d88c604e2025c03f08ae1a64025802709de13dc1b180c50d6a122a025c04b004e016c575804d05e613dc2b0853b06c6155c0d9807b158d016e035803f00b501360258a85067e00fc0264027804e01ac01f805b0096009c095806b15c2104c570803f023604e202dc419009b0a441c3402f8832091a013c05b009600fc03581510296129c2c78027150a2a2420c83870b2a0dd41be837b1bea288c547804d03be01fa013c04b0196129c01f806b004e16546fa862f0d620be427e802f07fe15e4277842d05da01a403383250d0e090417c82f3045601ac0a5814f016e1b1c2b54069807e129c01385951bea18bc348858f00d201ac5048a050a8a01344fa4069804e032c253803f00d616546fa845708d618bc348858f02a2053c20c806701aa013419280b901d208ec10f84e503fa041a026c06b02a2052c17e82ed01aa0dd403f871503c5009e17c84fd005e129c1ff857901960fb4025806b02960534176814f141a08fc5738027158e01340348245156608ec20440698096296401f873304322a7a026c04b09fa032c277842d00d60be40a8814b029a0bb40a7887f08b21dac02681b5111e228454f8245060a1a1a017c069005e0bcc176828280d313f406584ef009610b427b810e80970bcc176845309de13dc034804b091a12242c780dc8097144c02584ef019613f423f8429010a162c19887a9068e0c8a042c0690a15012e00d806905da13bc17e856f0096145c1c9857b00420782025c45b09de0bb42b7801b029a054465880cb05f2090400a803f00d60bf40f38021020609f4025823b0eea24ac0528083022d01a617680cb05f209040a8801500d605341448cb100360d2c2a0853f06921d041878021010a040c034827c851313bc27b8539091909f617682f3051201ac17c814d05fa053c5028a5113ae193c13e80cd0f450f761b1853b0aa10e8e23183428207032c3918a38807f05340a8803f1962016a01fc03f020600240058a48820700fc500800d13ed00fe081803f0745040e0a8814f067219aa075c1b50c7d03a60358a5b1466040c09180e90c8e03aa1ddc45b0c4103ae09180ea84fb2abc53f827d15850a1e317823d8d621c3a0a0c14b029a03da077c44d08ad02a60068138814b032c07789f480d7032c0358a79015202941ab80270ad21ad424340a9819602941ab806b14f21ad4065806b14f208f44fd83bb14ea127c71d80a9014a0d5c282814107da0f6422d835282831b9405240e187b20c541f686a4815302a40a040a5819603844fd8287014a06d453642878196299c05281b30e66032c53483e109d902960658287143e03844fd83bb01490a1e00c80cb003629c407089fb050e0eee0658009147d0a1e3178691019629a40a8814b07760dd403f81c9050d0eee065806b14f20e0c1c383250d7e0f72143c3e102f9038606580e1047a29ca070c0e10676016e013805a81c3032c07089fb14da28fc0048287143e0eec32586608777032c00789d2850f032c4fd8a3f00120384052ca6d04ae18fc05240e1819627ec1438a6d0676009c0358a79036a299c29c85fb01c2154a143c33b0e1907a62468287005d0386117851f004e05aa054c14b029a07a407c406b80d6))))) (q (q (q (ReplayFast.packedGroup 6 0x30c0e681990b4e34c4048840f018607340098b5500d6081c1928bcd05a20c5a058c6eb0cb602c206ac4110a8d030e686829f0b4e34c40e6801316aa343400385150122103c26e8d410a8e2f340928d3d0b0a030c0d3819b0aa602e400e80cf19920dd406a82791a4d154e29b81cd0bfe15442a98357036618fc00c8c22834f069c30c4125839a34342b181248a8f0dcc32f41258122103c2a38091063608241f686ab096e0ed40928d408b4f00840e64427836607b20e6c42708e607322a3c21318f91306109831a884f34340e680910d1600541f68d3108061bd42cb800d18f907362608426835707340d544c196aa130469f85471a6231f42b880908a8f346c0488043003e0fb400d8cc900fe308c0e78d268983346c04884c1031a11ac34886d10de606ac6988043003e0fb43088cc88983346c048816d041e1c2c3558df5035634c419880430a26179a0d5c1ab0cd21be2213cd1b16aa170c68642598d2619a418041a1846a109a048c1a108e6068412c8d3116aa024468d801d199208dc20c8c7d098239c40cc86ab1d7a05b2048c23516aa024469d85f11a7e31f41e1c0050e0d099611b85f481230f0c2e285a7012209646988199003a05b4664820f04ca1a1c19285f48787343414f82591a62024428a85a7080e34ec2c6850b07fe31f410983c304121aac6fa85470d4a0c5a2d3c0910ac708dc00e8cc8834334342e2829e812309646988d1b080e171469f82350122144469e8c7d073e1aac6fa8deb076a158a048c2591a62171469f82350a1a343420385e902da05bc0c681a10366349c048866d0b4e0c942968d3c8bd3096469885c51a7e08d420382650bca1aac1cf8c7c8bcb37d46f583170f5a05ea2e1c2f318f9158e2e183190ac605f22e2c0271a750a7e2868d3e84b334ec021801507da0ffc5aa8c7d1a7e008400f821704b20a7c66445bf8a5a01e42e285be87770dd41dd417f87fe1ad41868357064a05fa2f0c00d0bbf084c2edc2790bc5175e10985e285d7132417545ad8b0a0eaa2aec2330ab916a60b0816307a9157672e817a8a13084c63c44e9981e33b41be8cee896333bc1e58cfc884714642d443cd995200346b04293852639ba1cbc043072b0d5c1f683431d0e03ca1c8ce1d073d0e363e682aa869b14fc1a6838b072d0e261e68676869f09ec10540498a760f7406280490aa90ad61c6855c80930ad402442fd85fa07640eb8d8685fb30f40e88c48816f0bf405b432f89020aac1a7842307110cb627384e908090bf61fd832f060d02de19680b7072a0e4417e432d86ba1424187830b065a106c1f5428d89620a3220dc3fb06cd0b7620d82dd1a49106e20d84ad84f234e2152c3ff0b1a0f8a130c16f04c20a9220dc27b04ee36da135c44704d50d7620f841b06ba12b4196830a895b107c20d835d08820c3a1cac0b706ce0d32068c0d10f010e261ca8388894f12b42d6437187fa0dc2132c2650cd909761ae83fd094e097418545d586621afa2e4c6b5023e1afa2e3c513045d16c6289872485fb0bf406545a98b1a09521b7c3ff096d038e1b782fc81bb038c06e814b86da052a06ec58f0196037421083ea88ef0f6c71384c088df00240058003165d0d9e23b846e86bb0d9c1ae411184f20442266c23b099a19f2297cc8700162eb2266c7030b850e4e0cf80b885b70e4c06980790b0a133416d819d0a5d13361c984cd0f8d169e0e88def1c6516761b1848b018a0c3c316844d080915ee1868641061515e636686ef03f115d60b5816d0366083c1ea44e5881e13921e3c385078e128a2b8c005098b103c1f9869288e30df41d343cb846a09e438b42b98be2173c20382b8812f116c708405780ae025a097c4c5025d02561e580948533034c0f6837514ad07b629b8470832b073c0ca415d83da0a640ae867a8ad70e040eb8e608ac3103c32e416982d2113c2aec3990195152e70a839e872f0e5c0654549882618521c7c1d7071d1516004849e8177165c24f86530dea17ac05d453d8d5e17ac058446f88de032a275c607096d096611b84ea8483096412041518006054229ac5370be50676283819c8a5f1504740422b8a2208aa18ec58f063914b6288855c8a3f14542fb419d8a7e1522034c50306e60714103879d0a523a5403440c38a2a06742e4852e80d305ac1878069061500ce6fa83171bd639c4061803302f513c613b81bc89a313442698570879f085c27842e7879e0b9a27ec50d1b6913de2868d9e89e3084c6c044ef8736097a123c247082610646c944eb846a330a205cd25081e34a2126c40b04990ee61dc8213042a32d21dcc3b91915136631785f8899711f406544b78bf614e42c585ad0a16148418644b58bda13342f4448d899210b4278848c895f11943e744a78a8211fc1a6448b86c619c433b426385861a2c19c82e50ada068c02b804584c60112244c1b305c900ee103803b0ead121e22d87ce890b0dec1c1426784ce32ba239c1a3067201aa1c4c48105560d3c284839107120fa41f5813f088e12d4065446b846a05ea22cc513066214b422880428893337410b8c6a8457112411544558a820d321aec35d01950f062868b82855315043a487811c820f0415444538b1614e42d340798a2201e2226c0e5020e0e342de4441883e09ae1fe80ca80bb0174135805e887314242d8407f882601fa21bc00d1665) (q (ReplayFast.packedGroup 6 0x2dea0b4c54102d20a0e2a080d882ab095c0aa819481b31e041b2874901b20d4a0b4c7811c821d240498168825f04bc28980a1025e14446e587291b6109c62e482a4839b31540f88db2823f0c3408f83e282fb14346e8412f8a8205f411783f5039a04ba12ac23509b5073600d8541045e040c0e6850d18c107360e681e98d22131a02cc18f0cfe01620e6c62f0cfe002c00a8b1682fb150411783f502fa0b6c2868de082fb1504117812f8a1a3732054c00d0bad01d620784b707da04f2018c0310a26144428a809100ea04bc18980a91a3e346468e82d71a4502a6288851302fa07a40e68d4b1a86118c20780a904e1073612a840f039a351a0f4cd2b1a520b5c697417d8a26349428881e8825f01d404880310a22144c28a8505025e05f468c8d1d059e103c2868d2104a71a7c25b417d812200c428285150a22144c03a812f02fa0b441298d43081e14346a484b707da3204006869284a70744048837b0a0e143412a840f1a8a13ac13682830362116c34b8453058a094a168cd2b1a52102c6f486cf1c76143469684b707da100a0bec0910062141428a85110a2601d40978d250a260b4428985111a6a074428384eb18f609b400681bc825f341c6848d0f1a163444207837b03a21a9c6f4833306ae1b342be85550d3206cc7194075812200c428a85110a2605f4181812f05d601d2097c09100621454288851302fa0c0c18b812f1a96320411a800d093104be04885110a260c241bd81d10a1a04bc35f8325046a0b8218bc091006205f428a85110a260c0c63c8235047e063c18b82eb8a0e0ffc35f85cf0be20cd429084a705d50c266928d3503a212b433c43039a0e342468a8d0b1a22073611a81cc82fb1454288817d060614341b78d2086071454288817d0a1a0dbc22c831682fb341c6848d1118ee07441b7823506060c240be43139a2a343c68582d71a2109d62c4861684e3321423c8c7a8453103c3ca412d8c8a09c2045c37b027a0fb418940318a8609d40488031025a0f44045848d09ea14c421582290026124c207850904f2118c4c54509999e321436a8b5a89eb0f4468a827909ea149c660448d9a1234bc6628413046e1b2437a86250a120822096c53104ea150c096850b0062004c2b7848d0a1a333411b85328927124c2cd8b528adf351c6658b57046e001c24c448d8b1a0ffc246450b8062345413c8cc100262d3c11e8c76825b150c6848d29198a04b4692850d1a5a1afc192850b18f104b668485d50259150e00e80308a6734dc5ac8ccd0dae320a13ac031012209d429884dd0a66004c2868d3716b2103c00387950032309a299cd0b09ba344c63b80130ae22d3a298c021006109d639282751a1d142e1098264899b07b41b4808e89830e1c35d82a08927331c16e870e891b0fa424683e6890b0dd4230c3250b7d0e9e11b865286ef08dc24c42cf8016001c5e386ad16a10ace0c7800700f90a7e00683a084ab07441bd80c702b605020f4cd3518f60034063412f9a9a320c6a48d2d001a1242096c50d1a59031e2ca81fb1bd605543044095825a03ca03cc597056500c6018809100f22d4400a83390d1634641f680c71a3a103c04a8d2308c20e9c16b82cf06ea347c39b85be818f00c403c8b510672341c35f807480f300c4683809100f2347404a8d2308c2001c0638d19081e04e2063c12d0d92104c00f8cc2812b341c28684dd1a4101e60188d07000e01e468c80910a1a34842c686bf04aa0c942428d1e80f300c468385d500eb1434690404d86420c1a018c1e9053e04bc03a83d101160244018809500f2031c2078547009a0616005800d175101e60c6818502b201e419c868b058614cc29885a10a86142a03cc0791c5a1c2a0c2c18f000e031c06bc40f0099031e1788c7a812b34e411a840f09262d6c34583ed09823212018c015018e00c459682130e161ac437986c90826007c5a0403188c60cc42818331002a010c00f86bd01ae006c11a8243012a1dfc40f803112d1031e2498b5a80f32d4c20786c880eb0f4404580910a1a35340c2857f1a6e0e9c20782d706ea0ddc6a48079019e14dc06985850c06031c2b781c909a2133403a8d2c8aff00545ac80070ba6007c66643958d160e541614563881e096223cc2d7190104be14f81e9025e11e418bc50d16b21ab411a8bcf00160c5c641412f825e08d40f98c7e825f16341ff868b025e2cb42a9c23503e700340f9412f831e124c17f823508d608fc3468c7919021a640974493831e0bc464244798a1a11660c782f119050b462868d36853f07a41688d15012234242318279053e38fc68544318f7e38dc22c847885af0dec1d342d1812207a411a8d0f1a2a0b44684823505ae2f1463b8009062f0c0c32942d79a2a140c1b98331061e342c29a81cd1a210b462c682551a22124c68441e983d20b4426e82d7062d069630c81a50a59109e2078546862f143469b840f0a8e2f3c005825885af00542868b590437063c003821a85a31c9413ac4dd0a1a35120d3c3b5034d07a63928d0f046a137468981e91a16103c3218c7683d308d400a8331169e140c5e2800303d2194a0a2c1590ca504be0e8814480eb01d44da88eb04ea15fc218812e853f0f2c00d8c1c839b07440e6424983660a620e6c17d06f6092434641a78e6217920cdc357084d04960c686188187045416b80d28123) (ReplayFast.packedGroup 6 0x5e60078b3482cb0c7c26c41578da21b7c0ab41598466056a0abc37b0e5618ac18a4141801a001c59b40f982ae0594388873b088e0fb42038483035a01340bc85b1001e173c354801702f605640a0800d0426000432d80b3020203e42164141857a063c003814100fa31ca15ecb2b167608cc09b415987720af400681590a7a15620acc15916910af659a8c71000e0e820a0c1d106f605020bdc17b05d6063c11f8233057905ee2868cba82f3055c0b28711080e120c0d6804d08b2003c2e786a906660f040c7801702c608cc2ae823f06f632aa0b1c50d19e1056e0ad81631c3d05960d6800f02ca05e40bd8007031e01f428681fd03a2005c680860f19fd05ee2a98b3882f305941e6814482cb06b400782f102f205940a2800b001a109c583417985e605960c780070c5e1a24348869d0d6205e40bd816502be08140d742f3835a003c00d82f3166a084c1d0801716910bce006801b16690bc60d6800f009a116428682f30736063c21082f119591086307801705e231bc655841106f615721cdcb830736162c1f6842106f60b02179cca705e62df222cc1ad001e006c229cca505e62dea226c41104b105ce317869d0d22063c0da8173089a06ba0b2c71b02c9023e1ab808e826f0dec0e882b681f311f409b80f8889b08140bd4173836a18bc329868903ea05cc0b244378a1a2cf20abc145000e00340ab804d006206b422686a9086e114c00b800f077e2caa226c007001e2dfc00b850d16962e441df860f171d0cce286836f1b79055e0268031035a051422683330036001c15280171692055c2a4444d828a01340d68007001a1132229c00f167511360078b3683db034c1b481ec886f003c59944218e2a2e020d6c145084206b421b40618a060dcc030443788420514006800b172d10860a28317001a002c5d786ad083b001c21b4061866a0182205c62f0d22157a1fac325007d0fae09085b6873712dc5c141ad800e00341cd41878a7215a42a783570afa061a0cdc37d0b0a14440e784ff0d2e1b640d6819b06810f8e2be87dc877b1434627439b8d5a2c721ccc37b00f20dae315838282b301f40ac82ec86ab165c1a9c6e10da618ca1a8c381068105162ca8deb046a05142354333881e055c30a431f82c2058c25c431782c2056c6fc42eb8a1a2e3215ec50d19f50a96161831f0d15055e37a86250dda37ac23581570e1509c635e831f008507ee2cb86d3070a07da0f8c4650579047e2868c5a8193143462b405d8a261372026c0a1009901661c28386809b013408f805d066e1e02026c059009a2f640fd8b650006047c06481f11a1e13bc6bd81d1002e0ef466c41fb801e047a0f8c04d00b22f640648c8f0012149208fc059009a047c0c2c3131a1d047e0268059186207c4064c0591ac2013602685410192167402640c988fe163c06483550fa60e64146811e809b0a0c189804d030a09c40fd8b9884e301340c281fb054906761b180b6830b013402c8d2917920614005847f0a8233141388233052e194a0c2c58f08fe0fac1f4841d033901661a58313030a0bac5e28059001231da02cc5970da61bd402c818505d60ccc18b801b1a1613bc6b6801703a2335408783bc862f0c4c0c282eb183a342c5e2831705b60954688433386260bac0c28d08862f000c00a8b4e830b06141e8859c830b0c4c0c242f98466104415b4185830a0bac5cc8bc9054b073c0fe82c7161507ee00581b5054a18bc34e8e33184a183c2868c26830b09741758313066606140fd8bbb173216cc5e441fb862e0b6c17c81b5054a07ec6124333803e0c5a17cc3170a1a0be218bcbcb1842002c317869d1a4a06d4333431386c60d7a186c23b09b50be62a085c71a590bae1e8859d0a820be418683650e920bac1a9430d861a01341898b9b00123002189c1f1061a01340ef430d8ac60be6141804d05f2043c00a82b485f3013417c804d0c5e1a4434e82f5098e30aa17cc3090c5e1a742c982f8861330b416d8c3285f3357416d8d6285a3095461542b588de2c340028baa83bf2f4c0048c88821f2f540048c8a80bb150402e835106aa11ec087405d87320ad408781de809b01342a080df06ca1d241a9805d00ee0a0c02640e186c603142de845b06ea0382026c2d1009a0c2417c800d0a490c262a08bef08fe09c42868bf0809b0134181c0c50b7a0bae22d83751c950b4617582d100160c0c10982ec8607028465442f981422ed2175c00b0a490b46026825d8016158a0e6c54105a10676210825c8207003458340c78dea1b4c02cc6f90cd2100a026c04d00b215040814059809a0164003800d001600545834059809a067400d805905b6150411780c7039a052463241cd8a8208bc0e7850d03ea2ffa02cc04d033a006c16d81cd0aee14345c18c4f00b237120e6c01500990676289804c825f002c152404d809a001c006800b1762128459a404d809a04bc2a0822f0fea17441b585dd0aa216142868db50e523742026c04d0a8204bc11787f5039a05f42c2839b033907362a081cd05a30d8c0b4c58505f2023a097c169025e002c00382c7162504be0268169025d0a960da8256825f14445fb85111b6606d409785bd06c6077c15a850d066e37442268306825f14446d9825718a90136152812f0b7a0d8c06281df08b60ad419b804c859f14345c442a5818e311c1b180590586))) (q (ReplayFast.packedGroup 6 0xc9436f86b883d3091411d8d55010235cc00b8c31052a07a2122c245075504ee09d8b6a878f104404543af875e323211dc23b1ac20eae04082931abd08ee0098081048a08ec5b2436b83ae020c0388367881a396436686d90c6508ee6b9837b04760cbe1b5865085af0a5434e84a2848b0914149c40f0115094e2318292848b0204122840f0a8e2f5c1298c8c8557162c73c42459af209e420780b705ae0f1c66b8017185d04ee0028c948103046c04083031af50206040811b8142025e1ae8363018a01241c4836708360cdc1834081865e0d2c1b1808106be0c0c5ec8d0f018a09dc04b8c8e81030d2c040811b1afe2f64062801304f2181422d8b650bb21d343a7411b869604ec08d8bda82770204009824516d6046e13c840f023604ea122c0030ac50206122808106c60d742558d7a810309141558c870a760d7404042ab848a01341d5836306ba12ac6bf4245848a0aac6ab8d81192201346c18279042e082c3588363058619145b342ab848a0aac6ac8c8702560d8c1618b5d000a176c6ad835f1a0e1b140e042ab848a074402683ab192a16f4024834b06ea15f41558bda875709141b182c303a209e41a5810303790aae2b282c50c1509166a7824506ba0cba122cd65009a359c1888c89042e09146b087b119a616f407280490712005c1d5424586c60b0c5af80050a760aac1228d08851312042e740819aaa0a245e8840f01010fae34c857886bb0d8c35a4253881e096400482531aed0cbe1818d6084b3002426240818012096202fc08100bd0c6e003804a859b0514166430d81e6118c110c3ed04410b36166800705e70854025c04307da1af41ab85970d261b84203834106ea012a171c1b50d850b3600a8021003e2d141978b30811f06d40fa863f0392023a10dc1d703e9056611d8b64828b05640a24215805608546b0801516ca00846aa801f19b20b3400286450d62086a166c02b042a323a10dc02b046607fc75c839f1af635fc3078d7c842b0b340108015057a0b8c10d802b042a2c5c175c279036a08d429142e380562f8c0da850d1b4a144c26e8da7193a09e410986c2859b00ac0108d89002a086c5bf42bd8662140a039c6950702075c03984a2851b05441f582a084770014647421596e603e45c9412d842604b20bbc1d102ed080610084c682ef08d426f817684033a141a8419d84f206720ecc23505c5029e11a841302f6029a091c23302450676119831a82e308dc11a8ce68057006c015412b842a084c179412389da06cc33940b78c0a0802015c19d025600ac00f8c13046e04ac01580b70042175461e812309d904ae095801f005616c4258802119c904ae15e85b10256076202dc37500b504ae015823b02561a3c21e8e15016e01041048dbf1b760b3420385f102e10766015802700420cc42818be11936367c2a282370a9505c665382171b7904ae71586751b7502de0ce80b7005630bc2ea811e816f067409580b70056005400f8b6319ae323411d8005019a17540b8828d080e19520b8c02b025600545b18c8d000a007c66b80b70476136c6ba412b833a0af401580150282007c05b80f902e20bac013804b062a0dd42be830d0b2e111c302872103b2159a05bc45908d204ac1ae80b7003e0d9401086b31ab6341c6688bd1086211ae0048c8688d3116401580211aa511660ce802b0baa008427b4447997233e4197c00d065d0c366ee8cfd061a3682220c3771abd10c613d82868853084c122442184ee10ba20fc21319350fde13c842e873b30f407c8c2e85bf0e74002800916310a9e16f82a6805716c4015439d976e000c59d42b5975a000c5984103856a11bc003810285e7085c6ac4215990e08546504133839e04ca020c23505e6010218dc52305e706cc276402b803e0054179802b063601a41ce8b05000a2e5a1cec00900062c72179c01500560c6c106c20d1642003458e420d800e0014600406380c6001c0058b0480c72c840018b9a8057005403180690055018e031802b06360084106816685bf00140048b08854f2cac0018ba6841b009c091839c82cf2d140018bbc80c7018c015823309da1754091c6bd0a9a0c52031c0150056018c034831b0042045e5bc800317d1018e015806900420c6c11b812300c62d440018bc680c7009c19d82f300860bac18a86bd0096153408b82a704c203fa015c31b0056018c0ac801502b72d0c0028c6a82b308d40ad406380c600846684063800e003400a8b2a80570c6c15e820d02b2018c6c1838103b20b7c34881670dbe01c41a8802b06ae044c5b54063802a08cc0888c89000a2d9c1c0860500c50836106831b00420f3600a83c996ba0014643420d8636001c0108015004e08321e0cbdb00062daa106c50d16ed048e091827b08d208321cec23509d90e6e348869d07ed0b5603e82d507410e362c2831484af0bb416a846a832b095c332819485e70c54021828d0b0e0bca146c3150b0e0a32199c6b10d3a09e431c432f84260e9a18dc3310616010c0138357062a19441e4837505e6012a024c36300910c56289843085e70fec22042f189020e32095c12b065d03e60a980f885d7144c0138431083e0cc421486bc857b161428985d508610a3602586bd073a0a3402141ad88b60a820a1c12306fa050a0c9c41302f718a418d83d70146064a053c41304660e8432a80a70d25) (q (ReplayFast.packedGroup 6 0x526108802102920a0c0098b61039a0c4c68541cd97aa000c21081cd1ad905262c18148806f020c01b4149842200840a4854101b207320bec67f0d390526009854101b20b3c0a4817d04360c4c5e54149800e10840a48dd0818304d40604211842200846ae429988ae10343e7838108b6105a07fc0ff16c5084614c8211002a08541688ca706362cca168c215001a143402582458b9a14e4122429980420a62165c58301910ade0e480ee8533160c27e428f8a1a009c6da4287805235b212fc0290a32117212ac1351ae9093e006800716710916221864c820f14e42c584b70bf612d4083423b8dbe0a6211cc9e713d216ba108c2ab09f9065e23284b707da065c1ec83570dde10fc2b44205826a35ea100c1351b0507be005800d176107ae13c81ee83d314346ea41e5805200ca05fc0cd017d03b60d8828f01d90756066881c83a3104423b41b184260d3a019c0331ad9019e20c852b00cd06062008306826b156c0194081821e165a02dc4630542016c09c405f83020b2a019c033005600a40e88c2d026a020402f8d51009a06c46b441d1801e04d20d6c3b9021e0bb209ac029006600ac0408189026a30b408c82551aa104d6019802b005202046ae802b031204646a881d109e207fc68581bd19aa120c09a405f80660464040403380660054014805f1ad200cc0d68c2d002635440d8c2c306ae08020d6c00f0065017e0198029010201340098d50806700cc02f8331042a012c281810282bb133c187403382ba017c04080290662008401981ad009a357c0db82fd09e200c20d6cd4f079230a42108d06806700cc6178d53036e0952019c04d04be1e046a78c2916ba0dd40198bd082bb006c02fc08102ba00a45b08c2d0312017c68584211ab9017e6ae85970c5e1654370869d1cb21a040d98d5d03ae0c4c6b4838106a203bc038835700be2f520aec0291ad62d840ae8c8a810300a404081ad005630b46b88d5d04f2128c34d8e150416009c1dc41ad801e00a4040802b1ae206246ae81b1005635745b08c8b1ae209e400b823d19a90206014808103aa06b409d8189042a118c00f815b03be09e429341df991200145af41d5802a35c46b58d5d08c609e4008852719a906b60d682f3010106b604080291ae235740d680291ad635c413c84630ad600646164081805202040db81df002a07520efc10306ca1af40c441d58942043a0dbcd69191a00540028b628313322c0028b608103062401481b703aa02041688d4e82870d9435e4081810230dc6ad84db003e050a0eacd711aba35441db8c2c836f00a40108d711aba06c61fb8c2c831300a400c81891ad2357c6bc8d53002a09e40e883af16c506260148189010a06b66ae84911aa1062600d8d7082bb1b9c0a6c01719a903060608b668287356c1198cde826f03141dd85bc81ff000c5eb40b787da0222040c27907ee30a40e88e5680f309e405b403383ae03ba014c02900f2358c04080331aea004466d80ff006209dc0098d570286003c61940ff801e30cc1be80131aae08cc08881cf1b061c4c15b403380f22d9c6b18081026e336c01980c1006209dc143403380f204dc66d8b670052358c07f8d57018208cc2ca849900661c4c6c140ff80f22d9c0408d75003203fa09bc0790052358c0408d75062200746ab801703d630cc0f2837d0572073c6488227079e248207fcc3306fa01ec64840ab86fa073c077402980f235ec0408d751ac600a40078c3306fa004466d80131aae073c17c402980f22d9c6bd80811aea00a466d84110156355c1198682815735ec66d8b67015606dc060c005192102ae1be8019186500a603c8b671ac602046ba801d1aae02ac00b8c33039e0cbc1b3829500e21a4401440ab80f202046ba837d002e30ca03dc005065d01e6040807b0156357c19c82c306ae01e428181de815701ec04081e90156334c5af8d5f06f608e464440ab96be357c00e8d4f02fe359464480050147085c176407b83d2020411d820500f600c405180130156055c0bf869d0d620bd40e08d588147028c01840ab98d60efc64340a384ee0dec0ab832f0d3a1ac4237824f036207540bf80a3148e292c649820b04220572051c00503822da203dc20504760dec0f480810622030400781eb02fe089c00981e501fe074449084490466126c492813706f60e6405580a3127601ec3fd40ff844e30a409583468183030407f8c6b190e08cc24d8137848a04da07fc17f073200145ae8b4316d208cc1c88de281830c4400c81eb029a2cbc6358c0103ae1f6422d82d704da09e407f8c950182163c3ea414d86f606b41138399041a00140eb814d12420b5c0c482790e4a2daa16bc37b065e0b5c1064205802208121c7c009065d0d1e0eb8920840b02040f4823b003a0c440bf801703d60794113837b068e300464381d712420a54348869d1bc608142514347844e0dec1cc820d000a075c0a68920835b0ae42e7820d035909162038711192908ee0f480810476354c1228cd70466126c1df8de31af200c434784831c2a32342e7839f1aed0916008808103d2005c6178b63048a0244748842085c30f2c6bc424596c630bc1c282448477007466b823b00262d8c00c8c2f071e00c4122ce9107ee0d1c1c3423b870a006461740ef800603ba0f4c081047609146b98d551ac20dec0e881e919b208cc6f182e10d22) (ReplayFast.packedGroup 6 0x2ce23883b71abd02b607f84710781024e02780288107020c049802b0b1e14e472680328127020c0158d711aba00ac041803507963542041c083014200a4041835d009d022620581e305d9013e1b1804e810700d404480710105023e38a80288107020c046c2e11abd020e15c80831aca322411a839f052a1ac2044c0291a9e354c14a86b1011209e43548d5a8113082c15c812a8107066c01440718b1e00fe17f8028806f33640158cd4806b004c01a8037041900d601b803f003a302c01a8027186a30ac31780710d6230dc13c820b042e300201ac03f006e00d42268c30806f004c01a803f005200dc041808906e6108c0274089803a02240418035007e040c1aa8d790882335a044c037006a00fc01483630396122c18783fd07be0d32041c03700e300d401f825e80db0df4036403780e200fc0ac8035084e00da038c03700e2022401a803f0105022601a803f01e600a2041c3551ae500de081803680db103c05b813c806f00fc01b808316ca2f6401a837d067600fc014831101de0724069811509ae01b2041c229006901b604983a4806f00d401f80290a3201b41488d791ae62f5c5b1874d0d62357c13c8eb9003a06f41168cd70392062c086818d07da1b8c01b40718ac600d2036c035007e00a40e6806d1ae601be5eb8c8d04b235da036c03f006a00a40e6862f0d62023c6b08d7d191e07040c2403f802600fc106806d007e001c0068027086d01b601f8007001a00d4036808907da040c00e8503064a093c1518b2a80db00fc148814080c30dcc027c535061d01260ed80c30a3d00fe0248027009e00fc01a806100de01b4038840f0b2a0e1c18083b5090901b603680718292318a036c29300d901be62580d718a101b662f80d718cd01861558048809f00fc024806d009e1634144836f07fe173c62e845b189209e41e9404f807e012402782910a2a13740a48c5c809f00fc01a8c4b0606312201fc049004e01b401a806f00c208a41be80df0002194415080bd007e1e54324845b092e09b413c8435076612f423687010c02183411c835b036a020c0a8804f024203ea030c03500de012403080bd04f20aac1488dd880c3165c39c86f50da607ec05e8279055601840708ddc80df00d41aa806f052236e2037c035009201b4038808d16fa01bc5f6874d0b2a1cdc6fa8060811b16f41b180c501ca0e2c23a80cb010f0cdc0c04071806a0c0c0fd8dba80df109c6dc4061881e07dc24286f880930184024850d023231a40a48c4e809301b403080df006a01241be8071098201bc286862f01a209e465f406f8a1a0df41e882130c5e00fc24f859501a20a8432887950ca610d41d985eb1cb209e4139826f097a125c11b8231015a01bc5ca8b01010e146a038c50d195a0df4109862f093e0a843ca86b10bd6116c203820b07ca09b41f680b3020203f2024c0610092143408c8ddf029236f2030c049006a03ac08f850d18c201845d185951bea313c0fa81c9081e0a4c18c857318c901be038806f03a60232075c50d028e00d4024806106aa18bc34e8dd7171a2ff40fd81eb01d6376c6ef83570259051e28680350092051a0b4c37d057d051e6e082291b79012601a806d06220c4c024412d8a7205a2036c12d00da0c7c20e406d80da04b6148803080db01b401a812d09b2312424f8e150a1a313c0a38c05036231420a3c1cd07323132096c12d06ba01b401a84d90606312a096c06d09b20ef2036c035052200c4096806d09b20dbc0c383f50d7d01b601a8291006204b426c80310b2e1b840a3818700da07c46e141879b7e10a4653414786aa1644122412d806a0a44018812d0c5e17e42cb86e10a1a36f40368dc70b1e1c541cc8dc4825b00d4148803109b214346de81f11b81023e181803480db0df41254035802600d40108189006a008400e8cd5011e35c41bb8d5c80a3116c00086490b2a396404180ef00da0cf4090805101f7040407d40f38a7e036201ac021006a03cc0098b2481e70084047803518b2311c13c812d180d03b600e8c1080e7119c13d80ec806b004c01a82910042023c03940d18d3a1ac407940738596061c28680730c5e1a7435880d104f203ce105815f035d03466528db50846173c243821080e7061c6db8dd50c5e108c2cb85950d3a1ac46e986e11cb201cc6db82dd085e38646e984231ba900d600980210522023c068818705a232cc2868b35000e118c31785970b2a0a8409c869d0dea1b842dd837906fe03cc1a18433093a0fe437d86f704461834194835b010607ac01a8ac9028d0b4604780210522034465b41879b922e146d78007029309e405ec62f0e321ac405e40d1801a03440a4818708c60b3e2cb86f50dc2088611080f2858b09e41714211801a177c6d94187801a177c6d841499b9e2e2c373801d19ed03460068dc90bbe36ba064c36509020bc41b880d10f95012602480e50b7a0e242d6408f842200840a4808f019207346b48c2d1ada04a629c838103ae061c0d9868102521a5c1ab82c507c6080a064c021011e032408c8d6a8193008404783d100262d840308bd5000635bc64583b907e602ec00e8cd4811f0aac01080c90556004c047811900c10b2e006800716690186281837300c20cdc309830e811f0aac04741cd8a321a82047c021042214345fc80131712086c0478dd0829300840a482cb1859)))) (q (q (ReplayFast.packedGroup 6 0x5e65988b7316de2ddc12c8b0e809b01040264177826a355a07ec64d0332162c04f875501f905ce34583390a5a11440d2415d833205b40e5806b013e1d542d1832281c7018c6a74071808200cc0388419002e334a038c04100e2358401485110082322411a80330622069c3558209073e083c6b2858d09760ffc21c83e707d2112c0714071846a01c40208d670052118c207851107b6069c3764071808203e40ae802900e235842888235081e1a8464486431ac901c607c804100e205762e68151008203e4091415781ba0cca0a8c0411aba03e46db414f99c6053c0748ce4829f00545a2802b19ce012c0028c6c828f0034651413d9b3e123c6d6413b9c260d4206ec46301b904ce6cb84b71b3104960a9800d0a5d048e00d8032823f05e460341158a1a00ca086c31702a903ce2c285370a2203ca058c2bf0b2e18bc1ba86e10d3a02c40f640f38456134421240e38992005c216404180d20102069c01104c501de0028009162500ee01d8076809f013c0698b38813313e419a857a80ef01dc3ab8207038a14ec00d82e70131037e0ae830a81a7013c0048b1681630d5c1d140ab8a26006c19880430d7a15ec19687510e7e14b41d440a387e602c414d4057994a00245f5404583460b942b6833905861a2c02b8044808311cc020405d8bc618dc38c4041808201740558b3316220024069836f01462e0a069cb1101a62ccc00482d5003e2d1a069cb7f03562dea055c05d008202ac01580a101a62c4c58a80e30219034e01580a10342002459a8b3701c61aa416f40ab8082037c58b80d303562c4c583801f01562c22069c19505aa034a06fc0df00122ce400481ab166a007c5958123039e006c58e40df81be0b540ca801f00362c7a06fc0df03560b540ca8b49002e2c9206fc0df16710176020805d16222ccc00481a081bf182c6f5825680bb01040d0805d00122c6c13c819d0266034e58480171609017659f8279033a04cc15380171639013e002800317690106027813b00360684002800300822e5a027c05d009e034c06f80a106c6122c1878405065a13cc31685fd08aa16b41ee40df809e034c050859c81a7013c09d81a1000a000c5d98bb101c60b7c0d586a91769033e06980e50749030606980cf01e60bdc0f0404f8276013c060800301bd030631782d5032a0e6c1998124809f017402781a1000a000c5d88bb9176603040ce811e821f09e4280405d821e017408a413b82760682077c38101dd037e00282df01be2ee209dc00500062eba096c23303a10496681801718cd043e08a812506de043c5f581ab17dd049629c858b1c9a06840bb82de822b043c08a8baf000a0682074c53b06c603a208ac115000a2ee413c819d0266047e1538017172d045631782d5032a0ccc5d280171785043e00181a0821b1aa458c40ff8466388a07dc49f08ae09e470a86990c7101de07d874b00ee1d5a07ec6190646027a07dc28b0e961d5c1e285d081e703d40cf81e081830d4c72f863501820b62075c0f50725039606984d70229038e0ab839a81c3000c22640df84f2130a06ec6df0de60882065c74d0c7503063328666816f038c06e40b38a72080a055c237032502260f7810e8107054c166408180c63552037c1530069018e00c8034807f002c0b940338066018c618806f0b1e00fa03fc58d05fd01be037803300c630c42c6803f805600fc616406f806630ac0198063186200ac616802900de013c617406f806630dc01980351852018c618802b185a00a413c82351d72148c71086b10366072411d40638066018c616807f00de103c25b8c0107da158434983250012140c5cd406f8066018c6168c3518020964037407f8066018c616807f060630ba03fc033180230dc0318c2d08c6103c09c800900df109c5cd4063806600d4614806f009a0e7400a804b0662140c031406f806630dc18881350612023c6174033810600cc0378075842a35aa019c06f006a00cc6a883cd1aa204d46ab82db0096354a019c06f00fe01d4040860f006502066b883cb1ab901d60408075009a04d40568d7480eb020403a8200810301fc307806f01020b6c6af8d79036e0eda040c015009604ec0ef801f0222056a03fc06f010235740e78d6f0816322c0c483f3002201fc66a408181020134055806f036e0222056c0150182012a055c1350156324400a80c1079e0e8400f8cda8157020c28b80150662007c35e80430af60d5c1f6873f06ea0d0436e86e11c76165c1eb841302b5024e001804a811b118c1ca4081811a02040498201002a01841e0804a81270234040808f88c60e5c35e4081811a01bc01980611ade35c404084630dea0b24645408d80de02346b4838d04a90236052806f009e00ca03ac015026a03041db8d6280df020c01a806f00ea023c6aa8d7f0796358203ac09306fa023403a806e811b023401a809308e2356a049c035011a354c20780290a7e00d40a78bd108d6158a046c06d011a01bc047c58b011d0236181808c80df024c0148083006a01bc6aa804d1ae6066c6b0406f806a01bc181806d1aa501be2138093009a01b403740938052020c01a80931aaa3584027819b1ae5024e01a80930156353c6ad8d591aa609e41be8252815700a40308029015602b46b3819b1af102b601484711abe09e435b8339024902ae05680b31ace35e45ed80ab16d5) (q (ReplayFast.packedGroup 6 0x3f61bd836a81eb00340038b30815f033405786ae81e718bc31d8d8881af018c040828517c5027e04f8052819303e403c40c389ce12a409f409f8a1a022a04bc0a50a260f4404d80ab011e13746c74085801a175c006805304da09e46cc81330fa20fb41a2407b8c5a132a03cc50d00a7014c6ac807b010a365c0298d5900d201e46d68be7000603ec6c6407997ce000c03c8da90ac61aa46d24085802a2ddc6508085003e33a2042c02b0dce3692029c08516ee001c03c8da91b1a014c35481491b59014e03c8da91b4a02145bb800702a6363404b809d0692026c00d8d9708ae127c2e586990db638ec2c280b11b5a1334079835706e63284113812b081e100c1a18be707de0fc44ac845f036a04240294097810a2ddc00380791b52025c04d82db0ac6365a04bc0791b5216142cb86d3062a027a042c07902e636a203cc0d71b2e025c04d807902862f9a03cc0d71b2e025c04d8d8d00f2356410d80850139025e03c8d59012e2ddc00380d71b2e030c0648da5095e03b600d809c81af01e46ac80d7000e2ddc04bc0c91b4a030c15280970585035e06485631b49032603c8d5901922f9c005802b1b2e046c1cc809a819300ac6cb80791ab2046c04d837b0d5a2ddc003832e818701e46ac8d21018633a406b82190a061ab41f6832506622ddc6cb80070546369406480ec81af030c6748d2101ea2f9c03c8d5900160c4c04d85951bea1b2c06b40f597ce36b40618ce901ea369407e8d97014a023c04d40fd878e04dc04d40f580f23564005802b0236365c076c09b06f60caa061c0c301da03be00b809c81db36b46c6827900f23564251869b1c2a1e9c65040c3802e34846c6809d03ae01e46ac801101862ddc13680070379035e0418d96818700445bb80791ab2001c6c6809d03ae086c14c8be70506026a03cc0791b2e030c00a8b771b1a026c0158da500d22f9c069809d002e32843738ce881a7075c07740c380f202946cb40b9814a026a04bc363013501e603c807b88e62dda03cc0791b4a3284002856280f301e4050809b19420dec03d4079812e027403c8da50056365c08d809b06f6003c5bb807b194101e604b809d002e36b46c68ce9082601e204bc0b91b4a030c04b809a818700ac6cb838519420cbc002800916ee034c5f340b980ca11cc5bb80b9052204f205cc0051941027e2728d96813700046a984f70002354c04f8d86800302e404d80008173030c6c8409b80d2026a000c0010171030e0158001015502e66cf8c9b1b3611cc2b88b70800302e40008d9a813f027c34e80c317c206d40d7826d03d63684067c10709ba17ec1b68274813f030c5f0809f0e9a2dc2000c09f16e2030c5f0800302a6000404f8b7101862f84001801b0ac63642061c0c31b3608641f68503064a0af42b08d9081870ffc10c40b98d6a0dcc04dc09b1b0d027e6c386ad013e11cc6a9409f802a364404f8d9b04ba2f8204fc4f706de36845f0841f0589026e64d8be108e62dc400180fb1b4202dc1b78ce51b3e00e610b83a6800302746c38d530002047424f85eb0c5e0ccc6d0860f1b3a326c0fd83591b2206cc01c801f19c9022e0148d508093010400a8b72806b00d404d8027019d00d601a809f0026066402482070042311c5928b9f022a3162024c09b019e01242d5808a813702e40bf809b006a066400e806b02da05ac192820f0366099460d83d5181d02e604d809f86220124045409b804200d40098199164a081c5cf800301ae194c11b80ec809300d40cc80c301fa00d4024809f0c321d5419180f5013602e2061c0fd0a320774061818a81fb14dc07e80348117004c045803500d22e7c5928003006a066400e816d1822083c1d340d7842e301a045c0350116066400e806b02da305419281808117035c01a840f033201ac0b6801d064a083c14882650116304a06bcc5f006a01a45d08013003a2c9c0708c16813b064c074809d187e035c622860f0a7212dc2e383ed1876187416040d781d230f404e8c3f011e300c0cd8b23000a03a461e809d187e035c61d419b802a0b0c0ce819f06c6066c61e419f8c1e064e0c980ce833b311404e8c3f058e023461e419b9876027461f82931881064e0cd8b230a1a064a0cdc09d187e300c0cd85711875066e0cd8c03042e027461f84e1003e30320cdc09d187e0fcc60140cf819e010462180131652066c0028c088337033c0208c43033205b4107801d074e3062067c19f18c2067462b8033181200340cd80cf0d160ce41fd8399034a3192067c033006a310c59481fd0392067462b8033181200340cd833b02960e640678c64833f00d46218033181200340cd85970dc21bd407c830d18d106760cd8033006a310c07c8c690056023c630419b81d2316a0cac2370c4d045600180fa813b02740ca8033022a00ec5ce8c1f058e2c8c0658c38813b027408a4195822a14341ae8c42822b0654621811500d22e740cd8b2300060654621817f188a300c10b85e304f230e20cdcb9d032a310c0bf8c451806085c61c827905c6064a0cac58d187a00ac61d85cf0be2116c2038e0905fe31020c9c473006505fe08c81870326310c3078c41005630ec1ff817f063a30f20c9c187005630ec2c787151806028430e850d006601a45ce80b700120cac6064187808203e4019415182a236120c2c025000a0ad20c0c20f04c9) (ReplayFast.packedGroup 6 0x3ec354800880f701ec029407d80c2009c029802f00fa01ee28680ba80c3009c029809b00c201ec03ec47301b501ee286802880c3143403e8028805f009c056803700c20104029802f192e085c03d402f806e02b4030802f00fa0014001804100d22eb203ec0410c5e03ec0048399007a18ec68f402f808200dc354800906661b4435480a3005d018603e80530a1a01c401486a900c200245e882370006126203ec233056602cc03e83c3056602cc01482330d5203ac1778eb904f2072435885230dbe092203ec2b301722aac5538c930466001432984e300f902b601b8001013608cc01380ad031e143411f8cba815b35dc6468005076100de01b811b015a000466b850d004e33ea056c037023633bc03180ab023233f201bc0ad008202f401b80ef00d2059c07d805d001209dc01e8cc281df11cc0564037806e02f2055c1990ae900de056803700260664393801904f2046460d8b4d01560d5205ec0ad006e0cec0208ce10056004c0cc806900d62d1c00c8bbf064a13a40018382815b0cec03180ad00e2009c0b140ad806e02f405680ef005201fc08286a919bd041666e82790a0205cc0ad40ef81f2143401385e11a0902b603180ac817b018c05e80ad813202b205ecc6b01f231d413c85a9017900de0158ced006e053c03181990aea046467b403787a201040a2803681d7010465f850d192901c601580711a9d021e1b1808681c300f4004409397ca024c5ba40bb82e62d72022c0110089012e2868053004e0d2c5f1403b97c6347400180f28013008c0138053020a11cc0048ceb00462de4651800501c10026004809b004600ac6cc80eb01dd008e011804b1b31008e004809b1b4e03ac04e80bb002e33aa004c02317d2328c00481070b2e046c0638da6804712845bc803b1946008c08a809c807700ec6ad4115822a0472098c083013504a61278158822f0b2c0c440018082000205cc065006501460018050804700340118d99013202e2011c01f022e01940128022823b02646d34117803e33ac0a3802b1b4e010c1f685970dea184208ac01b002e366405d8cea81d7328c1be80eb071e2fa2075c37d01d60cba070c02b01c23662075c069028e356a070c0bb1b4e046c04d841906560dd41bd8dab0c5e0c0439b8460817702ec06a8be88177038405d8d5a81c3038407540bb81c22de4208800b0d3e1a2a05cc5631b4d012e05c80bb0056369c00a81170095041e0528d98820b14346ad40bb9946006c05d8069006502ee00f8ceb002a2de4002802b1b4e084c20480ba820700f468c40fd80c63542075c47316f1039601980f103c901c60388d5c81bf009c65640db80d202d2064c47316d901ee03d853c81870584291407d800a08cc32b80bf094a01f420a81310576064412640b3808201c60388d5e815b018c66840ab800a31d2053c15300c5028e29a83050a5a1864134863c812b01a46a8850306e602540598078812b366405380a300d235440038d930696026c10c83ed0129029e03480991aa1028e3568b6e8133009c03c408b80f2354203dc59f000a0e9a03ac2ad003205b40f382e9044901560cc82fb003a09040b6403d81161434045803d00c60c4c03a809b010601ec02a8d931b0a02160428c98811701d403d803d00c63544045817680eb01ec02a803d062603e404c807503ca02b410240758c1e03e403d803d00ea0e346454075807a015403d80f9030e01d4053801b0299026607c8d6904aa022e307838c80f701ec01e831101f2079402a860f0a22022c04c80a18b2a103c11a81a681330c440f2842702e6040a045c60f01f2323c6be821702e60564176407b807a018c03d808b00a612dc1f68099019e09b420186ef0dea1a64312820b0426057c0d78c96813300f4031808b00a60154307807b0626026c6d18c9d1b1200341098129074e027400b8ce68117143403dc03d00c6015418880330102022c307817300a604ac6438b5d0146005c6684055807a018c01e802700561aa406481e4807b14e42e6804100aa00ac013858f0e76120c388807b00a600f40a88c99042e03f42f784d3029609aa03dc11900a900f602a8711080e120c0208313000201a4050800f016a0c04192830b06da036c26a803c80ab052c02a810704fe0a0410e80ea80ab01541ab80ab0182010418980690002014c03d84730132158c05ac0b50569026664e804f042e194c0b88651002e0df404e40558a720c3c02a860f01be12cc0e3407b808202646c9405582960c3c185844f00f602ac060804100d214e405980df065a12cc2ab8551038614a4239816d041e0894174858100aa09b40bc81850bc502ce29c822f0a3a02ca055c513062614e411780aa818301a473c858b00321ccc0cc801d02da01ac060830f0a9a0412060c305055e030c06f409980a6326410b83f307a20c4c0348bdf022a138467184730132005c5b7809d01820e941ba82b701c9045664c8053042e0fcc08a801719c614f408441159b2a36140348bdf01360274069810988e62dba07ec26d04c206cc36140a1804e064c029858f00561c540848c9f0a1a07942398069016e2cc45d68c6d01fa0282084c58f0e2a009c0c98053005614341a981e50b2e11cc03480b5800a002458740a19b16028404d8c970732002405a8005161d02d6050809b004e064c05a8045058604d41ab800d0275))) (q (q (ReplayFast.packedGroup 6 0x4c0cc802102d6007400c802b036601ac255802f168e0d5c036863f19de0d945df400782a6018c0a2850d00a6002c006803d001200c401a8027001e2db4003803900ea026a01cc463003600ac3428037802e338201ac00b001a00f4004803100ca00d45b68007006e026c02d8471005500de0528010806b0234148809a8017002c09880a5001500c60128030801b0094006803182a6362410a800a801b054c00680350062345c1a5836300162f1c08981eb02fa2d4201ac165006a2f740398c96806b08641f68c970426049a006c009006a026c0a9800d00f100d60a9833b0062020c015800b0a1a014c307829d1b1500462b1802a801b0aa401a400b80560044005809b0696003412e8bac801b084c006834b02a6143402980350bb6002201ac36306be033c0dd85688017026c00580470095002e0128be3001606d412d80371a3900460088025193a003428682130152014c2ed8034806f00940a9803701ad00460268011024a18bc26c80d1006e2f1a008c02b0022009c00780f502a60cec31784d900720342008c33b02a600440f88169007d0046003800d1662004406a8c6c809b06d4005833b02a60a1412d8038807f03840184039806200de13c80e0806b00dc004402b804a00e40158063006a36142c880fd010a364a01cc02b00c600d4045403784da033a01ac02b006a00dc6b880390c1e079201cc02b006a00e40d64037804a00d401580391aba00dc6b580890162079201ac039006a013401f812f01f20bac62c800f1715013602a80250056018c0a88db108c600e401a800b059d00e601280391b620134015806302a2118c0288ca5001a0c8410c4039804a0144026803904f201740548cb280bb09e406e80d0807300e402880f9196e003410981550742316400b8cf680a3009401c802b006635ac645800f002e2d843788cd4809b00dc01cc02b00c6025201bc039005601346b48b851b5e050407c818f02aa3724629827901fe005c679403597d600ac0318bdf17aa03e45fd827901522ec2015c07b00562ec403d802b00822f7c03b803517f201fc012807b00562fd40748bf300ee065c01e8bca806b009403d802b17ea03a45f98077042e0fcc0dc83e100ce2f2a015c035005601dc074804101360eb40818036806b00940208d930057004c015800300ee03a4028803500ba024401e80fb1b910176037807680a3009403b805100de34ca028c02500ee00f407d8dce806b00ac0018077075a055c0288357061e0fb40438d39003200d402e810b04da0cf4146408780ee0eb404c405180ee0eb4015809900ee055c1d680031a72006401a80870b2e0174370826d035201441a14099807a31ec373801d198d00ae012807701d22e145c383ad02ae00aa01bc02500ee010401b8d92810f01dc0ab863f18b101ee02085a5012901de01280411b0a36c4009801d16f633b43738ca480e318c402b406f84ee0d82026c03900820154037804d06920792026c06f009a01c413c82dd009a14346ea80758b7a0314043833e80e301c40c780ff050a01bc1a58017178101c60268b8b05d60d2c589406f808200cc026810d18b209e429d828501b22e7a02ac0390082114c6ae4039801e004c022803305860d8c6d7809b021a314a01bc157001100be00e8c0e805700940318b8b01822d4a013c06f01390096013802b028a0092015c0990049009e053802580560094031802703321ccc0ae82fb037e01d2015c02b004a018c01380e705a60152015c01d004b00ac0178025006e11cc6a84037805e009c015804102e60792012c02f004e00940208173005100960178473005e009c012807b005100be01c802b023600bc01b8d510012361464c809504f201dc02e40378056009c0208d7100e2322c6b78117021d00be01b80410066005c0174037804e00e404d8009005e027c03480a316da005c01b40a3816a03ea04fc071079204ac2ed4039816e00ba01bc09d06aa001464b402f805e00e401b806b80c606640b6820f04ca0c94035407d8c5e1cdc20c8237074e170432a84450b320944287874280af0bec1b487328073015c01c802b00fa01a45f5407d805e00e402b802b00fa046403fc0ab17f501f6034805680cf00f45fd405780c600ba01cc039023200ba01cc047006e00ac03380271b6a329402b803880cf00bc03380ab00c5019e033802b1ae200bc01b8237002606645c580030e0a194a033c0a7005d018601980f1005100be08d8037005600bc030806700fa354403f802b021200ac04f8d1917be000c31786b1007a002413c870e813f00ac5ef80cb00562dbc13b82370912148a03fc02f0056019c03e80691aa101f6033807d0056054c013809e80fb019c03f807880cf018401780370466019c03e80f90056126401381e880fb03e40158007001a047c0888cb680cf0104017802b0066003c08b802b008200bc0308037046618bc0ff84990d62019c1cf8c8a80cf0104015806701f235bc03f828680cf00ac6ea807f1ba50186017802b1b0a00ac020828f1ab900be030807d00e200bc03380c880fb0264033c03700c2009c059850d01be0a5c14f4061805e00dc0308027008201f401486a900ce05cc5b54067808201f40148511046609e475c80ff0d5606346fa83b500cd01f6119807d01f207cc075407d84f2030c24c4061804e00bc030807d00f6) (ReplayFast.packedGroup 4 0x321c2da85710b710046006800b0082158c008809d06aa0a440004011804a002c00b807d19cd0036012800d006600440948017046a103c063815b02f6188c72f821f04fa00b4597401180160f22006c0410016036a001c025001600a4020800d00062dcc0028c9c80070104005800316ea12ac149800106ca02d2001c003000a010400584ab193e0a4c000836517590036004802500820c44005800d041e05b40b781b30ac632745b98da306b2027400b8247048610ac673817104ce0752006c563004a0104188800b193a2dcc0068017048e339c0668194801b00946d1809d0b2e0ac402c83850e4213ec329400b80260074004802500c601a40058021001a015c015804f07d60a9a006c009001601c4031400b8042002c03480628017018c015822d030605b410782090d62002c329806302da083c11682090d621bcc3558df503f2004c00e82a6801700943178013009d0026012800900162dfc0038d6100823624010801900d203a40158c4b17de36e400183548017009400480071ac201040098d8880130024003800b001a00ac00880e3013a11cc0348b6d17ba000c2268036802300ac0038041016600cc644800f01ca2d7c22d8017025a334a006c00701da0104091400b800e02e40208065008a2db40348bdd012e000c008400980c6)) (q (ReplayFast.packedGroup 3 0x2fc079826d0202048407b8d1c80030094020800b0a26000404784dd00450026001802b0d7a000c01580250082002c00d809d06ae000400a8315001a008c00782710012010400580690b0a00f40498b5101a62f1a007c0250082002c0248069007a00ea006c0250082002c04e8001011e16146d182b10702017a001c00d08e6000a006c003001e00ca001c0250012000c0088013001a2d945978235081e190c5b4860f16d607640ba8b6308b60182006c02500260044019800d191e1ba400b8cd8801b003400180130a220282009c00b002200345ae80250102103c0058a99153604e43498301070e125425f843b064e) (ReplayFast.packedGroup 1 0xe000c0158123000600ac05280030012009400580410056005400f8043029e0fb40008b73193a08dc002823d015e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25060 : (runProg 6 (evenMask 217) (s25060,get4 s25060 0) p25060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h5 h9 h25 h50 h59 h66 h67 h74 h85 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s25060 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4974,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1241 96),Z6046,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2176 98),(R Z7039 u74 74),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3207⟩,⟨⟨Z353,Z5097,Z353,Z353⟩,⟨Z1508,(R Z6302 u85 85),Z1508,Z1508⟩,⟨Z2339,(R Z7198 u74 74),Z2339,Z2339⟩,Z3460⟩,⟨⟨Z671,Z5368,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6707,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2485 112),Z7380,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3738⟩,⟨⟨(R u67 Z968 67),Z5720,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1993,(R Z6825 u85 85),Z1993,Z1993⟩,⟨(R Z2865 u52 52),Z7561,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4848⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4999,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z1354 u74 74) u89 89),Z6108,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2228,Z7073,Z2228,Z2228⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z472,Z5159,Z472,Z472⟩,⟨(R u32 Z1534 32),Z6368,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),(R Z7224 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3528⟩,⟨⟨Z724,Z5513,Z724,Z724⟩,⟨(R u67 Z1809 67),Z6734,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u116 Z2662 116),Z7420,(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3825⟩,⟨⟨(R u116 Z1030 116),Z5815,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2022,Z6897,Z2022,Z2022⟩,⟨Z2975,Z7611,Z2975,Z2975⟩,Z4909⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5024,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z6172 u74 74),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u48 Z2259 48),Z7103,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3341⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5217,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1578 32),Z6440,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),Z7293,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3617⟩,⟨⟨Z777,Z5565,Z777,Z777⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6764,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2724 113),Z7467,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3861⟩,⟨⟨Z1138,Z5870,Z1138,Z1138⟩,⟨(R u112 Z2061 112),Z6923,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),(R Z7670 u85 85),(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩,Z4931⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5061,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1450 96),(R Z6224 u74 74),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2311,Z7155,Z2311,Z2311⟩,Z3427⟩,⟨⟨Z621,Z5265,Z621,Z621⟩,⟨(R u32 Z1633 32),Z6574,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),(R Z7320 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3670⟩,⟨⟨(R u50 Z902 50),Z5658,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u98 Z1955 98),Z6797,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2797,(R Z7505 u85 85),Z2797,Z2797⟩,Z3881⟩,⟨⟨(R Z1195 u85 85),Z5996,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2121,Z6963,Z2121,Z2121⟩,⟨Z3141,Z7827,Z3141,Z3141⟩,Z4947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4979,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R Z6054 u85 85),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2193,(R Z7050 u74 74),Z2193,Z2193⟩,Z3235⟩,⟨⟨Z360,Z5120,Z360,Z360⟩,⟨(R Z1516 u85 85),Z6318,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2343,(R (R Z7203 u74 74) u85 85),Z2343,Z2343⟩,Z3495⟩,⟨⟨Z679,Z5380,Z679,Z679⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6715,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u113 Z2515 113),(R Z7399 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3759⟩,⟨⟨(R u67 Z981 67),Z5733,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z2004,Z6853,Z2004,Z2004⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z7571 u85 85),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z4858⟩⟩,⟨⟨⟨Z153,Z5003,Z153,Z153⟩,⟨(R (R Z1358 u74 74) u89 89),Z6120,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2238 u123 123),Z7082,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3321⟩,⟨⟨Z477,Z5178,Z477,Z477⟩,⟨(R u96 Z1548 96),Z6390,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3553⟩,⟨⟨Z740,Z5529,Z740,Z740⟩,⟨(R (R Z1839 u34 34) u52 52),Z6745,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u116 Z2673 116),(R Z7427 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3829⟩,⟨⟨Z1044,Z5831,Z1044,Z1044⟩,⟨Z2027,(R Z6902 u74 74),Z2027,Z2027⟩,⟨Z2988,Z7627,Z2988,Z2988⟩,Z4915⟩⟩,⟨⟨⟨Z261,Z5033,Z261,Z261⟩,⟨Z1413,(R Z6178 u74 74),Z1413,Z1413⟩,⟨(R u112 Z2273 112),(R Z7110 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3372⟩,⟨⟨Z548,Z5235,Z548,Z548⟩,⟨(R u32 Z1582 32),(R Z6459 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2428 112),Z7299,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5583,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1905,Z6770,Z1905,Z1905⟩,⟨(R u118 Z2774 118),Z7483,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3868⟩,⟨⟨Z1148,Z5956,Z1148,Z1148⟩,⟨(R u112 Z2070 112),(R Z6934 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z3093 116),Z7775,(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4935⟩⟩,⟨⟨⟨Z309,Z5067,Z309,Z309⟩,⟨(R u96 Z1457 96),Z6242,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,Z7171,Z2315,Z2315⟩,Z3436⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5286,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z6592,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),Z7329,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3680⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5667,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1959,Z6803,Z1959,Z1959⟩,⟨(R (R Z2813 u51 51) u53 53),Z7531,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4757⟩,⟨⟨Z1199,Z6003,Z1199,Z1199⟩,⟨(R (R Z2134 u73 73) u97 97),Z6970,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3153,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4984,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u25 Z1311 25),Z6072,(R u25 Z1311 25),(R u25 Z1311 25)⟩,⟨Z2204,Z7059,Z2204,Z2204⟩,Z3264⟩,⟨⟨Z378,Z5137,Z378,Z378⟩,⟨(R u32 Z1520 32),Z6336,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2347,(R Z7211 u74 74),Z2347,Z2347⟩,Z3505⟩,⟨⟨Z693,Z5427,Z693,Z693⟩,⟨Z1765,(R Z6719 u85 85),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7407,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3763⟩,⟨⟨Z995,Z5745,Z995,Z995⟩,⟨Z2014,Z6866,Z2014,Z2014⟩,⟨Z2946,Z7597,Z2946,Z2946⟩,Z4896⟩⟩,⟨⟨⟨Z159,Z5013,Z159,Z159⟩,⟨(R u59 (R u25 Z1364 25) 59),Z6136,(R u59 (R u25 Z1364 25) 59),(R u59 (R u25 Z1364 25) 59)⟩,⟨Z2242,Z7088,Z2242,Z2242⟩,Z3326⟩,⟨⟨(R Z483 u9 9),Z5186,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1558 96),(R Z6404 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),(R Z7257 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3560⟩,⟨⟨Z748,Z5538,Z748,Z748⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6751 u74 74),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7453,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3852⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5837,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2039 48),(R Z6908 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2996 u114 114),(R Z7653 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4923⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5044,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u32 Z1426 32),(R Z6184 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2280 112),(R Z7117 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3388⟩,⟨⟨Z590,Z5242,Z590,Z590⟩,⟨(R u96 Z1602 96),(R Z6466 u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2432 112),Z7307,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5597,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6780,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7492,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3872⟩,⟨⟨Z1161,(R Z5964 u74 74),Z1161,Z1161⟩,⟨Z2083,Z6946,Z2083,Z2083⟩,⟨Z3109,Z7791,Z3109,Z3109⟩,Z4939⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5071,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1476,Z6258,Z1476,Z1476⟩,⟨Z2327,(R Z7179 u74 74),Z2327,Z2327⟩,Z3445⟩,⟨⟨Z647,Z5305,Z647,Z647⟩,⟨(R u96 Z1648 96),Z6616,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R Z7340 u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3703⟩,⟨⟨Z936,Z5683,Z936,Z936⟩,⟨(R u98 Z1968 98),Z6810,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2834,Z7538,Z2834,Z2834⟩,Z4773⟩,⟨⟨(R u32 Z1215 32),Z6018,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2143,(R Z6979 u85 85),Z2143,Z2143⟩,Z3158,Z4966⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4994,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1327,Z6098,Z1327,Z1327⟩,⟨(R u59 Z2209 59),Z7065,(R u59 Z2209 59),(R u59 Z2209 59)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z404,Z5144,Z404,Z404⟩,⟨(R u32 Z1530 32),Z6349,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2351 48),(R Z7218 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3521⟩,⟨⟨Z705,Z5463,Z705,Z705⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6727,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2614 113),Z7414,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3820⟩,⟨⟨(R u116 Z1019 116),Z5788,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2018,Z6886,Z2018,Z2018⟩,⟨(R u50 Z2961 50),Z7604,(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4904⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5017,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u59 Z1379 59),Z6154,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨(R u48 Z2249 48),(R Z7095 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3333⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨Z1572,Z6420,Z1572,Z1572⟩,⟨(R u112 Z2390 112),(R Z7268 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3613⟩,⟨⟨Z771,Z5558,Z771,Z771⟩,⟨(R u116 (R u98 Z1860 98) 116),(R Z6757 u74 74),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7460,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3857⟩,⟨⟨(R Z1119 u54 54),Z5862,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2047 48),(R Z6916 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u59 Z3006 59),(R Z7660 u85 85),(R u59 Z3006 59),(R u59 Z3006 59)⟩,Z4927⟩⟩,⟨⟨⟨Z293,Z5056,Z293,Z293⟩,⟨(R u96 Z1440 96),(R Z6198 u74 74),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2287 112),Z7144,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3397⟩,⟨⟨(R Z614 u74 74),Z5259,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1606 96),(R Z6484 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2436 112),Z7313,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3663⟩,⟨⟨(R u50 Z898 50),Z5639,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R Z1948 u54 54),Z6790,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z7498,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3876⟩,⟨⟨Z1167,Z5980,Z1167,Z1167⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6952,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7802,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4943⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5078,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u25 Z1484 25),Z6282,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨Z2333,(R (R Z7190 u74 74) u85 85),Z2333,Z2333⟩,Z3452⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5342,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1653 96),Z6690,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2481 112),Z7373,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3710⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5704,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1981,Z6817,Z1981,Z1981⟩,⟨Z2838,Z7545,Z2838,Z2838⟩,Z4827⟩,⟨⟨(R u32 Z1221 32),(R Z6036 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2162 u34 34),Z7006,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R Z3184 u54 54),Z4970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4976,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1244 96),Z6048,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2179 98),(R Z7040 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3211⟩,⟨⟨Z354,Z5100,Z354,Z354⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6304 u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2340,(R Z7199 u74 74),Z2340,Z2340⟩,Z3462⟩,⟨⟨Z676,Z5375,Z676,Z676⟩,⟨(R u96 Z1658 96),Z6708,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2487 112),Z7394,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3741⟩,⟨⟨(R u67 Z970 67),Z5724,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1994,(R Z6826 u85 85),Z1994,Z1994⟩,⟨(R (R Z2866 u52 52) u54 54),Z7563,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z4852⟩⟩,⟨⟨⟨(R u67 Z139 67),Z5000,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R Z1355 u89 89),Z6110,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2230,Z7074,Z2230,Z2230⟩,Z3317⟩,⟨⟨Z473,Z5160,Z473,Z473⟩,⟨(R u32 Z1535 32),Z6370,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z7226 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3530⟩,⟨⟨Z735,Z5521,Z735,Z735⟩,⟨(R Z1812 u97 97),Z6735,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 Z2664 116),Z7422,(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3826⟩,⟨⟨(R u116 Z1031 116),Z5816,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2024,Z6898,Z2024,Z2024⟩,⟨Z2976,Z7614,Z2976,Z2976⟩,Z4910⟩⟩,⟨⟨⟨Z187,Z5029,Z187,Z187⟩,⟨(R (R Z1410 u89 89) u123 123),(R Z6174 u74 74),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2260 48),Z7104,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3351⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5223,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1579 32),Z6446,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),Z7294,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3618⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5574,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6765,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2763 118),Z7470,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3862⟩,⟨⟨(R u118 Z1139 118),Z5871,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2064 112),Z6931,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),(R Z7672 u85 85),(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩,Z4932⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5062,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1451 96),(R Z6230 u74 74),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2312,Z7157,Z2312,Z2312⟩,Z3430⟩,⟨⟨Z622,Z5266,Z622,Z622⟩,⟨(R u32 Z1636 32),Z6586,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2463 48),Z7323,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3672⟩,⟨⟨(R u50 Z903 50),Z5659,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6798,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2807,(R Z7508 u85 85),Z2807,Z2807⟩,Z4740⟩,⟨⟨(R Z1196 u85 85),Z5998,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2130 u97 97),Z6964,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3143,Z4948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4980,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R Z6056 u85 85),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2198,Z7054,Z2198,Z2198⟩,(R Z3260 u123 123)⟩,⟨⟨Z366,Z5122,Z366,Z366⟩,⟨(R (R Z1517 u85 85) u89 89),Z6322,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2344,(R Z7206 u74 74),Z2344,Z2344⟩,Z3500⟩,⟨⟨Z680,Z5414,Z680,Z680⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6716,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7402,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3760⟩,⟨⟨(R Z984 u81 81),Z5738,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z2006,Z6855,Z2006,Z2006⟩,⟨(R u113 Z2924 113),(R Z7574 u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4863⟩⟩,⟨⟨⟨Z154,Z5004,Z154,Z154⟩,⟨(R Z1359 u74 74),(R Z6122 u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2239 u123 123),(R Z7083 u85 85),(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3323⟩,⟨⟨Z479,Z5183,Z479,Z479⟩,⟨(R u96 Z1549 96),Z6391,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R (R Z7234 u74 74) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3555⟩,⟨⟨Z741,Z5531,Z741,Z741⟩,⟨(R Z1843 u52 52),(R Z6748 u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2674 116),(R Z7430 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3830⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5833,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2028,(R Z6903 u74 74),Z2028,Z2028⟩,⟨Z2991,Z7629,Z2991,Z2991⟩,Z4916⟩⟩,⟨⟨⟨Z262,Z5034,Z262,Z262⟩,⟨(R u32 Z1414 32),(R Z6179 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2274 112),(R Z7111 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3375⟩,⟨⟨(R Z561 u73 73),Z5236,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1599 96),(R Z6460 u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2429 112),Z7300,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3644⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5585,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1911,Z6772,Z1911,Z1911⟩,⟨(R u118 Z2775 118),Z7485,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3869⟩,⟨⟨Z1149,Z5958,Z1149,Z1149⟩,⟨(R u112 Z2071 112),Z6937,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3101 u123 123),Z7778,(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4936⟩⟩,⟨⟨⟨Z310,Z5068,Z310,Z310⟩,⟨(R u96 Z1458 96),Z6244,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2316,(R Z7174 u74 74),Z2316,Z2316⟩,Z3437⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5298,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1645 96),Z6598,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),Z7331,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3697⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5671,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u118 Z1960 118),Z6805,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2820,Z7532,Z2820,Z2820⟩,Z4762⟩,⟨⟨(R Z1200 u85 85),Z6004,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6973 u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3155,Z4956⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4985,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u25 Z1315 25),Z6076,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R u59 Z2205 59),Z7060,(R u59 Z2205 59),(R u59 Z2205 59)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z379,Z5139,Z379,Z379⟩,⟨(R u32 Z1521 32),Z6338,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2348,(R Z7212 u74 74),Z2348,Z2348⟩,Z3506⟩,⟨⟨Z694,Z5430,Z694,Z694⟩,⟨(R (R Z1786 u33 33) u51 51),Z6722,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7408,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3764⟩,⟨⟨(R Z1014 u52 52),Z5746,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2015,Z6868,Z2015,Z2015⟩,⟨(R u50 Z2957 50),Z7598,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4897⟩⟩,⟨⟨⟨Z161,Z5014,Z161,Z161⟩,⟨(R u25 Z1374 25),Z6138,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨(R u48 Z2243 48),Z7091,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3327⟩,⟨⟨(R Z484 u9 9),Z5189,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1559 96),Z6414,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z7258 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3561⟩,⟨⟨Z749,Z5539,Z749,Z749⟩,⟨(R u98 Z1848 98),(R (R Z6752 u74 74) u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7454,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3854⟩,⟨⟨Z1095,Z5849,Z1095,Z1095⟩,⟨(R u48 Z2041 48),(R Z6909 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2997 u114 114),(R Z7656 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4924⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5046,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1430 32),(R (R Z6186 u74 74) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2281 112),Z7137,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3392⟩,⟨⟨Z591,Z5247,Z591,Z591⟩,⟨(R u96 Z1603 96),(R Z6478 u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2433 112),(R Z7308 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3651⟩,⟨⟨Z883,Z5601,Z883,Z883⟩,⟨(R (R Z1922 u69 69) u97 97),Z6784,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7493,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3873⟩,⟨⟨Z1162,Z5966,Z1162,Z1162⟩,⟨Z2084,(R Z6947 u85 85),Z2084,Z2084⟩,⟨Z3115,Z7793,Z3115,Z3115⟩,Z4940⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5072,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u25 Z1477 25),Z6262,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨Z2329,(R Z7184 u74 74),Z2329,Z2329⟩,Z3446⟩,⟨⟨Z648,Z5306,Z648,Z648⟩,⟨(R u96 Z1650 96),Z6618,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2478 112),Z7362,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3704⟩,⟨⟨Z941,Z5684,Z941,Z941⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6811,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2835,Z7539,Z2835,Z2835⟩,Z4779⟩,⟨⟨(R u32 Z1216 32),Z6026,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2146,Z7001,Z2146,Z2146⟩,(R Z3179 u54 54),Z4967⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4995,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1333,(R Z6102 u74 74),Z1333,Z1333⟩,⟨Z2217,Z7067,Z2217,Z2217⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z405,Z5145,Z405,Z405⟩,⟨(R u32 Z1531 32),Z6351,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2352 48),(R Z7219 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3522⟩,⟨⟨(R Z720 u74 74),Z5484,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1796,Z6730,Z1796,Z1796⟩,⟨(R u113 Z2617 113),Z7415,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3821⟩,⟨⟨(R u116 Z1022 116),Z5795,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2019,Z6887,Z2019,Z2019⟩,⟨Z2962,Z7605,Z2962,Z2962⟩,Z4905⟩⟩,⟨⟨⟨(R u67 Z173 67),Z5018,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u59 Z1380 59),Z6156,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u48 Z2253 48),Z7098,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3335⟩,⟨⟨Z522,Z5198,Z522,Z522⟩,⟨(R u32 Z1575 32),Z6434,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,(R Z7269 u74 74),Z2401,Z2401⟩,Z3614⟩,⟨⟨Z772,Z5559,Z772,Z772⟩,⟨Z1871,(R Z6760 u74 74),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7461,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3858⟩,⟨⟨(R Z1121 u54 54),Z5865,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2048 48),Z6917,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u59 Z3009 59),(R Z7663 u85 85),(R u59 Z3009 59),(R u59 Z3009 59)⟩,Z4928⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5057,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),(R Z6202 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3412⟩,⟨⟨Z616,Z5261,Z616,Z616⟩,⟨(R u96 Z1607 96),(R Z6492 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2437 112),Z7316,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3665⟩,⟨⟨(R u50 Z899 50),Z5649,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6792,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2787,Z7500,Z2787,Z2787⟩,Z3877⟩,⟨⟨Z1181,(R Z5982 u85 85),Z1181,Z1181⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6958,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3132,Z7812,Z3132,Z3132⟩,Z4944⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5083,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u25 Z1485 25),Z6290,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2335,(R Z7193 u74 74),Z2335,Z2335⟩,Z3454⟩,⟨⟨(R Z668 u69 69),Z5345,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1654 96),Z6692,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2482 112),Z7374,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3712⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5706,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1989,(R Z6820 u85 85),Z1989,Z1989⟩,⟨Z2839,Z7548,Z2839,Z2839⟩,Z4833⟩,⟨⟨(R u96 Z1229 96),Z6038,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u98 Z2164 98),Z7008,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u118 Z3189 118),Z4971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4977,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u25 Z1255 25),Z6050,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R Z2185 u74 74),(R (R Z7041 u74 74) u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R u59 Z3222 59)⟩,⟨⟨Z356,Z5107,Z356,Z356⟩,⟨(R (R Z1514 u85 85) u89 89),Z6314,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2341,(R Z7201 u74 74),Z2341,Z2341⟩,Z3464⟩,⟨⟨Z677,Z5376,Z677,Z677⟩,⟨(R u98 Z1749 98),Z6713,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2511 113),Z7396,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨(R u67 Z972 67),Z5727,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨Z1996,Z6848,Z1996,Z1996⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7569 u85 85),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z4854⟩⟩,⟨⟨⟨Z141,Z5001,Z141,Z141⟩,⟨(R (R Z1356 u74 74) u89 89),Z6112,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2236 u123 123),Z7078,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3319⟩,⟨⟨Z474,Z5164,Z474,Z474⟩,⟨(R u96 Z1546 96),Z6372,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),(R (R Z7229 u74 74) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3531⟩,⟨⟨Z737,Z5524,Z737,Z737⟩,⟨Z1818,Z6739,Z1818,Z1818⟩,⟨(R u116 Z2671 116),(R Z7425 u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3827⟩,⟨⟨(R u116 Z1035 116),Z5825,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2025,Z6900,Z2025,Z2025⟩,⟨Z2984,Z7615,Z2984,Z2984⟩,Z4911⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5030,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1411 u123 123),(R Z6176 u74 74),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2261 48),Z7106,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3352⟩,⟨⟨(R u67 Z543 67),Z5225,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1580 32),Z6448,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2410 48),(R Z7295 u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3619⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5576,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6766,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2764 118),Z7471,(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3863⟩,⟨⟨(R u118 Z1140 118),Z5872,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2065 112),Z6932,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,(R Z7682 u85 85),Z3052,Z3052⟩,Z4933⟩⟩,⟨⟨⟨Z300,Z5064,Z300,Z300⟩,⟨(R u96 Z1452 96),Z6234,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2313,Z7167,Z2313,Z2313⟩,Z3433⟩,⟨⟨Z628,Z5267,Z628,Z628⟩,⟨(R u32 Z1642 32),Z6588,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),Z7324,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3675⟩,⟨⟨(R Z904 u17 17),Z5661,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u98 Z1957 98),Z6799,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7509 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4746⟩,⟨⟨(R Z1197 u85 85),Z6000,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6967,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3150,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4981,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z6066,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2202,Z7055,Z2202,Z2202⟩,Z3261⟩,⟨⟨Z374,Z5127,Z374,Z374⟩,⟨(R (R Z1518 u85 85) u89 89),Z6324,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2345,(R Z7207 u74 74),Z2345,Z2345⟩,Z3501⟩,⟨⟨Z681,Z5417,Z681,Z681⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6717,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7403,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3761⟩,⟨⟨Z989,Z5743,Z989,Z989⟩,⟨Z2007,Z6860,Z2007,Z2007⟩,⟨(R u113 Z2927 113),(R Z7575 u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4875⟩⟩,⟨⟨⟨Z155,Z5006,Z155,Z155⟩,⟨Z1360,(R Z6124 u85 85),Z1360,Z1360⟩,⟨(R Z2240 u123 123),Z7086,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3324⟩,⟨⟨(R Z480 u9 9),Z5184,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1556 96),Z6392,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),(R (R Z7235 u74 74) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3557⟩,⟨⟨Z742,Z5534,Z742,Z742⟩,⟨(R u98 Z1845 98),(R Z6749 u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7431 u85 85),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3831⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5834,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2029,(R Z6904 u74 74),Z2029,Z2029⟩,⟨(R Z2993 u114 114),Z7631,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4921⟩⟩,⟨⟨⟨Z263,Z5035,Z263,Z263⟩,⟨(R u32 Z1424 32),(R Z6180 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2275 112),(R Z7114 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3384⟩,⟨⟨Z567,Z5240,Z567,Z567⟩,⟨(R u96 Z1600 96),(R Z6462 u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2430 112),Z7304,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3645⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5586,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1918 u97 97),Z6778,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2776 118),Z7487,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3870⟩,⟨⟨Z1155,Z5960,Z1155,Z1155⟩,⟨(R u112 Z2073 112),Z6938,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3105,Z7779,Z3105,Z3105⟩,Z4937⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5069,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1466,(R Z6246 u85 85),Z1466,Z1466⟩,⟨Z2318,(R Z7175 u74 74),Z2318,Z2318⟩,Z3439⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5303,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1646 96),Z6600,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R Z7334 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3699⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5679,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z6806 u85 85),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2832,Z7535,Z2832,Z2832⟩,Z4763⟩,⟨⟨(R u32 Z1203 32),Z6014,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2136,(R Z6974 u85 85),Z2136,Z2136⟩,Z3156,Z4958⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4992,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u25 Z1316 25),Z6086,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2207,Z7061,Z2207,Z2207⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z401,Z5141,Z401,Z401⟩,⟨(R u32 Z1522 32),Z6346,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2349 48),(R Z7214 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3510⟩,⟨⟨Z695,Z5453,Z695,Z695⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6723,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7410,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3776⟩,⟨⟨Z1016,Z5749,Z1016,Z1016⟩,⟨Z2016,Z6882,Z2016,Z2016⟩,⟨Z2958,Z7601,Z2958,Z2958⟩,Z4900⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5015,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u59 (R u25 Z1375 25) 59),Z6140,(R u59 (R u25 Z1375 25) 59),(R u59 (R u25 Z1375 25) 59)⟩,⟨(R u48 Z2247 48),Z7092,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3328⟩,⟨⟨Z512,Z5195,Z512,Z512⟩,⟨(R u96 Z1560 96),Z6416,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R Z7262 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3564⟩,⟨⟨Z761,Z5540,Z761,Z761⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6755 u74 74),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7457,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3855⟩,⟨⟨Z1101,Z5853,Z1101,Z1101⟩,⟨(R u48 Z2044 48),(R Z6910 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),(R Z7657 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4925⟩⟩,⟨⟨⟨Z287,Z5053,Z287,Z287⟩,⟨(R u32 Z1431 32),(R (R Z6187 u74 74) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2285 112),Z7141,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3394⟩,⟨⟨(R Z612 u74 74),Z5250,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1604 96),(R Z6480 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2434 112),Z7311,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3656⟩,⟨⟨(R u50 Z896 50),Z5603,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6785,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7494,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3874⟩,⟨⟨Z1163,Z5968,Z1163,Z1163⟩,⟨(R (R Z2104 u33 33) u57 57),Z6950,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3121,Z7795,Z3121,Z3121⟩,Z4941⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5075,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1481,Z6266,Z1481,Z1481⟩,⟨Z2330,(R Z7187 u74 74),Z2330,Z2330⟩,Z3447⟩,⟨⟨Z654,Z5309,Z654,Z654⟩,⟨(R u96 Z1651 96),Z6640,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2479 112),Z7367,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3706⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5692,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1977,Z6814,Z1977,Z1977⟩,⟨Z2836,Z7542,Z2836,Z2836⟩,Z4814⟩,⟨⟨(R u32 Z1218 32),Z6030,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2158 u34 34),Z7002,(R Z2158 u34 34),(R Z2158 u34 34)⟩,(R Z3180 u54 54),Z4968⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4996,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1348,(R Z6104 u74 74),Z1348,Z1348⟩,⟨Z2219,Z7068,Z2219,Z2219⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z470,Z5146,Z470,Z470⟩,⟨(R u32 Z1532 32),(R Z6354 u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),(R Z7220 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3524⟩,⟨⟨Z721,Z5487,Z721,Z721⟩,⟨(R u67 Z1798 67),(R Z6731 u74 74),(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u116 Z2660 116),Z7416,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3823⟩,⟨⟨(R u116 Z1024 116),Z5810,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2020,Z6888,Z2020,Z2020⟩,⟨Z2965,Z7608,Z2965,Z2965⟩,Z4907⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5019,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R Z1407 u89 89),Z6168,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u48 Z2254 48),Z7099,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3337⟩,⟨⟨Z531,Z5203,Z531,Z531⟩,⟨(R u32 Z1576 32),Z6436,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),(R Z7271 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3615⟩,⟨⟨Z773,Z5563,Z773,Z773⟩,⟨Z1873,(R Z6761 u74 74),Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7464,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3859⟩,⟨⟨Z1133,Z5867,Z1133,Z1133⟩,⟨(R u48 Z2050 48),Z6919,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u59 Z3018 59),(R Z7664 u85 85),(R u59 Z3018 59),(R u59 Z3018 59)⟩,Z4929⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5058,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1445 96),(R Z6203 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2305,Z7151,Z2305,Z2305⟩,Z3417⟩,⟨⟨(R Z617 u74 74),Z5263,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1608 96),Z6570,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2457 48),Z7317,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3666⟩,⟨⟨Z900,Z5655,Z900,Z900⟩,⟨(R u98 Z1951 98),Z6793,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2795,(R Z7503 u85 85),Z2795,Z2795⟩,Z3878⟩,⟨⟨Z1192,(R Z5984 u85 85),Z1192,Z1192⟩,⟨Z2110,(R Z6959 u85 85),Z2110,Z2110⟩,⟨Z3137,Z7814,Z3137,Z3137⟩,Z4945⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5091,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1486,Z6294,Z1486,Z1486⟩,⟨Z2337,(R Z7194 u74 74),Z2337,Z2337⟩,Z3455⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5353,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6700,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2483 112),Z7376,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3715⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5707,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1990,(R Z6821 u85 85),Z1990,Z1990⟩,⟨Z2840,Z7549,Z2840,Z2840⟩,Z4843⟩,⟨⟨(R u96 Z1232 96),Z6040,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u98 Z2167 98),Z7013,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u118 Z3192 118),Z4972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4978,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z6052,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2189,(R Z7044 u74 74),Z2189,Z2189⟩,(R u59 Z3223 59)⟩,⟨⟨Z359,Z5116,Z359,Z359⟩,⟨(R Z1515 u89 89),Z6316,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2342,(R Z7202 u74 74),Z2342,Z2342⟩,Z3467⟩,⟨⟨Z678,Z5379,Z678,Z678⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6714 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),Z7398,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨(R u67 Z979 67),Z5731,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z2001,Z6849,Z2001,Z2001⟩,⟨(R u116 Z2872 116),(R Z7570 u85 85),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z4857⟩⟩,⟨⟨⟨Z152,Z5002,Z152,Z152⟩,⟨(R (R Z1357 u74 74) u89 89),Z6118,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2237,Z7079,Z2237,Z2237⟩,Z3320⟩,⟨⟨Z475,Z5173,Z475,Z475⟩,⟨(R u96 Z1547 96),Z6389,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R (R Z7230 u74 74) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3533⟩,⟨⟨Z739,Z5526,Z739,Z739⟩,⟨Z1825,Z6744,Z1825,Z1825⟩,⟨(R u116 Z2672 116),(R Z7426 u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3828⟩,⟨⟨Z1036,Z5827,Z1036,Z1036⟩,⟨Z2026,(R Z6901 u74 74),Z2026,Z2026⟩,⟨Z2985,Z7617,Z2985,Z2985⟩,Z4913⟩⟩,⟨⟨⟨Z247,Z5031,Z247,Z247⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z6177 u74 74),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u112 Z2269 112),(R Z7109 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3357⟩,⟨⟨Z545,Z5227,Z545,Z545⟩,⟨(R u32 Z1581 32),(R Z6458 u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2411 48),Z7298,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3620⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5580,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1899,(R Z6767 u85 85),Z1899,Z1899⟩,⟨(R u118 Z2768 118),Z7473,(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3866⟩,⟨⟨(R Z1142 u85 85),Z5954,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2067 112),Z6933,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3078 u52 52),(R Z7686 u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4934⟩⟩,⟨⟨⟨Z308,Z5066,Z308,Z308⟩,⟨(R u96 Z1456 96),Z6238,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2314,Z7169,Z2314,Z2314⟩,Z3434⟩,⟨⟨Z634,Z5280,Z634,Z634⟩,⟨(R u96 Z1643 96),Z6590,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),Z7325,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3677⟩,⟨⟨Z920,Z5662,Z920,Z920⟩,⟨(R u118 Z1958 118),Z6802,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2811 u53 53),(R Z7511 u85 85),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z4751⟩,⟨⟨(R Z1198 u85 85),Z6001,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6968,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3152,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4983,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1307,Z6068,Z1307,Z1307⟩,⟨(R u59 Z2203 59),(R Z7056 u85 85),(R u59 Z2203 59),(R u59 Z2203 59)⟩,(R Z3262 u123 123)⟩,⟨⟨Z377,Z5132,Z377,Z377⟩,⟨Z1519,Z6334,Z1519,Z1519⟩,⟨Z2346,(R Z7208 u74 74),Z2346,Z2346⟩,Z3503⟩,⟨⟨Z692,Z5423,Z692,Z692⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6718,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z7404,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩,Z3762⟩,⟨⟨Z992,Z5744,Z992,Z992⟩,⟨Z2010,Z6865,Z2010,Z2010⟩,⟨(R u113 Z2936 113),(R Z7577 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4884⟩⟩,⟨⟨⟨Z158,Z5007,Z158,Z158⟩,⟨(R u25 Z1363 25),Z6134,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨(R Z2241 u123 123),Z7087,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3325⟩,⟨⟨(R Z481 u9 9),Z5185,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1557 96),(R Z6402 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3559⟩,⟨⟨Z747,Z5537,Z747,Z747⟩,⟨(R u98 Z1846 98),(R Z6750 u74 74),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7433 u85 85),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3832⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5836,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2038 48),(R (R Z6905 u74 74) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2994 u114 114),(R Z7652 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4922⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5036,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u32 Z1425 32),(R Z6182 u74 74),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2279 112),(R Z7115 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3385⟩,⟨⟨Z588,Z5241,Z588,Z588⟩,⟨(R u96 Z1601 96),(R Z6464 u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2431 112),Z7306,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3647⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5592,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6779,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u118 Z2780 118),(R Z7489 u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3871⟩,⟨⟨Z1160,(R Z5962 u74 74),Z1160,Z1160⟩,⟨(R u112 Z2076 112),Z6943,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3108,Z7781,Z3108,Z3108⟩,Z4938⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5070,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u25 Z1471 25),(R Z6248 u85 85),(R u25 Z1471 25),(R u25 Z1471 25)⟩,⟨Z2326,(R (R Z7176 u74 74) u85 85),Z2326,Z2326⟩,Z3443⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5304,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1647 96),Z6614,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z7335 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3701⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5681,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6809,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2833,Z7536,Z2833,Z2833⟩,Z4772⟩,⟨⟨(R u32 Z1209 32),Z6016,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2140,(R Z6975 u85 85),Z2140,Z2140⟩,Z3157,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4993,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u25 Z1317 25),Z6088,(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨(R u59 Z2208 59),Z7064,(R u59 Z2208 59),(R u59 Z2208 59)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z403,Z5143,Z403,Z403⟩,⟨(R u32 Z1523 32),Z6348,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2350 48),(R (R Z7215 u74 74) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3519⟩,⟨⟨Z697,Z5459,Z697,Z697⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6724,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2613 113),(R Z7411 u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3780⟩,⟨⟨Z1017,Z5785,Z1017,Z1017⟩,⟨Z2017,(R Z6884 u74 74),Z2017,Z2017⟩,⟨Z2959,Z7602,Z2959,Z2959⟩,Z4903⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5016,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u59 (R u25 Z1376 25) 59),Z6144,(R u59 (R u25 Z1376 25) 59),(R u59 (R u25 Z1376 25) 59)⟩,⟨(R u48 Z2248 48),Z7094,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3331⟩,⟨⟨Z518,Z5196,Z518,Z518⟩,⟨(R u96 Z1561 96),Z6418,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2389 112),(R Z7264 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨Z765,Z5541,Z765,Z765⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6756 u74 74),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7458,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3856⟩,⟨⟨Z1116,Z5859,Z1116,Z1116⟩,⟨(R u48 Z2045 48),(R Z6913 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u59 Z3005 59),(R Z7659 u85 85),(R u59 Z3005 59),(R u59 Z3005 59)⟩,Z4926⟩⟩,⟨⟨⟨Z289,Z5055,Z289,Z289⟩,⟨(R u32 Z1432 32),(R (R Z6188 u74 74) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2286 112),Z7142,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3395⟩,⟨⟨(R Z613 u74 74),Z5252,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1605 96),(R Z6482 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2435 112),Z7312,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3658⟩,⟨⟨Z897,Z5624,Z897,Z897⟩,⟨Z1924,Z6786,Z1924,Z1924⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7497,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3875⟩,⟨⟨Z1164,Z5978,Z1164,Z1164⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6951,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7800,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4942⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5077,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u25 Z1483 25),Z6280,(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨Z2332,(R Z7188 u74 74),Z2332,Z2332⟩,Z3451⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5312,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1652 96),Z6642,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2480 112),Z7369,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3708⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5702,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1978,Z6815,Z1978,Z1978⟩,⟨Z2837,Z7543,Z2837,Z2837⟩,Z4818⟩,⟨⟨(R u32 Z1219 32),(R Z6034 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2159,Z7005,Z2159,Z2159⟩,Z3181,Z4969⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4997,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1351,Z6106,Z1351,Z1351⟩,⟨Z2226,Z7069,Z2226,Z2226⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z471,Z5147,Z471,Z471⟩,⟨(R u32 Z1533 32),Z6366,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),(R Z7223 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3525⟩,⟨⟨(R Z723 u74 74),Z5505,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u67 Z1800 67),Z6732,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u116 Z2661 116),Z7419,(R u116 Z2661 116),(R u116 Z2661 116)⟩,Z3824⟩,⟨⟨(R u116 Z1028 116),Z5813,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2021,Z6892,Z2021,Z2021⟩,⟨(R u50 Z2966 50),Z7609,(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4908⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5020,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R (R Z1408 u89 89) u123 123),(R Z6170 u74 74),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2255 48),Z7100,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3339⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5211,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z6438,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),(R Z7291 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3616⟩,⟨⟨Z775,Z5564,Z775,Z775⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6763 u74 74),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2719 113),Z7465,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3860⟩,⟨⟨(R u118 Z1134 118),Z5868,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2058 112),(R Z6920 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R Z7666 u85 85),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩,Z4930⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5060,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1446 96),(R Z6204 u74 74),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2306,Z7154,Z2306,Z2306⟩,Z3424⟩,⟨⟨Z618,Z5264,Z618,Z618⟩,⟨(R u32 Z1629 32),Z6572,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),Z7319,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3668⟩,⟨⟨(R u50 Z901 50),Z5657,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1954,(R Z6794 u85 85),Z1954,Z1954⟩,⟨Z2796,(R Z7504 u85 85),Z2796,Z2796⟩,Z3880⟩,⟨⟨Z1193,Z5994,Z1193,Z1193⟩,⟨Z2115,Z6962,Z2115,Z2115⟩,⟨Z3138,Z7816,Z3138,Z3138⟩,Z4946⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5096,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1502,Z6298,Z1502,Z1502⟩,⟨Z2338,(R Z7195 u74 74),Z2338,Z2338⟩,Z3456⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5362,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1656 96),Z6706,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2484 112),Z7379,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3733⟩,⟨⟨Z967,Z5712,Z967,Z967⟩,⟨Z1992,(R Z6822 u85 85),Z1992,Z1992⟩,⟨(R (R Z2861 u52 52) u54 54),Z7551,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,Z4844⟩,⟨⟨(R u96 Z1238 96),Z6042,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u98 Z2170 98),Z7031,(R u98 Z2170 98),(R u98 Z2170 98)⟩,(R u118 Z3202 118),Z4973⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25060 ok25060)
