import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s32020 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 8855355973274968883224) (lf 9076689894855773044786) (lf 1204359)) (node (lf 11142328850567662002190) (lf 9372062994310682837068) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1728595) (lf 74768267247624) (lf 1728595) (lf 1728595)) (node (lf 68727732019261) (lf 945840589646282772) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 113810124972175) (lf 8855419025868775440412) (lf 113810124972175) (lf 113810124972175)) (node (lf 65424633258007) (lf 141296639574028) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564368585) (lf 891787497976676360) (lf 14564368585) (lf 14564368585)) (node (lf 3359023) (lf 8188166164) (lf 3359023) (lf 3359023))) (node (node (lf 120409073885339) (lf 8855220874082240544808) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091067) (lf 141298384551958) (lf 16980091067) (lf 16980091067)) (node (lf 761945) (lf 8560036924712169029644) (lf 761945) (lf 761945)) (node (lf 9371648630159615164432) (lf 738675006250450970) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 29689901285415) (lf 9298086853637220974644) (lf 29689901285415) (lf 29689901285415)) (node (lf 117661570236615) (lf 1157559257941311558) (lf 117661570236615) (lf 117661570236615)) (node (lf 2007157) (lf 9076491716680959082510) (lf 2007157) (lf 2007157)) (node (lf 7527028270378879615000) (lf 9002812838871671652388) (lf 7527028270378879615000) (lf 7527028270378879615000)))) (node (node (node (lf 1677860873) (lf 9371909843336049639448) (lf 945864778902487110) (lf 1677860873)) (node (lf 11879702701) (lf 9372026969911710318676) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 747672307484508168) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 115457138711704186097745982) (lf 1107975676205760532) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 82209907429036952849072136) (lf 6862963501421172195358) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 1098966829160628236) (lf 1515577) (lf 1515577)) (node (lf 122060556427474) (lf 1098953084057321480) (lf 122060556427474) (lf 122060556427474)) (node (lf 3391821) (lf 747687700647411734) (lf 3391821) (lf 3391821))) (node (node (lf 85837127663781805736280076) (lf 9371864816135868874792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 1157540563290570778) (lf 8523341855) (lf 8523341855)) (node (lf 1777825) (lf 945832893065281548) (lf 1777825) (lf 1777825)) (node (lf 7527109330774125920272) (lf 8560090975604278968346) (lf 7527109330774125920272) (lf 7527109330774125920272))) (node (node (lf 26940786663433) (lf 9371873831031705026614) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 141301338030162) (lf 14027399305) (lf 14027399305)) (node (lf 138554908508340) (lf 9076545759876487626766) (lf 138554908508340) (lf 138554908508340)) (node (lf 6641611576436974796824) (lf 945846088949710884) (lf 6641611576436974796824) (lf 6641611576436974796824)))) (node (node (node (lf 110512261243017) (lf 7895918118056491204636) (lf 1044950570459005010) (lf 110512261243017)) (node (lf 100617462112403) (lf 9372063002007264231514) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426781003847) (lf 693629116787933192) (lf 65426781003847) (lf 65426781003847)) (node (lf 3416479) (lf 97863783038996) (lf 3416479) (lf 3416479))) (node (node (lf 5704491029) (lf 9371765731446508404766) (lf 5704491029) (lf 5704491029)) (node (lf 12416524441) (lf 1157559254183215118) (lf 12416524441) (lf 12416524441)) (node (lf 8389369885) (lf 76970780164108) (lf 8389369885) (lf 8389369885)) (node (lf 3457393) (lf 91266847391766) (lf 3457393) (lf 3457393))) (node (node (lf 52228882882575) (lf 8043699245025388494892) (lf 52228882882575) (lf 52228882882575)) (node (lf 96718788214909369626001440) (lf 141298250907684) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136904835670185) (lf 738668406630416398) (lf 136904835670185) (lf 136904835670185)) (node (lf 6641530511643681980440) (lf 84669777920026) (lf 6641530511643681980440) (lf 6641530511643681980440))) (node (node (lf 101716168319113) (lf 9371864826031473524794) (lf 101716168319113) (lf 101716168319113)) (node (lf 120960239378572) (lf 1157560360539963508) (lf 120960239378572) (lf 120960239378572)) (node (lf 1144050661371592886) (lf 78072573935630) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7822230218754297856024) (lf 801731998103519270) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 112711552966797) (lf 8043600157037493141532) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025331) (lf 738678858701897736) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108004270019068102) (lf 7748380183268449107976) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3522841) (lf 7382581268) (lf 3522841) (lf 3522841))) (node (node (lf 118757994471560) (lf 7896134291938117009438) (lf 118757994471560) (lf 118757994471560)) (node (lf 12550824091) (lf 108862456250388) (lf 12550824091) (lf 12550824091)) (node (lf 8523604047) (lf 1107962482066112524) (lf 8523604047) (lf 8523604047)) (node (lf 3539325) (lf 7382581270) (lf 3539325) (lf 3539325))) (node (node (lf 270361) (lf 9371864819434403758126) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 141299190153266) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129856700463) (lf 78070291808270) (lf 62129856700463) (lf 62129856700463)) (node (lf 7379409281792660979736) (lf 84670583521306) (lf 7379409281792660979736) (lf 7379409281792660979736))) (node (node (lf 11068316686594672459788) (lf 9371864833728054919240) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465169) (lf 630578722004631560) (lf 5436465169) (lf 5436465169)) (node (lf 136905641238745) (lf 91262015422484) (lf 136905641238745) (lf 136905641238745)) (node (lf 7600896311467144855576) (lf 1107976775717699622) (lf 7600896311467144855576) (lf 7600896311467144855576))))) (node (node (node (node (lf 303113) (lf 8043708241229526974488) (lf 97863783235634) (lf 303113)) (node (lf 11745419407) (lf 9150548944137946316878) (lf 11745419407) (lf 11745419407)) (node (lf 6040485971) (lf 801715503818244104) (lf 6040485971) (lf 6040485971)) (node (lf 114852675792889672121417788) (lf 1098962979258581012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 113811198697607) (lf 9150666010240467468316) (lf 113811198697607) (lf 113811198697607)) (node (lf 135802102669491) (lf 738678858970333196) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564270233) (lf 891787501197901832) (lf 14564270233) (lf 14564270233)) (node (lf 3506491) (lf 135248118464532) (lf 3506491) (lf 3506491))) (node (node (lf 837756402579759250) (lf 7600878305864728363048) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12684992669) (lf 141301337702422) (lf 12684992669) (lf 12684992669)) (node (lf 106390194915959185433296928) (lf 9076545758776975998988) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7526983229984559317008) (lf 738675008666370074) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 100617059377319) (lf 9372080995515052818484) (lf 100617059377319) (lf 100617059377319)) (node (lf 117661570228358) (lf 141302814277706) (lf 117661570228358) (lf 117661570228358)) (node (lf 68727329169461) (lf 738668409180684302) (lf 68727329169461) (lf 68727329169461)) (node (lf 8043537104443686584344) (lf 7748524313849688014884) (lf 8043537104443686584344) (lf 8043537104443686584344)))) (node (node (node (lf 4899151881) (lf 9298239960631389061144) (lf 945864781586907206) (lf 4899151881)) (node (lf 11879686289) (lf 9298140915524447191126) (lf 11879686289) (lf 11879686289)) (node (lf 14832804051) (lf 1044909887320145928) (lf 14832804051) (lf 14832804051)) (node (lf 140754603131070) (lf 91264431472660) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 7674638256168252850316) (lf 7600842271570151194654) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 141296640409612) (lf 3825639449) (lf 3825639449)) (node (lf 120960977617050) (lf 6124958620587021942796) (lf 120960977617050) (lf 120960977617050)) (node (lf 3424597) (lf 945846087204503574) (lf 3424597) (lf 3424597))) (node (node (lf 121508719730843) (lf 8855401018067335692328) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 141297579835418) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 76974001831948) (lf 1908841) (lf 1908841)) (node (lf 9298077826646756917264) (lf 801725404254978074) (lf 9298077826646756917264) (lf 9298077826646756917264))) (node (node (lf 89464347826477860678582280) (lf 9150548930943806783542) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 1157560359734657128) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69827109511223) (lf 7748434229762512535566) (lf 69827109511223) (lf 69827109511223)) (node (lf 7600842268271616311320) (lf 945846089889234980) (lf 7600842268271616311320) (lf 7600842268271616311320)))) (node (node (node (lf 900812294652502150) (lf 9297870667660967264284) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 100067639189650) (lf 9372081028500401651824) (lf 100067639189650) (lf 100067639189650)) (node (lf 65427317907479) (lf 6125057697579801018376) (lf 65427317907479) (lf 65427317907479)) (node (lf 3547567) (lf 97864722563092) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 7822257243650597011486) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 10804707348) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832853149) (lf 76973196083212) (lf 14832853149) (lf 14832853149)) (node (lf 3375481) (lf 97861501337622) (lf 3375481) (lf 3375481))) (node (node (lf 86441664369572614550798350) (lf 9371873825534146887724) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564833) (lf 141298251022372) (lf 1564833) (lf 1564833)) (node (lf 136355079848104) (lf 78070291791886) (lf 136355079848104) (lf 136355079848104)) (node (lf 7600761203478323494936) (lf 945840591391571994) (lf 7600761203478323494936) (lf 7600761203478323494936))) (node (node (lf 8560118009301034123428) (lf 8043735281518988918842) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435743043599) (lf 5239505895649074839560) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 78073513459726) (lf 66528440393833) (lf 66528440393833)) (node (lf 9371756720948718764056) (lf 891803990651093030) (lf 9371756720948718764056) (lf 9371756720948718764056)))) (node (node (node (lf 112161730035853) (lf 8043618171436002656284) (lf 112161730035853) (lf 112161730035853)) (node (lf 134702591025317) (lf 1157540562082611208) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 9002758780282980319240) (lf 5973401685) (lf 5973401685)) (node (lf 3473693) (lf 1044950569250865172) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 9371873817837565493278) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 115459526115348) (lf 4094124077) (lf 4094124077)) (node (lf 14967070927) (lf 9002704739286475030540) (lf 14967070927) (lf 14967070927)) (node (lf 3506559) (lf 1044950569250865174) (lf 3506559) (lf 3506559))) (node (node (lf 1319065) (lf 8043744282121173909550) (lf 1319065) (lf 1319065)) (node (lf 1671368) (lf 141299190448178) (lf 1671368) (lf 1671368)) (node (lf 61580100878382) (lf 1098956382188781582) (lf 61580100878382) (lf 61580100878382)) (node (lf 7895918115857467949080) (lf 7305658340891777351716) (lf 7895918115857467949080) (lf 7895918115857467949080))) (node (node (lf 11879686309) (lf 9150548940839411433544) (lf 11879686309) (lf 11879686309)) (node (lf 5436416017) (lf 639585915219591176) (lf 5436416017) (lf 5436416017)) (node (lf 9445854496202495295672) (lf 115454224023572) (lf 9445854496202495295672) (lf 9445854496202495295672)) (node (lf 9297996766251510611992) (lf 945847188595556390) (lf 9297996766251510611992) (lf 9297996766251510611992))))) (node (node (node (node (lf 9597689991) (lf 9371873814539030609944) (lf 97864722759730) (lf 9597689991)) (node (lf 3288719405) (lf 9150566958536455831630) (lf 3288719405) (lf 3288719405)) (node (lf 120410819158163) (lf 1044909887320129544) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153060609204125884) (lf 801730896981164052) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 927837191354318991) (lf 6346436652957855711262) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968418983) (lf 1157522970164740108) (lf 135801968418983) (lf 135801968418983)) (node (lf 52232909905995) (lf 1107960283043282952) (lf 52232909905995) (lf 52232909905995)) (node (lf 3473729) (lf 891797393312530454) (lf 3473729) (lf 3473729))) (node (node (lf 981886983952621714) (lf 9371765736944066543656) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341815) (lf 17247879190) (lf 4228341815) (lf 4228341815)) (node (lf 2105567) (lf 7748434228663000907788) (lf 2105567) (lf 2105567)) (node (lf 9371657637358869921808) (lf 7305658335394219212826) (lf 9371657637358869921808) (lf 9371657637358869921808))) (node (node (lf 819750800968704134) (lf 9150485880549023481910) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12101532535098593320968) (lf 141303619682378) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 68177573347380) (lf 738668412401909774) (lf 68177573347380) (lf 68177573347380)) (node (lf 9371702677753190219800) (lf 945846087204814884) (lf 9371702677753190219800) (lf 9371702677753190219800)))) (node (node (node (lf 40134926082057) (lf 6346391615862070296604) (lf 1107994368172539974) (lf 40134926082057)) (node (lf 16174686353) (lf 9372026971011221946454) (lf 16174686353) (lf 16174686353)) (node (lf 16443482325) (lf 6051225685288554807304) (lf 16443482325) (lf 16443482325)) (node (lf 1056895) (lf 91266847391764) (lf 1056895) (lf 1056895))) (node (node (lf 14161240211) (lf 7896017198347805163550) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 738678859104550926) (lf 8120639513) (lf 8120639513)) (node (lf 6241869901) (lf 9002650696090946486284) (lf 6241869901) (lf 6241869901)) (node (lf 3440993) (lf 1107975676205760534) (lf 3440993) (lf 3440993))) (node (node (lf 1302559) (lf 9372026945722454507560) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 801730904430362660) (lf 12819226783) (lf 12819226783)) (node (lf 66527500509225) (lf 9002956940865608237068) (lf 66527500509225) (lf 66527500509225)) (node (lf 9371909838938003128336) (lf 891797395863027738) (lf 9371909838938003128336) (lf 9371909838938003128336))) (node (node (lf 92919941079177) (lf 9298140897932261146678) (lf 92919941079177) (lf 92919941079177)) (node (lf 6040420427) (lf 141303619682412) (lf 6040420427) (lf 6040420427)) (node (lf 69277286588470) (lf 9002812826777043746830) (lf 69277286588470) (lf 69277286588470)) (node (lf 8855220865286147522584) (lf 1044925281691566116) (lf 8855220865286147522584) (lf 8855220865286147522584)))) (node (node (node (lf 5167521805) (lf 8043537106642709839900) (lf 5167521805) (lf 5167521805)) (node (lf 29140480991253) (lf 17247862817) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 7748371176069194350600) (lf 135804250415303) (lf 135804250415303)) (node (lf 3440913) (lf 108858899480596) (lf 3440913) (lf 3440913))) (node (node (lf 47282624069655) (lf 9150422816960100646942) (lf 47282624069655) (lf 47282624069655)) (node (lf 11585104751533025091610) (lf 141297579147284) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16980353229) (lf 747674506507763724) (lf 16980353229) (lf 16980353229)) (node (lf 3473785) (lf 945864778902454294) (lf 3473785) (lf 3473785))) (node (node (lf 855771900802187406) (lf 9150566939844758159404) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1548449) (lf 1157540564095877158) (lf 1548449) (lf 1548449)) (node (lf 62129722466349) (lf 1098956382188765198) (lf 62129722466349) (lf 62129722466349)) (node (lf 9150287705672744402968) (lf 945840592331096090) (lf 9150287705672744402968) (lf 9150287705672744402968))) (node (node (lf 8560118009301034107016) (lf 8855419042361449857082) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 122609439662223) (lf 6051162634893771505672) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955258445950943288) (lf 78072708431886) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 7822239225953552613400) (lf 891803993067012134) (lf 7822239225953552613400) (lf 7822239225953552613400)))) (node (node (node (lf 43432789811215) (lf 9371783744745506291740) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098981675520925874) (lf 1157559253780561928) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5973385241) (lf 801715505429102600) (lf 5973385241) (lf 5973385241)) (node (lf 3424553) (lf 1108000964973576212) (lf 3424553) (lf 3424553))) (node (node (lf 50031738740763) (lf 8855419026968287068190) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074909) (lf 10805428244) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 7748371178268217606156) (lf 17114587351) (lf 17114587351)) (node (lf 6420151563962208682000) (lf 127551536955414) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 3557105701) (lf 9150666020136072118318) (lf 3557105701) (lf 3557105701)) (node (lf 47284235075655) (lf 108862456283206) (lf 47284235075655) (lf 47284235075655)) (node (lf 62129722499121) (lf 6125012664882062114830) (lf 62129722499121) (lf 62129722499121)) (node (lf 9297870665461944008728) (lf 9002758795676143108132) (lf 9297870665461944008728) (lf 9297870665461944008728))) (node (node (lf 12684992653) (lf 9372026963314640552008) (lf 12684992653) (lf 12684992653)) (node (lf 16174948559) (lf 6124958618387998687240) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 134148203397140) (lf 69827243499579) (lf 69827243499579)) (node (lf 7822320290746845429784) (lf 9003056034351061729318) (lf 7822320290746845429784) (lf 7822320290746845429784))))) (node (node (node (node (lf 13355835527) (lf 9298113859841822457880) (lf 9003056040948131495986) (lf 13355835527)) (node (lf 7583703085) (lf 9372026966613175435342) (lf 7583703085) (lf 7583703085)) (node (lf 119860996235410) (lf 1107960283042840584) (lf 119860996235410) (lf 119860996235410)) (node (lf 69827243728959) (lf 1044925280483049492) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 26939175854089) (lf 6862945487022662680606) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974287311026) (lf 1157552656979132428) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 67626072629275) (lf 9002956938666584981512) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424585) (lf 84669643309078) (lf 3424585) (lf 3424585))) (node (node (lf 51131384569877) (lf 7896107275837910876200) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228309023) (lf 17247977494) (lf 4228309023) (lf 4228309023)) (node (lf 2105565) (lf 891789699281633292) (lf 2105565) (lf 2105565)) (node (lf 7822230214356251344912) (lf 747682208726433818) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 100067236438150) (lf 8043708257722201391158) (lf 100067236438150) (lf 100067236438150)) (node (lf 13490512009) (lf 141301337915474) (lf 13490512009) (lf 13490512009)) (node (lf 139104664330421) (lf 7748380186566983991310) (lf 139104664330421) (lf 139104664330421)) (node (lf 7600833261072361553944) (lf 1098968476817113124) (lf 7600833261072361553944) (lf 7600833261072361553944)))) (node (node (node (lf 92919001325703) (lf 7379409283991684235292) (lf 134148606820426) (lf 92919001325703)) (node (lf 3624304691) (lf 9150666044325327929434) (lf 3624304691) (lf 3624304691)) (node (lf 48934106587159) (lf 693629114372014088) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105599) (lf 891810587452260372) (lf 2105599) (lf 2105599))) (node (node (lf 29139004497941) (lf 7822239229252087496734) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 1157533965415399438) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 738667307118788620) (lf 8389369941) (lf 8389369941)) (node (lf 3539297) (lf 91264431472662) (lf 3539297) (lf 3539297))) (node (node (lf 34636696870927) (lf 9371765739143089799212) (lf 34636696870927) (lf 34636696870927)) (node (lf 516153) (lf 141298250629156) (lf 516153) (lf 516153)) (node (lf 65977744687144) (lf 76974002126860) (lf 65977744687144) (lf 65977744687144)) (node (lf 5829873772398985314328) (lf 891797396802551834) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 128105521160359) (lf 9372062982216054931510) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249052440094493458444) (lf 141303619682414) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 140204444672183) (lf 891790798927478798) (lf 140204444672183) (lf 140204444672183)) (node (lf 6715425574329711493144) (lf 9076897052742051069988) (lf 6715425574329711493144) (lf 6715425574329711493144)))) (node (node (node (lf 5167620109) (lf 7822230220953321111580) (lf 5167620109) (lf 5167620109)) (node (lf 93089501971846011145191444) (lf 1157503178686709768) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068487) (lf 738665113867026440) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408153) (lf 108859839004692) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107210772) (lf 9150485867354883948574) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107355) (lf 91270269943828) (lf 12685107355) (lf 12685107355)) (node (lf 6376087639) (lf 1044912086343401484) (lf 6376087639) (lf 6376087639)) (node (lf 3391869) (lf 108859839004694) (lf 3391869) (lf 3391869))) (node (node (lf 999903581619609742) (lf 7896026214343152943150) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105529) (lf 1157559255793827878) (lf 2105529) (lf 2105529)) (node (lf 61579966644268) (lf 738668406630432782) (lf 61579966644268) (lf 61579966644268)) (node (lf 6420178589958019465240) (lf 1044919784133427226) (lf 6420178589958019465240) (lf 6420178589958019465240))) (node (node (lf 1532079) (lf 9150666026733141884986) (lf 1532079) (lf 1532079)) (node (lf 122059751022734) (lf 630578719588712456) (lf 122059751022734) (lf 122059751022734)) (node (lf 136905775554793) (lf 1098956382592204814) (lf 136905775554793) (lf 136905775554793)) (node (lf 9150404799263056248856) (lf 1044926379994988582) (lf 9150404799263056248856) (lf 9150404799263056248856)))) (node (node (node (lf 87420906365063) (lf 9298077833243826683932) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772698647) (lf 725157614727577612) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 801715507845021704) (lf 14564384981) (lf 14564384981)) (node (lf 3391789) (lf 1108013059601661972) (lf 3391789) (lf 3391789))) (node (node (lf 102815008792731) (lf 9150666011339979096094) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 10805526548) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 6567788564747913576460) (lf 17114587295) (lf 17114587295)) (node (lf 9371630615761105649680) (lf 135248118464534) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 12080971941) (lf 9371765743541136310324) (lf 12080971941) (lf 12080971941)) (node (lf 118211393167559) (lf 108862456561734) (lf 118211393167559) (lf 118211393167559)) (node (lf 140753663492272) (lf 7748326143371455447054) (lf 140753663492272) (lf 140753663492272)) (node (lf 6641584554839210524696) (lf 801730898591891492) (lf 6641584554839210524696) (lf 6641584554839210524696))) (node (node (lf 1433647) (lf 9371900864724097204300) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 639585921259388936) (lf 14027432081) (lf 14027432081)) (node (lf 69277487677498) (lf 747682203089190932) (lf 69277487677498) (lf 69277487677498)) (node (lf 9150485864056349065240) (lf 891810587720859698) (lf 9150485864056349065240) (lf 9150485864056349065240)))))) (node (node (node (node (node (lf 1196166) (lf 9371864807339775852568) (lf 891810590942085170) (lf 1196166)) (node (lf 11879702695) (lf 9372081008709192351820) (lf 11879702695) (lf 11879702695)) (node (lf 50033618231379) (lf 693629111150739464) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329366109) (lf 1044919782924828692) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 113811198713999) (lf 9150566931048665137180) (lf 113811198713999) (lf 113811198713999)) (node (lf 65425170161687) (lf 88520081457164) (lf 65425170161687) (lf 65425170161687)) (node (lf 16711885013) (lf 7748524298456525225992) (lf 16711885013) (lf 16711885013)) (node (lf 3391797) (lf 135247849963540) (lf 3391797) (lf 3391797))) (node (node (lf 102815008776339) (lf 9150368779262130241576) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685058221) (lf 141299189956630) (lf 12685058221) (lf 12685058221)) (node (lf 1056861) (lf 747674511205515276) (lf 1056861) (lf 1056861)) (node (lf 6715326490739862650896) (lf 7748371185964799000602) (lf 6715326490739862650896) (lf 6715326490739862650896))) (node (node (lf 3087335463) (lf 8855392017465150701620) (lf 3087335463) (lf 3087335463)) (node (lf 963883583378350214) (lf 1157560357452955718) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 68727597867093) (lf 6125057700878335901710) (lf 68727597867093) (lf 68727597867093)) (node (lf 7600815246673852039192) (lf 9076599815166644076580) (lf 7600815246673852039192) (lf 7600815246673852039192)))) (node (node (node (lf 2751602697) (lf 8855419023669752184856) (lf 108859839037510) (lf 2751602697)) (node (lf 11879702697) (lf 9372081013107238862932) (lf 11879702697) (lf 11879702697)) (node (lf 12544308438262711230484) (lf 801715503818260488) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 115457138711701987074490430) (lf 90168141053972) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 82209907429036952849055752) (lf 8043555122140730982430) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 1157559254048997388) (lf 3825655861) (lf 3825655861)) (node (lf 999920078253867162) (lf 1107960283312078856) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3457357) (lf 801730896981164054) (lf 3457357) (lf 3457357))) (node (node (lf 85837127663781805736230924) (lf 7896134297435675148328) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 1157552657918656538) (lf 12819325111) (lf 12819325111)) (node (lf 2105553) (lf 76973062307852) (lf 2105553) (lf 2105553)) (node (lf 8043618164838932889616) (lf 801725403315453978) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 31338833174537) (lf 9371900852629469298742) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638143177) (lf 141302814310504) (lf 15638143177) (lf 15638143177)) (node (lf 1135043461982617780) (lf 747675611656667150) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 6715398552731947221016) (lf 945846089083928612) (lf 6715398552731947221016) (lf 6715398552731947221016)))) (node (node (node (lf 756688309946753158) (lf 8043492070646436053020) (lf 1108000964973805650) (lf 756688309946753158)) (node (lf 102816485367955) (lf 9372081016405773746266) (lf 102816485367955) (lf 102816485367955)) (node (lf 47834326425623) (lf 9002704737087451774984) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 97863917256724) (lf 3449251) (lf 3449251))) (node (node (lf 46732801187861) (lf 7379535385880762466334) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 1157560353694859278) (lf 16711622825) (lf 16711622825)) (node (lf 14832853205) (lf 945832893064839180) (lf 14832853205) (lf 14832853205)) (node (lf 3482023) (lf 1098969576328445974) (lf 3482023) (lf 3482023))) (node (node (lf 52231030431767) (lf 9298077842039919706156) (lf 52231030431767) (lf 52231030431767)) (node (lf 1564861) (lf 141298250924068) (lf 1564861) (lf 1564861)) (node (lf 136355549880520) (lf 747675606019375118) (lf 136355549880520) (lf 136355549880520)) (node (lf 6715317487938654404632) (lf 1098962979258974234) (lf 6715317487938654404632) (lf 6715317487938654404632))) (node (node (lf 128105521160357) (lf 7896134307331279798330) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 141303619731572) (lf 1695823) (lf 1695823)) (node (lf 136356019486902) (lf 78072708153358) (lf 136356019486902) (lf 136356019486902)) (node (lf 7896017195049270280216) (lf 7748434242956652068902) (lf 7896017195049270280216) (lf 7896017195049270280216)))) (node (node (node (lf 94568470151309) (lf 9371765730346996776988) (lf 94568470151309) (lf 94568470151309)) (node (lf 103915996995749) (lf 1157516372826439688) (lf 103915996995749) (lf 103915996995749)) (node (lf 1108007568621101254) (lf 8560036922513145774088) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3375389) (lf 134148203823124) (lf 3375389) (lf 3375389))) (node (node (lf 118759605141657) (lf 8043708244528061857822) (lf 118759605141657) (lf 118759605141657)) (node (lf 855787295844221082) (lf 141300532297748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6375989279) (lf 76974001405964) (lf 6375989279) (lf 6375989279)) (node (lf 3359103) (lf 134148203823126) (lf 3359103) (lf 3359103))) (node (node (lf 270353) (lf 7896134300734210031662) (lf 270353) (lf 270353)) (node (lf 14295867593) (lf 1157540564901183538) (lf 14295867593) (lf 14295867593)) (node (lf 69826438094895) (lf 945833992576483342) (lf 69826438094895) (lf 69826438094895)) (node (lf 7526983234382605828120) (lf 9076897047244492931098) (lf 7526983234382605828120) (lf 7526983234382605828120))) (node (node (lf 11068532859376786243596) (lf 8855365006862502707272) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7583965261) (lf 9002641686692668473352) (lf 7583965261) (lf 7583965261)) (node (lf 9445854497302812360920) (lf 97859890495508) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 7896044216647034552344) (lf 91267652993062) (lf 7896044216647034552344) (lf 7896044216647034552344))))) (node (node (node (node (lf 172045) (lf 8855364980474223640600) (lf 97863917453362) (lf 172045)) (node (lf 12819226767) (lf 9298122896727891165262) (lf 12819226767) (lf 12819226767)) (node (lf 6040502355) (lf 891787497707831304) (lf 6040502355) (lf 6040502355)) (node (lf 114852675792886373586534460) (lf 1107970178647539732) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 783713206245908614) (lf 9298239962830412316700) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669479) (lf 1157515273583230988) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711884953) (lf 945830694042025992) (lf 16711884953) (lf 16711884953)) (node (lf 3375425) (lf 738675003700232214) (lf 3375425) (lf 3375425))) (node (node (lf 981871590655615122) (lf 7896026211044618059816) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980091053) (lf 127554154201110) (lf 16980091053) (lf 16980091053)) (node (lf 1827037) (lf 747674512145039372) (lf 1827037) (lf 1827037)) (node (lf 7600770206279531741200) (lf 9002749782979330211866) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 96218610196615) (lf 8043618185729653817398) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 17247862858) (lf 1646665) (lf 1646665)) (node (lf 68177774944340) (lf 7748371179367729233934) (lf 68177774944340) (lf 68177774944340)) (node (lf 8855193843688383250456) (lf 891802893555384356) (lf 8855193843688383250456) (lf 8855193843688383250456)))) (node (node (node (lf 22541666230281) (lf 9372026936926361485336) (lf 1107994367904038982) (lf 22541666230281)) (node (lf 16174686381) (lf 9371927891819419615318) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206611) (lf 1098953083653898248) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153061708849987774) (lf 945847186716147732) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7674638256168252850312) (lf 8043564129339985739806) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 88520215658510) (lf 8120639541) (lf 8120639541)) (node (lf 122060489244826) (lf 6567680478356856487948) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359067) (lf 1044925280483049494) (lf 3359067) (lf 3359067))) (node (node (lf 990895282853224602) (lf 9150548923247225389096) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292335) (lf 88521021800474) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642313) (lf 8560235083095773691916) (lf 66528037642313) (lf 66528037642313)) (node (lf 9371864802941729341456) (lf 891797393581326362) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 89464347826477860678565896) (lf 9298122883533751631926) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 50033081294923) (lf 127554154348648) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528440148023) (lf 8560090969007209201678) (lf 66528440148023) (lf 66528440148023)) (node (lf 7822203197156533583896) (lf 1044925280886259748) (lf 7822203197156533583896) (lf 7822203197156533583896)))) (node (node (node (lf 900812294652559497) (lf 9371657643955939688476) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 102266662445202) (lf 9372081032898448162936) (lf 102266662445202) (lf 102266662445202)) (node (lf 65426780905495) (lf 6567779555349635563528) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 108856617779220) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 7896044219945569435678) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455804051482) (lf 17247158292) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14832804045) (lf 1098955282677137420) (lf 14832804045) (lf 14832804045)) (node (lf 3408249) (lf 945853783786012694) (lf 3408249) (lf 3408249))) (node (node (lf 86441664369572614550765582) (lf 9371900847131911159852) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105535) (lf 1157522971909570598) (lf 2105535) (lf 2105535)) (node (lf 1117024664621220008) (lf 945833992576466958) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 7895909108658213191704) (lf 945840591525789722) (lf 7895909108658213191704) (lf 7895909108658213191704))) (node (node (lf 8560081976655523119240) (lf 8043744288718243676218) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028197556239) (lf 630578715964833800) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528306077785) (lf 9002956941965119864846) (lf 66528306077785) (lf 66528306077785)) (node (lf 6863008534118911098904) (lf 7748524314949199642662) (lf 6863008534118911098904) (lf 6863008534118911098904)))) (node (node (node (lf 918828892453732493) (lf 8855274910680699322396) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134702859460773) (lf 1157552656710696968) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901719) (lf 9076545756577952743432) (lf 8120901719) (lf 8120901719)) (node (lf 3490077) (lf 115455969345556) (lf 3490077) (lf 3490077))) (node (node (lf 32437673631771) (lf 8043735266125826129950) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 141301337702420) (lf 4094124061) (lf 4094124061)) (node (lf 17114587355) (lf 6125057699778824273932) (lf 17114587355) (lf 17114587355)) (node (lf 3539327) (lf 115456103563286) (lf 3539327) (lf 3539327))) (node (node (lf 1319057) (lf 9150548926545760272430) (lf 1319057) (lf 1319057)) (node (lf 1736904) (lf 1157559256599134258) (lf 1736904) (lf 1736904)) (node (lf 69276682272814) (lf 1107963581577740302) (lf 69276682272814) (lf 69276682272814)) (node (lf 8043492068447412797464) (lf 747687703063347236) (lf 8043492068447412797464) (lf 8043492068447412797464))) (node (node (lf 11879686285) (lf 8855419050058031251528) (lf 11879686285) (lf 11879686285)) (node (lf 7583965201) (lf 639585915353808904) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 127550328324116) (lf 69827377979483) (lf 69827377979483)) (node (lf 9371783742546483036184) (lf 9002956955159259398182) (lf 9371783742546483036184) (lf 9371783742546483036184))))) (node (node (node (node (lf 11208302727) (lf 7896161310237346398232) (lf 8560235103986494619698) (lf 11208302727)) (node (lf 3288719377) (lf 9371927887421373104206) (lf 3288719377) (lf 3288719377)) (node (lf 119861130461395) (lf 74774038609928) (lf 119861130461395) (lf 119861130461395)) (node (lf 140754468700348) (lf 891802890870751252) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 927837191354310790) (lf 6420223629252828135454) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322663) (lf 891801246301208588) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626072694859) (lf 74774978576392) (lf 67626072694859) (lf 67626072694859)) (node (lf 3506497) (lf 84667361607702) (lf 3506497) (lf 3506497))) (node (node (lf 1286173) (lf 8043618178033072422952) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 141303619682326) (lf 4228341791) (lf 4228341791)) (node (lf 1826977) (lf 801717706868277260) (lf 1826977) (lf 1826977)) (node (lf 7895963147455695224848) (lf 747682205505208346) (lf 7895963147455695224848) (lf 7895963147455695224848))) (node (node (lf 100067236446375) (lf 9371846809433940754486) (lf 100067236446375) (lf 100067236446375)) (node (lf 14027399367) (lf 141303753916490) (lf 14027399367) (lf 14027399367)) (node (lf 139104933028053) (lf 6567788565847425204238) (lf 139104933028053) (lf 139104933028053)) (node (lf 6420241640352802766872) (lf 1044925280483360804) (lf 6420241640352802766872) (lf 6420241640352802766872)))) (node (node (node (lf 84122371432583) (lf 6641539521041959993372) (lf 1108000964973576266) (lf 84122371432583)) (node (lf 1466419) (lf 9298276023513268551766) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716114) (lf 6125012661583527231496) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1056893) (lf 1098969576328445972) (lf 1056893) (lf 1056893))) (node (node (lf 14161436819) (lf 8043591150937750011934) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 1157516373229092878) (lf 12416639157) (lf 12416639157)) (node (lf 8389369947) (lf 639588121087950860) (lf 8389369947) (lf 8389369947)) (node (lf 3473761) (lf 90168141053974) (lf 3473761) (lf 3473761))) (node (node (lf 17044242358287) (lf 9372062974519473537064) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325167) (lf 891802896977936420) (lf 17114325167) (lf 17114325167)) (node (lf 65978214719560) (lf 9076743917160580661260) (lf 65978214719560) (lf 65978214719560)) (node (lf 9372026932528314974224) (lf 891797395997245466) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 128104447402149) (lf 9150666024534118629430) (lf 128104447402149) (lf 128104447402149)) (node (lf 6040436811) (lf 141303753916524) (lf 6040436811) (lf 6040436811)) (node (lf 65978684325942) (lf 9076599803072016171022) (lf 65978684325942) (lf 65978684325942)) (node (lf 9150368770466037219352) (lf 1098968476817408036) (lf 9150368770466037219352) (lf 9150368770466037219352)))) (node (node (node (lf 24740957921293) (lf 8043555121041219354652) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 10805583994) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631495) (lf 738665113061720072) (lf 122609976631495) (lf 122609976631495)) (node (lf 3457297) (lf 108859033698324) (lf 3457297) (lf 3457297))) (node (node (lf 47282624118807) (lf 9297996769550045495326) (lf 47282624118807) (lf 47282624118807)) (node (lf 11585104750433446281242) (lf 90170758299668) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832738461) (lf 801717702841516044) (lf 14832738461) (lf 14832738461)) (node (lf 3506553) (lf 108858899480598) (lf 3506553) (lf 3506553))) (node (node (lf 999887088878043278) (lf 9298140892434703007788) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105533) (lf 1157552658723962918) (lf 2105533) (lf 2105533)) (node (lf 68726792233005) (lf 1107963581577723918) (lf 68726792233005) (lf 68726792233005)) (node (lf 9371648634557661675544) (lf 1044919783328120858) (lf 9371648634557661675544) (lf 9371648634557661675544))) (node (node (lf 12550791341) (lf 9150566947541339553850) (lf 12550791341) (lf 12550791341)) (node (lf 122059751022790) (lf 6124949611188743929864) (lf 122059751022790) (lf 122059751022790)) (node (lf 113643749955258445950812216) (lf 1098956382189486094) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 7896026202248525037592) (lf 9002902911963730853926) (lf 7896026202248525037592) (lf 7896026202248525037592)))) (node (node (node (lf 43433863553039) (lf 8043681221830785957916) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 1157560353292206088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8120901705) (lf 7748434226463977652232) (lf 8120901705) (lf 8120901705)) (node (lf 3457321) (lf 115456908869652) (lf 3457321) (lf 3457321))) (node (node (lf 31887850700827) (lf 9150566932148176764958) (lf 31887850700827) (lf 31887850700827)) (node (lf 8389107765) (lf 17247879188) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 738667312084975628) (lf 14967038111) (lf 14967038111)) (node (lf 7600743184681767469072) (lf 8188166166) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 99517413531813) (lf 9372026949020989390894) (lf 99517413531813) (lf 99517413531813)) (node (lf 5235081287) (lf 141300532330566) (lf 5235081287) (lf 5235081287)) (node (lf 111225898279995991730552880) (lf 6567734522651896659982) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 9371657641756916432920) (lf 9076545771971115532324) (lf 9371657641756916432920) (lf 9371657641756916432920))) (node (node (lf 97318390243469) (lf 9372062992111659581512) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 6567680476157833232392) (lf 14027448465) (lf 14027448465)) (node (lf 69277555056730) (lf 135247849242644) (lf 69277555056730) (lf 69277555056730)) (node (lf 7896107267041817853976) (lf 1098969576329035814) (lf 7896107267041817853976) (lf 7896107267041817853976))))) (node (node (node (node (lf 13356032135) (lf 9371900836136794882072) (lf 9076843017243103920178) (lf 13356032135)) (node (lf 3288670225) (lf 9372062995410194464846) (lf 3288670225) (lf 3288670225)) (node (lf 119861130453138) (lf 74774978134024) (lf 119861130453138) (lf 119861130453138)) (node (lf 69826975227999) (lf 90167201529876) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 44531361898505) (lf 7379454321087469649950) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986675685277862) (lf 88520082161676) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357961242) (lf 9076743914961557405704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457353) (lf 84669777526806) (lf 3457353) (lf 3457353))) (node (node (lf 85835946946058649289785356) (lf 9150485872852442087464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8523341879) (lf 738678859909857306) (lf 8523341879) (lf 8523341879)) (node (lf 1810593) (lf 9002902897670079692812) (lf 1810593) (lf 1810593)) (node (lf 7896026197850478526480) (lf 7305712378589747757082) (lf 7896026197850478526480) (lf 7896026197850478526480))) (node (node (lf 1384489) (lf 8855364996966898057270) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 141301337931858) (lf 128107668906183) (lf 128107668906183)) (node (lf 138555110105300) (lf 747675610717143054) (lf 138555110105300) (lf 138555110105300)) (node (lf 7895981166252251250712) (lf 1107975676206071844) (lf 7895981166252251250712) (lf 7895981166252251250712)))) (node (node (node (lf 110512261111943) (lf 7526983236581629083676) (lf 135248118464586) (lf 110512261111943)) (node (lf 3892740147) (lf 9298239996915272777818) (lf 3892740147) (lf 3892740147)) (node (lf 48934106488855) (lf 7748326140072920563720) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105597) (lf 97861501337620) (lf 2105597) (lf 2105597))) (node (node (lf 46731190542357) (lf 7896026205547059920926) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 141296774234126) (lf 12416622761) (lf 12416622761)) (node (lf 6241820701) (lf 747674506507747340) (lf 6241820701) (lf 6241820701)) (node (lf 3375473) (lf 945847186716147734) (lf 3375473) (lf 3375473))) (node (node (lf 52228882915343) (lf 7527109346167288709164) (lf 52228882915343) (lf 52228882915343)) (node (lf 516145) (lf 945846087204503585) (lf 516145) (lf 516145)) (node (lf 136905372803273) (lf 1098955283080577036) (lf 136905372803273) (lf 136905372803273)) (node (lf 6198808653873847435288) (lf 945840589646675994) (lf 6198808653873847435288) (lf 6198808653873847435288))) (node (node (lf 128104447402121) (lf 9372080996614564446262) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285802504204) (lf 141303753916526) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136905775308983) (lf 9002902898769591320590) (lf 136905775308983) (lf 136905775308983)) (node (lf 7379508360984463310872) (lf 1098968477220110372) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 95118293082253) (lf 8043591149838238384156) (lf 95118293082253) (lf 95118293082253)) (node (lf 93091568025198314593337364) (lf 88519813005320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 6567788562548890320904) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3424537) (lf 115454224449556) (lf 3424537) (lf 3424537))) (node (node (lf 84628054252200188107210760) (lf 9371846796239801221150) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325107) (lf 141298384551956) (lf 12819325107) (lf 12819325107)) (node (lf 8523604059) (lf 76973061881868) (lf 8523604059) (lf 8523604059)) (node (lf 3416479) (lf 115454224449558) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 9150404811357684154414) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 1157560355305472038) (lf 1450145) (lf 1450145)) (node (lf 68177036410924) (lf 747675606019391502) (lf 68177036410924) (lf 68177036410924)) (node (lf 6641539518842936737816) (lf 84669778198554) (lf 6641539518842936737816) (lf 6641539518842936737816))) (node (node (lf 12483674284) (lf 9298239979323086733370) (lf 12483674284) (lf 12483674284)) (node (lf 999913480378695822) (lf 7748263089678137262088) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 136905775554745) (lf 1107963581846962190) (lf 136905775554745) (lf 136905775554745)) (node (lf 9297978751853001097240) (lf 91266713468966) (lf 9297978751853001097240) (lf 9297978751853001097240)))) (node (node (node (lf 96216999387271) (lf 9371864809538799108124) (lf 96216999387271) (lf 96216999387271)) (node (lf 34638307680295) (lf 1157503178955145228) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384969) (lf 9002812823478508863496) (lf 14564384969) (lf 14564384969)) (node (lf 3440941) (lf 127551536955412) (lf 3440941) (lf 3440941))) (node (node (lf 120407194837147) (lf 9372026940224896368670) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107381) (lf 17247977492) (lf 12685107381) (lf 12685107381)) (node (lf 9371950412022486253726) (lf 7305658327697637818380) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 5829873768000938803216) (lf 6125057707475405668378) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 12081004709) (lf 8043618184630142189620) (lf 12081004709) (lf 12081004709)) (node (lf 113812943986823) (lf 141300532609094) (lf 113812943986823) (lf 113812943986823)) (node (lf 140753663295664) (lf 693632415188598798) (lf 140753663295664) (lf 140753663295664)) (node (lf 6715371531134182948888) (lf 7748434241857140441124) (lf 6715371531134182948888) (lf 6715371531134182948888))) (node (node (lf 61026184060967) (lf 9371927886321861476428) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948553) (lf 9002650693891923230728) (lf 16174948553) (lf 16174948553)) (node (lf 2072701) (lf 801725399422943252) (lf 2072701) (lf 2072701)) (node (lf 9298059816646293913624) (lf 8560181060790966075442) (lf 9298059816646293913624) (lf 9298059816646293913624)))))) (node (node (node (node (node (lf 106505) (lf 7822347312344609701912) (lf 945853783786209330) (lf 106505)) (node (lf 11879702671) (lf 8043744299713359953998) (lf 11879702671) (lf 11879702671)) (node (lf 49483795300435) (lf 738665108095533064) (lf 49483795300435) (lf 49483795300435)) (node (lf 68727329366077) (lf 84669643309076) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 96217938911367) (lf 9298140883638609985564) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 141296639590412) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 8560181037701221892104) (lf 14564368537) (lf 14564368537)) (node (lf 3424565) (lf 8188182548) (lf 3424565) (lf 3424565))) (node (node (lf 120407194820755) (lf 7379508369780556333096) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685058205) (lf 141300532297750) (lf 12685058205) (lf 12685058205)) (node (lf 1056857) (lf 747674511339733004) (lf 1056857) (lf 1056857)) (node (lf 6862900443329807499280) (lf 8560027925209495666714) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 3624206375) (lf 9298113875234985246772) (lf 3624206375) (lf 3624206375)) (node (lf 113263121064070) (lf 141300532723782) (lf 113263121064070) (lf 113263121064070)) (node (lf 68727597867061) (lf 6567779558648170446862) (lf 68727597867061) (lf 68727597867061)) (node (lf 7822176175558769311768) (lf 801730901813116964) (lf 7822176175558769311768) (lf 7822176175558769311768)))) (node (node (node (lf 4899086345) (lf 9371927857734559154200) (lf 945864780647383110) (lf 4899086345)) (node (lf 16174686383) (lf 8855419057754612645974) (lf 16174686383) (lf 16174686383)) (node (lf 14564368595) (lf 74771756924936) (lf 14564368595) (lf 14564368595)) (node (lf 140204310257855) (lf 801731996492808212) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 79724190736521) (lf 9371720695450234617886) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 1107974028415385612) (lf 3825655833) (lf 3825655833)) (node (lf 999920078253867162) (lf 639588114242846732) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490125) (lf 891802890870751254) (lf 3490125) (lf 3490125))) (node (node (lf 103914386186381) (lf 8855364989270316662824) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 88521021685786) (lf 12819325103) (lf 12819325103)) (node (lf 1712289) (lf 1098955282677579788) (lf 1712289) (lf 1712289)) (node (lf 9150485859658302554128) (lf 801725403449671706) (lf 9150485859658302554128) (lf 9150485859658302554128))) (node (node (lf 57727112241161) (lf 8043744286519220420662) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 141302814326888) (lf 14564270217) (lf 14564270217)) (node (lf 2023543) (lf 7305712371992677990414) (lf 2023543) (lf 2023543)) (node (lf 6862972505321892069400) (lf 9002956954059747770404) (lf 6862972505321892069400) (lf 6862972505321892069400)))) (node (node (node (lf 900803498022609030) (lf 8855148809891132719132) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 102816619585683) (lf 9298276037806919712880) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003799) (lf 9076491713382424199176) (lf 65426781003799) (lf 65426781003799)) (node (lf 3482023) (lf 1098976173398310932) (lf 3482023) (lf 3482023))) (node (node (lf 378330957880688661) (lf 7527109338470707314718) (lf 378330957880688661) (lf 378330957880688661)) (node (lf 16711622809) (lf 88520216494094) (lf 16711622809) (lf 16711622809)) (node (lf 14832853197) (lf 1044912086343385100) (lf 14832853197) (lf 14832853197)) (node (lf 3506545) (lf 91267652698134) (lf 3506545) (lf 3506545))) (node (node (lf 86441664234464075638292494) (lf 9371864818334892130348) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564857) (lf 1157559255659610148) (lf 1564857) (lf 1564857)) (node (lf 136355549880488) (lf 801718802353127438) (lf 136355549880488) (lf 136355549880488)) (node (lf 6862891440528599253016) (lf 1107970178647932954) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 128104447385737) (lf 8043708259921224646714) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535523139655) (lf 135250735743094) (lf 44535523139655) (lf 44535523139655)) (node (lf 139654554370230) (lf 1098956382189207566) (lf 139654554370230) (lf 139654554370230)) (node (lf 8043591147639215128600) (lf 8560090982201348735014) (lf 8043591147639215128600) (lf 8043591147639215128600)))) (node (node (node (lf 112160656195725) (lf 7379535384781250838556) (lf 112160656195725) (lf 112160656195725)) (node (lf 134702859460787) (lf 1157533965012746248) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553951430) (lf 747672312182259720) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3391773) (lf 135247849668628) (lf 3391773) (lf 3391773))) (node (node (lf 972878685320454280) (lf 8855364983772758523934) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548349) (lf 10805133332) (lf 1548349) (lf 1548349)) (node (lf 8523603999) (lf 6125012663782550487052) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 135247849668630) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 8043708253324154880046) (lf 1319071) (lf 1319071)) (node (lf 14228750536) (lf 1157552659529269298) (lf 14228750536) (lf 14228750536)) (node (lf 69276749652046) (lf 78072573509646) (lf 69276749652046) (lf 69276749652046)) (node (lf 7600770210677578252312) (lf 1107970178916728858) (lf 7600770210677578252312) (lf 7600770210677578252312))) (node (node (lf 11068532865974057410572) (lf 9150512912042392404040) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436448785) (lf 9076428662987640897544) (lf 5436448785) (lf 5436448785)) (node (lf 9445854497302812229816) (lf 108856348950548) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 8043618169236979400728) (lf 8560235097389424853030) (lf 8043618169236979400728) (lf 8043618169236979400728))))) (node (node (node (node (lf 303117) (lf 9150512885654113337368) (lf 1098976173398507570) (lf 303117)) (node (lf 105015105872015) (lf 9371909873022863589454) (lf 105015105872015) (lf 105015105872015)) (node (lf 120410953392339) (lf 74771756908552) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754468896988) (lf 84670582833172) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 927828394321764486) (lf 9372026939125384740892) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105015642841255) (lf 747686058225090572) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 74774173270024) (lf 1794139) (lf 1794139)) (node (lf 3408193) (lf 747682203089190934) (lf 3408193) (lf 3408193))) (node (node (lf 981886983952629915) (lf 8855256902879259574312) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091037) (lf 141302814277654) (lf 16980091037) (lf 16980091037)) (node (lf 1827033) (lf 7305712370893166362636) (lf 1827033) (lf 1827033)) (node (lf 7895918111459421437968) (lf 9076536759274302636058) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 100616656707719) (lf 9297996782744185028662) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 10805428298) (lf 57729796874311) (lf 57729796874311)) (node (lf 68177774944308) (lf 738668411596603406) (lf 68177774944308) (lf 68177774944308)) (node (lf 9150341748868272947224) (lf 9076689887159191650340) (lf 9150341748868272947224) (lf 9150341748868272947224)))) (node (node (node (lf 40133852274697) (lf 9372062965723380514840) (lf 9076897071433748742214) (lf 40133852274697)) (node (lf 11879653521) (lf 9150666042126304673878) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 1107960283042856968) (lf 16443416787) (lf 16443416787)) (node (lf 140754602934462) (lf 1044926379994693652) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 7674638256168252833928) (lf 6715425577628246376478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 141296773791758) (lf 3825541145) (lf 3825541145)) (node (lf 1810525) (lf 7748272099076415275020) (lf 1810525) (lf 1810525)) (node (lf 3375457) (lf 90167335747606) (lf 3375457) (lf 3375457))) (node (node (lf 8117414157133615939724) (lf 9371909852132142661672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 141297579933722) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642281) (lf 945832894810177548) (lf 66528037642281) (lf 66528037642281)) (node (lf 8043708236831480463376) (lf 7748524308352129875994) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 97318121824421) (lf 9371909859828724056118) (lf 97318121824421) (lf 97318121824421)) (node (lf 49483258363979) (lf 141302814425192) (lf 49483258363979) (lf 49483258363979)) (node (lf 69826975031351) (lf 801718806245687310) (lf 69826975031351) (lf 69826975031351)) (node (lf 7895990173451506008088) (lf 9003056033251550101540) (lf 7895990173451506008088) (lf 7895990173451506008088)))) (node (node (node (lf 1155085) (lf 6862945485923151052828) (lf 1155085) (lf 1155085)) (node (lf 102266796662930) (lf 88520082333708) (lf 102266796662930) (lf 102266796662930)) (node (lf 119311441748167) (lf 7305649318299359805448) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375377) (lf 945864778902454292) (lf 3375377) (lf 3375377))) (node (node (lf 47832447049751) (lf 8043618172535514284062) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751533025091634) (lf 88521021014036) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16980353237) (lf 1107962482066096140) (lf 16980353237) (lf 16980353237)) (node (lf 3424633) (lf 97863917256726) (lf 3424633) (lf 3424633))) (node (node (lf 105014032031887) (lf 8043744281021662281772) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548473) (lf 1157533967026012198) (lf 1548473) (lf 1548473)) (node (lf 68727060930637) (lf 1044913185855012878) (lf 68727060930637) (lf 68727060930637)) (node (lf 8043483061248158040088) (lf 9002956948562189631514) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 8560118005452542083208) (lf 9298122885732774887482) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028197523471) (lf 630578716099051528) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528305946681) (lf 1044913186124136462) (lf 66528305946681) (lf 66528305946681)) (node (lf 7379517368183718068248) (lf 8560181054193896308774) (lf 7379517368183718068248) (lf 7379517368183718068248)))) (node (node (node (lf 1171471) (lf 9150422815860589019164) (lf 1171471) (lf 1171471)) (node (lf 846777897163571364) (lf 141296371859464) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973401625) (lf 747672313121783816) (lf 5973401625) (lf 5973401625)) (node (lf 3359007) (lf 115456103563284) (lf 3359007) (lf 3359007))) (node (node (lf 50029859676187) (lf 9371900839435329765406) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107771) (lf 141302814277652) (lf 8389107771) (lf 8389107771)) (node (lf 14967070879) (lf 7305649320498383061004) (lf 14967070879) (lf 14967070879)) (node (lf 5756068777307456864272) (lf 127550731649046) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 1351717) (lf 9371909855430677545006) (lf 1351717) (lf 1351717)) (node (lf 1736908) (lf 1157560356110778418) (lf 1736908) (lf 1736908)) (node (lf 1974385) (lf 78073513033742) (lf 1974385) (lf 1974385)) (node (lf 8855148807692109463576) (lf 7748380198661611896868) (lf 8855148807692109463576) (lf 8855148807692109463576))) (node (node (lf 12684992677) (lf 9150666034429723279432) (lf 12684992677) (lf 12684992677)) (node (lf 14027448525) (lf 5682236760618164142088) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 7247937556) (lf 69827377979451) (lf 69827377979451)) (node (lf 7527172385566955733016) (lf 9076743931454231822374) (lf 7527172385566955733016) (lf 7527172385566955733016))))) (node (node (node (node (lf 13355786375) (lf 8855392002071987912728) (lf 9076743938051301589042) (lf 13355786375)) (node (lf 7583703087) (lf 9150666037728258162766) (lf 7583703087) (lf 7583703087)) (node (lf 981902380739747986) (lf 74774172827656) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2089087) (lf 90164919828500) (lf 2089087) (lf 2089087))) (node (node (lf 1187857) (lf 6641584558137745408030) (lf 1187857) (lf 1187857)) (node (lf 855785096552530086) (lf 945844441829752844) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 50033349713947) (lf 945830695786921992) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522881) (lf 945840589646282774) (lf 3522881) (lf 3522881))) (node (node (lf 15944730714125) (lf 7600959370658021179432) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341883) (lf 141303753916438) (lf 8523341883) (lf 8523341883)) (node (lf 1810649) (lf 801717707673583628) (lf 1810649) (lf 1810649)) (node (lf 9371720687753653223440) (lf 7748380193164053757978) (lf 9371720687753653223440) (lf 9371720687753653223440))) (node (node (lf 95668787273862) (lf 9371864823832450269238) (lf 95668787273862) (lf 95668787273862)) (node (lf 14564270279) (lf 17247977546) (lf 14564270279) (lf 14564270279)) (node (lf 139104933028021) (lf 7305658328797149446158) (lf 139104933028021) (lf 139104933028021)) (node (lf 7379472332187444281368) (lf 90167201841188) (lf 7379472332187444281368) (lf 7379472332187444281368)))) (node (node (node (lf 92918464454791) (lf 6715326497336932417564) (lf 127551536955466) (lf 92918464454791)) (node (lf 32439284441139) (lf 9372062999808240975958) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 6567734519353361776648) (lf 1761367) (lf 1761367)) (node (lf 1056889) (lf 1107976775717404692) (lf 1056889) (lf 1056889))) (node (node (lf 115460667555987) (lf 6863008537417445982238) (lf 115460667555987) (lf 115460667555987)) (node (lf 12416639145) (lf 1157522970298957838) (lf 12416639145) (lf 12416639145)) (node (lf 6241869853) (lf 76967290503180) (lf 6241869853) (lf 6241869853)) (node (lf 3490145) (lf 801731996492808214) (lf 3490145) (lf 3490145))) (node (node (lf 34636696870935) (lf 9372080988917983051816) (lf 34636696870935) (lf 34636696870935)) (node (lf 17114325151) (lf 1157533966891794468) (lf 17114325151) (lf 17114325151)) (node (lf 65978214719528) (lf 1044912086746726412) (lf 65978214719528) (lf 65978214719528)) (node (lf 9372062961325334003728) (lf 9002902905366661087258) (lf 9372062961325334003728) (lf 9372062961325334003728))) (node (node (lf 128104984289447) (lf 9372026953419035902006) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 10805526636) (lf 1679437) (lf 1679437)) (node (lf 69277219209270) (lf 891790796511559694) (lf 69277219209270) (lf 69277219209270)) (node (lf 9297942723055982067736) (lf 1107975676206366756) (lf 9297942723055982067736) (lf 9297942723055982067736)))) (node (node (node (lf 42333143965709) (lf 9371720694350722990108) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412501) (lf 725156514947497992) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068499) (lf 9002749773083725561864) (lf 135804653068499) (lf 135804653068499)) (node (lf 3490065) (lf 1098987168514752532) (lf 3490065) (lf 3490065))) (node (node (lf 13745439023113) (lf 9371783745845017919518) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107379) (lf 90168610816020) (lf 12685107379) (lf 12685107379)) (node (lf 16980353181) (lf 891789696731103244) (lf 16980353181) (lf 16980353181)) (node (lf 3539321) (lf 108859033698326) (lf 3539321) (lf 3539321))) (node (node (lf 999903581619609754) (lf 9372026947921477763116) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515697) (lf 141298385125414) (lf 1515697) (lf 1515697)) (node (lf 68177238007884) (lf 78073513017358) (lf 68177238007884) (lf 68177238007884)) (node (lf 6198817661073102192664) (lf 9003056027753991962650) (lf 6198817661073102192664) (lf 6198817661073102192664))) (node (node (lf 1433773) (lf 9298140900131284402234) (lf 1433773) (lf 1433773)) (node (lf 999913480378695822) (lf 6567671468958578475016) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 113643749955258445145505848) (lf 78073513738254) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 8043600154838469885976) (lf 891803993872318502) (lf 8043600154838469885976) (lf 8043600154838469885976)))) (node (node (node (lf 43433863667727) (lf 9371846795140289593372) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 88519813840904) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 8560090965708674318344) (lf 5973286937) (lf 5973286937)) (node (lf 3506473) (lf 127550731649044) (lf 3506473) (lf 3506473))) (node (node (lf 49481915809819) (lf 9298140884738121613342) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094009373) (lf 141303619682324) (lf 4094009373) (lf 4094009373)) (node (lf 17114587343) (lf 9076536751577721241612) (lf 17114587343) (lf 17114587343)) (node (lf 7822104113566684741648) (lf 135247849963542) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 98967590600869) (lf 9372062977818008420398) (lf 98967590600869) (lf 98967590600869)) (node (lf 5771952199) (lf 1157540566243360838) (lf 5771952199) (lf 5771952199)) (node (lf 111225898279994892218925104) (lf 7305604285601620901902) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 6346436649659320827928) (lf 747687706284572708) (lf 6346436649659320827928) (lf 6346436649659320827928))) (node (node (lf 103915460010125) (lf 9372081006510169096264) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432137) (lf 7305550239107557474312) (lf 14027432137) (lf 14027432137)) (node (lf 69277555056698) (lf 8187461652) (lf 69277555056698) (lf 69277555056698)) (node (lf 8043681219631762702360) (lf 9076897053841562697766) (lf 8043681219631762702360) (lf 8043681219631762702360))))) (node (node (node (node (lf 891803995215036551) (lf 8043744270026546003992) (lf 1044932978272960562) (lf 891803995215036551)) (node (lf 7583703081) (lf 9372081009808703979598) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 693629111150755848) (lf 1744981) (lf 1744981)) (node (lf 115457138711704186634747966) (lf 90167335747604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 82208726765350394861289480) (lf 7895963155152276619294) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1107989974287311014) (lf 141296640294924) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733439131) (lf 945830696726446088) (lf 121510733439131) (lf 121510733439131)) (node (lf 3539273) (lf 1107970178647539734) (lf 3539273) (lf 3539273))) (node (node (lf 85837127537679366701088780) (lf 9298059825442386935848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228243487) (lf 88521021407258) (lf 4228243487) (lf 4228243487)) (node (lf 1777873) (lf 9076689873965052117004) (lf 1777873) (lf 1777873)) (node (lf 9150404794865009737744) (lf 801725401033752602) (lf 9150404794865009737744) (lf 9150404794865009737744))) (node (node (lf 22542605918217) (lf 9150512902146787754038) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 1157559258746617938) (lf 128106595147913) (lf 128106595147913)) (node (lf 138555110105268) (lf 747675610851360782) (lf 138555110105268) (lf 138555110105268)) (node (lf 8855211858086892765208) (lf 90168141365284) (lf 8855211858086892765208) (lf 8855211858086892765208)))) (node (node (node (lf 110511187435657) (lf 7600770212876601507868) (lf 1044950569653698642) (lf 110511187435657)) (node (lf 3892756531) (lf 9372026973210245202010) (lf 3892756531) (lf 3892756531)) (node (lf 52232641470535) (lf 8559982879317617229832) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105593) (lf 945853783786012692) (lf 2105593) (lf 2105593))) (node (node (lf 46732801155093) (lf 8043600158137004769310) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1157552657113350158) (lf 12416622745) (lf 12416622745)) (node (lf 8389369933) (lf 801717702841499660) (lf 8389369933) (lf 8389369933)) (node (lf 3408241) (lf 1044926379994693654) (lf 3408241) (lf 3408241))) (node (node (lf 52231030431771) (lf 8043618180232095678508) (lf 52231030431771) (lf 52231030431771)) (node (lf 499769) (lf 945846090358997028) (lf 499769) (lf 499769)) (node (lf 136905372803241) (lf 78066802130958) (lf 136905372803241) (lf 136905372803241)) (node (lf 6346382606463792283672) (lf 1044919782925221914) (lf 6346382606463792283672) (lf 6346382606463792283672))) (node (node (lf 97318121808009) (lf 8043681238323460374586) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432077) (lf 10805526638) (lf 14027432077) (lf 14027432077)) (node (lf 139654621749462) (lf 9076689875064563744782) (lf 139654621749462) (lf 139654621749462)) (node (lf 7527082313574408159256) (lf 1107975676474867748) (lf 7527082313574408159256) (lf 7527082313574408159256)))) (node (node (node (lf 112710479126669) (lf 6863008536317934354460) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593222676) (lf 141296371138568) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 999917878962176198) (lf 7305658325498614562824) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3473689) (lf 127550328750100) (lf 3473689) (lf 3473689))) (node (node (lf 84628054252200188107194376) (lf 8043699237328807100446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015911276699) (lf 97867339808788) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087583) (lf 76973196099596) (lf 6376087583) (lf 6376087583)) (node (lf 3473789) (lf 127550328750102) (lf 3473789) (lf 3473789))) (node (node (lf 270367) (lf 8855337970971087274030) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 141298385240102) (lf 2105521) (lf 2105521)) (node (lf 69826572574799) (lf 801718802353143822) (lf 69826572574799) (lf 69826572574799)) (node (lf 6715326495137909162008) (lf 1098962979259269146) (lf 6715326495137909162008) (lf 6715326495137909162008))) (node (node (lf 1417261) (lf 9372026955618059157562) (lf 1417261) (lf 1417261)) (node (lf 122059683840142) (lf 8559919828922833928200) (lf 122059683840142) (lf 122059683840142)) (node (lf 136905775456473) (lf 84664140349460) (lf 136905775456473) (lf 136905775456473)) (node (lf 9371765728147973521432) (lf 91266847686694) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 113809185431687) (lf 8043735265026314502172) (lf 113809185431687) (lf 113809185431687)) (node (lf 30239992635415) (lf 88520081440780) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 9076599799773481287688) (lf 16711885015) (lf 16711885015)) (node (lf 3457325) (lf 7382859796) (lf 3457325) (lf 3457325))) (node (node (lf 102814874558611) (lf 9372080983420424912926) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 90170758299670) (lf 12685107373) (lf 12685107373)) (node (lf 778329) (lf 747674508923813900) (lf 778329) (lf 778329)) (node (lf 6862891436130552741904) (lf 6567779565245240213530) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 1368103) (lf 7822338320538517733428) (lf 1368103) (lf 1368103)) (node (lf 118210990497927) (lf 108862456578118) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153054011328954544) (lf 693632415322816526) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 6862945483724127797272) (lf 8560090981101837107236) (lf 6862945483724127797272) (lf 6862945483724127797272))) (node (node (lf 61027123585063) (lf 9150666036628746534988) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027399313) (lf 9076437670186895654920) (lf 14027399313) (lf 14027399313)) (node (lf 68727732084845) (lf 891797393312530452) (lf 68727732084845) (lf 68727732084845)) (node (lf 9371846792941266337816) (lf 891810590002561074) (lf 9371846792941266337816) (lf 9371846792941266337816)))))) (node (node (node (node (node (lf 172041) (lf 7896134288639582126104) (lf 1044932977064755250) (lf 172041)) (node (lf 12819226791) (lf 8855401038958056620110) (lf 12819226791) (lf 12819226791)) (node (lf 5772050515) (lf 747672307484491784) (lf 5772050515) (lf 5772050515)) (node (lf 114852675792889672658288700) (lf 84669777526804) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 113810124955783) (lf 9371927859933582409756) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107957927) (lf 725164211797442572) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 9076689871766028861448) (lf 16711885001) (lf 16711885001)) (node (lf 3359035) (lf 134148606820372) (lf 3359035) (lf 3359035))) (node (node (lf 120409073901723) (lf 7379517376979811090472) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091061) (lf 17247584278) (lf 16980091061) (lf 16980091061)) (node (lf 729121) (lf 9002758782482003574796) (lf 729121) (lf 729121)) (node (lf 7379409277394614468624) (lf 738675008532152346) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 3624255527) (lf 9372026952319524274228) (lf 3624255527) (lf 3624255527)) (node (lf 117661167575174) (lf 141301337702474) (lf 117661167575174) (lf 117661167575174)) (node (lf 66528305913909) (lf 7305649321597894688782) (lf 66528305913909) (lf 66528305913909)) (node (lf 7895963151853741735960) (lf 891802891139465252) (lf 7895963151853741735960) (lf 7895963151853741735960)))) (node (node (node (lf 2751668233) (lf 9150666008041444212760) (lf 9002956972751445442630) (lf 2751668233)) (node (lf 11879686313) (lf 9150566962934502342742) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 945830694041600008) (lf 134704738771155) (lf 134704738771155)) (node (lf 140754603131102) (lf 891803990382395412) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 114908697059465) (lf 7379481342685233922078) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 88520082276364) (lf 8120639543) (lf 8120639543)) (node (lf 122060556427418) (lf 639588114377064460) (lf 122060556427418) (lf 122060556427418)) (node (lf 3391829) (lf 90164919828502) (lf 3391829) (lf 3391829))) (node (node (lf 121506572230797) (lf 9150512894450206359592) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 141297579819034) (lf 12819325087) (lf 12819325087)) (node (lf 9445732885817342951584) (lf 1107962482066538508) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 8043699229632225706000) (lf 9076599809669085937690) (lf 8043699229632225706000) (lf 8043699229632225706000))) (node (node (lf 57727112224777) (lf 8855401025763917086774) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 1157559260223012968) (lf 15638012041) (lf 15638012041)) (node (lf 69827109511255) (lf 801718803963985934) (lf 69827109511255) (lf 69827109511255)) (node (lf 7379481339386699038744) (lf 9076743930354720194596) (lf 7379481339386699038744) (lf 7379481339386699038744)))) (node (node (node (lf 900812294115631238) (lf 9150296715071022415900) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 102266796671155) (lf 9372063014101892137072) (lf 102266796671155) (lf 102266796671155)) (node (lf 52232641372183) (lf 693629117593239560) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1107983372787269652) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 7600896314765679738910) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 141296774627342) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 76973061865484) (lf 16980353243) (lf 16980353243)) (node (lf 3539313) (lf 891810587452260374) (lf 3539313) (lf 3539313))) (node (node (lf 86441664369572614550798358) (lf 7896134299634698403884) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 90170759004196) (lf 1564849) (lf 1564849)) (node (lf 131957033337000) (lf 891790796242714638) (lf 131957033337000) (lf 131957033337000)) (node (lf 7379400274593406222360) (lf 84670583226394) (lf 7379400274593406222360) (lf 7379400274593406222360))) (node (node (lf 6789194545579406164104) (lf 8855364999165921312826) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197556295) (lf 141303753949302) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 1107963581578166286) (lf 2039929) (lf 2039929)) (node (lf 9150395792063801491480) (lf 801732000519438374) (lf 9150395792063801491480) (lf 9150395792063801491480)))) (node (node (node (lf 112161729937549) (lf 7527109337371195686940) (lf 112161729937549) (lf 112161729937549)) (node (lf 134702322573477) (lf 141296371580936) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 747672312316477448) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 8187887636) (lf 3440925) (lf 3440925))) (node (node (lf 972878685320454280) (lf 9298086841542593069086) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 17247584276) (lf 4094124085) (lf 4094124085)) (node (lf 14967070935) (lf 693631313395269644) (lf 14967070935) (lf 14967070935)) (node (lf 3408255) (lf 8187887638) (lf 3408255) (lf 3408255))) (node (node (lf 1319069) (lf 9150512897748741242926) (lf 1319069) (lf 1319069)) (node (lf 14228750536) (lf 141299190431794) (lf 14228750536) (lf 14228750536)) (node (lf 69276749652014) (lf 78072707727374) (lf 69276749652014) (lf 69276749652014)) (node (lf 7822131139562495524888) (lf 6567788577942053109796) (lf 7822131139562495524888) (lf 7822131139562495524888))) (node (node (lf 90673421238059478307602444) (lf 8855401035659521736776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7583965257) (lf 630578722809937928) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302006923448) (lf 4966236180) (lf 9445854497302006923448) (lf 9445854497302006923448)) (node (lf 9150422813661565763608) (lf 945847188461338662) (lf 9150422813661565763608) (lf 9150422813661565763608))))) (node (node (node (node (lf 303125) (lf 9298086838244058185752) (lf 1107983372787466290) (lf 303125)) (node (lf 855780697969049742) (lf 8855419053356566134862) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118211795902611) (lf 945830694041583624) (lf 118211795902611) (lf 118211795902611)) (node (lf 140754468896956) (lf 747687700647411732) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 927837190414786694) (lf 9372080982320913285148) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 135802505322675) (lf 801729253753634828) (lf 135802505322675) (lf 135802505322675)) (node (lf 51133398278219) (lf 1098953083654324232) (lf 51133398278219) (lf 51133398278219)) (node (lf 3440961) (lf 801725399422943254) (lf 3440961) (lf 3440961))) (node (node (lf 981886983818403986) (lf 9150404808059149271080) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 17247862806) (lf 1564735) (lf 1564735)) (node (lf 1827025) (lf 801717704452358156) (lf 1827025) (lf 1827025)) (node (lf 8043492064049366286352) (lf 738675009471676442) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 100617059360903) (lf 8855337975369133785142) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 17247879242) (lf 57729259986953) (lf 57729259986953)) (node (lf 65978550091828) (lf 9002749776382260445198) (lf 65978550091828) (lf 65978550091828)) (node (lf 9297915701458217795608) (lf 891802894360690724) (lf 9297915701458217795608) (lf 9297915701458217795608)))) (node (node (node (lf 40134926016521) (lf 9372080980121890029592) (lf 1098987168917782598) (lf 40134926016521)) (node (lf 16174686377) (lf 9298239994716249522262) (lf 16174686377) (lf 16174686377)) (node (lf 16443449557) (lf 74774978150408) (lf 16443449557) (lf 16443449557)) (node (lf 2105473) (lf 91266713174036) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 6862999530218191224862) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 141296773808142) (lf 8120639529) (lf 8120639529)) (node (lf 6241869909) (lf 639588120148426764) (lf 6241869909) (lf 6241869909)) (node (lf 3408225) (lf 1098968476816801814) (lf 3408225) (lf 3408225))) (node (node (lf 990895282853224588) (lf 8855419032465845207080) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325175) (lf 747687708901818404) (lf 17114325175) (lf 17114325175)) (node (lf 62129453998121) (lf 945832894944395276) (lf 62129453998121) (lf 62129453998121)) (node (lf 9371900831738748370960) (lf 8560181047596826542106) (lf 9371900831738748370960) (lf 9371900831738748370960))) (node (node (lf 101716168335525) (lf 9150566945342316298294) (lf 101716168335525) (lf 101716168335525)) (node (lf 5235114059) (lf 17247879276) (lf 5235114059) (lf 5235114059)) (node (lf 69277286588502) (lf 801718806379905038) (lf 69277286588502) (lf 69277286588502)) (node (lf 8043564126041450856472) (lf 9076843009546522525732) (lf 8043564126041450856472) (lf 8043564126041450856472)))) (node (node (node (lf 1946296333) (lf 7379454319987958022172) (lf 1946296333) (lf 1946296333)) (node (lf 1482805) (lf 141302814277665) (lf 1482805) (lf 1482805)) (node (lf 135804250415315) (lf 738665110645800968) (lf 135804250415315) (lf 135804250415315)) (node (lf 3408145) (lf 1044943972181000212) (lf 3408145) (lf 3408145))) (node (node (lf 29688827412503) (lf 8855274911780210950174) (lf 29688827412503) (lf 29688827412503)) (node (lf 94905178124558541550665754) (lf 84671052595220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832803997) (lf 76974001389580) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 108856617779222) (lf 3449251) (lf 3449251))) (node (node (lf 122608365592731) (lf 9371909854331165917228) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548465) (lf 141298384846886) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 78072707710990) (lf 68727060930605) (lf 68727060930605)) (node (lf 8855139800492854706200) (lf 9076743924857162055706) (lf 8855139800492854706200) (lf 8855139800492854706200))) (node (node (lf 8560118009301034123400) (lf 9371909862027747311674) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858267791) (lf 5682227753418909384712) (lf 114912858267791) (lf 114912858267791)) (node (lf 113643749955258445950943320) (lf 1044913187063660558) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 7600878297068635340824) (lf 891803992932794406) (lf 7600878297068635340824) (lf 7600878297068635340824)))) (node (node (node (lf 25840603766799) (lf 9297996768450533867548) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 141296371875848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120901717) (lf 7305712368694143107080) (lf 8120901717) (lf 8120901717)) (node (lf 3522847) (lf 1098993765584617492) (lf 3522847) (lf 3522847))) (node (node (lf 50031738724379) (lf 8043744273325080887326) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 17247862804) (lf 4094074925) (lf 4094074925)) (node (lf 14967038159) (lf 738667309669056524) (lf 14967038159) (lf 14967038159)) (node (lf 5829855753602429288464) (lf 1108013059601661974) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 3020234789) (lf 9371927869829187059758) (lf 3020234789) (lf 3020234789)) (node (lf 1630279) (lf 141299190546482) (lf 1630279) (lf 1630279)) (node (lf 62129856946281) (lf 6051225688587089690638) (lf 62129856946281) (lf 62129856946281)) (node (lf 9150296712871999160344) (lf 747687705479266340) (lf 9150296712871999160344) (lf 9150296712871999160344))) (node (node (lf 11611185293) (lf 9298239987019668127816) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 6051171642093026263048) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 7382155284) (lf 68727731871803) (lf 68727731871803)) (node (lf 7600959361861928157208) (lf 945847189400862758) (lf 7600959361861928157208) (lf 7600959361861928157208))))) (node (node (node (node (lf 11208351879) (lf 9150539907251877609496) (lf 1044932977467654194) (lf 11208351879)) (node (lf 3288702993) (lf 9298239990318203011150) (lf 3288702993) (lf 3288702993)) (node (lf 117661972979858) (lf 1098953083653881864) (lf 117661972979858) (lf 117661972979858)) (node (lf 69827243729007) (lf 945846087204503572) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 9346855575561) (lf 6715371534432717832222) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 1044923633632083980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626072694811) (lf 945830695921139720) (lf 67626072694811) (lf 67626072694811)) (node (lf 3547567) (lf 1044919782924828694) (lf 3547567) (lf 3547567))) (node (node (lf 51129237020685) (lf 7822320299542938452008) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 10805526550) (lf 4228309039) (lf 4228309039)) (node (lf 1810641) (lf 7748524300655548481548) (lf 1810641) (lf 1810641)) (node (lf 8043564121643404345360) (lf 9002758790178584969242) (lf 8043564121643404345360) (lf 8043564121643404345360))) (node (node (lf 100066833784966) (lf 7896134305132256542774) (lf 100066833784966) (lf 100066833784966)) (node (lf 15638012103) (lf 1157552661676752978) (lf 15638012103) (lf 15638012103)) (node (lf 136905641074869) (lf 747675608435441678) (lf 136905641074869) (lf 136905641074869)) (node (lf 7527046284777389129752) (lf 90167336058916) (lf 7527046284777389129752) (lf 7527046284777389129752)))) (node (node (node (lf 110510650499207) (lf 6862900449926877265948) (lf 135247849963594) (lf 110510650499207)) (node (lf 31889461510195) (lf 9372081014206750490710) (lf 31889461510195) (lf 31889461510195)) (node (lf 48934106587207) (lf 7305604282303086018568) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056881) (lf 91267652698132) (lf 1056881) (lf 1056881))) (node (node (lf 1946361877) (lf 7600878300367170224158) (lf 1946361877) (lf 1946361877)) (node (lf 12416639129) (lf 891801246435426318) (lf 12416639129) (lf 12416639129)) (node (lf 6241820749) (lf 693631310173995020) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 891803990382395414) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915351) (lf 7822230229749414133804) (lf 52228882915351) (lf 52228882915351)) (node (lf 9371806279240076607646) (lf 90170758610980) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61579698176040) (lf 76973196804108) (lf 61579698176040) (lf 61579698176040)) (node (lf 9372080975723843518480) (lf 9076689881661633511450) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 101716168335497) (lf 9298276005921082507318) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 17247977580) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204444672215) (lf 891790798793261070) (lf 140204444672215) (lf 140204444672215)) (node (lf 9371729699350954491928) (lf 90168141660196) (lf 9371729699350954491928) (lf 9371729699350954491928)))) (node (node (node (lf 42334217707533) (lf 6862999529118679597084) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 1157502079175065608) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 9076536749378697986056) (lf 135804116164807) (lf 135804116164807)) (node (lf 3522833) (lf 1107994367903711252) (lf 3522833) (lf 3522833))) (node (node (lf 31337759301641) (lf 8043681222930297585694) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648923) (lf 141298250317844) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 76970780180492) (lf 1826911) (lf 1826911)) (node (lf 3375485) (lf 1098987168514752534) (lf 3375485) (lf 3375485))) (node (node (lf 8191210140627843104910) (lf 9372080991117006307372) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 141298385141798) (lf 1515681) (lf 1515681)) (node (lf 68177238007852) (lf 693632409685639182) (lf 68177238007852) (lf 68177238007852)) (node (lf 6346391613663047041048) (lf 9076843004048964386842) (lf 6346391613663047041048) (lf 6346391613663047041048))) (node (node (lf 1532077) (lf 9371927876426256826426) (lf 1532077) (lf 1532077)) (node (lf 114363102445710) (lf 7305541231908302716936) (lf 114363102445710) (lf 114363102445710)) (node (lf 113643749955257345633878072) (lf 78073513754638) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 8855256894083166552088) (lf 945847186716442662) (lf 8855256894083166552088) (lf 8855256894083166552088)))) (node (node (node (lf 42884040736783) (lf 8043699236229295472668) (lf 42884040736783) (lf 42884040736783)) (node (lf 31339772796951) (lf 141296371974152) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120901657) (lf 801715507710803976) (lf 8120901657) (lf 8120901657)) (node (lf 3522857) (lf 1099005860212703252) (lf 3522857) (lf 3522857))) (node (node (lf 87421711769747) (lf 9371927861033094037534) (lf 87421711769747) (lf 87421711769747)) (node (lf 8389107757) (lf 141303753916436) (lf 8389107757) (lf 8389107757)) (node (lf 14966972575) (lf 738667312890281996) (lf 14966972575) (lf 14966972575)) (node (lf 7895891089861657165840) (lf 8188182550) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 11544101029) (lf 9372080992216517935150) (lf 11544101029) (lf 11544101029)) (node (lf 5772001351) (lf 1157552660871446598) (lf 5772001351) (lf 5772001351)) (node (lf 140753663492304) (lf 693632412906897422) (lf 140753663492304) (lf 140753663492304)) (node (lf 6420223625954293252120) (lf 7305712384087305895972) (lf 6420223625954293252120) (lf 6420223625954293252120))) (node (node (lf 846773498580074636) (lf 9371873843126332932172) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948557) (lf 639585918843469832) (lf 16174948557) (lf 16174948557)) (node (lf 68177976049722) (lf 738675003700232212) (lf 68177976049722) (lf 68177976049722)) (node (lf 8855337958876459368472) (lf 1098969576731738150) (lf 8855337958876459368472) (lf 8855337958876459368472))))) (node (node (node (node (lf 1122313) (lf 9150548914451132366872) (lf 1107983372787761202) (lf 1122313)) (node (lf 7583703057) (lf 9371927890719907987540) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158293) (lf 738665108095549448) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711704186634616894) (lf 1098968476816801812) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 82209907429036952849072140) (lf 8043537107742221467678) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974220161190) (lf 88520082178060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066907) (lf 1044909888528777224) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375437) (lf 84670582833174) (lf 3375437) (lf 3375437))) (node (node (lf 85837127663781805736280084) (lf 9371846801737359360040) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 141297579540506) (lf 8523341871) (lf 8523341871)) (node (lf 2105561) (lf 891789700221157388) (lf 2105561) (lf 2105561)) (node (lf 9371765723749927010320) (lf 7748434236359582302234) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 57727112241189) (lf 9298086854736732602422) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 1157560358258262098) (lf 15638077641) (lf 15638077641)) (node (lf 136355885252788) (lf 9002758783581515202574) (lf 136355885252788) (lf 136355885252788)) (node (lf 9371720692151699734552) (lf 8560235096289913225252) (lf 9371720692151699734552) (lf 9371720692151699734552)))) (node (node (node (lf 110512261177481) (lf 7822131141761518780444) (lf 9076843034835289964626) (lf 110512261177481)) (node (lf 102816619602099) (lf 9298276025712291807322) (lf 102816619602099) (lf 102816619602099)) (node (lf 52232641470487) (lf 693629116653715464) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105585) (lf 1044932977064558612) (lf 2105585) (lf 2105585))) (node (node (lf 3557007381) (lf 9150404802561591132190) (lf 3557007381) (lf 3557007381)) (node (lf 16711622837) (lf 141296774529038) (lf 16711622837) (lf 16711622837)) (node (lf 6241755165) (lf 891789696731086860) (lf 6241755165) (lf 6241755165)) (node (lf 3441009) (lf 91266713174038) (lf 3441009) (lf 3441009))) (node (node (lf 34636696838159) (lf 9371846803936382615596) (lf 34636696838159) (lf 34636696838159)) (node (lf 499761) (lf 1157552658589745188) (lf 499761) (lf 499761)) (node (lf 132506789159081) (lf 693632409685622798) (lf 132506789159081) (lf 132506789159081)) (node (lf 6420169582758764707864) (lf 84669643702298) (lf 6420169582758764707864) (lf 6420169582758764707864))) (node (node (lf 128104984289445) (lf 8043699252721969889338) (lf 128104984289445) (lf 128104984289445)) (node (lf 14832738445) (lf 17247977582) (lf 14832738445) (lf 14832738445)) (node (lf 139654621749430) (lf 891790799732785166) (lf 139654621749430) (lf 139654621749430)) (node (lf 7600869289869380583448) (lf 7305712385186817523750) (lf 7600869289869380583448) (lf 7600869289869380583448)))) (node (node (node (lf 112711552868493) (lf 7896026204447548293148) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 141296371154952) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568621101266) (lf 747672309900558344) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3490073) (lf 7248363540) (lf 3490073) (lf 3490073))) (node (node (lf 101165808427144) (lf 9371864810638310735902) (lf 101165808427144) (lf 101165808427144)) (node (lf 12819325083) (lf 141299189956628) (lf 12819325083) (lf 12819325083)) (node (lf 8523604055) (lf 1098955282677153804) (lf 8523604055) (lf 8523604055)) (node (lf 3506557) (lf 7248363542) (lf 3506557) (lf 3506557))) (node (node (lf 270365) (lf 9150485876150976970798) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 1157533967831318578) (lf 2105505) (lf 2105505)) (node (lf 69826572574767) (lf 891790796242731022) (lf 69826572574767) (lf 69826572574767)) (node (lf 6862900447727854010392) (lf 1107970178648227866) (lf 6862900447727854010392) (lf 6862900447727854010392))) (node (node (lf 59926403915789) (lf 9372080998813587701818) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 630578721870413832) (lf 7583965263) (lf 7583965263)) (node (lf 136905775456441) (lf 90162369576980) (lf 136905775456441) (lf 136905775456441)) (node (lf 7379535382582227583000) (lf 1098969576328740902) (lf 7379535382582227583000) (lf 7379535382582227583000)))) (node (node (node (lf 96217938927759) (lf 9371900838335818137628) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633258023) (lf 76974471151628) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384921) (lf 801715508650328072) (lf 14564384921) (lf 14564384921)) (node (lf 3506477) (lf 134148204101652) (lf 3506477) (lf 3506477))) (node (node (lf 120407060603027) (lf 7379481348182792060968) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107357) (lf 141298250317846) (lf 12685107357) (lf 12685107357)) (node (lf 778321) (lf 7748380185467472363532) (lf 778321) (lf 778321)) (node (lf 8043483056850111528976) (lf 7305649328194964455450) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 30239724216359) (lf 9371864822732938641460) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 141300532625478) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153054011328954544) (lf 9002704740385986658318) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 7379454317788934766616) (lf 801730901007810596) (lf 7379454317788934766616) (lf 7379454317788934766616))) (node (node (lf 61026049777679) (lf 9372026965513663807564) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 639585922064695304) (lf 16174948497) (lf 16174948497)) (node (lf 68727732019293) (lf 84667361607700) (lf 68727732019293) (lf 68727732019293)) (node (lf 7600977376260437671960) (lf 891810590136778802) (lf 7600977376260437671960) (lf 7600977376260437671960)))))))
set_option maxRecDepth 524288 in
private def p32020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c3b8875705ee19fa354c37b003919ee31d863d0c7e1dc43b7876d09720bdc2c1846f0a9e108c0f386a90d9e19ea87bca8b00c20db270fc01f001200140038163013602640118021004a03a4099833d21a205443b087550e721d6c87b910105ca0d3c184830d0eae1dc433f876306c61d9c2c4817b03a243fc70f510182ce04ac1b084d309aa089c3b187710eae0bcc33f50ff8a82168a352c46708f6121c24087690ede1d9c155858709720eb233fc4bd0aa6079c1dd867f0d6e1a9287ec341216243ee34590f98dca1b8a87bc007001218bc31c863b0c7a1dcc3b8876f05e61614155825d0d0619043468341062a03ca87ac62f0c7218ec31e87730ee21dbc18f90db85e60aac342c5850d09054600f802101d20cf4868806d02ca05440a983310686142c27b812b1121432e3d380730fdd42fe2d485ad103d140e7d484951f39096617382a3046a0d042818258a1671b6c34150a18f6e01cc4084d398f4601cc3e74ad58006225453fc1cf00360ea244ac1b3072e4282449c7a100e61efa448c73f00e61d22342c25d0682140e34186db0d190eb631a84230d4e190435786cb0a1211242e9433d826603a401080230132058c0368007000a002419e82a1068a0d3486683ad0eaa0aec15a875b0eba0bc45a490c305c608cc12c86850a06190c18b867b0eb2078433ec1d30ead0eb61a6834505420af416082b721b6226444b889505c60bc411982590d0a140c32183170cf6224c0f081d311210cf685f83ad0266009401080230132058c00380050012007c86590d10eaa1d8419e8a81197229fc53e8cbb035a06cc56a83611a721d6c0b9875705ea19f43b384bb216519f617a83630ec612fc09186690c8a19f40f385530ee243ce2cc860e9a730c3c1788d390ece12ec09186650c821a341a082a305561d743b782931c37121c2f34d3985e20c3c24083630ec612fc09186650c821a341a082a305561d743b782930bcd2b560f6817b04c60bec65e82c90ebd0cf600f8021219604cc0128009000a001c0b1802321a21d843aa80991c360c3c1a1834721ea43cc0e381d115aa09cc13685290a821604146876f0eba0a9c19e8d390ece16643b850f5803e0024002800702c6026401080230eaa00943b0834b068e0d0c187875b05e243cc0e885410ede0aac69c850304ba1dc42c085870c2213343b350f3822643c604a90a2867b11bc25d84230d4e1aa432086430d96199c2eb833d024543b615590ae9c37007c01090cb022600840118755012a001c00490a31c3607c40314e1b95a62b5c1b08227045e01ac3ab876d077e386c30990eca1df100405a50ed8a9e1dc285fc005000e42fc66750eb8cd2191433e81e0a1d315042f450e794fa0d82859c1e1024642cc33e50d982f632e2545c227060605cc544ca8b15120d825a4c2f121b12d1e5a38b4906c143960b490ab0a3e0d82871c5410b354386091825d0cce1b3c34250df8582431a867c63b09a2184a865c0e900da05940a880e9219603bc86750dd82e60c0c13750db85d60a8415e82c1056e225444b90d9846a0c4486bc50304b1435618190d3844e0d82868c16901bd433e1a4806d02a60cc428684ed09ee42ac3d78073101143360b28150a1970d240368153064e0cc428684f7215643263f080730f49431e44d90c589120382861c89905821d7a860c66b0682191c349491d8f1e42d448e48a7914e42d43ac50bf82260254003800900c607bc71150bd800e385285ac16909120392855c16901c9429e0b2832702a1428600e8002887f00140038cbc875b04cc1d6843f0042001c00290ab197910fe1d6843f000e00146648cc1213f0f2c1d94d3985f242ba693c007000a333a21fc3ad004204cc85b8007000a123421f84970932427c0be806d000a007c69390bd1a4110fe1d680051a72008c1dcc1ff03050eb60998113012a01b485390a103fe01cc1dc90b5022602541d683b500c910e621f84390a1142d624684950932008485b817d012a001c004801f00c607bc85a8fa91f7a42f6001801d2177115c20d50b98dca1a1a85bc285019d42d60598e168773044c004806303de3e5a1d5c3ab077142ce36186688c4718c42708622a16318c431150af8c6613041a081230d1a42b636d8664a14f04cc01090a100e6429c855c27d019d429e0898009012a429c03290a9876a0eba853c06303de3de2852c3970701428e0f78062a143008c0c1509f8166330a281c6830d0a1904321868d0cce0d042818122a13b18fc31d8639143a157c50b509b8166000a84cc0030022073a847c63f0c7a423a84bc3c9076542561c58372a1270e2c1b450918c7e18f429785311365423e2978531145942362208376a117060c844c19b02ed421e2b1855f1335421621a840aa1070954579508188660daa83fc3970a8541f60ff8186a0f709fc8355079833e061283bcbbb078e2e0a83ac63d0c720d641a59073852a16fa838c411000541be05e8af4846f09f411b506d876e0ec2835c27d162941a613f823ca0cf18f431d835906a609b42ce506584a608ea831c2550475418601b80aaa0bf0294008808ea0bb0ed41d8505b8b5a25d282cc5ab1435415e31e863b04ce167282ac3c70765414e00c8002a0a318f431c84570b79413e1428184a09b0044001504b9426157c507504988ba16f2823c045014a0f02822c3c706ed) (ReplayFast.packedGroup 6 0x7c0a784f702a603dc07d91210ffa1f7c3d387cd22361fd431885f109b609dc34f852708ce1fb43fc85a9054e093430f86e30c961a2c36483410ba60ba42c090dd0f291fb6241847d0fe210843f9469f89b618c41f883ed0fee1fb42af84b10c421b8c325869f0d760eec2b985510a521e541b3c17303a109de26784d306cd053e09887410686059413b850b029e04aa13bc02122161d041988009000e058c04c832721920cb469c8335214218c412c8893004a432c00f834702620d2c0b2809500da00140a980f701f609dc23d8487217e170456a8b4900c2076a5a4ccf5059f05cc0ed4277a14234e404a806d04ee0b3c88985bf07ea16a456ace21199a05cc03342cf8a4e049c56a42778a8243a40e785e70b2e06642e2837d08321172098c741066a0cc4196832706960c3c885816501e6009401080230132058c003800502621dfc39d87910efa1dec3bb863105d601cc08d87830cc6199427b83ef0c961904343868d06820a9c13b878d059e121c2f885ed0a4e1e24263878e82631d0419a8331065a0c9c1a5834706860c3c8858165026203cc01280210132058c0368007000a007c5a490d3220e13dc85b8152a20f0cd4198832d064e0d2c1a3830f224d434e3a387fd0fbe1f3431882eb0236198c332864b0c821a1c3468341054e09dc3fc82cf0be217b43fa87fb0b2a131c30850b7804202540038005216e11ec24385c1224202bc0588395220e33346618cbd088a0a043e950b787de025400380050012007c29390b721a6000487685410b7d42de1f78021012a001c0028009003e434c00080af21da09b40b981b300c632ec85b8ccca24f058c04a8d392196428486488910c620bac08d90c10cca19043468341054e444c2a081d102e6018c24390e904ce32f2889c80d00e61eca5a4c741066a0cc4196832706960d1c8858025004202640b1806d000e00140048b49223613dc889511ba2361ff2889c16502a60fbc8929112a20f441c0325125872a0f52890c3ef223b0f5488bc37b0005444e1f78095000e0014004801f0a4e444c00090ed072e0f6a889c3ef21a543b60cc81cea1a7043c262806515a92d260b18d3921922244449874385462d223a0d10b02ca009401080230132026c0b1809500da001c0028009003e43340ac850b0a1a143c28884ed09e613dc27c874101ee03e43a1830506c2434c3bf87910f121e1c3c18631084201cc3c28777044243ae86f812ea1a70c141b090d50fcf088c0ed474382c61f9c3bc87910f061df4001863100e609643bb877b031e1d0a3f3d0d30c621f143f387fca1a7058c86990cb222a092c88c50d382c601b486982231126432412c8d3904960a540c68002a1a70d840928ad595aa32e23f3c5410752179c2e2911700361d0e12582948e8301b40b2815909f213cc27685110a16135c88580f30042008c04d8163000e00143a087430e761e443c487870c6212d4210811d0f0a198c332864b0c821aac3578509087211ac24d878d0be217ac2cb877d0f1e0bec3084743801200140038099004203cc88587410fce01b4866816502b2144427b84ed0a1e143428590d502c61d0c86a8361012a018c08780b1197209ac21983c106d943060b190a1112234e408d831b04ee43023f4c5410b8a179a3f3c06d02ca056427b851102c60bec1b082270e87088c44887430f8f0bd4875811a8e871e4c03987988e8301b40b2815909f213cc27684d7221603cc01280210046026404d8163000e0014004801f223a1f143a087790e761e343c4878705e244923a0c021221601b40b2815909f2007c0048005000e026c04c8023004a03cc88e87c509e613b428884d7219a058c04a9113224202bc3a187408f8b18c431a882c8e8701b40b2815909f213cc2de82988e83436486982e50e820c2c3e282590fba1f643a187db062a43b23e2c7450fce1f2c3f587e905560c6c85747418f8a1d043e187c7224b12d408d846b2219448e32486b8a24300240028007012a01b4866816502b2144488984ed021d4476036816502b213e427984ed0a22142c26b8163223a1de439d87910f121e1c178811b0c6212d433186650842192c32087850d561abc21c849b0be217ac3be878f0602447e2c98610a23b01b40b2815909f213dc27984ed0a22143c28690cd02c60254889810f000202bc88b90cb0ffa446488dc631222944660c48294a22f15041c483a8a22b1f343dd82590fbd444e0b290d9044e0bf41b050d980c64362885c16500da007c885834502b2143407051118c861b32887c11d221b142433286db0d5d442e0b280de884312bc2104e1fa182046a19ec34103c21a340a8c6db0cf103ce0128021004602640b1806d000e00240748133067a05441a290cd1c3e1d5415d82b505861d6c3ae876f0c6a096407944ad895a1324267876b0ece108626c8420a1bf0d8c03342598622096270fc357003e437a141c63504ba1a0c320868d0d960d0414185d282a30cf409980e90042007c86881510e72059c70f83430256442626784d306d9441e1fa83daa20b059c26980610259108623484030a121084881c6af0db61a9a35ac6470d6a1422880c32522021d7a19bc4f5066d4406187832b06661d743b990ff8c62096270fc1330042007c00480050136026401180e9067a43440a8873902ce1d5470f83050256133c26984d521ee)) (q (ReplayFast.packedGroup 6 0xd641ab82a101f603cc010809902c601b4003800500120aec15a82c1058609dc39f874919721d0c0bd474985820ad415d835906ae058c04a806d00c61d0e0e987488e7f058c355873f00de0c5c39c875b029e1dba39fc7590e7e1e843d98237827e053e17886351c3d047603980710eb1046e07d80f3004a0084011809b02c6001c002801f023604743bf889b109e42ac0a08467090a122c48b891b097618d4887411d823603ec0798021004602640b1809500da001c0028009003e42d43aa873b00de04fc0a080710eee1e0c08e814f150232e453e817902ee439c1818221021a06061928360829f00240028007003e42d43aa873b0f0604741f78065029e1de40c0834906960c94195810d0ef613a426280cd0a4e11ec3c3418180c60c0c1108007001242da0a7c73b000e0014004814f064a0cac3be87430ef5053e031822121921e0a08ecacd1bee2b44567817902ee439c11083030f120d8425a8333064a0cac08e87910efa1dec33185f1019a192c3c386e308f613bc1bc84630b4a187a08dc0fb01e60094010809902c6025400380050012053c3c7811b0ec21d1c037813f0f4e06045408cb914fa08dc1a18b48846f088c3e3836103da1e520c0c0070012018c0c080af046e43ec3d442378e8e001c00280091a72074c88c87bb0fbe1d0c3e6418180c6074c084411b8f1e053c07d8021012a01b40038005023608dc1a4834b21f60604873810d064a2244000810a8303046c04a80fb0f1e08dc87d814f004a008400f90a1064a04340848007000a002465c90c1003e008401280fb214207e41a583490046000405780b1197a330c0c08cbb03663324885836d07ea436423d8395197e110c1e68806a2171234883c41d081143ee1a1806302e609b416e80af021143c62748526846f046c0a780fb004a008404a8007000a002400f82371a72018c5408a7d214243c41118360a1e3007c010802501f6053c11b90a103f2046c0048005000e02543c78d3900c632e401182fb04c609ac0868cbd030232ec0c581b321e202c408450f1a18229f45408cc321ae0db41fa90d908f60e5465f84430ed201c440350d98a4e0ea42738388a1af120421950a1a1421e8a69cc2271a7108de08d824f0f1e03ec04a806d000e001400490d706b60d741138063197206b48738cbb021a0b1c11b82e11979435e69c8063150229f41b082fb21e134e60b983031a71434e27385268fdb088c3f680030316071a865c5110a260d8208dc78f029e03ec010809902c601b400380050012434c08d834906960c94195874895cf13a41f783d88237434c0048005000e02540a7878f0236436411380af01f6008404c816300da44645738a8114fa0d8417e8749821a43ec860807121ae1d22573c227004202640b1809500da001c0028009003e01941fa81d3021a123487d80710e9213a41ea90cb076a089c0fa910706c20ec4573510787622b923a4c7490f7e1f843a187cea1f71ce43ae875f0e861d6a2bfc63f0afd435e2748740a1a701b407d878f029e007c010802521421e8c1f790d3012a01b407d878f029e007c0048005000e4364010802521421e8c16f8227000e001486b8a8114fa0d8417e90f1821a439e27490c10e81435e1f7822721934324869c10d219b13a41ec50cb872e0742864c00700120bf485bd0a31a7142860398071114d046e0a7878f01f603cc0108099000e001400f90b702360c94084489185ba0c8c65e86ab04fa066465d411b80da042c084832902360fbc448411b823618c485050b78f1e03ec0038005001242da860c4c3098a0db285bc0950212436417e82271a7243c454090e69a732b5c569836091270fd4448d11709d20f523d4c333064a0cac88d47a38eca01bc3d4411b861e058c44888930f460bc408d84870cca444c32082ab19eb1a341a04b4986660c9419590d32235060613e81808fdb2254001818b039d1fae2b785688f9303343e747a386960d1c18781631122224c178811b0cca1904346834105460aac69c91130a82179c14981ce8f1f03cc0038005001209da3a0c3ef224a149a355c75d00de1e8a13bc0951bee428c65b414f803e4342098c199038d03ee07980250042008c04c809b02c601b400380050012059488580fb05420d14866815909ae13b427984f709f204c407c80f7029e1dfc3c887890f0e1df431883150be209dc15c82b30f1a1de42d382e70d3f187c24dd0fb068109de3c886310f0e10843c285f1062a1dec2d682590c3e1de437182bf0c961e34356846b06c614242588780829f0d541a2806d05760ad416187c5029e000c0a9c18b041d053e0b188931a720964864413180da05941a2815909f213cc276850b09ae0d641a6816302621cec3c887890f0e18c425a8421023a1e1433186650c96190435586af0a1210e4235849b0f1a17ac88f878e826301b40b2834502b213e427b84f309da43341508163012a0aec15a82c30f8a04c415a82c30b821f1415d814f020643640a98277217e1f4c2d387d884ef38840f78ccc82a71f243f582590fb9053e15d810f03a64362098c163214222444498d3905e20c6c86090d681f7442c0b280250042008c0368741066204c407d877f0eee01cc3c184f707de054c07b911c81f704c43a0833506620cb4193834b068e0c3c8858165004a008404c809b02c601b400380050012) (ReplayFast.packedGroup 6 0x1a943a3880d101e2014187c46f061d1a96352863d0c72170437187d3104242fc57b46e38c7a18e406687dd0f421f62342c7d1019a204a19bc34b066e2a02270c223060a059c1b08333064a0cac27087c50d0a1d1c40887e10f9e20342d482a70fb6201423784af10121324273852707ea0fec3ff880b096e142435686af0d62192c32086430dc61a8436690b10e920eea342c30502ce088c1b08333064a0cac27087c5095a0fbc18f86850d1a1f4c40f88210fc6204c40e846f217e12ba346c0cd0fa210843ea4685860a059c267812b025e1d6408844e18a8243a42cb87e90bce16042ca87470b4a203c40887e1100a18cc39f42a3828201bc0b1809500da42843a387ad019a1aac3c787ab08d20a8c317863b0c7a1ed43d9830f8b0612e4284910308450a8e1f7831f0f5e108431986350f6a1ecc2ca90e8846f058c04a806d054608dc28a847b090e12043b4876f0ece18d421087b70ed508de352875d061e1d943a38769046e1dbc2d586850eba1da43b785ab0c6a0fbc111830502ce0d8418f83330ed61704210868d0ecd0c3e352875d04460c3c31786390c7618f431f87730ee21dbc3b684e106360a9c2d4855d21621b8c325868b0d760d042b982f70a520d9c3ab430f8d4a1d74111830502ce0d841878333064a1dcc3af84e10f8e1f243b785a90fb61d9c23787b1095e1dac26490d2895f18c425785f10f4b14243d2861e8fb716fc3464759815e1d623e4c6310a8243a42cb85e70b0216543b385a50ee21cfe17685ed09721cfa3e3c30502ce088c1b083330ee618c4352875d0ed216b43f485c10d1a1d9c210876b09921ede33d87ec8f63138431883f507f61d8c3b684b70aba142485887a5a1f21ab2346c36315a90a8e0b1809500da4284151850d0a2a11ec24384810ed21dbc3b3863508421dac890867b860a059c07f812a85470fbc3a3876905461a343b786350f1e1d9c210876b063e0d2c33d90f70ead1e3e1828167099e04bc3c78793a22e000c0c6801c8f1f09043acc26d02e6437a346c3ef0c7a43a42cb831f0b2a1d9c3b587710c661082151c7470ed21d7411b876f0b560a8c342c6390b822bda151c75d0e8e1da411b876f0b5618d41f7830502ce0c7c3b584210ece133c151812f066f34e486f431f82ce1a32151c3ef02ce133c293869f066d08de1f781670c7a43a43f4859709ea06061b684d30a4d053e00f8009000a001c04d80990042009407d80f301be058c036814f027e05040388237063e119c28f847b090e12043ac84ad0d4a088c0b386850fa6207c40982a30c6a161c12c82830fc60b940c04685819a1f643e8863508422b9c3ea44ad900e1a943e4431f84461e3c18f83ef095a1d1c35281670d0a1f4c40f863504b21f8c17f832506c218e42e088210b522bda342c0cd0fb21a143c986390fba17043d0c5a715ed1e4e0b3836106660c943ee87cb0b4e09dc3ea868d899243c2342c2ab0c6a0b9418683410fb61a342c286410d06097218fc22302ce1a943e782a30f260c7c406863504b21f8417f83610c761a14407479386660c9440890ff0fc11e3e3df87470eb31f0c06687b90d4b0cac35244ad844618f42a0831f0236179c199832b0b8908de037816700da42843d082370a1a145428f8740846f0fbc0378141027e058c03684ad0f6618d415587470f5a03343558759046e18ec3da868585e61a1211bc167046e149a3acc4c9099e1ebc21087aa846f11ac155863509d213d43d787b70b4e09dc3d28237044e08bc3c987b105de0d04345868d0d1e192c32086430dc619e436690b103ce1d262b785d484ef0aac31a82768e8f0fbc277837907b512b60378141027e059c0b1806d0c7a1504874811b0bce16043d685a5019a439c35587af0b721edc31884210f56164c3a387b4829f007c004800701360264010802501f603cc06f816300da1d6c0a781f904464404352875d095a0c7c3b744ad81e603ec010809902c6001c00484ad00ed1a9611186238312083a256c2ab0c6a059c12c875f05fe0d8431c863b0c7e1dcc3b8876d063616a4179855d0936188a18fc1670c7a15041b081d1061205ea0a7c75b02ce058c03690a1114e053c233851508f6121c24086a50ed21dbc3b387710c6a0aac2c38421061a0eb43b5812b096e03fc4498762829f1d6c87a83ef02ce046c3b484ad063e1dbc31a814e863f150487485e70b0216942dc90e70ee61dac31884db063e10843b385930ee21d1e17984b30bd61cfe30f860709af1b8c37286d6895b046c3b4875b0eba135c3b786350b5609643af84ad0d3f0bfc1f781670256149c07e84f5222e17041d488951c41135e1f7854107520dec8768199044e05ec0e642f5a20a1d8a0a7c14f095a149a0a7c2ab0c6a135c27484f50ed61dcc2d3831f029e08dc3af827785ce17c434f423782ce0bfc1918360829f0c7c1558635044e08bc3ab876d05de157c87e411b87de059c27791090a4d037e0b380de81e703ec07980250042008c04c8163000e001408d82a104ee08dc3bf889b109e0af4162813f120a053c48d423785420aec16082c30f761d843a382370ff109de08d82a101f603cc01080230132058c0038005003e09dc39f87550e7601bc09f80710eee1e0c3a18e1f05d60bd43be81d30ee91d0e1f7835906aa18d431b878d0f1615f629d857c8e7f0d5c86242778236))) (q (q (ReplayFast.packedGroup 6 0x1c7c0b083eb03ca265425e854d04ee0134051864f0cf7190435083ba84ef18e431f89b50c7626ec2a68a9d00aa1a320f2c6390c7e26d431e89b90afa14b4488803f0e3e01043ee867b0cc207941b1868504ee24e4029868d846e218a13bc6390c7e26d431e89b90a5a244431d835d06a607dc13b81730b451a1631d8639137618f44dc89a30b0618fc4da835d06a62a74551854f0b4624e40b981f683cb18e431f89b507d618f44dc847702c218ec4dd804d0146193c32886530c82190c32286650cf2196c34886b301b6188c43180611272153c17b81e48c4718ec31c89bb0c5e14441af834b09820be428481210682050c0748155118115f633e86230af919f631c863d1372147c1af8359056219ec18f457d8c7218f44dc89a30c7626ec2c1857d0b3629c22bec6390c7a26e44d1846f0c7626ec2c1862f0bae1b4432286730d9a190c328863f136a15f42a689950a9e24e41ae83530cc212dc0fb83a702da2e9c0d585a302e6244225bc04d00be1c7c0b184b68cf70abc158891100821f72330c21d043e244401f871e8c4718e431f89b50c7626ec1b189950a9a15f653683a7174512de1f580a2895f12645c3446b85e6182a233c86300c204ba210c6cb075b1b6c36c4337861e1c7c015831f81ce1f72187c52306be0d7402f80ac85cf0b9c4bc42f5891a10d420d42ef86c6166a0a7c58516d6053c5a242778c7618e44dd863d1372268c2c1827685cf05cc13942e58c921982151caf70b922bb2150c9a109c62302141d0ad0d9509de57a800b1545096628f835f06b2038a11bc51906be0d4c097418186a60d2c171414f84a22bd2098cb85078e2efa08dc27d030d03ee058800281e718e427a852681c3089c0b9813081bf089c0b981c6813718d423584d90a11026628883da80470d2c2888156803b009401080230132026c0b1806d000e002400f80fb01e6059c06f835901c200743aa877f00de04fc0a080710eee1e0c3a1811b0302143428a874082370fbc1ac8167099e1204293831f09ea13bc3c487910f0e03343bd82b905661e343bc85a704ee1df419b80fd0545007607082a102c6025403682bb056a0b0c08d8237027e0504038814f0f9a1fbc3dd87f9019a18d43f99115003a03f415187f108de161c14182f30ff6135412c42a3899e096207ec0fd000509661a684e0829f0b0c15a82bb0542053c15182590e8e1a143e987c3103e11bc2c3828305de1e6c17381d30fc5096616182b505760a843df87cf101a201431a846f0b0e096414187e105de074c3cc42a3819a1f3c3ec83ef0c6a4334346414f85860ad415d834d05460b943a387d30f86207c31a8259029e1f8a172c2c3056a0aec1a687bf0f9e203431a8259029e1f82151c481099e0b0c15a82bb06b20d340b380cd0f9e1ee43ec83ef063e149c3ea84f50fba169c13b814f0f9508de16182b505760a840b187610eb61d743b7863504b2430c11b876708de161c14182ef0cf908de1a68095029f133c0b3812f03a6437a08dc2b501c201b408e86ab0f46046c03780cd0f4e1d1c3d6411b81c204743d182b50d560b0c15d8359069a0a840b187610eb61dbc31a82592186053c3b3846f0b0e0a0c1778757023611ec3b48421075a1dac25b810105e9046e1f7811b063e1da4210876a829f04743d183ef056a1aac161835902ce01b426784810a4e046c27a87690ee616b434f40e182ce0b0415b8237029e241c066891908fe038211bc2c102ce431a0a7c1672189037e07980fb004a008401180990136058c04a806d000e0014004801f029e037c3aa877f00de04fc0a080710eee1e0c11b82a30c5e18ec31e891d0f1a0b94187878485cb18fc3c583630f02153457742a385460b943c281810a2a11ec3c380cd08421dec3c4867b00060cde0c786a885cb0c141f78167099e1204293812f09de1e1c066877b06560d8411090de846f1de411b862f0c7618f448e90db0f1908de3bf83ef054608dc0c0850d07b106063c283ef063e06043c484210f0d08de3bf8481046d0a8e31a82a30f1906061f7816709de0602151c3ef0c6e1e2c112857c846f1dfc1f78167099e149c2778787019a1dec195823706c20884267816721d508de3bf82e506120c343ba891d0cfe0d8c3c0414f81e6059c07d80250042026404d816300da001c004801f01be053c3b0806f027e050403887a70fde088c11b8305066e0d841518333064a0cac23385150ffa1f7c3e680cd0fe611e423e87f10ff216a425787f50cf6000c00ec37f03160072270c16702550cde31f87f70c761fec1a58d390f2a153c57742a3860a088c0b3836106660c9419587fd0fbe1f3406687f309de0a8c3fc85a909c21fc423784af0fea0cdc18f44e182ce133c29384ad87da0da2151c2a306d50cde1f6836c85470c140b384cf0b2e04ac13880af049908de11181670f761ea411b83610c5e18ec31e87fb21b61fe211bc7a904460bfc18687fb0c66188c88a414f803e0024002800701360264010802501f603cc06f816702c601b40a78305046e04fc0a080710546119c28a851f08f6121c2408337044612b41b08333064a0cac34284e10fa620843f190bf095e2b9c40e44e186660cac3e28ae70d190cde037816300da42843d687b30f56033431a86ab08421ebc33d8792854701c40a0813f02c6025403682a309c218bc31d863d066e) (ReplayFast.packedGroup 6 0x18fc4ff833706ba0d640e881c9002608d44f0852b167e0d4c00180af15da09b45b282d384a225fa11ac35306ba020c0fb86390006013400f85750c7a280431d8a030c7e27fc317851906be0d641a5803f00821cac032880302c6087c1f580a308ee0ac432686510c96190c34386cd0ba6169409580e9015e03f407f826d053227044fd897f00460bb411a85ef05a50cde04186390c7a280431d8a030c7e27fc1ae8359128a153c5d1852b0a5a278449081d1007e1cac173887b00ce08da041c08302ee07bc330408386d218e419b803f01061caa19bc6390c7a280431d8a030c7e27fc28f835f06b20cdc2c2897f02e619f219bc661009a05b431e8639140218ec501851f06be0d64041872b0d0a21ec03484c105f205cc4bf82ab0d4602e419b46a382be4382342c35f0cc218e431d8a030c7e27fc28f835900b619f64a2854f14da039c577867d1005020e04a80830cc305b431e8639140218ec501863f13fe147c28c835f06b20d4c330852b0a5a278449086850e561a940b186a302e625fc179812f10f61af4073880301722bcc2b78aee8d7b0aac00f8041100611dc05c80dd04ba42cc32c46ab8a46147c1ae8359007629fa354c01b039d1a8e31c863d140218fc4ff86610a56278429689210d0a1cac31d8a030a320d7c1a989450a9e2a7402986a28d4b18e431e8a010c7e27fc330852b13c214b449086850e5618ec501851906be0d4c2c2897f02e6251417386a28d0b148c1af835d007e02b2330c6390a320d7c1a986610d0a1a8e097887a8cc3198434fc63d0c7e1512342c6390d0a25fc330863b140618fc4ff852306be0d740b981c5128a02b4173872a8d3718fc31e81b30a891a6634c8b548d0b18f431d824f0b3a1a1234cc2970d1b09fc01146858c7a18e4500863b1406161455186610c7e15140e2800514e1198654c800b15d9188e05884328aeb18f431c8a010c76280c1ac83530b021614139897e896f199436d865888cf258403989f6867f1914360433781ce200a18fc35906a61604139430f802e02aa173c11303ba153c029806b153909de2eb821987221b44361869a83cf005c001407f86ba0d6484c40238c7e18f431d86390c5e26ec4da89b900fe264c1f384730a5609dc49c82190a9e15d435f86430d320e44011804d0c7209643ee807f1326148c1af835d003e00b4056871e804718e431f89b500fe264c1f3863d137214ac31d89bb04ee24e42a7862f043215d435e86410cf2008c5d8858512f20bdc1ac835303ce0a860b6827284ef18e4011863f136a18f44dc807f132614ac31d89bb06b20d4c150858512f209dc4ca854d174609cc31f863d02e6152a13bc6390c7a26e412c87dd0562058403f899308e618fc4da83e704ee0b9c026806100be218c38f821f096e193c32886530c82190c32286650cb61a44359862301b50b9e13b86390c7a26e431d89bb054216144bc82590fba0ac431f89b500fe264c295847307ce0d741a981f702da05cc1c889110d3a08740d586490ced0a8631c863d137209643ee82b1004618fc4da807f132614ac23983e70c7626ec3178bb10bae153436889950c8a1a6c1c882778c7209643ee807f1326007c016830f0e3d07960e281768047008c31e863f00fe150a011c6390c7e26d431d89bb0c7a26e403f89930a562e8c2a689950a9e24e42c084730a3e0d7c1ac81e5009a017c030871f10c6008c158827683cb18e431f89b50c7a26e403f89930a562bb431d89bb1746153c49c851f0a320d7c1ae835906a607dc097886303ca09de07187dc83cb05b431c863f136a18f44dc807f132614ac239862f056202e42eb89790da205cc32289110ce6087401881aa80ff148c0f2801f0a3e01fc1d485290c7218fc4da8337132a0f8c31d89bb0a9a12f431e89b90c5e0d641a98277009a0eec35086a30c82191435e86dd0aea0cfc10c821d0c1624e448885810b0a0b9a03fc6390c7e26d431d89bb066e26542a68a5107c612f40f2801f0c7a26e4317835d06b20e5c2338ba30a5a24440e881cf033209dc02683bb063e1a8432086af0a1201fc041c1ef00cd01fe31c852306be0d74055808300fe0a8213bc639066e26540f2801f0a460d7c1ae80ad04ee1c7a233c6390c7e26d431d89bb066e26542a681e5003e14441af835d06b20d4c1a5801906fa05648728b0f135a230406487dc866f0d8c31c863f136a119c48881e5003e18ec4dd851f06be0d64330854f066e24e2330c63b0c7226ec31e89b91346160c3308bb088cf079400f86390a3e0d7c1ac846715de039c3ee867d81aa2c3a330c63d0c76166a18fc1e5003e18e431e89b90a3e0d7c1ac8477063d008e31d863913760be4260863f136a0fac10f81630c7a26e4317835f0bae1b2c36686410c86199432886b10242027c28480e9027601b401188c088cf18e431f89b50c7626ec2a789390cfa079400f863d137218bc28f851906be0d641a983631346160c23784b90cc214a42eb86cb0c821a9c21180e70fba02ec23346618c7618e44dd8363134618f44dc85830c7e26d40f2801f0a9e24e41ae835903a205cc2d18ba70afb15bc5dc41e58c7218f44dc863f136a18ec4dd835d06b215f4294852d1222079453681d10a9e153449c899502e60d8c4bc85a30b0a29c20f2c6390c7e26d431e89b90afa14b4488863b13761984020803f0fba)) (q (ReplayFast.packedGroup 6 0x18fc12c882b0e6606a43238523013206a431c863f0e662864341897300e62afc55c8775878e2aea341c35d0696054a323c0010c7e18e431e851106be0d741ac834b0032006c0ac81cf11f61de42a18a31222e032450c8071155d06a631c863f0e66000412c882b02c20134498802b0436191c0a781a90c861944051809d07c201b450c91170eed06a610d802b0c7218f431f8a47056211dc0b0862f0a46147c32d86710d9a036c34183a90a5206a42ea817d0b4a1df2341c0010c7e18e4288835f0696445c00c8a1914b2056403888fa8c8f18e431f87331262086c12c882b0056000431e8a47056211dc0b0804d0c762924317851f0a3214441af835906a60d2c00880150026012c0ac88fb0c8e028c32886430cb61b3406d877d0192031c2d28a310046174c22e82950b061614510898706c6103411f8065022204aa323c6390c7e148c3ba425d8c7218fc399825d0d060f841f48a1913e2000488b85230a220f4a12ec6390c7a18fc523825910560ac423b81610c5e0d741ac82130436085c4b9893112aa062c12e80dd14ba197c00a864715961b4c0f7877d0392169429485d48d0718e431f87330c7a291c12c882b056211dc026863b14920d741ac8785003e00b401589f112621aac2948789038e09744aa80670d06160c3c3c36314411a0e31d86390c7e292417b816d0c7a291c12c882b056211dc026862f0bae1b2c320867903c1097600f835906ba18e431f802b12621e240e3816d005a27c435585290c7a291c15884770c762924317878701be261c2c2868304b91e2631f86390a220d7c1a5801703162ab40ac897300de23ea3c3c63b0c7218fc524851906be0d641a982f905e60bb4446898713ba04ac06f80f9002e062c47d8aad00de25ca3c2c16101ba028c3c1c65b0d9e19423bfc5230a3e0d741ac81cf0752053a3bec63f0c72147c28883590696118c14e8a310196008a3bcc63f0c72148c1af835d06fe00541be8a19015627c4399802d00e229623bbc6390c7e148c1ae835f01561ccc3bac51107c20f5450c476f82be03b426e910d02411db635b865e805f14bc017476996ee2e241e38ba482470be4091446b8b0a11aa2bacb6b16b20d641a5857516251af614280228aeb0a542ba46a58c7e18e4352852b0d791a9631f86390d4a27c21b3c35d06b20d9a330c52d0cc11d9e32d86cf0d611d7632286528eb319b40a447578dca19b23a4c2c904791d1e0d881788e8718f431c85bd086a101a3a0cb0f16ce0d641a5829917661cfe14080228e5718f431c85be8e3f0d641a582948dc701940fb430f96f62e642208bb2810718fc31d863901060c3c524469996ce2ecc1ac834b0d311af629889308d4b14b448f402f805e29aa351c82d0b56208233ec5ab1461119e31e863b0c72292c2d58a36861f15444ab40838c7e18e4041423586ba0d641a9834b002643920a7c63f0c7a152c31c8a47105624c44f88531006229aa070cb6d20d62d6a041c54d0aa6255201cc039029e1604169804d046a14a4041863d0c72280431f89ff0c5e148c288835d06b2038412c880302c211dc2eb86cd0c86194433e830f0e56087c1f580a3013e007c03681c70036062c1ed84668cfb1a7c11a40e1846a18fc31e8545010618e431f89ff0c76280c33e854f128a000c11a814f06a60d74169863d0a4614641af83590d4602bc2ce812b048201941b483a70156071c10480e08d47053c0419066854f0d641a582988073020c31c863d14020d641a982af05560a9c490897f004600e40018685848209b20a7c14f010618e431d8a030c7a280428f851906b20d4c1398259086625fc40189f904b71614837414f829e08cc04186390c76280c1a982350a5218f4500862f0a320d7c1ac80b304b209cc401897f049611dc15882e104b604ac05c887a861f148c1af835d06b200d418781c684b71614179825b0d07175c34186db0d9500e631e86391402147c1ac82b1100600e4855414f8c7218ec50180830c7a28041ac835304de053c4bf467d81062d040078aee8c9b0e9c1b442e78c7e18f40dd854485a7020c31f863913fe18ec501835306ba07dc4a282d30e560b9c11b887a8aeb09f401142d386ba148c1af80ad015200440018639046e21ec31f89ff0c76280c1a9835d010607dc4a2854f153a2d041ac8aef022a2c9c05782d316cd0cde3248656846b18f431c8a010c7e27fc11a89210a5a2bb419b800304b2200c586857501aa004453545758c7218ec50180830c9a18f4500863f13fe08d4490852d066e000c33e8b2305c227041768259100611dc11982af0c5e14441af834b02b2237c2ba83130bae0b2c85c86c88cfb020c31e8639140218fc4ff8235124214b459f851106be0d2c074868516a6067453580110cf91a1631e8639140218fc4ff8235124214b4591851106be0d2c00b867d961a055455e813311bd0cde19b864c8cc300ac535464d8c7a18e4500863f13fe08d4490852d16ca020c59f835906a62bb4169c26d05a50cde31e8639140218fc4ff8235124214b4041833706a60d740fb85190a220d7c1a580af04b22bb40958b23161a0554401806501aa237c3308a6a846b020c19b835306ba07dc31c863d140218fc4ff851106be0d641a581d10392004c11a89e10a5619345918259161a055402288df0cc302940998abc8c9b020c31e86391402) (ReplayFast.packedGroup 6 0x2240b6817312aa014c10b836300720f9433f40898c5e0d741ac835304e607442c085290bad021631c863f0c7a291c32c8085010f096441540858556057c23b80b901b101e631d86390c7e292431e8a47009a0964415816108ee0ac40448987010a097404286390c7e06a447d807904b220ac0b0851906be0d4c09580e901fa021c00189dd0dae03fc189864b147a19b426e8146810f18ec31c863f149218f45238089130e161417980790c5e03f400189dd01fe28f425985ef0c0d021631d86390c7e292431e8a470112261c2c281a911f601e412c882b056211dc026862f06b20d2c0638023010a0a642d285d30d9619043328211111a052400180b10b3a021a108c161098202e409141498a320d7c1a9812a810b18fc31c8259105606a447d80c91462021403c851f0a2213fc84d845e811318e431f807904b220ac108808509fe022482b8003016609040a483170045022610886390c7e06a447d807904b220ac2ba8003048202245894575842218e431f80790c76292431e8a470a3e14642c18a21213610ca151c2a315e913fe31e8639052216fa271c6c30ce50846108835906a609b418ec1ef02ed084631c863f035223ec12c882b06b20d4c136827102da05cc4aa82110046031c17b872b062f18e431e863f148e147c2888b1508be19f217bc63d0c7610b42cd42118c7618e431f8a4905ee06a447d80850c7a291c12c882b05620584026862f031225cc18e821106790b2e367865a835301e40d48003050714441af834b015e05520d4c359069606a414c8079000618e431f834b0a220d7c0aa80e90b4a18f4523825910560ac423b8161009a18ec524862f042602c4446808709820be42c081210506174a0d4c6390c7a16fc0d440878c7618e431f8a490c7a291c28f851906b20d4c1388433010d06a601180790352000a12ec88d098202e409184b701b1096e3478340835318e431e863f148e147c288835f069606a42d58a3108be02c40aa41a98c7218fc12c882b0a3e144412d80b1162a117c0d4425b8a220d7c1a58154842714641af835301ee04aa04ec2c913b9021603c86390c7e0964415851106be0d641a9834b010a000c109825b04ba0274138425d8c7e18f431d86390a3e14441ac834b20ae0a542cd8023019628c4207872b08bd096e31f863d0c7618e44c3859d0c7618e431f8a490c7a291c2c2851906be0d4c12d42138c7218fc12c882b010a01e4001863b149218f4523851906be0d4c0a489870b0a084c12dcaf50aea02e4057812b1119084e12c80850c7218fc4158079000605240fdc63d0c7616720d4c0cb1461052631f86390a220d7c1ac8353069609b404ec241015e008c0aa80c711f502260638022810f288412d8986810b0d741a58085010e083a042cb010c7218f431f8a4704b220ac1588161009a18ec524862f12e62c440ff81fd03f62abc044808502da07bc4aa82f7067902660598270810f2c0404381f9013202140f7908a813301e412c80a50086066c0c140878c7218fc4b98087011301b431c863d0c7e291c12c882b056211dc0b0804d003e029406d87330cb6084c32186510139021e58080790c7218f41ac834b010a07bc001817b03b6090c14a8b03004616fc83d408594be2c0431f863906ba0d640e38aff033a24c203cc6390c7e09644158085010e006403e8a1900f22c1458883c7160d01e631c863f010a0964415808700f223ec03e8a1909c601ec4b9831d0032004400b877f0a5201b431e8a47056211dc0b0804d0c762924317851906be0d641a9834b0efa031c2d280230baa0a5436486cb0c9619043368665029203a4095888d098203ac09189dd017208fc4c340878c7218f431f8a47056211dc31785230a220d7c1ae8359069602ac00a8013006e00d40ac86a50a9623ec5868abd0efa031c09f81330b4a008c59185d5052a1b243258687046618ec31c863f14920b844ee82ed0595021631c863f06ba0d2c39981a9010a007c0088015002600ec4f883e9010e14a4044820f12e5022631c863f0a220d2c1af815911f618f4523825910560ac423b8161009a18bc109806f01462abc328877d0c86169436685d4810f18fc31c808500260d74399801f035200ec4f883e906b207240b686390c7e09644158161009a18ec52481ef12aa0bdc10b81e1014619e436d864e810b06a431c863f0e6609644158647010a27c4016808714b2299431f86390a4614441ed8a6f079a2862043c0010c7e18f400b854300fd02160d4825d0c7218fc399863d148e096441582b108ee058431d8a490c5e14641af835906a61aac294809900da005c0438a1907c20c5c4b9808511f6138c044833b042e255406f89870b0a02e42eb888d0d9204ac32580e90eb1022631c863d0c7e291c12c882b056211dc0b0804d0c5e0d641a5809f0ca21914321831901110c5e31c863d0c7e291c12c882b056211dc0b0804d0c5e0d641a58213013e19443228643062e022636680230baa169414e40878132005c03681a90d5614a431c863f04b220ac399825d0c7a291c158847702c2013431d8a490c5e021c04488fb12e60c741098645013e027427f83e501aa00e40a583630cda288432585830d92175a322c6390c7a18fc52382b108ee058431d8a490c5e0d6432886530c86191436686910bae0d042c282f7130e037c4aa40998c72)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4317852b04ee112457640578c7218ec2c0863d149601e4317835f0a3e0d6402b89f50ba2007c13b82b101c620ba2e8c0790c7618e431e8a4b0a562bb4235c35f0a3e0d640738a6b06cf112441740578c7218ec2358989111e18f4525807906be148c28f8359007a039c1d4882f00ae10e40348367126a14b425bcaed14d6112606a8b0c887318f431d82ee807b18ec31c863d149600f415782b1126a0104417403d8732007c17b85810c7618e431e8a4b00f218bc28f8511007a20bc23b84390a5a24d401f8737043e0fac2e885d30b4a116c51b844914060d8c51180bb15d612dc571444982be12fc02a80a30cae194c34b86c30d721974284844901b5174603c83eb043e18ec31c863d149611dc0af86cd0da61b3c35b86510cbe028c06e80550176280c1b18a22887318ec31c863d149600f441784770732007c17b815f0b0201e4317851f0a222bb45cb85d701761b343698a230d9e1adc1b186b10cbe280c06d83e3097e10e42bac45d146d00f61cc801f05ee057c2c0863b0c7218f452580790c5e00f40208737126a087c1f5852d172e2ddc25b85d10d9a166c36783630ca2280c02a80a2896f18ec31c851f0a221694220845b146d09de1f3852b08e609da235c63d0c76093c2ce442185321082233cb77172e2c342218a36884717040ef442183be26ea1ddc5230a220f62017c02f13e9052631d86390c7a292c28f851106b20d2c22f8299146e008c2d580cd162902760a4803880af1464291809d0782015a041c0af0005015e1af83590a3e038c1a98519025e18e4291835d0072020c5778b0f153a015c18b80ad14da035437c431787320da2169c2e10499077e31d863908ce077c51b42ab8e8610742cd412d8d6e19aa04ec12d0c7e18f428f851106be0d6404e905705561c7c011872b000602c407180e108be07ec0b98317063e1514169431f87320122169c6390a460d7c1ae80ad063e0b4c398431f8c7a18e42d580cb12661cd40158a5e862f18f431c86a285a701e431e8639146a198449642ab813a18f431d859d02e607540ca41df81962c520d4c1a9110e21c4078884a835306a446a80ed13ad04b6155851906a60d7c09686390a460f0401c82d301062c9c0ef8bb71716126444342d386a60d740fb905700060bdc05a42ab8a321444252863d0c7641c42cd425d8c9219ba108c51f06be07861ac80e30089077e5938a9d022a2bba0d4c0ef01d623da0a7c0790c7215bc2b08b27176e2e2c24c8a12813b0d741a981f680af015402b8854810b2d4c5d4827f16c901e631f86390a320d7c1a98079010a04bc446408987320112042c0790c7218fc291835f06ba0d641a9834b010a022405690e50e6620ac04e803900aa295c06a8a808293020c54e409d8a4601e428c83c0811318e431f801f04b220ac31d8a4909820be404e863d148e11dc15880b702be022204ec63f0c721464288835f069603a40aa88fb01da129c51e408981ba12dc08f408785f2130430384210ba5021603c8a85010a18e431f807906a60d7404381f712aa077c57f40858c7218fc04380850c821b6431d8a4905f2130431e8a470c5e11ac305831f130d021e0a480850c821a9c31d86390c7e2924260863d148e147c1af8359010e0d8c510858308de108c05d80e31055021e042864101120524043803900f218fc31c863b149218f4523851f0a320d641a9809d0b0216144c3843304e202cc542863f0c72015439980370005027604286410db2199431d86390c7e292417c84c10c5e181c0a7863b0c7218fc52482f90982057c03c83530696048455180e920ae0b8c04e8a90829f18ec31c863f149200e417c80850c821b64260862f0c160edc58340878c7618e431f8a490c7a291c510858308de021c35384c10845021e31f86390176021a0a4c36b0c7218fc565814f0292261c05c8086829f18fc31c863d148e1a942a58b0c829302240b680850c821b6433c863b0c7218fc52482f9098201e431785230a3205cc0d881c512aa05240a785810c16020c1e082d2829f147c28c835906a609c421980b300fd052631d86390c7e292417c80790a460d7c1ae80a90e66014c10b81e081130214320863b0c7218fc524863d148e08442c28987029206a403c86390c7e148c1ae835f015a1ccc31d8a490982057c04286410cca084431e8a470b0a261c0a4812300aa0b4c0448786829318fc31c80891442148c1ae835f00f202b439986a10c762924260851f06b20524073882b06c600e402a83e5029e0eea108c63f0c72021432080891442148c1ae835f00f202b439986d90cca18ec52482f9098218bc28f83590c160844073882b0172261c0a48363007201540a7c08314ae05cc0158930829318e431f835f06b2147c073882b0172261c291835d00f202b439989f1029e05240b9805312a9084631c863f0a460d741af8079015a1ccc31d8a490982057c091805505a60d8c0d4c9f10c7218fc291835d06be01e405687330a3e0d640738a5d005a20aa044c6390c7e1a9c31d8a49098218f4523858308de108c31f86390a3e0d7c1ac80bb0111052631c863f0a460d741af8079015a1ccc28f835914ae00b4044c0e71055021631d86390c7e292417c815f00f218f4523852306be0d7432c86cb010a261c12c882b08ee0ac406d80d9003e02ec0568a210e6600ac016893113e2) (ReplayFast.packedGroup 6 0x147c28c851106a60d2c00f80370a5614b44fa8935022e010401f882f0e6e0584158847707d6087405187850caa195c32986b70d2e1b0c34986b90cba036c0ac88fd019228dc22e8119046a03ec0954235807a18ec31c835906a6223c05d80b9144626241b1827302e601aa08cc63b0c7214441a5835f02b223f4317851906a629ec097813f0282223c1a081190a11087631c863b00f218f452580370a5627d42968935007e1cdc10e81b100ad087602680790c7218ec31e8a4b006e14ac4fa852d126a0104417852906ba0d640e481df007a18ec31c863d14960d641a982a315ea09cc56b84ff1312094c56f41df807a18ec31c835f0a320d641a9812f04e6054e44780b9131100de01b83a7006e045c03c863b0c7218bc2918511157a2ddc03e81530ae60f7c0ef4153806e00f45d38117003e18ec31c863d14960d641a986c10d8e1b0c34b867702a620bc0208935055e06ac0b6821995da09cc12b898882a719743688a4f16ee18ec31c863d149618bc28f8511056211dc2ea80db0b4a112c21c411780f218ec31c821d043e24d401f873680fb18ec31c85230a220f340ef40578a4614441ae834b00f900de31d863913ea007c1af85110696056447e8259105e00dc0a98b0c806f18e431d8259105e27d400f863f0c7a152c0e280570c7618e431e8a4b056200f403c862f06b20d4c1398989006e09da02bc6390c760964417851106960d7c0ac88fd13ea007c0a98afe806f18ec31c851106960d7c0ac88fd04ae054c56540338c7618e431e8a4b00f20d7c29185110696015c4fa852b022e007c00a815911fa00dc55e8b0d02a620bc019873700e2077e1ed8a1c82a718ec31c863d149611cc03c852b07ce18bc28f85110562032451b84630b4a08642ea40378c7618e4288834b022e004c00a852306ba00dc39b807d87b6083c03e41178c7618e402b89f506be148c28f851106ba0d641a580ab0e6e045c00d80e502b220bc47e802d14b201bc1078976822f01e431d86390c7a292c02b89f50a56148c2888117157a2ddc5c483d50792287208bc6390c76148c1ae835f01561cdc02b863f0c7a14441a5854b07b6054c03ec63b0c72287403c89770ac201f202bc11700ad01f631d8639143a25dc0398abe80af18ec31c8a1d00ae01f439b835f0a220d2c0ac88fd00e22afa06fc6b70ca901f61af852306ba418202bc63b0c7201e431e851f0a220d741a5856112ee083c11a818f003620bc4dd85bf00ad00f631d86390c7a292c03c862f0b0200f429481df04b220bc0b082b108ee175c36686cf0ca21afc06f804d00fa00dc39b821f07d615cc051802d005627d449a8117143a1a0c2ba41178a4614441bd83da806f18fc31e835f0a460d740558037006a152a03ec0df009a18ec31c863d149616040ef8259105e0ac401e85290c5e11dc2eb86cd0d9e1afc328816100f201b404f873700f601f44bb8a1d042a0f7c2b08572813f087c1f5809e81bf18ec31c863d149616040ef8259105e0ac401e85290c5e11dc2eb86cd0d9e19440b0807906be14641ac8353025e223c1d58737043e0fac233811700da005c04f80a100a60154016802b12ae280c4fa893501be0d8c2d141178c7218ec0ef83ab0e6e096441784b7022d15d62b08976896f12dc04b8aad01aa2aba25bca8101aa2a1208bc6390c76077c1d5873708ce01e41f583530a320d7c097888f0c7a292c2c08259105e0ac401e85290c5e11dc2eb86d30d6e197c36686cf0d620584288834b14b2295c52e80db022e14240ac814111f9119e03c821f0c5e18ec31c863d149616040ef8259105e0ac401e852908ee175c36686cf07d619440b0835f0a4614441ae834b003e00540098011014205641ed820f11fa287403a897687570d7c291835d015a004405441df807a077c1d383aa8873118c51b43ab8c7618e41d58259105d0eae0ef863d0c7618e44fa801f0b02292c03c862f056209da0efc3ab007a0e5c31d86390c7a0d7c1ac851f01ce20bc28882f708ba10e42ce844903be26ec1208002889318f431c85bc8873147c288845d084318f431c85bd0c7618e41ac834b08410eae31e803d029318fc2a1405788c6077a01ec63b0c7218f4525807906be147c1ac843901ce20bc01e89f50a5612da01ec63b0c7218f4525835f06b2147c21c80e7105e11dc158805706a6146401e812f009a04ac2c080790c5e148c1d482f70006084c07f80af11fa290c0a485a50ba6166c2de86cb06c60de436d8a03143a1a841f184b1075510e602b83530a320d7c01e812b01d2160431d86390c7a292c03c862f0a3e14441ac801f000603f4058821301fe02bc4ef88fd1486038c0a4831302ba137441785a5056211dc2e986c90dca19b413b814713ea03241cc857480af160431d86390c7a292c03c862f04b220bc1588057003e174402b80150c7618e431e8a4b00f2147c288803b05ee24d422e852d08cd015e31c863b04b220bc31e8a4b00f20d7c291851f06ba11244fa86ab075224d400c866101561cda01ec63b0c7218f4525807906be148c1ae805704b220bc01e8449087227d405686ab0e6e182e3308934807b18ec31c863d1496096441782b1111e160403c862f003e00f42e8c27713e910e631c863b00ae0d7c291851f06ba11244fa83a9087200640558064889318e431d8259105e18f452582b10b02)) (q (ReplayFast.packedGroup 6 0x1916494908f13cd12de31e863900f21a9425b852f13e5190e296852f12bd19064b889010a622572311c44b06ed182e1a58359052e2afc5598ac3156a182630b868c8847108c5d445d1800e29da2d1c43506ed15d631f863d0aea42444c7852d1321161e070827f050a2c0a2bac63f0c7a2434487852b120d15ae4d3890b0a5a26a22b1cb9316e618e428f8511160e118c225896c8ac32494493852b122912de31e86390d4a24ca258c35f0a3e0d640d28a6f0022038c024446b84fa08f2233c6170ad5045e31e8639022d10e62258b0c88472e945868b650c2e1cfa210c5110a3e118c31f8639177e2f1c5c281311632112c201ca0d0abe281a08bc117080616a42d38958880718e431e8117004616ac4b643e786b20d2c14b808500450f8e295892a87bf09fc5b143ab97820bdc5cf4367945217b451540978a46147c04b42af96aa2ecc13f8b66854718ec011898b0bd6263213bc5f10bde00ba120c0af046b0a74126421d927a17b44a9421995520edc5db41e18ac6158403c41df965212645df407380e61c3c03a871680e701c403988aa82a701e42b0896e82930f2c1d7412f89320ec2095c15f01760ab406e4119845202a208bc95b20b625aa07fc5670a5a16c2073c30d0c2502f61fa84c50a4d027631b857281370ff405440998c760afc2ca85e4812b059c097407d8166106a02bc2f90c110106285850f078100f623d84ef07de149a01dc2b108ee14243b380d8805f00f400186390c760d7c1ac802f0a3e0044072882f002e00ec31f863d008209d42a2819b00ae061458080d514c5015e0c28ada808318e431d835f06b200bc28f801101ca20bc01d80370c7a26ec211863d0c72147c28885bf08c500f603e803b007a18ec31c863d14960d7c28f835906a6010457a83a701ce20bc02b8a230b0e26241388241050626ec56580c711f901f6000803b0c7618e41af851f06b201041d380e7105e015c51180bb043a223a02bc03d0a3e146421980b3081e1082020c057007700bc036803d0c7618e431e8a4b00f20d7c291851f0a320d641a9809500fa288c23780990a5614b44fa8935075200ec01f8041003e045c0018737105e058c1f580a10562194c361865d01ba02f405d8989111e09c4057812a81332bb431c863b00fa288c31e8a4b007a2e9c2c38989012a00bc291851f06b20d4c20f8271172e0dac0598097800600441d4407d805e18ec31c809700fa2bb4001801108d501f6576803d174e18ec31c851f0a320d641a98433016601f204bc095005e01b401e863b0c7218f452580790a46147c28c852b0a5a27d449a83a906c600ec01f801f022e280c001873707c6058c05086570d2e1ae4219840f082228dc52184b10135025601780190006025c04a803d0a3e14640599080812f02540178019007a147c28c836b0006188c03c863b0c7218f452589f50a560d4c1a582e316462d9431d863913be0b245d64095805e006431d86390c7a292c03c8399012a14b449a8099000600f431d863906be147c28c835906a6027405880e3012e09c42198119105d027601e863b0c720d7c28f851906b20d4c0738097025609c40a9882e813318e431d863d149601e404a852d126a0e6401e835f0a3e14641a98099016602bc12c8433012e04ac4178a230176223a04cd053005d02561cc8a6b0c7618e41af851f06b22bb4073836680fb09c45b28255131100de31f863d20fd00be01b8095072e025401780370c7618e431e8a4b00f20d741ac807d0a5a24d41cc81d0812b00bc31d86390c7a292c03c89f50a56015c03ec03d174e2cfc31d863906b20d4c10c40578c7a0522019c2af035500be01b8033007a18ec31c835f0a46147c28c835d06b20d4c0178737015602a41cc836b06d210cc02f8003013205ea017c037005e0e641af802f012a00cc28f81e0805f00dc31d863906be147c1ac80e7105e00bc026805713ea01f452e802b126a0e5c04bc03d15ea18ec31c863d1496147c28c835d06b20d4c15181cf09fe09c44c4858714464144219407d8c7618e4026805713ea0d7c1ac851f01ce20bc04a8037006618f45258079043a0e5c11a860a80af18e431d835f06b2147c073882f0c7a292c1c88078805f18e431d835f06b2147c073882f02da01e428c8353025e03fc44780bb0172288c4c4805700a601544ab8a0302e60d8c49a869f005d015e31d86390c7a292c03c83590696295c1c8802b13ea24d41b18a8b013900de31d863906be148c28f835d06b200dc055873700fa039c41780ff03be025c02b83a8812f01f431c863b0a460d741af803701561cdc31e8a4b00f227d42958277157a29ac04b8a9884ef18e431d852306ba0d7c01b80ab0e6e015e34d805681ff2a0452e8097155901f631d863901fe0134291835d06be00dc05587370c7a292c03c851f06b2039c417839113ea01f40158935046a09da03ec03714b2299403e8a6e872311dc1f5821f02c614ac01680a30722195c34b869c81ff00cc001863b0c720eac4fa852306ba0d7c01b80ab0e6e00f431d863906be147c28c851106b20d4c073812b105e02c407f802d086611745218a691446100c51b43ab806600dc10e8277955a2b8c03e8af2843b00f431d863906be147c28c835906a6039c095882f000602c405790d704e2046651180bd131100de019863b0c7218f4525807906be) (ReplayFast.packedGroup 6 0x12941b342a7854e08fa252c3d309420f9c201c6470a4614441e986770d3e07841e38abb1726082430b856287cf146428884a10a3e116c34e8b4f078e19da1b3c5190a22128428f845b0c7e18ec5cd86bf175e2e3c1b3849303ae2894514854f129908fe10480170331077e28f851108b6148c1e9814f8c8e146428884a10c7219dc1b383c705c22e4c2578617145502160118bbf0c7e148c28883d3094901fe0be808520ea021431e86390b7a10d403f8b95170a04c41bb407f810a147c31e86390b7a14442df845d0a460f4c059843504ea053c170807f03be2ddc36c823f055f01e431f863b055d077e31e80850c7216fc13a85bd086a147c288845d016601fc11f863d0c72168c2de407f82fa2dfc1bb869f157e01fc8268ba50a46147c1d484b10309053e04281df0a22148c1e9851f0c7a18e42de845d05ee18f431c85bf04ea08fc392814f213a2e8c2fe8ba6847f07840c3414f8a321444253863f0e4a42740a7855f0bd6283a0efc0850c7a18e42de85110b7e1464253843504ea2dfc5d28b8f03be08fc34183750a5e061211fcbaf171e18fc31e863b03ae08fc2ce8bb90bfa0ec44a98551147502160be863f0a4614441ac834b07a6021414b8403177e2dbc5e383e704fe1296843818688070214291851107a605f420183e70c2e192a1f3c07907ce15bc34c440382fa0d2c1ac8297061e2e941f18185212219241ba4085810a05f412042af938e17b450b4181878e025e1b990a9212502160be863f0a46146428883590696025c14b818107a6129c0428b95177e2dbc5e38bad176e04c413f856f13350216291851107a605f41a58359052e0a8c04283e3055e15bc03c86830c2e161c33f43e396d209fc5dd4097812e147c28c851101660f7e25386da812f05f4291851f0a32144422d84a107a60c3c04b82410cc2197c1f183df0d462e54098840287bf05f41a58359052e0d9c33283df05450f8e0be834b06b20a5c291851107a6147c22d81d70c8a1a8c5ca81310d6109061ac834b05c2090204bc30f0a321444250851f08b605f41ac834b0cda025c2578297030219841518683010a15bc157430f96fe2e0c5bb8b850db2045e30b8078812f146428884a10a3e116c33684af012e0d9c34186bf0d4e15bc187409782fa19b425785230a220f4c28c84a10a3e116c31e863b058e07643328097047e167408b8441061e19e45ce41178d5625a40f086c2812f148c28883d30cda146425086650a3e116c31e863b06ba0d6425281170b3a415c35b824303921a7c0f0876907c6025c55f465f83f205f407081868c8b146428884a102fa19841a58359052e19943438117004607841ef865e894b144428c84a50a3e116c31e852307a619b42578665022e1adc3b481e10c8a2ee42e48a268e6f093c11d43df88820f7a39ac27304951cce16490628e4b18f431c85bf04ea061a1f1c3e3096d1c7e24b840a8e3722ec038871a8e3b005400147178a3e144436dc463083516b631e86390b5a416401145ad8b4e16b44ce46d996fe15bc5bd46d78c92112c2b78b0e8da3004c00146cd917e01c438e46c98b9216ca2b0c8d900e21c92298c63f0ac21b24298852d13c51b2631f863d142a14bc4f243e38d920f8a365c28516211b262d685748d8718f431d8bbb174a2ee45d785c9146617f45df46c18c7e18f431d86391386281c5068a091416248c29685ed1759195632a8a0c8d7f19145dd46b18c7a18e45068a09132e1ac42d48bb28cbf18ec31c8a0d1416100c5cd865f177d1ade2888519094a147c22d863f0c7a18e40fc86ab0d4612bc5088a0f1426169c2af8bba8d57100c3558bbe8c8318f432045618c7e18f42b0456b8c7e18f42b546a3970a1a8c5e3469d8d3a2d6a358c63f0c76281c505854f128d1a9e5bb8ba908822e5a34fc6a70d3e2dfa321c52d175919063208643120614ac47f46ab8c7618e428c8511141a282c33b85ed094a0b844e1469d969a11045a843e38c7a0f8c34e46a787960f345b946a5969a0a1458246a388822e82350c5110a4601b41ed8bbf16fe2e3c32283c90ced19165bf844117350f8e31e8645211e0f8a34fc3c9171d1a7632289e90a5a2462343c61716ae2da45cd8b8f04fe1a1a257c69d095e2c8234ec49709262c7a337cb9b17762d5c28f851106b20d2c14e845f0cde2c42347c5190a22129c346c0b109410a8e15182770c76008c15185ed13611a1e011863d092626bc2d3840a8d0718fc31d8079147617b44e8467f8c7e18ec03c85eb142d19f61da83688cf317f42fb46778c7618e45058a0d0bd628121b3c63b0c720d9c13b89cf0bd62732339c495140919be14284451349199631f863917762e4c5cf83c709261992336c66d02622e52336cbc7211a2e822fcc6170bf119ae24c83b28ccb412c4b243678c7618e41b389ca8c8318fc31e86408cc30d2c1ac82970c762efc5ab8bbb16d22e6c13f8441004626ac32fc5eb08151966070818716ad192e1a58359052e03845dd865916b519265dd844b1621191e323864b1705191e32486468cb318fc32c465b9436259c2af8a14880718fc31c840312c519660c390870045182e3058ac68caf07e40c34655932e16a450446538c7e18f451685a9134d192e5ba844516091926220844b1611191631f86448b0f41dc5c940e18b0e2c0407082811695191e5cf84431629))) (q (q (ReplayFast.packedGroup 6 0x101a30fc3b5083a0d9230ec6b50dd11866057824a8c270e2c33e461187320054022460f876e0eba306c00f1c4d182e24a840a8c130f241bb4607801e38c2043c633010d00ee0b0803a8bd312d43b7415f82be42ba08ec11d0f4504ae238812a8bcf194c03c40578c66015a091c15f0245179615d90d48bc718f487445d78c6a175a2eac6350ba9173e31a85ce8243057c090411f82be047a2e9c6310c3d16b631886208b4718c430e41638c6a174a051c163014503760b080dc81b3058406c40db82c2036a2c3c6330c0d142635c85088af71acc28445798d5e14222bbc6ad0a110d0634983408ae71a441a0414582ba05120a3c15d028d02860b180a0829705740a545638c7643ca2afc63d1c35039e31d80e6823305ac08c409b82d6026a04fc163013d12c615d90dc815b05ac05640ab82d602aa054c16b015105660b2815882ab05940aa445b8c7e15ea21cc63f0af1108631f857681c705a407144038c7a17a21f3c63d0bcd0f8e31e85e487bf18f42f1415782ca055a1eec6390c590f5e31c862a878b18e4314435f8c72189a187c63b0c250b9e31d8610855f18ec30742a78c76183214bc6cf0ce109be1a0850922461a52120c00f1c7508d67bd8215801e38f2100c4950765077e345834082e309fc072413186821a5c34a40e5830a05c411c40e1814a022a042c3dd0a1e0f5a03fc0e5170a0214070807f0c7a18e42df863f0c76148c288835906a60f4c0ef869b09fe2cd45af854520ce2dec0c68b8104de04c412985fd15721a7c4c041df81ca18f407086390b7e09d403f863f169a15140a9c19b0309039631e80e10c7202142df807f089210d431f85230a220f4c072869b09fe1514833818d0262157c1a9835904de148c28883d30c762efc5b48abf16862ebc5dc82530d3e17f44c0413186be14441a5866481cb18f407086390b7e09d403f8449086a18fc2a2819b030a2d5c8228b4e81c302140708b7f170a2e0c30b802f05ee2e042fe8b7a81c3077c1ac834b053201fc07085110a4604c41ed835f0a3e0d2c23181590402158c2118bc717262c541bb843906be147c1ac81530196033417380e50ec90806288852307b62eec55f869f0845077e03f80e10d3602141ac835301660f7c17b8734826303841ac834b047e0a64070801721360212070c13100fe18fc31e85430716077c070860b0d3e0dca070c51103be148c1e9807f0a52147c07041df810a02cc28c851106b20d2c0ef84a705c208d20efc7170109054e31d8023133e17ac4cc40e188c603845c78bbb177e0d2c1ac829716ae0f8c011861900da18bc21186590c920f1432982150ae6080435d86e50d0103861a58359052e192c070842300460f1c30b8b94829f08f45b140858842053c0428b8516fe2e0c30b8b750c72148c28c851107a62dcc25082af09262ae4509820902a5053e0428131970a2dfc5c1861717060d641a5829d0d4a008a042c63d0c72147c2889049026202140ef830e8263144431e86390a3e4124291851107a60d641a58085002e08fc32a800305060a62042c51f0a22116c28c84a10a460f4c1ac834b010a147c288845b0a460f4c12082a7029e04c2187c5110a460f6c28f845b06b20d2c187856307ce12c45e343e7861e146428884a10a3e116c20141df8a220d7c28c834b09420c3c0ef813105c202bc0ac8110861f146428884a10a3e116c5dd86a1157d02163308297061e2d745b78bc704fe0212187c34b06b20a5c1f3830f078e2e4c3048b60861f147c288845b0c8e19da153c5190a2212845df8b9b171e124c337407f8b0e0a9c03f8b4d0c7a18e42918511170a0c3c1e984ff0b7e2d7c13a866d1572168c5b94587854e18f431c851f0a22412418742af970a2dd431c85190a222dcc250869f0926284a153c07f0c7a18e42918511054e161c2de843507a60abc83a85ad0abe19b61af85110696005c332c65501f605522d6c2a70b0e01fc291851107a60abc83a863d0c7216fc13a8bbf16d216b411e8abf05922ca432fc0b103cd0abe31f85190a2213fc5ab8b5316ba2d545a7856f078e0abc33f82e1094e283a32ac209002e024a322c3cd06ed16b65c785a38d3e08f413b83b28b0f1084153455f8ac60dda252c44306ed108631e86390a3e14448244367879a4232153c36700fe148c28883d316ba129421082a70ac62f1c2d18359069612c614c84228263148c28883d3172a04c42af442180fe0d9c5ae85230a220f4c28f8bc7172a12c409880b307be09342318b190842112c4b181890d8112c61b38bc7094a01fc5ae85230a220f4c28f845b0962158c35186ab0abe108c0c482e10d81157e28885190946147c22d8b9517421a8c3398b2c8963147c288845b0a460f4c1048b950d4604c435544a586ce2efa21cc48d0765108e2d6863d0c7219521b3c4a500fe0d9c291851107a612c421c82a70ac60ddc1ac834b0532108c2d68b930766161c33f443980fe0d9c25285230a220f4c258851f01660f7c23181e70ac60abc2af858708722ea22c3c56f0dae2eca2b1c69f0ee9157e31d86391416270c2f68a0c896318f431c8b5316b62d3c30b83c71436172417b8b58894b01fc5ab84a5054e2afc34f864906ed12961b380b300fe2d5c28f8511171e118c20d848d03ce425c55f43df8166147c28c851105c20f7a1b3c07f0a46147c28c851108b6) (ReplayFast.packedGroup 6 0x65c59c8b9304ea13fc0bc86c116c11af65c3863d0c7617245c8859b083a101c2228b06854701fc15180190d7a07e45c5863f0c7a20742a1838517120f0c3f58b8e903b1af403f81f9169e18fc31e8183033615145c481a50732299a35ec07f006e2e240808b4f171618fc31d85190a220d641a58b070d7a2e3c2b7807913de207414e9051172a12842f589ea903b18fc4c782850e562e4a35ecb0717122d3c5c5863f0c7a0d641a586bd06f22e3c2b7807908922e4c14e82851366169c4d346bd85460064288834b0712024c0aa882700050a8e5ca86bd16c22d3c28c851106b20d2c583829504fa207425082a3058e08f240ec02300fe414440e8b928d7b01fc5a7835906962e5443d905117262e3c30b8b07053a1af2444c9d501d6221243dc5190a2212845ca8abb171618fc31d834b02b22c1c43d82e1163e12bc09988f111ea153c0eb88a290f7146428884a1172a18ec31c8871163e12bc09988f711ea17b44664871815e0442427c2e1094e1062416c54f126d209e31e86390a3e14441ac834b016202bc839845e8ff70e1440787fa8e8302cc3a046a98036065a331c3b500d1180603c854d005d17fe222840a8b672eec8288b9a8427084c00143718b4e0dc2080c07f071604045ca85b307860e1400c8ac707962efa2d9c38b02022e5433e83ae8a63006c1c3452f8a52041c29841e1850216ca0a3c01303620122083c35d06b20e1400a86a882030e2c0f080790a5e213c2f685eb0bfe18042fe861302020dac0a38107083a0bdc3318435080a0ec45c3466380f218fc31e8639144a169c2de84090755051e28c851109420bdc083c3b11721040603c863f0c7a148c28c8511147227644fe84a70202041c1e080e9111223e4026836b06421394090882d0cc609645168757104e03240a3484f8a5e07841c5867d0aa920ae31f863b06a60d2c05880b30d1e0b8c51d827713b51b2e00880fa8a5f078431f863b171614bc3658a3b09262e64415888d176520ae44780788d9718ec31e863f03c214bc52280790d962ecc2e485a7176228bc416859a8d970e2c31e86390b7a20b41b5452f83c201e431e86390bd601fc5d78617176641445cc90850b790786438838b0a5e14ac43d81e10ade153c03f882b1776213c4488b570d960612448c01b03320e1c13a84350b65213e03f85230a2207e4407838507b2060c1048b56905701fc28c851120a2128403f90510c7a18e45cd849312a229040eb882a83c301fc2918511175e07841ec8019070e10d42d78bb320a2201c5cc45af8c2e16ba0f0c84f03c121ee438852b071618f431d85190a2221ec2b7836b1122128451f889389262e6a448c41d05ee162c5dc487b871614ac438887b06d60bdc20e858b1761223e30b8bae911b414403f487b8c7a18ec28c8511173212842498a3e90e32e2c2b78b8e90c7067c0c1481f86b20d2c40f8298909f203c1c2482f806e01fa416c5190a221034250482b8c7a18ec51f85ed13a5207e28f85110166117a40ec617171d20460998076901f0d741a580190036083a406c015070d202e00c80fa90130eb42bc465b800e2bea0f0c1e10c7e18f431c865a900f124c2054805973e185c5d04803878e0dca3ffc1b10ff907860f0863f0c7a18e44b8855d12e91ff600981948ff719040f085308ff329bc5d281a516ad1fde15c83e68feb130c2534225844a116a3f9c01b03311fc6240847907011fbe1ca836a8fdb15bc2ac47e98716151a3f1cb0d16160d823f0c587075a33d23efc1790fbb09d436047db9bd6001c61447378e6e05ea3ecc36d0fab10742c847d183ba42223e6c175069e0d5413847cb860608841b047c9836205da3e3cc61000e38aa3e2cc67000e38c23dfc5c90a711eee13f82388b1b17242c647b9890a038a3dbc22b08b51ed613f87b1830a066c3d847b3838a05e2324c4410c911ec636081788f5f30dc0038dfc8f5b11041ba47ab89960f022d6c1b30329126e24d85ac8f530aec0e747a784ce0922315c4950c551e8e21a83888f43070c3cdc26902f11e661fc81188f2b31740038e268f2702cc1264791878e188a3c7c43520891e360078e4c8f170f243114789837601223c3c2b907c51dfe64280071c9d1df6059824a8ef3003c73640978792025a3bbc00f1cd11dd6209829f886a192a14dc29f068a0a6a3b7cc53000e38723b4c28104791d9e216836a8ecb06940c24759802a1d0e62480071c1d1cfe21486588e6b003c6a647258012003c603471785860f8a372c00f1ca51b6e0078be88db3003c71546d7872e0da2367c3b5062d1b0e216836c8d83093c11c46bf878e0eba35dc3f108b51ae600786b78012302a359c56f0a6d1ac614086928d5f0e9c1b546ad801231ba355c01b0d411a9e1cc836a8d4b0e4c1c246a3872e0e12350c397070d1926324869f86d61a7620e84068d370dac1b484790996149a34cc47d07c51a5e3068f688d2b002462e469384a608e2348c38b083a0daa345c00f1c051a1e1c783748d030ed420e836c8aa3077484483b50aa20da41c585368cff17242c7467787920eba339c64906d119c615a82988cdf09a40d781788cdb0f0c1d7466584aa08e2330c3f9015519661df836c8ca70cb40ac464b86d619261c583748c8f001c629462d88821114752462b8c160ecc314c43507860e22313c495070a0f0c1d94621883e)) (q (ReplayFast.packedGroup 6 0x16144be40798a220d2c0aa8117020e0d641a9824501f60a0c5d0827104ee2f1c038c445080d00e618b85d0804713040898511069605540748117009a0484334812d0eba1b7c2c385810b061614288834b02aa05640a7807f020e18fc1ac8353004601a40318081070a0d8c01c808304e100e64168982804714441a5815502b2045c01182450a220d2c0aa81590a3e14641ac8353050602c403282710866029457d87c1005f035453b4023809a01b431f851f0a320d641a9805f048a0a0c058802304e210cc04f89828047147c28c835906a60a0c058827108661c6200ec511069600bc12c801d02b2055401c82f9004500e62918519029e00e41e0806d009a01e4017854f022e041c10886390c5e01c4030875300060eac0b08477020a02c41f58391013e221c15583371742124428440718c72084c42a40238a4614640a78039078203a4036804d005e01e408b807f020e044c26081210cd204b43ae86df013e161c2c085830046017c04087a306fd008e31c851f0a321cbc07d8432803b148c28c814f00720f040268079005e153c08b86390c5e021c038801d0ee61d4c3cf815d05f21304090805f0cd204b485686f90eba1b7c10f83eb013e161c09f8141068217342bc401d80e2021c2918519029e00e41e0804d00f200bc2a781170c7218bc0b082b108ee008c0a1813f028200741d582f90982048409690ad068215c42bc43ab90aa017c380401d828211dc0b085230a32053c01c83c1009a00bc03c86390c5e087c1f58391055615ec3ae801d01450aae26084b910ea0d8c43f4143809a2294425805f05f213043888121072204b446d86df06c6161c2c188ec804701c404385230a32053c01c83c1009a01e4017854f0c72008c452884b00be0be426087110242027c3ae8668804711dc15881610a4614640a780390782013403c802f0c5e031c064802306fe017c155821f07d6027c328875d2222050c2da8162828718143018573028615ea155c4770562148c28c814f00720f04026802f00fe041c31c87310e020be426080030242207c33385a520a244440b182ab0b06101a1bfc5230a32053c01c83c1009a01e4017854f022e041c31c851f10aa253c17c84c1024204b436f85870b02160c4a58003081e10ca038c5230a32053c01c83c1009a01e4017854f00fe041c31e863b0c72018402e88a50f3e1c540648391129e24fc1bc83630b362524046894b00e2160c56040878a320d4c07484e1029e01e404382f706fe0eac2e4857c875701fc01b811717590dfe03f90510802053c01b8079175215bc2d9408781d200bc28c851109460dfc0438583055608440a7803900fe041c31c8627092a0d8c50f437f842201fc083851f0a22169422f83890786080415540878a3203a428884a3005e045c1088639010e12541554087910e20941588477010d0aae03f814f006e01e41dd8b96829f2edc08bc07f006e045a01cc6010071045e08b8baf00fe053c82881171766185c3a08245820e000a08bc07f029e414420082ab075609141bf856f022d0dfe155814f05ee2ee2155c5fd029e091408382ab0ade20ac00142ab80fe053c12284010a3214442d985c90b1a162c127841d21062da4059884f0495091603f814f20a22e8c5d482ab174e17f4122802e85570bdc0a742458c2e2e920a7c14f172e0844249837f172d053e0a7824506fe2e6a13bc63d0c760aaa122c8930421053e10881070c7e18ec28f8359029e124c13b84af173215bc03c8aeb0bd6276c1708b6301fa038c445823b017220a20a7c5190a221284083837f173215bc00180790d062014163872b04ea09140a7437f80fe041c1bf8210877715bc5cd437f87660f0c8428388820f01fc27f863f0c7a006c083844906fe0df42a1853316a5041e27f801b00322acc291835d002a02ac288834b02b218fc31e8359053a2d6c1dd837f06fa150c0838b53020214bc25b85750b5215821ddc4ff00362d6c1ac834b053a006455982110776108c1e58b5689ff20bc03f817d0422148c28f851106ba0d641a58015003242ac0ac80ab039e13fc1c5837b06fa112414e86410a722abc52c8ac3034a0a1444b890b01921dea29cc359069605f4224829d0a7215ac2d581a514e60a1452f45ab913a248c03887128a730d641a5817d053a147c85586bd0d9a297c58a81a50b5614e2366c285019a032c53981a50ea91af631f863d0d7a266c484852d13391af6011863d07961b342d38bba8c830d641a5817d08920a7428881590c7a0d741a98abd0fc62ea4211828500461c6c2d386cc89ff084427f9051089210d43208b97100e2eb2320c17d09fe11241bf8533820214bc1ae8359002a073c00c85110696056440787fb0c821fe455f8075113513fe1ae835902fa00540e78523003202ac108834b053a13fc1bf8533020214bc25b85750d7a2b0c1e58bba8d7b14441a581590c7a0a142d48561155d14ce0be835d06b20d4c1a58abd0fc62ea4142818520fa1fe227fc0190a22148c1ec8380854709f411c421180fe0a8c29185190a22006c27f8399062e0e141e083d9014a084227fcb8f006e2e240808b8b0546006c53384ff16c21acc0cd81a7032e1f7c59c44ff94ce14cc5c882f7006e2e2408082a309fe415c5c98b39034e1af429c4533971e2e2c01b8b890ade0404151801b0d6614cc0cd81a70b92) (q (ReplayFast.packedGroup 6 0x233427281690fca05ac391863102b6169c23b89cb0d6a175c1f483e10bfa26f41b889c506f22de2234c15b02621b1c0b487e502d61c8c290835707d615ac137852908ee0f9c4e9414b82ca2334272832102d21f940b587230c6214841ab815b055a0a9415882a91226262c4e9897b01ae27441f5814b07ce1af42d285bb139242c44e584690c39052e2948541013a26f436284750d69035e292835b0a7a15fa050c51b06a20c3c0b28167035202042f5886913aa130417c88cd09ca0c840b487e502d61c8c318851302b614941ad845b13a2087c1f5855d138a0f4c1ec806d0dee15ec2bb826f0eba1d5c05080d702951bde236847513960de44de408182ca059c2f885ed010117ae0b281670bd601fe03f88d28dc705ac0b3835106b61b8a367cb1d150e0edc59246cd85660a722c1c4c909c10b5e05782d7049511be104819482c711bc2c181628d7b0afc2cb84028d3708a4056468f885e10c407b4683870e0fbc1c44669860609b2333c2e70602098c3be465b898a0f02321c3991019190627c83d68a2313141b583f50a2118fe13385a0840b082c10280888c7b166c15f85a08c7702bc12582b304990966191817b04b205e231cc42506d518be26684d106d918a61cb85468c0342541b4406582d6059c03245e784ce05e22f2c4430c41178e1c5819b0a9117460b581690085084e05782128ab717f42ad45cd8596096a2d9c2f90b0d16ae15d82b3032d16a6084857d899202522bac39d002a0e122b9c04300920ff408c45718e1a031c37b456b843e0fac04e4465856211dc06d878301411186232850d08c1055e0598157214e09320abc0b3065a09140ab84ed0835158e0cc8197049209341928223057609940444561890211e41c345598b8a16fc228840283eb142c28b83d883e707cc0fa80888aa70c1c2b1403d86f200f41b484cb06d514e622184068a6f08a40bb45338362004c2d681790f92051e0cb832b0566007204dc01301360af40bc409b8086026c0a345238a4614cc1e583cd1ff114ce80583c91ffd14be263830e84ef0cbc13b83c48a4f081c04445239b5e36941e38da68a3f06cc15f81788a33121c241836a8a23139c07b847b08f20daa01ec03d09de0dac23c80f68507139c14145078bfa164227fc8090b0d13d62498408896f134c04a44af899e0252251c17b057605da248c1c102f111260f7831d057605ea211c01b07090eee0d883ab82ee0c0c0bc4391836605da1bfc01b07110d861f683d886bb07b4851830502f50d662df85c506a711f4201434b89ea0f7217bc49307650aae0dd87fc850711ec05e42778516022212cc2b5046d091619684f302b108de11382fd011108660d9854883f7005c0fd421182d605a40098210842705940b382e1021108460d8804283f70824045416187f610820aec01507320c5c1b58387070a0efc1f6847909de03da0a7c267048d050e23e83e68283140428285070bda0c543f0413f8586178a08fc30b061d045e1328246822713142658418820f01a403282290155034e03b862901a5007600e87ca820b007434d40bd803a02f201ec01d0079040600e85e481ef00742934089803a0d82043c30504e202bc2704081911223d203fc0ed10dd01e620e824f0b21018629b87d10ab1007608b801d163100de20f8408805f139419087a4803b00740a7811700fe18fc31e8037175a0404017808113d900be03f8399022e29dc08b865a80472104063874a803b008c00e811700fe041c1ac834b000600bc82880fb01660a645e38b2d15f616a40038a770d9e0bdc08b8b6f04222bec1ac8353178609c412a9063076203c4456402f80c2041c001802f0046045c3478ba100f202bc0868afb16de0b1c13b9063178501e608b8211165a1254842844880c3041c03f80030422045c28f851106b20d2c22f83890786018414c80af165a08045d0406180fe041c288851f08be0e241e1801d0422053c08b863b17422f1c22285a91356179c2a683ae80bb21dc46e80eb137d00e641888a301de2282017c51906a6138403c814f005e153c2a9811715f6147c1ac80e3046e01fc31f803900ba021c4004039822e2bec28f835901c601fc0838088805f045c57d8237005e018408b8038805f01e428f835901c6045c57d802f046e01fc08380f700ba022604485d0805f053c08b807f0c7e1534367802f0f3903de08b807f0f2e021e06a831714ed01e600e8117048a18ec28f851906b20d4c05880af15f62e845b7807904ee2f0c138843304aa107c4c24079974218ec28f851106b20d2c22f8bc7053211142d489aa804701fc08b8afb0a220d2c0ac80230a3e0d64071808701aa29dc1cc81070a461464823807881870294022408780fe00dc08b8bad029e18fc31d8829010315bc5df4079822e2bec01cc03900fd008e01182f90101008e08b802300f1020608b8079848a14441a5815506b20d4c14180f701622e84040827704e201e2040cb6f1742147c288835906960a6422f8bc70502111442f40798a3e14642198bc30b06161442c40238a3e0d6407184c10a220d2c0aa80e9029e045c108863f0c7a148c28c835d06a6008c1e080790b06161c36f812d023e048405d80c3076e20043de854f0f2e07dc0b985450c861e0203cc5110696055401180790a4614641e08117020e084407d821903f6147c28c8bc30866) (ReplayFast.packedGroup 6 0xab40d5403382ca05ac3828167106e0d4428d85b311a60b9c2c98595119222bc15484b0805b146c1a8830f02d6059c01780ed0dfa058c43583eb043e05942c281a90c6200cc26e83710102056c03f84b3176a2ef42b78bab005a0f84158847704de1ad430286d30bad00b60b581670dfa169c53a802d005621942a0884c806705ac0b3802f01da1bf41b8816506760c8409c8135063206a442e81630b3221ac1f083eb00421192017c0330a4a0d6c04c816900661f9401789d30142059c434816b0e460594466815b06a2146c01d830f111100ee10f847705620be401d813d027604dc1a080df0eda087201dc2f909820fac10f8477056209bc2848139026a0cdc04f8115007500be050803302d21f940b3886902d61c8c0b288cd010214841ab815b06a2146c098805d055a0a941548913131625ec06b859913a206a41f584e501b20b9c1f1813f111216944de84c108ea00ba06cc1690fca059c4348165119a056c2c085970b2a272444484bb08e213fa050c0330a4a0d6c31b809988b6274202ec033029604c402e81690fca059c434816b0e46059446680810a420d5c0ad83510a360d6c1a08cf504b6037c3b680a1075a0a5c4de80d9122600ac09589c901320b9c20188890a5214ec2608057035627440b683eb0a9e028c49e804d03ed0366019814b026201740b587230102035c06c83eb13a1052e0b288cd02ce0c8418c81a90b32262a098c167006621a40b288cd06a2146c17882f912f60cfc44440d982d21f940b3886902d61c8c0b288cd0a42056c1a08cf50eda0eb405089bd027e02644e484bb08e202ec137813701b102863b680df08ea168a04cc5810b262224260858680bb05ac391821b043e244c06b89d0806702040b5816502b6059c050805d01d60bac387803309fa1414280847108da11d423b88eb11de235c479809901ba06a40a581df0262086c10f889f0a7e23c20efc52102ca0ab4154889f1166165c09f414b8a420d5c0b286eb0dc2174c2d283e30b02164c16640dd8a260d242db83d6813305940b38311062a22f42cc81a88067059402e80eb02d61c3c17580a106ae056c0b383510132227c015821b055a052c0d4816311e218dc1f581df062222f42cc88f30a5a03743c280a3017219444599111052e175c019858105410376156821b005605940b3835106b601340298115007203740fb865d02da138c01941df855a086c0158341042e037c25c414b81420ab40b5816501d61c3c10d802b05d6056c292835b0c620c5410b8341022a037c05183eb059502660b2805d01d605ac38780a10102056c0b383510a36126c0ef8339054a0ac415488bd11e622cc06b88f107d616640d480990b4a16ec47784df0ba61ba435a814b067f1654173409982ca059c0758599035205ac38783eb05d614841ab815b01320f9c3c3814b11ea14a42c08bc50b0e1b7436f833f0d6a186c2b545998a260d242dc83d683bf05940b381df062a06a42c2c51306920f72189c3510a360c3a0efc05d01d605ac0b2870f0a4a0d6c0ef821f0597116c47841df80ba03ac24d816b02ca1c3c17580a1010214840ad813104b60d0437082cb01be168c46b83131166077c479813f0b0216540a582cd8b0e23d20efc05d01d6059418988b3014205ac387815b09360bac12d82cb0682037c2d188d70a7e23c40ef90b902621b841a8851b059a0b9c2cc84b111d50c4e0ad805d01d6126c175825b0596028405c831301b912c605d802101b90b3602e82eb01d602040b28167029623d402b85870b0a153c2c088b3007212c411982cc8a7f14941ad853f0afd168e01683e90af7037425cc1150145126e0b286370c6a23c406b88f2862701740b280eb014205ac010870e842f00ac10d85cd01b9017628d835102ce0174187888480bb05940b388430626028417684b911060ac423b863302ce05ac37f816510860204289815b0a4a0d6c1a48bb500ba0f5c0d484e5042e14a42bf8881043e15bc24d421782ca059c42184e50c6605ac37f815b02c6220410f83eb026209bc36a86030bad058e292835b08b50176319816702d61bfc0ad85250b4a017429485d50daa04c410b821f10a61edc440405d8b4a02045da863302ce05ac37f816502b614941ad857f1756220410f852b0a9a04c4439805d0daa058c1b1887c89730bb4319816502ce210c189816b0dfe0284040852106ae056c292835b0af606a45da85eb0afe0f9c2018bab110216942c0856f043e168c37386eb075a04c42c382a90972216c2cb887c8bd702040b3816b0dfe059442185a714ea00b401588730a8221422d3c16b02d2169c2f58541008517ae0b581690089169e0088ac502662c5a2bdc51306920f5c0b281671086028404085b910c2031c58b40818a260d241ee80808a7b087c1f5826e88d305ac0b28705043e233a1f0c16502ce2344076886c80ff05940b3807e86e305940b381690e8a03b43af421d813e045406c414b81d6130447a40a182ca059c0b4876b01d61d32040c51b06a20c3c0b5816502ce14940d480810bd61c8c050814b042e087c10e87b713a1052e0b388690a360d4418789d509820be40b288cd09ca0c840b487e502d61c8c318815b0a4a0d6c0a5834102621bac36a90b10b4a11a44e8857f0a520dc44e9853b137a0fa423a826e86e3059c434851b06a20c3c4ea84c102ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc07a45b783de00b22d9c1ed0b4f09ac0bd45a384fa1ec22ccc5a10b360afc0a1424383de11240bd824304c608140ed4595859241a22c9c5fb049e16822c4c00f1dfd161674880b11da115ee74580af1d4515de76680b31dd515ae76480b31db501de0ff80768abb0bec138454f870e03642e1454d8422296a29fc45707110f461e883cf01ed027e22c83d10711011e04f8046836f080c10381b68a7709f483e45338b860d2e197834a8a4f0a0401c445188a20e1a284ce3b0166396a282cea901663a8a21ccde90166378a0b0c43902c208c411780468a03003c6ee42b98572100a27fc32702a912c625880b101663a3a27ec4fd016202cc78e44fda00a02bc79d44e39d5202c474544dd83fe22a226dce2b016237e226cc0cd00ed134e1c5861e899b380c0588e68897702c470b44b99bba12d60588de88967002c6f144b19d2a02bc76544ab89ee0552254c00f1979030e24084850185126e159826c891302c43bb4475833e11a2238c199056a0652237c3cd094911b6052804280c70294031446984fa0612232c19503320ad40e843e984a208e21f0c2c920c90f5e709800718990eb60078e4a873b002419c4379801e37a21b8c00f1cb50d060078c0c867f003c0048c0c8677001c6ef409d814a000404e4339801e303a19bc00718a10276061809d008d0c461888042862b029418a84ed01190c86148823e862b000418a431f8522170a18dc1f920bd0c56052905f011a0cc40aa431388860dd2188d0d101c61224023430b80c6019c26984e085ff0224865852108b90bce0038bf685e310d41bf42eb871610d429842e580c6198403442cd857e100a165c2fb0f250a961828303054a0d3c18283030156018a15bc29103250ab622c83d885530ccc2df42a580d20fe403142a3864602220f0c1990ce20652078c0130f1103be19182a281db17240f0405581da015441980ef11650156078805481db215c4bd80ed115d0a8e19287f285430bfc2704297850208e2137c325033106de044828b036d09760098196836f06dc0cb425b9aee35f41e38d74843b004c07d40cb819622c406387c284370adc07140cb819a032c3ad421786660f720efc25d0da906ae05981aa839b0e2c29841cb892a0ec20d5c291049106a6161840282c702cc124415f801e353a0a5c19f209d050600a839d070d04fe12982a2827b0b8430c413b8b8e170a09cc2c9047504de0078d46813706c404d408187da020209ac207032904c600b846e825707341aa81ca82470e8c31c411f85c221c208ac015063d03ae194805681cf120c35e40df866a190206ec2110a650366243813e81af02cc20b40bb89a2047a05cc4d501cd02860cb8199035e06b4293409f808a027616080e281330c2c266830e81030fbc1b4407f868e0d5414a406f8956142c254406b88960dd202ec4c705cd015e27583dc80ab03ac42d405382d60594471872d00de259201cc6170b6900b60b5816700c500ae02a803902ca059c086802b005a05ac1a8851b03ba01ac543805d00a621dc43380570bde0c3c43c405d82ca059c086802b007205ac01687210e4e015c0b583510a3617bc187872880af05940b3810d00562caa02ac16502ce04340158055163600ac0b28167021a05ac8518a87001600ac0b28167021a2b3202ac16d007205940b3810d005600b41898b2b0dc625044a185ef127501362ec8542807717642a2403982ce149428d83c102d60594086802b214600ce58d800f159900be24983b0805b05ac0b383b50d9e01ac85186e2805700b40b3802f005603c40b5816501de1bec0b1884507d6087c31b81690e7202041a8851b00660b9c42484b305da16140d48315176a153441d803908e211d441f8363107100e60b2816902ce1ce4290815b0aee09bc87c82a50562174c41a88470b4a1e1a019c02d02ce00bc01580f102d6059407786fb02c621141f5821f0c6e05a439c808102b61604189884909660bb42c386df0d6a11c42368477107e2104423859701ba20cc0d482a9028100b6017816702ca144c1a484db07ba06a2015c16b02ca14941ad802d0e0a00ac1f5845b119d00ae292835b08b600bc1b8802b07c211dc0ad816502ce00b441b84b5007216140d484db0a120ac40b5870508d2008417283370af500ae01c8165005a00bc0b3803b005600cc26c84db119603740d440398102294a015c165005a059c41b802f06e214841ab847108da11d446488cb118603740d4803908d2013401583e708061af42dd8593115e22d403f82f301720aa418d815e805700e42348165119e00ec0b587050a2614942948541113200ac05180df0d8a02742ae88c706f20f4a026c16502d61c140b3883700aa0d8c46240398a4a0d6c01c403b82ca05ac382852506b60fac1f488cf118600e629d857e806700bc0b28167005a20dc25a816b0e0a0dc40ad852506b61ad42bc85090dbe19d4856833705ca00cc467857f01ae14ec44c88c304360ab42d14033805e05940b3802d106e12d40b5870506e20204290835706a2146c2b6821f00661604173840300fe14a402b854d0a9e231401c803b1192013445782a90b460d8c461404d82ca05ac382835706a2017402680a3005609cc0b9889880bb0d441ad81f702e60d8c2a3403b82ca05ac3828167106e0d441ad80bb0b12048c457804d03ee05b40b988990056) (ReplayFast.packedGroup 6 0xdbc1ab834906a2008401282ff04ea058c1338aa10a42100c3c982790632031c54b8a4d02d6056c28d816901820114206866701d6206437a88171036205417c84c10b96139429e4045818220040038a5504221c1c546827d151e0dbc1ad835706920d44010802505fe09d40b182671542093c0638a97149a0084292835b02d215fc2c7859106ea11cc29582f9071a17a44114025800e295410880250e0e144c0b28167069205a402282750046031c06080bf1026032c07383dd0b8101160038a5504222a34014c153002229e483e8a9e804b2a341b787070a42144c1ab8167069205a414e8aa508c6112c142885f016e1f4a010c80102d605a40288021004a002c52a8611042201140088a79151a2a4c28981650a4a0d6c1a48a9f07b6083c1e684dc804b008453e8a5b02d605a4308804500222b845558025079a2bc2012c5130a4a0f6c0b5816502ce20f4027870a804305940b48029004200943b0405190022014028805906c629f402c8a4d0e0e05ac0b2815b02ce0d4428d8169000e29543088a930886111c21d8a95085a2a8455382e7097e1bec41d884907ca12f42a644bf82d605940ad8169016e1d8c377877107ca12fc2a6c5fd0cf615e202cc4350e0e0d5c0b5816502ce0d240b48a7d000e2954308821115262a342218a9501ae2a3c14a827d106a030445c40518e0e14840b5816502ce1494005800500a20d8c02c854d0e120ea41088add0e062b62384c16b02d220922a6c3570692153414a4059886a1c1c0b5816901ae296c574861108862b82028c16b02ca059c02c86fb00a220ea02cc16b02ca01640278708900b2014002800b02d605a440f88258c22296a40fc38b06ea2b82402c38b02d605a453e800714aa18441ba8a9290032004006880490030d5c1a8835b06922004544470384fa20d402787028d1b144c0b281670a3600ac3468108903b0ed4361480f86ae0d6c84c47079592002c54185b7001e2bf2014c16b02ca05a438380290ddd20360b58169074e0112404c35706a20d6c1a48a89100b003c53e480180162b4a3ffc00714f91ff6555800f15611f7e3ef8a5a8ff72b940078b368ff31fe452d800f14c11fe6004800715a51fa60d286b28fcb0e5c1b5415382d605a40a980428fc3001c3f047e38366064a3f0c00b14a901ce0398b710fc22df2039c3c9079a2e32029c16b02ca01cc02947e1878e0f2c55b47df800a29f2046c51302d60594292801707a602323e8c08b012200641e947cb844e073a3e1c51901b20e5c16681788f83185c2b247bd899610ca3d2c1af04be05e222fc4ef08bd1e8e28c83e686631dcc0cc8331011114de0de853700951ce605983270e7111fe23f80e285970a4416581aa8f3f13ac03e435385221dca0a1c0b3028606ac073826706a6035a0a1c3e70286120c20b4773832e088c0cc42af855e14bc3b9830e8f3b0af40b1447f88fe121420b4797890a086a3a6c5bf0e9a174e23e82cc815b08b405645879b2e36741e38d9489bf05cc2d044d789be17b42e984d70b0d1b8e3cb8f2b0dc640823cbc789205212647964789892a124c79c478583de076a3c1c1e90f0306f40bb425984ce09623bdc30501291dde18284ae8ee710ac20c476b834a413a151c2b305451d7e1cf85468ebb130c27580f68eb7140c7878f0309263c02281c5030932125c7c847579f6e3c2424c8f968c5b18b42218f8c8d7b1af47f78f1509323f5a35ec6bd092e124c78946bd8d7a3c623aac0b308311d4e26284a68513097c144816282eb099c0ba474d85221712366c7930d9a1df23a5cf070bfa3c2a3a2cf0d0c2e3c22114c0af02a9016e114805b03ed1d0605781090e730cb4126472b83da098c0bd44ab835a1caa047c08b0956023a398c01703211cbe26784e08e5b0b840ed472b83d205da394c00104ce092412cc25904951c9e000859d082d1c8e24383de8e4316842cd8487057e0f9a38dc42d082d1c66261847909ce03da2cec71906d5126e2ce85c3060a126a38cc36d050610621ddc013077508961fd82248bf7004c2fd409b86aa026a288c51106d9027e00c809e8e2b0f242524713803617ea388c6c102f51b161fd87b6837706ec12e45698ad21b1235ac6b51d691be60058d0c8d8b0dcc362818287770eec10881b10f9207a437c470f9e6e02bc800470d8d821682382c1b3032d1c062f885648dff05e40bd81af03e51bf6149820d03311bae1fb86ea8df304d404446f78a921bae117845a8bef17642cd45938476164c2fb46e988864112100c3c704011b9e1e3908c8dc7125c81146e1888a00e22f9c6170be51b7e22286c68dbb0a3c0a746d584ce05ea369c22d01551b3e278835e8d8f0a1401c46c583361fa22b4c56d0ad1034e09980d2854b0a9413846bd892a3f8a35ac0af1d1919d627883dc8ce309f41408fec8cbb197471246619ce202c470545338a6616f232ec0af1bf1194670580af1c8d17ee10885fa80c315bc03046418bb2167a31bc1f90305049e09381068c6b39240578e0c8c6707bc0bd46318bb216f230fc00718c118762ec817b0133167c04c859c8c370224102861985be076a301c2d903e2076a2fdc3bb0ffe06c43e4819702f2088419585ab011116b60bc83ab04e1051e2d681b302f2051c0bb45eb84aa141a2ebc5ab0039175613e86648697170c2de834b0711173624c82c90b73)) (q (ReplayFast.packedGroup 6 0x1abc1d381e50f66071402f85d18096172e15e87b88b6f16dc8268d5b1d72019475b85cb076a19da2e5c5b700ca3adc8268d5b1d720f2430045b780ca3adc2db836b07163ae44018ec08b6f000420e8ec51d7213d46f08ebb01f610b40598e8d1d861ccc75a435b89060d6a2cec011014a023a056c02d015a0ff41b442c185824342035c38f00d5162600d81948af30e5c2a184830fc91496142907c88b70e5c29241a7833a069c7164213834e084a12ccc1104b230121ffc32d008508c61ff823108b515d62b182488ae3143c28e845c87bf1c8c31c83de845f1e4c07585c0838f17640268549045e071a2b3c1ff0fd5158e2b08792883310b420c43298b8616fc19486748ac31dcc0cc85ab06611536229853d88520112298c3f5078114b61c980448a570dac02683f7017d14961c3838502d611ca290c38708be0e1228dc3f700b10d26058849f0691144e1fc831682a3065c0bc819502a205da288c0170df913e627384a689cb06bc145819289c307bc3c282c70e6d13761ae830a89ab02cc01043c585ca02ac28b84e08667010c05e81bf02ed0c7e14c834304e1074e0e983330f4a0f7433a83c50a1a0c7c1c886d5080513065e48007194908861e587ea83a70ccc3d282210086074c00e824703120eaa25fc3c921520db2256c4570836105c1c4868309d2130c2b0804489170ca41ee40f785f603da242c4e907da011223fc48707c511ce2778058888f050435783170aea11e426584ef02d6011221dc39708ae0e1c1c080010fca07cc20d406d864605ec0bc82b500d9104612a87ba80670e9c01986ae881b11fc242821b0f39063e02487b906d505460c78150880b09fc3b243eb87ea0ea201ec4230a620fb401e435782160d5c08743e587121a0c02843db876e156a1a8c33506a1031e00980c687ab094412a8f0a87a3003c7b4438d8b1237f21bdc4eb0941008601087a686c70b0c021435b87460daa1abc32702b10d4627c8154869f0fd4022402d87f200b2162c48b058a0f8a1a4c45508350cf627b836086630bec192804284df09bc036431980360654354817902ee05461958150861b109402242ff86f60fbc1d442f9850a112c0684147885a051a173c3f301590a8e1a78343041e076a141c48707de011213ccc5b18d2094c62442779c1e069470c4259833e301a121ceb1001e37ca0d1c19d03460cf211bcf0b04aa37da10fc00f1c19084e109825104ae4062109ce7704a638fa108c2bd21a108161bf868309d201120f9c4e909861094060804515ce12b20f5c4f9066a0f720f1c1eb0406076a0e4c56f0acd06ee26a830d09c106de0db8c7b04ae30220dbc25304a2305a0b5c3ed02d30e7c1b44167885a054a0b2c369077a01620aec3c905ed054e0a984168043008412c415b80421ca20a9c0210b39054601085d6828f0084393410580421d72080c0210e3103de01082a281e7008419840f180421bfa066c021028d032e010861a8193008412140c7804206da060c02107a102fe010868e8143008405040bd804207ca05bc0210409028e0108282811b008413b408980421442039c0210ac500f6010803c80db008411b40658042057200ec02100390166010810480a7008405e4051804203ca027c0210201011601080f680870084044403383761e5c078402d80be1a6a015c691080900a61e3866a804b115c1bf402388220db2010c02102d60194011804502d2184405183b5011a009403983ae8047144c1ab851b0692008c14a82130052129c0154023808a010c0008023049a00a6109816b004200a403685130a4a05a4022861107aa00b428d81d3094e013c029402381460114021800102ce05ac014806d0a2614940b4861107aa008c383816500a204cc019810b091a01645978b3316620f24304827d01921f3a02cc0a302d205ac02286110052003c84b8ae080a3028c0b5802900da144c2928169008a18441ea80230e0e059402c800f15b22b840288adc8147008c3fd4033804600ca02cc70702ca2cbc5998b3100a30f2413e88b6809f008c1ab835106b60d24027800f166e2c6c24c8b46809f2b94566849915f1010e011835702d60d6c0b48043101a0722022c0230ff100a601085130a360094016802903a600ac34684a68053144c0b581650a4a1f42012c7fd004716dc010c02100460094005800d15a50096404802380461f843ef402382d605a41d381c500950086383816b02d2200401080250016001452d861104222b640118af1008a2aac01480c720f9011656c8707002201140a980b304fa2b72022c011101e1742014caf115c2144c0b581650a4a0d6c1a481691556083c1ed83cd023a1bca011c00b000a296c1088ad902d205ac30885210a261174011815300222aac83e8af080471c1c0b5816502ce05a40668023009e15c2012c16b02d2009454986110ffe2952012ca7d152e0084400870706ae14941ad834902d2001c52a8211004a110c06480cd152a15fc54f8a9b0ade1f5c14a8213150e04cc059904d14f10096400800714aa0844546802906de0d6c1ab834906a22004010802505fe001c52a8211151a2a5c0b687070a4205ac0b3852502d209d4063827d151e058c13384030afe2a7c022874f0dda1d4429683eb043e15bc39d80a302e6193c39e815103c50116292835b1002001c52a82110e0e2a3413e8a8f0afe) (ReplayFast.packedGroup 6 0x1b247a2419180ea09d44148191036209720c8c82904ea05ac03a843507023cac61c8191044a1a1c79e42259e3a06cc0bc83ab1d260a047a284e504e106461c0882904ea01d479d8191089e089421686c307d60daa112c1b30fc617642a482250075064613a816b1e3a3d141408e9282d701d479d81630f2605ac3d28dff106a00760d880130f9200740c843318fc600741c8416b9e7602cc03a8f0100121b4461c40738166051c03940759e2601d478e808907ca3d0a03ac16b00ea3cf478984351e7602cc29b8f4508aa054c6ff8479000e30e43fd83bd066114de79d90791e02135441d416b9e263cec13a88411e3a13f40b187cf0f2620a412f81531bfe10a4212816b1e8a115410d800718720e8429b877682d7210c78940759e2602247a1807502d620b478e44ff904e3c042d18e9282d73c4c79d8dff0166054c0b5845508f20e7c0b283318016339a0b5cf3b07023cac0448075104e3c0403684350ffe178a03ac0891e7609d44208f1d09fa058c3e78793108a113c22a8e93043613fc41f85df04e6054c23c816b073e0da41fb83f90ebe07140df8331012201d2422cf4510870a14749484184fa3a4a2f1c3750bc60612044cf3b07023cac21680890ee920fe3c9848b0b7d20f62fb8755098e129a419c14721350e061c0864310550e061c088331e7a3cec21a845710723a4c7a28f43107a3c74140882c907b3d1400d80b30aea09d4364482f81ae01b420e824f0cfd0e0679d88331e2620f42428f43107e0e0478e83e5905e3a4a1c0c83d090a3d0c79e80d700fa01b420e8429084a07cc12782cd070219fc1c983e51e8920fe4198f3b1e2620f43218c3900123c02242c1470aba1b0c3a08485071120f622b8f451d260a1421a8f3d107220ee3648f429073115c229844d085a20344008044906f03041c14835800e30e2419c447105520c600d80cc905f09f4416482b905630e2416c6651bfd20ae0038dfe90533c04413c00f1bfd01b60b1806d0ef90e9621a8443082e3c0a1d0c3a507411fee3fd8478904b1b0c1da86be904706942348e8a903f31140048f0c8fc3340467e87e11a11057e0af8d8c81c71474071481b800e37ca40cc5a90221184e77e85bd801e37ea240c7ed0c261aca15cc5bd057217121f2c5bd09020f922c9c48d0b250fbe1f78050902f022c27b83d28867142c286843287cb106c2de800107c90c36265830c902b00541c1430781760c1c18748139ca239642fe8e548abb10b4209435b86b61ff229ec17b0946157223cc4790a79203e87185988c5f18bc187480d8b32134436148098e7e01121a7c42d0d861cfc1a7836a900b0ef41b446f788521bda03acdff1aee01d461c480187260daa3ffc2bf0d311ff61cb86ec87430e84022479d872e1d9a298c6c30a621d9a03ac0d500e9086e10d879d01c50c1e183817a8fc31ffc3f08cff1a0e1ff468547ff99d6003c65d47fd892600dc65d47e19a0e1ff467c87e103361efc1c5836b083a19fc12a8cba8fc305e43f08d028ffb02cc0a98cbb083a19fc127825702c61df40368cea8ff70e841b447f9883a054a3f0c24f0cfe10741b5836d07160ed40308d048fbf0f341b9439b8d060e6c1c34101820202223ebc00b001a001460247d184e609223e7c24d05f609223ddc0071859084e0058cfe836f084c0db439b873601120fbc32b06460d1c1a181f703b51e9e0d681af008503c60d681af01e21e66135804285d7066c09842b18f7e0bac36440db8562036a3cbc36b0f7a0da21b1c22706c51dde16d80428407080c16a80428ee7120c06b47718496093436682b30ec70d0c1394761801e32fa3aec5df04e51d4e3aa80b10efa1ddc0874751879242322b0c56104910cc615d83308e1b07c4151405f80be1e622d8c2b50576058a22ec47b08b913960dc85df0a8a1394112821889930d1c386437b8b9216c2143c2870085037e06f8109022213241bd473b8e76384a3a7c00b19e1109e213844f08251d360038c4a8e830e5422683868e7b001c627473b801633b239bc27d0ec91ca60038c588e4f001c61847238016346238cc00f1c711c36116808e8e17003c7244709801e3892383c00f1c5111461ca84508e07003c72146ff833211c4232834705311bf60078de68df7003c73246f7877e0d9237ace6f01623822379c2530f751bc60048c14827710d409d46eb864e022a0e5c3b50395099613280a08a87152437585428ddf06941dc46ed8dee150a02bc5d90c62170c19780568ac315841264481890204120aac32d02a91b562628041094d15fe1e0857f09961aba34dc24b00da0922347c01b08e7190c1cc84d708e60e1226bc0810d490bb617684d6863f0acc18f468d85221d32102c01b04090b7616e874082871e940a1468585661a12169c0af05a519ee27487528ccf0c042974485898a1212320c5d90b360c1c32044f18b8613c42df452b87fa00fc36940d18002116a026c3690a5601342ec850f0ded00c61ba80d100620612327c4c509d2128405887528c733a8c0078de2864b001c63742779ee609660078e34803b0c9400e41a785021c3208ec259034e09da03ac11d0de61bbc03a86f08c37115c1c040eb81d617122b1c1ab0522158a145c4e708c61454253426585260a2c021426184c20994021453f803214fa308c3f70f6d18061c586b28bd315bc2aa45d78c9a))) (q (q (ReplayFast.packedGroup 6 0x16f222cc009186d109e77e882318610e360cf838c845708ac271438d830a09f4280437587d601d41c6876707161b0c1da83750aba12341d84375886a0dd21f7c5150a1a129c21343eb843e051422c83eb028a00ac22b8589032200043a0838707120ae41f784292182104a0c8c58908ae42ec0c8841688b33c0c77e85891d163c2c115c27d08b1087e0a2802b043e08ac1f5814500561a2c0cf818504ea02240b184550ba620fa21ec275030910de0048c40845720cc1f5421f80ea3c0c78280b3043e3bfc7848f07078e200c2b3838f1ade4134618421f8166115c85d858901ae06460c88425057105161158075028a077e258821e838f002461a4145845601d4015840100de1d6c25e85290b4a16042ec81c71dfe3c2437483c706ee10d421b843d0c62170c29981eb04ea284483e88e30b9e077c0a243d58032116a1d2c38b0d3d0b8e2ee8796845700ac1d2822b05c60faa0e3c447072e071a171c3a509fa0d940078dfb027e3772115c02b074a01d41ea84e704563d447968f4d1e9217f47a583c706e60e2c1b58369083a0b8c2a1422b845609d4059800f1c0e002483e8c03209a34fa273c3a509ce0faa2a4c3290499139e059842d08321c6c273883c87ab111c21d859e874b3c0c6fb83a51dfa13f41ea823904fa3a2a27ec42d0c8217dc867836c874b10ec77f80751e1e02cc419822b1d163c2c13a874b1e120f1c0c2837706e6066c1d2838b083a0b8c2a4422b8166058c3c987cf045512fe7948c471d3e09f40ce445d8dd23a2a1f2c3eb1e050b8e2e3858a80f30f1c2b4402b8056012677d800f1bf100ae1f2804900f201d422e82e3092600aa258c02f0d0213d2015c34d088200ac1ba445d88e60b12208c5710d5d0b8e3248f38858b0024162404980f2012417190790d150d360078dfc85c70a1428042c5801e300a089c0b309f10126089845d00923d343798f1e809301241d384108093104432681230b7a09fc0c2819b0a920b141f1804900960d141a6801100be0b8c0c381f903b51176258845d1e3d12c60a3842d0d5e12c461a8c0304fe0fa2258c19d04fe0a142588002882312fc61a8c430822300a25fc19d04fe16f21b2c00f1c11044e03a821f097e044c1f580b300120d9427e83a70d5e193404b841d209a150c69f8d7f0b8e095c2c744fd9886300c61f82570bfa1fe42c843659e6237f461b8f350bfa095c3ea86ae822712fc03a823302263cb40048c3b012e35e48268f4b0f2212c2089c0b3085a106438d86af09ce10d4253811306ca0e2c0048375186d12fe10f84bf085e15b42238009187e310c2fe8555076a1b5a25fc4470f3a167a03cc0751e1e01e425f84fd1dfd12fe23985be897b3c2c01b8df6885f18a483f85790e2d01e67818079085e3bf413f84bd1e063c1403a8147085a162427c8eff09c60dac25f829f0d861dac6b7855d07ea19ec61883150cb510be7828f0f016613e478585c90e9616342c5824f083a058c06b8275085d13e6216871b0832203427c40799e0601e477e827f097a3c0c21686af0b7f1c9c6fb40799e1e02cc4198f0b0e963c243a285f30bea1234163875500f2092a2d6c009187911ce00a84728b3f002461d4589907212122b8c41d09e914de27e8dfc89ff13fc1c34141828213fe21a880689fb110440344e58eaa0a2c06b44bd88b23c2a22ec27f07d2380222cc6651bed10be21a86c887d7003c70043e59e1a0e060078e0a833b06740c2407580ea20a42fd882a807b00f41b442f18522006c35483530d1e07442d582c30652091a176c5c309e201662b8845d00b10726148856081ff0f0c17840c18336162435481f904ea03fa03ac0751bfe0304415825d1e5607247a1841f080e110c74941c99e26030441581c905da3cf479f818303f2061413a8f41090215bc0ee85350b8e0ca40ed42ed905207141c041c99052066c0bc8177049e07747a381c91e860a2479f41c9818220a4415819b02ee0f9479e8f4103ba05e41278f1304ba3cac2d285810bce3c7479f856f0fda08e41da817f04f6155c339823b039212f417643e58c9a0e9c3088546870303044148177007700ec2ec86c50a910a262ad85fd076a1f6212ec399002a0972143c00104bb0e1c26b845900b1071e2ec81c70a920d1415a84f107ba16fa115c3290bb21d72060c82b00ea3c4c7a2822b1e3a192479586a7062e132c2238f3d073237fc2088f43085e097421a8815078603047a08d770ace3cfa12ec82b00ea3d143248f2b0d3a1a9a115c82910563d14789807508023a4c222828504563cf441d85e70336413a115c7b30c9a1abc2eb826709961ef4112c51d078101d6414882b00ea17ec789407589fe01d20c8c4eb0fe905ae3d986af0b9605aa03ac82900ea3cec78e882b03220a24044828f00da098c3c1804283233d144148f3b1e3a13547a181911e7a01d4417419190523cec78e882b00ea035c27e840d02d7071432683a70bae010418680eb87f2012a044c07d01d61e4a03ac075105202242fd8c388113022479e83811e5610d4343408982d602240c88075105206cc27285ac82d7064403a829102d5064612e8f430322089479e4191905209740c8807503660e440bc83ab049e1ffc2a2822b050e08e478e428780ea05ac146828684bb20a40c880751e76051c21684d50cde033478e87a30d82167a112c4350322) (ReplayFast.packedGroup 6 0x15361c5819b0f7d13261fb857e86af142c1ab435b8a3a0d6a23bc42d1019103611184c8861310942a6430789a20c1a117c22f00f9068e059840c81b711dc06d405b8612016a0d0c1a103451556140823904a238da28dc43b07b210bc229851a87b3051c1ec451b872e146c36b4537885e1ff435d835507c514d614087488a4309cc18182a289fb16243b186cc89df194c084449d84ea0b4a1abc0b3093a0d5c3aa44e797fa001c6a944cf8036139a20ac0450162127420a8357899e0d5a1ecc6a10d4610b4229880107b1139e35586a308a60d841ec83f10d8610ba272c71d18a10f3e1e786a4813b000404e44d3830239b225fd04d181512f60078cc88973020440b4475801e37ba09dc49502750e9622183a5062511be8268c1088bb029418840e581a23932061c27d01c90276061809c88b311143054441801e398a21bc00f0a11108e00c86a08397072c3264421874e0132204cd470e3a2fa21f5c00918e10e366f38e4b181a04fc08b8e628703003c6a443759aa204fc69e43658012003c60c434d879a07fc2b4430d83960c5a162c38f0fd10ad630a85350b8e170214fccf30016387212dc7d717a2001c65c4237801a003c652422b879a159a0f8c00f00122f2a0e8c00d0ec1071e0048bf4835310740384197871e200a08bc42d0d4d044e0ff846680571e3c38d40258056044c0e38073004a08dc12d8074818f0a440e880130332065c1768207018e076408b824703521a3428683dc83a30a44053800106a6065c17682c303a1029e14882490a92039c1b5836d07ea121c1d44073802e1444098820907d5009611b802503e201d2012c02b0226071c053802500ea01cc115829f056a003c04b8d3e856b3ce47978f351aea3cc4799909f20ca15bc1e58700853f01d43b3838b0d860ed41a68677100635f2115ceff012e35ba039c02b0226071c3098291035602cc04480730ba61522053c0170a2204c410484c9011e119401f80a5014e0da4186836a804b006c0dc83e50e82115c012868300a30ae40fa805083e33c0c14f8efe838f00ac01982c50b7d06d6211852109de14741ec4113822606d401580750456071c0f8825b801e34fc04b8dfc8457044c0da802b00ea08ac23981f10aaa00246238c3b043e3102115c02b036a044c03a81f10eb635bc84f8f0883e306e40e3800f06ea382a0e3c22b1e19044e0da8113046600ac03a836501c207c41c08075056a003c0e3838d04b6188c6ab42b5880201d427c800f08ea12e20f8cf0d1dfe35bc745828103e2207433b40e1802e04c411f8209056a1bfc14c832d01c207da1b2c1b502260f94204838107ca0d9400786b11bb910267878f0d1e0a3c2c74582810e8a0dea1c6c3c90c4637720e3ce910d623cd20dac02b071a071c0da803300ea116404b856c871b13f401541c7836a00ac0198075038e207c115800f06eb380429b8e0c838f00ac11f8017036a00cc2008003038e102433041c7880209d42df800f08ba12e20dac3750055044e03a81b5038e044c7948f271e363c84792838d078e1f02089c1c7036a00ac03a8113084210dc79b8f651e9e05746c044378af2025c74884bf1e59108600b8131047e082414683eb8992023c232803f014a029c1b487ab06d508ae77f84d31e05044e01581c7016606d4089822b002615d413a81f1097a0e020f8cf0d1dfe3a2c7828f0b08961b220e3c1b503e23bf423981c683e311cc01581f1037216fc03a83eb1eca3d7c7a7821f1b010fae1f58c3b000e38020f8c2cb005506e600d8131041211cc2648464836b00ac1ba8033036a139c015803300ea06e40f88459084236047af8e9d08de3d3a210c4211e963a6c38a8d7c88430f1c822862308823a520f8cf0d1dfe35bc3a88f02837300ac019807509ca108405984250b7e1ebc0f881b9086d07c61f18787057e09220dcc3c706e60ddc1c584350dda01f428787f4836b00ac1ba803300ea04c411f8209037206d42c5859f03e23c9c78d8f250dce3c7a0f8c209002e0a34021808f05aa076c0f880ac8b3f00cc0e380172135162e7868efd1e123bfc14686e700863c0c16a877d009e076a2bccd790c9235d22b6c00917d915560078d3e8a03176417644fd806616fa178c01b05e203440e444e7986a001c6fd430d80820c32269c6e71e1112fe3c485fe897b1404007845c88eb37f43c58d3e858b00cc162445d9bfa38347038427889600e2210c42d09c910260038c4487d700246238c1d088a201a1f2c79d0b110dd600d845a8597006c84d429f88ba3c2210fc3cb05ed03fe17b80ff100d080e059829105961e4c2a482db0bbe010c10181b5056d04ee09d8408828b001c6fc4049801e3782015c02b009104ee20e905d06d904ae3598c408057087c0a2802b00ea04ac14f8375033e003c7038e0d1c0a06142b7880704ea04ec29a4375880201d477f8f0f0eb63c2427a83b109a6200a0efc3c705ed04ae0ef821f0802051403a8473025601bc1ba8427033e12fc27a8493083a2004210892f071a11d474d856f1d310e36791856f1e490dd62d68f04853f3cbc7a986e91d2d077e11b822b043e0a7c0ef8074853f08cc20080751dfe1d6c84b8d6f0816110c2bd904c846f11cc115c2c50b7d087e1f283eb043e05141ba838d1dfa3bfc7858f0f04563c2c3a5829f083a08dc2c8429f853e105a1c6c68b071a)) (q (ReplayFast.packedGroup 6 0x11c7b5801b08b63e4c2c48f991f3a3de475382811f2e030e30b837a81830304023805101863f82069cc91000e3992061c051008e00243478c908183011c0608fdd008e0d7a060c0d3008e030c7e08eb9050203021afc68f06b7002464640d3808e0d6c38380d300490d6e2d2804706b5034e02385a500361a3c37f81f907d6034c37e435b888e133c1aac00918bd0ac6367879f06bd0a8681a86c9207109e60078df483e7003c7334195801e3552083c47f0a89030683e823904a238a2023c0c11066041c059804700da098c38e81f3037a01441ad833b048a0654142907d0227044c003800b17c1091600d856106320a343d34047820e011c0c84107818220cc028835b04f2073408380c100da098c0598153048a1cbc0f7831d214608b4172410784f20304419805106b60734083429d853a1f42083c245018209e44198051056201f406b848d09861fd4287830905424174083430981661dc2158c453089a0304059800306fa1bdc4028044854f37d40078eb284f30b2c060425b87262012122c0c1002a426a0f8c2c70cf106960d28c09001238420d2c00f0e99044e6648005182902a60898cba808f00541cc86a7084a011c28980a906aa08b43dc81148323096c3eb81f08257350c0078d82822f045c00782551ee1045e70782531c65034e00d828101a503ce0ac8245068603ca060c0c100a3115c21d8485022e064400084510d0601441c4411788ae121421d80b12176105c24f8425082a0ae41c9861b07ba14cc1a28402818303040958d5d1ad6069413c87131ab609fc08b83f084f303040958beb000e34f20d2c0c1025635ac6ae81a51ab205c43478d5a825704ac00a83990d4e0c5c21283b5008e0fe4184866d070504ae1ba80c102560cf42d18db30ad22fca0f9c4c1001600145f4412b86ea03040f9873f067a0f6413c801b063200f43a080fb03360e2c1c9804508a60dfc1e1812b054e2fcc0038d44854f19ac1588dda84f307cc19e80c105362fc46d18da11b26001c1408749054d07ce1ba80c1096609e40f98cab001635120f9c03d07160c640cd88310b1207ca13cc27917f912ce5f8800519510dd606081a5002a045c34784b301f600941ba8d851b22363c3998d4086eb003c1ba8d44896736846c18d930d62367a0d2c0c10223044436d8bee822300240038d408183044406081a500ca12cc66941a59846001c6f140c18af201940608579002a06922beccd1001637822bcc111018215e42be833d0afe30b477786ef1de915fe13f856c8afb0444060833d07b215f440d8c2c8afb15f418c803d03360e2c3ed87bf1856001c6f8457d9842001c6f04579822206f60de800700162f320decc01000a32d2088c11100ca044400a80c1034b045c1cc86a7062e109402383f90152017c0de87cc8223044406085790afa0cf42bf8c7d203606941dc901e8aff0a140c2819b063915f6088843f887e2f540058c088af30444060833d07b2146c2bc857d063200f40cd838b0f7e31ec0038e448afb316c0038e248af331f40038e468a3731d40038e3e885f09f42b641118222168c060411188e60304088833d07be0c642c4819b0562328c0038e88856310bc0038c9f05623282217ce7b05623a1a1efcc6d000e38da088c0c102220cf41ef801b063200f407d819b07161734095c42f000e30fc0958c3c885f381470186b31c0d0f7e14d83df18d6001c71a43df85021d241538007186603ec0a3866518d10a9e6fc873f01f6051c7168e2f054e0f7c71985fd0b9226da19ec45b028e0d6a088c11110620c6401e858903360e2c0f9833b84f22f940058c1884f300140038ccc83e707cc13c800b17ba1efc5f1427998221efc60b41f3800a001c66582b1198904460888c6b000a3422088c2810e9207cc0588111000507ce619800519c904460a38111032b1f840058113800a301a088c14700021f9428d842f0dae429430881f3067a14f408840c3803603ea060c0c30c7203040898eb31d62065400a80fb0b2a00920cac33b183d044e00781711be503060898ea11d663ac400d845b1d56162475780c11d59044e0078df5001e37cc004800f1802005407d8025059212642fc8dee8187065406181131efe14947c141138186003c0048e47050a302422390790225030e06182790a763eda13cc27d0e92009407d801504fa09e4003907d18a509e683e8e1c832b09e42bc8f671efe3e147c184cf07960f647be84671f0207e40ca457984f2003c7248279001e0024604801501f6009424c868f213e3f1a13cc2790af23ef414083d91f76199471145798af23ed47b9801b01f6427c24c80248af30a043a4802501f6155600d875884f3003c13c8e890aea1a3c2aa45758012003c60d4279801209e41b2801501f61734012427985021d2401280fb003600540a3827904710ac614082b087e30fc46b4456d83de1c422b4c76b1b55159e0bc87cb02f501de1e5807689fb18ec13943d987b21622089d01b203a044c80b44059f7231542028fac82270f2c08943f18cca34f21adc51b085e0d6c85283f10a6d0e6e28a850d089a0e6a16ec2e1023e1cac2d441f78932427a0e6c2e1027a0b4c0e686cd0c760cac3c284fc839b0b8409e81cd0d9a1d4c131857d05b9073617082d303ee1b320cac01b0332065413a819b056103062e486170b5e030421a81cd0f7d) (q (ReplayFast.packedGroup 6 0x36240b4802506ea0b240d080011d4e04cc29d8f6b00663e4c7ca81610ade239485389c68343059c1c641699c2a001c627821d07b23a9a06fc0311f3a037c7bc802505920dd470a800b19de1cfc8318f99085a1d9c1d084550b26157202bc05702cb3e6c1f586231d4d015e02b8f9d1ef23e6c16487691d4d015e01880251f3a197c02b8f6a820b02c40b383c702a6109408b904506e610d41c5841b05720da41de8104822f02c40a98425022e106c24f8809023f0ef40b4411788aa0efc0b240df86be00c205ccf7504fa3aca02bcf791f3609fc2138ea6806300c47d18f971d5a110c4038fb6806302e401883f100ae037c057811682170f0c51581eb0ca9037e28283f90af5015e7bd839b1d4500c605c80311f523dec7c880571b16037c7b681f7067a009206fc36f1f521b4406f8291014e1404169824d1f423e943ad81f081bf0a6c75440579d523e447d48403078e079c7b686231f4e413462882d304ea001402b87651f3d015e7d483c706ee10d47d0813d049e0b4c13a8b3b167a037c24680571f4a19e40c28079051207f417481a081bf0b8431d813d023e043c0f583050c6209ca018c10b01be042c2219045209a042c1cd836708863dac627840b0eb60b4c13a803086cf042c1cd83670642037a1cdc6e91ef10d9e08581e706ce101205cc0b907360fc60c08f9087370e941cd84e31f22140c82a439b9d6612c475340b981720e6c6c580971f210e6e05c83f101bf0fac25240b987e2037c826840f18a23e441cd840f1f523e4405c84038052009205cc40f209a31440f38f6d080610d413e823301723e943328e16881f12941e3904d189e103c0f38f6a881f110c201c27d00610fc6754810b9d66077c75340b98c62015c2ec81eb021602e424d40df81be0fc21f5c3c7079a362206fc0df05373e9c3c88f9081bf0dbc23082330886101414083eb0536037c3ad806f1349037e119829b080a110c201828106de118430b8769135a0b1c06f44058dd23e6a1f5c3e503ce0faa201c6e91f390fe61008ea686cf0d9c1f543f19d523ac43738ea687d71b9c6c443e5889619121ecc53b1ed5072600981c8879f09d40cc43bf873e11e21d5c44b0d8d0e6e0cb8f9e871b3e648318e148713107c2f543878e52388a171c3a70c9a1084171854286531764194438388060d64286821686f7125c01b41178886045a1afc0b1209a0dd219ec49d20f90ce60ff83cd10210bce1ba80b32099049e1df812685cf0a0437042838012068c258800f08e6306a13bc0bf0cb1068e02381a31c2e11cc19b41a3801211cc0d141b785b2076a0d1c047067105161db802e822f1d6c20541158e0e3daa06ccd290016399a047cd250016398a028c00b1a15011e0238019011e115c04f853f095a0e1c0598533022a0f94243805101b2068a08ac0470032023c25680b30a7e115c04f8533070e121c14181150876014208ac5db0856104c26385a104da19a41a182fb07ba076c2e282090529014615c80510805023e02380192136023a069c00718bd023e08a804705ce0064047845b028a034c21f4115811e05140d2408f811e045c08a81b71be605143dd40d381f607bc0bb80d302f5090e0f780a509b906de13e856d028a0cea08ac115011e090c08b827d036d045e0478047022e0b9c71a8145000e31aa08bc115011e011c08b8276811f045404787b5011e09fc0dbc047022e05142c48239030a04740db86650809023e0238117011e3b1475e8ebf1bc20bcc2c48ec285e717f412a858c822f0b9c070408f8502011c00c8117028a202c1738239049e05ec0bc856703aa07bc0568345011d0b9e00c8209026208fc3898471053203bc196878501260b9c04541178502011c0708589022e08e2122cc5f000e38a20e6c00718cd05160238019073241343538429084a103c41b411587ca011c00c839b018614dc35140d3881a1ea2067c1451865030e00c83ce818333840058df280a30d141ee4047808e030c02880b31a921c7417940518186011c06080511b8d030606180471b4e03046b08281022a168c6cb40c38182011c20080c3019e15ac764883300da01440a98ee3049e3b9419e841d0cfe3b72067c0c3008e033c0288ee4819f030c02380cf1d7209fc06180471dce169419e8edd1dc20f6430b837b1dc5033e02380c30182169419e8edd063200f42c4819b07161efc77140c3808e030c059871d019e014406940cf8182030c059815300da1c741318245083a093c41980470b4a0cf40e6807506be04cc1428185019e41f40138c8c86bf3f7c33f8fd88187014406080470186403c2d18fe10bf6034a061c0510182011c1ec833d06be0a142d1901120164034061900686bf014419e83d9008e03041af8fc1201a401c1bec3190a9a00f21afc051067a0a041ec8047022a3f8c7ee8fdf01863f6208ac3d9008e006c11e8115059203ec03a42cb8016343a14ecd230016397a0d1c1790756177c1384115a072199473340c1808e03041c08d888183045402380c11f36115c32183748183030408a80471f2e1494753411580a20cf402380c100a20b2c2c480b302fa0c2416d82d5053a16c41af80d7034604521afc44d0436045608a833e85970304023836f0012003c1c68e3a8183011c060835f05963daa1bad0bd189d0d7e023870705960306060835f008e01447cd435f8182) (ReplayFast.packedGroup 6 0xdbc09880c7055e004c098808304f20092157c2af067d0bc6821903f1936065c81941b5836a003c726800f02621ae40098083004a392c24a8d47001e427c72941b585ea04c417881b507390bd600d813105e2020c0da80250c560cfa0dac01b073206d4321426189da05620ecc2910d521fcc00d8353040e076412385ab04c2156433a854e826304c412080a685d312642dc424182620ba4120800f0302353a174c381048304c404b82e904810bce85486c285d304c404b82b903fa04c4019800f002608740128e671cc2397416483cd1cbe1fac11e81f9079d07f6098800f03fa025c72d41fd812e07f213cc64904f10b561db8676857304440988097067d0abe004800f073a30543748c0085570f2430482f50765094e82282f520a909462ec859b0c820aba0fdc3c90cd507de5fb8bf917d61e445fe41318262078607f8473053604c60988137026207ec0f083ad020e004c00780fb004a07dc72941fb83f604c40078e4d1c96087c72941fb8262041a0f0c6b90263002423982830681038603b8e1c80e700c40f380b101c2029c02a80730a220824254859d0349038600680a680e700c40f380b1004a0ba401881e70162029c02a820900e60aac2ba405b800e2f62016c02d008e0db41b4842507fa0ea202bc6ad1eed0156018804700aa038402b803100b6079a070c7191eed016e058802500aa029c38580290e05015607080570062079c058802504120ae4023801703320aac0f0834306460cb434281db0caa07ec1e183f300b60f4c274805504a219ac0048c1a80af04c401881e701620094023840100ae10dc129813920760a5c7734131826211047cc405780ae3e1a098c0e1026208240188017085a1d9c0f085410686166c86786c2857300c4023805701fd0ab623981a4853701dc3b742899a420604697427f800e320a13cc3a502763b9213bc0a701fd089e1e3860e83730eb47c340ff80ee3e2a018c0ff034603fc018800f1cda39340c08e5a820701dc7d140ff81fe079c00b868f01a2082409881b908ca08b411381fb0206076a125c0771f6d06867fc84b1200503fe07f81a1020e092c0078e53026239440cd82771c9e13d434886b284ef00cc35b424b81fe0eb40d0c0ff03fa12c40d0827883fb0e9437e41a18dd2042a0b2c00d0979042e0078e84806300c47c4404f809e082400b823f026211c4146840d00860b54125830303b503fe01880fe820f003c72c40ff82163e2a06fc1070a8d02e628e85dd07461bb204fc26b0b410276397875480ef01dc04e80471f1e027c6c380b91dfe07dc02380771f0d02e604e804700ee027c6c380df1ed20cf405c40df813a011c03b80b901661b441eb409f813a02e4059904d013a011c03b83d6813b027c7d48f9101be3c0c04e81f71b15027604f8e1701fe0cdc826839906d602743a740df83fa027e0d080df004a027c07f830d02ca0e1a0d0c0df004a027c07f8f9d1c2a001c62781a11f360a9c75341a18732005432184d7055a0e1204fc1a101be03fc012875b00320ae404f82770c4e0e64144819084ef09fc18680070535027e00c8e231d6611647de809f08a2030c022803700163eec13b8cf6857300947ce8e151d4e0a9c7cd825d0e790a9e222871e8343037c05c80ff004a06847b5830d0e85068600c82f10372030c21187fd0d4611f422f40df81fe0684239838701be124c15340df81be03fa0fece1701fe02e4057800709c9068600c80830171042e0538f891f1e02e47c3810b043e361a085cf891f1e3e1c24983211f1a185c027806f1d4a18b4230810b05ed061e04f80bf034102e60fe82b90172029c0238d87014e011c77f8f8f008e07dc7c340b9814e07f40238f7705723bfc05c82f31ed2029c0238f8f1dfe3e1c752866b04fa0f0c0c3831b0e750bce05380471eee3e3c174c2c9047a09d411f42b98172029c0fe80471eee0ae46c3821d1ed2011c29d8ea4857307f4058904d017107f605c847301ff029c7c78f8909623e1a05cc10503fa06941c381910346124c07f80b9054f427c08840ff820a07f40d180ff070d09fe6ef86df1c4102e60d183d501720a2413f8c490537307c36f8c56851315c40d0427f851209fc75887371f5d09fe36f827f0eca3aaa144cea105ce3dca05ccf7518b202e43b28fb083fb029c1eb41f18cb217dc320830e820b029c08241a186d61fbc32c809f0a5904167c380df9c2a11cc39e40a780ee029c6c68057006220cc0598e1d000e314c7cb86d102d21d5c84b40a780ee00c402b80b3034101de01880a700ae02cc015810501be05a4012802900ed05960fb811080ef36441538f75026601da06fc031014e015c05981050da2037a08dd07d09b21912053c1050062015c41980a702d23dac7538d8906720092053c057006204141b780a702c90416018805703e2041401280b3209a00a41c341058166079c826811b020a06420f8c03105e6015a0f5c49f09dd013e10482d3027a1cb4146804f026105a6170813d0c761482053c0b304060724053411b85c220cc184405780ae3e5c7bf80311f6e05a40588e1d053e3c2475680070cd6314c1e183c91b1a417c0fc820902363dba0b4c057006205a47b78f7f02ce3ecc70e85d51d590686826876e82d31b443b741618896149a02bc18100ad037e04b811080af00c41b7805701be3e747bc808507d6))))) (q (q (q (ReplayFast.packedGroup 6 0x97c39580b7011e072423980410102004482682d3012605541148327068a076c0ee83bf02e6063c1c582e5057219241d2820309623b9215cc6e3057217fc19042e587660b86144800b09a6396a169c0590102024c0aa83510b8907263c181c90e560b4a0fec00b17c902ae39581ef0c66112418e8357061608b402182db0f0a082c19582e50156093428b808683d307a40fe42d385c20b4c31d83fe83d3023c0be81e903de0c7431984490e560e1c1ab83a3066606fc18580ab05b602dc3c241e9811e01041c2817b03d2098c04e838d0671020604083d286730ce41b0813b181a323c1bd8c92870b023c02081e903da02741c683850673001c002833919810e16047804103d207b404e838d06c204ec606800b17b10d8603a8c47187e05145e741fd811e0e140fe81c307460eb404783612042409468b83b320da077437181e10e5907f60be81fd070e18ca0fec08f03fa0e6a1dfc1d7048d0ece8109025204e345c1ed9028871b0b841c641fd811e05f40fe81770f52088c396830919162f6c64a8c9d03c630ea1c6c0af021d07f604781fc870b023c1c681c307460e141d6c633063a07bc131833306ae0b6c185878504161b4a1d1c51d073e1e5a1c2c08f07090e36047838d0c660e6e0fe817a871b023c0be8385070f098c18e81ef0f5208b41ab830a870b0c246458bdb192e089c64a41fd83ba0c240fe43819a42025c65643759816001465f42cd8a320b321b3c51509060c3c31f414d892e01d2045c14d0115097e12f84908387097c0e1817886c30f541cb87e50dae1e5c21983610fe10ce609d8cb680b7002c02d429b8016001460941e9a1821282020c43300820db204ec4af096e0db2047c09d011e0a6c17081c905a618ec39c8275008607a432b872c85af348c2838d288537098c16b40d98016001c5eb408f811e01b412784d5013a011c14d80470166054c20e80d906710a6e72a800b1a35036600585911a3e17f468c408f811e01b412784d5013a0a6c0598153083a01d412980d8853738240058ce881b33d842838f5a811f135404e80d906ce02cc047829b1996078c73f429b80160aac658800705350366036824f013a0dd406c8381199e3a041db86bf1d090e0605980d900160d6c826809719650dd60598153083a141c1ba829d0166054c20e8507005239f21bac0b302a6107400583750a0e348a1bac0b302a61074005850706ea413404b8cae86ef002c69243758016001c2838bde86cf3a1c0058d3a86bf002c0038be286b7002c6938be682eb07a40df8174813b02741abc2e10e5611241698785055e0cac021409d816601b4131825f013a07bc18e8003214600d4116804305ca0b6c1058784813b160c04e4353878a0c2a1a0cddb0cfe373a19ec043017a1e0219cce551026164219bcd1700163932191c1c503ca1ecc1d3864d0d5e017c2e843219a3a002c72b431b9bca002c66a430d8162059a030c38b00c10c26003800519850bde17483a885eb336c69684a51a310bbe18382ee85d3143423d84a70ab90b765ed800b181d0ae676c8cd51d9e3a440f18ed2856317c4205422f845e345a157c1e90fce05da14fc1e900850a6e8268be2851711cc6384283817a05da13cc5a319a9090663c822b18ed08be6978d2b1a5a08ac6564203874a1eb477c41fd992a2f6c64c8c9d07b6322a0fbc1c5074e00440c741f1863a07bc0df80ca83d71e1466e41e3876e04ba0f0c1f921150746008845c811302240b141278a2e049a0e4c0af05b905960b2829e836b074439d4137802211b2098c16d0505026e04d803281ff00c47b640f582da0902039c0730065015602a8032806300c401940e780ee3dba06bc0a701fe11cc14d40c785b21c32041c42d03e100ce01980a703c100e603b8eac806704c401980390166072415c407d808e04da01cc039010601f40988033008e357c6b68d6b1ace35941e3846703f219ac3078025194e20cc170813d0c0613f2041c07d1ac100e6019813103d600e4041800900fa00cc09880b30da207da041c033004a01f409880b3008e36f46db8db91b7e020c24c8dbb0bfa17ca01cc07d026200cc05980c71b8e37046e1844b1b92185c01c82750f260b4c16380830bea17f46e240c7808e36d2041c0470105022606b80e7045d020e20c828b0e3501f6098803300fa02cc00780090da2300203ec033026201f4148808908aa0a443c980b30356080c24581670d1901f604181310066031c07a80b305c20b4c09e863b051a0d5c03e86090c8a40da03ec43500fa127c32981e3021103d60198047010a031c041813102ae009409980b3056207f421a80d700fa123400780091d1206d41e480f511d20b1c2f6877d0aa6239a0fec133008e003c0048e89036a0f2424c88e10516238a0dac6d11921031e041844b0c1200cc041813101660f94368835a810700cc09881eb018e00cc01281b5008e3b6424c8082836b031c0198131036a07f41698291043a0d920fec0250166011c00481fd05d20b1c3c982910da2321a0fec0b3008e40c40e48c88836b00cc09881b503d702cc17082d3027a0d5c31d828d03c607ac08741e3860a010c0f1877a836b00cc09885a50562011c063808502ae00943728133008e0f2c4748617020d031e09880330166011c00486d11901020e84f8ed4806706d4007803303fa352a019c2af0066) (ReplayFast.packedGroup 6 0x303205fc00f02ce354205ec02702bd027e7328e790396382a048c4930299020612b850680b7009c13b4059849e04b2020c191004f010402d820300b2031c013405980b211cc013805b02aa02040238005011e051460d40818b4632d202cc05b00b20204728809103c239aa048c8251cf9020602d8059013e020465f8217029d020604f8091004e020402c409f804e016c107802700b6024404f83b7075e168c1e38dee813f33140bf822e8123016c02c81670d8602c41da80c51bfa04bc72c402780b602fc04f80910082016c71c80bd004e38f43738e42804f0164020840102ce175c21c8c09209e009c17c40bd80b6010471c809f012202f42d281c100b1027e020805b1c8e027c05fc041008e38f42588e48813f0244020805b00b238e43198e431c9209ac0df8e3f013e200c71e815d071e351406d8c08817b192471e409180b6010465e8e410122011c71e81451c91024602d80411c86390465e83b70d7e38e202dc0bf018e024405e847300b502fe05e80410122001c14540bd812202f405f80590c66096c3f285970ff902f605f80bd012211cc003804702fa07bc319831d085e30bc3d4822d184e124c82e8066817f0244239804706de002c0f484b106b502f6048804708e601040ba4091812207dc05f8059017a047c0e28007190107de05f80c7008207dc048900f2022402c1d58ec883831b0c21680f9060e0dac0e0855f0b3507de05f8059017a06fe0df85d9068e082c31981f70f09082e19582a883ef03dc19440bd812202fc05e8041018e3fe205ec0bd018e02fa04fc2250d8610b4183809f03de088c18e40bd812202fc02090090082401c805805904560b146d38c710022082c0e080bd0b4e0cf20dfc7a1017a0a0c0bd81bf0f3107960038c86838b07940e287b30d5e0e9c3db81f68023004405284b920bd024605f80c70121089607e80f88447059c21680b106d614ac18540fd814a070436581d10d8610b4183809f09be0c2a07cc1670d8610b439f80b1077a0bdc1b54091817e0164020809101fa18cc18e826b0336036c07c40fd8082024419240f99ffe0ee46d24091817e016402081ef0c6611241358091067a036c29180f903ca010404b8da91b5636b46d782010fd608946b940f985e6016206dc783089207bc06582428123016405f809101b6010407c800718fe2fcc0ae8c7281f318cc135844903e2001c63c8c35040231ca048c0410122001c63a824117e5024605f80590c6605f418e87a9055e08b4851826b03de0c2c07e806701f2088c06d804101220fb41e9850d05fe0dac20e800718fe13d4639422583f2186206dc0590082001c4128c78817f036c05f829c81b7036c05f872283930c1c2d040db839202fc005840101b5072605f872300b2002c69688251a6d02fe0e480bf001609e20fbc5970a9502fe0e481f7001603140e48059045202063d08081044a01643d0804d0bb20e7c30e82ef04d60db433980bf086a13c431882750c4a0a7c3884229845e0b840bf8d35078e08a20bfc5a30f6209d466e9045078e15bc21a87eb0aca05fc15a41c183821e6a117c22f0c92168c670422f8f6a34ca114c4a519b1089604786490675085e3c182248393002c0e48216844b07143d9864d0d5e0e9c2cb84c90a95085e0208d0f1a2212c468a40c580b21b0c216836b07ea196c3ba405980b2031410b84730b4606f210bc0c5008211cc21f40c580b20312025c1c50f660e9c04082bf057a152c118804a83c339f43748dec818b078406280411c72083e2d18de483c307840628041040507860f0820f018a168c6f6420f818a168c65a83b70d7e37ba0f0c0c500820782101ce3b0b46379a0f0ce3b1c720604721412d883a141a090c63308920a92062c059018a0ddc0f080c50016010416582551a42107c16b40c5818a04840058d1b08e60d7a090c0c503c2002c69883a519bd031609681e10242002c00381e9018a34642398bde818b168c06241e99a2e11cc047412d8082048421f800b08e63432090c1e906de078400580070406179406280db9a6e0f1c17a40c5883e13d412a80370cca418c09d858f091e09ec2c8860505a21a243b6812d01b60484062420380160a220f4c1e10082002c68883a519a5078602c81e103d207de00585a319ad078602c81e903c2168c023831a83c307a42d1800b03023372063c1ef03c2138203dc1ef0c66112429e81db04e20d7403d80c683d3072402cc1ef00820c7429e819b00b107260e48041008e1be20e4c0410596010400581811a25070e359838b050d063e058807482eb001c63984b118fd055614d8cc6829f001460540c1a09a3522049c19b0901023e18482dc80830104133808f02ea05ec0bc81c303da066c02182db087a053a047c041011e099c3c1825f02f607b404c804306ce0b6c36e83e6811f0104133817d02f605e42b382c3013102060fb8322808307a412f8041063a1cac0cd833d05b6016631b8784808307a404083230126023c02c81c901021e0c020405987320c5c353879709960892020c08f008205f402c80c1041e085c16d832b0b820b3412340c181820cdc0aa83808127023c02080930392020412f87830e56010c16d81db03ba11cc0c780c1857219241d280c0831f08bc1d981558016396c04b8d4a8127097412f878300b21cac02182db051e091c16685c28103)) (q (ReplayFast.packedGroup 6 0x11dc23d81bb061e01fc05d83a90602018c1514051861a10b402885f70106036a028c42d07de1d9c0238053086a11541a780db0b3616ec36183b50146017c11f8051036a10b43ba405180a210b4023802700b2192c085c12f1e21017e02380510ece0fbc02984550d860fd41d483b5085a0d3c06d85a10c7a20cc0a3805f01ee09b40138059038a03ac33b866b1e2103de18182fb0545036e361807f89a214c2029c3ef0ece10b44198147008e1c6c2ae836d0c9e4304011805301f20c54275805f00fe0c3c333870c80ff18f42d085c500fe0a5419580f706861e1413640a59dba0e3c612405182ce01442168147008e02cc1b586c3014a031c03980da818f0fd406685fb07510296216836b016214541744051818e38dc0af80c7014a014202fc0330f9206c4337805e820f011c0df40fd8e4a1d0a063c047004e031c06dc1071f1d031e06d81f3018d036e17983c70216031a011c0b10daa008a052c6c3076a016405280471fa9029671b8677001e00ac07e8f7480d3038c71580691f96019430f4069822e01a433b802a80d33fa4224806906ba07c406d8fe5032e3182034c0a50f8d00fe22481ef063a0da40338069045a00fc295812503e2073a087c0e3076a0db420e8fe7076e33fc319810f049e3fbc283806c822f1af41d880e2821f0ed41b681ef0c6601a4135872e80db043c0368fd2821f043c0158115812e038a087c10f022a3c5c071806d1fa63fcc1e380e30cd63fda08ac06d1fa63fcc07183c7022a3fac3658ec318d2188c0cb8ff5022e3fc208ac6e91d8501b62398c69000e38ca01ac06d04c602cc0f78357063a02ac00180350615043e683800b1c65038e06980591fad034e71480e31d723f7c20f83a51f92101c2228fe104ba034a084c0ab0241038e12280e308e63f22071c109209a00ac0b38fd701c6129475c410982123f2402c8fd7074a3ae2084c0471fae042475c405980b23f6a084c399050e0dac0d48fe080b33f8c08480b3022a008402c8fde821304547e08fe31c5204240878fdf0a0e418c20e82c9031e054a087cfc11c5204247f18167016204e403a4109849e09547ef842d03921b0a02cc06d00b2054a030c36d06d60ed40304101821e098408440eb81c63f241e58fd081c70f341e48fdc81bb029c7b440bf857a0aec09b40bd8f4a0a441248179048e0004137817a815314741f1821881131c14133868d03a60662040c101040900ae0158d4308e606aa03ecd43025636642f28d5a805736540958d99074a356a00ec0b3003a00ac03e80bf085a094203ec07d010235ec6e880471b6e37540148dc0810300ac00e8581015204ac013816880fb01f42c0801d005602a409580270152022203ec01d005602a4095802701ae01f400e802b015204ac01380d7032a007401580bd015204ac2c0802701ae002407180290d5e02046a440bd803a00ac05480bd025502a601981b3015100ae02380eb005636fc0888dd6805703ac00e802b01ba04ac0138143004a04bc1da864c8287007401580dd0256009c4198168822302cc12940eb9b8600ac00e80dd0256011c6e48dc71b6a0eac6b040dd81ba00ca015c0eb005604aa075c01d00661e940e581b301be03ac10c83fb0f6e05da075c6990ee60f8a015c0470056009c0e380d6805700ac01380d702fa00245fc80e397ee2ffc014808982d20092015c02701ae02cc0048bf9008e2fd40158bf6803b022400e812b004e035c0078d4d1aa6052c69e4089803a04ac01380d70112067c39a4089803a04ac21e8089089e086c22a8163003a04ac01380b30f9e20cc13985b102a6044423c8429074203ac3fd401d816600cc0a1801d0522152200ec03300da098c3d2801d051a1e9c14180e303c10076019806d0f261e9400e81e1806601b40598153083a093c0e580bf0682141c6e6867f09cd072e26a8032838b009c095866f077502fe0e280271b3e072c18c8dbb017e372c1d28d688397009c6cf81b103c102fe6a881cb017e009c6cf81e31b6202cc36880aa817f078c6d880b3017e035a0f1c1e31962071411980271b3e0c74319844903620a920f1cdd31bb2371400681e3000a035c6bf8bfb004e08746cf41e197f6001c6a841cb801632c20e2c0d7001e3542071c7a50362004c07187c88257011c6d1812b016235c46cb85870cd506ae0038bf0825706ac0954081883a02020d5c1671b3e368c0a98d43083a366c283824f04aa1a6c6c940a98f4a158c14881ab056e056c3c981d306621a3200fc01f01510706066803081e319bc0788282813706c41dd817901360acc1048730837f012413b4119801633ea02fc05f0621038e188857301c60462028c0511c6d068e03b80d11f55061e2238575018d05fe0058e2682eb2f4c0058c068153001c054415f800e31b20aac6d901fd053e67f814d801638aa098c00f1cd2052c6f4412d8092039a07ac0071841030e2be8de1000e16dc61040498092030c0b68031008e01cc0da816d006203d40238511041201cc35c821d0b39030e384860700920154239816d0346030c004813081870024061816d0346317c6038c6518da0e240a2812d030e2f4a098cc5f17e2087c636412d801231a202ac7070c0e06043064049809204c40b6805508e60d52024c16d00aa09640b680550c1a181c38387910091031e013824a818b12fc6a340c18182) (ReplayFast.packedGroup 6 0x40a8408b807a00c40d8827e810700c40be803718e601ac607407580020334255807502ee05ec2518083068609ac17d81db03120d641c184f107b9020e2558264807b00f4018406b8002022c035808302f605e40d6807481070004066836f0fba028413582cd05d901ae04585fb0116000401b809500d605e41598135053101ae008836f08c200dc00080cd035e0b0414c832f0136112c0488011089603540358821207a185c041409b80020334178409580220dbc2308001019a026c1608094813700441b7846102f2084404ac2f10502112c3e980d50123325c8228c8a811700dc05a8213010f00fc1da8068810700047f780cd20810206007807f804e035a02fc0110ce208e202ec27d07d101660078f7a809b002c67c403983de0462016cc89000e3962008c011006e43bc0088037016a00e402c805d006e0124053802d1dbe3b8403f80e2805b00e402c805d012e00dc02480a7030237bc2bb8eed1d82359c005802d009a07aa02ec039006e01240538001019a3aec6f0816b01e901660138011006e02d401280230072009c01b80a700b23b2477183e11dcd01660c08474802303a400884b500b2017c013800f09c5016601c80b100223b6c0008031019a3bac7748197012e309c6b1805d0135004601c800100223b7c7708059014e009c07180cd00ff3b742fd80a50fbe1acc1758d6080b31bf4008c01109623bca008c01109623bda026c1f904123b040138863014d00460088039078e02c42588ef10dce0dcc77c838b01720132008c039078e0dbc0cb87eb012e12c40fc822719c630bc0088d6c807300e476780590b0a12c476c4059807200dc7678ec702763b446f280231dae418c1648ed8807300e401380c3007b0c640238037016a00f407782d90f4d00f601b84730632011c05a805900fe06bc000803d0a16049c0fa837f01e60434094809c807b01fc18c81af007a0e4c1ca80450102043404181ed03de0272041c17b03b6021c3bd820701e1020627b84f306fd01fe01e8393072a43040404059835e12ac000820900fe1e9c065805903de02b203fc1ed036d00e601c800f001237942398c0080eb07b41324065806e012202fce8d01623aea02ec747036202fc0e8403780ba00dc0b6806480bb017409d805e80bb00dc02e86fc80bf02cc01b805d06f100de03f802700be038c03f802700ba017c75f80750466378435a8495006e01b413386331d8a0514668407f80ba00e203ac05d00be02cc1198ebb004e141202ec05d00be02cc03a802700fe03240a7407f80be017403a802701663fa407180af00561af484f407580be01d402e808280eb0174059810300ea01fc1b8404d809a1e5a03fc0b300ba1e3402e80b303021de203ac0b300ba040c1ce800f01a209740988e7080bb01d402f80d300ba02bc09d802480bb01d402e805f0e56099c2f3817b0c660efc04c836706c60a3c3fb87b3003d01d601380d7001e01d41d2813b067e11cc7254075804e0196057802480bb01fc02f807500ba022c71680651c4e02cc70780090c92301c1718e348117017402f800f01ce01fe03a805d00ca017c03f804b0156007a03fc05f00ba01d41d28fcc80cb017c0688e2d0016001c680806518c5017603a802700ba003c03f405d80ea017401380e1015e02cc09d8e5d1cce0cfc15382e3013d01fe0d1827680eb017403a807f0276009c082819f209e1bea03fc05f00fd01d602f807500ff04ec0694075874a04ec0138105033e003c7308e4b0386397a02fc0b3000200c425587a50e56010c16d828d040e04d4167824680bb02bc03f852900ba017c04a80af03b201b4013802480bf01740578e091ec611141d284071e6a107435380071885017603f80af074a01d402e8f3700be37f202ec05d083e02bc01b8407088a02447b2405d815e02cc1198e0b00ba0a1432e837d006101d60578233014637f40458635086a201c03a40a3883e00dc2038435011602bc05986e2811702bc000828706961f0c012407f815e028c03f8e03083e3d6427a807480ff028c04582330002116c03f86510bca1c3a03fc001015e02cc01282e3004e01fc06740a3815e00047aa845b012b3d7479a86e900e9022e057800101163d5422d86491e69022e2228621015e0004701845b0c9237f2044c00b19c9020e059815480ff02f4148808880bb11143644035806a3da403f8eb71b2a020c07b805d1faa05b40b4806d0116025202ec55300ba1d5204acd951e22055c099808501d6239a045c5fd1f9d020e7ea813d1e22126484f8fd080ff02cc826869480f71a5c0f7807b02f611247ea827102160c14331407b80f603ea00bc017103204040ac850b0129007e00f817480e303641ba4063811e0cec03881bc80bf107c0384059841a022a029c44b01d9014628f8544805b005c01182c70a7a0bf4104823d047609d412787310e8e1e9c01686ea804720cc2168147008e014c02887670e3615741b680b1098a01241748277018e0c1c01186d50b36150418e40518d86014c0288833085a011c02f80590a16143c3b3804904ee0c1c1e0880f0639017e23d876680b30144023846280a7011c216817d00461abc419802704ee01440d2817106c9008e1868051085a051c02384f90ece1b0c029855d0c9e008c07c83150e4202ec29786670545014e3b380510d860fd421680470b32))) (q (q (ReplayFast.packedGroup 6 0xb1c3c281f9016e00ac003822118ba175c7e6403580da005c7e580e3002213d420f8e26802f038c02380170046013c67d803500f5013e00b804702fd005e00b802300d9005e0718017007a013c03e40178f8a014407140018002005a02cc0010189015e00080c080ab000440c40538002414a028c00104a5013e00082aa809b0004027404b800211ba024c001081100860008020807b0004826403b8002093201bc00103cd00b60d78050802300041ef8011008e3f5401b80e2802300440718fef012e00b4015401180223f5201bc097209a00aa016c00120a63f541d28ec4802338dc000871d02bd000e00180018022000402480e300960f7a000c4730001004601e800180b20044000803b080201247e680310bf61dfa008c059002200ec20080491faa00c42fd802c802300ec200803700620164026801100ea01548158445050216d4158805280ab00dc01d804d080200c403a85fb00b200441738c87000e395a025c4b1007500de0248059006e01b40258fce806f01640248fd100760134200803700aa037405a8fcf00ae093c135826904760b1c157805b03ba154406580e3029200aa02dc03b0ade1fb42ab83b50bde441c1b6405782f605e40ee809280ab012402a4053809a1da4008404b8092016401d804d0712389a024c049001e016c0138049001e01dc239864680930124026846900210126013817d00b2000408e8049033e11cc7274049804e0382000c0490002116c02b80530f2a014c02b804b1c6201240e6404b8076004402b80530dd2038a024c03b00220e94025800108b6015c029803700923da202bc07f009a004402e805f0002116c013806100ae384a030c03b0626004202bc057083a1abc008800108b6013413e819d1815015e000845b0076015c72c84f51c95017e1c5836b083a015c000845b004e06e401d836b083a015c1b483b50002116c040802f1cb1015e00885390075014e01d840100020702026c0590002013422d803700be014c02b405f8002013422d803b006e1abc20e80591ff213d4801404d809a00dc02f805908e63fea02fc04d006e146a029c0110076014c0138037000201347e2845b00bd014e026803b0802004401b80010062033401e83a51ff5013601d8401002200dc029804d006201d402c8fff20023ff42228407083a0182026c053009a00ec008803700bf0e947df4053807a0134071803d00a5016600883a5007500f601d84010079014e026803708e6316c01d813b000e1972026c01100760e9401d80370342009c01b82ac80770134013803b008e09dc0268027007602c40128053008e00dc0078e390a1239240148e4280a70134013803b008e09dc026801104fa0fa401d802300a60134008827d0d2611ac1648e8680a70134013803b01620092026c03b00ca0164026806b00f2014c0038083006e01cc2fd808900be07f2044c0110502022c11e82c90016093c3198be6810700dc041405380f200dc01d806500b201ac039804d002202c4044809102f2093c04a8053006e17ec0394095800200dc03980cd00220a5c7ab4091800200dc03980cd002202c40488f57052e09540118f54812300dc03981b1002202c4029c007188a014c0118c42811301ac01b803b00ca0164041c07500e501e603c803b016200dc032805900d601cc04180751c15020e0358001006e00ec032805900e6033403c84cd009a004402980230de901e60358001006e00ec032805900e603340418e7b0076019402c804d00d601e404180110112014c0118e86810701e401b803b00ca01640358073009a004416487690106022601b80730bf601d460c81971cc9020e00080cd00ea39e203cc06b006e00ec032805900e60134742801100ea14d4741406b8076019402c806b09b638c471b802901c501ae026803b00ca011c003827700b2002c035802300da01e43998d0a80f3008c071806b00f231b40148c6680d702c461980b10112008c03c404d8076019402c803700d638947b3804d000e316a026c0371c4a008c0268079816200dc1218633089203dc138406b807600dc03985fb006e10fc02fc023006e01d43198121063e08fa02cc047006e016471c8fbf1eee00dc2fd832480b302c4023801100b2389c6fe8e1300ea395c29a8e5880b30164011806d0162011c788906305923f5202cc04704ee01d402380230bf602c400880590cca0a040f24059a05a3cd429a902e80770164041803b00be025403c808104ba187a02fc0830db200dc10a801104fa41e402f83e90076039202fc037091202d202cc08300220164338806b00be003c71590791cd1017e041806b00b2040c0138fe90106009c7f2805f049e05ec0bc81dd033612047f3406b807601ac0488078812b3e240138fca8123020c04080d11f9501e601b80b5010638ac01384ba80d700ec000800f08b6393202cc083006e3f0c71e802700b100ee01b806b046a02440358011006e02d4074827d012a12ec83c8693099a39bc736809b1ce2396c03c818508d607e40cd82c70076076a04dc623078e396a04ac011012209f41f4806b0205024603580ff01061b62045c297002101ae04180271c5600dc0358fc28107004401b817d006201d40458083089640540358e70810700c42fd808b01060004066817d006e02440358687202502463438e68811700f4726808b0062) (ReplayFast.packedGroup 5 0x1cfc0228e890692204401240078016001c01e80470002009c070800d1ca6353c04b8e60801b00f4000819f20f20ee400e8d4504fa34f2005c0070002009c0708009033e15d460a8023182e304c2fe86010cfa17a2003c001004e0384004819f000e0dbc029804908e60ee460a40078002009c0708009000e1ae42ba839d182a077c19f4007807a001c6a78d471aaa352c0ef8d48800f000401380e1033e001c1dc8e84800f000401380e1033e001c1dc8e6c800f000401380e1033e0ee4729815d1cc1001600080270322059403b803d001a003c11b8cc503fe218a001c027046e0ee40b240018022005c00380030036004c0058109003e00840f68015068a00040024015802e007c01081ed0022000c00980070956002c084801b0086081c00a802904e205e40c6802b00aa0012015c33506b2044c038843f037a0cec2258791050205841504029851a00ea00fc1d7003d0016089800500e1007e0058011002e12ac0bd84a305f6010c16d8270801700440018013000e005c255866f001600a402182df003e07bc1a9401f8046007a014c5b3002d007e00180110026006c038808f074a06f2005c0110006004c00b866f003612ac01081ed03de0754021800b0526064c011862f09be107400f400b8022005c255866f004207b4021800303aa07bc0ad80130036001c0148193011a0cb402a8023001618bc218833b087e069c0de400b88c2021403784fb02f219bc187800b0056165c2f08045073e0daa015c2190d8a1512005c7a30016166a014c1b302e61e8c04c40218006005c00881770316076a00fc071011e14e40de400b883a018a003c037002100160058007000a349c6608029196d002e00f800b05362fa416a8c0c803f2f3c5ec8be703f62f2200ac3910fc60a4c00a4017802200cc02681070061005600a81b301be1b1405487b6802b00b428f86c5043100460108015003e00fc1da8011002e00bc071401f803e00ac0084015802200ac01a8017002a038c619820118cd00ae00b80150056038a010c021025900ae01e815d005500d60038017002a038c6fc82011c61008601c803d006a008407e4017802e013c0a68cff010e005c78a804f01c60044087812e809f005c0aa4035806a005c0aa8035002a005c0718fe9009e3c540438fe7044e33fa027c0e3006a005c7f4801501d2043c35f40398056045400a403580da038c01a8011083e13d201ac015074a378200ac0350006005401c87250aa900e601a8473006a007c0718053002e07bc18e825b0da6004403383b5005e01a201ace271fa20f447138039006a05ec135824f094600847df80e31f9e389c005823b19f6)) (q (ReplayFast.packedGroup 3 0x1600380011cf600140c38e58800b3a140018e730dd237d2001c001004e038400186f10006011c72980071cea193401e83b51a9e19dc73040038016000401380e1000a003401e83a70c9a000435784cb07820fdc2a3819b0005003600580410001002e0008007004e0384004800b001a012c6a6400d808e002402c800d0c9a0ed435f8056801b011c00480590046000460b8c01181a04fc0888c0880170024023800b0d72025c606400b8002011c0058e4f0c9a0ed40a48e4a8017002c0ff83cd001a046c6f5400d83fe008c32683b5012e398c72f855b02de060a005c1ff008e009c73d8e591bea048c08f83cd0a4a) (q (ReplayFast.packedGroup 2 0x1c0058e75000639b420880048017002c00281df0006000401380e10016001c7348001069a352c01e839c801700040018007004e03840058e691c9a00242238c0e8017000401380e1000a001c249909f0016003420886b8801b000401380e1000a05041cb84ff003200245f4400b8926427c72780531a99) (ReplayFast.packedGroup 1 0x601fc0004003801e000c0038001004e038472e8e61001230342238e4b069a00f46a440038016000401380e10de2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32020 : (runProg 6 (evenMask 217) (s32020,get4 s32020 0) p32020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h69 h74 h75 h85 h98 h114 h117 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u117 (R u113 (R u85 Z2714 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s32020 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z5025,Z7703,(R u65 Z25 65)⟩,⟨(R Z1172 u21 21),Z5815,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2083,(R (R Z6748 u74 74) u75 75),Z2083,Z2083⟩,⟨Z3167,(R Z7195 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z335,Z5183,Z335,Z335⟩,⟨Z1376,(R Z6036 u74 74),Z1376,Z1376⟩,⟨(R u112 Z2279 112),(R Z6848 u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3536,(R (R (R Z7286 u74 74) u118 118) u125 125),Z3536,Z3536⟩⟩,⟨⟨Z654,Z5336,Z654,Z654⟩,⟨(R u96 Z1549 96),(R Z6244 u75 75),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2461 48),Z6965,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4767,(R Z7403 u101 101),Z4767,Z4767⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5630,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6592,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2946,Z7080,Z2946,Z2946⟩,⟨Z4943,Z7519,Z4943,Z4943⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z5046,(R Z7769 u101 101),(R u2 Z152 2)⟩,⟨(R u96 Z1229 96),Z5849,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2158 u34 34),(R Z6766 u75 75),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3235,(R Z7213 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z378,Z5211,Z378,Z378⟩,⟨Z1413,Z6090,Z1413,Z1413⟩,⟨(R (R Z2342 u101 101) u125 125),(R Z6882 u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,⟨Z3672,(R Z7307 u75 75),Z3672,Z3672⟩⟩,⟨⟨Z695,Z5389,Z695,Z695⟩,⟨(R u32 Z1582 32),Z6324,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2483 112),(R Z7009 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4850,Z7438,Z4850,Z4850⟩⟩,⟨⟨Z995,Z5686,Z995,Z995⟩,⟨(R u98 Z1857 98),(R Z6652 u125 125),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7105,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4966,(R Z7547 u118 118),Z4966,Z4966⟩⟩⟩,⟨⟨⟨Z187,Z5067,(R Z7822 u125 125),Z187⟩,⟨Z1283,Z5867,Z1283,Z1283⟩,⟨Z2203,(R Z6789 u119 119),Z2203,Z2203⟩,⟨Z3331,(R (R Z7243 u74 74) u118 118),Z3331,Z3331⟩⟩,⟨⟨(R u2 Z477 2),Z5257,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R u96 Z1456 96),Z6160,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2364 48),(R (R Z6909 u74 74) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3829,(R (R Z7328 u75 75) u119 119),Z3829,Z3829⟩⟩,⟨⟨Z742,Z5476,Z742,Z742⟩,⟨(R u32 Z1642 32),(R Z6384 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2674,(R Z7039 u74 74),Z2674,Z2674⟩,⟨Z4908,(R (R Z7464 u101 101) u119 119),Z4908,Z4908⟩⟩,⟨⟨Z1029,Z5724,Z1029,Z1029⟩,⟨(R (R Z1974 u101 101) u118 118),Z6704,(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R Z3048 u121 121),(R (R Z7147 u101 101) u118 118),(R Z3048 u121 121),(R Z3048 u121 121)⟩,⟨Z4984,(R Z7580 u101 101),Z4984,Z4984⟩⟩⟩,⟨⟨⟨Z293,Z5133,Z293,Z293⟩,⟨Z1337,Z5974,Z1337,Z1337⟩,⟨(R Z2239 u75 75),Z6811,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3439,(R (R (R Z7268 u74 74) u101 101) u119 119),Z3439,Z3439⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5286,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u85 Z1509 85),(R Z6198 u74 74),(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2409 48),(R Z6930 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3879,(R (R (R Z7373 u75 75) u101 101) u119 119),Z3879,Z3879⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5558,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),(R Z6504 u101 101),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2797,(R (R Z7060 u75 75) u101 101),Z2797,Z2797⟩,⟨Z4927,(R (R Z7485 u119 119) u125 125),Z4927,Z4927⟩⟩,⟨⟨(R Z1116 u21 21),Z5760,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u48 Z2039 48),(R Z6727 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3092,(R (R Z7175 u74 74) u75 75),Z3092,Z3092⟩,⟨Z5004,(R Z7610 u101 101),Z5004,Z5004⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z5031,(R (R Z7707 u101 101) u118 118),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1186 85),Z5825,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6753 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3182,(R Z7199 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z345,Z5187,Z345,Z345⟩,⟨Z1390,Z6046,Z1390,Z1390⟩,⟨(R u112 Z2286 112),(R Z6855 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3595,(R (R Z7292 u74 74) u125 125),Z3595,Z3595⟩⟩,⟨⟨(R Z665 u69 69),Z5355,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1559 96),(R Z6268 u75 75),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2471 48),Z6969,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4775,(R Z7407 u119 119),Z4775,Z4775⟩⟩,⟨⟨Z967,Z5652,Z967,Z967⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6608 u101 101),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2965,(R Z7087 u101 101),Z2965,Z2965⟩,⟨Z4947,Z7532,Z4947,Z4947⟩⟩⟩,⟨⟨⟨(R u2 Z156 2),Z5052,(R Z7781 u125 125),(R u2 Z156 2)⟩,⟨(R u96 Z1241 96),Z5855,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u98 Z2167 98),(R Z6773 u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3259 u119 119) u125 125),(R (R Z7219 u74 74) u101 101),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z403,Z5227,Z403,Z403⟩,⟨(R u32 Z1425 32),(R Z6100 u125 125),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2346 u101 101) u125 125),Z6888,(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,⟨Z3710,(R Z7313 u75 75),Z3710,Z3710⟩⟩,⟨⟨Z707,Z5404,Z707,Z707⟩,⟨(R u96 Z1602 96),(R Z6336 u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2628,(R (R Z7015 u101 101) u125 125),Z2628,Z2628⟩,⟨Z4874,(R Z7443 u125 125),Z4874,Z4874⟩⟩,⟨⟨Z1014,Z5695,Z1014,Z1014⟩,⟨Z1869,Z6668,Z1869,Z1869⟩,⟨Z3006,Z7121,Z3006,Z3006⟩,⟨Z4971,(R Z7551 u125 125),Z4971,Z4971⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5071,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5871,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨Z2208,Z6793,Z2208,Z2208⟩,⟨Z3339,(R (R Z7247 u74 74) u125 125),Z3339,Z3339⟩⟩,⟨⟨Z519,Z5261,Z519,Z519⟩,⟨Z1485,(R (R Z6170 u74 74) u75 75),Z1485,Z1485⟩,⟨(R u112 Z2378 112),(R (R Z6913 u74 74) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3858,(R (R Z7345 u75 75) u101 101),Z3858,Z3858⟩⟩,⟨⟨Z748,Z5487,Z748,Z748⟩,⟨(R u96 Z1646 96),(R Z6400 u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7045 u74 74) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z4913,(R Z7469 u118 118),Z4913,Z4913⟩⟩,⟨⟨Z1037,Z5733,Z1037,Z1037⟩,⟨Z1990,Z6713,Z1990,Z1990⟩,⟨Z3054,(R (R Z7151 u101 101) u125 125),Z3054,Z3054⟩,⟨Z4990,(R Z7597 u101 101),Z4990,Z4990⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5143,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1348,Z6004,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6815,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3455,(R Z7272 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z618,Z5291,Z618,Z618⟩,⟨(R u32 Z1521 32),(R Z6206 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2429 112),Z6943,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3885,(R Z7377 u75 75),Z3885,Z3885⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5572,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6520 u119 119),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7065 u75 75),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4931,Z7492,Z4931,Z4931⟩⟩,⟨⟨(R u85 Z1122 85),Z5776,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2048 48),(R Z6731 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3104,(R (R Z7181 u74 74) u75 75),Z3104,Z3104⟩,⟨Z5010,(R Z7614 u119 119),Z5010,Z5010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5035,(R (R Z7711 u101 101) u125 125),(R u65 Z115 65)⟩,⟨(R u32 Z1203 32),Z5829,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2116,(R Z6758 u74 74),Z2116,Z2116⟩,⟨(R Z3207 u125 125),(R Z7204 u74 74),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z350 u69 69),Z5193,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1401,Z6060,Z1401,Z1401⟩,⟨Z2306,(R Z6861 u101 101),Z2306,Z2306⟩,⟨Z3617,(R Z7298 u75 75),Z3617,Z3617⟩⟩,⟨⟨(R Z670 u69 69),Z5362,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1573 32),(R (R Z6280 u75 75) u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2475 112),Z6985,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4783,Z7414,Z4783,Z4783⟩⟩,⟨⟨(R Z983 u81 81),Z5669,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1844 u34 34),(R Z6620 u101 101),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7094 u125 125),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z4951,(R Z7539 u101 101),Z4951,Z4951⟩⟩⟩,⟨⟨⟨Z161,Z5058,(R Z7796 u125 125),Z161⟩,⟨(R u96 Z1247 96),Z5859,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u98 Z2179 98),Z6779,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7223 u74 74) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u65 Z450 65),Z5241,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1432 32),Z6114,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2350 48),Z6898,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3760,(R Z7318 u75 75),Z3760,Z3760⟩⟩,⟨⟨Z724,Z5414,Z724,Z724⟩,⟨(R u96 Z1606 96),Z6358,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2648,Z7019,Z2648,Z2648⟩,⟨Z4893,(R Z7456 u118 118),Z4893,Z4893⟩⟩,⟨⟨Z1018,Z5700,Z1018,Z1018⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6680 u118 118),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7125,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨Z4975,(R Z7556 u125 125),Z4975,Z4975⟩⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5083,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1315,(R Z5934 u118 118),Z1315,Z1315⟩,⟨Z2223,Z6799,Z2223,Z2223⟩,⟨Z3394,(R (R Z7260 u74 74) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5265,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R Z1490 u21 21),(R Z6176 u74 74),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2388 112),(R Z6919 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3862,(R Z7363 u75 75),Z3862,Z3862⟩⟩,⟨⟨(R Z771 u75 75),Z5500,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1650 96),Z6424,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2750,(R Z7050 u74 74),Z2750,Z2750⟩,⟨Z4918,(R Z7473 u125 125),Z4918,Z4918⟩⟩,⟨⟨Z1041,Z5743,Z1041,Z1041⟩,⟨Z2021,Z6717,Z2021,Z2021⟩,⟨Z3074,(R (R Z7163 u118 118) u119 119),Z3074,Z3074⟩,⟨Z4995,(R Z7601 u119 119),Z4995,Z4995⟩⟩⟩,⟨⟨⟨Z309,Z5147,Z309,Z309⟩,⟨(R Z1356 u74 74),Z6020,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u48 Z2255 48),(R Z6831 u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3510,(R Z7276 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z634,Z5303,Z634,Z634⟩,⟨(R u32 Z1531 32),(R (R Z6218 u74 74) u119 119),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2433 112),Z6952,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z4737,(R (R Z7387 u75 75) u125 125),Z4737,Z4737⟩⟩,⟨⟨(R u2 Z897 2),Z5581,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6570 u101 101),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2856,Z7069,Z2856,Z2856⟩,⟨Z4935,Z7498,Z4935,Z4935⟩⟩,⟨⟨(R u85 Z1129 85),Z5785,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u112 Z2064 112),Z6735,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,(R (R Z7185 u74 74) u75 75),Z3121,Z3121⟩,⟨Z5014,Z7620,Z5014,Z5014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5040,Z7720,(R u65 Z127 65)⟩,⟨(R u32 Z1216 32),Z5834,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6762 u74 74),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3224,(R Z7209 u74 74),Z3224,Z3224⟩⟩,⟨⟨Z359,Z5197,Z359,Z359⟩,⟨(R Z1409 u75 75),Z6080,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2315,Z6866,Z2315,Z2315⟩,⟨Z3654,(R (R Z7302 u75 75) u118 118),Z3654,Z3654⟩⟩,⟨⟨Z690,Z5376,Z690,Z690⟩,⟨(R u32 Z1578 32),(R (R Z6292 u75 75) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2479 112),(R Z7004 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4831,(R Z7422 u125 125),Z4831,Z4831⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5682,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u98 Z1848 98),(R Z6636 u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2991,Z7100,Z2991,Z2991⟩,⟨Z4958,(R Z7543 u101 101),Z4958,Z4958⟩⟩⟩,⟨⟨⟨Z175,Z5063,(R (R Z7816 u101 101) u125 125),Z175⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5863,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2193,(R Z6785 u101 101),Z2193,Z2193⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7239 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z471,Z5251,Z471,Z471⟩,⟨(R u96 Z1446 96),Z6136,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2360 48),(R Z6903 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3764,(R (R Z7324 u75 75) u101 101),Z3764,Z3764⟩⟩,⟨⟨Z738,Z5453,Z738,Z738⟩,⟨(R u32 Z1628 32),(R Z6372 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7033 u119 119) u125 125),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4904,(R Z7460 u125 125),Z4904,Z4904⟩⟩,⟨⟨Z1024,Z5706,Z1024,Z1024⟩,⟨(R Z1946 u34 34),(R Z6692 u119 119),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z3032,(R Z7141 u119 119),Z3032,Z3032⟩,⟨Z4979,Z7564,Z4979,Z4979⟩⟩⟩,⟨⟨⟨(R u2 Z265 2),Z5120,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨Z1328,Z5960,Z1328,Z1328⟩,⟨Z2232,(R Z6805 u125 125),Z2232,Z2232⟩,⟨Z3433,(R (R Z7264 u74 74) u125 125),Z3433,Z3433⟩⟩,⟨⟨Z588,Z5274,Z588,Z588⟩,⟨(R u85 Z1500 85),(R Z6182 u74 74),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2402 48),(R Z6926 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3874,(R (R Z7369 u75 75) u125 125),Z3874,Z3874⟩⟩,⟨⟨(R Z775 u75 75),Z5526,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1654 96),Z6440,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7054 u75 75),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,⟨Z4923,(R Z7478 u125 125),Z4923,Z4923⟩⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),Z5747,(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨(R (R Z2027 u101 101) u119 119),(R Z6723 u101 101),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3080,(R Z7171 u125 125),Z3080,Z3080⟩,⟨Z4999,(R Z7606 u101 101),Z4999,Z4999⟩⟩⟩,⟨⟨⟨Z331,Z5163,Z331,Z331⟩,⟨Z1368,Z6030,Z1368,Z1368⟩,⟨(R u112 Z2269 112),(R Z6835 u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3528,(R Z7281 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z647,Z5307,Z647,Z647⟩,⟨(R u32 Z1535 32),(R (R Z6230 u74 74) u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2437 112),Z6960,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z4750,(R (R Z7397 u75 75) u125 125),Z4750,Z4750⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5597,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1796,(R Z6582 u118 118),Z1796,Z1796⟩,⟨(R (R Z2888 u118 118) u119 119),Z7075,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩,⟨Z4939,(R Z7514 u101 101),Z4939,Z4939⟩⟩,⟨⟨Z1148,Z5801,Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R Z6744 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7189 u74 74),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,⟨Z5018,(R Z7697 u101 101),Z5018,Z5018⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z5028,(R Z7704 u125 125),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1175 85),Z5816,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2084,(R Z6749 u74 74),Z2084,Z2084⟩,⟨Z3175,(R Z7196 u74 74),Z3175,Z3175⟩⟩,⟨⟨Z336,Z5184,Z336,Z336⟩,⟨Z1379,(R Z6038 u75 75),Z1379,Z1379⟩,⟨(R u112 Z2280 112),Z6849,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3564,(R (R Z7288 u74 74) u119 119),Z3564,Z3564⟩⟩,⟨⟨Z656,Z5337,Z656,Z656⟩,⟨(R u96 Z1556 96),(R Z6252 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2463 48),(R Z6966 u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z4772,Z7404,Z4772,Z4772⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5634,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R Z1813 u97 97),Z6596,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2958,Z7082,Z2958,Z2958⟩,⟨Z4944,Z7520,Z4944,Z4944⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z5047,(R (R Z7775 u101 101) u125 125),(R u2 Z153 2)⟩,⟨(R u96 Z1232 96),Z5852,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2162 u34 34),(R Z6768 u75 75),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3236,(R (R Z7214 u74 74) u125 125),Z3236,Z3236⟩⟩,⟨⟨Z379,Z5217,Z379,Z379⟩,⟨(R u32 Z1414 32),Z6092,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2343 u101 101),(R Z6883 u125 125),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3675,(R Z7309 u75 75),Z3675,Z3675⟩⟩,⟨⟨Z697,Z5391,Z697,Z697⟩,⟨(R u96 Z1599 96),Z6328,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2484 112),(R (R Z7011 u101 101) u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4854,(R Z7439 u118 118),Z4854,Z4854⟩⟩,⟨⟨Z997,Z5692,Z997,Z997⟩,⟨(R u98 Z1858 98),(R Z6656 u118 118),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z2998 u114 114),(R Z7106 u125 125),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4967,(R Z7548 u119 119),Z4967,Z4967⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5068,(R Z7828 u119 119),(R Z188 u66 66)⟩,⟨Z1286,Z5868,Z1286,Z1286⟩,⟨Z2204,Z6790,Z2204,Z2204⟩,⟨Z3333,(R (R Z7244 u74 74) u119 119),Z3333,Z3333⟩⟩,⟨⟨Z478,Z5258,Z478,Z478⟩,⟨(R u96 Z1457 96),Z6164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2375 112),(R Z6910 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3830,(R Z7329 u75 75),Z3830,Z3830⟩⟩,⟨⟨Z743,Z5479,Z743,Z743⟩,⟨(R u96 Z1643 96),(R Z6388 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7040 u74 74),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z4909,(R Z7465 u101 101),Z4909,Z4909⟩⟩,⟨⟨Z1030,Z5726,Z1030,Z1030⟩,⟨Z1977,(R Z6708 u125 125),Z1977,Z1977⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7148 u101 101) u119 119),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4985,Z7581,Z4985,Z4985⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5137,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1338,Z5980,Z1338,Z1338⟩,⟨(R Z2240 u75 75),Z6812,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3451,(R (R Z7269 u74 74) u101 101),Z3451,Z3451⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5287,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R Z1515 u125 125),(R Z6200 u74 74),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u48 Z2410 48),(R (R Z6931 u75 75) u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3880,(R (R Z7374 u75 75) u101 101),Z3880,Z3880⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5560,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u98 Z1749 98),Z6508,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2807,(R Z7061 u75 75),Z2807,Z2807⟩,⟨Z4928,Z7486,Z4928,Z4928⟩⟩,⟨⟨(R Z1118 u21 21),Z5764,(R Z1118 u21 21),(R Z1118 u21 21)⟩,⟨(R u48 Z2044 48),Z6728,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3099,(R (R Z7177 u74 74) u75 75),Z3099,Z3099⟩,⟨Z5006,(R (R Z7611 u101 101) u125 125),Z5006,Z5006⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5032,(R (R Z7708 u101 101) u119 119),(R u2 (R u1 Z40 1) 2)⟩,⟨(R u85 Z1188 85),Z5826,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6755 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3184,(R Z7200 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R Z347 u69 69),Z5188,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1395,Z6048,Z1395,Z1395⟩,⟨(R u112 Z2287 112),(R Z6856 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3614,(R Z7293 u75 75),Z3614,Z3614⟩⟩,⟨⟨(R Z666 u69 69),Z5357,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1560 96),(R Z6270 u75 75),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2472 112),(R Z6970 u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4776,Z7408,Z4776,Z4776⟩⟩,⟨⟨Z968,Z5658,Z968,Z968⟩,⟨Z1818,(R (R Z6612 u101 101) u118 118),Z1818,Z1818⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),Z7088,(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z4948,(R Z7535 u119 119),Z4948,Z4948⟩⟩⟩,⟨⟨⟨Z158,Z5053,(R Z7792 u119 119),Z158⟩,⟨(R u96 Z1242 96),Z5856,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2168,(R Z6776 u75 75),Z2168,Z2168⟩,⟨(R Z3260 u125 125),(R Z7220 u74 74),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z404,Z5230,Z404,Z404⟩,⟨(R u32 Z1426 32),(R Z6102 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2347 u101 101) u125 125),Z6890,(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,⟨Z3733,(R Z7314 u75 75),Z3733,Z3733⟩⟩,⟨⟨(R Z720 u74 74),Z5405,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1603 96),(R Z6346 u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2645,Z7016,Z2645,Z2645⟩,⟨Z4875,(R Z7453 u101 101),Z4875,Z4875⟩⟩,⟨⟨Z1015,Z5696,Z1015,Z1015⟩,⟨Z1873,(R Z6670 u125 125),Z1873,Z1873⟩,⟨Z3009,Z7122,Z3009,Z3009⟩,⟨Z4972,(R Z7553 u119 119),Z4972,Z4972⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5072,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5872,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨Z2209,Z6795,Z2209,Z2209⟩,⟨Z3341,(R (R Z7257 u74 74) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z522,Z5262,Z522,Z522⟩,⟨(R Z1487 u21 21),(R (R Z6172 u74 74) u75 75),(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2385 112),(R Z6914 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3859,(R Z7346 u75 75),Z3859,Z3859⟩⟩,⟨⟨Z749,Z5493,Z749,Z749⟩,⟨(R u96 Z1647 96),Z6408,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R Z2680 u114 114),(R Z7046 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z4915,(R Z7470 u119 119),Z4915,Z4915⟩⟩,⟨⟨Z1038,Z5738,Z1038,Z1038⟩,⟨Z1993,(R Z6714 u74 74),Z1993,Z1993⟩,⟨Z3066,Z7155,Z3066,Z3066⟩,⟨Z4991,Z7598,Z4991,Z4991⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5144,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1351,Z6008,Z1351,Z1351⟩,⟨(R u48 Z2248 48),Z6816,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3456,(R (R Z7273 u74 74) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z621,Z5293,Z621,Z621⟩,⟨(R u32 Z1522 32),(R Z6208 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2430 112),Z6946,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3886,(R (R Z7379 u75 75) u119 119),Z3886,Z3886⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5574,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6524,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7066 u75 75),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4932,(R Z7493 u101 101),Z4932,Z4932⟩⟩,⟨⟨(R u85 Z1124 85),Z5779,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2050 48),(R Z6732 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,(R (R Z7182 u74 74) u75 75),Z3108,Z3108⟩,⟨Z5011,Z7615,Z5011,Z5011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5036,Z7712,(R u65 Z117 65)⟩,⟨(R u32 Z1209 32),Z5831,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6759 u74 74) u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7206 u74 74),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R Z352 u69 69),Z5194,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1404,Z6066,Z1404,Z1404⟩,⟨Z2312,(R (R Z6862 u101 101) u125 125),Z2312,Z2312⟩,⟨Z3618,(R (R Z7299 u75 75) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z671,Z5368,Z671,Z671⟩,⟨(R u32 Z1575 32),(R Z6284 u75 75),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2476 112),(R Z6988 u119 119),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4793,(R Z7415 u101 101),Z4793,Z4793⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5671,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u98 Z1845 98),(R Z6624 u101 101),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2984,Z7096,Z2984,Z2984⟩,⟨Z4952,(R Z7540 u101 101),Z4952,Z4952⟩⟩⟩,⟨⟨⟨Z172,Z5060,(R Z7801 u101 101),Z172⟩,⟨Z1254,Z5860,Z1254,Z1254⟩,⟨(R Z2185 u74 74),Z6780,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7224 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u65 Z452 65),Z5242,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1440 96),Z6120,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2351 48),(R Z6900 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3761,(R (R Z7319 u75 75) u125 125),Z3761,Z3761⟩⟩,⟨⟨Z735,Z5416,Z735,Z735⟩,⟨(R u96 Z1607 96),Z6366,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z7020,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4900,(R Z7457 u119 119),Z4900,Z4900⟩⟩,⟨⟨Z1019,Z5702,Z1019,Z1019⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6684 u118 118),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7126,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨Z4976,(R Z7561 u119 119),Z4976,Z4976⟩⟩⟩,⟨⟨⟨Z261,Z5097,Z261,Z261⟩,⟨Z1316,(R Z5951 u125 125),Z1316,Z1316⟩,⟨Z2226,(R Z6802 u119 119),Z2226,Z2226⟩,⟨Z3395,(R (R Z7261 u74 74) u119 119),Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5266,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R Z1491 u21 21),(R Z6178 u74 74),(R Z1491 u21 21),(R Z1491 u21 21)⟩,⟨(R u112 Z2389 112),(R Z6921 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3863,(R (R Z7365 u75 75) u118 118),Z3863,Z3863⟩⟩,⟨⟨(R Z772 u75 75),Z5501,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1651 96),Z6428,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2754,(R Z7051 u74 74),Z2754,Z2754⟩,⟨Z4920,(R Z7475 u119 119),Z4920,Z4920⟩⟩,⟨⟨(R u85 Z1070 85),Z5744,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6718,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3075,(R Z7164 u118 118),Z3075,Z3075⟩,⟨Z4996,Z7602,Z4996,Z4996⟩⟩⟩,⟨⟨⟨Z310,Z5152,Z310,Z310⟩,⟨(R Z1359 u74 74),Z6024,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2259 48),Z6832,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3512,(R (R Z7277 u74 74) u125 125),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5304,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1532 32),(R (R Z6220 u74 74) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2434 112),(R Z6955 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z4743,(R (R (R Z7391 u75 75) u118 118) u125 125),Z4743,Z4743⟩⟩,⟨⟨Z920,Z5583,Z920,Z920⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6572 u101 101),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2865,Z7071,Z2865,Z2865⟩,⟨Z4936,Z7499,Z4936,Z4936⟩⟩,⟨⟨Z1133,Z5787,Z1133,Z1133⟩,⟨(R u112 Z2065 112),Z6737,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R Z7186 u74 74) u75 75),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,⟨Z5015,(R Z7627 u119 119),Z5015,Z5015⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z5041,Z7721,(R u65 Z130 65)⟩,⟨(R u32 Z1218 32),Z5836,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6763 u74 74) u125 125),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3228,(R (R Z7210 u74 74) u118 118),Z3228,Z3228⟩⟩,⟨⟨Z360,Z5198,Z360,Z360⟩,⟨(R Z1410 u75 75),(R Z6082 u118 118),(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2318,Z6867,Z2318,Z2318⟩,⟨Z3656,(R (R Z7303 u75 75) u119 119),Z3656,Z3656⟩⟩,⟨⟨Z692,Z5379,Z692,Z692⟩,⟨(R u32 Z1579 32),Z6294,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2480 112),Z7006,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4843,Z7435,Z4843,Z4843⟩⟩,⟨⟨Z989,Z5683,Z989,Z989⟩,⟨Z1852,(R Z6640 u119 119),Z1852,Z1852⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7102 u118 118),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z4960,(R Z7544 u101 101),Z4960,Z4960⟩⟩⟩,⟨⟨⟨Z177,Z5064,(R (R Z7817 u101 101) u125 125),Z177⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5864,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2198,Z6786,Z2198,Z2198⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7240 u74 74) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z472,Z5252,Z472,Z472⟩,⟨(R u96 Z1450 96),(R Z6140 u101 101),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2361 48),(R Z6904 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3826,(R Z7325 u75 75),Z3826,Z3826⟩⟩,⟨⟨Z739,Z5455,Z739,Z739⟩,⟨(R u32 Z1629 32),Z6373,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2671,(R Z7035 u125 125),Z2671,Z2671⟩,⟨Z4905,(R Z7461 u101 101),Z4905,Z4905⟩⟩,⟨⟨Z1025,Z5707,Z1025,Z1025⟩,⟨(R Z1950 u34 34),(R Z6696 u119 119),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z3035,Z7142,Z3035,Z3035⟩,⟨Z4981,(R Z7565 u125 125),Z4981,Z4981⟩⟩⟩,⟨⟨⟨Z287,Z5122,Z287,Z287⟩,⟨Z1330,(R Z5962 u74 74),Z1330,Z1330⟩,⟨Z2236,Z6807,Z2236,Z2236⟩,⟨Z3434,(R (R Z7265 u74 74) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z590,Z5276,Z590,Z590⟩,⟨(R u85 Z1503 85),(R Z6184 u74 74),(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2404 48),(R (R Z6927 u75 75) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3875,(R (R Z7370 u75 75) u101 101),Z3875,Z3875⟩⟩,⟨⟨Z777,Z5529,Z777,Z777⟩,⟨(R u96 Z1655 96),Z6444,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7055 u75 75),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,⟨Z4924,(R (R Z7479 u118 118) u119 119),Z4924,Z4924⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5748,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z2028 u119 119),Z6724,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3082,(R Z7172 u125 125),Z3082,Z3082⟩,⟨Z5000,(R (R Z7607 u101 101) u118 118),Z5000,Z5000⟩⟩⟩,⟨⟨⟨Z332,Z5164,Z332,Z332⟩,⟨Z1371,Z6032,Z1371,Z1371⟩,⟨(R u112 Z2273 112),Z6836,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3530,(R (R Z7282 u74 74) u125 125),Z3530,Z3530⟩⟩,⟨⟨Z648,Z5309,Z648,Z648⟩,⟨(R u96 Z1546 96),(R (R Z6232 u74 74) u125 125),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2453,Z6962,Z2453,Z2453⟩,⟨Z4751,Z7398,Z4751,Z4751⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5603,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1798,(R Z6584 u118 118),Z1798,Z1798⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7077 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z4940,Z7515,Z4940,Z4940⟩⟩,⟨⟨Z1155,Z5810,Z1155,Z1155⟩,⟨(R u112 Z2073 112),Z6745,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3158,(R Z7191 u74 74),Z3158,Z3158⟩,⟨Z5019,Z7699,Z5019,Z5019⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z5029,(R Z7705 u101 101),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 Z1177 85),Z5823,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z6750 u74 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3176,(R (R Z7197 u74 74) u118 118),Z3176,Z3176⟩⟩,⟨⟨Z343,Z5185,Z343,Z343⟩,⟨Z1380,(R Z6040 u75 75),Z1380,Z1380⟩,⟨(R u112 Z2281 112),Z6850,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3566,(R (R (R Z7289 u74 74) u119 119) u125 125),Z3566,Z3566⟩⟩,⟨⟨Z657,Z5342,Z657,Z657⟩,⟨(R u96 Z1557 96),(R Z6260 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2466 48),(R Z6967 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z4773,Z7405,Z4773,Z4773⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5636,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z6600 u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2959,Z7084,Z2959,Z2959⟩,⟨Z4945,(R Z7521 u125 125),Z4945,Z4945⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z5050,(R Z7777 u118 118),(R u2 Z154 2)⟩,⟨(R u96 Z1236 96),Z5853,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u98 Z2164 98),(R (R Z6771 u75 75) u101 101),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3256,(R Z7216 u74 74),Z3256,Z3256⟩⟩,⟨⟨Z380,Z5221,Z380,Z380⟩,⟨(R u32 Z1419 32),Z6094,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2344 u125 125),(R Z6884 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3677,(R Z7311 u75 75),Z3677,Z3677⟩⟩,⟨⟨Z705,Z5393,Z705,Z705⟩,⟨(R u96 Z1600 96),(R Z6330 u118 118),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2485 112),(R Z7013 u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4865,(R Z7440 u119 119),Z4865,Z4865⟩⟩,⟨⟨Z999,Z5693,Z999,Z999⟩,⟨(R u98 Z1859 98),(R Z6660 u119 119),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2999,Z7119,Z2999,Z2999⟩,⟨Z4968,Z7549,Z4968,Z4968⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5069,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1292,Z5869,Z1292,Z1292⟩,⟨Z2205,Z6791,Z2205,Z2205⟩,⟨Z3335,(R Z7245 u74 74),Z3335,Z3335⟩⟩,⟨⟨(R (R Z482 u9 9) u138 138),Z5259,(R (R Z482 u9 9) u138 138),(R (R Z482 u9 9) u138 138)⟩,⟨(R u96 Z1458 96),(R Z6166 u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2376 112),(R Z6911 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3831,(R (R Z7331 u75 75) u125 125),Z3831,Z3831⟩⟩,⟨⟨Z746,Z5480,Z746,Z746⟩,⟨(R u96 Z1644 96),Z6392,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7042 u74 74),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z4910,(R Z7466 u101 101),Z4910,Z4910⟩⟩,⟨⟨Z1031,Z5727,Z1031,Z1031⟩,⟨Z1978,(R Z6710 u125 125),Z1978,Z1978⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7149 u101 101),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4986,Z7582,Z4986,Z4986⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5138,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1340,Z5996,Z1340,Z1340⟩,⟨(R Z2241 u75 75),(R Z6813 u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3452,(R (R Z7270 u74 74) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R Z616 u75 75),Z5288,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1519,(R (R Z6202 u74 74) u101 101),Z1519,Z1519⟩,⟨(R u48 Z2411 48),Z6933,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3881,(R (R Z7375 u75 75) u101 101),Z3881,Z3881⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5561,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6512,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7063 u75 75) u118 118),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4929,(R Z7488 u125 125),Z4929,Z4929⟩⟩,⟨⟨(R Z1119 u21 21),Z5765,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2045 48),Z6729,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3101,(R (R Z7179 u74 74) u75 75),Z3101,Z3101⟩,⟨Z5007,Z7612,Z5007,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5033,(R Z7709 u101 101),(R u2 (R u1 Z41 1) 2)⟩,⟨Z1191,Z5827,Z1191,Z1191⟩,⟨Z2110,(R (R Z6756 u74 74) u101 101),Z2110,Z2110⟩,⟨(R (R Z3205 u118 118) u125 125),(R (R Z7201 u74 74) u125 125),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R Z348 u69 69),Z5189,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1397,Z6050,Z1397,Z1397⟩,⟨Z2295,(R (R Z6859 u101 101) u119 119),Z2295,Z2295⟩,⟨Z3615,(R Z7294 u75 75),Z3615,Z3615⟩⟩,⟨⟨(R Z668 u69 69),Z5359,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1561 96),(R Z6272 u75 75),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2473 112),Z6983,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4778,Z7409,Z4778,Z4778⟩⟩,⟨⟨Z970,Z5661,Z970,Z970⟩,⟨Z1824,(R (R Z6614 u101 101) u119 119),Z1824,Z1824⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7091 u119 119),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z4949,Z7537,Z4949,Z4949⟩⟩⟩,⟨⟨⟨Z159,Z5055,Z7794,Z159⟩,⟨(R u96 Z1244 96),Z5857,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u98 Z2170 98),(R Z6777 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7221 u74 74),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z405,Z5235,Z405,Z405⟩,⟨(R u32 Z1430 32),(R Z6104 u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2348,Z6894,Z2348,Z2348⟩,⟨Z3758,(R (R Z7316 u75 75) u119 119),Z3758,Z3758⟩⟩,⟨⟨Z721,Z5407,Z721,Z721⟩,⟨(R u96 Z1604 96),(R Z6348 u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2646,(R Z7017 u118 118),Z2646,Z2646⟩,⟨Z4878,Z7454,Z4878,Z4878⟩⟩,⟨⟨Z1016,Z5697,Z1016,Z1016⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R Z6672 u125 125),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨Z3018,(R Z7123 u118 118),Z3018,Z3018⟩,⟨Z4973,Z7554,Z4973,Z4973⟩⟩⟩,⟨⟨⟨Z247,Z5077,Z247,Z247⟩,⟨(R (R Z1306 u81 81) u121 121),Z5879,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2217,Z6797,Z2217,Z2217⟩,⟨Z3392,(R Z7258 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R Z1488 u21 21),(R Z6174 u74 74),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2386 112),(R Z6915 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3860,(R (R Z7349 u75 75) u119 119),Z3860,Z3860⟩⟩,⟨⟨Z764,Z5494,Z764,Z764⟩,⟨(R u96 Z1648 96),Z6416,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2748,(R Z7047 u74 74),Z2748,Z2748⟩,⟨Z4916,Z7471,Z4916,Z4916⟩⟩,⟨⟨Z1039,Z5741,Z1039,Z1039⟩,⟨Z1996,(R Z6715 u75 75),Z1996,Z1996⟩,⟨Z3068,(R Z7158 u118 118),Z3068,Z3068⟩,⟨Z4992,Z7599,Z4992,Z4992⟩⟩⟩,⟨⟨⟨Z300,Z5145,Z300,Z300⟩,⟨(R Z1354 u74 74),(R Z6012 u118 118),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u48 Z2249 48),(R Z6817 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3460,(R (R Z7274 u74 74) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z622,Z5297,Z622,Z622⟩,⟨(R u32 Z1523 32),(R Z6212 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2431 112),Z6950,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z4733,(R (R Z7384 u75 75) u119 119),Z4733,Z4733⟩⟩,⟨⟨Z883,Z5576,Z883,Z883⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6528,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z2840,(R (R Z7067 u75 75) u125 125),Z2840,Z2840⟩,⟨Z4933,Z7494,Z4933,Z4933⟩⟩,⟨⟨(R u85 Z1126 85),Z5783,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2058 112),Z6733,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,(R (R (R Z7183 u74 74) u75 75) u118 118),Z3109,Z3109⟩,⟨Z5012,Z7616,Z5012,Z5012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5038,Z7716,(R u65 Z118 65)⟩,⟨(R u32 Z1210 32),Z5832,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2131 u97 97),(R (R Z6760 u74 74) u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3211,(R (R Z7207 u74 74) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z353,Z5195,Z353,Z353⟩,⟨(R Z1407 u75 75),Z6074,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2313,(R Z6864 u118 118),Z2313,Z2313⟩,⟨Z3619,(R Z7300 u75 75),Z3619,Z3619⟩⟩,⟨⟨Z676,Z5374,Z676,Z676⟩,⟨(R u32 Z1576 32),(R Z6288 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2477 112),(R Z6991 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4812,Z7416,Z4812,Z4812⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5679,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u98 Z1846 98),(R (R Z6628 u101 101) u125 125),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2985,Z7098,Z2985,Z2985⟩,⟨Z4956,(R (R Z7541 u101 101) u118 118),Z4956,Z4956⟩⟩⟩,⟨⟨⟨Z173,Z5061,(R (R Z7807 u101 101) u125 125),Z173⟩,⟨Z1255,Z5861,Z1255,Z1255⟩,⟨Z2189,Z6782,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7225 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z5247,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u96 Z1444 96),Z6128,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2352 48),(R (R Z6901 u74 74) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3762,(R Z7321 u75 75),Z3762,Z3762⟩⟩,⟨⟨Z736,Z5417,Z736,Z736⟩,⟨(R u96 Z1608 96),Z6368,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7023 u119 119),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4902,Z7458,Z4902,Z4902⟩⟩,⟨⟨Z1022,Z5704,Z1022,Z1022⟩,⟨Z1924,(R (R Z6686 u118 118) u125 125),Z1924,Z1924⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z7137 u101 101),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨Z4977,(R Z7562 u119 119),Z4977,Z4977⟩⟩⟩,⟨⟨⟨Z262,Z5101,Z262,Z262⟩,⟨Z1317,Z5954,Z1317,Z1317⟩,⟨Z2227,Z6803,Z2227,Z2227⟩,⟨Z3397,(R Z7262 u74 74),Z3397,Z3397⟩⟩,⟨⟨Z567,Z5267,Z567,Z567⟩,⟨(R u85 Z1497 85),(R Z6179 u74 74),(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2390 112),(R Z6923 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3864,(R (R Z7366 u75 75) u119 119),Z3864,Z3864⟩⟩,⟨⟨(R Z773 u75 75),Z5505,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1652 96),(R Z6432 u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z7052 u74 74) u125 125),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,⟨Z4921,Z7476,Z4921,Z4921⟩⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),Z5745,(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨(R Z2025 u101 101),Z6720,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3077,(R (R Z7166 u118 118) u125 125),Z3077,Z3077⟩,⟨Z4997,(R Z7604 u125 125),Z4997,Z4997⟩⟩⟩,⟨⟨⟨Z320,Z5156,Z320,Z320⟩,⟨Z1360,(R Z6026 u125 125),Z1360,Z1360⟩,⟨(R u48 Z2260 48),Z6833,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3514,(R (R Z7279 u74 74) u119 119),Z3514,Z3514⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5305,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1533 32),(R Z6224 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2435 112),Z6957,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z4744,(R (R Z7393 u75 75) u119 119),Z4744,Z4744⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5585,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z6576,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2866,Z7073,Z2866,Z2866⟩,⟨Z4937,(R Z7500 u125 125),Z4937,Z4937⟩⟩,⟨⟨Z1138,Z5788,Z1138,Z1138⟩,⟨(R u112 Z2067 112),Z6739,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z7187 u74 74) u75 75) u125 125),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨Z5016,Z7630,Z5016,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),Z5042,(R Z7722 u125 125),(R Z139 u75 75)⟩,⟨(R u32 Z1219 32),Z5837,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2136,(R Z6764 u75 75),Z2136,Z2136⟩,⟨Z3233,(R (R Z7211 u74 74) u119 119),Z3233,Z3233⟩⟩,⟨⟨Z374,Z5202,Z374,Z374⟩,⟨(R Z1411 u75 75),(R Z6084 u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2328,(R Z6868 u125 125),Z2328,Z2328⟩,⟨Z3660,(R Z7305 u75 75),Z3660,Z3660⟩⟩,⟨⟨Z693,Z5380,Z693,Z693⟩,⟨(R u32 Z1580 32),(R Z6318 u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2481 112),Z7007,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4846,(R Z7436 u101 101),Z4846,Z4846⟩⟩,⟨⟨Z992,Z5684,Z992,Z992⟩,⟨Z1854,Z6644,Z1854,Z1854⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7103 u119 119),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z4962,(R (R Z7545 u101 101) u125 125),Z4962,Z4962⟩⟩⟩,⟨⟨⟨Z185,Z5065,(R Z7819 u119 119),Z185⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5865,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2200,Z6787,Z2200,Z2200⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7241 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z475,Z5253,Z475,Z475⟩,⟨(R u96 Z1451 96),Z6148,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2362 48),(R Z6906 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3827,(R Z7326 u75 75),Z3827,Z3827⟩⟩,⟨⟨Z740,Z5459,Z740,Z740⟩,⟨(R u32 Z1632 32),Z6375,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2672,(R (R Z7037 u74 74) u75 75),Z2672,Z2672⟩,⟨Z4906,(R Z7462 u101 101),Z4906,Z4906⟩⟩,⟨⟨Z1027,Z5712,Z1027,Z1027⟩,⟨(R u98 Z1963 98),(R (R Z6698 u119 119) u125 125),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z3046 u115 115) u121 121),Z7143,(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z4982,(R Z7566 u125 125),Z4982,Z4982⟩⟩⟩,⟨⟨⟨Z288,Z5127,Z288,Z288⟩,⟨Z1333,(R Z5964 u74 74),Z1333,Z1333⟩,⟨(R Z2237 u75 75),Z6809,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3436,(R (R Z7266 u74 74) u101 101),Z3436,Z3436⟩⟩,⟨⟨Z591,Z5280,Z591,Z591⟩,⟨Z1504,(R Z6190 u74 74),Z1504,Z1504⟩,⟨(R u48 Z2405 48),(R (R Z6928 u75 75) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3877,(R (R Z7371 u75 75) u101 101),Z3877,Z3877⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5547,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),(R Z6448 u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2795,(R Z7057 u75 75),Z2795,Z2795⟩,⟨Z4925,(R Z7483 u119 119),Z4925,Z4925⟩⟩,⟨⟨Z1095,Z5749,Z1095,Z1095⟩,⟨(R (R Z2029 u101 101) u119 119),Z6725,(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3086,(R (R Z7173 u74 74) u75 75),Z3086,Z3086⟩,⟨Z5001,(R (R Z7608 u101 101) u119 119),Z5001,Z5001⟩⟩⟩,⟨⟨⟨Z333,Z5173,Z333,Z333⟩,⟨Z1374,(R Z6034 u74 74),Z1374,Z1374⟩,⟨(R u112 Z2274 112),Z6837,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3531,(R (R (R Z7283 u74 74) u118 118) u119 119),Z3531,Z3531⟩⟩,⟨⟨Z650,Z5312,Z650,Z650⟩,⟨(R u96 Z1547 96),(R Z6238 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2457 48),(R Z6963 u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z4757,Z7400,Z4757,Z4757⟩⟩,⟨⟨Z936,Z5618,Z936,Z936⟩,⟨Z1800,(R Z6586 u119 119),Z1800,Z1800⟩,⟨(R Z2891 u119 119),(R Z7078 u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z4941,Z7516,Z4941,Z4941⟩⟩,⟨⟨Z1166,Z5811,Z1166,Z1166⟩,⟨(R u112 Z2074 112),Z6746,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3163,(R Z7193 u74 74),Z3163,Z3163⟩,⟨Z5020,(R Z7700 u118 118),Z5020,Z5020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z5030,(R Z7706 u101 101),(R u2 (R u1 Z37 1) 2)⟩,⟨(R u85 Z1185 85),Z5824,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6751 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3181,(R (R Z7198 u74 74) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z344,Z5186,Z344,Z344⟩,⟨Z1388,Z6042,Z1388,Z1388⟩,⟨(R u112 Z2285 112),Z6854,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3589,(R (R Z7291 u74 74) u125 125),Z3589,Z3589⟩⟩,⟨⟨Z660,Z5353,Z660,Z660⟩,⟨(R u96 Z1558 96),(R (R Z6264 u75 75) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2467 48),Z6968,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4774,(R Z7406 u118 118),Z4774,Z4774⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5649,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6604 u101 101),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2962,Z7086,Z2962,Z2962⟩,⟨Z4946,(R Z7531 u101 101),Z4946,Z4946⟩⟩⟩,⟨⟨⟨(R u2 Z155 2),Z5051,Z7779,(R u2 Z155 2)⟩,⟨(R u96 Z1238 96),Z5854,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R Z6772 u75 75),Z2165,Z2165⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7218 u74 74),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z386,Z5225,Z386,Z386⟩,⟨(R u32 Z1420 32),(R Z6098 u125 125),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2345 u101 101) u125 125),(R Z6885 u75 75),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,⟨Z3708,(R (R Z7312 u75 75) u101 101),Z3708,Z3708⟩⟩,⟨⟨Z706,Z5394,Z706,Z706⟩,⟨(R u96 Z1601 96),(R Z6332 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2487 112),(R Z7014 u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4871,Z7442,Z4871,Z4871⟩⟩,⟨⟨Z1005,Z5694,Z1005,Z1005⟩,⟨(R u98 Z1860 98),Z6664,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z3005,(R Z7120 u101 101),Z3005,Z3005⟩,⟨Z4969,Z7550,Z4969,Z4969⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5070,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5870,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2207,(R Z6792 u125 125),Z2207,Z2207⟩,⟨Z3337,(R Z7246 u74 74),Z3337,Z3337⟩⟩,⟨⟨Z518,Z5260,Z518,Z518⟩,⟨Z1466,(R Z6168 u125 125),Z1466,Z1466⟩,⟨(R u112 Z2377 112),(R (R Z6912 u74 74) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3832,(R Z7344 u75 75),Z3832,Z3832⟩⟩,⟨⟨Z747,Z5482,Z747,Z747⟩,⟨(R u96 Z1645 96),(R Z6398 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7044 u74 74),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z4911,(R (R Z7467 u101 101) u125 125),Z4911,Z4911⟩⟩,⟨⟨Z1036,Z5728,Z1036,Z1036⟩,⟨Z1989,(R Z6712 u125 125),Z1989,Z1989⟩,⟨Z3052,(R Z7150 u101 101),Z3052,Z3052⟩,⟨Z4988,(R Z7584 u119 119),Z4988,Z4988⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5139,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1342,(R Z6000 u101 101),Z1342,Z1342⟩,⟨Z2242,(R Z6814 u119 119),Z2242,Z2242⟩,⟨Z3454,(R (R (R Z7271 u74 74) u101 101) u125 125),Z3454,Z3454⟩⟩,⟨⟨(R Z617 u74 74),Z5290,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1520 32),(R (R Z6204 u74 74) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2428 112),(R Z6938 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3882,(R (R (R Z7376 u75 75) u101 101) u125 125),Z3882,Z3882⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5563,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6516 u118 118),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7064 u75 75) u119 119),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4930,Z7490,Z4930,Z4930⟩⟩,⟨⟨Z1121,Z5775,Z1121,Z1121⟩,⟨(R u48 Z2047 48),(R Z6730 u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3103,(R (R (R Z7180 u74 74) u75 75) u101 101),Z3103,Z3103⟩,⟨Z5009,(R Z7613 u118 118),Z5009,Z5009⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5034,(R Z7710 u101 101),(R u2 (R u1 Z43 1) 2)⟩,⟨(R Z1199 u119 119),Z5828,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2113,(R Z6757 u74 74),Z2113,Z2113⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7202 u74 74),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R Z349 u69 69),Z5192,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1399,Z6058,Z1399,Z1399⟩,⟨Z2300,(R Z6860 u101 101),Z2300,Z2300⟩,⟨Z3616,(R Z7296 u75 75),Z3616,Z3616⟩⟩,⟨⟨(R Z669 u69 69),Z5360,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1572,(R (R Z6276 u75 75) u118 118),Z1572,Z1572⟩,⟨(R u112 Z2474 112),(R Z6984 u101 101),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4779,(R Z7410 u125 125),Z4779,Z4779⟩⟩,⟨⟨Z979,Z5668,Z979,Z979⟩,⟨Z1828,(R (R Z6616 u101 101) u119 119),Z1828,Z1828⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7092,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z4950,(R Z7538 u125 125),Z4950,Z4950⟩⟩⟩,⟨⟨⟨Z160,Z5056,(R Z7795 u125 125),Z160⟩,⟨(R u96 Z1245 96),Z5858,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2176 98),(R (R Z6778 u75 75) u125 125),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3264,(R (R Z7222 u74 74) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),Z5236,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1431 32),(R Z6108 u75 75),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2349 48),(R Z6896 u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3759,(R Z7317 u75 75),Z3759,Z3759⟩⟩,⟨⟨(R Z723 u74 74),Z5408,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),Z6350,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2647,(R Z7018 u119 119),Z2647,Z2647⟩,⟨Z4888,Z7455,Z4888,Z4888⟩⟩,⟨⟨Z1017,Z5699,Z1017,Z1017⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6676 u118 118) u119 119),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7124 u119 119),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨Z4974,Z7555,Z4974,Z4974⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z5078,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1307,Z5930,Z1307,Z1307⟩,⟨Z2218,(R Z6798 u101 101),Z2218,Z2218⟩,⟨Z3393,(R Z7259 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5264,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1489,(R Z6175 u74 74),Z1489,Z1489⟩,⟨(R u112 Z2387 112),(R (R Z6916 u74 74) u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3861,(R (R Z7362 u75 75) u101 101),Z3861,Z3861⟩⟩,⟨⟨Z766,Z5498,Z766,Z766⟩,⟨(R u96 Z1649 96),(R Z6420 u101 101),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,(R (R Z7049 u74 74) u119 119),Z2749,Z2749⟩,⟨Z4917,Z7472,Z4917,Z4917⟩⟩,⟨⟨Z1040,Z5742,Z1040,Z1040⟩,⟨Z2010,Z6716,Z2010,Z2010⟩,⟨Z3073,(R Z7162 u125 125),Z3073,Z3073⟩,⟨Z4994,(R Z7600 u118 118),Z4994,Z4994⟩⟩⟩,⟨⟨⟨Z308,Z5146,Z308,Z308⟩,⟨Z1355,(R Z6016 u119 119),Z1355,Z1355⟩,⟨(R u48 Z2254 48),Z6830,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3467,(R Z7275 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z628,Z5298,Z628,Z628⟩,⟨(R u32 Z1530 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2432 112),(R Z6951 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z4734,(R Z7386 u75 75),Z4734,Z4734⟩⟩,⟨⟨(R u2 Z895 2),Z5580,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1765,(R Z6532 u125 125),Z1765,Z1765⟩,⟨Z2841,Z7068,Z2841,Z2841⟩,⟨Z4934,(R Z7497 u119 119),Z4934,Z4934⟩⟩,⟨⟨(R u85 Z1127 85),Z5784,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u112 Z2061 112),Z6734,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,(R (R (R Z7184 u74 74) u75 75) u119 119),Z3115,Z3115⟩,⟨Z5013,(R Z7617 u125 125),Z5013,Z5013⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5039,(R Z7719 u119 119),(R u65 Z126 65)⟩,⟨(R u32 Z1215 32),Z5833,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6761 u74 74),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3222,(R Z7208 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z354,Z5196,Z354,Z354⟩,⟨Z1408,Z6078,Z1408,Z1408⟩,⟨Z2314,(R Z6865 u119 119),Z2314,Z2314⟩,⟨Z3620,(R Z7301 u75 75),Z3620,Z3620⟩⟩,⟨⟨Z689,Z5375,Z689,Z689⟩,⟨(R u32 Z1577 32),(R (R Z6290 u75 75) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2478 112),Z7002,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4821,Z7420,Z4821,Z4821⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5681,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u98 Z1847 98),Z6632,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2988,(R Z7099 u101 101),Z2988,Z2988⟩,⟨Z4957,(R (R Z7542 u101 101) u119 119),Z4957,Z4957⟩⟩⟩,⟨⟨⟨Z174,Z5062,(R (R Z7813 u101 101) u119 119),Z174⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5862,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2191,Z6784,Z2191,Z2191⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7226 u74 74) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u2 Z470 2),Z5250,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R u96 Z1445 96),Z6134,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2359 48),(R Z6902 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3763,(R Z7323 u75 75),Z3763,Z3763⟩⟩,⟨⟨Z737,Z5436,Z737,Z737⟩,⟨Z1624,(R Z6370 u101 101),Z1624,Z1624⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7027 u118 118) u119 119),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4903,Z7459,Z4903,Z4903⟩⟩,⟨⟨Z1023,Z5705,Z1023,Z1023⟩,⟨Z1934,(R (R Z6688 u118 118) u125 125),Z1934,Z1934⟩,⟨Z3031,(R Z7140 u118 118),Z3031,Z3031⟩,⟨Z4978,(R (R Z7563 u119 119) u125 125),Z4978,Z4978⟩⟩⟩,⟨⟨⟨Z263,Z5116,Z263,Z263⟩,⟨Z1327,Z5956,Z1327,Z1327⟩,⟨Z2229,Z6804,Z2229,Z2229⟩,⟨Z3399,(R Z7263 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z573,Z5272,Z573,Z573⟩,⟨Z1498,(R Z6180 u74 74),Z1498,Z1498⟩,⟨Z2401,(R (R Z6924 u75 75) u101 101),Z2401,Z2401⟩,⟨Z3873,(R Z7367 u75 75),Z3873,Z3873⟩⟩,⟨⟨Z774,Z5508,Z774,Z774⟩,⟨(R u96 Z1653 96),(R Z6436 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7053 u75 75),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,⟨Z4922,Z7477,Z4922,Z4922⟩⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),Z5746,(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨(R (R Z2026 u101 101) u119 119),Z6722,(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3078,(R (R Z7169 u119 119) u125 125),Z3078,Z3078⟩,⟨Z4998,(R Z7605 u101 101),Z4998,Z4998⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5160,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1363,(R Z6028 u125 125),Z1363,Z1363⟩,⟨(R u48 Z2261 48),(R Z6834 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3515,(R Z7280 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z645,Z5306,Z645,Z645⟩,⟨(R u32 Z1534 32),(R Z6228 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2436 112),(R Z6958 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z4745,(R (R (R Z7394 u75 75) u119 119) u125 125),Z4745,Z4745⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5586,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z6580,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7074 u101 101),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩,⟨Z4938,Z7513,Z4938,Z4938⟩⟩,⟨⟨(R Z1147 u118 118),Z5795,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u112 Z2070 112),(R Z6740 u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z7188 u74 74),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨Z5017,(R Z7631 u125 125),Z5017,Z5017⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z5044,(R Z7728 u119 119),Z141⟩,⟨(R u32 Z1221 32),Z5846,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2146,(R Z6765 u75 75),Z2146,Z2146⟩,⟨Z3234,(R Z7212 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z377,Z5203,Z377,Z377⟩,⟨(R Z1412 u75 75),(R Z6086 u119 119),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2334,(R Z6873 u125 125),Z2334,Z2334⟩,⟨Z3671,(R (R Z7306 u75 75) u125 125),Z3671,Z3671⟩⟩,⟨⟨Z694,Z5381,Z694,Z694⟩,⟨(R u32 Z1581 32),(R Z6320 u101 101),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2482 112),(R Z7008 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4848,Z7437,Z4848,Z4848⟩⟩,⟨⟨Z993,Z5685,Z993,Z993⟩,⟨(R u98 Z1856 98),Z6648,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7104,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z4965,Z7546,Z4965,Z4965⟩⟩⟩,⟨⟨⟨Z186,Z5066,Z7821,Z186⟩,⟨Z1281,Z5866,Z1281,Z1281⟩,⟨Z2202,(R Z6788 u118 118),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7242 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u2 Z476 2),Z5255,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u96 Z1452 96),(R Z6156 u119 119),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2363 48),(R Z6908 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3828,(R (R Z7327 u75 75) u118 118),Z3828,Z3828⟩⟩,⟨⟨Z741,Z5472,Z741,Z741⟩,⟨(R u32 Z1633 32),Z6380,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2673,(R Z7038 u74 74),Z2673,Z2673⟩,⟨Z4907,(R (R Z7463 u101 101) u118 118),Z4907,Z4907⟩⟩,⟨⟨Z1028,Z5720,Z1028,Z1028⟩,⟨(R u98 Z1968 98),(R (R Z6700 u119 119) u125 125),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7144 u125 125),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z4983,Z7579,Z4983,Z4983⟩⟩⟩,⟨⟨⟨Z289,Z5132,Z289,Z289⟩,⟨Z1335,(R Z5968 u75 75),Z1335,Z1335⟩,⟨(R Z2238 u75 75),(R Z6810 u101 101),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3437,(R (R (R Z7267 u74 74) u101 101) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5284,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u85 Z1506 85),(R Z6192 u74 74),(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2407 48),(R Z6929 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3878,(R (R (R Z7372 u75 75) u101 101) u118 118),Z3878,Z3878⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5548,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z6500,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2796,(R Z7059 u75 75),Z2796,Z2796⟩,⟨Z4926,(R Z7484 u119 119),Z4926,Z4926⟩⟩,⟨⟨Z1114,Z5752,Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R Z6726 u118 118),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3087,(R (R Z7174 u74 74) u75 75),Z3087,Z3087⟩,⟨Z5002,(R Z7609 u101 101),Z5002,Z5002⟩⟩⟩,⟨⟨⟨Z334,Z5177,Z334,Z334⟩,⟨Z1375,(R Z6035 u74 74),Z1375,Z1375⟩,⟨(R u112 Z2275 112),(R Z6838 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3533,(R (R Z7284 u74 74) u118 118),Z3533,Z3533⟩⟩,⟨⟨Z651,Z5330,Z651,Z651⟩,⟨(R u96 Z1548 96),(R Z6240 u75 75),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2458 48),Z6964,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z4763,Z7402,Z4763,Z4763⟩⟩,⟨⟨Z941,Z5624,Z941,Z941⟩,⟨Z1809,(R Z6588 u119 119),Z1809,Z1809⟩,⟨(R Z2892 u118 118),Z7079,(R Z2892 u118 118),(R Z2892 u118 118)⟩,⟨Z4942,(R Z7518 u119 119),Z4942,Z4942⟩⟩,⟨⟨Z1167,Z5813,Z1167,Z1167⟩,⟨(R u112 Z2076 112),(R Z6747 u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3166,(R (R Z7194 u74 74) u101 101),Z3166,Z3166⟩,⟨Z5021,(R Z7701 u119 119),Z5021,Z5021⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32020 ok32020)
