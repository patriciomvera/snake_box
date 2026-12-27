import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s34982 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3424597) (lf 738668407570071566) (lf 1138821)) (node (lf 96218878664843) (lf 6863008536317934354460) (lf 7748524317148222898218) (lf 96218878664843)) (node (lf 1044949476249747652) (lf 9298122885732774887482) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1827025) (lf 891820489163980868) (lf 1827025) (lf 1827025))) (node (node (lf 43432789811215) (lf 900827140072210486) (lf 7305604288900155785236) (lf 43432789811215)) (node (lf 11879686313) (lf 9297978755151535980574) (lf 9224480031222948347974) (lf 11879686313)) (node (lf 113813078204559) (lf 9372026971011221946454) (lf 113813078204559) (lf 113813078204559)) (node (lf 69276749652014) (lf 78068681129992) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 7822230218758660702340) (lf 7600959357463881646096) (lf 945846087204503574) (lf 7822230218758660702340)) (node (lf 67623924883483) (lf 9297996777246626889772) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368581) (lf 1107974028415385612) (lf 14564368581) (lf 14564368581)) (node (lf 1117028513516011702) (lf 111055640870920) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8117414157133615939732) (lf 9297996766251510611992) (lf 909811792090644506) (lf 8117414157133615939732)) (node (lf 96718788214909369626001440) (lf 7896125296833490157620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356811) (lf 127554154201110) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445881521099733975230) (lf 7453250294686092181516) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 581641) (lf 3482023) (lf 882783596854001678) (lf 581641)) (node (lf 97318390292645) (lf 8043681221830785957916) (lf 9076870034442821681194) (lf 97318390292645)) (node (lf 8634058124478226456770) (lf 9298086864632337252424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16242262210) (lf 1157540566243360838) (lf 16242262210) (lf 16242262210))) (node (node (lf 927837191354310794) (lf 963883583041880142) (lf 9224137730163476873236) (lf 927837191354310794)) (node (lf 11363464596172608782372) (lf 7896161313535881281566) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583965263) (lf 88520081375240) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323012656) (lf 945837291111350280) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 84628054252200188107194376) (lf 6641530511643681980440) (lf 127550328553494) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 9371927868729675431980) (lf 4094124077) (lf 4094124077)) (node (lf 103366625961301253300994070) (lf 909815644944941070) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727731871803) (lf 1107994367903711240) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 999887088878043278) (lf 7896161310237346398232) (lf 9224281848650087874586) (lf 999887088878043278)) (node (lf 9445588753034933305504) (lf 9371927873127721943092) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8389369947) (lf 882794047985975322) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 8781541968785162420236) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476787339) (lf 3408255) (lf 8560181040999756775438) (lf 11476787339)) (node (lf 1433647) (lf 9371909845535072895004) (lf 945866977925742642) (lf 1433647)) (node (lf 114912724082829) (lf 9298113888429124780108) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355079848104) (lf 1044950569250865185) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 936845490254913676) (lf 7379382255796850196496) (lf 8781541973183208931348) (lf 936845490254913676)) (node (lf 16577454263) (lf 8855274917277769089064) (lf 16577454263) (lf 16577454263)) (node (lf 14027399313) (lf 141298653020168) (lf 14027399313) (lf 14027399313)) (node (lf 16980533461) (lf 137447140933640) (lf 16980533461) (lf 16980533461))) (node (node (lf 120407060603027) (lf 8043492068447412797464) (lf 945866977925742614) (lf 120407060603027)) (node (lf 12684992669) (lf 8855364992568851546158) (lf 12684992669) (lf 12684992669)) (node (lf 5973401625) (lf 725164212334313492) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 6272532573176966791180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 2953117733) (lf 6715326497336932417564) (lf 891802890870865956) (lf 2953117733)) (node (lf 954875284611965122) (lf 9298086854736732602422) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832738461) (lf 90163309215777) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 5682263785514463297550) (lf 3473693) (lf 3473693)))) (node (node (node (lf 95118293082253) (lf 900827138461597726) (lf 9224480000436622770190) (lf 95118293082253)) (node (lf 16040452239) (lf 6862972508620426952734) (lf 9224281871739832057924) (lf 16040452239)) (node (lf 43435743043599) (lf 9371927887421373104206) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980467885) (lf 76967290437640) (lf 16980467885) (lf 16980467885))) (node (node (lf 99516339626131) (lf 9371702673355143708688) (lf 738675003700232214) (lf 99516339626131)) (node (lf 12416622761) (lf 9372026945722454507560) (lf 12416622761) (lf 12416622761)) (node (lf 8929206032956583854226) (lf 137449758998536) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69826975031351) (lf 909817289648668680) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537051025429) (lf 7896017195049270280216) (lf 7305649328194964455450) (lf 33537051025429)) (node (lf 12819325087) (lf 9372080992216517935150) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 90170758299670) (lf 16711884953) (lf 16711884953)) (node (lf 69827243663455) (lf 891789696731103244) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1384489) (lf 6862963500321660567580) (lf 9224281854147646013476) (lf 1384489)) (node (lf 57729259987013) (lf 9371846811632964010042) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070879) (lf 1157552658992398378) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 909805195020648462) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 7748371179367729233934) (lf 1597579)) (node (lf 837765199746654346) (lf 8043600157037493141532) (lf 9224263843047671382058) (lf 837765199746654346)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 1810641) (lf 1044942876494856260) (lf 1810641) (lf 1810641))) (node (node (lf 113809185431691) (lf 981891933633462330) (lf 7453223277486374420500) (lf 113809185431691)) (node (lf 16174686377) (lf 8043618172535514284062) (lf 9076870052035007725642) (lf 16174686377)) (node (lf 122609439662223) (lf 9372026973210245202010) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735727) (lf 945833992576417800) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650343447) (lf 9371846788543219826704) (lf 882798990016725014) (lf 30238650343447)) (node (lf 105015911211163) (lf 9371846803936382615596) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510330671253) (lf 141296773808142) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440295481) (lf 135247849472008) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 17044242358287) (lf 8043681219631762702360) (lf 7305793443383040573466) (lf 17044242358287)) (node (lf 1564833) (lf 7822347327737772490804) (lf 1564833) (lf 1564833)) (node (lf 120410684874907) (lf 135247849332758) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056895) (lf 9076563773175485513740) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1677860873) (lf 3424633) (lf 1071934784022134798) (lf 1677860873)) (node (lf 11611234469) (lf 7896125283639350624284) (lf 909834881834975282) (lf 11611234469)) (node (lf 8634058124478159274122) (lf 9371900862525073948744) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 1107994370789785670) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361882121) (lf 963886881576763476) (lf 945837291111596052) (lf 44531361882121)) (node (lf 12416622757) (lf 9298122870339612098590) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 78073982730248) (lf 5436448785) (lf 5436448785)) (node (lf 16175194321) (lf 1125981278890524680) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878685320454292) (lf 7526974227183351070744) (lf 891820483057057814) (lf 972878685320454292)) (node (lf 4094074909) (lf 7896017207143898185774) (lf 4094074909) (lf 4094074909)) (node (lf 135804116164807) (lf 1044923633766301710) (lf 135804116164807) (lf 135804116164807)) (node (lf 68177976049722) (lf 1107996566926999560) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 1318945) (lf 8043744270026546003992) (lf 9076870025646728658970) (lf 1318945)) (node (lf 1728707) (lf 7822257256844736544822) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 909815645750247450) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 8560199054298754662412) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624500363) (lf 981891930814890000) (lf 8560199055398266290190) (lf 13624500363)) (node (lf 11142328850567662002218) (lf 9371927859933582409756) (lf 1071972167417741362) (lf 11142328850567662002218)) (node (lf 14832738507) (lf 9371927886321861476428) (lf 14832738507) (lf 14832738507)) (node (lf 1925323) (lf 1126015363751493665) (lf 1925323) (lf 1925323))) (node (node (lf 115459056894099) (lf 9371630615761105649680) (lf 8560199058696801173524) (lf 115459056894099)) (node (lf 3825655833) (lf 7600959370658021179432) (lf 3825655833) (lf 3825655833)) (node (lf 5772050515) (lf 108862456250376) (lf 5772050515) (lf 5772050515)) (node (lf 16980582581) (lf 882790193923571720) (lf 16980582581) (lf 16980582581))) (node (node (lf 120407194820755) (lf 7822194189957278826520) (lf 1126010965704917014) (lf 120407194820755)) (node (lf 4228341815) (lf 7896161322331974303790) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 882786899482673172) (lf 8120901705) (lf 8120901705)) (node (lf 1711438235534573628) (lf 8781289767206029213708) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 95119098552453) (lf 7600770212876601507868) (lf 7305793448880598712356) (lf 95119098552453)) (node (lf 1630279) (lf 9298122883533751631926) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 1157536165915082788) (lf 6376087631) (lf 6376087631)) (node (lf 3490079) (lf 7305577264003856629774) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552835717) (lf 878300894658461736) (lf 81367216078868) (lf 112711552835717)) (node (lf 3288719405) (lf 6715425577628246376478) (lf 7748542346939895201862) (lf 3288719405)) (node (lf 61028197523471) (lf 9372062995410194464846) (lf 61028197523471) (lf 61028197523471)) (node (lf 16174915757) (lf 76969169485832) (lf 16174915757) (lf 16174915757))) (node (node (lf 99516339658901) (lf 7379481334988652527632) (lf 891797393312530454) (lf 99516339658901)) (node (lf 16711622825) (lf 7600842279266732589100) (lf 16711622825) (lf 16711622825)) (node (lf 51132995625029) (lf 1157506477490077708) (lf 51132995625029) (lf 51132995625029)) (node (lf 69277219209270) (lf 1125990074983677960) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 85837127537679366701088780) (lf 7379517368183718068248) (lf 9076536759274302636058) (lf 85837127537679366701088780)) (node (lf 17114325175) (lf 9297978767246163886132) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694859) (lf 93467145748502) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 1071933684510277644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15637749925) (lf 7379481341585722294300) (lf 891806189405749290) (lf 15637749925)) (node (lf 57729796874309) (lf 9371864826031473524794) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114587343) (lf 1157562554597195818) (lf 17114587343) (lf 17114587343)) (node (lf 3408193) (lf 1107963581577740302) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 11074117765) (lf 3473761) (lf 7231889366900686536718) (lf 11074117765)) (node (lf 1053944579064422538) (lf 7822257242551085383708) (lf 9076707904856236048426) (lf 1053944579064422538)) (node (lf 6040436811) (lf 9372026955618059157562) (lf 6040436811) (lf 6040436811)) (node (lf 2105561) (lf 1126007667169984545) (lf 2105561) (lf 2105561))) (node (node (lf 96217938911371) (lf 954873085252239432) (lf 765693303869227028) (lf 96217938911371)) (node (lf 3624304691) (lf 9371783745845017919518) (lf 9224444009022999085138) (lf 3624304691)) (node (lf 8191291231262545068174) (lf 9298276037806919712880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 1125977980355592200) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3691241495) (lf 9371873810140984098832) (lf 1044928579017981974) (lf 3691241495)) (node (lf 855787295844155546) (lf 9371873825534146887724) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1761367) (lf 765700456868823054) (lf 1761367) (lf 1761367)) (node (lf 16712130777) (lf 945863679390810120) (lf 16712130777) (lf 16712130777))) (node (node (lf 52228882915343) (lf 7896125281440327368728) (lf 7453376403172240179226) (lf 52228882915343)) (node (lf 1548449) (lf 7896161325630509187124) (lf 1548449) (lf 1548449)) (node (lf 8191345281055680184474) (lf 137449758998550) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105599) (lf 945832893065084940) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 7453367389375915655182) (lf 40133852274697)) (node (lf 97318390243469) (lf 8043708243428550230044) (lf 1107993268392067122) (lf 97318390243469)) (node (lf 42336231399437) (lf 9298140907827865796680) (lf 42336231399437) (lf 42336231399437)) (node (lf 540493534982635560) (lf 1157540566511796298) (lf 540493534982635560) (lf 540493534982635560))) (node (node (lf 82209907429036952849072136) (lf 1080983770423492698) (lf 7305793440084505690132) (lf 82209907429036952849072136)) (node (lf 12148056213) (lf 9371927861033094037534) (lf 12148056213) (lf 12148056213)) (node (lf 14027448525) (lf 141297176444936) (lf 14027448525) (lf 14027448525)) (node (lf 2023667) (lf 3355623432) (lf 2023667) (lf 2023667))) (node (node (lf 50031738724379) (lf 9297861658262689251352) (lf 1107993268392067094) (lf 50031738724379)) (node (lf 8389107741) (lf 8043618181331607306286) (lf 8389107741) (lf 8389107741)) (node (lf 1108007568621101266) (lf 1107963581577830414) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204578857179) (lf 1108000964973576200) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 270353) (lf 9371927857734559154200) (lf 7231889378995314442276) (lf 270353)) (node (lf 46184589230149) (lf 7822320307239519846454) (lf 46184589230149) (lf 46184589230149)) (node (lf 14832853205) (lf 1157552657918656538) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 8560235083095773691916) (lf 3375385) (lf 3375385)))) (node (node (node (lf 42333143965709) (lf 878304192388087836) (lf 8560235084195285319694) (lf 42333143965709)) (node (lf 11879702671) (lf 6862945487022662680606) (lf 7748524331441874059332) (lf 11879702671)) (node (lf 14027432077) (lf 9371900865823608832078) (lf 14027432077) (lf 14027432077)) (node (lf 16040943787) (lf 1157560359734657128) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801155093) (lf 8043483056850111528976) (lf 8560235087493820203028) (lf 46732801155093)) (node (lf 8120639541) (lf 8855364989270316662824) (lf 8120639541) (lf 8120639541)) (node (lf 118211795902611) (lf 115459526115336) (lf 118211795902611) (lf 118211795902611)) (node (lf 138555110080692) (lf 1044919782924828680) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 6862900449933387776138) (lf 7379481339386699038744) (lf 1126015363751493654) (lf 6862900449933387776138)) (node (lf 4228309039) (lf 9298122879135705120814) (lf 4228309039) (lf 4228309039)) (node (lf 14564384969) (lf 1157540562887917588) (lf 14564384969) (lf 14564384969)) (node (lf 2072827) (lf 7305577262904345001996) (lf 2072827) (lf 2072827))) (node (node (lf 94569275629700) (lf 8855148809891132719132) (lf 7453376408669798318116) (lf 94569275629700)) (node (lf 47284235075655) (lf 9372026953419035902006) (lf 47284235075655) (lf 47284235075655)) (node (lf 8523604055) (lf 141298653085738) (lf 8523604055) (lf 8523604055)) (node (lf 3506477) (lf 9076464695083194810382) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7527046280383705464964) (lf 900827139401121836) (lf 945837291111366676) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 7896017198347805163550) (lf 8560235114981610897478) (lf 7583703085)) (node (lf 100949364644900102929465358) (lf 9371909876321398472788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957100478636) (lf 945832893064773640) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 117110136316053) (lf 7896026197850478526480) (lf 1071941381091704854) (lf 117110136316053)) (node (lf 33539064487963) (lf 7822230229749414133804) (lf 33539064487963) (lf 33539064487963)) (node (lf 12544200349672429731860) (lf 765700456734605324) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204444672183) (lf 909820588183601160) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86322065875085) (lf 8043600154838469885976) (lf 7305676349792728727578) (lf 86322065875085)) (node (lf 516157) (lf 8043618184630142189620) (lf 516157) (lf 516157)) (node (lf 104576584825608357357895706) (lf 107762944606230) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204578889951) (lf 6272586616372495335436) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 128105521160357) (lf 6862999529118679597084) (lf 1107978974740758570) (lf 128105521160357)) (node (lf 119310502125765) (lf 9150512904345811009594) (lf 119310502125765) (lf 119310502125765)) (node (lf 778321) (lf 141300800766002) (lf 778321) (lf 778321)) (node (lf 3522881) (lf 7231817309306648477710) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13221798021) (lf 3375473) (lf 8560054940210190172174) (lf 13221798021)) (node (lf 26941055082509) (lf 9297996768450533867548) (lf 9224317886243199926314) (lf 26941055082509)) (node (lf 129207314784459) (lf 9298077857433082495048) (lf 129207314784459) (lf 129207314784459)) (node (lf 9445732885817342951584) (lf 909835985037639750) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 783713206245908618) (lf 1144024269602144328) (lf 7748398204264028389396) (lf 783713206245908618)) (node (lf 31339638579237) (lf 7896125284738862252062) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 88520082333708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144045712696787118) (lf 81367216062472) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 387339256781275159) (lf 9372062961325334003728) (lf 107756703334422) (lf 387339256781275159)) (node (lf 1126003273486385306) (lf 9371900847131911159852) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 47834326425623) (lf 882794047180668942) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 1126007667169984520) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 86441664369572614550765582) (lf 7822347312344609701912) (lf 9076689881661633511450) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 8043744285419708792884) (lf 2105529) (lf 2105529)) (node (lf 9224371956382669815962) (lf 765700457674129434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3416479) (lf 9224254819355742208012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10403029131) (lf 3506557) (lf 9076680867865308987406) (lf 10403029131)) (node (lf 12684992677) (lf 9298113862040845713436) (lf 1044943972181000242) (lf 12684992677)) (node (lf 12249052440094493458444) (lf 9372062992111659581512) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835670185) (lf 1107996569813041226) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 792721505079378060) (lf 1144052856904466556) (lf 9224254823753788719124) (lf 792721505079378060)) (node (lf 65425170161687) (lf 9371765736944066543656) (lf 65425170161687) (lf 65425170161687)) (node (lf 14027432137) (lf 90170758299656) (lf 14027432137) (lf 14027432137)) (node (lf 16577880275) (lf 115454224023560) (lf 16577880275) (lf 16577880275))) (node (node (lf 49481915809819) (lf 7379409281792660979736) (lf 1044943972181000214) (lf 49481915809819)) (node (lf 16980091067) (lf 9371846805035894243374) (lf 16980091067) (lf 16980091067)) (node (lf 1777753) (lf 1125988427059118094) (lf 1777753) (lf 1777753)) (node (lf 138004481663163) (lf 1108016358136594440) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319057) (lf 6198817663272125448220) (lf 8781415881189735350308) (lf 1319057)) (node (lf 117111747322053) (lf 7822347328837284118582) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1157560354500165658) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 9224416948942327840780) (lf 3522841) (lf 3522841)))) (node (node (node (lf 95118293049483) (lf 963877533110681628) (lf 8781695092272004923406) (lf 95118293049483)) (node (lf 16040452267) (lf 7527046288075924013086) (lf 9224263857341322543172) (lf 16040452267)) (node (lf 14832738445) (lf 9298122896727891165262) (lf 14832738445) (lf 14832738445)) (node (lf 16980517099) (lf 1126035157578367094) (lf 16980517099) (lf 16980517099))) (node (node (lf 46182978256917) (lf 7379409277394614468624) (lf 9076843000750429503508) (lf 46182978256917)) (node (lf 12416639157) (lf 9371909852132142661672) (lf 12416639157) (lf 12416639157)) (node (lf 133605361344659) (lf 130852689133576) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 765702099425329160) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 6715425574329711493144) (lf 1126035154961088534) (lf 8043618171440365453450)) (node (lf 8523341871) (lf 9150666020136072118318) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 1125988427461771284) (lf 16711885013) (lf 16711885013)) (node (lf 2072797) (lf 738667307118805004) (lf 2072797) (lf 2072797))) (node (node (lf 12215238824) (lf 6862945485923151052828) (lf 9224263839749136498724) (lf 12215238824)) (node (lf 117661167575234) (lf 8043681238323460374586) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523603999) (lf 909820594022334506) (lf 8523603999) (lf 8523603999)) (node (lf 3375413) (lf 765690004797308942) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1171471) (lf 981891932828155950) (lf 1125981278890541076) (lf 1171471)) (node (lf 11879702701) (lf 7600878300367170224158) (lf 8781695123058330501190) (lf 11879702701)) (node (lf 114912858267791) (lf 9372062998708729348180) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 78066802081800) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 8043618164838932889616) (lf 90163309215766) (lf 117110136283269)) (node (lf 67624193450011) (lf 9371756731943835041836) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832804051) (lf 1157536164304470028) (lf 14832804051) (lf 14832804051)) (node (lf 135805995245751) (lf 1107978974740693000) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 121508719730843) (lf 7379535382582227583000) (lf 9076563780872066908186) (lf 121508719730843)) (node (lf 499761) (lf 8043681235024925491252) (lf 499761) (lf 499761)) (node (lf 138003542139083) (lf 111061479538710) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578693311) (lf 9224065668171392303116) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3087368235) (lf 7896017197248293535772) (lf 8781532978078582079530) (lf 3087368235)) (node (lf 128107132035269) (lf 8043735281518988918842) (lf 128107132035269) (lf 128107132035269)) (node (lf 1056849) (lf 141303753916466) (lf 1056849) (lf 1056849)) (node (lf 3490125) (lf 8781343811501069385742) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 1204357) (lf 3539285) (lf 7231862345302922264590) (lf 1204357)) (node (lf 102815948431499) (lf 7379517370382741323804) (lf 8560181056392919564330) (lf 102815948431499)) (node (lf 1044953874296258756) (lf 9371909862027747311674) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2105567) (lf 891820487016497220) (lf 2105567) (lf 2105567))) (node (node (lf 43433863553039) (lf 1135014320695902262) (lf 9076491719979493965844) (lf 43433863553039)) (node (lf 11879686289) (lf 7379535385880762466334) (lf 8781596046065551425610) (lf 11879686289)) (node (lf 122609439694991) (lf 9372062999808240975958) (lf 122609439694991) (lf 122609439694991)) (node (lf 61580100878382) (lf 882783596853706760) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 7822230220957683957892) (lf 7822320286348798918672) (lf 1071946878649925654) (lf 7822230220957683957892)) (node (lf 94902964506261946789871642) (lf 9371783753541599313964) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 119311307415701) (lf 1125988426924900364) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144050661371592886) (lf 115454224252936) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615939724) (lf 9371783742546483036184) (lf 1071941381091901466) (lf 8117414157133615939724)) (node (lf 1564861) (lf 8043699249423435006004) (lf 1564861) (lf 1564861)) (node (lf 122610245001371) (lf 141302814277654) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099197104318) (lf 7748398199865981878284) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 188431) (lf 3506545) (lf 891790796242960398) (lf 188431)) (node (lf 11879686315) (lf 9298059818845317169180) (lf 9224443987032766529578) (lf 11879686315)) (node (lf 8043708269824413548682) (lf 9371873840927309676616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 1044943976006484038) (lf 1908841) (lf 1908841))) (node (node (lf 9346855575561) (lf 981897981551394894) (lf 882786895388885012) (lf 9346855575561)) (node (lf 11363464596172608782356) (lf 8043735266125826129950) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5436465169) (lf 141296639508488) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991730552880) (lf 1044916484389896200) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 101165808427156) (lf 6715317487938654404632) (lf 130849266090006) (lf 101165808427156)) (node (lf 4094124061) (lf 9372026947921477763116) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 1157536164438687758) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243499579) (lf 1126008766681628680) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 999903581619609754) (lf 8043735262827291246616) (lf 9076743924857162055706) (lf 999903581619609754)) (node (lf 1614019) (lf 9372026952319524274228) (lf 1614019) (lf 1614019)) (node (lf 6241869853) (lf 1157532866709061658) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 9076689873965052117004) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13624270987) (lf 3473791) (lf 9076689875064563744782) (lf 13624270987)) (node (lf 61026184060971) (lf 8855419025868775440412) (lf 1071967769371164722) (lf 61026184060971)) (node (lf 121509793849541) (lf 9371900864724097204300) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117024664621220008) (lf 1157552661676752978) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10403094675) (lf 7526956208386795044880) (lf 9076689878363098628116) (lf 10403094675)) (node (lf 135252682408119) (lf 9150422822457658785832) (lf 135252682408119) (lf 135252682408119)) (node (lf 16174948497) (lf 10804936712) (lf 16174948497) (lf 16174948497)) (node (lf 16980533429) (lf 738675003700232200) (lf 16980533429) (lf 16980533429))) (node (node (lf 102814874558603) (lf 7379454317788934766616) (lf 1044946171204288534) (lf 102814874558603)) (node (lf 16980091037) (lf 9150512897748741242926) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 738678859507204116) (lf 5973385289) (lf 5973385289)) (node (lf 9372076526007534436538) (lf 639588116256112652) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3489988645) (lf 6862900449926877265948) (lf 909817289648783396) (lf 3489988645)) (node (lf 918844288368394372) (lf 7896161326730020814902) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16980353181) (lf 90168610930724) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 6051198666989325418510) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112710479126669) (lf 963877533244899358) (lf 693635708220522516) (lf 112710479126669)) (node (lf 131404458745999) (lf 7379481342685233922078) (lf 9224317900536851087428) (lf 131404458745999)) (node (lf 61029271330891) (lf 9150666037728258162766) (lf 61029271330891) (lf 61029271330891)) (node (lf 15772262573) (lf 693631310173929480) (lf 15772262573) (lf 15772262573))) (node (node (lf 117108525670547) (lf 6862963493724590800912) (lf 765696601867108374) (lf 117108525670547)) (node (lf 12416622745) (lf 9298275998224501112872) (lf 12416622745) (lf 12416622745)) (node (lf 8929206034056095482002) (lf 141304022384648) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69277286588502) (lf 945846087204503560) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 51129237069845) (lf 8043591147639215128600) (lf 7453223280784909303834) (lf 51129237069845)) (node (lf 17114325179) (lf 7379517383576880857140) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 141298250317846) (lf 1794139) (lf 1794139)) (node (lf 69827243663423) (lf 909804095509020684) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 57727112224777) (lf 8043555121041219354652) (lf 9224317882944665042980) (lf 57727112224777)) (node (lf 40136939708425) (lf 7822338323837052616762) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967038159) (lf 1157555957527330858) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 945833992576483342) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 9076536752677232869390) (lf 1597587)) (node (lf 1053944579064430763) (lf 9297978754052024352796) (lf 7748542331546732412970) (lf 1053944579064430763)) (node (lf 50033081294923) (lf 9371927876426256826426) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105565) (lf 1157552660737228868) (lf 2105565) (lf 2105565))) (node (node (lf 96217938927759) (lf 1135014320964337722) (lf 8781388850795878055956) (lf 96217938927759)) (node (lf 16174686353) (lf 8855274911780210950174) (lf 9224444004624952574026) (lf 16174686353)) (node (lf 131405532684431) (lf 9298276025712291807322) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507191861423) (lf 1044913185854963720) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47830836387863) (lf 9371864802941729341456) (lf 891806189405683734) (lf 47830836387863)) (node (lf 138001528610987) (lf 7822347323339725979692) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832803989) (lf 725164211931660302) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259286072) (lf 137447141163016) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870935) (lf 9298059816646293913624) (lf 7453367395972985421850) (lf 34636696870935)) (node (lf 2105535) (lf 7896134304032744914996) (lf 2105535) (lf 2105535)) (node (lf 138003407855771) (lf 135250735710230) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056893) (lf 9224137725765430362124) (lf 1056893) (lf 1056893)))) (node (node (node (lf 2751602697) (lf 3449251) (lf 1107963581577969678) (lf 2751602697)) (node (lf 103915460059277) (lf 8043699236229295472668) (lf 945863679390810162) (lf 103915460059277)) (node (lf 1679437) (lf 8043744296414825070664) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 1157560357452955718) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 44533509398537) (lf 981901280086278228) (lf 1071938082557018132) (lf 44533509398537)) (node (lf 103915996881045) (lf 8855419026968287068190) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583965257) (lf 81366075211784) (lf 7583965257) (lf 7583965257)) (node (lf 16175194289) (lf 84664140349448) (lf 16175194289) (lf 16175194289))) (node (node (lf 1269787) (lf 7822122132363240767512) (lf 909834881834975254) (lf 1269787)) (node (lf 8389107765) (lf 8043591159733843034158) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 1157552657113350158) (lf 135804653068487) (lf 135804653068487)) (node (lf 69277487677498) (lf 1126010965704917000) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 270367) (lf 9298122867041077215256) (lf 9224443978236673507354) (lf 270367)) (node (lf 1613893) (lf 8043618185729653817398) (lf 1613893) (lf 1613893)) (node (lf 8389369933) (lf 1157536165243994138) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 8781559983183671934988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7453250302387237781643) (lf 900827138058944536) (lf 8781559984283183562766) (lf 7453250302387237781643)) (node (lf 11142328850567662002190) (lf 9372026939125384740892) (lf 1126015363751493682) (lf 11142328850567662002190)) (node (lf 121509793849485) (lf 9372026965513663807564) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925291) (lf 1126015366369067090) (lf 1925291) (lf 1925291))) (node (node (lf 1220629) (lf 5829873768000938803216) (lf 8781559987581718446100) (lf 1220629)) (node (lf 8120639543) (lf 9371846801737359360040) (lf 8120639543) (lf 8120639543)) (node (lf 6040485971) (lf 141300532297736) (lf 6040485971) (lf 6040485971)) (node (lf 16711852213) (lf 891797393312530440) (lf 16711852213) (lf 16711852213))) (node (node (lf 120407194820747) (lf 8043555118842196099096) (lf 1044950569250865174) (lf 120407194820747)) (node (lf 4228341807) (lf 8043735274921919152174) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 1157533965818052628) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 9224011624975863758860) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 99517145063557) (lf 7822131141761518780444) (lf 7453367401470543560740) (lf 99517145063557)) (node (lf 47834058006599) (lf 9371909859828724056118) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 1157540563961659428) (lf 8523604059) (lf 8523604059)) (node (lf 3522847) (lf 7453151216593801478158) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552966797) (lf 900827139132686376) (lf 882786895388655636) (lf 112711552966797)) (node (lf 3288719377) (lf 6862999530218191224862) (lf 8560199086184591867974) (lf 3288719377)) (node (lf 61029271330831) (lf 9372081009808703979598) (lf 61029271330831) (lf 61029271330831)) (node (lf 16980222125) (lf 882782497342062600) (lf 16980222125) (lf 16980222125))) (node (node (lf 117108525703317) (lf 6862999522521609830416) (lf 909811792090447894) (lf 117108525703317)) (node (lf 16711622809) (lf 8855220876281263800364) (lf 16711622809) (lf 16711622809)) (node (lf 46734814781461) (lf 88520081457164) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672243) (lf 93461844148232) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 85837127663781805736280084) (lf 7600878297068635340824) (lf 9224110711864247484442) (lf 85837127663781805736280084)) (node (lf 12819226783) (lf 9371765743541136310324) (lf 12819226783) (lf 12819226783)) (node (lf 50033349713947) (lf 141298653020182) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 1107962482066112524) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15637815465) (lf 8043564128240474112028) (lf 909820588183666730) (lf 15637815465)) (node (lf 44535120437257) (lf 7896134307331279798330) (lf 44535120437257) (lf 44535120437257)) (node (lf 14966972575) (lf 141300398063666) (lf 14966972575) (lf 14966972575)) (node (lf 3440961) (lf 1125977980355657742) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 7305676343195658960910) (lf 13221601413)) (node (lf 1417261) (lf 8043618171436002656284) (lf 9224281857446180896810) (lf 1417261)) (node (lf 120410416455883) (lf 9298276008120105762874) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777825) (lf 1157562556342026308) (lf 1777825) (lf 1777825))) (node (node (lf 113810124955787) (lf 963880284506996808) (lf 7231889370199221420052) (lf 113810124955787)) (node (lf 3892740147) (lf 7600959365160463040542) (lf 9224480053213180903534) (lf 3892740147)) (node (lf 8781587041621250719886) (lf 9372063014101892137072) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1144046262788374702) (lf 81365337014280) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5838725143) (lf 9298113855443775946768) (lf 1071950177184858134) (lf 5838725143)) (node (lf 1126004373065261226) (lf 7896161321232462676012) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 65427317907539) (lf 765690010635943950) (lf 65427317907539) (lf 65427317907539)) (node (lf 16712016089) (lf 1044942872669356040) (lf 16712016089) (lf 16712016089))) (node (node (lf 52231030431771) (lf 8043699234030272217112) (lf 7748524308352129875994) (lf 52231030431771)) (node (lf 2105533) (lf 8043735278220454035508) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675162) (lf 141304022384662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105597) (lf 1125976880844259340) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40134926082057) (lf 3416479) (lf 7748515294555805351950) (lf 40134926082057)) (node (lf 11879686309) (lf 9371873816738053865500) (lf 1126007667169984562) (lf 11879686309)) (node (lf 44535388872717) (lf 9371927884122838220872) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 1157552661139882058) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849055752) (lf 1144034165206794330) (lf 7453367392674450538516) (lf 82209907429036952849055752)) (node (lf 846777897163456660) (lf 9372026940224896368670) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448521) (lf 10804707336) (lf 14027448521) (lf 14027448521)) (node (lf 2056435) (lf 107756703105032) (lf 2056435) (lf 2056435))) (node (node (lf 50031738740763) (lf 9371648634557661675544) (lf 1126007667169984534) (lf 50031738740763)) (node (lf 12685107381) (lf 9371783754641110941742) (lf 12685107381) (lf 12685107381)) (node (lf 1108004270019068102) (lf 1107974028549603342) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204578791643) (lf 1126015363751493640) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1319071) (lf 9372026936926361485336) (lf 7305676355290286866468) (lf 1319071)) (node (lf 5100863557) (lf 9298059833138968330294) (lf 5100863557) (lf 5100863557)) (node (lf 14832853197) (lf 1071945232335880218) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 8781596011980690964492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 42334217707533) (lf 900827138327379996) (lf 8781596013080202592270) (lf 42334217707533)) (node (lf 16040468655) (lf 7379454321087469649950) (lf 8560181070686570725444) (lf 16040468655)) (node (lf 14832738501) (lf 8043744299713359953998) (lf 14832738501) (lf 14832738501)) (node (lf 16846250187) (lf 1157562558757945448) (lf 16846250187) (lf 16846250187))) (node (node (lf 46732801187861) (lf 9371648630159615164432) (lf 8781596016378737475604) (lf 46732801187861)) (node (lf 3825541145) (lf 9150512894450206359592) (lf 3825541145) (lf 3825541145)) (node (lf 133605361361107) (lf 141301337702408) (lf 133605361361107) (lf 133605361361107)) (node (lf 136355683926196) (lf 1071941381091704840) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 8043492070650799079562) (lf 7895990173451506008088) (lf 1108013059601661974) (lf 8043492070650799079562)) (node (lf 4228309023) (lf 9371909855430677545006) (lf 4228309023) (lf 4228309023)) (node (lf 16711885015) (lf 1157552657516003348) (lf 16711885015) (lf 16711885015)) (node (lf 16980599005) (lf 7453151215494289850380) (lf 16980599005) (lf 16980599005))) (node (node (lf 98967322140804) (lf 9150296715071022415900) (lf 7748524313849688014884) (lf 98967322140804)) (node (lf 118211393167559) (lf 9372062982216054931510) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 1157532867782803498) (lf 6376054815) (lf 6376054815)) (node (lf 3522861) (lf 9224038647673139658766) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7527046286980976582794) (lf 918841537910636588) (lf 1044916484389912596) (lf 7527046286980976582794)) (node (lf 3288670225) (lf 8043591150937750011934) (lf 8781596043866528170054) (lf 3288670225)) (node (lf 114912858300615) (lf 9298140914424935563348) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554170245292) (lf 1071933684510195720) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 99516339626117) (lf 9371765723749927010320) (lf 1107970178647539734) (lf 99516339626117)) (node (lf 67624059232283) (lf 7896017206044386557996) (lf 67624059232283) (lf 67624059232283)) (node (lf 12544200349672429617172) (lf 1157518572118163468) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 136905775308983) (lf 945849385739436040) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386186389) (lf 9150404799263056248856) (lf 7453250302382673575962) (lf 103914386186389)) (node (lf 516153) (lf 9297996781644673400884) (lf 516153) (lf 516153)) (node (lf 104576584816600607743361050) (lf 141300398063638) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140204578889919) (lf 693631311784656908) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1044936280432255140) (lf 7379508363183486566428) (lf 7305793452179133595690) (lf 1044936280432255140)) (node (lf 128106595147973) (lf 9298086856935755857978) (lf 128106595147973) (lf 128106595147973)) (node (lf 761945) (lf 115459526115378) (lf 761945) (lf 761945)) (node (lf 3547567) (lf 7305604285601620901902) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 882795696851353733) (lf 3408241) (lf 8781415869095107444750) (lf 882795696851353733)) (node (lf 11068316686594672508964) (lf 9371783744745506291740) (lf 8781695107665167712298) (lf 11068316686594672508964)) (node (lf 120410282221707) (lf 9371864833728054919240) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990891) (lf 1157536168196784198) (lf 1990891) (lf 1990891))) (node (node (lf 927828394321764490) (lf 954875284275494988) (lf 8560054943508725055508) (lf 927828394321764490)) (node (lf 33538661834789) (lf 8043699237328807100446) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 88521021857818) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 882786895388639240) (lf 1974385) (lf 1974385))) (node (node (lf 13745439023113) (lf 9372080975723843518480) (lf 108856349179926) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 9298122878036193493036) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65426781003799) (lf 1157532865903755278) (lf 65426781003799) (lf 65426781003799)) (node (lf 2056315) (lf 909835981346619400) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 7896134288639582126104) (lf 9224263834251578359834) (lf 105014032031887)) (node (lf 1450145) (lf 9298122882434240004148) (lf 1450145) (lf 1450145)) (node (lf 1810525) (lf 1157518573057687578) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 7453376395475658784780) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11476770955) (lf 3539325) (lf 9224254820455253835790) (lf 11476770955)) (node (lf 11611185293) (lf 9371900838335818137628) (lf 1071965570347876402) (lf 11611185293)) (node (lf 12249052440094493409292) (lf 9372081006510169096264) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136355549880520) (lf 1107996567665557578) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 936836693155233932) (lf 5756068777307456864272) (lf 7453376399873705295892) (lf 936836693155233932)) (node (lf 11437260579666835947542) (lf 7379535391378320605224) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 16174948557) (lf 141298250317832) (lf 16174948557) (lf 16174948557)) (node (lf 16846315731) (lf 127550328324104) (lf 16846315731) (lf 16846315731))) (node (node (lf 87421711769747) (lf 7600770210677578252312) (lf 1071965570347876374) (lf 87421711769747)) (node (lf 12685058221) (lf 9371864819434403758126) (lf 12685058221) (lf 12685058221)) (node (lf 5973401685) (lf 1157562552718147598) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034555501134042) (lf 1126030756914511880) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 9076563786369625047076) (lf 1351717)) (node (lf 112713432342661) (lf 7896134305132256542774) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980353237) (lf 1125988427864424474) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 9076870017950147264524) (lf 3375389) (lf 3375389)))) (node (node (node (lf 112710479093899) (lf 981891931620196380) (lf 9076842997451894620174) (lf 112710479093899)) (node (lf 105015105904783) (lf 8043555122140730982430) (lf 7748542345840383574084) (lf 105015105904783)) (node (lf 8117504253868195217548) (lf 9371909873022863589454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161549) (lf 1157562559697469558) (lf 16175161549) (lf 16175161549))) (node (node (lf 86321931657363) (lf 7526983229984559317008) (lf 9224416953340374351892) (lf 86321931657363)) (node (lf 12416639145) (lf 9298140890235679752232) (lf 12416639145) (lf 12416639145)) (node (lf 8929206034056162730178) (lf 141303216979976) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511255) (lf 90163309215752) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8043618172539877081226) (lf 7379508360984463310872) (lf 6272631660065350516762) (lf 8043618172539877081226)) (node (lf 8523341855) (lf 9298239972726016966702) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 1157562553120800788) (lf 14564368537) (lf 14564368537)) (node (lf 2072765) (lf 765688905285681164) (lf 2072765) (lf 2072765))) (node (node (lf 1425576) (lf 7379454319987958022172) (lf 7748542328248197529636) (lf 1425576)) (node (lf 117661570228418) (lf 8855337977568157040698) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967070935) (lf 1157536166317735978) (lf 14967070935) (lf 14967070935)) (node (lf 3391797) (lf 78068681195534) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2080514063) (lf 900827139937992756) (lf 6051225691885624573972) (lf 2080514063)) (node (lf 11879702697) (lf 7822239229252087496734) (lf 9224416980828165046342) (lf 11879702697)) (node (lf 131405666967695) (lf 9372081013107238862932) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 693632409685573640) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6641530511650192507012) (lf 8855274904083629555728) (lf 882795691481792534) (lf 6641530511650192507012)) (node (lf 32439015923739) (lf 9371765739143089799212) (lf 32439015923739) (lf 32439015923739)) (node (lf 14295916741) (lf 945844441829752844) (lf 14295916741) (lf 14295916741)) (node (lf 140204310192311) (lf 1125993373518610440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 103914386137229) (lf 7527109335172172431384) (lf 9224137733462011756570) (lf 103914386137229)) (node (lf 466993) (lf 9298059832039456702516) (lf 466993) (lf 466993)) (node (lf 121510733373595) (lf 141300800765974) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388959) (lf 7453223273088327909388) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3892674603) (lf 8043591149838238384156) (lf 9076680883258471776298) (lf 3892674603)) (node (lf 128107668906181) (lf 9298113878533520130106) (lf 128107668906181) (lf 128107668906181)) (node (lf 106390194915959185433296928) (lf 137449758998578) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359055) (lf 9076491716680959082510) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 1597573) (lf 3359063) (lf 7305649321597894688782) (lf 1597573)) (node (lf 129205167038635) (lf 7527091322972686172188) (lf 8781541985277836836906) (lf 129205167038635)) (node (lf 1044953874766045382) (lf 8855419042361449857082) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1826977) (lf 1157533969039278148) (lf 1826977) (lf 1826977))) (node (node (lf 43433863667727) (lf 1144021519950659638) (lf 9224065672569438814228) (lf 43433863667727)) (node (lf 16174686381) (lf 7527109338470707314718) (lf 9224317903835385970762) (lf 16174686381)) (node (lf 131405532717199) (lf 9372081014206750490710) (lf 131405532717199) (lf 131405532717199)) (node (lf 69276682272814) (lf 891790796242665480) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 7822230220957885309060) (lf 7896107262643771342864) (lf 1125990074983677974) (lf 7822230220957885309060)) (node (lf 103916399583387) (lf 7822320301741961707564) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368533) (lf 725160913396727822) (lf 14564368533) (lf 14564368533)) (node (lf 1144050111280234678) (lf 127550328553480) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8117414157133615890572) (lf 7822320290746845429784) (lf 1107970178647736346) (lf 8117414157133615890572)) (node (lf 1564857) (lf 9298077846437966217268) (lf 1564857) (lf 1564857)) (node (lf 138003676356763) (lf 130852689133590) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881518900173848766) (lf 8560054939110678544396) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 581647) (lf 3539313) (lf 909805195020877838) (lf 581647)) (node (lf 103915460059301) (lf 9371846795140289593372) (lf 9224480015829785559082) (lf 103915460059301)) (node (lf 8634004080183119200394) (lf 7896161336625625464904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 1157552660871446598) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854089) (lf 1135020368882270286) (lf 891794094777843732) (lf 26939175854089)) (node (lf 11363464596172608667668) (lf 9298113863140357341214) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436448841) (lf 78067540279304) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161131920359472) (lf 1071938082556772360) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 972878685320454292) (lf 6862891440528599253016) (lf 135247849472022) (lf 972878685320454292)) (node (lf 8389107771) (lf 9372062976718496792620) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 945844441963970574) (lf 135804250415303) (lf 135804250415303)) (node (lf 69277555056730) (lf 945866977925742600) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 8191210140627843104910) (lf 9298113859841822457880) (lf 9224317877447106904090) (lf 8191210140627843104910)) (node (lf 1630403) (lf 9372080995515052818484) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 891801247240732698) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 9224263826554996965388) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11476885643) (lf 3539327) (lf 9224263827654508593166) (lf 11476885643)) (node (lf 61027123585067) (lf 9150566931048665137180) (lf 1107996566926999602) (lf 61027123585067)) (node (lf 13758980293) (lf 9298122895628379537484) (lf 13758980293) (lf 13758980293)) (node (lf 1958123) (lf 1157555960211685458) (lf 1958123) (lf 1958123))) (node (node (lf 14161191059) (lf 7600743184681767469072) (lf 9224263830953043476500) (lf 14161191059)) (node (lf 1515577) (lf 9297996775047603634216) (lf 1515577) (lf 1515577)) (node (lf 1728595) (lf 107762944606216) (lf 1728595) (lf 1728595)) (node (lf 16309199029) (lf 765696601867108360) (lf 16309199029) (lf 16309199029))) (node (node (lf 120409073885339) (lf 9371702677753190219800) (lf 1071967769371164694) (lf 120409073885339)) (node (lf 9298010295745849426076) (lf 9298086850338686091310) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901717) (lf 765700457271476244) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 7305550241306580729868) (lf 2072701) (lf 2072701))) (node (node (lf 3490021413) (lf 7379409283991684235292) (lf 945846087204618276) (lf 3490021413)) (node (lf 954873085387358340) (lf 9298113876334496874550) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1826911) (lf 891802896977936420) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 6272559595874242691086) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112711552868493) (lf 981891931754414110) (lf 738671705165316116) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 8043564129339985739806) (lf 9076870048736472842308) (lf 8781505959783715651726)) (node (lf 52232104534031) (lf 9298239990318203011150) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980517069) (lf 738667307118723080) (lf 16980517069) (lf 16980517069))) (node (node (lf 117110136283283) (lf 9297933711458680799248) (lf 84665750994966) (lf 117110136283283)) (node (lf 16711622837) (lf 9372062974519473537064) (lf 16711622837) (lf 16711622837)) (node (lf 1744981) (lf 725157614727577612) (lf 1744981) (lf 1744981)) (node (lf 69277286588470) (lf 1044925280483049480) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 33537051025421) (lf 9297969744653746339864) (lf 7748371185964799000602) (lf 33537051025421)) (node (lf 12819292335) (lf 7600878312461798129716) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978123) (lf 93461307203606) (lf 67626206978123) (lf 67626206978123)) (node (lf 69826975227999) (lf 945832893064855564) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 11879653541) (lf 9297933718055750565916) (lf 9224443983734231646244) (lf 11879653541)) (node (lf 57729796874311) (lf 8043699252721969889338) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587351) (lf 1157560355573907498) (lf 17114587351) (lf 17114587351)) (node (lf 3391803) (lf 1044913185855029262) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 106662426919044) (lf 3408225) (lf 9224110705267177717774) (lf 106662426919044)) (node (lf 1053937981860438154) (lf 9371765730346996776988) (lf 8560199070791429079082) (lf 1053937981860438154)) (node (lf 5235114059) (lf 9150666026733141884986) (lf 5235114059) (lf 5235114059)) (node (lf 1810593) (lf 1157555959272161348) (lf 1810593) (lf 1810593))) (node (node (lf 113810124972175) (lf 918844288233209928) (lf 9076536755975767752724) (lf 113810124972175)) (node (lf 32439284441139) (lf 9150422816960100646942) (lf 9224416987425234813010) (lf 32439284441139)) (node (lf 131406606491791) (lf 9372063002007264231514) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773485263) (lf 1071934784021839880) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 7822347307946563190800) (lf 909820588183601174) (lf 3691192343)) (node (lf 138001528610971) (lf 8043708252224643252268) (lf 138001528610971) (lf 138001528610971)) (node (lf 14295802005) (lf 1157509776159227918) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070709319761976) (lf 891820483057057800) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52228882915351) (lf 9371846792941266337816) (lf 7748515301152875118618) (lf 52228882915351)) (node (lf 1548473) (lf 9298086853637220974644) (lf 1548473) (lf 1548473)) (node (lf 138003407790235) (lf 135248588226582) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056889) (lf 891789696731332620) (lf 1056889) (lf 1056889)))) (node (node (node (lf 4899151881) (lf 3539321) (lf 1125977980355887118) (lf 4899151881)) (node (lf 12684992683) (lf 9298077833243826683932) (lf 1044942872669356082) (lf 12684992683)) (node (lf 44535388921925) (lf 9298122893429356281928) (lf 44535388921925) (lf 44535388921925)) (node (lf 61579698176040) (lf 1157562556476244038) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 82208726765350394861289480) (lf 1135024766928781398) (lf 1107966880112853012) (lf 82208726765350394861289480)) (node (lf 12685058213) (lf 9150566932148176764958) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 88520618311688) (lf 5436416017) (lf 5436416017)) (node (lf 16175145169) (lf 90162369576968) (lf 16175145169) (lf 16175145169))) (node (node (lf 32437673631771) (lf 7895909108658213191704) (lf 945863679390810134) (lf 32437673631771)) (node (lf 4094009373) (lf 9297969756748374245422) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061571270) (lf 1071945231530573838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140467) (lf 1044950569250865160) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 270365) (lf 9371909843336049639448) (lf 9224480007033692536858) (lf 270365)) (node (lf 46734412161093) (lf 9297996782744185028662) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 945844442769276954) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 9076707888363561631756) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1155085) (lf 963877532842246168) (lf 9076707889463073259534) (lf 1155085)) (node (lf 11879702699) (lf 9372062967922403770396) (lf 1071984262045827122) (lf 11879702699)) (node (lf 13758980237) (lf 9372062994310682837068) (lf 13758980237) (lf 13758980237)) (node (lf 16846282987) (lf 1157562557281550418) (lf 16846282987) (lf 16846282987))) (node (node (lf 29139004497941) (lf 6862891436130552741904) (lf 9076707892761608142868) (lf 29139004497941)) (node (lf 3825639465) (lf 9371864816135868874792) (lf 3825639465) (lf 3825639465)) (node (lf 6040502355) (lf 111061479538696) (lf 6040502355) (lf 6040502355)) (node (lf 16980287669) (lf 909811792090447880) (lf 16980287669) (lf 16980287669))) (node (node (lf 120409073901723) (lf 9297933715856727310360) (lf 1071972167417741334) (lf 120409073901723)) (node (lf 4228341791) (lf 9298113871936450363438) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 909815645347594260) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227422780) (lf 666609712141336588) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 99517413499013) (lf 7895918118056491204636) (lf 8781532974780047196196) (lf 99517413499013)) (node (lf 5839069255) (lf 9298140897932261146678) (lf 5839069255) (lf 5839069255)) (node (lf 6376087583) (lf 1157555957124677668) (lf 6376087583) (lf 6376087583)) (node (lf 3391789) (lf 7748299121773691174926) (lf 3391789) (lf 3391789)))) (node (node (node (lf 6346382602072256233604) (lf 918841537642201128) (lf 891794094777614356) (lf 6346382602072256233604)) (node (lf 7583703087) (lf 7379508364282998194206) (lf 9076707920249398837318) (lf 7583703087)) (node (lf 100949364644900102929465414) (lf 8043744303011894837332) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554573144268) (lf 891789696731021320) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 99516071190661) (lf 8043591143241168617488) (lf 945840589646282774) (lf 99516071190661)) (node (lf 1531963) (lf 9371729710346070769708) (lf 1531963) (lf 1531963)) (node (lf 12544200349672429731908) (lf 725164211797442572) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905775538359) (lf 882798990016725000) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 85837127663781805736280076) (lf 7822239225953552613400) (lf 765696602404110362) (lf 85837127663781805736280076)) (node (lf 17114325167) (lf 7527109350565335220276) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694811) (lf 10804936726) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 1125976880844029964) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15637881001) (lf 9371729701549977747484) (lf 945849385739501610) (lf 15637881001)) (node (lf 57729259970569) (lf 8043708259921224646714) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587295) (lf 108862456250418) (lf 17114587295) (lf 17114587295)) (node (lf 3473729) (lf 6051225688587089690638) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11074183301) (lf 3514795) (lf 7453250295785603809294) (lf 11074183301)) (node (lf 24741897609229) (lf 8855274910680699322396) (lf 8781596028473365381162) (lf 24741897609229)) (node (lf 129206509478091) (lf 9372062984415078187066) (lf 129206509478091) (lf 129206509478091)) (node (lf 2105553) (lf 909835981346619425) (lf 2105553) (lf 2105553))) (node (node (lf 113811198697611) (lf 1080973874818842696) (lf 7305676346494193844244) (lf 113811198697611)) (node (lf 3892756531) (lf 7896107270340352737310) (lf 3892756531) (lf 3892756531)) (node (lf 8781650092566125297806) (lf 9372081028500401651824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913600174) (lf 693635708220506120) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 47832447049751) (lf 9371900831738748370960) (lf 1107978974740693014) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 8043735273822407524396) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 52232641470487) (lf 1157518572252381198) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712016057) (lf 1071964470836232200) (lf 16712016057) (lf 16712016057))) (node (node (lf 86441664369572614550798358) (lf 9298077831044803428376) (lf 8560181047596826542106) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 9298113875234985246772) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029609626) (lf 738678859909857306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105593) (lf 7305793435686459179020) (lf 2105593) (lf 2105593)))) (node (node (node (lf 324281165013975049) (lf 3441021) (lf 8560172033800502018062) (lf 324281165013975049)) (node (lf 11879686285) (lf 7896161312436369653788) (lf 909835981346619442) (lf 11879686285)) (node (lf 12249052440094493458500) (lf 9298239987019668127816) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136905372803241) (lf 1157555959674814538) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 97316511015053) (lf 1144046259834699888) (lf 7748515297854340235284) (lf 97316511015053)) (node (lf 1499191) (lf 9372062969021915398174) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 88521021014024) (lf 16174948559) (lf 16174948559)) (node (lf 1990867) (lf 108856348950536) (lf 1990867) (lf 1990867))) (node (node (lf 49480036745243) (lf 6641539518842936737816) (lf 909835981346619414) (lf 49480036745243)) (node (lf 12685107373) (lf 7600959373956556062766) (lf 12685107373) (lf 12685107373)) (node (lf 1108007568621101254) (lf 1107963582316724238) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578660539) (lf 1108013059601661960) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319069) (lf 9372062965723380514840) (lf 7453250307880231714852) (lf 1319069)) (node (lf 5637734469) (lf 9371846809433940754486) (lf 5637734469) (lf 5637734469)) (node (lf 16980353243) (lf 1157555956453589018) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 9076743917160580661260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42334217805837) (lf 927848736091652124) (lf 9076743918260092289038) (lf 42334217805837)) (node (lf 12819226795) (lf 8043537107742221467678) (lf 8781541999571487998020) (lf 12819226795)) (node (lf 121509793800333) (lf 8855401038958056620110) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 1157560360137310318) (lf 16846250155) (lf 16846250155))) (node (node (lf 46181367611413) (lf 6346391609265000529936) (lf 9076743921558627172372) (lf 46181367611413)) (node (lf 8120639529) (lf 9298086847040151207976) (lf 8120639529) (lf 8120639529)) (node (lf 120410819158163) (lf 127554154201096) (lf 120410819158163) (lf 120410819158163)) (node (lf 138554707181748) (lf 1107970178647539720) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 8043618172539944263826) (lf 8043564126041450856472) (lf 1108016358136594454) (lf 8043618172539944263826)) (node (lf 8523341879) (lf 9298140893534214635566) (lf 8523341879) (lf 8523341879)) (node (lf 14564384921) (lf 1157555956050935828) (lf 14564384921) (lf 14564384921)) (node (lf 16980598973) (lf 8559955859918876213260) (lf 16980598973) (lf 16980598973))) (node (node (lf 98967590576260) (lf 9297870667660967264284) (lf 8781541981979301953572) (lf 98967590576260)) (node (lf 963883583378350274) (lf 9372080996614564446262) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604047) (lf 891806195512819754) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 693632409685639182) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7527046286980775231620) (lf 954870334929666092) (lf 1071938082556788756) (lf 7527046286980775231620)) (node (lf 7583703081) (lf 6863008537417445982238) (lf 9076743949046417866822) (lf 7583703081)) (node (lf 114912858300559) (lf 9371927890719907987540) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554572898476) (lf 1107962482066030600) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 117108525670533) (lf 7527109330774125920272) (lf 1125984577425457174) (lf 117108525670533)) (node (lf 67624193450035) (lf 8043591158634331406380) (lf 67624193450035) (lf 67624193450035)) (node (lf 119311307530437) (lf 882794047046451212) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310421719) (lf 1044928579017981960) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 121506572230805) (lf 9297978751853001097240) (lf 7748398207562563272730) (lf 121506572230805)) (node (lf 516145) (lf 7822320306140008218676) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 108862456250390) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578824415) (lf 7305604284502109274124) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1400875) (lf 7527082315773431414812) (lf 7453367404769078444074) (lf 1400875)) (node (lf 128107132035271) (lf 9371873833230728282170) (lf 128107132035271) (lf 128107132035271)) (node (lf 761937) (lf 141301337702450) (lf 761937) (lf 761937)) (node (lf 3391821) (lf 7453178238191565750286) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 122889) (lf 3441009) (lf 9076563774274997141518) (lf 122889)) (node (lf 11068316686594672508940) (lf 7822320292945868685340) (lf 9076843012845057409066) (lf 11068316686594672508940)) (node (lf 129206375243915) (lf 8855365006862502707272) (lf 129206375243915) (lf 129206375243915)) (node (lf 1925315) (lf 945864778902454305) (lf 1925315) (lf 1925315))) (node (node (lf 927837190414786698) (lf 963882483530252364) (lf 8781415872393642328084) (lf 927837190414786698)) (node (lf 29140480991253) (lf 7896134291938117009438) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 141302814277665) (lf 5436465229) (lf 5436465229)) (node (lf 62129856913489) (lf 891794094777597960) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84628054252200188107210772) (lf 5829873772398985314328) (lf 111055640870934) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 9371909854331165917228) (lf 1548349) (lf 1548349)) (node (lf 65427317907479) (lf 891801246435426318) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979483) (lf 945864778902454280) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 9298086838244058185752) (lf 8781559990880253329434) (lf 122606218076303)) (node (lf 2105521) (lf 9371909858729212428340) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 88521021210650) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 7748524300655548481548) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624254603) (lf 3359103) (lf 7453376396575170412558) (lf 13624254603)) (node (lf 12684992653) (lf 8043744272225569259548) (lf 1107994367903711282) (lf 12684992653)) (node (lf 114912724082885) (lf 8043708269816829296716) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355549880488) (lf 1157560357721391178) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 7674638256168252850316) (lf 6346364587667236257808) (lf 7748524305053594992660) (lf 7674638256168252850316)) (node (lf 11437512784544570728470) (lf 7600896320263237877800) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14027432081) (lf 93461307203592) (lf 14027432081) (lf 14027432081)) (node (lf 16980582643) (lf 130849265860616) (lf 16980582643) (lf 16980582643))) (node (node (lf 120407194837147) (lf 7822131139562495524888) (lf 1107994367903711254) (lf 120407194837147)) (node (lf 12685058205) (lf 7896134300734210031662) (lf 12685058205) (lf 12685058205)) (node (lf 5973401673) (lf 88520618328084) (lf 5973401673) (lf 5973401673)) (node (lf 9372081034555501134010) (lf 1126035154961088520) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 29140078370853) (lf 6420178592157042720796) (lf 9224137738959569895460) (lf 29140078370853)) (node (lf 117111478853765) (lf 8043708257722201391158) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832803997) (lf 1157562553523453978) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 9224443970540092112908) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112711552835723) (lf 1135014318951071772) (lf 9076870019049658892302) (lf 112711552835723)) (node (lf 12819226767) (lf 9297933719155262193694) (lf 8781560013969997512772) (lf 12819226767)) (node (lf 1695823) (lf 8855419053356566134862) (lf 1695823) (lf 1695823)) (node (lf 16175161517) (lf 639588113840177160) (lf 16175161517) (lf 16175161517))) (node (node (lf 99516071190675) (lf 7895918111459421437968) (lf 9224443974938138624020) (lf 99516071190675)) (node (lf 12416639129) (lf 9371927866530652176424) (lf 12416639129) (lf 12416639129)) (node (lf 8043744303020015894674) (lf 135250735710216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827109511223) (lf 882795691481792520) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1286173) (lf 7527082313574408159256) (lf 738675004639838234) (lf 1286173)) (node (lf 12819325111) (lf 9372026949020989390894) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 88521021014038) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 76969169567756) (lf 2089087) (lf 2089087))) (node (node (lf 1491112) (lf 8043537106642709839900) (lf 8781559996377811468324) (lf 1491112)) (node (lf 1646665) (lf 9150485882748046737466) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 945849391041364010) (lf 14967070927) (lf 14967070927)) (node (lf 3424565) (lf 882783596853772302) (lf 3424565) (lf 3424565)))) (node (node (node (lf 3154255887) (lf 918841538447507508) (lf 6272586620770541846548) (lf 3154255887)) (node (lf 11879702673) (lf 7896026205547059920926) (lf 9076870049835984470086) (lf 11879702673)) (node (lf 122609439695047) (lf 9298140915524447191126) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 738668406630367240) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7822122132367603810436) (lf 9297996761853464100880) (lf 891802890870751254) (lf 7822122132367603810436)) (node (lf 67623924949035) (lf 7527109346167288709164) (lf 67623924949035) (lf 67623924949035)) (node (lf 117112149942421) (lf 1157540562351046668) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050661371822294) (lf 107756703334408) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 121508719730837) (lf 7822257240352062128152) (lf 882790193923768346) (lf 121508719730837)) (node (lf 1056825) (lf 9371846808334429126708) (lf 1056825) (lf 1056825)) (node (lf 138003542139035) (lf 115459526115350) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445881521099734106334) (lf 765688905822715916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3892690987) (lf 9297969746852769595420) (lf 9224254835848416624682) (lf 3892690987)) (node (lf 8560262142083443769540) (lf 9371900854828492554298) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1827037) (lf 141304022384690) (lf 1827037) (lf 1827037)) (node (lf 3457359) (lf 9224065669270903930894) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 1204363) (lf 3359067) (lf 7453223274187839537166) (lf 1204363)) (node (lf 129205167055019) (lf 7822239228152575868956) (lf 9076689890457726533674) (lf 129205167055019)) (node (lf 1044953874766045380) (lf 9150566947541339553850) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1810649) (lf 1157536168062566468) (lf 1810649) (lf 1810649))) (node (node (lf 351306061715734543) (lf 900827140340645946) (lf 7305649324896429572116) (lf 351306061715734543)) (node (lf 11879653521) (lf 7822257243650597011486) (lf 8781695125257353756746) (lf 11879653521)) (node (lf 131406606491847) (lf 9298239996915272777818) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203907735759) (lf 909805195020582920) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080579607) (lf 8043681215233716191248) (lf 93461844148246) (lf 2080579607)) (node (lf 138001394393243) (lf 9298059827641410191404) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832804037) (lf 88520215674894) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 130849266089992) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 7896107267041817853976) (lf 1125984577425653786) (lf 1302559)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 138003407855819) (lf 141303216979990) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105473) (lf 8781415867995595816972) (lf 2105473) (lf 2105473)))) (node (node (node (lf 581655) (lf 3408249) (lf 945833992576712718) (lf 581655)) (node (lf 95119232770189) (lf 7822338307344378200092) (lf 891820483057057842) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 9298113886230101524552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 1157555959406379078) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 1144027568137027662) (lf 909808493555761172) (lf 26939175837705)) (node (lf 101716973625493) (lf 8043744273325080887326) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965261) (lf 88520215609352) (lf 7583965261) (lf 7583965261)) (node (lf 16175194345) (lf 1107966880112607240) (lf 16175194345) (lf 16175194345))) (node (node (lf 118759605141657) (lf 7379400274593406222360) (lf 137447141163030) (lf 118759605141657)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 122609976631495) (lf 1157540562485264398) (lf 122609976631495) (lf 122609976631495)) (node (lf 69277555056698) (lf 1071967769371164680) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 999903581619609742) (lf 9371900836136794882072) (lf 9224416956638909235226) (lf 999903581619609742)) (node (lf 1663171) (lf 7379535399074901999670) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 1157533966220705818) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 7748542315054057996300) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624369291) (lf 900827137522073616) (lf 7748542316153569624078) (lf 13624369291)) (node (lf 61026049810447) (lf 9298140883638609985564) (lf 1126010965704917042) (lf 61026049810447)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056427) (lf 1157560358258262098) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 7822104113566684741648) (lf 7748542319452104507412) (lf 14161240211)) (node (lf 3825655861) (lf 9371783751342576058408) (lf 3825655861) (lf 3825655861)) (node (lf 50033618231379) (lf 141300398063624) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980582613) (lf 84665750994952) (lf 16980582613) (lf 16980582613))) (node (node (lf 102815008776339) (lf 7527046284777389129752) (lf 1107996566926999574) (lf 102815008776339)) (node (lf 1564735) (lf 9371873826633658515502) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 141297176690708) (lf 5973385241) (lf 5973385241)) (node (lf 1711438235534573660) (lf 7453124193896525578252) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 99517413531813) (lf 7526983236581629083676) (lf 1071946878650040356) (lf 99517413531813)) (node (lf 954875284410613892) (lf 9371900852629469298742) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6376087639) (lf 1157533966891794468) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 666610813532012558) (lf 3359007) (lf 3359007)))) (node (node (node (lf 95118293049477) (lf 1135014319085289502) (lf 765693303332192276) (lf 95118293049477)) (node (lf 1450033) (lf 9297942726354516951070) (lf 9224444001326417690692) (lf 1450033)) (node (lf 61028197556239) (lf 9372026966613175435342) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980517037) (lf 765688905285599240) (lf 16980517037) (lf 16980517037))) (node (node (lf 86321931657349) (lf 9371720687753653223440) (lf 882790193923571734) (lf 86321931657349)) (node (lf 12416524441) (lf 9372080988917983051816) (lf 12416524441) (lf 12416524441)) (node (lf 48933972369477) (lf 725160913262510092) (lf 48933972369477) (lf 48933972369477)) (node (lf 65978684325942) (lf 1071946878649925640) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 51129237069837) (lf 9371756720948718764056) (lf 8781388854094412939290) (lf 51129237069837)) (node (lf 12819292319) (lf 7896026217641687826484) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195859) (lf 93469293232150) (lf 67626341195859) (lf 67626341195859)) (node (lf 69826975227967) (lf 1044912086343401484) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12416524453) (lf 9371720694350722990108) (lf 882798990016790570) (lf 12416524453)) (node (lf 57729259986953) (lf 9298077849736501100602) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 1125993376136511530) (lf 14967038111) (lf 14967038111)) (node (lf 3375425) (lf 1071934784021905422) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 10000375941) (lf 3440993) (lf 765690005334343694) (lf 10000375941)) (node (lf 1053944578930204810) (lf 7527109337371195686940) (lf 8781559999676346351658) (lf 1053944578930204810)) (node (lf 6040420427) (lf 9298239979323086733370) (lf 6040420427) (lf 6040420427)) (node (lf 1777873) (lf 1157560357318737988) (lf 1777873) (lf 1777873))) (node (node (lf 113811198713999) (lf 927851487487967304) (lf 9224110708565712601108) (lf 113811198713999)) (node (lf 31889461510195) (lf 9297996769550045495326) (lf 9076870056433054236754) (lf 31889461510195)) (node (lf 8781650092566125297862) (lf 9372081016405773746266) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 1107963581577674760) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 47832447000599) (lf 8043708236831480463376) (lf 945849385739436054) (lf 47832447000599)) (node (lf 138001260044443) (lf 8855364991469339918380) (lf 138001260044443) (lf 138001260044443)) (node (lf 8117540287063797563540) (lf 738678859104550926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130793) (lf 909834881834975240) (lf 16712130793) (lf 16712130793))) (node (node (lf 34636696870927) (lf 7822338305145354944536) (lf 9224254827052323602458) (lf 34636696870927)) (node (lf 1548465) (lf 9371873829932193398836) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675210) (lf 141303753916438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056881) (lf 909804095509250060) (lf 1056881) (lf 1056881)))) (node (node (node (lf 22541666230281) (lf 3375485) (lf 7305793436785970806798) (lf 22541666230281)) (node (lf 11611234445) (lf 9371864809538799108124) (lf 1071964470836232242) (lf 11611234445)) (node (lf 51132458688581) (lf 9371909869724328706120) (lf 51132458688581) (lf 51132458688581)) (node (lf 65977744687144) (lf 945866983227408458) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 82209907429036952849072140) (lf 1144031966183538774) (lf 1125981278890770452) (lf 82209907429036952849072140)) (node (lf 12685058197) (lf 9298140884738121613342) (lf 12685058197) (lf 12685058197)) (node (lf 7583965201) (lf 81372517662728) (lf 7583965201) (lf 7583965201)) (node (lf 9445818464106941382832) (lf 93461307113480) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 50029859676187) (lf 8043483061248158040088) (lf 1071964470836232214) (lf 50029859676187)) (node (lf 8389107757) (lf 7822257252446690033710) (lf 8389107757) (lf 8389107757)) (node (lf 999917878962176198) (lf 1157555955648282638) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204713140443) (lf 1071972167417741320) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 270361) (lf 9298140881439586730008) (lf 765702099962249252) (lf 270361)) (node (lf 46184589230149) (lf 9371783759039157452854) (lf 46184589230149) (lf 46184589230149)) (node (lf 8389369885) (lf 1157540563290570778) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 9224281840953506480140) (lf 3522833) (lf 3522833)))) (node (node (node (lf 24740957921293) (lf 878288799225069596) (lf 9224281842053018107918) (lf 24740957921293)) (node (lf 97318524510351) (lf 9372080982320913285148) (lf 7453376426261984362564) (lf 97318524510351)) (node (lf 14027432133) (lf 9372081008709192351820) (lf 14027432133) (lf 14027432133)) (node (lf 16040943819) (lf 1157555961688080488) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 9224281845351552991252) (lf 46731190542357)) (node (lf 3825639449) (lf 7896134297435675148328) (lf 3825639449) (lf 3825639449)) (node (lf 120410953392339) (lf 141300800765960) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110080724) (lf 945840589646282760) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 120409073868947) (lf 9371720692151699734552) (lf 1108000964973576214) (lf 120409073868947)) (node (lf 8523341883) (lf 9371900848231422787630) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 1157536164841340948) (lf 14564384981) (lf 14564384981)) (node (lf 1711438235534327868) (lf 6272559594774731063308) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 98967590600869) (lf 8043492070646436053020) (lf 9224254832549881741348) (lf 98967590600869)) (node (lf 5839118407) (lf 9371927874227233570870) (lf 5839118407) (lf 5839118407)) (node (lf 6376054863) (lf 1157562554194542628) (lf 6376054863) (lf 6376054863)) (node (lf 3457325) (lf 8781316789903305113614) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7526974222789667537028) (lf 954870334661230632) (lf 909808493555531796) (lf 7526974222789667537028)) (node (lf 3288702993) (lf 7527082316872943042590) (lf 9224281872839343685702) (lf 3288702993)) (node (lf 100948774286038799349235726) (lf 9298122900026426048596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554573144236) (lf 909804095508938760) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 117108257235077) (lf 7600878292670588829712) (lf 1044919782924828694) (lf 117108257235077)) (node (lf 33539064487979) (lf 6862999537914772619308) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762089264516544363790356) (lf 1157509776025010188) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672215) (lf 891806189405683720) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127663781805736230924) (lf 7896026202248525037592) (lf 7231889373497756303386) (lf 85837127663781805736230924)) (node (lf 17114325151) (lf 7896044232040197341236) (lf 17114325151) (lf 17114325151)) (node (lf 67626072629275) (lf 17247387670) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578889967) (lf 6051225687487578062860) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104984289445) (lf 6715425576528734748700) (lf 1071950177184923690) (lf 128104984289445)) (node (lf 114912455614661) (lf 8855364999165921312826) (lf 114912455614661) (lf 114912455614661)) (node (lf 778333) (lf 141300532297778) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 693632411296284686) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13221666949) (lf 3539297) (lf 7748398200965493506062) (lf 13221666949)) (node (lf 33538124898317) (lf 9150422815860589019164) (lf 9076743933653255077930) (lf 33538124898317)) (node (lf 113813212455051) (lf 9372080998813587701818) (lf 113813212455051) (lf 113813212455051)) (node (lf 1712289) (lf 909835987185123398) (lf 1712289) (lf 1712289))) (node (node (lf 113811198828687) (lf 1135017070347386952) (lf 7453250299084138692628) (lf 113811198828687)) (node (lf 1482805) (lf 8043681222930297585694) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125265038) (lf 9372081032898448162936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788145326) (lf 765693303332175880) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 5838921751) (lf 9372026932528314974224) (lf 1125993373518610454) (lf 5838921751)) (node (lf 9224227824150619963546) (lf 9298113870836938735660) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65426781003847) (lf 88520215904270) (lf 65426781003847) (lf 65426781003847)) (node (lf 16711884985) (lf 1107993268392067080) (lf 16711884985) (lf 16711884985))) (node (node (lf 86441664369572614550798350) (lf 9371864807339775852568) (lf 8781541976481743814682) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9371900851529957670964) (lf 1515681) (lf 1515681)) (node (lf 9224362949183415074970) (lf 1157515274522755098) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105585) (lf 7748515293456293724172) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3473789) (lf 8781532962685419290638) (lf 9597722763)) (node (lf 103915460010125) (lf 8043735265026314502172) (lf 945864778902454322) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 9372026963314640552008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789159081) (lf 1107996566926999585) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 114908697059469) (lf 1144050657881211000) (lf 9076680871163843870740) (lf 114908697059469)) (node (lf 65424633258007) (lf 9372080983420424912926) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027448465) (lf 141297579147272) (lf 14027448465) (lf 14027448465)) (node (lf 16846348531) (lf 111055640641544) (lf 16846348531) (lf 16846348531))) (node (node (lf 49481915793435) (lf 6862900447727854010392) (lf 945864778902454294) (lf 49481915793435)) (node (lf 12685107357) (lf 8855337970971087274030) (lf 12685107357) (lf 12685107357)) (node (lf 1108007568553951430) (lf 1157560353694859278) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138005018534075) (lf 1126027458379579400) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319065) (lf 9372080980121890029592) (lf 7748398213060121411620) (lf 1319065)) (node (lf 5637767237) (lf 9371864823832450269238) (lf 5637767237) (lf 5637767237)) (node (lf 14832853149) (lf 1107974029354909722) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 9224317869750525509644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 112709673787531) (lf 954870333855924252) (lf 9224317870850037137422) (lf 112709673787531)) (node (lf 11745452175) (lf 6862963501421172195358) (lf 9076689904751377694788) (lf 11745452175)) (node (lf 13758931085) (lf 9150548944137946316878) (lf 13758931085) (lf 13758931085)) (node (lf 15772246187) (lf 1157562559160598638) (lf 15772246187) (lf 15772246187))) (node (node (lf 46182978224149) (lf 6862900443329807499280) (lf 9224317874148572020756) (lf 46182978224149)) (node (lf 8120639513) (lf 9371900844932887904296) (lf 8120639513) (lf 8120639513)) (node (lf 133605361377491) (lf 141302814277640) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555109834932) (lf 1125984577425457160) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 8043618172539944263818) (lf 9297942723055982067736) (lf 1126030756914511894) (lf 8043618172539944263818)) (node (lf 4228243487) (lf 9371927869829187059758) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 1157560354097512468) (lf 14564368585) (lf 14564368585)) (node (lf 16980598973) (lf 693631310174011404) (lf 16980598973) (lf 16980598973))) (node (node (lf 12282355881) (lf 9371657643955939688476) (lf 9076689887159191650340) (lf 12282355881)) (node (lf 113263121064130) (lf 7822320309438543102010) (lf 113263121064130) (lf 113263121064130)) (node (lf 6375989279) (lf 1157533967294447658) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 738668406630432782) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7527046286980976582788) (lf 900827139535339566) (lf 1107966880112623636) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 7379517371482252951582) (lf 9224317901636362715206) (lf 7583703057)) (node (lf 131405666967751) (lf 9372026969911710318676) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 1125976880843948040) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 7822257235954015617040) (lf 765702099425329174) (lf 117110136348821)) (node (lf 34638576050203) (lf 9297969755648862617644) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510330785989) (lf 1157533965281181708) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310421687) (lf 1071950177184858120) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 121506572230797) (lf 9371765728147973521432) (lf 8781415875692177211418) (lf 121506572230797)) (node (lf 499769) (lf 7896107282434980642868) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 141300532297750) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578824383) (lf 7748326142271943819276) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 32438747504683) (lf 7822230220953321111580) (lf 7748515309948968140842) (lf 32438747504683)) (node (lf 128107668906183) (lf 7896161328929044070458) (lf 128107668906183) (lf 128107668906183)) (node (lf 729169) (lf 141302814277682) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 7748326143371455447054) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 188425) (lf 3457393) (lf 9224137726864941989902) (lf 188425)) (node (lf 11068316686594672459788) (lf 7896107269240841109532) (lf 9224416965435002257450) (lf 11068316686594672459788)) (node (lf 129207314800843) (lf 9150512912042392404040) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990851) (lf 945864784204152902) (lf 1990851) (lf 1990851))) (node (node (lf 927837191354318991) (lf 981896882039767116) (lf 9076563777573532024852) (lf 927837191354318991)) (node (lf 93089501971846011145191444) (lf 8043708244528061857822) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436465225) (lf 137449759055994) (lf 5436465225) (lf 5436465225)) (node (lf 62129856913457) (lf 909808493555515400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84628054252200188107210760) (lf 6346382606463792283672) (lf 115454224252950) (lf 84628054252200188107210760)) (node (lf 4094124085) (lf 9298140892434703007788) (lf 4094124085) (lf 4094124085)) (node (lf 65426780905495) (lf 1157533965415399438) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 1071965570347876360) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122608365592731) (lf 9371873814539030609944) (lf 9076707896060143026202) (lf 122608365592731)) (node (lf 2105505) (lf 9298140896832749518900) (lf 2105505) (lf 2105505)) (node (lf 6241869901) (lf 141297579343898) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 8560181039900245147660) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403045515) (lf 3383707) (lf 7748524301755060109326) (lf 10403045515)) (node (lf 6936768500368374268044) (lf 9298122869240100470812) (lf 1126008766681628722) (lf 6936768500368374268044)) (node (lf 14027432139) (lf 9371873843126332932172) (lf 14027432139) (lf 14027432139)) (node (lf 131957033337000) (lf 1157562556744679498) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 936845490254913678) (lf 6862873421732043227152) (lf 8560181044298291658772) (lf 936845490254913678)) (node (lf 16577405111) (lf 8043618178033072422952) (lf 16577405111) (lf 16577405111)) (node (lf 16174948553) (lf 93469293232136) (lf 16174948553) (lf 16174948553)) (node (lf 16712098005) (lf 135247849242632) (lf 16712098005) (lf 16712098005))) (node (node (lf 102814874558611) (lf 7895918115857467949080) (lf 1126008766681628694) (lf 102814874558611)) (node (lf 16980091061) (lf 8043708253324154880046) (lf 16980091061) (lf 16980091061)) (node (lf 8120901719) (lf 141297176461332) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 639588114377064460) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 28590255439909) (lf 6641539521041959993372) (lf 882795691481907236) (lf 28590255439909)) (node (lf 117111747289221) (lf 9150512902146787754038) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353229) (lf 1157518573728776228) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 666610811652964366) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112709673787525) (lf 878304192522305566) (lf 9224443971639603740686) (lf 112709673787525)) (node (lf 16040583343) (lf 9371720695450234617886) (lf 9076707919149887209540) (lf 16040583343)) (node (lf 61028197556295) (lf 9298140911126400680014) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980467917) (lf 666609712007053320) (lf 16980467917) (lf 16980467917))) (node (node (lf 117108257235091) (lf 8043492064049366286352) (lf 9224480003735157653524) (lf 117108257235091)) (node (lf 16711622839) (lf 9298239969427482083368) (lf 16711622839) (lf 16711622839)) (node (lf 8929188018558074372242) (lf 137447141023752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 891802890870751240) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15944730714125) (lf 7822230218754297856024) (lf 7231862351899992031258) (lf 15944730714125)) (node (lf 12819325103) (lf 9372062977818008420398) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 141297579147286) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 882782497342144524) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1491118) (lf 9371702679952213475356) (lf 9076707901557701165092) (lf 1491118)) (node (lf 44535120453701) (lf 9298059835337991585850) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587355) (lf 1157540564364312618) (lf 17114587355) (lf 17114587355)) (node (lf 3506485) (lf 891790796242731022) (lf 3506485) (lf 3506485)))) (node (node (node (lf 25840603766799) (lf 954870335466537012) (lf 693635709831168020) (lf 25840603766799)) (node (lf 16174686383) (lf 8043600158137004769310) (lf 9224444002425929318470) (lf 16174686383)) (node (lf 131405532717255) (lf 9371927891819419615318) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 765690004797243400) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7822230220957885309074) (lf 9371783738148436525072) (lf 909817289648668694) (lf 7822230220957885309074)) (node (lf 67623924949019) (lf 8043618180232095678508) (lf 67623924949019) (lf 67623924949019)) (node (lf 14295916693) (lf 1157555955514064908) (lf 14295916693) (lf 14295916693)) (node (lf 1144050661371822262) (lf 108856349179912) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 6936696433977169445004) (lf 8043618169236979400728) (lf 891797393312727066) (lf 6936696433977169445004)) (node (lf 1056817) (lf 7822338320538517733428) (lf 1056817) (lf 1056817)) (node (lf 122610245066955) (lf 141301337702422) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106302) (lf 7305676342096147333132) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102816082665643) (lf 9371756723147742019612) (lf 7453376411968333201450) (lf 102816082665643)) (node (lf 972891882211819716) (lf 8043744288718243676218) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1827033) (lf 891820483057057825) (lf 1827033) (lf 1827033)) (node (lf 3391829) (lf 6272631653468280750094) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p34982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5460d87870c220e7c1cc890b00de12bc352881d0f3620a438685450a9a310c4cb80f702514dfe38d87910f26313c305860307260e2c18b859517d21c846244c1b8f261e5c33a87950f22313462787870c220e7c1cc937f00ce003c5178c1b0252265c9c1c54d27030b5c9bb4c1b8f2a1e4462687971896188c312934b18354dfe3ca8791189a1e4c627879718961e1c308860b073e0e641c99379039a072400a8b87159a04a40c282d10c4e265c517854d26ed4de61ce8393268608fa9b8c7950f221bfa5e9cccb198e0f8466b4bd1847619ba5e5c01100192ed601d800c941b1e5c3ca863a91e71e543c9839907261b5c1e3801700320aca442c00f00191f3601e800c82af011c00640f182ae1e443ca8bd30f2e1e4c308860b0c0619b444287cd0a7e15142a4854d17962f1c5da89770772143c07886d10d6214c23e6d37101961f343c8879517a61e5c5e8879317aa1e1c30a839f073a4de450681ad0b5e0cc49bb874f06f620c441c87990f3e206c3e186a502de12bc02680c111e54de69b887970f26055c336866f0f9a1e443ca8bd317a21e1c9bc870d10521e6c40e936f11e64df613b84af0d494dee195874ea6f30b5c168897701d22daa9b8c7970f26055c336866f0f22182c1cf839326e228340358184a6e31f343c8879517a61e4c5ea87870c220e7c1cc937705ae4dc29bbc3310b5e1c343a79375904e4dce4198830a6e304944bb536f8c2a0e7c1ce806501814db63ca87970c7922160ab8791110a4dae35a8620a6d320ac41a47b98f421ee255cc61515711f363e687910f2a2f4c3cb8bd10c4a2ed45dbc6150c462ae630884068f9b1e5c3c981570cda19bc3c88bd10f2a2f4c3128bb50c4e2ae4311839d07320ee498e86d682af1e543c983990726186c0ab87cd175f0acc3684afb9ca638cc2b48e428f9b2edc0dd86470c961e443cb8bd10f262f543c386150c22013411d8afb0cea2ebc138832f043e115c3e687cf0f321e7440d88370e9e17d43528623080d2ede9b481570c8e1924325861b0f221e545e9879717a21e4c5ea87870c2a182c1cf8393030a28342d783310e9e20c43cc881b0d9e2ebc9948675176e071c2538ab904ea189c35253698c361e543c986d082af4d9c0ab4baf8f220e2c1c98313175e1e545e9879717a22ed431d86251bef37dc6f082fd1ca54d9e30d8bcf8f2a1e4c15886d082af186c3ca8793179e055c3684bcf8c92192c30d87970f2a1e4c30a860b073a0e4c11f867508b6143436741578c361e543c986cf001e191c324864b0f261e445ea860b0c060e4c1c580e501ee28340ab83170b2a2ebc5e7936582624d8e3908dbc82af1e444428156a6c34b2c413535f8f2e1e4c30a860b003219bc33a864908b54d76305839f072606140618182a6b716bc198935982d64d5e3e1879f10721d3a9aac0c700194d4e716845f1cad4d4601f815aa69f1e5c3c986450cd94d36218840ea69718543088013080d4d260639347807e00329a2c21303f14d0e3cb87930c9619b24f2d343064a0c844f2534393c20cbc50c53418f1a14fc2e385faa67f0e941ed532f89724cba987d30f02dd050e1c58603034904fe0a1813f00194cf601c8070a61317ec98484f2a67317ec99c8768a67717ec9669339a5fa202a99bc33d036a03840a08180a66b1e643ed82a4907b20f441f882ea66706d419b835d07414cc63598620a65f0ee41ff4157807200320aac157000e055298cc3a30966177499393190c32104c2ab83c6a65b180c30283a0a6571adc1615329877216e422d53278b6216cc1e353258ca21a4a991c7e907014c6625993190c314c8699080830102298a990ca9300fe2cd298fc3a307894bfe97f8380a63b071c0f9531b8d621bfa98cc3f109214c5e1d2800ca62b00e403653138f42205a988c79b10514c3e2fd87bd10662032986c8330f990a7e1a4829ea61706d42e0806b03054c26406930790661ffa409c79f102617ea982c5ff09214c0e2d5821f08761f443fcc8150ff14c0616386e107024b3497fc7e725fb20fc41e52fb8826164297ad1e30ad6478214fc31f058e0a341c092f5053d4be641987daa5ef0a941c092f58fb620cc3f452f38aba1c62978c2ff23cd4bbe3238672a5db191c33852eb85020cec0e3823ea5d306dc96a861107411f7641587dca5cf1adc31052e58caa1882971c33b05020e82091c1b702454b863238620a5bf0d7418852dd854e4b6e0f381d2a5b30b9c96bc55b25a9157e0db855f024d4b560db8126a5a7194431052d1874e195c214476d8f1217443b652cf8c9a188221bc40b086d0f561d283d4a59b1e243b652cb90661ef2964c381103e20843f64805907e20123fdc83f0ff54b1e15881d495871e5c3c9879118d619ec6324ac18c060e7c1c5814903452aee3cb879515862aec3128ac0a58b117420852c3802a0032960c7970f221a4295fc1ff0cdd4af621583b6a5571e5c3c992aaa5770e9c0098447078d4ae600b800ca5631e5c3c992b0a56f03e4072800ca56b057c09b52b38a221332958c2290cdd4abe1f9863aa55b0bec14a52ab888a19b2954ce5508be38aa06cc15f01b14a9e3ca879307320e4c36882b3254b1e543c984ff0d9d4a8e215840ea5431b7c634529f88be104294ec01325314a6e3ca87910a521bf294cc03700194a5e29786fca52b1e5c3c882590d25) (ReplayFast.packedGroup 6 0xe741c9845b0836010c0238417191202f40c1814318ce245c5258ab3010204bc68653678f0e20c43a747b7902a1eda136c26d0d494d06021800c9c17124424786450f2e1e44130869297a719143484bcf9c4a38cc22f8e4e922b030c9a3481f85a24dec2f9870c8fb70cc40b74643818a137a0a5c0db0f2e1e543c987910f0e1854308860b0c060e7c1ce81bf02960e8c00b850d088a115c1e28c7718f21b3c06084050d621acc35a89150c4614b42c781b1095e09dc3528c7118ea207c2d0879d10224d020a5c7950f22185430883ff26fe0a7c0a58c38853f190c5e98e0507ce382a0a5d37f0c2218541ff81bf01b6032c3cb87910f0e0e741cc8393071630dc0a581f3037600541588bcf26ce07545be86b325624dbc168832b054a0c4c48487db17c206c413b8799053e1fa4078838103ae0d2c59c414b8c2218541ff937f037e10ac07583b11c15036e3ca87930f221854308860309ca052c06d83ff0dae1b3c9bf8c4b0d621ad455a852d01d638947058cd71ca2390c1f18517185d4e561f083b2a727095c9b4cdf703bd4c763cf81af0f6e0482625c7970f2a1e4c367861b0cdd03ae3cb879101d618949ca40eb8f2e1e440758c36956b0e741cc931c81d3189c62540db8296036c07448b78bf602bc07388108f571ffc40544ef8bf61ed4415880e81d31e443ca89b50f2e324c30a8611073e0e741ff8c39095603a4060891900624dfc5e940e98f2a1e4445b81bf009a113400780e900b60386070800c81d31e443ca89b50a8e03a42d384e501961e1c3058603149a03f419880c3018a13bc98785911906171c64640e78f3a1eaa06dc7950f2206fc0a580db149a0cc407488b70b4e139406587870c2a182c3a788390f3e1f0c0b7816b009a116c07380dd01da003409587950f220e7c20d8043191a050c0978ab481cf1e543c986d681b71e543c888b70c2a182c1cf839301b6039c006805b08b6011c0c140e98f2a1e440d681af149a03a44da414b837e1e543c88615073e0e7422b9393029606c4060891882971e543c893930c220e640a5854725aa26d23ffc83f0f8d13be3088603018a14ba0a5c7950f224e4c3cb8c93037e111400b83ab0746169c3c386150c064e743ff814b274217ea0a5c1bf07460eac00b844527264e7427787950f22185430180c326d232340a58ab50bae31a49a384908297030c0a5800ca6d31e543c886150c0617242e68c69156a1244049800c89df169c06587950f221e1c3058603274632342c88595098a1c6c277874d26d220029d1c7950f22180c1cf838b0b9a068c55a53a1894212bc6348919091e1244047939f8c8a1a4a3ffc5a701961e543c887870c22182c301880d0f321ffc41884ef0e9a131438d858f191a131c2978c82a73b1e543c8839306620c941978a4d182a2c9409f930aa727005c1d184e5078a0eac2d380cb0f0e1854308854509e61ffc40087990f36209c41a874f06ee1c343118404a7230e8c952c017078d2b2e090827502dd06fe56581bea52b0bfc14a4dcb8f2a1e4435886fd1b9314442644cc7892a4cfa57dc03902850f361e683b495970e8c94a41bf8f2e1e543c987910c2a18443058603073a0e640df83ff26fe331c3218c37187217dc33686470c920ac430d81f3254a2b2c2c7862715f630ca321cbd307da190a663c1bf26fe184430a83ff0f2e1e543c8839d0732331c7028e0b07ce30dc61c862715964e442fb41bfa7261e5c3ca81bf0c7935ce00f8d72837f0e740f083a50f2e1e543c986150c060e4c33a85f70cda4d3c9a186470c92084c14b82b10c3608fc95286cf001e03940068037092a4cfc28881bf1b9e37246e5939b8ad213329ccc56d09994e5e0608916a7271854308840727254e563158ae0a7270e943cb87950f261854301839d072619d42fb866d269e4d0c32482b10c3608fc1eb86cf001e12540729298a7230ac40f940eb8c4e2b2a074c7950f2603ac07486d6a71f26d436f89aca71b1e4c3c88795192e1e5c64a86150c22101c61d938b8c4a00c466b53898dbe32029c3c7950f261e4464b86df19094e163ca87930da203dc367464387c63892071c7970f2a190c3c88c9313662b8461b862b0066335a070c7950f26038c07086d6a6ff1e5c3ca86150c224de61ff863aa52b14344794df787320e2c1614c4d87320e4c28682b28f5f1e843d74c4b805e335a624c7950f26184430586d10dae1ad42874c438c2a0e7c1ce807700ea00dc05f4c3f8ca24a525f4c61516770e7c1ce80c0959b1e5c3ca81e90c7901863ca8791189a1e5c625879307260e2c33a80610bee19b49a1864725d618f456683130c4e37dc5f449978f261e5c9bc86748bef1e5c3ca87930da2186c33642758f7a20cc3d940618f261e5c33a822f04761e543c88c4d18960e741cc806103e62b34313866d0c36191c32486d11ca609d401c937e80c31e4c3cb8675045e01343c88c4b0f0e1854301839d0716188c336934f0c8e19242fb8a2f00c2242c0d88277095e1a94411879f0f5a02bc03c8265092a2cec0418c3e8bef1e443c98c4f0f0e182c3018393071606b42d783310e9e20e43cf87c302da04ac18b859517d204c462442758f261e5c33a87950f2231346278c4b0f0e0b5413a8627132e018451785af06624ddc3a785f7106e1a9460dc79d103d265e3ca8791189a1e5c625862704ea)) (q (ReplayFast.packedGroup 6 0x1e443cb838b0c0603841cf81a315661e4c64a879519261844305810b0212320407880df031631dc26785930a62194c37c873c83170b5c2a683310b5e06b43c383990716033c0b587bd0fd20b0a06fc0e10f221e5c1c58603073e068c559810b0f2a324c2a680ab0ac61e4c64a83310b5e06b49b08ae118ee033c0b587bf0f36133440084f081571e443cb838b0c0603841cf81a3156622d41c9818d025a304406f8baf18ee4e844d980cf03161c6c18b8049015600325d7c7910f2e0e2c301839f03462acc0968c1126c218441cc8ae1136604943c887970716180c1cf81a3156604b4608936115c226cc0778baf083606fa5d7c0df0f221e5c45a800c95c31e443cb838b0c0603841cf81a3156622d4308810b0212320407884cf0a621be431040e5a6ea1c2a06fc7910f2e0e2c30180e1073e068c559812d182206343c98c95066216bc3ca8c930f0e18441c983150e36161c06480cb031631dc07280df174626cc168854d02161d2c64088310a621fa63cc86d9104e1c2a0c5c7930f221e5c64a83310b5e06b402c879519261e1c30a839f073a15143a58831106a20e43cc879b0f3e203440087c30bf613cc3ed843300c2104c63384a3272d02ae3c887970716180c070839f03462acc0c6818b27122ebc63b8ae10f221e543cb8c930a8a1e4c64a83310b5e06b402c87870c2a0e7c1ce839907260e2c06580c125d22c8c48b89b30f320b5c3d987e9101a04841c080ab0bf52ebe3c887970716180c1cf81a315661e543c986110c162ebc07780f91366042c64084cf0b2614c435b86d0975f1e443cb838b0c060e7c0d18ab30f2a1e4c308860b07320e4c09289b30216320426785930a621adc5d7538981c21e5c3c886110c160e7c1cc8015003204944d9810b19022b8463b8cb1899e143a570c7910f2a1e5c649839f0732184409289b305ae18541ce80590182245c3c98c95066206b43c38b2315c21e646748cb10fd2029c1c0538587260e7411f93638f2e1e4c33a536187260e2c32b8653062d4c0e024800c95f7010400640e18f2e1e44070879915f52c8e3c8879715f720c43c98c95066216bc3c3874e95c31e5c3c88611073e0e6406580cf0fd704a44d940e18f261e443cb8c95066206b402c879519261e1c30a8611073e0e743d9882701c22e8c9d089b30a9a0b5c08f811d019e030463b8917005e00c45708c370fd606ec0e38b23009e2bec3e3840695f709bc1d583b900c212a498147eb8f0e0e741cc81f30f8f188c386413f8a1a04fa070c7910f2a1e5c64987b301c24e844d9413fa73a0032070c2d1035a1534066811c80b31e4c3c88797192a1e54649804d274226cc0d7854d05ae1fac5d180e1275e03849b087910f2e2bec55993a1136606bc45a860b073e0e4c02c8181025600e409f9363001a30444178141069a1e8c64487c70b9a065202cc7910f2e4d8445a8058a6c71e4c3c88797192a1fac5d1832b26c222d43c38039027e0034608814119121684390874a81c31e4c3c887970f2a1fac57d8ab3274226cc1cc838b0216042464080f105861be4368405981c21e4c3cb8058957304bc9b147eb8f2e1e543f5863d15714d9e11d81d095731e5c3c887eb0c2a4d9c308840503ba2ae457d8ab30f2a324c9d089b305ae15340d78793192a1e1c1cc838b05861b6435886fd0e161b3c1e988290772319c3cd80610bae127440793a495731fac55c9366959706bc5655367a742038a6b1c52905851fae3f581e1052e1e443cb8afb15661e5464993a113660b5c2a68793192a1e1c1cc838b0562358c08480f105861b64358870b104e1e649c28a4b0b5e0cc49b34d638386358a3f5c7910f2e2bec55993a113660e641c982b3159a071c59193a70fd603c408493b927124c6e3ca879126354e263c887950f2e324c30886031b1e14c49c453b98f2a1e4c27d86b50d9d1fae3c987910f2e32541978afb15661e5464993a113660b5c2a681af0f0e0e641c587eaa74f1e4c3c88797192a2c8c1978afb15661e5464993a113660b5c2a681af116a1e1c30a861107320e2c2038c37053e0f5c9d387eb83ae2d741ab826907021fac3cd88290e164ede36c82c2a74f1e4c3c88797192a0cbc57d8ab30f2a324c9d089b305ae15340d7878701e2077c0848353274e245c137803127670e0408f87eb0f6b20ac3da53a78c2a0e7c1ce808f017d4d861cc839327652bee1cc838b274e0b0c57d87910f2e22d430a86110c060e7c1cc83930716069c0d193b526c2003494e801105664edc35c929b07fe30dc9bf829ea76f1e543c986110c16143c36b53618f221e5c45a8afb0716180c1cf81a3276a04ac36c879519264e844d982d70a9a06bc0268793192a1e1c09d8a4b0b5e0cc40b693610e154ed600780c300194e9e3c88795263603c457d87910f2e22d41cc8393274e00349d9c011001e004c9d8c2b318914ebe52585af019a1f6c13a811ca75b1fac1c053a78f221e543cb8c930c22180c1cf838b274e1b7c6408531018e068a57dc39f006e2bea9d3c7910f2e4e844d986110c064eac0638d8f0a624e9a9d5c603073e0e2c0d1413b8c160e7c1c9813b03014ea618a8c10a74f043c64053258f2e1e4499253a58b5617ea9d1c1af024202cc3d4c7b510561ea23f1c7a10fc54e861ce839907260e2c974405980b6016433a539d8f2e1e4430a860b073e) (q (ReplayFast.packedGroup 6 0x1e4404980950a3a065c52789d71492286c39081331b7924663c9879101551f2e3c987910c16180c2ca85910c8e1aec39e419787260e2c18887930f22065c0558916832f06b43c987910f0e305c6058a910b5e0cc43a785cd06ae04bc41d81970f431e843e549178f221f1c484cd9b1b7a0bf46cf48e18f22302c548812f1b5636bc2b48dbc84371074021804101c2182c1c9839f01d2060c1d287970f2a1e4c3c886150c060e2c3d1861b0d9e19d4323845b2652165418b93b907ae022404980950a3a086c470854919f233cc6778cfd03ee15ac605454980b21e543c987910f0e18441cf83990252013c48c891b121223243128549270123863c98791164e297c5908ab91605086e3c889e7043607dc50d47a38f2e1e4c337441d81d21e5c3c987a311c24d8c20e866e91c3012c16ac7970f26192c337421b80b21e543c987910f0e0e741cc8a4d11a6279c50d89d713ca06c42578277069a0b544ef88b5106220dc3cc879d10361f3c352821b0c4606ec0f948b58f261e4452787870c16180c3a787490b421c6c2ca8a4885ab189c16a87eba5921a923f4c0590f2a1e4460a8627158d1f1e098812d15611efe1d287970f2a18f41eb83f30f791e8e3d180490c0618541009325092a0e941ce839907ae076c3de83f3045207ca3dec6150c16116c0df8997038e31223d1c0e9074a1e5c3c986150c220e741c9804b047e1924955866d082e2b3420383d68a3b1e4428e89ec8f370c040fd474b8e42395a28ec7930f222d845ab9365166503a63cb8793073a0e2c01f804501d217dc33a92eb269e09940ed413f827e234c02a88e6827f014402989e681d3182c1cf8047008a18541ce803f017a04ac00083a50f2e1e543c986110c06116c9dc80e926521474337813f0da21ac42b9c53107b114761d286150c06191424a83d6827f1b141d286630c4103a6305861508b64ee41c9839f01c206141d287950f261e44308860307320e2c36b8c4b078a1b3c97583f30d6604a42c78313027e03a464b8c7912322b944da85af0662151c067802f05a6037a074c39f0732184409480590f261e443c385730a9a0b5c074891b0a3a23822b9c0590f261e443c389a7128a26dc2a282d50a3b189c9bb40e980b21e4c3c880e915ba2b5c5738ac70e42033c6ad413f80b21e543c88a4d13be234c074893281c31e543c986150c160e741c981bf08b6143436b8c4b056208fa055c6470e7d016607080590f221e5c0558a4b26ba0e4c305839f030a1e4c45a879501e6147409f86d68a3b1e443cb80ab14960e4c02c860b073e0614079818326ba22d41ce80f705620034022823f189503ce3ca879301e603d436b40e18f221e5c1cf80590c160e4c0558a4b037e0612055c0590f221e5c30a839f073a0e641c9838b01c203049748917136602ac03080511946046c0df8ce88157185402c80ab0c16116c3c887950f2e324c1ce838b07260e6407092e913660b5c2a6839f0182245c3c98c95066216bc0d687870c22180c9dc874f10621e6440688270e161b642988c810a36147467e8cd3015217ea0c5c2c303b9037e0d6812104ea05aa055c7970f22037c64480e1116a0e741cc839307164ba44d980ab15822acc084810b01e2320416186f901c7192431040ab8f2e1e44055812b0ae631dc1ce838b07260e6497480df1912162402388b50f2a1844305818b01c618ec00681f3002a0064287418b8f2e1e44055812b0ae6037c644858903161e5c3c880ab025615cc63b879519260e741c583930732038497489b305ae15340238793192a0cc42d781ad116a1e1c08d816b0f7a1e6441387c70c2a184420383bd001915ce3c887950f2e324c1ce838b07260e6497489b305ae153430a839f00b2030448b8793192a0cc42d781ad0f0e18440678b2302d61e643df87b3104e1e6c090870d100200c431184f3186e0eac203418b8996334a06fc7970f22037c2e38c810c22180c2e48c6707160e7c2e68ab3034e120429784c50f2632542d780ab025610242f88079011a245c04b8b5d04d6062c3d188070ae61c6c29a86b90ac6031c023815d02b20e4c1898657041a08a4953418b81c21e4c3c88797192a0cc42d781ad073a0e641c9838b0f4a1eec058816b02364ba44d940df8f261e443cb8c9501be3044390874a81bf158c06f80ab008e04ac0ae87970f221e4c64a8603073e0e4c1c583130cae4b443f4818b0186054c0d384810295062e02c87970f2218441cf8399024a33a40c589b28fd31e5c3c888b50c220e7c1cc80cb024a26cc06680cf174631dc36286208e9702ac09584090f261e443cb8c95066216bc3c38571100e1e8c417874a81bf158c055812b081203843c987910f2e325419885af035a1844301839f07320e2c38d86530ae21cec40386b70d761e8c16185310f7603c4640816b021e032c3f540ab81c21e5c3c987910c060e7c1cc838b03462acc0558c89025e037c4d9810901e21fa46de865326561cea3f4c7930f221e5c64a839307161c6c39093a883171e443ca879719260b5c2a68793192a0cc42d781ad00b21e1c30a839f073a05ac3de87990f66203409085fb01524e5a06fc7910f2e0e2c301839f03462acc0978793192a0cc42d781ad0f0e18441cc818a81571e4c3c88797192a0cc42d781ad0f0e18441cf83990156037c4d9818b824a032c9ac40df8156) (ReplayFast.packedGroup 6 0x245c52740dd80b61e543c98791073e18543058603073a0e4c1c586d70d9e0ac435a823f01ba01240228041040608042c88183017a06943a58b6112362adc03f8d0c81bb016c03087950f261b3c36b81bf0f2222e406e80ed936e14749b7891a81bb0374076800c8a3b180c35a86b10f261e4445c839f07160b2c55b851d0a93003406181a28a3b005c9bf938c80b706fc226805a840b1b4495b86ce80b71e443c981bf00d6293c02e800f11724ed43c98791117200343c987910f2a0e7c3058603071603142c881a3191e2adc09782cb0f8e36ba02bc1bf00c201341d280e1040a00ec01e805b00ae14743c9879107260e2c1888c170f962464049451d80b21e543c88787073a0e6428e8a4d13ce234c138832f116a20c441b87990f3a206c3e7937d043e188c31381bb03e6277a28ec0cb0f0e10760d6833101c908161d2820485971e4c3c88795192e18443018399071614c41618c8501e21b7c08a8d8e8437095c05042058f2a1e4c62587a3256e03ce30d86d081cb16bc9ab87da81c300e49da4091835a4d6a030c3a50122038403080e5037e030c95c80f281cb1e543c9839907160394078820505861ac436784e50436372c67e421b8c1618540308393073e0614102936301ca03c41cc838b01e60b0c35887950f221e4c36783b9073a03043cb863b0ae61844092821b083a147402782cb00622c2228ec0590f2a1e44526938b144910763c888e70a92234a165c0610726182c1cf818526c603cc02c87950f220e6459289e7019a033c57c8b1907722c243128cd7159a0aca10dc94f1266013c464420580c20812072c06101ca08169dc87930f2e19d4079c6150c16116c32487a281cb0ad498d839f0732184409283930c16061403087950f22180c29880e501e6293452086df040903ce15a931b0c22180c29880610726182c1cf81850732049407281cd035e038409583a50f2e1e543c987910f0e03cc9ad80cf18f2143c10d8674839b1e4c3c89387040a3212079c54d059206bc02c87910f0e1844305935b0b5e0cc49c180cf0e9e189441888390f321e7c41387c30e1605b436f8b1d18e230bc02780550a1e2fa41dc890a81cb1e543c987910f0e253c49989b5136e26b428e832f0b5e0b2c29f80e50e9d01860708091074a1e543c987910f0e18443058603073e0e741cc839301e608fc0cb8185039a0034063841d024a242449989b5136e16bc198874f10621e64413806101e24c6c1658531135a147429f870a80c31e441cf8399074a02440708393073a03cc11f81970c2204943058185083a242449981ad0f2626dc2d7833102561e1c3a788390f3e1f0c0b6861507160b0c35886210182198c464805100c110760708091074a0e4c1ce80f3047e065c0e6800d018e1e543c98399071635fc47086110c060ad498d853103ba4bac2fb841d189124261c9839d01e608fc1d2809101c2065c0e6800d018e15cc305839f030a01643ca87930f221e1c308860302362424078931b021e14c46428c8314824e0c0668627173a4bac56c49098f2a1e4c1cc838b05861ac436784e51b96334a2b9c7950f260e641c58d471a7e35442b988e181e20b0c3e3c6b11b9613943674573856a0adc98d8d56832f030c96140f381c202441d286150c16065c0df80c3001a03cc00b845b0cc615ca3dfc839102a1f0a2b9c3a50c22180c2b992d10b124cfc29887bd8d6218822b9c603073e0e2c2408413034e054a0cbc229032d14763ca8791271d10761d287950f261b5c10dc3b907b107360e68019189108160878d8e832f0e4c1d287950f2618443018399132e198c31086b50d620acc36b8c49077215ca070c3930716038418a81970c8e1e8a0cbc0e10d660e941c9838b0622081431040e18c160e4c1cf818301221e44070821b032e107430d820f0426147421593ab0e9608a43de474b8e96292450d813313ad1ef63cb87951b7a365c3de8db10c760f741f983b31b451ef602c87950f261e440e081e10c4e1fa464b872119191d2e3e38a91025e302a28ec7970f2619b220ec0e10c9603a210dc7930f221acc32a873c832f038430586030b2a195c2c981438d6a03a61d2862081c3182c04883a50f2a1e4c30180e1032e16542c986b502861b4436784d5001a07340749362832f1e4c3c886b30c8e1cf20a1c393073a08fc9c280e988321e8a070c9190c160e4c1cf81830f2218541ce80e90126302c07080bd028623fc548812f19de34340518cb681c31e440498c0b0c160e4c1cf818301d20244308860307320e2c0cb8dbd043603846d585691b5e04940d18d5f13062a44084810b01e2358c601421b874a12043248428832f1e446058603073e0e2c09781a31521024e484809305fe0c046e840e98f261e445278a4914361c8448480939bd20bec6fe40918f22182c1cf8393071603a40c1841d00860104070821b06221f2c48c80930f7e065c28e80910e96292450d89d7026624223a5c39307160c443e589190f22245c6058a9111c204bc9dc8db10f7a1fa20cbc39307160c44305839f030601643cb879104821a5c0cb894517ea19f467f874b1b6925163058393073e060c1c58311032e1e5c3c882410d2e0164484813118c219f467f874b82be35520cbc7970f22090434b80590f26293c5198a49143619f43a54093872601041c5831100861f2c48c80790f26)))) (q (q (ReplayFast.packedGroup 6 0x305c58ec7910c2a184462d84691a562c7495583fc983b01241d38603187e18541769393092e10a42b1872b182f1d7c6014c1597ea1844301852d0e36182c608c58f15bf2b6456f4c03804a34da56fc615187e180c2478b3d16c226d422f8d231c7a095c3af8ade97eb30fc7228ba30c96300c5fa4c0d804a34ba601c39907160b0c02483a7187e18543018abb092e2d0c2144bf59c8a4e6c71a4abb84ae077a520c6291575279e187879d8f261e443ce48a793ce292452048a58f261e4445188a50e3a229a5f7c0590f2e1e4c5f74a418f261e445204bef97de1c7c6324a7d8046363a478ca7d010223c25dfcdd71bc20f846e94ac98f2a1e4456492a101e12b2636d86e1177d18ae3cb8ac917ea18ac3138c1c97eb1e5c3ca8c630c52307a5f9c58908512fc62c3873a957b2ba4075867915792ed63cb87950f261e445f58c5518b6315c62c8acf0c4e1c7c7294b099612316a5d1cba31ca92b263cb879515912be65dd8de495ab1e5457c8aba957b2ba43ca879315aa1c7c55e862717e12ebe7168baf1cb52d865da8b611c4d2eee6ef85171bad2ed623384691c352ebe28b8e4c975b180c30a8079092e395c7138e351746118459e4ba39c4e145c7224b6188c238d25aec29d03892b763ca879100b232343138adc968f182c3018595018e163a525ca4b14922d1a5abc2ff16a71d7c2b68c0a968f1e4c0788a4b0e3e2f325a2c7970f260164643871f18092d0e2b184cc95ab2b543148c2096831e5c3c88944967b1e4c3c88c5918b61c746294b358f261e446178c2b0e3a30b2599c75f0e552c962b7841096470bb414a4b03a52a369a57cc62717b92b6656c8b031c552b6657c8ad895731e5c3c88ab916792c8610a81fa963b1e543c88059190618946174b0997761b7462b4b039c42146c6bb4af98a2e147c6bf4aeb848207f2574c0eb0f2e1e54526871f157630343158bda949b1e5c3ca879314992b6672385191b1d03ae3ca879100b203ac56c862918712b9e0138d9295cb0ad414a4ae18a2e133256fce3d1c361e4430886031af614d428f8b5295a71e4c3c88b47168a2b4638e841095932b44569862515912b663ca879101d62b9256bc75f0d092b1e28f82b717752b063cb879516862d043128b349573316c33d8c5495670bb40fe4a5f8dc21caa526cc9115be18ac61a4a4b8f2603c45d5871d17592926391872100ad29064f38c610e3e317a519c30103f927b69a2866e93cf1e4c3c88bed17ea1c745f949df95d619e457449d7885610324dac67f0cfa01624d9cdb50ade395a4cbcdb50602395a041c081010629924c1c4670819253e2b7840e928b2cd4611867b1839245e990890092131b0431048f381ea0d040c248e78bbe1e12470c5e50a59234e34086270dc9100e261828b017d1006200860f080522e625c85b30c311a8e3c786a2830b06d40c248b586621d32082c6b725c103fe082800301fd20c62a885e309661862414c6450d311eae2fd87ab0331209e0998721051a461a3edc66b25491f2e2a0810b02391f1e00a81d282df06b4196804f02dd1f0e3c585a70e9d1eb635a83a9018a13fc270479f807a108a3cec6b70e791e6612b82108e171e5c3ca92ae8dbf191c2ca4573801e2ed22a4c23f08b619d228ec64b2561128635c929a886f111c01e806e877b0e7c301838b034d0b2e06785a91595081666580a319ed06fe411813b902a1eb2094c277095e02ba06ec3bb077a23ca02bc1bf0f261e443ca8c97073e0e6402b8611025226dc16b813b0c461e1c2a6870d105220ac40e820507e64db406e83d318d601642508057189204ec31187930f221e1c1cc83930566071c59382710d4903763c88793073e0e6402b8611025226dc3ca80dc840b06fc3c98791073e0e6402b8611025226dc30a83ff27721844301852f0f2a1e4406ec0dd039b1ac437e40dd8f261e441cc838b01b906fe3ca813b0f2e18ea09dc0570f261e443ca8c9700b20e7c3088399025226dc0e687930f221e5464b839f0732015c3088129136e153416b83930c1606fc0c2804d030200e445c80590f0e1854203840526960eac9dc800d0276050455b8c8f05961b64358870b0d9e1bf441383b907a620cc6278c6b0fea129c2cf84368407360c28c8e42837f1e443c980570f2a325c02c839f0c2a18441cc81bf0252101c4db81cd9876189410241bf8f221e4c02b81bf187601643c987910f2a325c3128d53073e18441cc812919ae080c4db41bf8f221e4c0df8ba5149e015c3ca8c9700b20e7c30a8611073204a420289b700c2004c0e68c43156a2b9c31382059aa6335c101c11b1b0507369dc80570f2a1e4c3c8860b0c060ee42238c7b0d9e033c3598d511ab6353c2c78569191d06fe3c98791149e015c1cf8611073206fc09489b6837f1e543c9829700ae312436b8791192e01640668d530c4a30ec1dc85f681bb0b0c06e40ef80724d52076c6b5254d016e27283b680af016c02b87930f2222e430a861101da101461d829f0a1a005c1e240ed80b6015c9bf850d189503760e68bd480b7016c0df87930f2222e43ca839f0c2a182c301838b01ba13fc286845b0cc6080c10286b105962adc2a487930f2a1e4445c805b037e185430580dd0a1a116c3318203040a018407780ec84071e4c3c8839f0c16180c1c9838b0092010c20d8047062206940c18c170e7e) (ReplayFast.packedGroup 6 0x180c30a8c3f15cd03c61cc838b0586180c30a8c3f2726125c1cf8611071614d40d38703183e2a4c72d8e3d1b1e30d4564839f0c220e64078810f022a049c49d47038c06185424b8e551a5e2d8454940f18f2603c45e0871d1779086e41f87d4839b1e543c886110c06086c55c821b0caa036c61f86150c0607341d3804915be073402483a70436195406d87990e7e1cdc31041cd84361c0c61f8e2b0caa37bc30886030a5a18542479393039a347a381c703043619541d380490c06185461f88a5092e2eb406d48a58e06012410d865501b62aec3cc82b505da1cfc2b18c2115c22ed239fc3a71606109a381c0db0c22180c296821b0caa30fc3cb87950c2a182c24793931822307c3818591008a0c3c108863d03ae2a4c6014703987e086c32a93931822307c30a8603091e1e4c3c8873f061e2c7210dc0db187e185430187030436125c1d380490cae2eb210dcabd0e06347c7108ad91c5a30fc71387970c2a182c301848f1c36163c2b488a516c2086c4538c5d0cf62cfc10387bc8e072b643ca87910c22180c3818bea914b1e5c3c888a5116619e44584ad9987e036c30a860315b20e9c024865715cf4e4c56f4ad9957a30fc7168e271c561d7c30886030a5a38843c8860b1c36163c2b48ad918fd2af63ca87910c22180c573861b252e2ebc573865715792ebe3018ae70f2a186c3c88611252e4e4a573cbaf15ce2fae06d8c3f0f2a1e4430a86110c060e4c1c58799062a14bc37e861f26fe2fac955848e97d7095c0208203013a051c94e8be8975f4e4c55e8c3f01b601241d386030c2a2b7e24b8bac957b2fd461f8abd0c16180c2c786110a5a2b7a5d6c42516071e5c3ca86150c2211149bc4abd8c16180c2c786110a5a39545d68d2e834b38f428b8e3081b71e543c98791034a036c55e86550d7637bc39e82ed16062b9437f4b03987e069406d8abd0f2219543c986bb0e76161c6f786150c06123c3088e2b2726347c29a81cc957b192c61f81a51c5a036c1d487950f2218543018baf092e347c5f586b91bde1bfc15a8abd00922fcc5814abd957a386a5f5c1a5175e347c3018615187e125c7138e2d01b60ea471286111c561d7c9588dc717d62d840248425085211142b183fd01d6078439581c1181b0bb4109820e97d7389430a861118464ee41fe40db8c961e543c886110c06036c55c80db034a2fac68f86030c2a30fc24b8e211bde1844715852d039a0e9c02484290ac62b6426641cd8f261e4470d8b6115260ad414a82ed15921cfa06dc1a517d6347c3018615187e125c71087950f2238b406d8c0d074e01242148563099a14440e64c0d9c362d845f8c5690821036e0d28e21187e389c7168beb1a3e180c30a84971c561d7c02b821b074e01242128429088a158c70280db09952fae3258baf834a2aec15a8def16461e6206dc4eb01b6352a10dce2d1c421e4430586031c36163c5b0856918c1069632581a48407010410d41a5834a080c584c6b9159d2b9e01380251a112b3e1d48620957b2d8414a8a4908211e660208798840706943ca87910c22180c1018ab98d6e4a5a101c1a50f2a1e44308860304061c0e30d929684071844301852f181a180c30a8c3f182a125c3818e53040634ac2348baf17d51c0e0d28c0d187e305455c8ae7009206943ca87910dfa187c3018615187e125c2128703056a1844567829505da08440eb8abd088a0ff255cc7910f2a1c0c3018615092e182c2c78c1f17e20bb44538e4d1b2614645848ab8981b30fc6068c158082095c55d821105da2fc615a8295159f009c6b741a58f261e445678657182a069435d8bf0834b30545678657009206941c9838b183a0c54108825717e9305661f8acf0092195c1d38c150852158c9c98c0d185e11a46938ae11a6d30be60a93930c0618442968c2f1805305661f86030c2a3052610c2951bf12b3e0d28c3f0f261e4430a86110c06123c6088acf2726307c5fa86550d761cec2b18c210a6a30be1cc838b05862a4a5fac0251a752b3e60881a50c2a30fc301848f0f261e44308852d2726307c567865517ea0c3c39f85631bee2a4c610c4111c792fd661f8c112726307c5fa8e471c7a36e460bc56b08212fd60d28615187e180c2478c112726307c56787910caa1e4c30585910e7e0bb4308852d15260ad45d78517176b0a546fa4baf8f2e1e4c95f8ab8963b180c30585910c2214b41cc838b05862b645498c531c8e38f42b58db8959f1844301852d0f2e1e5472d8e53175e2a4c62b8ab918aa189c0eb8ace9613075c5da4ac98ac61042549cac90f2a1e4458441a5987e1854301839307161c6c5fa83a91822305c0248657183a0c541088257092e109422286030c2214d430a83fd0f222a4c0d284691a6e346c610875f07c230ba549ce511b061d7c28f8b1c834b180c1c5839f034a308c3af8d371b72363c707818907c22a4a611c7950f22016463486251845305e6088615187e180c2479393183e305c0128d2a982f305c3ca87910c2a184402c8c690c4a10146114c358f22305c62d4c2b8c9608bc1074c219a6e147c6844c1f96c2117c6914beb8f261e4462c8beb0e3e316a60ec65700920ea461f86150c062fcc60ad393092d304661f939318192fd638d86110c16180c2968bf5182a195c6084c1595b22fd460a80490c22180c2968c3f0c2a30741088257092e)) (q (ReplayFast.packedGroup 6 0x37341d987970f2610ac2188675047633fa079cc350f2e1e543c981c10386084c14b80f30cdd15263cb87930c2a182c1ce83930a91277e58789df15d92c3e4da87970f222c3c33d8b109683192401e844d08492ce69b28dea966f1e5c3c88b41136a2cdc33c8b38a6db036c0fc8dd310420eca9b2c8a526fd4d7e10a81c09bd70e9c06d8649114a18849af83990716077c15a829f05861adc1d98dd31bd64d8470953638a3230429b0c2fd05294d7e32487970f264d6e215866ca6b31e5c3c8939ea6af0e741cc81f2a6ab192421253498d1e1e1299bc2df0e314cbe00c83c2a657099413d81dc9ebf39ac00f8f5ea6531aec2c580c709c14c9e050809b264b09f40605313848207dc710530f83d240140ee81d305b24c2e1b282c2a6030f741ec52ff8336097405052f38a361322974c2b503b94b8e0f481dca5bb007c7f352db80463af2968c0211d194b260f492c795ca0772783c0211e0d4ac6783801f2245357e2c580c71abd2efe5df81faa5570ccc18840ef875203ba953c3a9269136be0d180a084f30cec13c83a099fb0f5c2a8853099f733f467d83a09b5b36bc6d683a0a54b0a5c14852a3a0420f8c74052a1842607ea94ec02722994a6e230840c9da30f8c7685297896a0f5a802c1e903b5396e97f876a988715ac6214e518a224cfa723c5510bce14c2721c28b013938c600892989c5713241ee851107b1388657281de9bfb37f476e4e0fa3a6009c8804d578042355a702d0fb0046400a6fec01f21f501de03b800100e537be23b8d269baf0d941324dbd8e821cf41b488e69b6b0adc6154db188ee36ae1fa83d69b4f009c8964da3803e44b26cfc0211e05366e2b192a280b7158c02d84e09b2f0adc14a4d8f856e4ab26bfc4fb078d315e1ee8c569af7358c2704d7789f635be26f8d6380060f1a6afc6bb09c5356e32693309aaf00748024d55804e00847564d538c1e14c26a8c64d17e9353e1298d4b83d6076a6a3c01d1fb934fe0a981b502ee186269dc4e5099534ae16b84989a4f0fbc1eb4d2387e60f5a68fc24703f1346e22f83d09a1b1f241c04d098ffa203a67cc3f307b133be176815099d30e8c3104cd38032332e2b58cb7881e132c64bc42b09ca0f1a64ac4070c0214c2649c1e103b932461f68eca990731fc6414c8d83be076c0cd8c8985b60b0a643c56b081d31fe1838c7e99071acc32687430e821ddc3aa83a099030aa496d4c7f861a0e8263cc2ab03a931de396862098cf170c1a1818498cb094c631c1e503b531768ea80272205316e14b86d298af2cfc1eb4c5583c60702629c2b503bd313e0ed81e10381310e5818c3988222eb62888bac986f15ac96283d6986b07840ed4c2f84c2076a615c29d0521308615a8c1f83be307612081f8982b0ad40fe824103bd1d4e35987530e81304627584c8980707040fc81e10482076a5fac3a326612fce17d8beb852607ec14b8bbf842607525dec64d17770e949984bb587ba0f5a5d7c019078d2eb622e933e967f11742064b1d80320752584c039018605c40ac4b038ad6133257cc6a11836203a45ac50d272120fe1aa9300906706b498740e5835a0392415c78b26ed0b2e2a382ca903f1e3440f482181b62efa40bc0db15f1205606d8bba8fb70e8c3ed47cb835e1f2a408c78b116909b63c6937a82971e3c13640578296015a3f9c2e125c51c363c6870c82db06b40b6416b835a05aa0b4c1ad02d11da63c487688ed71e243b540ad836202b23a4c78b0e9102ce0d880b2815f06c405746a58f1e1a92090c1af024104760d7811c823f06bc08f474f8f161d3a3a3c78b0e8d1d363c5874c8d431e3c35047d38fe61f4a3e2c7f30f891f2640a87c88ffb20843fe47f790421fda3ebc8210fad1f3e41087ce900320ac4004809906620223fac8330fe91f9641987e4900f20fc40345fb902e17ea407c8110bf5203640785fa901720342fd47ef901617ea1c0c7ef07011fb63f6838095cf0e8c94e419583560652058c1b1016106660d5819891e7019c47948e78f22239a56fc79525e510de0098436878b00641e2479f874e1e7a06ec3a301b92b6619587c2958700549634129836204a255ec78f26f92ae6008935e8c870ea43214a9387464c9a52fc557265d244625c93289167005496e48b1936a2b0a060c1b9018102ee0dc80ba817306e405c40bf837202fa0c0c1b503010f0e1d183c2817b06e405e417f836a05fa0c1c1b5030510961d38424834f06cc0d341a38366068a357c7970d5d0f1e1d183c689bf0ea426f44dd8752137226dc3a909b50f061d183c087b30e941ec43d7874a0f5a270c3a909c1138e1d484e288430e9c2104429874e10a2092c1b70249108e1d38422884f0e9c21348a58c924aaa3c2c7910f091c663ca8718834306cc0d047838f221e0a3c0c7910f011dfe3c8877e8efb1e443be47f1807630aa201c1b908051f9e2db93368fab0d04985473f80924b42381c0db1bad12661c085fb26261fc2249c7e707010f6e1c087f30fe10e7e1d2848b07b5081614a8a5f0999073624c86010925036e32580da824f364c0118d3a81b7036c58481cc81b707341d480db0caa03c635d862081b7036c61f87970f261e441cf86150c060e749c9849701e2347c7138e2d1c561d7c9bf80bf0c9619b4955845716c2081448840f1824e195c078412781b603c402481cd0752) (q (ReplayFast.packedGroup 6 0xef2030c0930c46015c30a8611062e036c32580610f46080498b840707764d0a1dec7e914922b72030c3170c96015c3cb8793257e049c38d8b47062e036c02b87f126ba0ef40aa8061102a206c0eb8c3f1496395471a86dd1366205a40dc7970f2a1e4c40d8a490e3a303c60986271589206e3c98b45102e189c56d871f157d205e3ca879319161c7c6034815824e1d7c71e8db90ade2d14296c67908210ef612b83bc862f024c38d8623024e015c120839d0716376c6f2881704ca378c40d852d074a01849a58037001a0c5c99f845d15ad0c5e3ca8793062e1ad426886ce8a5b1c6c30a86110c16180c1fe8703091e4ee422f858f0a5a205459e4817a69e10ac3c886450f2e1a4422e8127081a376a2a4c7970f262f420d2c1270f2e1e4c30a860b08b619b2076c7970f260e741c98675265e0f0c009823e8127024c1d2871b07260e2c0d28549062603b22a4c093074a152435a86210c8a06941ec87950f261b3c26793b90e361e446198a7d1036378a2a4c09307b20c5e30886030a6103b652487930f2203b20d2c71b024e015c3c987910c16180c32582d50c4207fc35a858f034a292407641a58f261e445ec8c330e3e30c2076cbe10e3a2f7a049c093024e1c6c308860b0c0603b448093b90b1e14b459a81a51c3503b638d86110c16180c9dc858f0a5a205c59a4093824e036c38d862300ae09041c9838b114a29f46ed8dd306262b4c04983af042603b411d8cf308624db2076c39307160c4c093860b0c06152407683170b1e2c22569c7970f2a1e445ee8be117b61b7456a81d7174d29f60938057048224047039345075f1e5c3c98675189610ac27283ae9203015c1208ad2914b036c0938e3d1bca24040938e3d0f2e1e4422e8bd325511be620383d6832f1be42984127832e049a40fc21303811e1e40f83d6832f1c6c4528649074e015c3cb87930c16180c1ce839907260e2c3d189190cda1ad4358844d14fa4b043c380db047e099402184290b26065c62481c703151e1e53e89190d621ad430886030f0d29f632487930f2e19b422689190d622c4406d847f0902018459d875f14fa34da59dcd2f0046361a588c057073a0e2c588847f09020992588c6490f261e5c33687a30856084c452805704824d949b641278c920e9c02b87a304264cc40938c1d1bd1049e1d386492662015c12b8126923319240a5c3a70c4103ce02b87970f264afc48c405780ae1924588405781e6015c1d2814b1673192c3104b378c9608bc01d820c962303cc074805695db10c42064ad395a61e5c3c9840f048b09140fc4ad3949207f2122c21304892b069b9880a956b13941da49978a224e6a0a5c1df0296015c1d280f30c42191c4cb89df9b26007c67149b5885613945d7499798a6265c6f293611bf1265e02b80f30f2a1e4425086fd0a22265c6ed939b1bbd265e0799371056a265c9b08df0932f03cc02b93710f221e5437e8511056a12849cd93611be924063cb8793081a10442158a49254219d2458c045061e0842453c4130b1d207e1ee83b2903b1be46fb481b9bd21d7c6f247878a624cfa33dc531198d0c5e1cc83932761090e16181de82970e641c593b681e71ac49b44059807e068a02bd3591672016471a80db1bc61e5c02b86150c06123c3c9860b073a0e4c1c58acd1b9a03cc5b08d2f029633fc5f4823f042a0274337803f0c8e26cc4cb8595062e2bfa079d35900b2015c566937f167238d406d839d0726090c079823e84871e5c3c989d70ce9016602b8b390c2a4d64301848f01b60e741c9814b159a08fc02c82430e06371c10a8cf68487090c0108ca3042a32ea121c0211981052e02b8acd26fe03ce22b8013078e115c62685f680b31e5c3c889de80af2ce430a93590c06123c02b8e351c3638cc30a8611199e10141f38b3680af4d6402b80f30c2a180c59c848f00b200041218d2f16c2052a255c2151805090e02c800701e62b9c1214245885619d2121d359007e18543018b39091e0e741c580c10346027a0a5cd2f1c9e389c30a8611073a101466d80bf07860f9c22b8901014633fa02cd35900ae393c07983a30c2a180c59c848f0c220e741cc814b1a5e2d8402c800d003210140f9862a80b32d8406d86150c06123c1c9838b00b2395c5a38313114d052e07986150c22052c0098457080a0f0a0a5c61526b2180c59c848f1676027202cc0db1bc60e8c3cb87930f22191c337862104261aec35b8e45174613340fd856305da02aa02bcb390c2a4d64301848f0c22015c2028b3680af2ce430a93590c06123c06d83dd00b2117c02b8ac11bc22b4c4f68e5280af016422f80f30c2a4d643018b39091e036c57681db00ae2c3c4da405781b637841218245193a22c43ca87910f0e18441cc84ab0cf6052c6348825103620749b99311103e2e3c02b8ab5024a2c444cf832f05ae0f6a4dace5307260e2c4da4aed8c2a4d643018b39091e22c402c845f07ba03cc1f38c23161e2b44671405987ba03cc30a93590c062ce42478e2500b22b04611867b15da2c3e3238bf495db036c1c9838b1c5a26d61898bee80b31c0c3cb8793136a2bb4312805916b627b4716871f03f927b63cb87930c8e27b2576c9b50f2e1e543c88b590cf22d7a14fc647266103ce07986110c2a0ff49ac86031672123c14f8b3681e72ce49ac8e0d1c6a389c72783e101e6) (ReplayFast.packedGroup 6 0x1fc40398071066e0514007818097a3110c1f88618979f012432b8245176f076c5dac20d06ba0b6c5ad4ba784222d6c1064ba386ce179c0d34b6186c2069a5afc5eb0bda1a621cec65707392d6e140833507412d662b7872a968f06e40d98b4584ae026259fcac30a1d2cf618981509677005c07e4b35896a1a2c13f86ae962319cc574c66f15c712ec3574add84b2077a56dc76f0df92b562c3842695a70d842f0814d03452b46348808f0d252b3e2a98718959b03342a0811c959316bc9b992cb261a1d340b6830104392b162f28ac480b3027c04e85e706ce0162562c3690df61e0255cc44526a92ad614580c0824b15840924ab382f62a4600780fa94fb161c35d8427000e138252dc03b041a0d7c1074a578d4e1a52526c5b30b721382525c07500de0a0c05f4a49820603f417192d494831a9c3384a0d83da09e615f81dc80af015c13c49ed80ae320a4f3c0571a7d277e02b8c7e9173015c45c483180ae20c24ebc05726311fce02b87f29203015c999461980ae18621d0c05707410c6e17e830120fd0c6618c8383063522c628b83d0914b1abc13f88218446083240ec057041a076c0ef822305b60e822fbc5f7155d205e5ca8965019e27f240acc73173e03444d747a3825e28623cec6570c411e5e17e82928f2b158c95947938bb20d6c99c47918bb20d6c24c470b8d6e4b92381ca2b153604b45f246f9818e162c0a946e39376296c0988a568cf7296408389468c571954187820e8c530904710461580320742308c41108ba182e959933e8c07195445845f7981204b45234071807601c22a4c03902e201d228ec00f02e2030c08144d180860282267c51b0999128612381fc877b011c2c4842687771c74548439d8092083a122c0490421049e01e8447084903b628b84c881d7089c00881d081bb0ad455d40db856e1b9a030c75f0dc5015e3cb879300ae049c03083dd01ba03b471982450c96036c71f866f03fe128407584d115d21c7c52040db848a036c1ccc3a50717192c9984245824e03b43cb8793071638fc32382450cdd0e2e09380ed1bb6015c1208df1062f0bf40fe42458426049c07683bb1bb503b618b838b077a03b424582451149069635b853081db069403083dd071603b42158317167e0ef2122c317077a1174122438b862e0ef49a1842b167d069630a8317077a049c301849500ae095c02b831700c20f741ec83bd0c2a049c3018495012a0e9406e839d0732133c00681a503e6077440e838b0a3a0c5c1de845d00c21e4c3c8854919c6191c564873a8a930fb46b941a581ba2ae40e481a50a3a1e8c6f0451d862e0ef422e806107ba03ac56884d187ba1e543c98a4d0c52189457141a5834a191c18b83bd08ba1472267c4d1034a186c26741a58a920692267c31700ae049c03083dd07b20ef430a8603092a02541d284ce8a3b09146f444d1862e015c03083dd07b20ef430a81270c06125404a83a501ba0e741cc81f303ba207426743bd976a018218bc05704820c5c38183bd13da38b21dec31712021c0a18bc317149603740308127077a2f3c22f83e719b50ef612280db01ba01841ee882113ae03b218bc1270c2a180c70540dd80c20f745064061862e018438580db0f2e1e5431d863d077a03742fb81c725d6115c62683c6875f15a4207406180c20e2e66b801f1b050c5e30a861107160ebc18b845d0df1133e3ca87930c22182c36886cf256e1344287431780c20e2c18b8de1024e091471943af80c20c5c1c58de1024e38cc122812708ba292c5e7438b875e10ac3ca87970c7a015c18b81d7024e1e4c1d98e071ba6307c109866f0c8e0e2a1d7c7950f2e18f418b8acd03c21e4c33a8213077607046df438b9202384a18bc1270f2e1e4c30a860b0c9619bc33682d5845e116a079c4310765018616a83af0c96049c030838b01e6188c250831713bd128628e9356875f1e5c3c982d50c964afc02b4393856a2c8a1c5c0db0942182c301858f13ce164216ac0610c46049c02b87950f261e4430a86110c060e4c1c586b126361bf436784e505aa191432381d706260ebc18b8e3f1b96393425093b907fa123c9a9862a875f182c30184cf0b1d0b56358931b024e015c120860b0c062b3c16a81d7075e163c559879c875f1e543c986b10d9e13943c8839307161cec18983171b96393216ac7950f261ac436784e51b96377a030ca4900c20b5402b84c504ae036c09386150c22180c33d42d5987e018640b8061102a379432387970f261e44336842b1ba2103c2b180ab05da365c6b5406185aa292c22e8061102e091461f8de8848b015c12087970f26091420642d5824e018440b86150c160ebc6f480db0a3a0b549a18dcf042608bc215845b081a071422e82970bee0f5a1d7c0611492205c02b84c50c0609043cb87930c2207e41098675075e10ac7098531081a0ef41ec9352949301843ca8793149239349dc86b51c262ad43674a4b8f2e1e445e94a49902e191c3cb87930f221acc3368d9b0e7526ce2b1840e914b34540118d6a902f049c40b8e0700c238fc32387970f264d6c1d9481b8d661b4240bc061024e2c3c71f48158f26191c3cb866f0f47084c1ddcc1d00ad024e974829080c3024c03087a307751fa632286208bef1e543c985f707721b5a3d1c05704824d141dec7970f2619d41dc8c4a87772edc04943179036))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8647e87210e3a23fa47ec8fd0e46246a72acd0b0082026a269c2d309a52ac612c81da948f1c3c31e43bb87761c8438f8ab087770eec54441939b5a15a46d441638f721ebc72a4129832612bc13b84990702058c0b3813b0f6e04a40c4811c832709dc0c98191031a0e0409d87b7148d395e44481b3151206d41ad83530e9648b45d5454b8f6e04ec2a58e56a54306cc16786cb14e541fe0d9883b0d8e41fa712c60507121bbc7124e59836621940da8349069e29fc916874a9ca70b4c139802f0702134c09d8e528d4706cc0da812d10ca48b43a581b911be12bc1918613072e06a436487191c7e2abc05586231cb21d3441b88391836204c3b286a2a45b18141c486f11c4941fe3a68aae9caf00c42568e558242394e0af80b289a700bc13984d30241393e3658a369c9b06e40d988d704ee2a2a50bc1b3036a2a340978a168f4706cc0da87a29c8b06cc0da81b7124a04bc49b4a478252057c08e4a45837206a40da81b71426291c52288d1125e290c17982f90f160b5c13b84af07b620943504aad948a04b45564e3f825a16bc5574941836606d40db8941025a24ba686c109059234340cc4e3d836606d4391871f0bed2a3e0d981b50e3a1e8e3d18a8e824f111c0098127084e364c4eb83c29c6b373430c47538b661d4a719cdc9267d089e70682269c5b176c2974e2784ae076a712c7811ab61e12710c5e70345312632b8c4885070a0c0604e1b8a02141c30c4e13888a109a706c3d909664cfa705c33b05652546322847f009231244a886949c0f191c35987510e8137de1d4936a84b717b43c0424f84b6093c1d04df5888e108a606c1c5181a0a4a65ac529267d32c63278428878b0e8c1e24cad957217742134a9d87e618fa53bc1e90c7d29b6001806e94a7090456b49e98ede1a424a8c669041924ee0d981b71276043c54e494389d6132a49cc1b90366026a482c1b90366233e240809a9183104c04d402b87c600aa3ddc29d05251ce638786d0821b37541f18cbe80fb05ac0ca87ff0f7500ae0dc81b3036a06dc00080031bea01f4007802b119e230446c810d019e240c39c8cb102a6241c0978df91b411ce60dc81b311b206dc46081b5119e24140858df91ae1043603e800f021a34f2269c7b52759043601581b9036623640db8107118100ae03e800f005632b400f8d3c805701f46fa810d036e06cc49c81b5124e000c000802b02a225e409684d2805700040018011001e06dc0d98939036a249c002802b02a6262409784d3996a007c6ae402b836e06cc49c81b5124e184c30689e901a626142878cb109a6261c39c8943022600ac6594739836e06cc49c81b90c421ce452981d70132254403f8a63994e007c6834a5387220e240ef8207062527a61cb8391036e0acc4ad49db803e35c2086cdf5021a00a4662410d800204344ed802f1965276e03e8011001e276c066839703660e4408382b314d9276e000810d005e06cc0da89c5020e32ca086c1b3036a37e44e289db021a075c5018109005232ca086c1b5036627140dc809913d201fc653811b1a0d01f60dc81b31c1623640868a771bee381c52981d714c6000404c807d19c9382e6fb810719d5381e0178ca09bef06e40d981b7118224e40868df712d225440eb894300563282086cceb036606dc088810d127137e606783b49bef00040dc81b31bed32c6309860d196137de120807f013233926fac0131be3328400f8cea9bd70fb41f08cc89bd30b8416c81dc9bcb186c19d833f0ce5035e06b802d0769378e1f683b49bc3004411d81d49bbf05446edc5b70309374e16c81d28d4709dc25786a28f530e941d38687096a123a29bc2d70a9a047c3d480b08a6714dc2ff8532885f10b4217880c9ba317b40d34dcf8ada132a6e6c5570a9e0f626e5c5970b2a1774293933e9b8f17f430484949b7f08e411983a0846308c411b83a09b7311e42448cdb0c320fc41ec4d9b80320e942228649078e1884360866c9b27010c240842499b70e941e98cdb265e16e41e24697a67e1a5434b864d1589361e63492970d5d360e1eb933f0aa2101a6b9c27f166a31a41eb47db8fb61b5a6b5c64f090a109269fc519099102e663280b89a6f07741b282d900ad089e20383d88397072c0ed420185ba07720ffc201049a07fc1134221841e084411282211a5f09541d0420183d200040e88201200934560f48ccf85be0772113c1e9041a083c97181cf04aa0b6466740eb844e03aa67fc2290ce1296e11481d081d708341078a5b01d533de2ae85590789091632b836506ba0912679c5e919c70da43c04cdb9062178c1e2854f0c31335e32b8c490e7e32ee1eb933f1173176c45c4c7f845219ca075c011044e03ac63f8cbb03a9333e19983a0998f15a42654cc1841e08340e881d519160ccc6604cbb866632ea660c35f197709ec1d04ca38b82061264ec5bd0309322e0ea82e103a1320e1f683b298ff089c00880eb05c20752634c4bf0d5d314e13081de989b48e41f1922c989716e430c4b118c9608941c7820f000207540e8833f03d22c42624c049084930fe2588494986b0cf40ea4c238bd21e0a609c5e92691303e1f083b497df010412b8651176f2edc3cc4be984220cd41064be1849a0a240ed4bdd84b2083245cc55111712f6e2338410976b116c33846eda66e1bb4310407383b62ed41084071845e) (ReplayFast.packedGroup 6 0x381c500874b0f120594602827702520f6c2f9854710762fe43a786c7181105960d981b5027e22247038a01155a1d2a072c161037223e40db897f03662a24444813f035206d41be82c905ae0b3c47d88fd16e248b43a585d90d921b2c2fb8bf90b5e151c067874f01ca20e4027805110262bfc38184af0cd230120b0c13f06ee0de41968165065205841988aff16e230243338c0515d606e447c84af036e25fc9d185470a9a2fe436588fc95d706e447c81b7005225fa55fc80109e52aae3a784a915811fae13b84af0fd529d60da81b911a2284c09f826f04ee278c33389069487199454749d98952014440587f5087102a60d981b5027e381c52184a7025e217c500874b0b961e240dc88d70b4639140d481b70d8e1b2407f8a8714d6151c06782cf0151129e09f8a431c8a381c0dc81b3035206d40db8851119a270c50085cd0e961e244ec86c70d9203fc50889f10b3a151c16780d1015335642b7856d1a9a13c432484a710064c1c67387b9101602a409049d9836606d44e1835b0b9a06e44668e450c260e5c3d18a8f0b421d1c417883725fa306c3b4876b0db219dc38c8623157a285431a8a7513b1290e703813f0c260e5c0dc81b3036a06dc09881331196213c48e8a010e961c8c2e5834f148627541928749105e20dc97e8c1b0ed21dac36c86770e32188c55e89d10c6a29d44dc4a43836606dc0da891d0d8e1b2407f89cb137e03446ac4a1b836606d409f8e0710b628043a589cf069a25040d482f31c7a0bfc36386c9146e27ec16780d126464be41514907836606d4521812d155500ce0d981b5027e18141c487810e96184c1cb8719128206e435386350c662afc50d802f0066241a55fc1b3036a27740968a54955b286430983970e3206e447c81b712fe1a9c31a8abf14eb00bc50dcce119ba1d7c66c4a198c2e0e6c358870f0fd21aba500c6050712246e3c18781121f19143de48fd827e23f460345f7827e06cc0da85f6921708a410548ff825a27ea47ec1b3036a2ab247dc13f036606d45d58a75025e280247bc03d084d21e61c483970585087e323874103261d0a09fce07027d064e3238c7682db1d0405586b7182504fe0d981b502aa04fc6cc864b032609040b64193836606d40aa813f1b32192c3cc86050712064c3c083970736087c12c87bf041608a40f981da843f06cc0da81551a1604fc6cc8db3043e06cc0da8155032636dc56b8dba843f1174233873f1b51064e0d981b502aa04fc6cc821f04b206cc0da8155027e36640c98da910930e9c40c4193836606d40aa8db30c0a0e243c18193258a06cc0da8155027e36643f88ced1b7606e439f8da91092119c72a4849837206d44878c6117da28c438f804f00a2317c586866b1879064e0d981b502aa36ec0c9813f1b32206632587bc8e43009c6d2421f836606d40aa813f1b32192c0b6c2110082342c0118d5c827f06cc0da81550c0a0e240b687210c8a087c40c88f7027d1efe32287be903306e40d9800910ca21e442480991031087e0d981b502aa36ec0c987210c8a18141c4821f11ef1ef43c0481980fe342a3dfc6a70d251c8630283890f0604fa121c3970712090a0cac485196105b60d981b502aa36ec0d981b502aa36740b4c2fd15d5052e0dc81b311ed04fe09f81b3036a05546dd81b7043e052c3588d9d1b6e0bf4544897f181605b41ad85d90ebe3014257852d10321ffc0b481948a5b09dc350416d836a284c2968aff0cce19a46048be50b5e0cc4028816c8a5b06d450981b302aa1c84196804f0cca30242d7816d8e9e1efc0b6414b843e04fc0d981b502aa052c444852d0c42196c32e872115fd052e0d981b502aa052c6dd452d836606d40aa8c0b180a222431086490c8a36a42968db2843f06cc0da8155043e36720c9c39707220e6c1c483a70752064a47bc009013523ae13b84af15f1238e2a68d2a917f1d7c374421f836606d40aa8dbb043e1f3e17e81fa8f831924253c03d089a109a10fc1b3036a05546dd82fd027e0e5c1c8839b0712084c1378721094e33b42268da90aca15a46d687ad1a8222fc196816d0f821f3c3dd821e917f06cc0da81551a8236ec1cb839114361c7450c88fd1b2a0acc14e89f0894f06cc0da81550e42129c0278a1b10a21c7450c865f0c411c8610981b9036a01dc67680530d83013c50744a7836606d40aa86b11b3a06cc0da81551b6e4d8415b8d5c827f06cc0da81551b76242c09f8d9d037206cc0da81b705fa235c45f88cd11fe23ac2e685a306b60334194807d02d3042414a413f872206cc0da81551b7606e44858721027e07d464d81a9073606dc3668d9d05fa235c47188bf119a23dc2e6866b0cce168c2a380cf0d8223ec6a084a70562202c11f92cb009a05a2485c1b3036a05546dd81b911f2052e17e8d9c827f084c0d981b502aa36ec1cb81b907220e6c1c4813f1b2a08546768077089a36a42b48dad0f5a35046ce82b305fa0a74475413f836606d40aa8dbb03721c8410988fd19da052c3608055027e1c8c46646c191ea1c8c485414b836606d40aa8ac31a8206e4390839707220e6c1c4865f123636a42228da102961b0435a8d9d1b5a0bf427588f6923706cc0da8155072e0e441cd83890ad237dc6d648fd872206cc0da81551b760e5c0dc839b071201dc6f08011089a1b34361806d1b52001c2b484e11b59)) (q (ReplayFast.packedGroup 6 0xde41bf81b3139e06a43d987b526e620343a685d7010628c2053c189032213bc08f40a5836a06e4468827313ba09ac4f5826f13c606dc49783970c2e0e6c01880a7014a288431b81f30d5e08ec1308ce48157153416b93b280ff064c3c1407b836a06e401988d10366273c03d80ad036a00cc509813f0366273c1a681b7125e06e4468885b035201fc38d82f314021d2c3c485d9143623f416b84930fda1ffc0738199003e02c203fc1b5006606dc49781b911a200a403f80ad036a00cc50981b3139e0d340dc88d1035202c409d80b301ca02ac47e40e5836a06e401988d1015a06cc4e781b7125e0e5c1c4853702120b0c50440b3836a06e401988d1015a02c43d292fd0276284c0d989cf069a06dc497813f0db202cc47e85370212042c0c68a09147a1da437d874a816701fc0da8033142606cc4e7834d035202ae05980e507020c7c05540e5836a00cc42d813f03661e2464f81930e9502ce0db81b5006624bc16780ab8d9227ea03fc0ad036a00cc0dc88d100fe02cc05580b0816706dc0da892f037200a446840ab81ca06d40198a130bee0c943d393730e9101fe03f80ab036606d409f80e50066273c0c48d9080ff06d40d98033139e06e4468885b0c0a0e240b08a31016601fc4f5868f18261e0c35b821e816700cc0da8161146217dc05985a7146e06cc09f85ab0e0617bc50983250f1602b44e7834d036e24bc0dc88d110b606a46868a09245a23f416b87ed0702039c3e480b1033200c40858a21147a0f4c52f4161836a00cc2fb80b30b4e28dc0d9813f0b561c0c2f78a13064a1e2c05689cf069a06dc49781b911a2216c0d480811a1a282491688fd05ae1fb407387fd016202bc018804d1442244452f8409079211ba072c5f7036606d40198a1310b604fc30283890e361c7c48d874a816706d40198a130bee0c943c580ad0366273c1a681b7125e06e4468885b027e06a4059871f0e96020c51880810bae34344718a09245a23f2041c71b0c0a0e240d981b5027e17dc0198a130e3e1d2c3c087830cee216c041868d148a1bac31040b3836a00cc50983250f1602b40d989cf069a06dc497885b027e06a43a6883910760f6c16482d7059e282447e89fb245a1d2c2ec88130a8e393a056c1b50066284c0d989cf069a06dc49781b911a2216c09f8613035217e42fa84a9095e128c3818907146219a432d86650bee2794041874d10760f6c16982c905ae277450488fd0c6a1bb2041c13f0c0a06cc0da83890e361c7c3a586870f0500ce09f81b9036603944a0812d11be020c0b0803306e60be472c88fd0a9a02cc2fb8e3f102220d441b87b501ce0594090811f02be008c0564165827e039409681b30372237c4a0808302c200cc1a58a65069205bc53f40b3827e03944a0812d010605840198e5911fa15340d981b5069e1d2c1a58a65069229fc17b81b911be0c8c30281a90c2e059448384af01661b8c3358a9b00a216b40b3882302761fe440980af0872119403c8409153e1a3c24a4167837206cc46f84af0d4a189c0b340b3895e013c10e87d1027602cc0b7c02f02cf075c52a4165836621940dc88df0c0a06d41c486650d12199c54d80770f061e14028870b19e105860dc81b3027e039409688df036a1e3c3c58907155e19943338a9b00ee014464c4083837206cc09f80e5025a237c30281b5071209bc13582770dc62994483865d0cce020c34487830f0a04a635b8740810706e40d9813f01ca04b446f8277120e06d413786e30cd22a6c02886670bee02ac1dd8d030fe2379c17d8dfa806706cc09f80e5025a21941918941035206d401985f30a82151c2a68aa7154623f471292a10e960f6c83f86c71c7900ce0d9813f01ca04b44328941036a020c16482d7059e29fc47e8a73245a1d2c36485f71c7e02ac71e8811107220bc97e81290ba22a9c37980330d46241a094c1b9036604fc072812d11be06a440984af0ed2241c36c8032810706e40d9813f01ca04b446f83231282184c0d481b50c2e1fb41ed932307021fdc60d883b2596152c54b81291ca6058404184991c7e16b42d48703154619941dc8907080e188c3f54083827e039409681b314aa2a5c0dc88df0646185c1cd85ef02ca1a8448386370d5e059c2fb874d07761a1c3448083153d059e0dc81b3027e039409688df128206d433386650dc62a6c027816f1bf210ea0b2c079036604fc072812d10ca18140da8617071219dc2358a9f092a125c32483d3154e17443a587830f0a1adc0c9874082c306a40728323264604a41ed883b0fda306c07381b9036604fc09688df0c0a06d41c48167015e17bc02780510dc61c0c33586690bee241c3a6852d0e360eec33b8782825306e40d9813f01ca04b446f8323036a12a42578703120e199433485f70dc6013c56440e5827e06e40d981a9036a185c1cd81b711122a244bf88f902c203940b288fd0f1a15347038a010e960d6c0948c0506ee188c35786770d962fb459a8b3104d601fc3f687d704951b2e0d4813f03662a240dc88f9036e25fc0b288fd0f1a15340728161036a22247038a010e960d6c0948c050bb2128c040816704de2bfc33385f70b5e204c41c874e82cf1fb424c80e702ce02ba1bec5af0e9d0dde3c6882b0e1a3024416866707b609bc57f4165827e395c0728161037223e40db897f03662a2444481a9036a) (q (ReplayFast.packedGroup 6 0xf409341ff840e07fa038c03b00e109de1f78bd080e701cc0ef40a589620292041c6b5010501fe13b807e86b70b6c6e9434d888a32b21a5c64d25cd0cb61678acc85f32f3c0ef42f7849a318a048c78b01210bce325890a85af192470942d3802e143498f42cb8c9a27a2139c043119d09ae007854884b700f46fa421f8c8a295a0dfcbef18a506a63298ad4832701045a3418d80822d120b7c65314f905b635b8ada82cf16bc40840ab8cae02aa0b2c0431209058e2f487a882c30dbc12d413f86de3742094c3a319ed04962618ab4823f011431540e785d60492072c5bd11e502ce1d3879c816307740ef81e703ca34ba056c1d10002083a055c049084d02a6353863c814b12cc1e1408389f6137c001931e80ff12bc05781bf0a5901ee2cc85fd0b2d00ce0089366805f410482c845f209100a630281b3036a0e2409f8033005204c409980a50e9601ec01785ef0be217244e4807f13aa0c943a688371836020c3c187850c8e04a2041c1b5037206cc46586770d0e14b44e8407f836606d409f80a50e9600cc01481330262213c0c98a0080f706cc0da81310266213c38d8a00805f06cc0da813f014a1d2c0178033005204c40db8133123a15340dc88cb0f1a18140d4838900fe0dc41a589bd015601ec4ea874d1072204c25484af0946271c4e889c90cb61a240b6878280f700bc3c6813f006600a40988133036606dc0da891d0a9a01fc1b8834913820d2c4de80ab015a1f4c17b83750372232c0d4807b101e306c05489c701621b8c333808313a102c6029821c815306cc0da866501522742055c1b3036a213c2d0859f0b3a27544e389cb0cbe2422054c1b5037206cc46580838106075c4dc407f836606d409f80a50e9600bc0198029026206dc099891d0a9a06e4465884f0f1a18141c480a9104a02ac371832104de02b42fa85a10b3e27544e3866513a21a8433b807e815b20ec0d981a9036a17ec3a6807b13a902ae0da81b90366232c0d480ab0bf612a425789c70cd22742055c1b3036a02b2054c02f027e00cc0148131036606dc0da8133123a0b5c0dc88cb0f1a06a405586e3015202b62d0859f13aa19ac4e340a9827e06d40d98033005204cc0d4802f0f1a04c40dc88cb036e247416b80ab0dc602943a5854d109e18141c480a913aa198433389d111d619dc63b878281570c8413783da815300bc09f8033005204c40d981b7036a04cc48e82d70a9a06e4465878d03520c943a683db107209dc137881313a21b8c2548669138d0296017813f006600a409881b3036e06d4099891d05ae15340dc88cb0f1a06a439185cb069e02944ea85a1064a1d3441c883b10260f6c25484af04de271c4e886690dc50296014834f0066172c391802f027e04c40d981b7036a04cc48e82d70372232c3c686130352185c052859f0b3a271c4e586650cd62744371827706421fac1ed86230c4a21144e2876b0ed20ee433c86db07fa27241e989cc814b04fc0198029026204cc03d834f0b961c8c01781b3036e06d448e854d0f1a0e5c0d483890fde4bf43b486d90dba0b0c4e0407b836a06e40d988cb095212bc4e3866513a100a601981b3036a04fc70380a5025e217c500874b0b9606e446b85a3005e39142a6878d035200a421584a900a22764409856f0ad620e46818e4b0e8e01dc35a87a30cc21882014c033027e029409781b3036a381c42f8a010e96172c0dc88d70b4600bc72282d70a9a1e34542802900f619a432d86e3065a013c56580cd14d60b2c31086c5150d01ee0d981b911ae06a45458e4d095e01ea053d3070f6500a60d981b90052235a052c13f006639140dc81b5119a00a40d981b5027e381c4288a010e9600cc4e185cd037223340178e4505ae15343c681a9015202ac50a80a506f209bc4f086690cce283c55587a2814b06d40d48e45037223340d989c30b9a02ac50a835b014e12a40528a43141d02ae13b84af014d02a60d981b5138604fc703885114021d2c1ad803303722334722802f0f1a06a42d0859f0b3a02a43d18a0f1422285433586cd04ee27844f88327020e02aa054c1b50b42167c3d18665141d029e05385fb0f5e02c2052c1b9036a23340d485f50952283c334866513ca1e8c1ed883b0e99020e3138abc80f7058c2fd402f805e00cc09f807b025e06cc0988a8d10be168c0da86170736381c50080a90e961e8c2e58a8f06621d3c41792fd01060dd4726876b0c6a19dc357408380f604fc0198131025e06cc54680a90f460cc42d1874f106e306c41792fd036a381c42f8a010e962a3c2e5802f0372235c3098397014a0dcc3b486d90e32188c31a80830d4a2a2a052c07b027e00cc098812f03662a3405487a30662168c3a7883b036a381c42f8a010e961e2401781a907b602941aa88fa814b1e240d981a907b60d640eb8a60805f00cc09f807b025e06cc0988a8d10be06dc49b81b911ae06d4528802f1c0e2804054874b151e3382041c4af095a2a2c3198a8280f700cc09f84a7036606d450b813313a500ce09f8613072e06e40da803310b6284c468807b04e609dc4ee8907010623f431a8a190e31020e019807b027e06d450981b911a209dc48380a504e6277413589eb06f606cc4e781b7125e1534041811f0212075c5044083806601ec53a85f7036a06e4468826f13c604fc5098277120e19a451585ab0952) (ReplayFast.packedGroup 6 0x3fe6061916a9f831ac47904f3987a6080a3d0c00b000e06948894199a59a06643d088449c6713ac7194f218e1e1b4a0d2c47f0c9e11ac99f86210ff2181430981a49dcb13342b184229cb33a4c0618eaa9caf41d406190f09cab42bc06191869ca7468406190ce9c9f3b340618e9e9c9b467c06190cc9c97432c061919c9c8b1fe499f4e3fa2d2030c8464e3da2d6030c8474e2ba116030c8b34e258caa0842709cfcd01863fda6fdc0231a4937766ee8d36849f0e841278309041137e6182822b041137d600f8f389bcf438c9b090f49a6f40140f481d31a6e07426e9c4b91b0537466f48056959b1c0437e8acd267d350e0038d43211211ac8454dc99d9e030c7504b318c9e2cc26e3c73b1b770d8c3c24db380463a226d6c48b04c21a5c6294da9800e36960c989c29b431b5436782e5159d3676880802320112a7e0958a9e88d7193c2354d998046402a5a2c1d3168a07726a0c7451a81365615b93609ab30bec17f91bc9a9b194c0784d41852e1b52697c56f1a570bfc5994d0da132030c8ba4d03a1ae030c8d24cf7a26e03148364cf1a1d2031c89b4ce7848e28ca66cd0650186438265dd0e3018e443a656c0071b2a458c2359166993f00747564c9ba29a031483a4c99803e3b8a649c01f1de51166228845898ef007c7924c61803e3a6262fc01f1dfd315e6118f90987b007c73f4c2388622042610c2fb0f75254612c89509837078c5004c15891211e430c4c138a56122499f4c098bce026a5f7c01f1d8d2fb6243933e97cb1634213479d842a1e725e8c00709dd2f3e0118fee976f007c7804bab803e3a024e7c39f091609846298c2f139e01625b3d095018645c23fbc4290fee109a5a3c01f1d152d1615a92a489df05942774b31800e11fc23586171b052c36240816519ad2bfe2758e2b15051bae01186ea8873001c21c4af98046401a2f6c5ed03452bae17f920895b71d1436b4a8f80462a3a56ac701159b0da46114acb856e22fa564c3f7157b14941ec44ef9b2612042774ab5a0d2030c8724aafa23e031c8724aada302030c8534aaba202031c8704aa7818e44b2551d10f018a419a54fc0cb01912a6e83380c321c52a5e6108c2a951f3f3c0618ff8951b11740504a8b8a322c0a543d097018645ca542c3e1150713ac1da4a7fa296031c8774a7da282031c8754a658ac6136a528ca65018a294253ad06f018a4502539d073018643ba535c3cf160529a683780c321d529968318a618256031c5284a5f900213c252bc027221929560138f6494a341c406190ec948b17ac0d14a4382fe0cdc1a0820e947b009c87b4093853a024c5004a31804a3f52515c02721c528860128fc0900f201c2b84a1b981e44421ddc3bb1285286601390ec942f16342144a15804e4422507d06b003e3a6a504c0271d65280614e81c293d70b6415949e9a232279e00f8efc937300844dc49e5804e441a4f1c027222d2786013912093bb1c1c31749d9a3fa463c17d923293ab009c4e9c0211d6527460ef82db03b5273e14389be904b209421349c985f607ea4e2c2bf03bd270e12b8bb7157527061f08ee4937f076c4dec1df05b607ca4dcc0271d61256600f8e84928300847414937804e443a49ac0272231246e27583b69223007c836490b803e43a2483d0fd120b007c76f48ff91c644da47ecf1b11f7007c89a48f380423ada475c5fd0c12123a471c01f1e39237e896801f1e21235e01080271d712346013914e919f009c8a848cd803e3a7242fc01f1e41214689f883f803e3c8a41bc0211d2520b6013906a90570dac0d1482588564e52411c5fd0c0e14ba40ec3a1265a184c297445988b21862408cc570765203e0b880fc8fff00f4220861908e610923fcc429084a176c2d985928fef11f422047ed804e3f623f5c1b5037201b23f3c15d026d17361f085cc8f230cf419d8791071e0cf419d80bf00d91f5e0f583a08fa70cec199839c86f306ac1bc47c98fce01d23d9c2fb0f5f045c14a47a98ad610441e784cc8f4f239c39e47a585821e8e12f81de8f3b2b9460f418b870e0e540f5818a8f270db437f479180ea12f4036444b86ba0e82220c44108951da60ef8c8903b50b7616e81dd05ce4b5216ec2dd25a91b2e1ae86ca8e9b0e0c1c7838d058607cc0ee412f825e1d344df813114e51d3609988fe825f27c45b8812f14d51d2e03a806d08a202fa3a4c4951b051c0e3048dc71b051bee15b82908ddb3f5c375c01f1cf91b8e17d86dd982a0a52365c35f03bd1b1634a869104be1e02352c5bd14951a8e3b7873a8d4307840e1468d96ce29a408589588cb7196c538810912c119e6013865d804239e232dc115021e24d2315c45f1649189e1b581a688ef11dc35486968c4b06dc0da80fa8bf309f405f45f78a460fdc1ec45f5803e329a2f9c1510b2917c612c8be88bdf08f411a83a08b9b0f8c74545a3804e3f8a2ccc027181e3f922cbc1c301270784049454b9926070a2a4c52307b114de2d885b9084d14b623f933e89a7372426944ef997610a2269d30107690a3e15a828e895314649cc444b88961862253c593005111be17f829288d711fc232c3d7267e109445c8428887703ec96b81028873132c1ddc3b70ac60ee6215842686ff192c40e437b835e238a1bcc7890f210dde3c4883e86eb06c4269437386ba0b0a1b8c1ab0f25081e01c89e6824f)))) (q (q (ReplayFast.packedGroup 6 0x3412656c00b0c421acc4e78cad00463fd2656c51b27362cc60118fd301863ff2543c9cf233d201e3538dac8f4338fc15b851b0f4238ac3ec88bf1c791f66005829e8f43146c00586770c8a1884656939b0d6638f2384c64926651ba657f86e90e1204ac3a4800b0fb21b8c3d086490c42467435991168fb31b8c88a47098c16002c0038a9b1cae1924277862125421acc123935a8c17001c23f8cb10ac6182a374c6e90dc6310c88646e9801629a461c829f256519863a88dc71c0d15363a886d482330464178c7490756301c66086050c2614c411342ef9d5e04ce00e8fd882332bfc330854d03761d2477282ef1b1e04643248bd1180e008c80c41198a360adc9798d9701b60a4427382f10e12133415281330fbe007c98e811885df1984772851b056e15343a483ab05de301c59890ef25e60a4406d84e5052e1c1c36988bf0d664aa2177c6611dca0adc2a6840903761d241778c07052a0bf454342ef8a360adc9798d9705224d8406d84e905de1c2426686e9054a172c40387d89dcb19842a687491dca19245e89181257d3b961d58c071dca12048cf4e4f8ca64cc2330c54d15fe19245e88e4f0dc63f6400e86609e43008c61e4e599af233025b8c56b099d2a1e005829f234d198600191731cb1153657f8749180e153443c82f71b0e0eac00180070c9633041148b708a9b15343a48a8701923c84831800b20fe0adc97986e326c21394729866126613c867908ddd0a36365c1768b03099a158c2b48e0725513c860058c431b020adc9b0801f053e3b5a6eec01f1df1360600f8ed4950f04ac0618d811c9a2a1c6cb8d95099e0bb486785631c0d3606005801f18720a7c7544c0780064c3a2a6caff0a992f662c88028976b07a40e84a7387120e4418a820e8a9b15340dd874914e64d3c09586e3019222cc5da8cc10712360416192e2976b359c9a94a738756000c003862314e6192c17b8cc10452361c5b8c60d0c2e1fac5da4a73801629cc37191152226467414f911694e7002c14f8f208a9b1d24001930f15fe15347eb8a728a9b000c003874917ba37745de8c810cee0fb4790812b26ce01ec064831905fe15b45ec82b1158600a45b88adf0abe36fc603897f068e097c168854d03be04741b483670f624e646058a8925fa1b6c2e992cc9e4346945348a9b25660bf42b482049c9f396400e92a09bbb39646218eb68e931d240058dc98c921ef26b4c6b11e411d267278d690e92372404991b70c9636a46ce4d69a6864ce472793791ad11d267278d6900064ce49bd937d0e9237740f48a5a8e930eac649864b198236a430b86050e914df69a19378a6f7002c4874bdd8c8a08a45ee5379803e3cca9b8c5691285393e57f8dc99c9e37249b8537798463e0a660c64b19814dc66b48023003e3a24779864b1b5137263718e4f1b9235a2653c01f194e330473e4e4fa69619246b48e4f0c8e192c62186e3242615b417f93708cc3186c1588ac30cc21b523d7c2ff0f5e4e6a9b8c295022204e2727ce4f269534160038d04a6df11cc23e861908924db62bd84269a0b11ac0118d049c9f4db49b786492672393c0618ed6a6df4db499c8ea90c92393e61c8e4ea6db007c6b449dd852e2774369536b85fa1eea9b4c6e314a14d9e6219148a6cb41e461cc56918724e6a660c003000e08a4660535d8b7a143a9adc1fd05fa4aca9acc64722a1129e1c4860d07220c5425353578c9218640398449049a095405583a10b6a08b43394fd79886450a756cead003a3f5a9a7d34f1a7a030c6ae53538006444469b90f6a69f000c5398d3719b14d165e8801d1fc535a69a2934b02564ce406486491ad2192c371910e9ad31b8c065864b221a35a488b856b190e0bfc3948431083a04da9a2d3452697002c3de5349803a3b029a2d339268a43d4325934321c54d1699c934522a2192c9a1910ea68b030c3258aff20f22a6c9a1c2fd0db94ce60058104a66713ac21c481f903e0822606c00718193c863878f210da216ec287532d9c4e07845004e51890239449cc5323a056133c2b69322a01f001c277900ea6471acc816531ba2461ac43599125224e4c662b6931186022cca807c023201d4c362b68301260f4e640898138a10b008c7e380c31fdd1e563ca84229c27008c7094dc9803e3722681cd03018a031c8424d0d9a1a0314063907ca6034c0406280c721054c068d180c321a94be6240933ea5d31acc8a8514fa29e031483b52e58d66484a722c0071c89316e14880db09ca316a43cc00720b221e456e52d7836e06d407f8d3ca59711940398a5388ba294a916c4e524594b1600f8e8ea58336a48cfc023233d4afe011901ca56f437c06191aca13f45e4061909ea56743d40619078a34f469c06190daa1bb46ac06190dca1df43bc84e52a9a142030c8bd4ad595aa1bf2950cfd501863efa4e7c48b185e273c6d6863707ad48b638386d2a34b43cc0619076a34313a42738498a33f3f440618ffa98b71c1c62d519d8ada34aa6a1c51b159505f63e9817d0a6e03fa656cd43018632b28c0c00317e545ce5f98eae9fcf3f9c00e8ebca1df030c8bb508f8c12180425c908e9dcb001c1eb933f1b06144425c8ee4a11f164c2114ff59f96030c7fa508d87120e44845c315005141fe00f8f28a0cb007c6665063803e3bc2803c023200d416612c865100e5401e7f680c31f85) (ReplayFast.packedGroup 6 0x2a6c7728e571a6a09642f880c3042234f472a4ee5981a0a5c9a591a50a2e22fc3af806109920a34393870709ca2b6a72ac30906fd39160138d049b8f007c7654d05834a0814682801f1d96030c74e4117822e4d82682d0e9018641b2653c0211dd108166828205224e1b8c6534d898ac61f02682c027194e08140d286e3247d329e1028ca71b8e445a653cdc71a0a192c1028d89194d371e0138d05840a06949048205034a44fc10281a50256001c01190450c962fa2102cd05040a12a400593990a2e44943de87a90c924472102c6e3040936b60108eae840b391468282ff0ada08146d68dc7222939160138d049b5b15b417f820509960a542728d41004a0ad43588abb1fd1356e9b9874e9a0b34140d28dac9a0b34146ad8e449c9b442c725c01f1ddd3916371856d034a002c88584cf121e481a682c1a51a0a36b66ad91e9261a446a682cd5b1b5a0694682856d034a000c6cc8e45261a2fcc87e4e45a40e371e3588dc7099536b66ad81a51b5a38fe371910a9b5b06946ad8d050ada36646d6930d240d36b66ad81a51a0a15b43588dad099538f6358870f0d9d38ae35892d29c271ac46a04dc789ca35066a082929b5b13942cb8d419a821ca26cccb33099e44ea6adcd5b025634d6325800715ba17c412c8d350421356e325856d034a002c6ad911b099e1ef491e4d5b834a04ac325800b000e1ef46cc8be984ae2fa46ad42459576389c1228c8881bb037414a4da9a046008c88d4d9d9dfe007c88d4d89800e362412b8be89b3315b46c6913b233a44f26c6c4cf0046410a6c4c12b1ab71e6455d8d3586ba0c52699c6090d5d341617f830123d129ce3258007198208a453943cd879a1322653c0251fd5324e013911c98b715b42b5926e982f009c8cc4c0788be305a5e8c56d24dd2d1628b9398834b13140d24b318ea219b2551c75f0e4906960d281191546192c6d48fdb003a3ac2556c64b045a0c141074aa38c9636a40118baa94fb007c78548798eb619d2305c23b158506960d281190c1621e48f58649201d182e08c81a510f229f4305864917a20464011800b0c9218843de93228c17182c28d924526724c3492347c98f82113411d87c91bc129f643c81a5023229f254fc5e50ef92a3e324936e94fb2bfc556864917a24212473c6b10e1e2b3243cc11918862bfc61c87d91ca9182e9cc87d9248d0bc6245839f18a609841eb855108ee101a0d2c119034a0bc457f91070c1644723c2c38711cd182e324800b0c424c6c55a42f182322bfc17844398982101a178cc431569069657f8119156a182c621911c82330694049843902320bc221cc1a5012610e408c8c9308720464005829f26f910e621c8a9f03491d2600e8ee2887304643a4910f1556301c08c80031d7229fc1f68439168a07840f28de3076618bc6c384e508561c1c3ec87850ce2084c11d8879268a29f243cc43103f60bf47db47858c361b4c14b829305fa4d6221cc11900063ae41f68b45003a07847f1862d0d3636b20d2c785023210e40d2800b0c9636a443c82b7052a008c17f838b20ad21e66d481190e92008c82a42f18c9636a41788d9c8f0b046421c81a50c9636a47094439834a1d2408c84390dc6485c15b829505fe1f6490c44398232343408c8749260206946ca87d91a0506960058119034a192c3108749229e21e464d843914ea2944530800725d21c6c17f8b332596158c846443994a234bc97441a582322a8c08c936883230dbc3c2418fa57a19ca08ccaff034a063c08c81910c9636a421c851b2732008c28a87d3803e3a4228ac00b266110e63a480230fa615b417f8da910f2001c6998d351a624174039824118864134232845d08e611f421c905b0996165c27484e727321ca4341851515b21a7456047d39b52008c3ec906083231d2443c81910fa60adc28d864b1b5222fc54747d38e92192c96044398c96001c3e9843903ba4d5c30c82df1bd214dc3ac86d68f431a7434f87630ec2126221cc0070c96119423e8473087106460c8864b1b522cc208cc1190e921e846538c5b195b146c9cc4c5b8c96316a653c119194e192c6d480232019329e01186551b52329a62dcda91b311e863258da9200d063e57f818e88731f4c38983f70c81063e0d28191031e1d2408c84390c961e848ce8da918073b0400e8fea8f431d243258da910f23f9a0c8c00b0715063e3a487a10fb2046421c864b1b523fa40958879000e45546c58d891b1a456403982ff0ada09045ed91471c8a1174239847d252a0ad40ee87d322a6132c2cb84e909ce04e434182990536063c0c8869d0d3e12623e9c0070c9601cc12a824d03da4d5c1d087131b9a1f4c543c75b0dad1e863258da902323ab221cc007234a336432587d9256621e472b8c0d052e30e453484392596139496b41a595fe0692374c00b1ab5069637481a50e921b8c543851b2732008c3ec901f18861e849094a87988648443248bd1257d1e863248bd0834b1ba408c87490f42069454390ef213e0adc28d87d9117e4aa2543c00b150e18846018bd10d66467c6ca8b309807002c54386210d66316c28d8cad099e36547298c0304264c4c408842b081619c434d8682950f192430d8647150e316a656ce4b2736437262dce4d18724ada543d2f3056e146c62d41a582321d2432281a50c8a32b454341a58016001c5e881a50186)) (q (ReplayFast.packedGroup 6 0x103469484611c4504360eb83b3183e043249cc4090c0a185c1cd8389091e24e41328c4e89b337cc31084090be6045c26c87379c3e008466845f38c0a06cc0da83910c1a0e2471787370d760c4c2f947378c0a06cc0da860d0b22163c39b81509c5f184c30281b30722185c1c48029040e0c426f9c3a501d2003408b84d9023237ca26cc39107121362284c391071214241d280e9001a045c71784d9818e136470bc311005114266668e1707c60eca281c5030a121862989c1e703b91f962f18530825304a438c47e18fca1f82987d30303be0dac1d0530d8032469c5ad81d4a607077413d81dea603191c6de52f5850e0302977c4b307a61012974c30125cb0bf48ae45bb8a9e16ec30c52d7807200f42ca52d38962464622d85bf0cdd226e2d685a911352f46969919117a249a2969c80924ee15bc8c948098ad615a48cd4157874e055a2b8c80b101215c240dc75110354b2e1d3861d074619bc33985c10976116a960c0c900191c369ba870c908b0d941ae8844a57f12f433852bd875a462a95bc34104114ace19e8184a55313e48a9444b85b2112a631c25118c54a863a886471c0e1cf42ef85b10b2103ee07d81010b7a060a346cf2b003e452232dc65b0d194a662d885df0c314a5e7fb90470ade415a8c5d18b24db49b42b5856d24c149b6931856f24b5462e8c7918d0ad2462a912c65117c21a4a8b2d22522d645942b49162a44b4bd42b7856d23b538d671a8496a34f00640e942218092195c1104c7f8c9631fa8d2c5b3082616528cfc0490cae08328cec5b30b2933f667e8532948b0264522809c908b192c10844c389861aba3f1c7e31089454e35a84e0a29f0d9413f83a0a1df1ad427d84de8d47193435150dd8b62153c2ed8618a13f4bac31f508f8da61b3c19f82b29fcf3f9c98f508d897e19b24f5c33313d5418616c82df0da13f9e1e388b909c13d1622983c6831f13940c74c4ba63e0f0c2a78c4a8c770fd494b863a9bf305442f081589b4b111c1e14d8d8562074a127c03f049d0dde2e883768af700e42bd4d05802234126bbc4b3211d2a3e0238a8e86e31e241b84d4d874e3532553caa721cd10763c5841c974f01045d34aad807237e21a6c64906991fde35a8d768613011c1844205808e08122c1c045155901c622680710f8115ee2bd85830fed1ffe0b881508af71fdc2bd87fe97d30e9c98147af8082003430e8da4834b009c0d24245874a4a620d2c245034a310c3d78be90dc61c6c9728e58995b1acc72c47af9b1a2fa43719213195a1eba6c6cfd700462fa46c686e3202936360958c1319b2068c5f4812b0632131403d8d8d0dc6484a6c6c56d05fe4e640898a8897d32eec1cc8be89387064c02089c297d304ac5f48023209a32b48274be98c962fa25ddc3a510312dc62ff85908f670cd418841a5977606943d982ed05fe0bec5b880231b192dc65b89206834b2eec122906124da008c81e81a51b1e47fa0d2c65503492eee0118bba8e771d4439d4e4f88623e925ddcbbb1c9e1ecc17d8e4a9c9f2eec12286e323fd2eee1228bbb0f660bb417f8d8d9b1a19543cc856b081e1fc42188f449b1b04ac3258fe6977707d481e8041156a2e9a3d9c56b0272044c26642459a6a09140118e45258a146c9cc801f1d22194c5dd424580460e9c7278d35048a363469a87b29b1b0e9c903851b2732393c9044245874e195c1228d8d266241123d9c2fb0f66365c9cc92808223044414a50859d3a005476f4ba784ae064c4e28ba6a0c3316c267926c9b1b15b46c647d79c4e064c66c81ed0fad417617682088f5f48943d79210a01f095c0c980410c9601ca803c3a71c9d3fd615a92ac9fcf2fa482240eb807603aa7ebc6b71cb13d3696a860703053b9601189589cb30e949704e57800a34da5d3ce2704ae33645d34e558ca60e9c97347c783d21f1a523c1db04fe291a722c64909dd38a61d393409a6b0e9c6e44d1b89020f5a5f4c04117d113be02184ee8e731ac439c4c0d88be132468d83ad08192f963a892ee977f00747654a179e9a030c7ab47c98006001c3e447098caa1d4411786728be315ac4a141bf832606fa28ac4290e621a42184c65317c908163298a16822f045c3238515022d06963cc82ed1b2d045e102811706124acc0d28a9b227d0c260138117034a20fa08bc117061217c49b8870922390c2618485f1153713ac1e643098612045c2f881a50c924dc489a430995360c2417e81170be2000c9b88293052e0a745df90fe86132a6c08b85f109d60c2460681170be213ac6638e5921fd0c2654d81170be213ac1848c0d998e4432184c3090be12a6e99985f086130a7460641178be213ac69f8117061217c427581a50c92331c91a41178be24d8c08b47018a9e1c0208bc5f106122a6c27581169a0b074c0ea81e704613366160825d03bd322600f8f1a956b192c32491fe95370694325864926e247fa184c3090be213ac69f81a518bd0c2601385f109d60c2408bc11709910c262f884eb034a4d2c54d830925e6481c7148cc0861346cc8eb8309056e146c45f91d49537069414e8c0d05220adc90345f18be208147229343156929ce3c4878b0e4d17c610285f11c8a192c54d4309800e34d456e82590422076c1848c888be3341410285f1004e2a6c66c8a731982030c69e45f18be208147228ab48be3341410280071c8a) (q (ReplayFast.packedGroup 6 0x35b404084a709f614c40b78d3d175e357418a8d610566057c14e889a8103052c03f83a701661b6c040414b837206cc35a86b309ae028a03fc07f12321ad4359814a80ff00ac67584d91ae219241d3842b112a109c2b185f31a0e121403f86208be721dc26c842b005633ac6b88649084e158c44a847f01d201fe6c281b3036a1ac435a86b31b1601fc6c8815105da2cca298c0c70be5136649c84d91af2059429848c5842a07e226bc4d7031a341a015c1b9036a013421b803d1ae232cc462802b11dd23160dc81b5118923be6ba8165122d136620484d900d223bc478829f0fd7002400287ea91e323bc26c840900d2185c30686470ea219cc5fa845a91df13641c8838913660c4c01444d991de364420785630ade15a46ae8d7d018e1362477c1931a0e103423083991ae914c62988d74894f0314253489588624d546bc46db836606d402386db02a517ce0d981b5112908be11785f2918b01bc02e87ea805735c40158cb2913706d401489f10b0e35b417f8d90912b1624023815290ef00946ba4861832624e240ec0231a2d1b6e2c4858d014500ae3098617079200aa347c2150f3500ae1ff802a8a130e441c4858700520c442848b3c8cfb08545ae4663807e2cf2284c3910712011c024831089b306cc0da804502a5129e0da81b709fa2cea251c44507850dc61df84e0859701fc3858e5517b10206040807e829701fc02280a380fe06cc0da839107123384189804702a102065fa838b0ca62f6203fc605094d01a6051850900d201fc040868f1b8901fe0a585090c0a185c24880690146276c03f8c4f059601a40518ce106971ae43f442cb8c0a06cc0da860d0012002c1d4858f02a501fe3098617080a1b641cb81b9036606d41c8860d07360e2438d834b0ede0b2c00283a300160ea426c850f00fe2074334888f108e214c43088911132224c44d84a30a760dc20a5c5090c0a185c248806901461a3c6e28d290d4e0b2a034c39b0712181430b8509091e052c13280a313b6184c80284050d5e1a3c33e86210db61e0c331932f00fe01a46908d2d1a1e251233ec61707361abc3098405074601fc4478877112a01a433e8d2c8db7028c34792e08297028c0dc81b30136052c01f86a3820a313a284c50901461a3c1d287e88a13028c3518529267e1a3c4ed86050c2e12542849005012a3964694450981461a8c294933f0d1e0e9430982270a124b8462746a381460e9434792e119c11a3e35c86b719c114264ed80190c0a185c9538b3d1b8a1252051c1b9036606d405185090d1e313c01f80c70136054c22e8563082206cc0da80a30d1e313c01f8509018e054417681b9013209040fe8dd88d1f1424312c6bb0beb0ea497045098146276c1cb838919c22f6401f8081074a0b0c0ee81c90fb20032123c467048e2b5a121c01f1ae901fe6f5807f1c01028e0518d29072e0e6c1c482c30486077c5de82648487084c12182410a12009c298c021196514260fc8dd48147028c68380a309af007465940a3872e0e2416186a30012276c309860507360e240518509056e008c68e81df0bea099426b85308a13007c66e44d789ae007c65f44d7852a0bb417e80290a12135c96745f5856e001c00082130c260e5c1cd8389036e077c99f81dd0482099434781c703d2189438c85f503f2351408d8cbe8beb25cc4b786db12ed028e3098605037206cc30b83c9092214d42fa80a308c238e415b851f11e1028e3098605079214d40dc81b7127629e45638cdd1b6e00e468080a3118a04244774deb80fe38241f38cc49b8b00243f44d29989e2cf4670c605072218341c483130b1e00a25ecc605072218341c48bd8967b06cc0da83910712031c37c8b3c93b70e441cd823f13b629b42f94a79831224ee0d9893b14f129b60dc81b5000e29b22f9c9db07360e4411f81b9036a17cc03780090072313c3238ce10c41343e22f84671a39338662786050c1a1aec2c88e2e8be700141cd8391047e00042f981b3036a0e249708b3d189d3356002862099a341946bc4c4f8c0a18342ca873693b701741cd8391047e115c4ed8cc4861f18140d981b50c1a054c0a8830f0b1d276e02e8391073608fc22b89da97b30c445ec405d80ba298e0dc85158366063428a89399966245e00e8d068a2b06e40d9818d0a291a8e00f8cc28a2b008c2fa42d58c2e183416a44178d6e1a8a02ec3ab036606d41c886170c1a0e2402e845b0a2a104c20b8029122e054c1884917822e245c0638d7d003e334248bc02907220e241884515837206cc28a8007013623a653188d9803a008c659451591b200041cd839100ba08fc0e486690cc6183430b83ab08b606e40d9809b074e18141cd83890c4207740ed82650d22145437b878091b3183430b83ab00ba116c1d38391071200340ab841b1c2d01a60dc81b300d11cde014839107120c4a284cce1003e364226cc2b10c49043608b873680ff37ac66a83e31c4501a6990806911d2021446c4069837206cc48b405d80ba01a403f842b089a198c284407f8756084c21586170c1a102422d823b045e198c334806900ba37cc03f8dc501024a6c68740818c0a06e40d986170132026c130848e80ff37cc02681b90366136449c807f04c2026203fc6770c2e0eac30983ff081218140dc81b309221a54086863f189e21844238895111e020403f4c4f9bd6) (ReplayFast.packedGroup 6 0xccc1af8164836f0964328821115ba0d740db4059891601641cf48318032076c0ee91a7103b07442c3c3650b0d203602283a08fe71a9c5e9419595720b5c0ca84a284b74aec26c825a8fe312dc97a47eb8a564cfa39bc4b921191c8676f89c11db91c3617f82fb1df51be636f8efd1dfe0f8478246df989a0f9c1f692268db744a489c83ed1d691b0685890bd20da42940d290808d47009c88a447188ae0f1a168c0d1024109b6168870d04d9102e24e840b08e1198e3298f9305f63de2329c30105fa3dca30cc5c7098e14ec52f880c89fb15044054029818a005c27e80288c2f4cfc70685dd02dd184e00492ce8c1b054c19b83128b87170c1a1818087f312c41fc83c28c0b1ad427d80288bdf11845f840298052137a2ddc88d0c4100a60148fe68b0f00a46e8457b8052312a281c0290a0514c601485ba8a2b00a48a7422180520882284c0292531136601490dc889700a422544d780524c3226ac0291c69129e014930e88d700a42bd44658052395a22cc0291a0911060148458886f00a469b43a1805241621cdc029151d0e5e0148cc0849f00a412740eb805203aa1c8c02908c90e260148c1486ff00a42204371805211aa187c0290bdd0be60148e1a816300a405841278052049a16ac0291b7108c60148230859700a46df4283805222e213bc02919b507fe01481fe848700a45ad422f805209da103c02919ad06e601482f880e700a403941b780520dfa02bc02900ad06d601489ec836700a44ef41a9805220c20cac02913ad064e01487f282df00a430c416580520e820a7c029088a0f1c1e0800107e60fc41f7834d08d60b5c30c85b50cda19cc0a5c28518d104462408ab8821b010c0ca406580ca0a0a034cc7318ea1c7c5fc405380860d32015c03f033a4c9a014c053036a06e40158437005200e4009806d0a2a01a2015c029021a00aa02ac3a30f7900ae02a842b00a600ac0dc81b3003e23a404d845d088a1034666410d807e23a202aca630056007c661802b003e00a40d981b500aa0554176810d00d2328408884d8821b00a4184873700ab158c121805511d200a401f802b037206cc00f809b08ba104466640f1888a2ae400083c2805300a4121405d8c8e33a2014c391071201740148a630621017602983a30c0a183402e80550b2a03c42c8405d871201741cb82c30c3604340b280b30c9e4cac0ef410d8c0a183436f40ab888a192433640a380060dc202ec053074618141c8860d07120b2c35c80a301661c2c02e40a380a60e8c16586b90c42192402983a30d4501762ca908a80a7014c121805582ca23a2029c60d0c2e014c22d805d0072028c02a8a63036606d40a883910712052c189405d94c6185c306805308b6313c32380ab00ba04320a5c6170c1a014c32380ab00ba116c086c7eb2661028e02986130c0a06e40d981b50c2e183422d80a3040e000c98a40ab8a6200aa051c2d500d101560dc81b50006053c98a87f100d1014e01580a302de028c25380a3005606e40da81b711b234640c9806900ee02ac67a81070d82014c02880551179014e0dc81b5036e1b0448f8053117502ae05181b9036a01dc26c8cf4814700ac01180a3021a0c2401580ab1a16059439040ab8156028c086802b0296010c284830f1a49052e01580a3021a06a40a58d2502ca08ba0a5c10d005606940a5802b034a0e6c28c8dec8737043405186531686109a055c0a3021a0c2401580ab0326161c46c8d251a160c3e0d28d16821b00ac0dc81b509ae198c1878ced00ee0434034430f8cc6028c1cb81b3036a0e441cd83890db6011418786f914da135236dc66300d206e40da80771be10c3e0d981b5008a1be418746638cc610c46684663805623a40c980690d82041c26cc66309b11b060da81b7125206e40db8947009e230a33dc21317c9198e0dc81b3036a198c4e3804f11b5198e0dc81b3036a015402988ca89af33440dc88e9032604ac0d983910712135c04d845d0822158c70b44d7814623a40c980690056007c01386170736000426b8bb519920bc435792ec89af06e40da88e9032601a403b802b003e328465f8cb90862085426b45f3808635aa298c01f198913660dc81b3036a29644dd805111a9135e01581b3036e19ea121c02b004e090c66444d5822e33ea253c02b02ca129a0a5c1651a2d028e53180a2821b064c0118d0a81c708544e440a381c6028c670802b0296059408684a7804e3802117c0271c3d052e015814b02df008c68c414b8056045c6fd40e387220e241898029005618140d981b50c1a038c0a581510db6198c96b816f103a01a4015822f00463442117c02b045e008c69c422f837206d417e88d91a3234842188afd0d8223d20b7c02b004633920a5c081189d038e0038d2901031ad41d480e280571364215802b000e29b467588611ace02046b88431022e35e46be81a90d6a14c43248d911aba35b421383010ac613546a0408189b210ac01580031afe35f41e384e5010221841c883890192132c2b1802906260c240348be4810300ac00184d9085603146be81171ae214341e3402b8056020449c402b805635e426c842b037206d46b8843119d601dc11d822e810300ac0c983a309b210ac30281b90366185c0348be5189e338401f84fb0fee0f0404d83d3091e01fe35a87e8805701fc0158ceb09b210ac1cb83910712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x256c3b689668b8b0ca42e245fb83e61e8c16545c5859e037a2d7c9f9145228fc49685ab143d16b65178933144a27fc52785ab875a2232121c4a5048510d65ce8b6f13f225845bb871f019e230a1bac0d301210d5e1ab83750b4e16a4516437586ae289c2d78c4086af16942d585ad14710a864ca84a5131500c62e885d9127e29c454c88dd139a2a5401888f084870eb421a422d837a187c36a828905421abc17481bd0ab21c641ab83750bfa16c42e282e90012002c38c85fb0f4a0ba438c8417042607841658165048608b40e0885a8bf70d9c12181590345171614486af05d2156438c85c506ea0ea430f83a510461c12248c3a5074e023424845c58de21a240ef41b7836e08fa1bac2e905121abc15085590e320dd40b745bb9bc207ca1bac28905d20dd4217c23903e50dd6144816504be1dec30f88290bc60b04382435786821e940b242a1800a0a241748c9084c7214c20e8896837b06f419c826305d20a24365816484c706f419c81dd05be14540ed41bd86ae06f43ac816e837b0d5c1ba87190cb20e8c33286c7037a16ec004861d0cce083c13186c9000a07541d282a10de60ad437886f90b8a10bc39045c58b8a0e8c30f861d0e2e3bb414a936105f63c642fd8ec88e2f0e8c1d281e307ce21bc434886d1bfe380c14e85428df33c4c01092528bf716143a1437586ae16ec66741bd86ae16ec667837506ae1d640b787510eb61abc32c86c904c616ec33381bd000a07541d4800b001218741d387190bf61dec379851506ce1a642ee815b22ca227c1d688aa8de70d5c0ee85bb85d20a2438c85fb0d5e097c38b81de837b16ec37981bd10fe0eb443e46f390ea0eb443945bb90de0eb4436442f87460e941f383ed23910e5600580091bf10b363b887750e320e5435742a187460e9437c42638cb20e941d1835707fa1b2443d888704c62204146831f0d8e224415082e9051217ec3d186ae85430e941d183fd10f6220416383a90c3e001430e83a703a621ac33286670eb216ec438816f037a17148df8dc1054247148e18dc309ce1f7421742638cb20e941d1835707fa1b2443d8887063e0b7c99b86c70de21bcc448889911260d3c29d871704c60b341bac27f03b50b3632c86c910f61c5c43582cd0de6224c37888990ba21b6435786670cee21c496680e7037a2104065933484c70e941d183fd10d622643c4861d109603441ba88470516130c05f85fb04c61d6434c848d02dd1c5e16f8289058217ea1abc3570e2e1b2432c80050512199c648c1d503e50d5e38b81dd03b609fc1b285fa810b0d5c04245fb8eb605922a3c7890baa17ea168c54705a1150e25285a50a8531a63c483592759313e3c48e5a85d715841758718989b26e491b4c4b835a26144d3898f12fa12943c485d10b5a0d3c99d476d8f121744252933a8d7b0d543b646598cb21af43104c15803210da297c6010c1e14ba21ec43d02dd1536359854c97f300042ee85e101412fd63ad86cf1bca1b5a39dc6b30c8e1cea5ecc4fb22a52f4e2398d2680a7014c02182f908ea2ae25dec3330d964c0c5b04a9182e22a4227bc52709ee05ba5b0cde902c92d7630d86d2896712cc260809a8af739fc0118eae87f30f641eb83f90af51f961ec87e507ad189e2f580970c4d028e27d86b50782028c98f4b5b8b7205ba59ecb3d1ac9023e25b808e967b007c65e4b3b9fea077240ec1dd03a620740ed4afd99b24c0c0b24adf8bb616521b5c86106d60542563ce891cf23a040d28e7a8b8701dc339933d0b852afe20192bf017d2a3e35d83a9259d29e600f8ec89463009c5184a6d9b8e43a2531c60f2609096e99f8d2704b5297e2948a5b89c6137c410d33f1c1a17742d88dcd02dd2016164810f02391fbe32588208a830d7c12144fd835e13f2225c333089514862e78541035e127c1e587ef100a148213ac0cd06520cb413a816a94b31774258816e8af7178c2bd473188ca1882380c35d03aa074c16d82428d2f156438040a5814a349a2fcccf91a460fcc2f187308917056c0a983371945023e04785f880b3122c02c81250d2d27b62338aec93bf00546c649db808a275e325822914b6083c10681d5191609ec43049c7888a44b2398c01707864c7c258850284ef0f5c1ec84b104ed15e62bc873102de12fc34849c18ce219cc3ad867e937702643f880a092ef25dc1f08ed092ef32448ca497382a62d840ac496f87c20fb478e494789fe4ca24a2c36f0bd919fe14482db02c901f6191812d021601f2326c76f0c9a1a4a0ccc789063e1c8c72d40858bb2021433f8198892f183c2a983d9092d24ee1c1838f04c924e635a8d7a8f030db43c046539ee2194c7bc44dd89ee0f0426e86070bfa0f4c6bd86b90a6913766b184dc923f108c00083c6922f10141e046138c260dc247ac35d0485219619c816490b7002c004815107520e9c8b2888910ca216c096916b25ca456a478c051019a397a477c337028a060c0c08b4100f6190e35a84ff0c850df6198837c91d3175446dc49f1025059e0d685af1582059a46cc2890c6e31a22a1c543075a4c2246ac63315bd232e92c82fd23e5230e1d690b8917b1c4c0b748bb82a20554023858e91730bac2b092d4913716e425c816e80cb12f403248958ba6045403e488d95b203442d38abf10690b4616782d090ef18e438c86b10da916862d0874e90c3) (ReplayFast.packedGroup 6 0xf6c627883b00d20df44808a36817702ec58b8327172902ee197832b15e102e605d81af017102ee4d380bb134902e60668b1918f62e5c5a7878b0b420b3c134883b01720f6a066c5c705121abc33b80bb162e2e545a682cf06b209a40cc837317f502ee2e382890d5e19dc38e85a1105e4bf43b580b9868e0b0a048cc6f16262e4463889a1169231b419781af059e0d6413485cb0e3a313a03ec5ff0c0e229a027c2890d5e04c40ef8b3504be059402781f280cf0f2c24f846c809f0c7462983d90c8a19cc33b8b1d03aa378405c800108b610a40d38593025602ec0698337009e31bc4d08a35019a0242027c6c7024201f44c2892b00ce252446383cb009e3e8a069c6c701a6269c4d289851342019c4be89990e3e0f2c94040d380fa31bc6388bf715422f0c38f8109051a449a03ec0d3024201f45828bb11852037c4814121961631444868bb901bf09bc1bb40d38216043c53d40bb96ea2e445c4865b00fb0f2c36d405185d201f2018c22d05121abc1748051006214e403ec90f0e310146174890f11a900c61448669045a1abc17481bd0062037c36a854d0d621ad438c8acf0c0e17fc17580bb01a603fc1ab8051172a2dfc4af8b75172227dc3c583310e9e06bc2528839102617442e78b970d0e2e22028c2890cd21abc097813100a2269c4d28985125626844c7897d0f121c7c2e884a502cd0146144866906ae0f04357867702820c7c0908c41184e31ec51c8c6f094a1e241a786e10ba203344198bc500fa013402881d7154a244c414808d0179048618f82cf0e9e20bc41a92fd0f6a1f740ae8c71146a309438f80cd21b642e41f6812082bb057451d834f0e3e17443b5415d863e0b3c066832d01220a8c28d82ff21ad05061ab8a1117fa2f8c5fb8bfb17ae0ca43c485d10e9e12949b984fc82631a2467181de825f19a41e086450cee04bc343816119c61c842c781550ee204c40668a071472272c5088827146d04c64d2893d12fa25b441389a2825f19a4097892b18962682097c66906ae0f040d7812f019a42dc86f90d9215a04c40a08c7b17fa0bfc0484141819a06bc0a0871f05fe309c1f685c482832f8c5fb876d17ad04c632c82f503ae2ff41ac8b2e825f28ec332834f1421037e35f87e881a70ba40694067934e2684370896c80630a2433486af0c8a0ba40de84e50daa0f042a686b10d6a0bac38c8acf0c0e17fc01880bb00ce034e47a854103bd02ee1a085bb030606140618101000200540db406789ca0a2407f835700ce02ec09780d312f626541ba812b0262164c4c940d38176139407f8357025e05040698329059e02fc0ae8be701be04ac0988593188d037e60c80df07da0f8c1ec90be8283264405f8c44825f034c194812f017e05046008c2d075a13cc85c816b214505060698329035a05045ef81a109e2435c854816b90060bfc3e2816a8343131c28d8c3104ea04ac2c9415d81a613cc85a88030a361ee41964141894a0502097c0d3035a04bc150898b135605061d68d492612144c85a412f81a606b43c5837506fa107409588350b26200427983ad0866261c30c8988817706b42728357017625744b2895b12c21e2c1be84a5075a20d441c88131002144c27640bb89ca0d5c07f80cf017605740a0812f01222dbc09581310b262e620aecb8716da2e140b08091025a29ba097c4e501fe05041be8091106a04ac400859309e613c409783ad098e05846194141974a2dec0b08ce3075a196c83540bb819e06b427283570f1202ec5c28b7b173617442a140bb8f121d7406784e501fe0df4048841d106a4dcc09588010b2613cc27880bb086a10cc2e884fc81772e0c2638b8080cf13941ab82890b5e019c67185ad0f12174405d89f513fa27cc49089f1094a0c946ad84fc81771e2405d81af01a202fc5168543144502fe06882cf15b20cac41a87dd03e606ec15240bb8f1213941ab8929124e24c449284a5075a2b6438f8e111581019e2d784e501fe019c37085ad0d0e05841ea87210b1e05543a180bb125e24c448e8827124902ee08780d120da145c8384067940a280c4918a0b0b5627ba018c2e9051200c41a382cb03e500c617481bd0512139436a86b10e3217fc3038acf05d61ad42a6822d0bf6019c6718031068216ec0c14031837a0a2427286d50d620ba456785fb0a9a1c642ff86070d6a08b417580670b2623d433483c10d5e1914018842f02ca0d9c0ae87748063139407f86f90cee10242f9842111ee02ec23f8717034200c2033c8f5051219a427286af0c8a19dc3bd858f0be61c840238b350d0e11fc10882c30b1e011c20488f509ca0e0c1b380bf0282019c11f818503920402033c067001902fe27280ff06ae22ec38b8003017e292c018c61f0b5a00c4966884126e61fd412180d115b224c2121c9f5048627ca30fc1ad01a6033c30f89608ef71dec1b382c28ef705543bd83410b7606122fdc2e90bf51dee06181010002056a3bac4e501fe1dc43a180d1125e24a495e89268e8727d44fd92bd13e50576272815d01fe05543b880d3019e1d0a3b8d0b721aa42b483b81a521051d0e4ae8963257a256a390c421084a011c2c945fb851217ec3574717a18600947e846f98b3a169c2d28c468de7172c2e88c7c8d8f06ac0d7893c8ccb289c51a8a3b0eda287232cc65906920d3c5e3465997fa0d545d4461f92ba)) (q (ReplayFast.packedGroup 6 0x4fe172877306da1c64301909e8263191c3a886b3050a06cc0b287410e7a1ddc3bc87730afa04bc30786ad0e3104be45e86ae8243215c42e885910a621543c585a70e8e173c24f8ac081a7191c3a886b30e7a1cec2d985e1029a1642031c0630c8e1d4435980d30e7a2b4c39d40d380c60a7c00486470ea219bc35986cf0a9a0b940b18945027e034c0d9827f1c85034e2a680630d661d44367813f17ca191c33784bb053e0e9c1d1875308b600144a28741027a034c98a808b03bd034e17286470ea21acc069836702421cf2031c6b30ea21b3c323866f0a9a0b9403180d30e7a0da4090c6f10585034e199835d0a2a19fc0ed40d18aa6034439d86ef11c103462d985db02dd018e2a686b30ea21b3c1728be50c8e19bc14f806302120342031c3a9074a0e9c25d86470ea21acc09080630e7a04bc2ee80d3091e1aac0d9412f8012028404d827d10c1018e25d83a7074616cc22d83a9001600240b185df0e6a026c2c8806302a10486004873b1c0e058c19983630142026c13e816482130ea41d285330aa638b4377873a81a32f9432387510cde12ec35986cf0212034471e86a70e2619842d9816e81a32f9432387510cde12ec359854d01a20a243578bbd03be1a2439e40d1853e00140e880d0821f15741fe40d1853e0ea41d1800500120e9c5f286470ea219bc25d86b30d9e153417288b9080603442d9845b0b221e4405382b281a30a7c005800500122f9432387510cde12ec35986cf0a9a0b9439d8e0706660d8c159816501fa1aac965817101a104265f286470ea219bc25d86b30d9e1534172810f0bfe04243828718821f191c3a8866f0d661b3c31a81dc821317fc16640df8f0a1aba069c5b30bba4bea068c6af070e229418840cd8c8e335205fc2c1057e059205ec04306e102ee58680490c922f4c16b834d1572053c4a885b109a900f601e80110f92003205cc3a502320032053c171262902462c48047077a108c30d847d08e6138427189730a9e16f40b7408d87e60fe203ec75107862f940a5866c80d31d443374067813620ac04e405187520d2a027c00700021812018c2890d5e08b4028855d0ac215642a985390bfe00c4322867705d206f438886d50a9a19cc35a8131009e019c034809112c2261c4d58ad90b4e20bc41c92fd014e2cd403e8953011a26a2053c7890d32266c12f826111d206ac0d3893e81230a2403486450ce614e42ff86070cee024458d8b9b185a0c9c06880a70d3231640eb825f1792059405c859d0b5231f451f859311de04f40b98c0115520a34084906881730d5424f85d5059e06bc3c488e90a8e4cec3ef87b905460adc08e40a7859e034419381af0f1214e459a807d16a231f4379835904d216741ed83810932200c3db84f307d60b42048c1af0f1214e414485a7017e2bcc5bb832f0f8620bc41c92fd11d22e2c59a807d16522e64046c3590b961c743b54069990a2e7405f89ac80cf06f4174822d00620a2435780510aa615642b0855d0e22013c2ff854d0daa04c41ec86b50a72181c33b87070d3601a459a81d704be09840b2831d011a029c04880b9017630ec6478ba518d6163c06885cf0812019c40240bb835e1e2c2d387c3017e02ec41c8b8f0b9e236a05ccb6b017e2f52048c165063a174404880bd019a2da405c8bc1179a0344167858f023a1024033c7b10ff6019a066c789035e169c3e180bf107223a45b240bd976602fc5b140918dc20d54164810f01221f8c15e40a7814e02f44b4898b012220f43e140bd8ba202f441787c312ea26bc048858f108610243fe8067133902f62e892fd0ff602444b589710796127c2c7840908d9029e4d889b70176267c2c785a70e9e173c1e5849f081220bc3fd846c81231b8435e408d82ca0c742ce84c7011a02443c480a7131625d44ce86e1079649d2053c0b9014e2dec2908b8c8173042c08781a7150102465ea8ba5136e043c053408d8b8e131c2ce81e10f16168441a883926e6200427680b9017602f440984fd1c3a0f2c4cf40698c8a19cc29c85ff0cee078441481df00fa01a42ce84c70b8e0244046878b0b4220d441c880109da02e405d80bd102625bc72040bd87be0fa493840bb96fa02fc4c640b98f16171c38e8e4924ee4a3440983e50c610236263859d011a2dec5d289650f1206bc05d890101fe205c05c40bb965a2bdc10580bb16e5023604884c70b3a0234161835d06ce082c05e81af01a20b3c05384f10216200455b8a6704d231a205ec9b712ae260405dc1f70e46486205cc61921a20f9485e40a781a20b3c27880a702390236263859d129a2c9c58381af01a20b3c3c4861909e212b440188e50f721f2c52e8367011a069a048c31d02ca0d7404880b9064e0c7c58040b981222bdc1908b7281230cbc195832515dd01a60348091065e0cac57a4091963e0c9c5cf4069856a01a440a8b55135e323c58f8b9f06b209a40d782cf0f12124c9d6821b0fba092415181f7052901a629c878b0b4e1d3c417937325fa086c0348b7912c62cac5d08af5035e0d6413485d11016092c256807911da298c22680bc80d302fc4aa89b112960d6413485d10ed6092438f81f512fe0c64480812b06ea24ba027c2890d5e17fc2a686d502621ad432286730c0e19dc02781d7105201f404880bb01722c544d18c73172631d45a581af0f160b3c2e8835904d2) (q (ReplayFast.packedGroup 6 0xf5c327842107ba10ac1d98188863b107c1b88047031210d429685db0b2618241d5847f07ae15440aec15d080d062621a818885d715fc17541898312107c23f864f063a108429685db0e4216c40a7912c863b271c0c4c0bd086a0624222831c831310d420f847f0c9e02f462484250842011c2b1852d0bb61c842d8814f231a40cc93191f703120c0409c4435883e11fc32783d70a5a15442948527087e10842ba843502dd10fe224843f02dd10d625f86c488672764217c42f06020bf48be442fa5e245ba20fc15d08fe0f5c29685510c9e184c20f842109721114203441f88fe0f5c29685510c9e16042bc441380020dc20aec47f0c9e087c3f986a702ba104c3c086130e5a19b421f844907ae0fdc0b7441388fe1fcc1d3852d0dea1fa20aec64f02ba14b2205c1e503ce0592201c1e503ce11641ffc2ad02c90ff62228053078d0cc6307860106610fe635987550da10fae00e8ef087cb470c8b191db034a43fa1efc0271eb90f6e00f8f5887ab0a5c0e141ad958a33cc99f4135835606b409a43cb86664b7a1afc35f10c90b861708860878700fc05043bd898203021b7c38706dd0e063228a4084df00e43ff425b874e1f32093c003000e111c95d826f024e1e7c6e683ef090211f4352816e824f049c20f825a86fb120c0b743779556009c8e9422f86c2000c00383d70fd608bc0b78a9308450dd61f8854882470804091436d803a0db21b7c28714890db65d58fda86d7007c883436187e22af21accb471fc90806173820086af0d54925856f24810d562b5856d248d0d3e63090688697077c4e889bf070e0b0a1a4d0130046442a1a3cf0d003e44a219dc01f1e290cc62208674865f29e4873432d8142251434c432b803e3a0a194c43900cd0c9612a81648647007c786431f803e3bb2058c0bf01610c760119032861f001c99f8c0900cd0c2e08080ff01861f52181c6570e7e080c569879885d715d40b742e58da21b542ac933683df086c0f881ef02c90b461b381a2859f198c3298f7d05fe3e2a166c251017e2bf2164c1e303850af61c3836a85774a8402b4091818e0242152c55d092d00ae300802a845b191c11641a183422c72151c0c3152100f61d3803c854317ac24840318c6a00c2053c00f014d0a3627d89388517002c310414f8c92053a088c043022109f63258cfe84eb0934912426f80263692131c5dd2349092e16d88f4849316cc52c42438aae226a116c6b30cc1088e38786b10d9e0cfc7e0421b855a1d6c39c421188ae08ec0d08de0836f09343f741af83da1c5431e41a79ae6076a0d0c61500320f1c99786cd0cea19cc32288d883330e8c95c419380060232069c003000e028404d818501a64c920c8c7050dfe208c29785e70aa605ba0c2c00709664c9a0c1c00704c202820b5c5b30bba104c2c780c72349059e1a4831f051a059c3f0830282cf0a3415d416385f607f20b0c5e30bca1a620aec5e30bca1a420a6c4b50929052e6338672828b1544260816e827f14940b7413189d603b2073c5c901cd04b660b90f282431414705410f8eae1cf2084c28b0985039e205859f1a11034e25e83c2819f139402bc057053d01ae2f28dba80c71d042ef873c80af1534031833b0d661d4436782e50c8e0e9c00483a507460ea4035813f0242033c06980570a22039c1c387b281fb181c307845a81cf0b94359816508960d8c39d87050e32181c5b840d38c8e1d0439e85df0b22181c30485b30e3219b43b780d1850a1aba067c737021d015e35987510a9a1b3c172806300d60ea41d3833b0c8e015c1b08165050a19b42f680d280af1acc3a8854d0d9e0b94031806b0676191c06880fd00ae05fc336828502ca0d8c07386b30ea21b3c084812d11522164067884c80af1acc3a882e5001204fc07e92eb07520e8c1d381310e76015c0ed41318b661644300845a81fb0cec11d82b281a3048435987510a9a1b3c1728063001204fc03583a900160e94002833b05620c4496f838706c608fc39d81310faa114407e80d10e0a0baa098c0cb07520e9409685531c59048635987510a9a1b3c1728063067604c414281650d960482096c863113a22b44548893115e06ac2ec812c82431534031833b02620a1435987510d9e0b94004813f028208fc0268165068e18cc35686a70cd21c4c71e83a9074a191c38d87410e7a36f42ef816311c206440978e0b0b3616dc06582630242218c44e88ad115222840d585d7025b1e2c2a1412184c614f4096884f03560482096c41d1116220c4338323025a22520a0c6b30c8e1cc2098c6b30ea2153436782e500c60024098813f8676191c111816506161cf402b8e2482631d4435986cf0e26018c2a686470cda04c431f819325d6110436587790e7904c61d183a509720ffa035c54d00c60cec35987510d9e0b9432381310cda04fc0a280570c06050419d8193038e01aa02bc36d00ad050635987510d9e153417280630676191c098866d027e05140a583a3001600141d3860300d60c3c22d85c10281052e005800913be0b2c0198ca306c60dbc0a8406b801600241c3836306de08fc0358150828b0e8c1d386470ea21acc39e873b061a16cc187845a827f1d4432386b30d9e15341728063067604c40058005027e1cf439d830d028a0b2c0a0ce0b117203f209fc6470cda12e4228860f05ca04fc0c9805703b5) (ReplayFast.packedGroup 6 0x2212206c4d508da403c6568ff30b5e465c2338aed081a3dd4215870888db04b42628cad0aae45c21e7c12d08da13542db8561235a13542b48411079e4e6a2b0c5390ac116fe1288d4a8b6f0c2c0108ed4879b117c60683cd098e1042236c46d14d916be1d08009053d155e35982bb05da155a217c42f09a916b62758de28b4f2ccc176881e8acb15a4267454f88ce2fc2236c4d5195a04b4217cc390b55091e3258ba6825b04b42d0414b8d6e1c3c15d87510da21b2c955412d825a052c35c846c8297091c0a584c10b3a10bc27f80c5003e3b5c9b58e9489ff024c686442fa1c643d49b58a50829704b40a584c314d9091e2a7812c8297009c0108eaa825b16840a58625048e04b48b491850b2e0a7484186b509fe1eb432185ad1b4106b60d68692848f1894123918f04da45f42178d9721cd091e0a58625048e09b429684f9004e438c87a831704820d2a27cd0e905d6365a123c26d048d11b61d48b38848f189426a8565048e1ad427c83a90fd211b42ce82fd051e365c14e8a508b3b2fbc87244f9a30e024c68142478d6a091a1bacbcf21c9091e26a83a90c4a052c2b285ab14b614441ba87e908da16dc2d78acb048d0dd652d852706ea139427c83b507ba13b22b2d15f22d60ea42b2915b201e3fb42ce807f22cd15968ae92e91b2e43822a5c6a1156112fe25f916083ef0dbc4df414b829614bc0a581f70a7f4624230c02721cd07de0a585a7098204b40fb826d8752137a0fbc4d50aea0ea427881f704da0ad403f9361230509b62ba84f103ee077c60f8241042609b46298381085607f420682eb05fa118495183b284db0c5c8c141f78c461d7c2a5824103be076c15a81e1117e1b940e181c10a7e07dc59987270aca09b22a5c31715ae117c8bf414b8b42052c2de428f85fa0a3c2a545bd9b0243ca0a5c5a7029616f4873917d0866365a0a5c14b0b7b0e9426f414b8982169c0a545ab8b5643d22ddd3612355052e26a83a500fe062c0a591ab22ee16de8788d952305052e1d2807f0d6a11b40a585af048e0adc00f93611dad091e87a82471fa916be8c382471fdd052e408842b0d6a17dc2d782b502964cfc22e8389082213e4532414b8a22149c3738707029516be0ee81df0a96307c0f6825d052e084c0b2875b0da218d433a446da1c611b415b916c8b5b16d46e545ab803e3b5a0a5c6b50c76052a2d3ccad0c4a14ba2d0cecf003e43b22cec46715ae27b41208b371edd0fd60b783f509d9166e29488e68b03115c9c8457f8c1216522bcc6b700b915d68cd8561804e43d22acc02722e1155e02b84e5076e10ac33d81fa8a9f1adc2fa454d977e3fca1e9c3af192e331a051c4fb0146020c1e085db2339098e1f984fb07a6348c13183c08a93117c5f8454787461fa220dc4fb21de2f6420d8ade89e328ac8b8424989e2092210fc21f19e61efa2a1c61b0ce115064cb83d88a73145c9cd452f9432464a296d17f0a57009c87244df8d6a2ce2236d17b22da438c8bb829115960a7423685111a1a137a02dc43100b6103a276c4ed07b10c2e185805684eb09640d681db04ea26f2292c7bf087e087a13bc277265d086e1588ac305a6157c10d44b585622b0c28687da825f1c3c3588cf9025e18ec506852b03d6145417c8222825f348c67c85e307e6076c54e864104fe1a2c25a812f05f2148622983c08a2b02fc0b2879303bd144e1da84e513ba070a27ec1db03ba090415a8ad7175a22fa279c00f048913760f081db03ba090415a88d286171394076421b803214341858bae83df086c0f78a4702c90e361c6843a86eb1ad46d084e100ae1372124c37f0fee0dd4124933e89e314a4293852309f6106c209816e89db125c1eb44e38e661bf226ac4d51d9913762da859489ab007c87544c38d72297a260cec3003e438225fc0251fd912f67f6802321c112ee25a803088d312c45ad402f805e11a4943846124f111a6234846724d512b601390ba8947117c576449f8c1a056a24bc5230711124e2f4877c8923178c0b7447fa3324a042b6927488db0a7427f907c88b70bf48d5424384860f5a21fc5e9087d11666d98eb888a33a0c0118eb2889b1cec2f4822c8893348c223c45d17e1110688582451fb110f6324867281e312d425f80f0835313ec3fb81a90781108e009807486fb11d41be4421a65e2ebc60a85570809024602385890122108a20fc57509ba247a02fc287097a017c06042eb85d647a4575917085d7107c1758301247d107e8bf82fd23350dfe27d86b509b50bae17f82fb2411049e093801304b5019e02182eb02de108c1bf8a4d018e019a048c4810121106e35a8da10b7e16d4146441387de0f042588d26827f14ac09f41038fce040a141c3c705064c7a1e9c3f30145019e03380c1264a0e1c6d74371888610f20a5c16f09f21d6436740e581ca052a18ec649029e11145e984d905ae108400083d309450bbe35d805c83131ae4014415d9e420bba05ec189083e11fc05e831d02ba32c4023852d0a220dc423f864f088a10820aec15d0a590dc61b890e700463fc21b8d3992076008c899415d86e20624262841f0bb6164c304860708fe0f5c0ae841f031213142ed85930b62193c23f87f90836104c1e3443f8dee338a1b8c04706e10c760c4852d0a22133423f864f0ac60c74210443580464d2218ec42b08fe1e1a0c4c47f063a)))) (q (q (ReplayFast.packedGroup 6 0x4d0c89942c584020dec0a180f521c6445488b9109007e031c35a855914b6125c27685110a46360c1ee843900c212e425983b5013a1c1c0cd84e504a22fd45b086d284030b3c1fa8200857312ac73442018a7a0b3c10080ef01222edc4f38271803e308c73442018a7a184c29e837b059e024429989e701ea19dc1a5874d0482094412e877f02ca0b141008a7d0ebe2b5c22e933f07ae360c34085110a460f7421c849b00c222fc1da83b3057215142d28bb70f1e118c0fc81fd064209c41b7849903622322299c5330a7b0b3c1fa853c8b23307480243f5818e0fd407a453d86f60b3c29e85911bba03d495380db0ba914f61bd82cf0a7a16462c8837b2686007c79e45918b22036e15b8291052e03d406386b50ab2296c276851107ba036c91683b48b230adc9b085c88a7b37741bd82cf056e14f415b80c70cee03d435a855914b613b428883dd159616442e785cb237914f68fe860d0a7a22fa302c01f1dd1024606380f509de186c04842cf82862fbc0a180f51c8a0dec30280a309aa0adc53c8d9705220a5c6f082ce8c0b45e49a191ac859f308c1674243848643fa2c2c2ed0db9050e0a1837b0c0a18c4371911d224a16148934631a21a441c88a8d2f222d187e3af8b588c0b18c430286311b1e187c1bd86311b1e29f2318cddd06f614cc2f2801f1df5187e2c28bb68c3310c44a74613803e3c22306d1b12126024c8f34605803e1b8c784458b9abe162c0354603812641ba2fdc0231d6d11ce2398daa8b131eec83744158372294c1034243a21a024c255906f001e3d8a048c0910b12296c07484e10a4e1054121446f853a11ba2fad10709563d722f7d3431ffd17b62558f4a828719240a145eb842a1f3a2f4c2b526c1179e0498fca8bcb0bfc6cb45df95f243fa2eccf8f095647aa2ebc2870e95175600c831e8ba3007c87c45cf9dee22fc77d45cb83c6144a2e4c01f1e31171e2b78bda8b8b078c1f685128b83308c7ad44df8aba092411340ef802203ba1bdc6bb1cb103d631284de81cb03d407240e7893a039a1b7c78d06f509ee13d836e82cf0b1c0b342bd870a0af2188c311155513de061880e89eb13d427b42a58bfe0a92221c55125dd10f6222843c80ff0ea403f441f8886107a137c0c304dd01a6323806885c309ec17042a1896e0a82174c2e910ed06ae0d587aa80fb191c03e43f58d6a156452d852307e916f699f8e0d092a15962ff8226829b053469144df8aca137a0d6c25915622b7431b81ac8b6f1f4c7f545af9e32007c89944df8752137c0ae45ab987a3f622d0c01d1df5167e00e8ef68b3b0c7c8844591a43e486c45f921c8b0b15bc988432b86563f722bbc01d1dd1128617e84a08ae31bac756456586da15949a18c028acb008c00f93431d2115866a38eb28ab3031c2bb92a88a9b400401190f886db0db474080231d6111e623c8d268a7b14443214533803e3baa297d0cb09e63eaa296c003196d14ae9af8f8c89ff310c05144f9a40204648fb44c782a2376c9a843f58a4e0fd2261c03f0b0a06740a944c18b72143a25fc4eb01b1129628c9130891b003c077441b876e0ed426484cb0b8e167c29e84a50ae1105e6ef815a80d7381c035873a879f13ac86443759a76015a197c3f3186d0aee35982ba862b18040684311822e43ea131c7bd1fd1040e27284c70205096e007825a82db143402b414b871e0a04096c3150415028e096814b01460e8c40c414b8296028c26a816d04c60b6c20b82db079d098e0a5816d065e028c26a81f704ea0c447fd801d1dae3b3c2a78ed282db0cbc1ba814b014604b40b682db097e106c062826285b7389c55d804105b612320b6c14b02da04b2246c8450585105e8cc91ad234617bc7fd43cf946243a41e7919286eb0cbc05181f706e909d613a8adc8623105c2d0801d0621105e7fe8fd50aca3fda0fbce2704ae01040fb432f825a028c0a5832f082e28c42a6442f803a3fca20bd00f01450cbe04680010742348c67c85e3201e12540b68d5284c7024c19740a38146098c2ce840d003e4d0c76b440da68643d2145c5192735028e26a812d0146130413184f122f645b41458569012641f400b8cb6851745d427f84c284c7028c2bc812c814716f40a5831909aa028c262807b04c60a2c299852d09f2145c2ba82fd0ad22ffa145c14b014613540968263051610341a5824103fa0bf42d5440d889216aa145d1870aca4392131d17b0aca438a051c12d0296098c206852f08361ad427d80a300060a2c1e384b90cbe10142ae86ce881b098c0a5840d0a5a14bc09686b509f6028c014857505fa4b1c31c81ed211d098e0a58263025910360a5812d22ea438c0b68558879f2024267432f94424202188ced70aca3aaa131c5a102db098c124414b961e04b6197812d081a403c518412d89aa052c096840d146205b462982b50a56009c6f3416d879a0084769414b82960f3c2068655174e28c20a5c40d079e04b451886470d6e0f242628cd902961dbc6298261185e1a64349848d0d5619fc3ab873d082e112c2c884bb104605b20a5c6470d6e131415d875102961ecc18886730cde0e3c571440d825a0f3c262840d00f61354217900f1776202440c8ff309aa00241d09197039a119c451442f898a01ec26a842f2336202418c82eb11124d347ba890f232e045c6638bdb09d63fcc840846d806e) (ReplayFast.packedGroup 6 0x3842778e9680e7047c035814d08120e640398651101a06b461b80a280e701ac057811f029a0e642048c4301460074022900f0c96160c0db903b206e01cc81c411f823e02ba09dc03f059d047e0a684091886028c04983a5003e32b408f80e122124d0c2558f98823f14a484940af829a102478b80af023e3c5440684fe823f05341d2838b1e3215a42048c4309fa028c0f08bdb008a169c12b8e82815f10240a68eed188602bc051411d8ad22cca057c3a50a5212ac0708e6a806b0fb42d681e3076a00742738c8301e63154164862d085a0c9c14c869f043a1f4409d87b7015e00d400f811c80d705340358aff00ce046424d82db023e10241d28c430146007440685bd0a224e6c2a185730a47204421885ba80770e9401d857307423a9208fc14d00d62bfc03381190812126c16d83a51886028c40685bd0a224e6c08f85730a4320442188522823f32b4754406b89360b6c0a6806b0812310c051801d101a40d462a85bd0426144408f939b207501ae204849b05b63a0c0a68c43014620342de8f150a9e2f6c78c856300d5126e0a685330a42126c2d283ad98460e949a18597052e134c40884e508560eb42a2829f1f7116ee6568f4a8b4b14cc290849b0b37007c2e045338a4214cc29ec3a509564d0c14f8f988a67126c00f91088a430534299849b08120e9429e8c430146038457f93430b2e134c408829708560eb429084e50a8b078c62a862f0c5a084c383869b16ba19c22a1ccad1fa514f6299849b029a2bfc20483a51886134c40880a308560eb4070909b03c63154316851304261a6c2a14533829a10241d2859d1886028c0708529a686024c65690b88a4332b486d449b829a126c29085279022134c21884e51cce015c9a18e768a4732b473b45219dda12ac735449b829a10241d28c430146038424d8aff1d2e32b4277d3431d51126e0498e9a829b019c277812d825a0acc24d814d08b30e84046c0010119053624d812d056610248078cf91a46178c1f983a5187e05341e092af07031afc59c437b8d4e46441c0407380e613f412a81ed02c904b622c82b306f62034328825915622b744df82c1071e2f84140864d02590dee29082b30a46126c807837a8937148415981f500ce126c08c8da28a470074290c0670566403c26f8e8889f3011427ac0c30331137e03380231d710dee2048067074a41448298c1b1f9a005c286838b078e10ac1bd804509be066222cc45905660b6c033801d09d9116603382b305b61162277cee3003e4402271c9bb03b50ace03382b32202019c1598c9889bf024c00f8a608567138c26f82b300ce12ac9a18cad1f6d0ace1d280e100ce024c9a182b289c7138c0338ef309be019c1d28093003a426480b80171229138e03383c909f2126a26fc4df0812138637180a289bf019c26dcef3003e443a159ccad21ad04fe5648a0d00ce1ac4473870f1ad21bfc31d82b3067a27ac09f82230b62056224dc49b09b6137c27084e3201e019c276c01f1fc5138e033900f1d11138600e8067184639c226fc06709be1384807900889c3019c3a444df874a15cc26f809300ce403c7e644df803a0e942b9806701263a8226dc0671de64ddc03391b7003a405c27984b38126426224dc0671e2247dc00e900f2065125e2558f8e88c70bf4599445b8ad24d32206c03f00ce4cfc04d819d19f90f960d2910c873f0f948e5437b93064a5c20742499bc20754114804a81eb057c2b7813680cf03d40338529073e09241bd859a849303d4033852907b20e7c65a86b90492137c56a42498d720e94310852907b209241138dcd0aba138c26d43f5a256007c787436f8ade0c0495a43298c0a4412190ced9003e43da162cf2b117e3c9a147c1fd08220904546420184a209ec0ed406781ea0b6c03341438caa270a077c2fd05f643d206dca9f09264cfa03bd3612291019e07a806708f20804124806781ea036c40380772562036c03b806722260fd407a84c521e20bec59d92c903c2440c9af8f690c4a455c147829d193613cc83a406781b6019c03b8df507ea03bc656814303d24b2459d845a8287363c05140ef87ea45dc65685e52445036e07a8e4501ea0bc406d80772561036e07a82f100ee036c6fa915481b701dc0a180f505e20e9406d9145225e308c7b480ef01c2440c049907481b701dc0a180f505e20b1465682b701b64d8493342c581ea0bc48fc922101b6444a0a1c0f505e201dc0a191130dc643c20a1c0f505e201dc1bd8143251246a49329293164a15bc22e934d267e0f5c7dd85230a4e00dc194414381ea0bc403b837b02860adc6c785ba828745dc91185e5244101de07a807708f2050c100c3f319f213b427a85208287092403bc143040201dc03382c507ea4392033c5f701ea120427792f908e6186c2938066858b08041bd807702860fd416242cf8586066c0ad42c5a1c643d4051809185fa4b2203bc20106f6050c07a84c5074a0b141678077224a449c8908aaf21ca024427e911d03c2308c35a85591eba13b471883dd0a2643e203bc0f51c8a08041bd8143058a0b3c03b840d01de0c849a1914886434d0c121cc231ed901de100814301ea028c9538243058a08041bd82cf01ea031c01f86b50ab2296c24b84ed0a46360c1ee8439069612e425983b5076609042728431062e07e42708f6d042604f403b42cfa232)) (q (ReplayFast.packedGroup 6 0x442c89c8f611d6a126e0f1935e890744ec00f8f1e88d701148ea4463804e0df60108ebc866f133428b85190935014e714805f06fa12941d386490f7a3554029837d08c6120c19b856308d6434c9478db522990cde324833689074924855922f150a4932231c05300862b9c241433780860cdc291842880a734d4029405f80861214130805f0be5014e1be846300a612968ea923b24fe48149b590c080a7118c1be8d5500a60dc43e0856308aa14a49244455894a26e21b8c01b1c51014e3248ae7088a0dc4029845488c7121413084fc86fb0e9c6e4837c888f07cc0ec437d86fa2b9c0228447068e1f042b18537246e49dc900846324e914de29b9207247a4a049b590c28a6f133c4a1906c888f2b9c02287c10ac6111a294c093004e20da223c46b088e367a280c0211e15129604984cd0a2e0084753448387f62ae2223c093094a435415b907086fb19247148043074e006c1b8837d15721ef41fdc34b0e9a097404b844686fb0fec222850107810dc6021852909060df41b8936c8a53010c01583710849129604990d726c24262235cae1099a11ac252452783b626fc143809c8a47066c04b87688a3f0ed407683e11e6913fe30488eb0182027227ecc8d0785131e884913326c2446225ec2ad0da9126e0108ebe88d7132c27584cd0a3241da02fc09d00be076a19bc15b02a60cdc365831288d3056c4808152888f0c4c263442792ee00844588ece873f4cfc0158cfc824f192421340d38902049c06943918146459498842898c02068a0d3c44500f9023e0d382891b0d01160228cad09fd01166aa804500ce241a038cdcd08d10116038854d00e2011404784fd01461bb400e85c71dc1023e27f8071011e13f432b804903720e44120845d15ae0e943758c9f0f7a402a047c071008a13f425e808f1db2339c73e408f803a17ba038c521011e13fc0228071161a028c06ec2ff01b90ace0a691da822307dc09782da80e313fc08880710566476a038c045022201c427f80a318860e7a088c08f02224d0c8db411189fe01c404780451ca204420bfc3d71aee360a0b1c511273104468af849b20f501c627f8071056604448ed4071808a0c6404784ff022201ec8b280710146058c621908882c7028c17f8447188646d47bd815f02c6284c120817f03b60e3c4de4447865e2ccc09791de811f478c022916b09fe310c72291e080e3032457340458a4213fc038851f008a0534047900f088e153c73e44478ad2007480189431f85023e774900f011d011603884ff0a3e0114009832907a60532022c14d065215a4022900f17b639f2022c01d0dda053402282571c4e11e497a84470139023e00e900c80e3148c29380712112476c57f91ca80e3147c32b8045138606e41c8808f00e2006c2948be9238a045c8df40718cae11ac30380708a53006c05c8e048a4f149c291851f0a52177a299c5dd0b1d14a6022831c8a4f147c21683988a4735548e8851f1aaa3b7c2168d568a3f147c290c5d11db5147e1909343065113fe6aa8906863b0c7416b8821029d13f62bb900c893712047194467a68646ca22ac3fb078110b632b89c2860b010412b87d7060a4adc0ac441f8c0e17fc2c743b98a3e2b2a1d6cee7003e440a1cccee1003e43fa014c6b50051093e17f856d256908761d380e0832b000c00383fd0329047e22284fb009e107c08f41a9888a0b5c1a685930c0e182429b8916823f06a455c40af8ac619241dc407380e607ac127821d075a0d841cc801f08f2304c0b7803f023e41cc9969111152e084c10a80af1ecd047e0f5814d08aa10b460d8cad023d11561d2932d0e164d92216cc1b20cd0e6600e8398875b102427f814c8733007c7df8c1b06b108761278017081205341d2821d00e6102412783a50732028c27c80e1003e007479f84ab1fb10e66621814c815f11540bb842280e701cc0f5824f029a15e4057438ba5b63a32039c0cb049e05342048c43014613e40f5857900e50c9e7138abb137e0ad4164c28120ba0a52127c1eb059205341938aff049e007c83986b10b890c9e164824f003e024c835424f8592053420483a5003a093c62180a31872038429183ad201e166a127c2c9029a07ac00f8409074a310c0518c3901c214f48998561049e4422167c0230ac10b26204814d195a310c05182c9015f024c05742c9874a038461c85211e31093e32a8ba6843b245427f41eb8126093c656821d00d6053420483a51886028c0f593430956007c83c801701c224547a541eb8812310c051801f03d6419c16d8c391fa507ae1d2801703d6245461c901e849f007410eccad01260534035807303d602be61c8ea880e70534057814d081212ac6218073014502be61c8efa80e70e940399343015d07ae20484f909fd06de76b80af9cee038475440739cce3a5c0708ec480d701ac03980af0732053457f80670232102462185970146134c14b84e5036e00740f582db1872148a0f5c21d1c4e095c0f081ed03d62ab40e08213049d08761d280e11fa63f442b484cf1f7d06de40681b7043a148422d900f1cb908762908bf108b6119c73941b7874a038401d8ea71d521d7c27e85690a821c9431c8ada815f01cc057814d15fe102462180a3195a06dc00f8811086217049a18f6c836f0e94070801f20ce047e9a19078815f053457f8409074a310c0518527195a) (q (ReplayFast.packedGroup 6 0x496092809b069e00fc02982df01c2003c0b8833504ba0df61b9826f072a022c2c785b300dd0dce189833307190cd60ef89d10ed20dcc1b3826e85bf00ac2c7860702ea16c416e80ff035f0a5c2cb402b8bba00aa0adc1df0ed20d9c1aa413b83be27441b9813a824b026c1a78053035e056c0cd812516121d34189415b807e127c0ad8385070e0d7412e8446824b014c1a7809b035e0eec09241af807e06bc58481710d96054c3b4831301160cd405341af8b7e00fc27a837d03361da412083bb068e0ef41e182df056e06ba1e1d10b118a3d821decfa3118a481a0d7c29505da05640b9816503da06bc38a869b0c821a041ee87230766393c93743bb8cee0eea1bec03f093e09741aa409b9a6a026a19bd2031f3e17ac93d4125894a217c28d82b7117e20fa04dc09b0336014c01f834f0ed2025c0928563074e038419b82df1f46481c2f5928085bf133c88584ab1ec1049632484288137014c01f83a701c20d3c1aa825d093e158c04d8125094a133c42f4125899a146428b8444813700fc02983a701c20d5412e849f01360b7c0a88313066a0ce4324866f0ce6049446042df8b7e0e9c070835504ba05cc0b281ed258d026e2df83a701c200fc1aa825d04820bb40a8817302ca07b40ee82df0c8218f41de869b013611743414355807e0f0c04c87f103b50d3e6aa846723b1088e66c85bf141a088c0b2432f84ae076c0f089c30c3601040df8c370c720704109820905da1b2c09c8769030e3ce456642b9804e41e2123cd5508d5014e029824705710c6e0208257037e1f5c2df8305155a2fe427f858e85730b6c029412d8a0248fa08ecc932469021663b914080a7014c042811d236e47b40968e452415047608e8053010a05e60a6813f9e06007c88f411d810a014c4e7811d1c8a4a0a08ec085008a166c29e4107a2120cbc888408586fa014c2cd813f014601ec08e808518860daa042ccd91826068c09183190146273c04982b906aa336460987830db211fc2918301181625fc5448107146602145f8411d827e0c642cd807b00a6028c1be89cf01b605e41a79091215642b485390af063604721a7c1eb212e433486590cf05f62d4a0bcc3190146273c0bc834f07f7310c8f5434f86aa036c6218215a4864914923875f0602302a0bcc9cf01b60c640518aff03d605e4907921116ae484a0bcc9c9042a11bc9308ae71f5d04fe0bc813f069d0fce74b801f20cd04fe0bc8053007e273c1f98cd918261e0c2cd837d07f6126c09f807289373a7c85986b1027e171486443fb86d604bc039436b9d3e007c837417982f20fec15cc36b1dd505e6029859b06fa05e415c847f0a46126c00f93711df9126e9b8911885732b9c23f85230892126c00f82b889373ac47ae849b2241148e785801f224d05e6029859b07e60df414e81790f2e2bfc2d74179a6d611e4609836102de2b9c66c803f0d1a01cc69185bf141a11740b2841102f2158c0ac82ed03f6085473b848b803e3db21f9c59b06fa014c1f9848b212e07ac848448b87e60d3c029859b07e60df40f590cd219e0bf46cb906e87e7014c2cd83fb07e6122c1ee85bb0b824cfc22e852317e2491428d911c8b83144460889e88b772a0c919448b87b20f5c288845d0916148e5f88c112451122e608923287e700fc0298ae707e62b9c01f805307ae12243f286071b9a163c1e0852309150fee049837c87e70fcc1fd839e8b373914029437d80a6273c02291e523724d0c8e3405386fa166c1be80531c99169608a936080a7014c1be85a50b7643149a190a48b7716ec0ef81dd048207842e08851118a171c2e48ae7062e4dc491345c1940248d22ddc2b50b8216ea2e4c01f1cd9171e7b08cc715ce13ac89445c1a6c236722ddcc2b247d16968ec91b308d647042f48c528b37474c93b9201217a4dac91b459394d62c922bbc7a9242512a68de84a921ed1536013936121f115168f08a8b2209150e3d480a286fb0df46aa8027220e024c8334541a20e2804833451f804e36b21bec37d0a3e314a1becd5506fa009c8a8911f26d641c229ed285218e4dac920437d80a63554294802706fa06a229bc02722ae0f3489945299926009c301451f856a0b5c9b089b888ff2edc88e4427804e44ca1ddc2d7004e23cc1becbf108be0df21a6c0211e550d2e130834a80a734d402942d7804e06a60108ec080a7014c714805f05ae0d3423581a924ee48048c9927524e61d7c180872b0ac61e6c10a87c11f3906a6714805f077649fc86091970ada06a426584eb24a90eee1dd920922e2481c2b684cf22150eee1dd847f218606a426584eb24ad0eee02181a90c920eec98c908106e246221ddd0c524b20dc627583ba869b38a402f8371253a0dc44688371126e0d3416b83711aaa014c3248043119e147c3e08b410ac611745998301084e463228fc45506021e6c59982150ac63ec44128f9688ab12ac7bb4371869a0b5c1b880211e2e3a9c275851e86e3145c1b88b430f810d3616b80530353010c32481a885af014c714805f069a11ac16b84550a5249dc900919324ea49cc1808d89166514a63e085630a6e0d1a22ace2900360b5e57385bf00a6010c16b434d80a60d32222cf6b095644521a6ce29069a006c46b8d550f82158c22a434d8b7e010c57382d785ae0d3422285930b6a16c4055843d078208fc3198bf4894b) (ReplayFast.packedGroup 6 0x17c01580a30aee02541e686e3248d02563d4928a811300ac044405f9c52017c029800f005610b40448d350129041e8f481a52215025604a81070ada044409682eb063504b65a286a2822315b418081111b3248f40718fa282230c045a28b21004239d2083c4f1020e0bac5908f74820f008476385eb1cc503760108f3a812b04b42ba809505d62c847d2409580423c2c73b870d164102266aa91c122c21b8c8d940178056014c0db80171c8a01ec06e900f014613cc18c808907f60c046218b211f1d0226051856d139e0bfc044809523ea3bb4039801f0c46041a04ac5f900e6483c2658b3309ca384c908408998860fd49cc8dcf0a760bfc2b681370b5204e42e981350a224cfc4e78079033217e404a8089011e26fc47c8c0504ce2c8453984af116d0376015801700a606dc72280a301ba0444930918b022748cc197807281bb028c06e8c43248d037637191fd242617e403940178056014c00b811305be06fc02081990146037491792290a92489a16fc1130056014c0db801705be0c1462980a3056a0c4c94a89e523d10c4e00b80a3185e078462982b506420c4c295432186020a52182c053005606dc00b82df02260c14051832123de47a42a491ea86430bfc2b683210b264c1c885432194ae47fa18dd2051666481a182c0a306020c141898b211f190c4e34783de860b4e646e784e5060a1ea44a7842b01c64e447ca43058ada0c0409c85a516423d8a089c053022601040cc81748227044c096c9e32411044e029802b036e005c16f811318a6028c15a92ad02590b7e18c807b006e2b9c007800d0866462c4444113814604b417d879d1f7a3ebc6038fa4802f38a4216801702ea10cc29f856d02724e6408982b393a644a20dbc02b00a606dc159807b22ca042c0888dfc82170c6419089cf01460b2497482cd182633640d18a891886472c87f939906c2042c16e897e859b0b2406d8c0b1886477c3af91dc8593310c8f042b39c524be400b851122be4e648e742718146070c9cc8519268643e20dbc053005606dc6aa91612392005c7148243a3a2331c27281f3878e10ac4a741c3a6c247020dbd1d922d6473c00b8e290a89067612191488323017c714417585ae4962092cca723b100ae807802b00a600fc27a812509e605d40c8819d2482315c915419d829a482c94285eb1f4d064615991c482eb3914092c02b189a00ac02981b7024a098461789d103c205d4007817107aa10ea0bac159033a04f649b9200824b06dc0ba802b00a600fc27a813d01c2003c0b882cd024a33640c8413d827a05640ce8f83241648542519200836f00ac7074175805631340158e2900be383c02983a701c234d40ba419d8bd6235c7ce417582b205d490a9201242e0ee4887417585fa17ac14a8f65056e3ed20acc8cf24ed04f66d392508057403c0154097a5aa22e42aa8acc8057014c01f84f5005613cc0ac809713d214842fa8271176d03e67c98c23248d025e015815900a600fc98b84f30256032c04b8c13027a05d40ce9343036e3e0407c8072836f304c01f931708b63bc435880f90b8a483207cc22301f2142c2c740f9941a088c07c8304833b0e940ce848b036d0676611868c82eb13cc09e832902e70e6422d83db1cc904f601f84f51bfa16bc2ce803f09ea0bf45908f5e812f0564029803f09ea00ac27980cb073e056c22e84890482097404b849f0ac6163c09e817519dd0566722802a827b273c09e806b02b205cc599852f0bd6483a0b9cfad0bd648420acd21309563eba09ec13d17e2477456b91de827b10448f0412581c20e9c166838d033900ae015809b93723672015c03f0056095c15f8afb01362e9c4e286571576389c18d82b5059207ca04dc2db0057026c029812502b2336401580e1001e05c41d381908057014c015817304c2314c1aa82b5027a4a9413089d10876017c2c786070b620b7407f417382e635540138f69222617ac8ab4159824a014c0ac80e1074e06741c682610669067607083a702e2003c01f92ff06fa13f20acc09b02b20674902927f24fa4d8415b913a833b026c231815984c2056a092c09b00a600fc166812519b2127c0ce82df120e120c1308c2f13a207840e182970d620c144df8527071e11ec189815902ea05bc28287110da50c1666c803f0b7e1ce40b283390686056216fc2df007e014c27a82cd024a026c6aa8305064e09846298c2f0a4e117401381e1056a131c19b8f5b15da443219bd35f26c23db2193c0271ed212ac8894305807e33642df8a0d0776059216fc053059a34d409242cd801e05c458486cb06e5049604d815b04c204920b9d20523aa49fc2f58fa0824b118c241409b807e19dc04d8257057e2bec0b98125174e195c18d838d0a4d0afe30e89c282e7026c12b803f024a0c14193412580a6026c3d7800f04ae056a04dc12519b2026c1a7805302e60b7c070800f02e206461b983950b1e181c2d882dd09ed05ce0928cd900a605cc584800f02e20dca0b9c053069e026c092803f19b2127c19b83bd0cee06743c18173057e1ac40c8417384a200fc16681f302e607741c98158877b00fc50682cd077705cc0ac833306721ce219bc03f09ea33640ed81e1077616fc1de8347066e1ac428983ed1e363c8c22d8e6c877b009c0108e6126be3aba1ddc1df056a27140b28173164605621c6c8eb0a65))))) (q (q (q (ReplayFast.packedGroup 6 0x1c08580a323160444089806b1826336406480970402068c04a8165040608ac0bd820900ea0ccc03880fe80d7389c0f08257139e045c003806b245e169c918406b961a273c08b806b05fe4974599925e82272c340899260822346fc94a91ce8217010407c80db002e045c4f480c3022e273c085932d141d03e606d8041002e044407c81170146310c1fa4115803e44aa088c0db0082273c00b8117018603e408589e9022e030c2d7859d022e0bf461c87bb2165042e02291cc81f3391402040db8082005c003819301b6095c71381f7137e0a1c140818d028e082206dc0f9008230e408580f9002e010406989cf08f2000c06d8c1306c205bc08880c90a063d12088c0c30256034c0888bb701a604540499096822b034c9b5836a822344740498a6881b7036c088807b01460c642b68115024a133c83f4125a28a15b417f8c0b0ebe451a08ac21523d504460888bb720c60bf414a801f056e3ca2088c0c30c064472085c041139e049400b8003008204441b08479182605bc54980d3022e030c8b2810a822303e400b804101a6273c08a8569029201ec0518319022246bc8dd8d2b237105260618125808a0eb208ad1df23ba46d402280c3072103e600b804101a6273c0c9811501f201cc29140f9a42603e4923411585923fe402291e481f31b8c0498e5281a711e424092f901a60f5c1178e468083403c0208017022e01e407c8125029249648f98e03244e232c927856902e6028c9568dcf027204dc20784111606174c1a985a9093a04520b9c1171196030c3dd90b08293005c08b8a15002e045c0a4926d022e1ea426685192255052600b81170292314c49a82b526c2109a0a4c017022e24d400b8117029214dc17e81730f7620b20a4c4d5018614a2092c0f9002e045c6aa91c881f3005c07c812518a630bc15a81e1029205e48f49209252a28045b341798082052409280f9002e000c0bc8c5b196e066493741798006028c061817902fe0f4c91f417f985e078400183d3140243120bcd26f02f248d20a4c12501f2010400b814902fe06741ab852d23d5067600b817f18a60ad494a89e282ff028c01380c3185e07842a04149824a03e40208017029205fc1ab852d192505fe7fa8c528293028c06181490a0205d46494149985e078462982b526c2280415c412581f2010400b8003024a05240bf91ff23d2067417f8293053a425428681f2833b47a40498b6682ff05240928041002e05fc0ccc0031b9e13941e3842b129e23f20bfc149024a010407c8017000605cc0bf83d3246905fe17e817902fe0a4c14e88cc82ff0bf40018cc709ca2c841e384571ec105e617e87bb217505260a481250082005c52b817580060f4a0a4c125008205249a18c93051618ac8914149824a010407c8149004e44742a491228293009c0208017029205ce06180a28293010400b82fd000605240b98cc709ca11c20b9c293053a2c8450b414985fa1622092c2d710a1045608a853b035503e607c8c53056a04940e180f9024a314c15a854d147903e602080170006091c6aa80c323b2090c0514041885a005c08b8041010a47cc08b8a148083005c08b80f9008104d6013809320f103e6042934301f104b628b85191ed503be01380ee821b4a046c7913e81f324d49134089804e444a042c01700060ff2020c017022e000c1fe817480570984629810d090a193c268814916be0b4200bc0170056010402fc1790109014e8f6814d24150106722802b802e00ac029805f014602240df8041057e15cc55d8199056a04b407c9295246d03e694a80f8825b49dc94892851f6e128c9314089802e017c01580a30112014c03d831902e60674236812d026a05fa0cecc2f03c2314c15a819d036e4a548f641b7856a0c049af82951f21067690c935f1f6d05ce18c807b01c611b4096817302ff47b490582ff0ade22220b9c07b026b0c04444934306ad04b690c86e32495038e0ac80e324024854315920a81c704b491b80e31f3904b63478fa70c563eca07cd2490c564902044c0171c1d017e00b802b00a6383c21683a708da056402f813d060202245908f9c811312ac52a405f88aa45d200bc017025a00ac02f808900a613cc07c8041026903e605180f9188605cc1f291ea82e717640d285eb1ec503e605180f9034a067209acabb026a389a096c02b002e017c02984f30112028c0b982c88223028c97482cc8113017c02984f3002e0eac015804309024be41eb817f1aee16fc0608273013a0974710405f8056017c03d801700a602240df8c530632028c15a81b704ce2f44175888908da0444096829523d104b609683211f19099e0db805f005602240518c53056a06fc18c807b00a6099c2b6827108da222417f89b884e3009c94a85f484cf005c02f802b01461ea492381a5229106de0448c53056a06fc0db91d90387070c8d941b780be00ac0448c53056a028c0df854504e212a2044c02b00a6022412b8041057e15cc0ef81db026b211404ac04104ae29143f892f50512080a044c02b00be01ec00b80530632022404a8bd101460bac444811108da04d48ff86191efd04d609686e31f1904b62f5934d2469044691f81a5227d0256044805f00560c6403d8053012a028c088812d0b26483a096c0270a924432088c56d0602222423681110d1e1ea47d541118a924d0c24b4095802e) (ReplayFast.packedGroup 6 0x53c48480aa825b09043b44121995a0484092c9591fbd004e0098470824332b406d411d820a162a089c51d0ab60a8a088c01d1e29043e81381172041043678181171df9042e00e902281f340fc08b902e811b023418e40e5803a15ea071c01d09bd037600f8f6081b7008c04040d9819e0362069c14d012a411a068c2af1565025e00e903c812b00747924081803a3ad2035c9b9002e1894022900f0a3d01169a182d68083306c89c4031802e189416d80170082019c6ce80310812005c02280c701460104040826118a61da41b3818308ba2c9428040458082005c033804500d647a491c8eff002e019c8e081e326be3e3457392270d6a1712044c6450a8e1a4c21f869481030204280406b808226e2022c041002e01140338d9c808b025401884090082011403580a3010315bc94f8f0680d7011402080311e0e117c94f85630276090456b868523e21c8c0fe40458a02010616d80450062102400b806700d6031406380a301020224903804121290226044826118a630bc3b481e106ce060c22e8b2514024282044c9e30c560222040c06b0062102400b80c70146001c033808105f604342b78139030e0a3a040c0450062102400b80c701460bec06284c501022b94629408185f6009c040862b08de326a040c08122b101ae035834b00d602566298261043d01c60108e6080d700c4022801700ce0ea40358071012642542368f7f012a47cc35a805a812b025400b407180d6005c022934300ce0ea425580931f4a11b4862406b8062011420480170752025c04980710146025403582ff0ade18ac4a78729026e47e4218841c80e3024c1d4809500d601c48fc909d08da3e1c77b83e301e501c61d480d108da056c12080711f12128c8fd40d180423a5a035d0a108da01aa04bc017006201149a181350f5a158c94f80dc812b37dc35a806721de13ec5ec85db0a6a15442a983c10cbe1b3a042cc1b1ddd01c622f8ad680d7488c7c584a323f901160188409002e019c03580c5018e01140518c5d037e314c6ac8ae480d7403c035826118a6087c1a5406b8062102400b80671aaa31748eb91d9236601c403580a280e30bf430f406b802e0ea4022846d00ce47640b4815a8063005c3128071002e019c08e8071002e01ac06380a30062403c0628067098a021417d8293053a12b453a4085a42648442f2910c8063005c0388067006101ae00b807100d6019c08e406b802e01fc8078071002e019c04291ff24264844035920e810b01c400b806700620ea404a846d00ce021417e87bb1d3e008485d408580ce021204ac071002e019c01880850bd63d8c7d58f9b07723eb2042c34d24dd02066cb8293053a41e2038c081002d01ae1dc910c806335548e8402b8056064200bc017195a00c2031c1a501450176778801f221900c600b814300621f6400b40419b6a442a01ac6470d66015c3a8806305f100c601a8041006100d601a806b1c1e0174900807124a212ac7ce80170c8e015c3a8818f042608d411e80bf183d01c62bc801680bb00d4020801700d6480402e925100ae155c2728097076a25bc938405d9c1e005c573805d1f3901ae01a88d680bb1d443598b2126be231417681e104824c040ec403184c227446178c53002e191c35987e900ae1d44018800900ba01ac04c80a1050e12dc0d981b50e7a036c343850905ca04840344035806a367401a89b880631acc15d8751012a0f2c32686d10d5200c201ac017008200d405180ff002e010401a80a300e247448ff82fb0aae493c5738b211f3500d600b803f006a09846298c2f13a2017403580e280bb09844e88c2f18a6191c35b8cd90c9a1dbc072403580e2010400b80d30216034407c92050d6e01748f98751010a480c01a8eee81a3005c038809701a2043c02b84e50ea2191c26583b70ac610ac1168be5062a19b2087c05709ca495c9799128821703e48d940d39c2a3864095871b01a6493c067841a81a747fc8e8803f15ce13d47cd867d217501c6020807101a6150a07fc56b06e90396355867f0366043a069c01701a6039402b84e50d6e017407c84c90a32286c88440f980ae139426585630b0a381a072ccd90b7e28340d981650d6e191c3ab87410ac60dd2069c03f002e034c1308c53185e01ac4e880e381320a1c234834b01b7191c3df86a70e5e19bc032866c81a7147c6aa801700ae139406884c90996158c1168e070bfa17fc26182ed0a1e05c4590812c81a31d4402b86b3007e191c1d18ae7001a0efc0728be51662130c142823f045a0e0c18387a6812f1d4435986470b7e025c0ef81dd04ba07b40d987a71c0d025e3a886b320c206cc98040958c8e1acc15d875104960f2c33786a705c901c60388d550082005c35b805d00ae1d442728085012a009c60789d2812b34fc8a14085835e1ce2038c04114ae01042708041002e2c3c095871b019e03b471b8e3b0836497a035c2611919017e21e80d1015501068038017a01e005c020805f00d6391409f814d0232496a035c041027a01040ac93431899017e020801700d6034c02f406b8082005c003806b010a028c038809504c2314c617827b0a8e14944df40958192038c22b88b480e30104707406b8082313400b804100d605640619343096501ae00b812b06ee010602080f915760ad44e1861b04ae27447138b0d01b6273c00b81170006)) (q (ReplayFast.packedGroup 6 0x56c186842b0252158c368840f052e3d1c7e580d909a906de60a801a805f191c00d92e71caa119496883a3080207340178e83206206d422f888e805f0e8c20081cd0b9a223c22f802f1d0e033c6f141b587c60f9c81a40ad83d20bdc114864b015a4b8c22581ce83633a148178de3208106be03381ad81a619747ef41ab80722f2a0cec1d303aa08e4205419985ee06641798b11064906261068189041d066612c82f28327019c13b8016832301f42278034812f008404b418f85c60b9c0e9411d80223204201811c80930bdc0248bdd0452467c1ce818983fe06341af81e7031106361148ae918fd06266f481ce830f006c5d380308307102c1658c7882ff1acc398417d802210da0bdc01919020b2c30a8b1d055a102a0a7c0191902094c0a74161803204f4640864504ee37bc1f88c6502de2fb40b0814f84be0b2c0a7816481e315a407840e787c2145c264802509ce13341e880e7076505e60dd80ba82e719141bd41698602491a0b3c067048a02840cd80c882c7278491c415b8e760d8c7034159855207c40e7414f855a2c720a6c2fd17d50476008811c8297066c04c41499526163a0a3cc9d19460f1a0a1c2cb034104fe08b8cf0827b114c28383c6827717fc2a8859506fd033635980cc827303f4260412f87c204e207dc12f01f504e61f18ef4826f0054155823703a904be7a6843a824b05940d98121833609ba08ec23103a103de2c084570476378407b842282333ae40138f1c8223304c1b0847902dd02362868ac305a6277c45a82b1096a19ac046410397e63ff2078c40f136a331a072c0010491038603387e481b7191c59840b980ce02e2069c0271dc9034601f92fe8177403c00d406b80d6006a018c031003502ae4e7801a812b019c08c40938376006a00bc017003502362ae82e8810f1ae403383a90fd20624235407fa202019c87e40738d521a2c6c14063804e3afa030c4ed1d11017e05580f100bd01561d4807f023900ee35983a70b1a081401d8105089900ee1d3864f0c41006e01d8679003500ee012801b8ae2006c01d812480a73c3478e80291d3900ee06d801b86da006c9a1803b003604841d286e301263ff47e980e10bd900ee00d8121268610d200dc0670242006c01d808700a60154030811915fe16dc031901b202a3f146a781eb08b61c3c3588ac9141a3d0416e80d10a29018e0438aff00ce04641d2806303d6116c7158fcf0ae63d22031c08715fe019c08c904b1f9620341d0854b01460004269829705fe040c9cc406180a6021c03080632022112480a406380c601cc22c832a80e707ac097903680c740c422c904a80c340ec80f845920bd015601d808700aa01cc80a904b101a028c0d28fe080ab01cc80a9031209609d4328805480a7021c1d2805315fe16dc03090151f8a116c7a08fd901c2018a030c3a51032021c0f5904d1a863f82029c05300c2021e033814d208d018633b8061010e04bc47389972061021e0f590310bf2179a030d03b209e04bc0f540538cee019c0478073202a411c8278e872092024c7e58c550426014c8188c830856192c33840538a1a13e405182ff0ada350459986b1209900ee05e803b1d1a02f496e403b8076014c030901f010e34d480e408780ce405c6a18fd880c3019c1d2865700c2415c20a87bd20a9018632b83a500c210543de8657074a04f47fd81a504c5018609e8ffd034a3faa029c067023202f40478053203e2cf480c90171a262bfc2cb8fc509a60a6414d825b1e82192469a901d0ebe13740e08213043219c4337842b0e8a0ecc3938aa307d20bd42b391a080a7019c0299057082a34d482a4053840e11740dc82410b6e1054424905b1a6204da01dc0bd0076406c05d903680770234808903b082a34d481c401b8242006c0308053010e0074033811901a602540a68aff08b6008c2bd803b1cc1025603383a51de23c9c792880d0ca238ac05181ad02c60f62043c1210036007406985fb0a9e0532029c053059d018600d806700c2053404a40618036014c0908061003a04e40398f27101a194412c8ab1137e0e1c0a540618cee16f4288801d0cee04e40398f2b0b2e132414b84e52732008c5dd8f290ebe0b1403081670e0e2b6c393401b81c6021c05e80530242006c072859f003a04f405e8ed3034a3af2072c0bd0221006e16780e500ce046421a8415003604fc09d825b003a39d209fc65715fe00741d287bd1d4d006e033811917d2013400d813b027a007420a8ed5034a3afa09ec1b9049a095410380bd0736160c1fb82a502ca07b4320413b840e11f40dc824d04aa012432b84731592283416e816f02fa0592043c0e500a6048404341378b2e134c14c829b09d2139c34186850f1e1e82043c087003a019c05e8f331e5e105469a8f30810f007405e838b010e195c1d28f37082a1ef479a4087840e11740dc82410b2e0a6414d86830d0a1e3c34f869d026e1d843b1845109a613a427391a106f206c4043413799be3c642698d3509d2139c79e87670eca1262069c0231d81014e0338121011a034c691845d026e014c1f58bf10b4104de67c8d230bc60e9422c849508260e0431d40d3811a019c069808d026e007409cc0731de104de090801d00e604dc1d28f27103209d209bc0731e56024c74f84f901460bfc2b68b3317763ca2046c08d017a023c09ac3a50c92) (q (ReplayFast.packedGroup 6 0x15403d8085046600e404e4033847600440198be5191607940d9803303ca004411d8bb50c8e01a2037c067073d013601d808300c20154026803d17ca01bc93440a780c201f4186809d916601f432386b300ae1d4415885050e620272026c6470812013403086b300ae1d44398808500fa22cc1588505061a0276368873d0ee61c62042c0610c8e1acc398875100ae0154119823b161e04e406680db19020b2c0d9815b0e7a15f43b9877701be183c28740658db63d840799128809b1024032804d01072c3c02a801700f7015c5f28ac302710196587834717ca10ac0328055002e04744d9815a80df191c2628017002200cc6458bb503ca06cc034c6b30ea20474034873d0eee2b8a032cbe50856191c312801700ca05fc7cf4065990639b2030c625002d00d601a844f00c1014e0828030809f0b542064039916606ca014c38306ce129a00dc03f04ba052a009c06709f6004c00d80390052019c0358d9c8053006c00984fb00ce00a401cc3c50aa20192014c06f04da00a403383ab00d6393417e890700ce131401c87bb00a500e63dd89108037004c136806f009e13ec0148067051a2ebc1e085db00d600c400d8039044615642218145013a090413082471b3a0c5c84a8085240500e600984fb0782154414685db023e01bc38d859500f616d471e40138d6a13ec1bf8d6f007243bc06380a706fe01bc38d84fb0d6a35bc2d985950bc205ac0418013030a006a053d0ef018e020c037871b09f61ad46b7837f0b6604ec033806480f701bc38d84fb00ce0a342bf891680df0bbc16b806710a1019625c8c15080900e620c8df6801f123400b81710072003c06180a700ca054c0cd8ac304620a9c0c782a280cb030c24681710072003c03285ff047609ac07b807a80cb030c0b8800f00ca181c2d88a4880cb019413580a7015a02d4037821d091a163c0b78113054e06cc090823080cb029c05680b5043a123400785b300ca163c09b8c8b024902b60b8800f015901be06180a702e200e4007860f016e01bc2588a4901b20a8c96c89de81b305c40079315014e00e406182a70462066c15e809e815b08ec98a407b80f62cfc52440a782e200e4007823b0066175c053407b8c0e16e4524406181b61ab401a40098752002c00483a700f6163c0bb81508093089c64a80e0805f06b40398067005e02b4047804b009216ac0308067005e01cc056808f0096006c06c8159021e0e0c08e40d980ce00bc00d8189022e32b40ab80d9020640b2087c067005e006c0c4811700e602b40478cad009620740f28c81074a056409a8de10476182c0d583310306043c36186c90a290626033802f00e602b4047804b206606240cb404b803632040bd804b0d9606620cbc067015a01cc0249010831301cc03380ad011e00bc65681f5009640ec06c8c39206104d63818d83092a17fc24882268097006c03383a504ee0844046817b027a029409a83f107061b2c0b7814702e602a402592c082e7185c26c828282b332b40ac8f4b2076308c827415982b24d0c7a1415986564d0c611902481b3019c0178d3501b2055c087c06100e64d0c8148fef263240aa06cc01b00e6019c056808f1b36018408b832a80c3019c03040ad803610dc017c073003600bc05692e3200a0504087836502b20b0a017c1730036006401780730092036480b90572686409a06cc01b003200bc0b9801501b2060e7e98aff20750366039801b003205cc024801501b23f1c9a18fc481b3006c00c818306550126047801b0c96012406c827c83072bfc0b9c01b005e005400c8679207e40bc7e49023208a13ac0d8801b015a4b8c2f49012805f01cc656802e828328340a0416d8c9201220a0c1e903de0b040ee410f803608cc0e481db1bae077207ec2f70452192c0c440d981ce30fc2f185648153067c0aa407d802a22cc165818303a101ce0d6801b02c2191400d80730152319411d8abf0022182c2e1842b00ce01f41ac832b19062b1a03ec01b0022019c1d281ab0072043c05c832a80e7006c0548c65017a1914074806700fa01cc0ed81df08ee360c243843f0d26050406c80fd032e089a0a0cd830472071c33380bf09761b5c6e6840701c10366039864500fa077c00d80e9015211dc6c1843f0d261a6c24381db03c2019c33981bd01b20f645d185310282000400180150396270454386cb082e0cac563835907da18b20a0c6450ce603a436181d481b301f400d80a900e6077c23b8d8307ba1914074843f0d261a6c0ed81e10c5a0d62039c01b0152191406c814100e619c20a0c0bd01ce1a2c96940e79ba60f5a06cc259048202f4109832b03f23d046119014815302f40f48c151b624014054803302e6097c68a82ca80fb06bc06c8cad0b4601f206cccad034e06bc0a0807d0c8a006c0bf867701ce05b40da80d92071069e322801b25ce00143d28c65032306746f483fe82db06bc0a0807d1d06033c2cc40e780423a0c7458ca51952039a0a0cd51005d01f600d802f0c8e05fc6a88140805f191c00d802f00fa4b9c1d184650283033c0d8407d805e006c03e902f036e050414b91a703ce04a440d4141805e408c1489043056e3f7a03ec01b0756033c0a081b0805f00bc03e85a3061603641f18e8e81b3033c1da407d803601f460a894080fb250400d8019042205ec35981910ea201f4640816d034e) (ReplayFast.packedGroup 6 0x15400d87690706000c0ef835d06ce013c00584c5019205540a38177002e001c16a816680930144052800b00aa01cc03f801b03be0ad4262801700c21da4024860f06ce001c04c92f5254a378202cc0b500a1006e00584c5002e00ac00d806900f9006e00584c5019201cc052801700360154024860f1b06189c303806101060b8404382ad0162102c0aa825d04be4acc3e4813480370254039819307de002c262801700c2016412e821100fa4bd400d40958016131400b839700e602540b0893a812b002c262801700e6018405280030816097c047804a8107002c262801700c2020c205825d00ff01fc01740838016131400b80030472075202ac00b098a005c08b802b0106025418f8095001601cc05281170056015403f802f05e20cea03fc0230055015600584c5002e01840f281e7005601fc15680bf15fa0152044c089033901fe00584c5002e000c0ea8213012a045c68f807f018e3a0a04ac09500e701cc58780b880e701cc061883f0055030e06180730016045c06292550016045c03984c5002e0e5c8f980510056000c6a187970942495c14b80f9018f33640ce40c5832a01cc0158c8902ea002a061c0c30016131400b40c380161314001806103ce1ba405c81950422086c0a7817b0192077c1c1802906d20d740a3882902aa17740a440b980e6002c08b83230055029600584c5000610dc00b40518056002c2628051003e0432028c07300a1025600584c50149014602880950056001c18e8bb6812b01440ca923480a3002c015800307a6007c5878f0a80170254015800b004e0142030c0031039014605c80c500ce01448438061072e4252030c067018a000c0638bf3210101460308051018e019c01591811b8d0186033800300a210dc00389d72406031c062802b0c4a3bbc09182eb0632046c00991f308020fb44bc4051818a019c02882468017025403381bb00d605e4065800b00c24822005c1bb00c2025406381bb018a01ac018800b0d72188406180cb0c92028c0338c212189032e0dd8095018e030c0658409014611bc01581bb00d6019c06288cc8197030c0058095037600c435c862100d6031406380670c922ad40518c212175030e04a81bb00d602e60338c5f005502d637d802a81672fcc8c9408380060bdc05981d5055a020a04ac02b004e00ac471802b014a007c04a40a5802e023405280c8812b3c0c04a8f108163005c00184370fb2107c0b58649017a023c33840a98abe15541ec40a5811a064c1f783f1009e000c09e817b02de08441c186cb028e02a2043c1c703ba161c0ed407f803e00aa039c027005500e68bf8c87246900ae01c807313a600aa039c087022e00ac03f8003086e29fc1f083b509ca0e5c02b802b004201fc001807305ae0534757408780fe000c00389d7005601cc001807f17e636b2015c02b007201fc894813f00e602948c0910a805700e40398095005644ac033912d010e439c0588569006644ca058c02b007201cc04a912b00ce184489640a5872e01fa043c02b007201cc04a912b00ce310c896408385ee02c203fc06b0072020c043806b00e6045c04a807f19ee05e4610910a810f01ac0398087012a04fa043c03900d6020e8948067002d01ce01c9119022e02740108eb080a701ac03f404f83260fbc1f88003152605ca01cc0390c960e5c0c34039807208440098016807301cc015800b007206ec029801700ce031c05180831ec21a3c89f401b800620740f380670192029400d4039802601cc04380390016013c08280b5014b000c21b808f027a0444025404f80e6021c0018437009e22cc09484b4809f00e40398003086e032458780b5103a023c05281e725ea012c00dc04f0036114c0a14087802e021c018407380e601aa044ccd9005d01ce03980390006001c4eb8b0f005606a4044911d2246152488f408980560224889910d0a92443a044c003029901ce001800713ae2c3c063807321ca43d40a690e280e726e48c08dac80730144044807302c200e2044c00300a202e41e48b0f18a6098415a80890d52108433481d5052e0a444dc40b980a2016458780b5805644d4003800313ae442c88d8211227e3d8407882fd19e203d467b405984c2314c108805880a300c402880168057065401540b3844a02c2056c0390359020e033806b221500ae041802b015a19246c985608057020c0158aa7098a005c0018437015a039c2408560815b020c89489d3010700ac04180ad018e353487a40ad822e2abc04a8cf114a2032c00180c922a20c24215806b086e4e5453f40838056045c557809519e2000c0418311086e29fc9ca83e108560ed446b8003190213945578007018e1ad40568d410ac6049a056c2ed05fa08848714083822e2944557829d0f2e071410987bb05da0e7465d402b810600ac03c8003000e00742288117013a02e401c402b810604ac001802b1fba44a42408067267e0f5c00b830f0aa210dc21c402b810604ac0018007022e027405c91371fbe33dc062802b227602b489e8031086e2fcc885865701d60c0c6a68a431ec2124c89f815f08021b6c3af8a24815b045c0038003013a02e489b86b9016638fa04ed11f00ce446a041c9b90042020c035800322e5020e1cb806a80f7084c60f406984ba0156011802e8077007c8a5403980f200940698080806700ec58780610066)))) (q (q (ReplayFast.packedGroup 6 0x3d3c1f68c8301e610ac84b8649004210940168481000d017e00984da809b02f403592e3200a062c1b28e4504c9009600984db0b3a017c026802d004a1fb202fc08500320134016808314ae017c669808480bf02141d18019000613c4026c013002e017c883805f1d5e017c00c83c9009a0074055404d8266023402680190746000c8338f5b21c6093c01a911680bf008c00c805f1886007c73f80831de1017e00c83a3003e39fc0018ec4809b20c40f381e500321b2c0308bbd09ad011e02184811a360f741d9842b0f2a4be201cc021005b004c0168016806b004c6a880490ea200d402f402d808e013401c806f005a019403188fa80df004c0169269002601fc037925080ff004c218807f24e2320c78e407f802601fc232829f012249da031c06f00ca018c019864701fe1acc8c487310862320c8ca406380c601bc2189259007201fc18b806f0862015401c88cb0c51018e0378063075e4962031c03900ca01fc64180630102024448d90c48103116c93d406385621f1c1d7927a8073004c037802d246e48d4913843100c6004c0169237006600e2037c01300ca00b400c806f246e48d40408ccb22fd020600c83a30006042a037c01907460194016808100de024c26a8003012d024e00c8bf300fd0206009801900fe02cc00c83a3010101be669806500de03c400c8cd30746466c040c003000d01be019890a80cb004c0168f1b1e3a01bc78680f100c901be0168f1b002610c478e83af076e033c7914047802623fc037804702fa004403f860b217e429411d82112162320c0a6842b17ca4312023c04700df3bfc008807f1bc20a5c5f9879700de3b2a023c17d008e084491386df1505011e03f817d0422011c36e93430066015446585ad24f5011e108807f02fa1b8c023918880ff004c02a802d23fe480403f91f300320f4c6659209006645c203fc01300aa00b48ff920100fe13942758057212a48243058569269a3dfa03fc05500fe480c6f18eee80ff004c02a9201005a47fc232829f198e4822016c0551c9a367404990070059011e2758977076900b69a1864900fe0204016919b24b2011c1b8407f805a01fc7659081002a020c217407f808e0e9c0dd80a900fe24448424081802623fa016c01311fe00b400c8080805b00f41a3802d1dfe069475a402d80aa041c0168015003a020c5f99022805b004c09586c109d62a0c265802d0ada03540af90071f490206040809d00aa0d2204ecbf31b51024e04080ac80c748d422d923e801b3bfc0068c9300c6024c28b8b030126009c29c8eab00663b02049c0130231021600980168103004c00b8019010500360098043002e020c0068f030026005c00a81bb0102421478684eb099602bc1db408180c6282409880ba80df00cc791406b8026050400b40678026005c631803f11660594029802909c501460098017002a3204158805100dd01965878f2280b7027c050803725e9013606e8e6c808b0b2c20581d0802701140338013098a317c04e4045802626e2020c3e10c5900c600f809c802700c4009402b83020d0461a4013808a004c01580670752010473680a501a50116026802b00ce2412009c0131a9a0112009c013008a1aec015806700b63222029c25104ba0592009c0130056019c191404580ce015402293430056019c41f404d809a12ac026806505fa0bec029829d012606ec015806700d635340518081128e3d42040c067075202c4466406b80ce0ea47d280b12189019636e804c80a70a4c312804d0056019c17e883e809b019c02a80459c9600aa020c01f005500c6013802b806200ac479803100aa36b40188d4d008900c6033802b226a3534033805522164d0c89f402b805601546d6802b004200c475e8a8f26863b02018c041006200ac03383a908be008405680a515da3982020c0410056275401882ef003200ac0a682d6808300ac02a8dac806301ac015c067008244a401586d90062006402a910b029a2fcc89f803321d1010601586d90062019c02a910b0812010489f805300222fcc874804d014e0212029c6bb00ce030a020c3ab00561b64018806700aa442c048814d00220192015c4c5018e014c03380811fbe44f40648f61005644a41d480b120da0a7475a80d709ca088c02040c980ce0154255910a818f019c0408fdf227a019c1d480a51ec2336435c80552216041403e913f20da0dbc874803f001a016c894408180ce0202032c06700c90316731801f1ead030e02d8f608177009c749406188961c0202ac0bb0186031421b900f05ee018432589db13ae015407286c301d202b2062c0c301760bdc328825915ba03140ea844b0415031611480ba818700041d080fd017503060108ea2801b0e8c00c800c8007000c9a340b9800603ea05ac003082d02c6001846c8157000c220405b8006016a054c00302ad02960018e30812b000c1224083800638a203fc003258501ce001935080df000c080406980060542006c0030019018632b816d030d016623a80c080ab192c0c6405181524b52027c1610155012601982ba80530e14014402b80062b9a00dc003007e4c5a005c45d00dd000e0058049098a005c0468002800f007401740038056008c003805500564b14024800b098a005c039805500361da41c1800303be0d741b3804f019205540a38059052e3782003c04900e6) (ReplayFast.packedGroup 5 0x291430092f480230044016402b805200240e781d503ae00044dd402980260ad40048015001e0b2c119825d06ce0d740158029006e39bc7d48fa70b5a3d4a01bc00b002600dc01681db0392006c06286e318863e4201bc02700e100a60058013001208cc00a82cb04ba00ac014802d1372009c010936100923b02015c04309a2016404c402980160054165825d042639140ed81c9003632b4611802909aa1b8c0b4402983f6002a008c021001900266f080a5010e18740088437006e00540048c5303be014c19f833d0cde04240364009802a002400880a5010e074430e8437006e075c0148367008a0cfc19e866f00da0424150832c80530054004800f023a0044052808703a2075c01b8099016e028415a81e1052e0254016861d086e00f41b4802b091e2b4434d8041005100ae0088095005a00dc2fe802b00ea10ac9ca80298522058a004c0a5010e318c008803f00c200cc02e80290012034201fc037177a077c029833d00da022c034402384261644005401583ce09e41c2812d2626079c16c81cf042607e4005400f8026005402f800f007e00bc0568023003a014475c84e509a5017e03e838311660ac400a806a8073004c46b40078072001c4ea802c800f001c7878e4508a1001e00381148073021401c800b002601948c6922b00be2fca01cc08500be019401c8067005a018c230406780ca30e46218cad231d018e5f9800a80733bf401c80671fae018c919406780ca019a035cde10171019e8be92310ad61044266845d0a22145c99f802c80bf033402f40658066017a031c06318720aca031c027187200b202fc9d5005a16bc61c801311bd00fe631803f0321017664083fe807f00fc1c1819b0d96019c05a400980e61774004405595360192026c3e30059009600582fd0f2e4d8418b81fb058e09a41a8821725ed002e02a800b0a3e00b2005c15d0122017c0058095003600946218f70804b308c012400b8026005c066806300d601fc005802d0042017c0128e9702623be2005c07f00be009400584eb07e5002e03f800b00be3a5c8508007198e425a003ce45000d002e0318011004a002c02684311cce007c7ad404d809a0172005c06300d64b8c802836500220094046827f0d4e099400580919c8a0172005c05f004a17c4005408d94ee0f741d8400b84821a6c13f86a704ca017c1d7922322f6002c341408189a600b203fc01300fd018e009806300ff005400b406f89d62a0c26983e10059018e009805f004a005c008806321363e14275802500be00041db84cb085610c42b181272419018e009801700220094000805f00c62a0c097806595fe00b2031c0251d2e)) (q (ReplayFast.packedGroup 4 0x3a8a00dc00125c60024007801b003e0004971801b001e308c02383cf004d007e57f8f548037004c00092e3007500360068039005900360038085001e002400092e3003600b400f83e1076a2a0c2728021001a32bc72f8cab004a015c754401f805a007c27580c0803f0ed407683e31e69006e000801515fa318c62992e30012003c00986b104721d6c48c84bd02721a5c33a8d33167d000615a8001052e0ab400d801f18c602fa00fc02d00420a44006401b8026005400082ad00a60a5c15a8009001e072c041801b003e0a440028e691e0612fc763401f8792008c062801f0522310c018401f803e3d8a011c3a518460a7c00f800b00ee4472000c00103d2008c0e74027876a134c026400580163a643718e948003004c015800906ce00a40e781d703aa000401b800508160ad400a800f058600f4013803f0082452c02a90728083002c30d8009001e01048349343008641e2020c01300de01047b24043860e010a020c013190601bc2188649228100fe0078ebb007e3a4a013c013001e007c0208f2d1d4613ac01380808083002c30d800f007e3a649a182951d520bb4021403f801219240208033007d010e00983f90eaa1c4425e935d068901060098e691e023c0c22d80331e1500fe0058013268601bc799403d802a1ef416140378346) (q (ReplayFast.packedGroup 3 0x222003c013002e0064002800319b20d6c16581a108a6044404d40038026005c00c80050746000c1ad82b505860d74003802d002200d400580ef0529001e0098017003200141ad82c306ce4c2c0c9883108f20fc402d813d071100160098017015a20c40c98019009e23640254001800202b4042800700020014071802e800b00bc0028aff0066003c004801d1d310026005801d09dd00160078aff003a0012000c085000e0034004801b002a00040ef805304ba314c971808f19060b2c21588788013004c004801f1ce2308c7228f24803f002400784d3008e13ac74f8c231cbd006e009800125c6006c796800f15fe) (ReplayFast.packedGroup 1 0x4281bb0002004c00b8007163a0ab400180191902001402981de800f002c03d80038026001c00b8019000a000c03c82b5254a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34982 : (runProg 6 (evenMask 217) (s34982,get4 s34982 0) p34982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h75 h83 h89 h114 h115 h118 h122
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34982 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R Z7084 u89 89),(R u65 Z20 65)⟩,⟨Z1071,Z5127,Z7653,Z1071⟩,⟨(R Z1867 u68 68),Z5741,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u112 Z2474 112),Z6534,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z309,Z4476,Z7193,Z309⟩,⟨(R u96 Z1238 96),Z5256,Z7796,(R u96 Z1238 96)⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z6737 u68 68) u89 89),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z509,Z4860,(R Z7313 u75 75),Z509⟩,⟨Z1486,Z5462,Z1486,Z1486⟩,⟨(R u122 Z2176 122),Z6094,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R Z3049 u115 115),(R (R Z6831 u68 68) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z720,Z5010,(R Z7436 u89 89),Z720⟩,⟨(R u32 Z1642 32),Z5619,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2335,(R Z6270 u75 75),Z2335,Z2335⟩,⟨Z3260,Z6974,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3830,(R Z7118 u89 89),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1122,Z5152,Z7683,Z1122⟩,⟨Z1918,Z5766,Z1918,Z1918⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z6576,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4628,Z7237,(R Z352 u67 67)⟩,⟨(R Z1329 u58 58),Z5292,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R u48 Z2038 48),(R Z5954 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2864 u54 54),(R Z6757 u68 68),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z591,Z4908,(R (R Z7347 u75 75) u89 89),Z591⟩,⟨(R u32 Z1521 32),Z5502,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2211,Z6138,Z2211,Z2211⟩,⟨Z3115,(R Z6854 u68 68),Z3115,Z3115⟩⟩,⟨⟨(R Z772 u75 75),Z5036,Z7467,(R Z772 u75 75)⟩,⟨(R u96 Z1658 96),Z5646,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2351 48),Z6310,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,Z7005,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3882,Z7139,(R u65 Z232 65)⟩,⟨Z1148,Z5182,(R Z7705 u89 89),Z1148⟩,⟨Z1954,Z5800,Z1954,Z1954⟩,⟨(R (R Z2678 u114 114) u115 115),Z6629,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R Z405 u68 68),Z4741,Z7261,(R Z405 u68 68)⟩,⟨(R u83 Z1404 83),Z5369,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u112 Z2074 112),(R Z5984 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u122 Z2978 122),(R (R Z6778 u68 68) u75 75),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z651,Z4932,(R Z7370 u75 75),Z651⟩,⟨(R u96 Z1559 96),Z5562,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2249 48),Z6174,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3156,Z6889,Z3156,Z3156⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5061,(R Z7513 u89 89),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1759 u114 114),Z5685,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2389 112),(R Z6357 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3455,Z7038,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z287,Z4216,Z7172,Z287⟩,⟨(R u83 Z1193 83),Z5224,Z7747,(R u83 Z1193 83)⟩,⟨Z1990,Z5831,Z1990,Z1990⟩,⟨(R u118 Z2769 118),(R (R Z6715 u68 68) u75 75),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z491,Z4798,(R Z7293 u75 75),Z491⟩,⟨(R u96 Z1450 96),Z5414,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2134,(R Z6026 u68 68),Z2134,Z2134⟩,⟨Z3018,(R Z6798 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z677,Z4985,Z7402,Z677⟩,⟨(R u96 Z1601 96),Z5586,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),(R Z6238 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3225,(R Z6923 u75 75),Z3225,Z3225⟩⟩,⟨⟨Z989,Z5091,Z7545,Z989⟩,⟨Z1821,Z5716,Z1821,Z1821⟩,⟨(R u112 Z2431 112),Z6472,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3574,(R Z7060 u75 75),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,Z7088,(R u65 Z30 65)⟩,⟨(R Z1089 u81 81),Z5133,Z7659,(R Z1089 u81 81)⟩,⟨Z1871,Z5745,Z1871,Z1871⟩,⟨(R u112 Z2478 112),Z6546,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z330,Z4536,Z7207,Z330⟩,⟨(R u96 Z1245 96),Z5263,Z7813,(R u96 Z1245 96)⟩,⟨Z2021,Z5865,Z2021,Z2021⟩,⟨Z2822,(R Z6741 u68 68),Z2822,Z2822⟩⟩,⟨⟨Z518,Z4867,(R Z7333 u75 75),Z518⟩,⟨Z1506,Z5472,Z1506,Z1506⟩,⟨Z2180,(R Z6108 u75 75),Z2180,Z2180⟩,⟨Z3061,(R (R Z6837 u68 68) u89 89),Z3061,Z3061⟩⟩,⟨⟨Z735,Z5016,Z7444,Z735⟩,⟨(R u96 Z1646 96),Z5625,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2339,(R Z6285 u75 75),Z2339,Z2339⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6980,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3860,(R Z7124 u89 89),(R u3 Z146 3)⟩,⟨(R u118 Z1128 118),Z5159,(R Z7689 u89 89),(R u118 Z1128 118)⟩,⟨Z1923,Z5773,Z1923,Z1923⟩,⟨Z2647,Z6594,Z2647,Z2647⟩⟩,⟨⟨Z366,Z4652,(R Z7241 u89 89),Z366⟩,⟨(R u122 Z1348 122),Z5301,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2045 48),(R Z5959 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2869 118),(R Z6763 u68 68),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z617 u68 68),Z4912,(R Z7353 u75 75),(R Z617 u68 68)⟩,⟨(R u32 Z1531 32),Z5515,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2229,Z6146,Z2229,Z2229⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R Z6861 u68 68),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z777,Z5042,Z7484,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5656,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2361 48),Z6318,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3394,Z7010,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4032,Z7146,(R u65 Z239 65)⟩,⟨(R Z1170 u19 19),Z5186,(R Z7714 u89 89),(R Z1170 u19 19)⟩,⟨(R u118 Z1958 118),Z5810,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6649,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R (R Z455 u75 75) u89 89),Z4750,Z7266,(R (R Z455 u75 75) u89 89)⟩,⟨(R u32 Z1419 32),Z5374,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z5994 u68 68),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u122 Z2985 122),(R Z6783 u68 68),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z657,Z4959,(R Z7376 u75 75),Z657⟩,⟨(R u32 Z1573 32),Z5566,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),Z6195,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3180 u54 54) u58 58),Z6897,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z921,Z5065,Z7522,Z921⟩,⟨Z1765,Z5696,Z1765,Z1765⟩,⟨(R u48 Z2403 48),Z6372,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3465,Z7044,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z292,Z4264,(R (R Z7177 u75 75) u89 89),Z292⟩,⟨(R u32 Z1203 32),Z5235,Z7769,(R u32 Z1203 32)⟩,⟨Z1996,Z5836,Z1996,Z1996⟩,⟨(R u118 Z2776 118),(R (R Z6720 u68 68) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z497,Z4816,(R Z7298 u75 75),Z497⟩,⟨(R u96 Z1457 96),Z5423,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2141,Z6036,Z2141,Z2141⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z6805 u68 68),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z693,Z4992,Z7409,Z693⟩,⟨(R u96 Z1605 96),Z5596,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2312,(R Z6247 u75 75),Z2312,Z2312⟩,⟨Z3234,(R Z6928 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u83 Z1019 83),Z5105,(R Z7634 u89 89),(R u83 Z1019 83)⟩,⟨Z1830,Z5724,Z1830,Z1830⟩,⟨(R u112 Z2435 112),Z6492,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3615,(R Z7066 u75 75),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3761,Z7108,(R u65 Z67 65)⟩,⟨(R Z1094 u81 81),Z5141,Z7665,(R Z1094 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5749,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2482 112),Z6565,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z340,Z4564,(R Z7227 u89 89),Z340⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5267,Z7829,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2025,Z5869,Z2025,Z2025⟩,⟨(R Z2834 u115 115),(R Z6747 u68 68),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R u3 Z529 3),Z4882,(R Z7337 u75 75),(R u3 Z529 3)⟩,⟨(R Z1513 u89 89),Z5487,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2189,Z6122,Z2189,Z2189⟩,⟨(R u122 Z3081 122),(R Z6841 u68 68),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z739,Z5023,Z7453,Z739⟩,⟨(R u96 Z1650 96),Z5632,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2343,(R Z6290 u75 75),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6985 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3874,Z7129,Z159⟩,⟨Z1133,Z5167,(R Z7695 u89 89),Z1133⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨(R (R Z2653 u51 51) u180 180),Z6604,(R (R Z2653 u51 51) u180 180),(R (R Z2653 u51 51) u180 180)⟩⟩,⟨⟨Z378,Z4696,Z7248,Z378⟩,⟨(R u122 Z1353 122),Z5306,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u112 Z2058 112),(R Z5964 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R (R Z6768 u68 68) u75 75) u89 89),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z628,Z4919,(R Z7360 u75 75),Z628⟩,⟨(R u32 Z1535 32),Z5537,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2238 u75 75),Z6161,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3143,(R Z6867 u68 68),Z3143,Z3143⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5050,Z7502,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5665,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2375 112),Z6328,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,Z7016,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z262,Z4148,Z7152,Z262⟩,⟨(R u83 Z1180 83),Z5197,Z7734,(R u83 Z1180 83)⟩,⟨(R u118 Z1966 118),Z5822,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2720 113),Z6668,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z475,Z4763,Z7272,Z475⟩,⟨(R u32 Z1426 32),Z5393,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2113,(R Z6002 u68 68),Z2113,Z2113⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z6787 u68 68),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z665,Z4969,(R Z7382 u75 75),Z665⟩,⟨(R u32 Z1577 32),Z5575,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2273 112),Z6208,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 (R u118 Z3189 118) 122),Z6908,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5069,Z7531,(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5704,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2407 48),(R Z6452 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3533,Z7051,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z296,Z4332,(R Z7181 u75 75),Z296⟩,⟨(R u32 Z1216 32),Z5241,Z7776,(R u32 Z1216 32)⟩,⟨Z2001,Z5842,Z2001,Z2001⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6724 u68 68),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z501,Z4843,(R Z7303 u75 75),Z501⟩,⟨Z1472,Z5436,Z1472,Z1472⟩,⟨(R Z2159 u58 58),Z6054,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3032,(R Z6821 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z702,Z4997,Z7425,Z702⟩,⟨(R u32 Z1627 32),Z5603,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2319,(R Z6254 u75 75),Z2319,Z2319⟩,⟨Z3249,Z6934,Z3249,Z3249⟩⟩,⟨⟨Z1030,Z5116,(R Z7641 u89 89),Z1030⟩,⟨Z1846,Z5729,Z1846,Z1846⟩,⟨(R u48 Z2458 48),(R Z6504 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3619,Z7072,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3826,Z7112,(R u65 Z71 65)⟩,⟨Z1107,Z5146,Z7672,Z1107⟩,⟨Z1905,Z5759,Z1905,Z1905⟩,⟨(R u112 Z2487 112),Z6571,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z347 u67 67),Z4588,Z7231,(R Z347 u67 67)⟩,⟨Z1309,Z5279,Z1309,Z1309⟩,⟨Z2029,Z5879,Z2029,Z2029⟩,⟨(R Z2839 u115 115),(R (R Z6753 u68 68) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z535 u9 9) u139 139),Z4902,(R (R Z7343 u75 75) u89 89),(R (R Z535 u9 9) u139 139)⟩,⟨(R Z1517 u89 89),Z5493,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2204,Z6130,Z2204,Z2204⟩,⟨Z3103,(R Z6847 u68 68),Z3103,Z3103⟩⟩,⟨⟨Z749,Z5029,Z7459,Z749⟩,⟨(R u96 Z1654 96),Z5638,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2347,Z6302,Z2347,Z2347⟩,⟨Z3331,Z7000,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,Z7135,(R u65 Z225 65)⟩,⟨(R u118 Z1139 118),Z5176,(R Z7699 u89 89),(R u118 Z1139 118)⟩,⟨(R Z1948 u54 54),Z5787,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2674,Z6622,Z2674,Z2674⟩⟩,⟨⟨(R Z400 u68 68),Z4732,Z7256,(R Z400 u68 68)⟩,⟨Z1379,Z5362,Z1379,Z1379⟩,⟨(R u112 Z2067 112),(R Z5974 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2933 113),(R (R Z6772 u68 68) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4927,(R Z7364 u75 75),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1549 96),Z5550,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2242,Z6166,Z2242,Z2242⟩,⟨Z3151,(R Z6879 u68 68),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5057,Z7508,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1749,Z5680,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z6344,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,Z7026,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z281,Z4168,Z7159,Z281⟩,⟨(R u83 Z1187 83),Z5213,Z7740,(R u83 Z1187 83)⟩,⟨(R u118 Z1970 118),Z5826,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2762 118),Z6710,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4774,Z7281,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),Z5407,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2128,(R Z6014 u68 68),Z2128,Z2128⟩,⟨Z2999,(R Z6794 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z669,Z4979,(R Z7397 u75 75),Z669⟩,⟨(R u32 Z1581 32),Z5581,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),Z6230,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 (R u118 Z3201 118) 122),(R Z6918 u75 75),(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5077,Z7538,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5712,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2411 48),Z6462,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3563,(R Z7056 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z300,Z4404,(R Z7187 u75 75),Z300⟩,⟨(R u96 Z1229 96),Z5250,Z7783,(R u96 Z1229 96)⟩,⟨Z2010,Z5851,Z2010,Z2010⟩,⟨Z2795,(R (R Z6732 u68 68) u75 75),Z2795,Z2795⟩⟩,⟨⟨Z505,Z4854,(R (R Z7309 u75 75) u89 89),Z505⟩,⟨Z1482,Z5442,Z1482,Z1482⟩,⟨(R u122 Z2168 122),Z6072,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3041,(R Z6827 u68 68),Z3041,Z3041⟩⟩,⟨⟨Z707,Z5002,Z7432,Z707⟩,⟨(R u32 Z1633 32),Z5612,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2329,(R Z6262 u75 75),Z2329,Z2329⟩,⟨Z3253,Z6945,Z3253,Z3253⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5121,Z7648,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1856,Z5733,Z1856,Z1856⟩,⟨(R u48 Z2468 48),(R Z6528 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3677,Z7078,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3715,Z7085,(R u65 Z21 65)⟩,⟨Z1076,Z5128,Z7654,Z1076⟩,⟨(R Z1868 u68 68),Z5742,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u112 Z2475 112),Z6535,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z310,Z4508,Z7200,Z310⟩,⟨(R u96 Z1241 96),Z5258,Z7799,(R u96 Z1241 96)⟩,⟨Z2018,Z5861,Z2018,Z2018⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6738 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z510,Z4861,(R Z7316 u75 75),Z510⟩,⟨Z1487,Z5463,Z1487,Z1487⟩,⟨Z2177,Z6098,Z2177,Z2177⟩,⟨(R Z3050 u115 115),(R (R Z6832 u68 68) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z721,Z5011,(R Z7440 u89 89),Z721⟩,⟨(R u96 Z1643 96),Z5620,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2336,(R Z6272 u75 75),Z2336,Z2336⟩,⟨Z3261,Z6975,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3831,(R Z7119 u89 89),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u118 Z1125 118),Z5155,Z7684,(R u118 Z1125 118)⟩,⟨Z1919,Z5767,Z1919,Z1919⟩,⟨Z2628,Z6578,Z2628,Z2628⟩⟩,⟨⟨Z354,Z4632,(R Z7238 u89 89),Z354⟩,⟨(R Z1330 u58 58),Z5293,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u48 Z2039 48),(R Z5956 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2865,(R Z6758 u68 68),Z2865,Z2865⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z4909,(R (R Z7349 u75 75) u89 89),(R (R Z612 u68 68) u75 75)⟩,⟨(R u32 Z1522 32),Z5505,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z6140,Z2217,Z2217⟩,⟨Z3121,(R Z6855 u68 68),Z3121,Z3121⟩⟩,⟨⟨(R Z773 u75 75),Z5037,Z7472,(R Z773 u75 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5649,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2352 48),Z6312,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3341,Z7007,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3884,Z7143,(R u65 Z233 65)⟩,⟨Z1152,Z5183,(R Z7708 u89 89),Z1152⟩,⟨Z1955,Z5801,Z1955,Z1955⟩,⟨(R Z2679 u115 115),Z6632,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u65 Z437 65),Z4742,Z7263,(R u65 Z437 65)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5370,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2076 112),(R (R Z5986 u68 68) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u122 Z2979 122),(R Z6779 u68 68),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z652,Z4942,(R Z7371 u75 75),Z652⟩,⟨(R u96 Z1561 96),Z5563,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z6178,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3157,(R Z6890 u89 89),Z3157,Z3157⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5062,(R Z7514 u89 89),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1761 u114 114),Z5687,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2390 112),(R Z6359 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3456,Z7039,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z288,Z4232,(R Z7173 u75 75),Z288⟩,⟨Z1194,Z5225,Z7753,Z1194⟩,⟨Z1991,Z5832,Z1991,Z1991⟩,⟨(R u118 Z2770 118),(R Z6716 u68 68),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z492,Z4802,(R Z7295 u75 75),Z492⟩,⟨(R u96 Z1451 96),Z5415,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2135,(R Z6028 u68 68),Z2135,Z2135⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6799 u68 68),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z678,Z4986,Z7403,Z678⟩,⟨(R u96 Z1602 96),Z5588,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,(R Z6240 u75 75),Z2295,Z2295⟩,⟨Z3226,(R Z6924 u75 75),Z3226,Z3226⟩⟩,⟨⟨Z1005,Z5097,Z7551,Z1005⟩,⟨Z1822,Z5718,Z1822,Z1822⟩,⟨(R u112 Z2432 112),Z6480,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3579,(R Z7061 u75 75),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,Z7093,(R u65 Z32 65)⟩,⟨(R Z1090 u81 81),Z5136,Z7660,(R Z1090 u81 81)⟩,⟨Z1873,Z5746,Z1873,Z1873⟩,⟨(R u112 Z2479 112),Z6548,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z334,Z4548,Z7211,Z334⟩,⟨(R u96 Z1247 96),Z5264,Z7814,(R u96 Z1247 96)⟩,⟨Z2022,Z5866,Z2022,Z2022⟩,⟨Z2823,(R Z6742 u68 68),Z2823,Z2823⟩⟩,⟨⟨Z519,Z4875,(R Z7334 u75 75),Z519⟩,⟨Z1507,Z5481,Z1507,Z1507⟩,⟨(R u122 Z2181 122),Z6110,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R Z3075 u58 58),(R (R Z6838 u68 68) u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z736,Z5019,Z7445,Z736⟩,⟨(R u96 Z1647 96),Z5626,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2340,(R Z6286 u75 75),Z2340,Z2340⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6981,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3861,(R Z7126 u89 89),(R u3 Z147 3)⟩,⟨Z1129,Z5160,(R Z7690 u89 89),Z1129⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨Z2648,Z6596,Z2648,Z2648⟩⟩,⟨⟨Z372,Z4656,(R Z7244 u89 89),Z372⟩,⟨Z1350,Z5303,Z1350,Z1350⟩,⟨(R u48 Z2047 48),(R Z5961 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2870 118),(R (R Z6764 u68 68) u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z618,Z4914,(R Z7354 u75 75),Z618⟩,⟨(R u32 Z1532 32),Z5516,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2232,Z6148,Z2232,Z2232⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6862 u68 68),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5045,Z7485,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5658,Z1712,Z1712⟩,⟨(R u48 Z2362 48),Z6320,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3395,Z7012,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z244,Z4084,Z7148,Z244⟩,⟨(R Z1173 u19 19),Z5189,(R Z7717 u89 89),(R Z1173 u19 19)⟩,⟨Z1959,Z5813,Z1959,Z1959⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6650,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z459,Z4751,Z7268,Z459⟩,⟨(R u32 Z1420 32),Z5381,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z5996 u68 68),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u122 Z2988 122),(R Z6784 u68 68),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z659,Z4961,(R Z7377 u75 75),Z659⟩,⟨(R u32 Z1574 32),Z5567,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),Z6200,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3181 u58 58),Z6900,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z923,Z5066,Z7523,Z923⟩,⟨Z1770,Z5697,Z1770,Z1770⟩,⟨(R u48 Z2404 48),Z6376,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3467,Z7045,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z293,Z4276,(R Z7178 u75 75),Z293⟩,⟨(R u32 Z1209 32),Z5236,Z7770,(R u32 Z1209 32)⟩,⟨Z1997,Z5837,Z1997,Z1997⟩,⟨(R u118 Z2780 118),(R Z6721 u68 68),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z498,Z4827,(R Z7299 u75 75),Z498⟩,⟨(R u96 Z1458 96),Z5427,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2145,(R Z6038 u75 75),Z2145,Z2145⟩,⟨Z3026,(R (R Z6818 u68 68) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z694,Z4994,Z7410,Z694⟩,⟨(R u96 Z1606 96),Z5597,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2313,(R Z6248 u75 75),Z2313,Z2313⟩,⟨Z3235,(R Z6930 u75 75),Z3235,Z3235⟩⟩,⟨⟨(R u83 Z1022 83),Z5110,(R Z7635 u89 89),(R u83 Z1022 83)⟩,⟨Z1831,Z5726,Z1831,Z1831⟩,⟨(R u112 Z2436 112),(R Z6496 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3616,(R Z7067 u75 75),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,Z7109,(R u65 Z68 65)⟩,⟨Z1095,Z5143,Z7666,Z1095⟩,⟨Z1899,Z5750,Z1899,Z1899⟩,⟨(R u112 Z2483 112),Z6568,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z341,Z4568,Z7228,Z341⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5269,Z7851,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2026,Z5870,Z2026,Z2026⟩,⟨(R Z2835 u115 115),(R (R Z6748 u68 68) u75 75),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R u3 Z530 3),Z4887,(R Z7339 u75 75),(R u3 Z530 3)⟩,⟨(R Z1514 u89 89),Z5488,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2201,Z6123,Z2201,Z2201⟩,⟨(R u122 Z3092 122),(R Z6842 u68 68),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z740,Z5024,Z7454,Z740⟩,⟨(R u96 Z1651 96),Z5633,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2344,(R Z6292 u75 75),Z2344,Z2344⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6991 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3875,Z7130,Z161⟩,⟨(R u118 Z1134 118),Z5171,(R Z7696 u89 89),(R u118 Z1134 118)⟩,⟨Z1937,Z5782,Z1937,Z1937⟩,⟨Z2671,Z6608,Z2671,Z2671⟩⟩,⟨⟨Z379,Z4708,Z7249,Z379⟩,⟨(R Z1354 u89 89),Z5309,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 Z2061 112),(R (R Z5966 u68 68) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z6769 u68 68) u75 75),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z634,Z4920,(R Z7361 u75 75),Z634⟩,⟨(R u96 Z1546 96),Z5541,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2239 u75 75),Z6162,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3145,(R Z6868 u68 68),Z3145,Z3145⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5053,Z7503,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5670,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2376 112),Z6334,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,Z7018,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z263,Z4152,Z7154,Z263⟩,⟨(R u83 Z1181 83),Z5198,Z7735,(R u83 Z1181 83)⟩,⟨(R u118 Z1967 118),Z5823,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2724 113),Z6672,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z478,Z4767,Z7274,Z478⟩,⟨(R u32 Z1430 32),Z5394,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2115,(R Z6004 u68 68),Z2115,Z2115⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z6789 u68 68),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z666,Z4973,(R Z7386 u75 75),Z666⟩,⟨(R u32 Z1578 32),Z5576,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2274 112),Z6212,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u122 Z3190 122),Z6909,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5070,Z7532,(R (R Z933 u81 81) u114 114)⟩,⟨Z1796,Z5706,Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z6456,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3534,Z7052,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z297,Z4336,(R Z7182 u75 75),Z297⟩,⟨(R u32 Z1218 32),Z5242,Z7778,(R u32 Z1218 32)⟩,⟨Z2004,Z5845,Z2004,Z2004⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6727 u68 68),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z502,Z4848,(R Z7305 u75 75),Z502⟩,⟨Z1476,Z5437,Z1476,Z1476⟩,⟨(R Z2162 u58 58),Z6056,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3035,(R Z6822 u68 68),Z3035,Z3035⟩⟩,⟨⟨Z703,Z4999,Z7426,Z703⟩,⟨(R u32 Z1628 32),Z5606,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2320,(R Z6256 u75 75),Z2320,Z2320⟩,⟨Z3250,(R Z6935 u89 89),Z3250,Z3250⟩⟩,⟨⟨(R Z1041 u68 68),Z5117,Z7643,(R Z1041 u68 68)⟩,⟨Z1847,Z5730,Z1847,Z1847⟩,⟨(R u48 Z2461 48),(R Z6506 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3620,Z7073,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3827,Z7114,(R Z87 u68 68)⟩,⟨(R Z1117 u54 54),Z5147,Z7674,(R Z1117 u54 54)⟩,⟨Z1906,Z5760,Z1906,Z1906⟩,⟨(R u113 Z2515 113),Z6572,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4596,Z7232,(R Z348 u67 67)⟩,⟨Z1312,Z5280,Z1312,Z1312⟩,⟨Z2030,Z5895,Z2030,Z2030⟩,⟨Z2840,(R Z6754 u68 68),Z2840,Z2840⟩⟩,⟨⟨Z567,Z4903,(R (R Z7344 u75 75) u89 89),Z567⟩,⟨(R Z1518 u89 89),Z5497,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2205,Z6132,Z2205,Z2205⟩,⟨Z3105,(R Z6848 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z764,Z5030,Z7460,Z764⟩,⟨(R u96 Z1655 96),Z5641,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2348,Z6304,Z2348,Z2348⟩,⟨Z3333,Z7001,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,Z7136,(R u65 Z226 65)⟩,⟨(R u118 Z1140 118),Z5177,(R Z7701 u89 89),(R u118 Z1140 118)⟩,⟨(R Z1950 u54 54),Z5788,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2675 u114 114) u115 115),Z6623,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z401 u68 68),Z4733,Z7257,(R Z401 u68 68)⟩,⟨(R Z1381 u19 19),Z5363,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R u112 Z2070 112),(R Z5976 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2936 113),(R (R Z6773 u68 68) u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z645,Z4929,(R Z7366 u75 75),Z645⟩,⟨(R u96 Z1556 96),Z5558,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2243 48),Z6168,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3152,(R Z6880 u68 68),Z3152,Z3152⟩⟩,⟨⟨Z883,Z5058,Z7510,Z883⟩,⟨Z1751,Z5681,Z1751,Z1751⟩,⟨(R u112 Z2386 112),Z6346,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,Z7032,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z282,Z4172,Z7161,Z282⟩,⟨Z1188,Z5217,Z7741,Z1188⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨(R u118 Z2763 118),Z6712,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z486,Z4775,Z7282,Z486⟩,⟨(R u96 Z1444 96),Z5410,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2130,(R Z6016 u68 68),Z2130,Z2130⟩,⟨Z3005,(R (R Z6795 u68 68) u89 89),Z3005,Z3005⟩⟩,⟨⟨Z670,Z4981,Z7399,Z670⟩,⟨(R u32 Z1582 32),Z5582,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),Z6232,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 (R u118 Z3202 118) 122),(R Z6920 u75 75),(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5078,Z7539,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5713,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2428 112),Z6464,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3564,(R (R Z7057 u75 75) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z4432,Z7188,(R u3 Z305 3)⟩,⟨(R u96 Z1232 96),Z5251,Z7786,(R u96 Z1232 96)⟩,⟨Z2013,Z5852,Z2013,Z2013⟩,⟨Z2796,(R Z6733 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z506,Z4855,(R Z7310 u75 75),Z506⟩,⟨Z1483,Z5453,Z1483,Z1483⟩,⟨(R u122 Z2170 122),Z6074,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3044,(R Z6828 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z714,Z5003,Z7433,Z714⟩,⟨(R u32 Z1636 32),Z5615,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2330,(R Z6264 u75 75),Z2330,Z2330⟩,⟨Z3254,Z6951,Z3254,Z3254⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5122,Z7650,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1858,Z5736,Z1858,Z1858⟩,⟨(R u48 Z2471 48),(R Z6530 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3680,Z7080,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3716,Z7086,(R u65 Z23 65)⟩,⟨Z1077,Z5129,Z7656,Z1077⟩,⟨(R Z1869 u68 68),Z5743,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u112 Z2476 112),Z6536,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z320,Z4512,Z7201,Z320⟩,⟨(R u96 Z1242 96),Z5259,Z7802,(R u96 Z1242 96)⟩,⟨Z2019,Z5862,Z2019,Z2019⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6739 u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z511,Z4862,(R Z7319 u75 75),Z511⟩,⟨Z1500,Z5466,Z1500,Z1500⟩,⟨(R u122 Z2178 122),Z6102,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3051 u115 115),(R (R Z6833 u68 68) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z723,Z5014,(R Z7442 u89 89),Z723⟩,⟨(R u96 Z1644 96),Z5623,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2337,(R Z6278 u75 75),Z2337,Z2337⟩,⟨Z3262,Z6976,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3832,(R Z7120 u89 89),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1126,Z5156,Z7687,Z1126⟩,⟨Z1920,Z5768,Z1920,Z1920⟩,⟨Z2645,Z6580,Z2645,Z2645⟩⟩,⟨⟨Z359,Z4644,(R Z7239 u89 89),Z359⟩,⟨(R Z1333 u58 58),Z5296,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u48 Z2041 48),(R Z5957 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2866 u54 54),(R Z6760 u68 68),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z614 u75 75),Z4910,(R (R Z7351 u75 75) u89 89),(R Z614 u75 75)⟩,⟨(R u32 Z1523 32),Z5507,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z6142,Z2223,Z2223⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z6856 u68 68),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z774,Z5040,Z7473,Z774⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5652,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2359 48),Z6314,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3392,Z7008,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3886,Z7144,(R u65 Z237 65)⟩,⟨Z1163,Z5184,(R Z7710 u89 89),Z1163⟩,⟨(R u118 Z1956 118),Z5805,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6640,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4743,Z7264,(R u65 Z441 65)⟩,⟨Z1413,Z5371,Z1413,Z1413⟩,⟨Z2083,(R Z5990 u68 68),Z2083,Z2083⟩,⟨(R u122 Z2982 122),(R Z6781 u68 68),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z654,Z4951,(R Z7373 u75 75),Z654⟩,⟨Z1570,Z5564,Z1570,Z1570⟩,⟨(R u48 Z2254 48),Z6186,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z6892,Z3158,Z3158⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5063,(R Z7515 u89 89),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1762 u114 114),Z5691,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2401,Z6366,Z2401,Z2401⟩,⟨Z3458,Z7041,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z289,Z4236,(R Z7174 u75 75),Z289⟩,⟨Z1198,Z5230,Z7764,Z1198⟩,⟨Z1992,Z5833,Z1992,Z1992⟩,⟨(R u118 Z2774 118),(R Z6717 u68 68),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z495,Z4811,(R (R Z7296 u75 75) u89 89),Z495⟩,⟨(R u96 Z1452 96),Z5416,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z6800 u68 68),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z679,Z4989,Z7404,Z679⟩,⟨(R u96 Z1603 96),Z5590,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2303,(R Z6245 u75 75),Z2303,Z2303⟩,⟨Z3228,(R Z6925 u75 75),Z3228,Z3228⟩⟩,⟨⟨(R u83 Z1016 83),Z5100,Z7563,(R u83 Z1016 83)⟩,⟨Z1824,Z5720,Z1824,Z1824⟩,⟨(R u112 Z2433 112),Z6488,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3591,(R Z7062 u75 75),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3759,Z7094,(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R Z1091 u81 81),Z5137,Z7661,(R Z1091 u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5747,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2480 112),Z6556,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z335,Z4556,Z7213,Z335⟩,⟨Z1255,Z5265,Z7822,Z1255⟩,⟨Z2023,Z5867,Z2023,Z2023⟩,⟨Z2827,(R Z6744 u68 68),Z2827,Z2827⟩⟩,⟨⟨(R u3 Z520 3),Z4876,(R Z7335 u75 75),(R u3 Z520 3)⟩,⟨Z1508,Z5483,Z1508,Z1508⟩,⟨(R u122 Z2182 122),Z6112,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3078 u58 58),(R Z6839 u68 68),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z737,Z5020,Z7446,Z737⟩,⟨(R u96 Z1648 96),Z5630,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2341,(R Z6287 u75 75),Z2341,Z2341⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6983 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3864,(R Z7127 u89 89),(R u3 Z150 3)⟩,⟨(R u118 Z1130 118),Z5163,(R Z7691 u89 89),(R u118 Z1130 118)⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6600,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z374,Z4688,(R Z7246 u89 89),Z374⟩,⟨(R u122 Z1351 122),Z5304,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2048 48),(R Z5962 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u118 Z2878 118),(R (R Z6765 u68 68) u75 75),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z621,Z4915,(R Z7355 u75 75),Z621⟩,⟨(R u32 Z1533 32),Z5519,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨Z3132,(R Z6863 u68 68),Z3132,Z3132⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5046,Z7488,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5661,Z1723,Z1723⟩,⟨(R u48 Z2363 48),Z6322,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3397,Z7014,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z247,Z4100,Z7150,Z247⟩,⟨(R u83 Z1175 83),Z5191,(R Z7719 u89 89),(R u83 Z1175 83)⟩,⟨(R u118 Z1960 118),Z5815,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2718 113),Z6652,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z471,Z4757,Z7270,Z471⟩,⟨(R u32 Z1424 32),Z5389,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z5998 u68 68),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u122 Z2991 122),(R Z6785 u68 68),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z660,Z4964,(R Z7379 u75 75),Z660⟩,⟨(R u32 Z1575 32),Z5570,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z6202,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3182 u54 54),(R Z6901 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z926,Z5067,Z7527,Z926⟩,⟨(R u3 Z1774 3),Z5700,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2405 48),Z6388,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3528,Z7046,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z294,Z4280,(R Z7179 u75 75),Z294⟩,⟨(R u32 Z1210 32),Z5237,Z7774,(R u32 Z1210 32)⟩,⟨Z1998,Z5838,Z1998,Z1998⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6722 u68 68),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z499,Z4833,(R Z7300 u75 75),Z499⟩,⟨Z1466,Z5430,Z1466,Z1466⟩,⟨(R Z2157 u58 58),Z6042,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3029,(R Z6819 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z695,Z4995,(R Z7423 u89 89),Z695⟩,⟨(R u96 Z1607 96),Z5599,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2314,(R (R Z6250 u75 75) u89 89),Z2314,Z2314⟩,⟨Z3236,(R Z6931 u75 75),Z3236,Z3236⟩⟩,⟨⟨(R u83 Z1024 83),Z5114,(R Z7636 u89 89),(R u83 Z1024 83)⟩,⟨Z1834,Z5727,Z1834,Z1834⟩,⟨(R u112 Z2437 112),(R Z6498 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3617,Z7068,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3763,Z7110,(R u65 Z69 65)⟩,⟨Z1101,Z5144,Z7669,Z1101⟩,⟨Z1900,Z5751,Z1900,Z1900⟩,⟨(R u112 Z2484 112),Z6569,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z342,Z4576,Z7229,Z342⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5271,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2027,Z5871,Z2027,Z2027⟩,⟨(R Z2836 u115 115),(R Z6749 u68 68),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z531,Z4888,(R Z7341 u75 75),Z531⟩,⟨(R Z1515 u89 89),Z5489,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2202,Z6124,Z2202,Z2202⟩,⟨(R u122 Z3093 122),(R Z6844 u68 68),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z747,Z5027,Z7455,Z747⟩,⟨(R u96 Z1652 96),Z5636,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2345,Z6294,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6992,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u132 132),Z3876,Z7131,(R (R Z167 u2 2) u132 132)⟩,⟨(R u118 Z1137 118),Z5172,(R Z7697 u89 89),(R u118 Z1137 118)⟩,⟨(R Z1945 u54 54),Z5784,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2672,Z6616,Z2672,Z2672⟩⟩,⟨⟨Z382,Z4720,Z7250,Z382⟩,⟨Z1360,Z5311,Z1360,Z1360⟩,⟨(R u112 Z2064 112),(R Z5970 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R u113 Z2927 113) 122),(R (R Z6770 u68 68) u75 75),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z4924,(R Z7362 u75 75),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1547 96),Z5543,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2240 u75 75),Z6163,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3147,(R Z6872 u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5055,Z7504,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5671,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2377 112),Z6336,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,Z7020,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z267,Z4160,Z7156,Z267⟩,⟨(R u83 Z1185 83),Z5203,Z7737,(R u83 Z1185 83)⟩,⟨Z1968,Z5824,Z1968,Z1968⟩,⟨(R u113 Z2725 113),Z6696,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4769,Z7276,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1431 32),Z5395,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2116,(R Z6006 u68 68),Z2116,Z2116⟩,⟨(R u122 (R Z2997 u114 114) 122),(R Z6791 u68 68),(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z667,Z4974,(R Z7393 u75 75),Z667⟩,⟨(R u32 Z1579 32),Z5579,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2275 112),Z6220,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u122 Z3191 122),Z6911,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5071,Z7535,(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1812 u115 115),Z5707,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2409 48),Z6458,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3536,(R Z7053 u75 75),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z298,Z4344,(R Z7184 u75 75),Z298⟩,⟨(R u32 Z1219 32),Z5247,Z7780,(R u32 Z1219 32)⟩,⟨Z2007,Z5846,Z2007,Z2007⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6729 u68 68),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z503,Z4850,(R Z7306 u75 75),Z503⟩,⟨Z1479,Z5438,Z1479,Z1479⟩,⟨Z2164,Z6062,Z2164,Z2164⟩,⟨Z3037,(R Z6823 u68 68),Z3037,Z3037⟩⟩,⟨⟨Z704,Z5000,Z7427,Z704⟩,⟨(R u32 Z1629 32),Z5610,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,(R Z6258 u75 75),Z2326,Z2326⟩,⟨Z3251,Z6937,Z3251,Z3251⟩⟩,⟨⟨Z1042,Z5118,Z7644,Z1042⟩,⟨Z1850,Z5731,Z1850,Z1850⟩,⟨(R u48 Z2462 48),(R Z6508 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3672,Z7074,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3828,Z7116,(R u3 (R u1 Z89 1) 3)⟩,⟨(R Z1119 u54 54),Z5150,Z7676,(R Z1119 u54 54)⟩,⟨Z1907,Z5764,Z1907,Z1907⟩,⟨(R u113 Z2516 113),Z6573,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z349 u67 67),Z4600,Z7234,(R Z349 u67 67)⟩,⟨Z1315,Z5286,Z1315,Z1315⟩,⟨(R u48 Z2032 48),Z5930,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2846,(R Z6755 u68 68),Z2846,Z2846⟩⟩,⟨⟨Z588,Z4904,(R (R Z7345 u75 75) u89 89),Z588⟩,⟨Z1519,Z5498,Z1519,Z1519⟩,⟨Z2208,Z6134,Z2208,Z2208⟩,⟨Z3108,(R Z6849 u68 68),Z3108,Z3108⟩⟩,⟨⟨Z765,Z5034,Z7464,Z765⟩,⟨(R u96 Z1656 96),Z5642,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),(R Z6306 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7002,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3880,Z7137,(R u65 Z227 65)⟩,⟨(R u118 Z1141 118),Z5178,(R Z7703 u89 89),(R u118 Z1141 118)⟩,⟨Z1951,Z5791,Z1951,Z1951⟩,⟨(R (R Z2676 u114 114) u115 115),Z6624,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z403,Z4736,Z7258,Z403⟩,⟨(R Z1385 u19 19),Z5365,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u112 Z2071 112),(R Z5981 u68 68),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u122 Z2973 122),(R (R Z6775 u68 68) u75 75),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z648,Z4930,(R Z7368 u75 75),Z648⟩,⟨(R u96 Z1557 96),Z5560,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2247 48),(R Z6170 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3153,(R Z6883 u68 68),Z3153,Z3153⟩⟩,⟨⟨Z894,Z5059,Z7511,Z894⟩,⟨Z1753,Z5682,Z1753,Z1753⟩,⟨(R u112 Z2387 112),Z6348,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,Z7033,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z283,Z4184,Z7168,Z283⟩,⟨(R u83 Z1191 83),Z5220,Z7744,(R u83 Z1191 83)⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨(R u118 Z2764 118),(R Z6713 u68 68),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z488,Z4778,Z7289,Z488⟩,⟨(R u96 Z1445 96),Z5411,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2131,(R Z6022 u68 68),Z2131,Z2131⟩,⟨Z3006,(R Z6796 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z671,Z4982,(R Z7400 u89 89),Z671⟩,⟨(R u96 Z1599 96),Z5583,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),(R Z6234 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,(R (R Z6921 u75 75) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5083,Z7542,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1818,Z5714,Z1818,Z1818⟩,⟨(R u112 Z2429 112),Z6466,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3566,(R Z7058 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z4436,Z7190,(R u3 Z306 3)⟩,⟨(R u96 Z1235 96),Z5252,Z7792,(R u96 Z1235 96)⟩,⟨Z2014,Z5855,Z2014,Z2014⟩,⟨Z2797,(R Z6734 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z507,Z4857,(R Z7311 u75 75),Z507⟩,⟨Z1484,Z5455,Z1484,Z1484⟩,⟨Z2171,Z6076,Z2171,Z2171⟩,⟨(R Z3046 u115 115),(R (R Z6829 u68 68) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z716,Z5005,(R Z7434 u89 89),Z716⟩,⟨(R u32 Z1638 32),Z5616,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2331,(R Z6266 u75 75),Z2331,Z2331⟩,⟨Z3258,(R Z6971 u89 89),Z3258,Z3258⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5125,Z7651,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1865,Z5737,Z1865,Z1865⟩,⟨(R u112 Z2472 112),(R Z6532 u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3684,Z7081,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7087,(R u65 Z28 65)⟩,⟨Z1083,Z5131,Z7658,Z1083⟩,⟨(R Z1870 u68 68),Z5744,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2477 112),Z6540,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z324 u5 5) u135 135),Z4516,Z7206,(R (R Z324 u5 5) u135 135)⟩,⟨(R u96 Z1244 96),Z5261,Z7804,(R u96 Z1244 96)⟩,⟨Z2020,Z5864,Z2020,Z2020⟩,⟨Z2821,(R Z6740 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u3 Z517 3),Z4863,(R (R Z7332 u75 75) u89 89),(R u3 Z517 3)⟩,⟨Z1502,Z5471,Z1502,Z1502⟩,⟨(R u122 Z2179 122),(R Z6106 u75 75),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3052,(R (R Z6835 u68 68) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z724,Z5015,(R Z7443 u89 89),Z724⟩,⟨(R u96 Z1645 96),Z5624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2338,(R Z6280 u75 75),Z2338,Z2338⟩,⟨Z3264,Z6978,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3859,(R Z7121 u89 89),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1127,Z5158,(R Z7688 u89 89),Z1127⟩,⟨Z1922,Z5772,Z1922,Z1922⟩,⟨Z2646,Z6588,Z2646,Z2646⟩⟩,⟨⟨Z365,Z4648,(R Z7240 u89 89),Z365⟩,⟨Z1347,Z5298,Z1347,Z1347⟩,⟨(R u48 Z2044 48),(R Z5958 u68 68),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2867 118),(R Z6762 u68 68),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4911,(R (R Z7352 u75 75) u89 89),(R (R Z616 u68 68) u75 75)⟩,⟨(R u32 Z1530 32),Z5508,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2226,Z6144,Z2226,Z2226⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6859 u68 68),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z775 u75 75),Z5041,Z7478,(R Z775 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2360 48),Z6316,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3393,Z7009,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4012,Z7145,(R u65 Z238 65)⟩,⟨Z1164,Z5185,(R Z7711 u89 89),Z1164⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6648,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4744,Z7265,(R u65 Z450 65)⟩,⟨(R u32 Z1414 32),Z5372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2084,(R Z5992 u68 68),Z2084,Z2084⟩,⟨(R u122 Z2984 122),(R (R Z6782 u68 68) u89 89),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z656,Z4957,(R Z7375 u75 75),Z656⟩,⟨Z1572,Z5565,Z1572,Z1572⟩,⟨(R u48 Z2255 48),(R Z6192 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6893,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z920,Z5064,(R Z7518 u89 89),Z920⟩,⟨(R Z1763 u114 114),Z5692,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2402 48),Z6368,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7042 u89 89),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z290,Z4248,(R Z7176 u75 75),Z290⟩,⟨Z1201,Z5233,Z7765,Z1201⟩,⟨Z1993,Z5834,Z1993,Z1993⟩,⟨(R u118 Z2775 118),(R Z6719 u68 68),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z496,Z4812,(R Z7297 u75 75),Z496⟩,⟨(R u96 Z1456 96),Z5417,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2138,Z6034,Z2138,Z2138⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6802 u68 68),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z680,Z4990,Z7407,Z680⟩,⟨(R u96 Z1604 96),Z5592,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2307,(R Z6246 u75 75),Z2307,Z2307⟩,⟨Z3229,(R Z6926 u75 75),Z3229,Z3229⟩⟩,⟨⟨(R u83 Z1017 83),Z5101,(R Z7633 u89 89),(R u83 Z1017 83)⟩,⟨Z1828,Z5723,Z1828,Z1828⟩,⟨(R u112 Z2434 112),Z6490,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3614,(R Z7064 u75 75),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3760,(R Z7107 u89 89),(R u65 Z66 65)⟩,⟨(R Z1093 u81 81),Z5139,Z7663,(R Z1093 u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5748,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2481 112),Z6564,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z336,Z4560,Z7214,Z336⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5266,Z7828,(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2024,Z5868,Z2024,Z2024⟩,⟨Z2833,(R Z6746 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z522,Z4878,(R Z7336 u75 75),Z522⟩,⟨Z1512,Z5484,Z1512,Z1512⟩,⟨Z2184,Z6114,Z2184,Z2184⟩,⟨(R u122 Z3080 122),(R Z6840 u68 68),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z738,Z5022,Z7452,Z738⟩,⟨(R u96 Z1649 96),Z5631,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2342,(R Z6288 u75 75),Z2342,Z2342⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6984 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3873,Z7128,Z158⟩,⟨(R u118 Z1131 118),Z5164,(R Z7693 u89 89),(R u118 Z1131 118)⟩,⟨Z1929,Z5778,Z1929,Z1929⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6602,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨Z377,Z4692,(R Z7247 u89 89),Z377⟩,⟨(R u122 Z1352 122),Z5305,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u48 Z2050 48),(R Z5963 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2891,(R (R Z6767 u68 68) u75 75),Z2891,Z2891⟩⟩,⟨⟨Z622,Z4916,(R Z7358 u75 75),Z622⟩,⟨(R u32 Z1534 32),Z5535,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2237 u75 75),Z6156,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3134,(R Z6865 u68 68),Z3134,Z3134⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5049,(R Z7501 u89 89),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5662,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2364 48),Z6324,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3399,Z7015,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z261,Z4124,Z7151,Z261⟩,⟨Z1177,Z5192,Z7733,Z1177⟩,⟨(R u118 Z1962 118),Z5816,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4758,Z7271,Z472⟩,⟨(R u32 Z1425 32),Z5391,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2110,(R Z6000 u68 68),Z2110,Z2110⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z6786 u68 68),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z663,Z4965,(R Z7381 u75 75),Z663⟩,⟨(R u32 Z1576 32),Z5571,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z6204,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6905,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5068,Z7530,(R (R Z931 u81 81) u114 114)⟩,⟨(R u3 Z1783 3),Z5701,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2406 48),Z6400,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3531,Z7049,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z295,Z4288,(R Z7180 u75 75),Z295⟩,⟨(R u32 Z1215 32),Z5238,Z7775,(R u32 Z1215 32)⟩,⟨Z1999,Z5841,Z1999,Z1999⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6723 u68 68),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z500,Z4841,(R Z7301 u75 75),Z500⟩,⟨Z1471,Z5432,Z1471,Z1471⟩,⟨Z2158,Z6044,Z2158,Z2158⟩,⟨Z3031,(R Z6820 u68 68),Z3031,Z3031⟩⟩,⟨⟨Z697,Z4996,Z7424,Z697⟩,⟨(R u96 Z1608 96),Z5602,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2315,(R (R Z6252 u75 75) u89 89),Z2315,Z2315⟩,⟨Z3248,Z6932,Z3248,Z3248⟩⟩,⟨⟨Z1028,Z5115,(R Z7639 u89 89),Z1028⟩,⟨Z1845,Z5728,Z1845,Z1845⟩,⟨(R u48 Z2456 48),(R Z6500 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3618,(R Z7071 u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3764,Z7111,(R u65 Z70 65)⟩,⟨Z1103,Z5145,Z7671,Z1103⟩,⟨Z1901,Z5752,Z1901,Z1901⟩,⟨(R u112 Z2485 112),Z6570,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z346,Z4584,Z7230,Z346⟩,⟨Z1307,Z5272,Z1307,Z1307⟩,⟨Z2028,Z5872,Z2028,Z2028⟩,⟨(R Z2838 u115 115),(R Z6752 u68 68),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R u3 Z532 3),Z4900,(R Z7342 u75 75),(R u3 Z532 3)⟩,⟨Z1516,Z5492,Z1516,Z1516⟩,⟨Z2203,(R Z6126 u89 89),Z2203,Z2203⟩,⟨(R u122 Z3094 122),(R Z6846 u68 68),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z748,Z5028,Z7457,Z748⟩,⟨(R u96 Z1653 96),Z5637,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2346,Z6296,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6994,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3877,Z7133,(R u65 Z221 65)⟩,⟨Z1138,Z5173,(R Z7698 u89 89),Z1138⟩,⟨Z1946,Z5785,Z1946,Z1946⟩,⟨Z2673,Z6621,Z2673,Z2673⟩⟩,⟨⟨Z383,Z4728,Z7255,Z383⟩,⟨Z1376,Z5312,Z1376,Z1376⟩,⟨(R u112 Z2065 112),(R Z5972 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2930 113),(R (R Z6771 u68 68) u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4926,(R Z7363 u75 75),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1548 96),Z5547,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2241 u75 75),Z6164,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3150,(R Z6873 u68 68),Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5056,Z7505,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5679,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2378 112),Z6342,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,Z7021,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z277,Z4164,Z7157,Z277⟩,⟨(R u83 Z1186 83),Z5211,Z7739,(R u83 Z1186 83)⟩,⟨(R u118 Z1969 118),Z5825,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2726 113),Z6700,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4773,Z7277,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),Z5402,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2121,(R Z6008 u68 68),Z2121,Z2121⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z6792 u68 68),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z668,Z4977,(R Z7394 u75 75),Z668⟩,⟨(R u32 Z1580 32),Z5580,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),Z6228,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u118 Z3193 118),(R Z6917 u75 75),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u83 Z967 83),Z5072,Z7537,(R u83 Z967 83)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5710,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2410 48),Z6460,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,(R Z7054 u75 75),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z299,Z4384,(R Z7186 u75 75),Z299⟩,⟨(R u32 Z1221 32),Z5248,Z7781,(R u32 Z1221 32)⟩,⟨Z2009,Z5849,Z2009,Z2009⟩,⟨Z2787,(R Z6730 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z504,Z4852,(R Z7308 u75 75),Z504⟩,⟨Z1480,Z5441,Z1480,Z1480⟩,⟨Z2167,Z6068,Z2167,Z2167⟩,⟨Z3038,(R Z6825 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z706,Z5001,Z7430,Z706⟩,⟨(R u32 Z1632 32),Z5611,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2328,(R Z6260 u75 75),Z2328,Z2328⟩,⟨Z3252,Z6939,Z3252,Z3252⟩⟩,⟨⟨Z1044,Z5120,Z7645,Z1044⟩,⟨Z1852,Z5732,Z1852,Z1852⟩,⟨(R u48 Z2465 48),(R Z6512 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3675,Z7075,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3829,Z7117,(R u3 (R u1 Z90 1) 3)⟩,⟨(R Z1121 u54 54),Z5151,Z7677,(R Z1121 u54 54)⟩,⟨Z1911,Z5765,Z1911,Z1911⟩,⟨(R u113 Z2518 113),Z6574,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4604,Z7236,(R Z351 u67 67)⟩,⟨Z1328,Z5287,Z1328,Z1328⟩,⟨(R u48 Z2035 48),Z5951,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2847,(R Z6756 u68 68),Z2847,Z2847⟩⟩,⟨⟨Z590,Z4906,(R (R Z7346 u75 75) u89 89),Z590⟩,⟨(R u32 Z1520 32),Z5501,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨Z3109,(R Z6852 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z766,Z5035,Z7466,Z766⟩,⟨(R u96 Z1657 96),Z5645,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2350 48),(R Z6308 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,Z7003,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3881,Z7138,(R u65 Z231 65)⟩,⟨Z1142,Z5181,(R Z7704 u89 89),Z1142⟩,⟨(R u118 Z1953 118),Z5795,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6628,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R Z404 u68 68),Z4740,Z7259,(R Z404 u68 68)⟩,⟨(R u83 Z1395 83),Z5368,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u112 Z2073 112),(R Z5982 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u122 Z2975 122),(R (R Z6777 u68 68) u75 75),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z650,Z4931,(R Z7369 u75 75),Z650⟩,⟨(R u96 Z1558 96),Z5561,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2248 48),(R Z6172 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R Z6885 u75 75),Z3155,Z3155⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z5060,(R Z7512 u89 89),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1756,Z5684,Z1756,Z1756⟩,⟨(R u112 Z2388 112),Z6356,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3454,(R Z7037 u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z286,Z4212,Z7169,Z286⟩,⟨(R u83 Z1192 83),Z5221,Z7746,(R u83 Z1192 83)⟩,⟨Z1989,Z5830,Z1989,Z1989⟩,⟨(R u118 Z2768 118),(R Z6714 u68 68),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z489,Z4779,Z7292,Z489⟩,⟨(R u96 Z1446 96),Z5413,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2133,(R Z6025 u68 68),Z2133,Z2133⟩,⟨Z3009,(R Z6797 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z676,Z4984,Z7401,Z676⟩,⟨(R u96 Z1600 96),Z5585,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),(R Z6236 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R Z6922 u75 75),Z3222,Z3222⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5087,Z7544,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1819,Z5715,Z1819,Z1819⟩,⟨(R u112 Z2430 112),Z6468,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3569,(R Z7059 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z308,Z4444,(R Z7191 u89 89),Z308⟩,⟨(R u96 Z1236 96),Z5253,Z7793,(R u96 Z1236 96)⟩,⟨Z2015,Z5856,Z2015,Z2015⟩,⟨Z2807,(R Z6736 u68 68),Z2807,Z2807⟩⟩,⟨⟨Z508,Z4858,(R Z7312 u75 75),Z508⟩,⟨Z1485,Z5459,Z1485,Z1485⟩,⟨(R u122 Z2172 122),Z6088,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R Z3047 u115 115),(R (R Z6830 u68 68) u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z718,Z5007,(R Z7435 u89 89),Z718⟩,⟨(R u32 Z1640 32),Z5618,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2332,(R Z6268 u75 75),Z2332,Z2332⟩,⟨Z3259,Z6973,Z3259,Z3259⟩⟩,⟨⟨Z1070,Z5126,Z7652,Z1070⟩,⟨(R Z1866 u68 68),Z5738,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u112 Z2473 112),Z6533,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3708,Z7083,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34982 ok34982)
