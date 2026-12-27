import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32510 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3424597) (lf 2113540) (lf 2113540)) (node (lf 1333096279248805896) (lf 9150566931048665137180) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 990906280989769868) (lf 7453160220494521352200) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792233005) (lf 909809593067536406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 963877532842246168) (lf 95118293049483) (lf 95118293049483)) (node (lf 168228903354419) (lf 8043681238323460374586) (lf 168228903354419) (lf 168228903354419)) (node (lf 46734814781461) (lf 6051225687487578062860) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 90167201579044) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46732801187861) (lf 6641584554839210524696) (lf 46732801187861) (lf 46732801187861)) (node (lf 104466222637210) (lf 90170758299668) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885013) (lf 9224110705267177717774) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 135247849619498) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1286173) (lf 9298059816646293913624) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 137449758998570) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 130849266090004) (lf 8523604055) (lf 8523604055)) (node (lf 3277083) (lf 1071967769371164740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483200005) (lf 3211631) (lf 2483200005) (lf 2483200005)) (node (lf 163831125213227) (lf 7896017198347805163550) (lf 163831125213227) (lf 163831125213227)) (node (lf 113813078204559) (lf 9224110701968642834440) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 9002956946363166375958) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1171471) (lf 8043483056850111528976) (lf 1171471) (lf 1171471)) (node (lf 134153036562613) (lf 88519813005320) (lf 134153036562613) (lf 134153036562613)) (node (lf 48934106587207) (lf 9224110704167666089996) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 945846087204765732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118207768879251) (lf 7527046284777389129752) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107741) (lf 137449758998548) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 1125977980356034574) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 130849266565162) (lf 2105593) (lf 2105593))) (node (node (lf 1302559) (lf 6420178592157042720796) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 135250735710276) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778321) (lf 945866977925742612) (lf 778321) (lf 778321)) (node (lf 3309867) (lf 1126034055449444420) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152083657170948) (lf 3408249) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103365704188044) (lf 8043699237328807100446) (lf 103365704188044) (lf 103365704188044)) (node (lf 5436416017) (lf 891787497708224520) (lf 5436416017) (lf 5436416017)) (node (lf 16846315731) (lf 9076536759274302636058) (lf 16846315731) (lf 16846315731))) (node (node (lf 927828394321764490) (lf 7822320286348798918672) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1515577) (lf 141296639574028) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1071933684510654476) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067163867) (lf 9002920925262728740900) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 828750302635278472) (lf 7379508360984463310872) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341883) (lf 945844442769276954) (lf 8523341883) (lf 8523341883)) (node (lf 138003407790235) (lf 82470620020756) (lf 138003407790235) (lf 138003407790235)) (node (lf 3514795) (lf 137447141310514) (lf 3514795) (lf 3514795))) (node (node (lf 122606218043535) (lf 8043537106642709839900) (lf 122606218043535) (lf 122606218043535)) (node (lf 14564270217) (lf 1098993768604794962) (lf 14564270217) (lf 14564270217)) (node (lf 1777825) (lf 8781343815899115896854) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 1126010965705195594) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10403029131) (lf 3473789) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 7527055302971760164908) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 9224470989938833129480) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135043461982863540) (lf 891797395863027738) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 114908697059465) (lf 6346391613663047041048) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 1125988426924900364) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 675618016679084046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 9224471005331995918372) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102815008792731) (lf 7379535382582227583000) (lf 102815008792731) (lf 102815008792731)) (node (lf 516157) (lf 90170758889508) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1125990074983677972) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 135247849947186) (lf 3178773) (lf 3178773))) (node (node (lf 3557138469) (lf 7379535384781250838556) (lf 3557138469) (lf 3557138469)) (node (lf 8634058123378647646346) (lf 639585918440816648) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16711753897) (lf 909809593067323414) (lf 16711753897) (lf 16711753897)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 11342749833) (lf 7379454321087469649950) (lf 11342749833) (lf 11342749833)) (node (lf 52232104534087) (lf 6051225685288554807304) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 1098960780235669526) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95117487743109) (lf 878304192522305566) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 8043735281518988918842) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 7305604284502109274124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822294) (lf 1125990074983727140) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 10182981059645284720644) (lf 7527028270378879615000) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 137451571470490) (lf 10804936724) (lf 137451571470490) (lf 137451571470490)) (node (lf 16711884953) (lf 78072573673486) (lf 16711884953) (lf 16711884953)) (node (lf 140204578824383) (lf 1126008766681628714) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 33537051025421) (lf 7896134288639582126104) (lf 33537051025421) (lf 33537051025421)) (node (lf 1663171) (lf 115459526115378) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 111055641018388) (lf 8523603999) (lf 8523603999)) (node (lf 3391773) (lf 115455969345604) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 7379535385880762466334) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439662223) (lf 945830694041763848) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788145326) (lf 1125982378402873366) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 43433863667727) (lf 7526983229984559317008) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 88519813185544) (lf 1499191) (lf 1499191)) (node (lf 52232641470487) (lf 76973062045708) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812229816) (lf 1107975676206022692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 118209782210711) (lf 6862972505321892069400) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091067) (lf 909815645481811990) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 9224263827654508593166) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 1099009158747635754) (lf 3219847) (lf 3219847))) (node (node (lf 34636696870927) (lf 7379409283991684235292) (lf 34636696870927) (lf 34636696870927)) (node (lf 118211393167559) (lf 108862456561734) (lf 118211393167559) (lf 118211393167559)) (node (lf 729121) (lf 115455969345556) (lf 729121) (lf 729121)) (node (lf 3457325) (lf 945864780647383110) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637770743823) (lf 8855419026968287068190) (lf 34637770743823) (lf 34637770743823)) (node (lf 16174948559) (lf 1071931485487398920) (lf 16174948559) (lf 16174948559)) (node (lf 68727597867093) (lf 84669643440154) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 5829873772398985314328) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 1157515273583230988) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631447) (lf 891789699281633292) (lf 122609976631447) (lf 122609976631447)) (node (lf 138004481663163) (lf 8781596025174830497828) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 972878685320454280) (lf 8043591147639215128600) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341871) (lf 1125988427864424474) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029609626) (lf 84665750994964) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 1107994367903711282) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104910) (lf 6715398554930970476572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 181424653697099) (lf 1108019659557224564) (lf 181424653697099) (lf 181424653697099)) (node (lf 1925315) (lf 738672806824542230) (lf 1925315) (lf 1925315)) (node (lf 3440961) (lf 1108016358136594540) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 7583703057) (lf 7379508373079091216430) (lf 7583703057) (lf 7583703057)) (node (lf 118211795902611) (lf 7305550241306580729868) (lf 118211795902611) (lf 118211795902611)) (node (lf 2023543) (lf 909811794372542490) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850312) (lf 6862900447727854010392) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1531963) (lf 88520215838734) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 693632411296284686) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245789) (lf 111055640870954) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120407060603019) (lf 7896044216647034552344) (lf 120407060603019) (lf 120407060603019)) (node (lf 466993) (lf 1107975679092113444) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 111055640805396) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 1108019656671526962) (lf 3162391) (lf 3162391))) (node (node (lf 99517145063557) (lf 7896044218846057807900) (lf 99517145063557) (lf 99517145063557)) (node (lf 51132458688581) (lf 738665108095533064) (lf 51132458688581) (lf 51132458688581)) (node (lf 16644636840) (lf 1098960780235456534) (lf 16644636840) (lf 16644636840)) (lf 3293515)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 8043555122140730982430) (lf 12416524425) (lf 12416524425)) (node (lf 61029271330887) (lf 738665109035188232) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648379043718479918) (lf 891795196839772182) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 112711552835717) (lf 981891933633462330) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 9298140900131284402234) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206611) (lf 738667308058443788) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050111280234678) (lf 945846087204618276) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 47830836387863) (lf 8043537104443686584344) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124077) (lf 111061479538708) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905947) (lf 1125977980355887118) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881518900173848766) (lf 1098989367538040874) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 85837127663781805736280076) (lf 9371873814539030609944) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4899512325) (lf 108862456250436) (lf 4899512325) (lf 4899512325)) (node (lf 14967070879) (lf 134148203773972) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 130849266565188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271621) (lf 3482023) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403915789) (lf 7896044219945569435678) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 1125974681820938248) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194321) (lf 738675004639838234) (lf 16175194321) (lf 16175194321))) (node (node (lf 1216014783430770703) (lf 7527046280379342618640) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 65425170161687) (lf 945830694041690120) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641372183) (lf 945832893065084940) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727731871803) (lf 891802893421166628) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963870386419859607) (lf 7822203197156533583896) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12684992669) (lf 1098960781108477974) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 1107963581578444814) (lf 138003676356819) (lf 138003676356819)) (node (lf 3285391) (lf 1126035154961088554) (lf 3285391) (lf 3285391))) (node (node (lf 52228882882575) (lf 7895918118056491204636) (lf 52228882882575) (lf 52228882882575)) (node (lf 117661570228418) (lf 1126008769299300422) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827025) (lf 134148204101652) (lf 1827025) (lf 1827025)) (node (lf 3195187) (lf 1126008766681940038) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702671) (lf 7527046293573482151976) (lf 11879702671) (lf 11879702671)) (node (lf 14027432081) (lf 7453376393276635529224) (lf 14027432081) (lf 14027432081)) (node (lf 136905641320629) (lf 891797393312874522) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44533509398537) (lf 6715317487938654404632) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639529) (lf 891801246301208588) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 9224470992137856385036) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372081034554964132026) (lf 1071946878650515492) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 50031738724379) (lf 7527091320773662916632) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325087) (lf 90170758561828) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 90163309215764) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 1107996566926999602) (lf 3326221) (lf 3326221))) (node (node (lf 270365) (lf 7600842270470639566876) (lf 270365) (lf 270365)) (node (lf 129206509478091) (lf 5682227753418909384712) (lf 129206509478091) (lf 129206509478091)) (node (lf 892997) (lf 738672809508896790) (lf 892997) (lf 892997)) (node (lf 3547567) (lf 1126035154961088620) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143965709) (lf 3539327) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 9371783754641110941742) (lf 16174686383) (lf 16174686383)) (node (lf 8929206034056162730178) (lf 76970377510924) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69826975031351) (lf 1125984577426128922) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161240211) (lf 7822131139562495524888) (lf 14161240211) (lf 14161240211)) (node (lf 67624193450011) (lf 909815644944941070) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 738668407570071566) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 135247849472042) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 102815008776331) (lf 9371783742546483036184) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564849) (lf 10804936746) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 134148203560980) (lf 16980353229) (lf 16980353229)) (node (lf 3293463) (lf 945864778902454340) (lf 3293463) (lf 3293463))) (node (node (lf 98967322140804) (lf 9297996768450533867548) (lf 98967322140804) (lf 98967322140804)) (node (lf 59928551661581) (lf 909801896485748744) (lf 59928551661581) (lf 59928551661581)) (node (lf 137454927306954) (lf 909809593067388950) (lf 137454927306954) (lf 137454927306954)) (lf 3490125)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 12416524453) (lf 6715425577628246376478) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967751) (lf 7748371176069194350600) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735759) (lf 9224263832052555104278) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046280383705464964) (lf 6420169578360718196752) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 10805583892) (lf 134702591025317) (lf 134702591025317)) (node (lf 134154915848402) (lf 7748371178268217606156) (lf 134154915848402) (lf 134154915848402)) (node (lf 113643749955258445950812216) (lf 1107975676205875236) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1252047977422454807) (lf 9371702677753190219800) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094074909) (lf 134151224066068) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 78072573886478) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056889) (lf 1071972167417741354) (lf 1056889) (lf 1056889))) (node (node (lf 121508719730843) (lf 9371909843336049639448) (lf 121508719730843) (lf 121508719730843)) (node (lf 5704818693) (lf 17247862852) (lf 5704818693) (lf 5704818693)) (node (lf 17114587343) (lf 108858899480596) (lf 17114587343) (lf 17114587343)) (node (lf 3506473) (lf 1099009158747635780) (lf 3506473) (lf 3506473)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 9297996769550045495326) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8781650092016033906830) (lf 74774038855688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 7748371185964799000602) (lf 16846332147) (lf 16846332147))) (node (node (lf 113811198713999) (lf 7822257235954015617040) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819292311) (lf 1125988426656464904) (lf 12819292311) (lf 12819292311)) (node (lf 119311441748167) (lf 891789696731480076) (lf 119311441748167) (lf 119311441748167)) (node (lf 13946306041455445753914) (lf 9224263839749136498724) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 84628054252200188107210772) (lf 9297942723055982067736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564735) (lf 88521021210650) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 82467935666196) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 7248314418) (lf 3350935) (lf 3350935))) (node (node (lf 105014032031895) (lf 9297870667660967264284) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270279) (lf 1098989370558283850) (lf 14564270279) (lf 14564270279)) (node (lf 1810641) (lf 6051225692985136201750) (lf 1810641) (lf 1810641)) (node (lf 3326259) (lf 945866979670638666) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900812294115631236) (lf 3342715) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16040583343) (lf 7822320299542938452008) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 9224281838754483224584) (lf 1728595) (lf 1728595)) (node (lf 139104933028021) (lf 1071941381092048922) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82209907429036952849055752) (lf 7600761203478323494936) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 88520082161676) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 78069889138702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084845) (lf 9003083054849314373668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1270064576834273307) (lf 8043600154838469885976) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 17114325175) (lf 909817295487451172) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 945846087204503572) (lf 6241820749) (lf 6241820749)) (node (lf 3440913) (lf 1098993765584617522) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 8043591149838238384156) (lf 1319069) (lf 1319069)) (node (lf 129207314768011) (lf 7305541231908302716936) (lf 129207314768011) (lf 129207314768011)) (node (lf 565285) (lf 9224110709665224228886) (lf 565285) (lf 565285)) (lf 3342661))) (node (node (node (lf 9887652997286160605188) (lf 878300893584719896) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174686377) (lf 7896044232040197341236) (lf 16174686377) (lf 16174686377)) (node (lf 8929206034056095482002) (lf 1107962482066096140) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775538391) (lf 90164517224484) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 46731190542357) (lf 9150296712871999160344) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924883483) (lf 1107974028549603342) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384969) (lf 738668411462385678) (lf 14564384969) (lf 14564384969)) (node (lf 69827243729007) (lf 115454224400426) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8043618172539944263826) (lf 7896107267041817853976) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1548465) (lf 115459526115370) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 108856349179924) (lf 6376087639) (lf 6376087639)) (node (lf 3490073) (lf 1107994367903711300) (lf 3490073) (lf 3490073))) (node (node (lf 1425576) (lf 8043708243428550230044) (lf 1425576) (lf 1425576)) (node (lf 121509793849485) (lf 6051207670890045292552) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 1098960780235522070) (lf 68727060930637) (lf 68727060930637)) (lf 3277139))))) (node (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 10920724719606218129416) (lf 9298140883638609985564) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120960239378572) (lf 675614718144200712) (lf 120960239378572) (lf 120960239378572)) (node (lf 1957999) (lf 945838390623371286) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 878288799225069596) (lf 112710479093899) (lf 112710479093899)) (node (lf 168229171789875) (lf 7822338323837052616762) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327135158293) (lf 693631311247785996) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 1071946878649974820) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801122309) (lf 6715371531134182948888) (lf 46732801122309) (lf 46732801122309)) (node (lf 137451705696443) (lf 141298250317844) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368537) (lf 78068681359374) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 137447141310506) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15944730714125) (lf 9371846792941266337816) (lf 15944730714125) (lf 15944730714125)) (node (lf 1450145) (lf 10805084210) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 135247849472020) (lf 6376054815) (lf 6376054815)) (node (lf 3293467) (lf 1098989367538040900) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630683653) (lf 3244399) (lf 4630683653) (lf 4630683653)) (node (lf 163831125229611) (lf 8043591150937750011934) (lf 163831125229611) (lf 163831125229611)) (node (lf 122609439694991) (lf 74770146476040) (lf 122609439694991) (lf 122609439694991)) (node (lf 1144046262788374734) (lf 1071939182069121046) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 25840603766799) (lf 6346391609265000529936) (lf 25840603766799) (lf 25840603766799)) (node (lf 134152768102564) (lf 725162012505718792) (lf 134152768102564) (lf 134152768102564)) (node (lf 48934106587159) (lf 76969169731596) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130777) (lf 90167201792036) (lf 16712130777) (lf 16712130777))) (node (node (lf 118209782161559) (lf 7600833261072361553944) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 738678859641421846) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 7453376396575170412558) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 134148204101674) (lf 2105585) (lf 2105585))) (node (node (lf 17044242358287) (lf 6641539521041959993372) (lf 17044242358287) (lf 17044242358287)) (node (lf 179225630408775) (lf 137449758998596) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 111057922768916) (lf 761945) (lf 761945)) (node (lf 3326251) (lf 1126035154961088580) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432581) (lf 3424633) (lf 84122371432581) (lf 84122371432581)) (node (lf 846773498580074636) (lf 8043708244528061857822) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965201) (lf 909801896486141960) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163149394130) (lf 9224110711864247484442) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927837190414786698) (lf 7896107262643771342864) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825655861) (lf 725162012774154252) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415255) (lf 1098955282677530636) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067032763) (lf 9076707901557701165092) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 972865490711134344) (lf 7600869289869380583448) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4228309023) (lf 1157540563290570778) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675210) (lf 1098960780235292692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 909835981346619442) (lf 3547567) (lf 3547567))) (node (node (lf 7010483411371519295630) (lf 6862963500321660567580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 972891882211819656) (lf 1126015366369067090) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1712289) (lf 9224065673668950442006) (lf 1712289) (lf 1712289)) (node (lf 3350935) (lf 1098993765584830546) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 3288703017) (lf 7527109346167288709164) (lf 3288703017) (lf 3288703017)) (node (lf 185823505596499) (lf 6051171644292049518604) (lf 185823505596499) (lf 185823505596499)) (node (lf 1117027414004367540) (lf 8781541976481743814682) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 114908697043081) (lf 6420178589958019465240) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416524441) (lf 88520215658510) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 9224047654872394416142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 9224480012531250675748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102814874558611) (lf 7527109335172172431384) (lf 102814874558611) (lf 102814874558611)) (node (lf 516153) (lf 141298250907684) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 3355787284) (lf 14832853205) (lf 14832853205)) (node (lf 3277077) (lf 137447141638194) (lf 3277077) (lf 3277077))) (node (node (lf 3020201989) (lf 7527109337371195686940) (lf 3020201989) (lf 3020201989)) (node (lf 8634058124478159274122) (lf 639585921125171208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16644964552) (lf 945838390623158294) (lf 16644964552) (lf 16644964552)) (lf 3195211)))) (node (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1384613) (lf 8043537107742221467678) (lf 1384613) (lf 1384613)) (node (lf 61028197556295) (lf 693629113969360904) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 1107967979624628246) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112709673787525) (lf 981891931754414110) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538661834789) (lf 8043744288718243676218) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726246480931749908) (lf 693631315676971020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144050661371822262) (lf 90164517290020) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10182981059645553156100) (lf 7600815246673852039192) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 137451705688218) (lf 10805084180) (lf 137451705688218) (lf 137451705688218)) (node (lf 1794139) (lf 1125977980355821582) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106334) (lf 945866977925742634) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237069837) (lf 8043708241229526974488) (lf 51129237069837) (lf 51129237069837)) (node (lf 1728707) (lf 10805411890) (lf 1728707) (lf 1728707)) (node (lf 14967070935) (lf 115454224400404) (lf 14967070935) (lf 14967070935)) (node (lf 3440925) (lf 1071972167417741380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 7527109338470707314718) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532684431) (lf 74774038790152) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696787118) (lf 9224443976037650251798) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1215997190170869775) (lf 8043492064049366286352) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 31339772796951) (lf 88519813251080) (lf 31339772796951) (lf 31339772796951)) (node (lf 65426781003847) (lf 1125976880844193804) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 1125990074983940132) (lf 2056315) (lf 2056315))) (node (node (lf 819742003801809042) (lf 7379481339386699038744) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685058221) (lf 88520753250326) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 909805197302775822) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227907) (lf 1108016358136594474) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915343) (lf 7526983236581629083676) (lf 52228882915343) (lf 52228882915343)) (node (lf 963883583378350274) (lf 108860309078086) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 1071972167417741332) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506477) (lf 1071965570348187718) (lf 3506477) (lf 3506477)))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (node (lf 61027123585067) (lf 9150566932148176764958) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448465) (lf 1098953083654275080) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867061) (lf 84666959151130) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9346855575561) (lf 6198808653873847435288) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 88520081621004) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 8781541968785162420236) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134042) (lf 9002956954059747770404) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1269787) (lf 9150395792063801491480) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 90170758348836) (lf 8523341855) (lf 8523341855)) (node (lf 9224362949183415074970) (lf 84666958954516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178765) (lf 1126008766681628722) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843072142) (lf 6862972507520915324956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 181425459003467) (lf 1126034058066739316) (lf 181425459003467) (lf 181425459003467)) (node (lf 1990851) (lf 7305649325995941199894) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 1126030756914511980) (lf 3473729) (lf 3473729)))) (node (node (node (lf 909811796654784651) (lf 3441023) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879702701) (lf 7896044228741662457902) (lf 11879702701) (lf 11879702701)) (node (lf 120410819158163) (lf 639588120148426764) (lf 120410819158163) (lf 120410819158163)) (node (lf 69827109511255) (lf 945840591391571994) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7674638256168252833928) (lf 7379409281792660979736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 33539064487979) (lf 88520215904270) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901719) (lf 693632412504244238) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245757) (lf 115454224252970) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 120409073885339) (lf 8043618169236979400728) (lf 120409073885339) (lf 120409073885339)) (node (lf 96718788214909369626001440) (lf 1107975676944629796) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 115454224187412) (lf 14832804045) (lf 14832804045)) (node (lf 3211543) (lf 1126034055449444402) (lf 3211543) (lf 3211543))) (node (node (lf 810742502202318980) (lf 8043618171436002656284) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 59928551710789) (lf 74769609424904) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 1107967979624415254) (lf 16846282987) (lf 16846282987)) (lf 3342667)))) (node (node (node (node (lf 872488965) (lf 3375457) (lf 872488965) (lf 872488965)) (node (lf 1515689) (lf 6862972508620426952734) (lf 1515689) (lf 1515689)) (node (lf 61028197523471) (lf 738665110243147784) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740299874350) (lf 8781541974282720559126) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 112711552966797) (lf 7379382255796850196496) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 9371927876426256826426) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716114) (lf 738667309266403340) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2039929) (lf 90167201644580) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 8855193843688383250456) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 115459526115348) (lf 4094124061) (lf 4094124061)) (node (lf 52232909840411) (lf 891790796243107854) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105473) (lf 1107996566926999594) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 7896161310237346398232) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704884293) (lf 111061479538756) (lf 5704884293) (lf 5704884293)) (node (lf 14967038159) (lf 135247849619476) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 134148204101700) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541129293829) (lf 3506545) (lf 22541129293829) (lf 22541129293829)) (node (lf 90673421238059478307602444) (lf 8043618172535514284062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8781587041621250719886) (lf 74771354501128) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194289) (lf 738675005847797786) (lf 16175194289) (lf 16175194289))) (node (node (lf 96216999387275) (lf 7600833256674315042832) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407855638) (lf 945844441561317384) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907479) (lf 76973062111244) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827243499579) (lf 8781541981979301953572) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386419851410) (lf 7895990173451506008088) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 1125988427595989014) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066907) (lf 9224480000436622770190) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293443) (lf 108856349327410) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614550798358) (lf 8043492070646436053020) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 945866983227408458) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 137447141638164) (lf 2105567) (lf 2105567)) (node (lf 3227955) (lf 9224444002425929318470) (lf 3227955) (lf 3227955)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040468655) (lf 7379508369780556333096) (lf 16040468655) (lf 16040468655)) (node (lf 16174948553) (lf 891787500258377736) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 909811792090791962) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907356971112272592904) (lf 6862891440528599253016) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 909815644810723340) (lf 8120639513) (lf 8120639513)) (node (lf 122609976533143) (lf 693632409685622798) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298289549712696230074) (lf 1098968476817391652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 50031738740763) (lf 7600878297068635340824) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325179) (lf 90168611078180) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 90164517175316) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 1126010965704917042) (lf 3211535) (lf 3211535))) (node (node (lf 270361) (lf 8043564128240474112028) (lf 270361) (lf 270361)) (node (lf 129207314784459) (lf 6051162634893771505672) (lf 129207314784459) (lf 129207314784459)) (node (lf 892965) (lf 8781388851895389683734) (lf 892965) (lf 892965)) (node (lf 3178821) (lf 9076897093423981297774) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42334217707533) (lf 878288798956634136) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 8043744282121173909550) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 891789696731086860) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1684415537923153974) (lf 9076870025646728658970) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 115459056910483) (lf 7895918115857467949080) (lf 115459056910483) (lf 115459056910483)) (node (lf 32439015923739) (lf 945844441963970574) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973286937) (lf 738668408778031118) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 137447141163050) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 120409073868947) (lf 7527172385566955733016) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564833) (lf 10805084202) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 135247849406484) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 108858899480644) (lf 3326231) (lf 3326231))) (node (node (lf 98967590576260) (lf 9371783744745506291740) (lf 98967590576260) (lf 98967590576260)) (node (lf 100344237589254090412032012) (lf 945830694041583624) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389533805) (lf 945838390623223830) (lf 8389533805) (lf 8389533805)) (lf 3162451)))) (node (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 6862999530218191224862) (lf 11342749833) (lf 11342749833)) (node (lf 114912858267791) (lf 738665112927502344) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735727) (lf 909809595349286934) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046286980976582794) (lf 6862891436130552741904) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702859460773) (lf 137449759055994) (lf 134702859460773) (lf 134702859460773)) (node (lf 134155184283858) (lf 738667311950757900) (lf 134155184283858) (lf 134155184283858)) (node (lf 13872528070710259286072) (lf 1125990074983792676) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1252047979033067543) (lf 6420241640352802766872) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107765) (lf 141303619682324) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 1071934784022282254) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 1098993765584617514) (lf 1056881) (lf 1056881))) (node (node (lf 990895282853224602) (lf 9372062965723380514840) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11953868503918762827780) (lf 130852689133636) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14966972575) (lf 1098987168514752532) (lf 14966972575) (lf 14966972575)) (node (lf 3195179) (lf 1108016358136594500) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740061028098951421956) (lf 3277175) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 103365905588388) (lf 9371783745845017919518) (lf 103365905588388) (lf 103365905588388)) (node (lf 5436465229) (lf 1071931485487251464) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 738675008532152346) (lf 16443662547) (lf 16443662547))) (node (node (lf 113811198697611) (lf 7896044212248988041232) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577454263) (lf 725157614727577612) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415315) (lf 909804095509397516) (lf 135804250415315) (lf 135804250415315)) (node (lf 1702428837122097210) (lf 7748542328248197529636) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 84628054252200188107210760) (lf 9371729699350954491928) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341815) (lf 88521021358106) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 891795194289242132) (lf 138003407855819) (lf 138003407855819)) (node (lf 3416479) (lf 130849266237490) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076311) (lf 9371657643955939688476) (lf 122606218076311) (lf 122606218076311)) (node (lf 119310502125705) (lf 1107996569813041226) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810593) (lf 693636810550755350) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 1071967769371443274) (lf 3391797) (lf 3391797)))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040452239) (lf 7896107275837910876200) (lf 16040452239) (lf 16040452239)) (node (lf 50033618231379) (lf 1071931485487726600) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 1098962979258925082) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 79724190736521) (lf 7822122132363240767512) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 1071945231396356108) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 1125977980355641358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019293) (lf 9076870031144286797860) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1270064576834289691) (lf 9150404799263056248856) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819226783) (lf 945846087204503585) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 90167201529876) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 1126015363751493682) (lf 3457297) (lf 3457297))) (node (node (lf 1319065) (lf 6863008536317934354460) (lf 1319065) (lf 1319065)) (node (lf 8634058124478226456770) (lf 9002641686692668473352) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712081609) (lf 82466727870486) (lf 16712081609) (lf 16712081609)) (lf 3211591))) (node (node (node (lf 9887797121270329483268) (lf 878301993096364056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686353) (lf 8043618184630142189620) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 1125976880844013580) (lf 1744981) (lf 1744981)) (node (lf 136905775538359) (lf 891802890870800420) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 29138736029701) (lf 9297870665461944008728) (lf 29138736029701) (lf 29138736029701)) (node (lf 94905178124558541550665754) (lf 1125988427059118094) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 8781388847497343172622) (lf 16711885015) (lf 16711885015)) (node (lf 69826975227999) (lf 7248314410) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8043618172539944263818) (lf 8043681219631762702360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548449) (lf 10805411882) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 111055640870932) (lf 6376087631) (lf 6376087631)) (node (lf 3522841) (lf 1126008766681628740) (lf 3522841) (lf 3522841))) (node (node (lf 1491112) (lf 8043735265026314502172) (lf 1491112) (lf 1491112)) (node (lf 120960239378634) (lf 675614714251886600) (lf 120960239378634) (lf 120960239378634)) (node (lf 68727060930605) (lf 1107967979624480790) (lf 68727060930605) (lf 68727060930605)) (lf 3293523))))) (node (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 11879653541) (lf 9371927859933582409756) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 9002686722688942260232) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 82470620397590) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552835723) (lf 878304192388087836) (lf 112711552835723) (lf 112711552835723)) (node (lf 168229171806259) (lf 8043699252721969889338) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135043605) (lf 693631311784656908) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 1098968476816850980) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182836931263069331460) (lf 6862945483724127797272) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1126004373065261210) (lf 10804871188) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885001) (lf 78069889318926) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889967) (lf 909835981346619434) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 33537051025429) (lf 7600977376260437671960) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 108862456250418) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604047) (lf 137447141163028) (lf 8523604047) (lf 8523604047)) (node (lf 3326235) (lf 1107996566926999620) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 6863008537417445982238) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 74771354435592) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374702) (lf 1098960780235997206) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 43432789811215) (lf 6862900443329807499280) (lf 43432789811215) (lf 43432789811215)) (node (lf 134153036538020) (lf 725164211529007112) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426915254343) (lf 76970377691148) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114393) (lf 1071946878650187812) (lf 16712114393) (lf 16712114393))) (node (node (lf 100615985488019) (lf 6641611576436974796824) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107373) (lf 88520752709654) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 891790798793261070) (lf 138003542139091) (lf 138003542139091)) (node (lf 3162371) (lf 135247849947178) (lf 3162371) (lf 3162371))) (node (node (lf 34636696870935) (lf 6715326497336932417564) (lf 34636696870935) (lf 34636696870935)) (node (lf 179226167279687) (lf 909835987185123398) (lf 179226167279687) (lf 179226167279687)) (node (lf 1056861) (lf 1098989367538040852) (lf 1056861) (lf 1056861)) (node (lf 3391789) (lf 909835983628353606) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 8043735266125826129950) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 945830694041976840) (lf 14027448525) (lf 14027448525)) (node (lf 2007157) (lf 84666959085594) (lf 2007157) (lf 2007157))) (node (node (lf 927837191354318991) (lf 8043681215233716191248) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 725164211797442572) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 1107962482066489356) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204578791643) (lf 9224281854147646013476) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 972878685320454294) (lf 7822230218754297856024) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8523341879) (lf 88521021685786) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 1125982378402168852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3383707) (lf 108858899480626) (lf 3383707) (lf 3383707))) (node (node (lf 8191075032088930599054) (lf 7527046286976412385308) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 137449758998636) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 738672805079711766) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375425) (lf 1126015363751706706) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10403045515) (lf 3539325) (lf 10403045515) (lf 10403045515)) (node (lf 3288702993) (lf 8043618180232095678508) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 639588115719241740) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513849524) (lf 9076689881661633511450) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674566190327676371080) (lf 6641539518842936737816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 725164211931660302) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 6051225688587089690638) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 4563812394) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120407060603027) (lf 7600896311467144855576) (lf 120407060603027) (lf 120407060603027)) (node (lf 516145) (lf 1098968479837356068) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 4563746836) (lf 14832853197) (lf 14832853197)) (node (lf 3293461) (lf 1108016358136594482) (lf 3293461) (lf 3293461))) (node (node (lf 3557072901) (lf 7600896313666168111132) (lf 3557072901) (lf 3557072901)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (node (lf 16644964520) (lf 82470620184598) (lf 16644964520) (lf 16644964520)) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3473755) (lf 1597587) (lf 1597587)) (node (lf 11879653513) (lf 6862963501421172195358) (lf 11879653513) (lf 11879653513)) (node (lf 43435743043599) (lf 693629116653715464) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253582) (lf 1125982378402545686) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 112710479126669) (lf 878300894926897196) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 8855419042361449857082) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 9224065668171392303116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028513516011702) (lf 891802890870865956) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1237015) (lf 7822176175558769311768) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 17247535124) (lf 1548349) (lf 1548349)) (node (lf 51133398212635) (lf 78069889384462) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099733975230) (lf 111057922768938) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85835946946058649289785356) (lf 9150512885654113337368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5167980613) (lf 134151224066098) (lf 5167980613) (lf 5167980613)) (node (lf 14967070927) (lf 7248314388) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 1098993765584617540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 90169349832837) (lf 3408241) (lf 90169349832837) (lf 90169349832837)) (node (lf 33538124898317) (lf 7600896314765679738910) (lf 33538124898317) (lf 33538124898317)) (node (lf 131406606491791) (lf 1071931485487185928) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323012656) (lf 9224470997635414523926) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1216014782356914191) (lf 6420241635954756255760) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 65424767508503) (lf 88519813398536) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 76970377756684) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 7453376408669798318116) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 963857191877664914) (lf 7527055291976643887128) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12685058205) (lf 1098960780235382806) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139035) (lf 1071934784022609934) (lf 138003542139035) (lf 138003542139035)) (node (lf 3252619) (lf 1126030756914511914) (lf 3252619) (lf 3252619))) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 113263121064130) (lf 1071965573770756166) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827037) (lf 1126015363751493652) (lf 1827037) (lf 1827037)) (node (lf 3408175) (lf 1098987168515063878) (lf 3408175) (lf 3408175)))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049810447) (lf 9298140884738121613342) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432137) (lf 1107960283043233800) (lf 14027432137) (lf 14027432137)) (node (lf 66528305913909) (lf 891797393312727066) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26939175854089) (lf 6420169582758764707864) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639541) (lf 88520081686540) (lf 8120639541) (lf 8120639541)) (node (lf 118211661586583) (lf 9224263826554996965388) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372081034555501134010) (lf 9076743930354720194596) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 32437673631771) (lf 6863008534118911098904) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325111) (lf 90170758414372) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956382669815962) (lf 84669643309076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244301) (lf 111057922768946) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 7379481341585722294300) (lf 1318945) (lf 1318945)) (node (lf 181425459019851) (lf 1126035157578367094) (lf 181425459019851) (lf 181425459019851)) (node (lf 16242262210) (lf 7453223278585886048278) (lf 16242262210) (lf 16242262210)) (node (lf 3506497) (lf 1108019656671527020) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 8043618181331607306286) (lf 11879702697) (lf 11879702697)) (node (lf 133605361377491) (lf 738667307118788620) (lf 133605361377491) (lf 133605361377491)) (node (lf 69827109511223) (lf 1071941381092376602) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10403111059) (lf 7526983234382605828120) (lf 10403111059) (lf 10403111059)) (node (lf 67624059232283) (lf 88520216051726) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401625) (lf 9224065669270903930894) (lf 5973401625) (lf 5973401625)) (node (lf 139104664395965) (lf 7248166954) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 102815008776339) (lf 9150422813661565763608) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 1125990077601628196) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 7248101396) (lf 16980353237) (lf 16980353237)) (node (lf 3227927) (lf 1126035154961088562) (lf 3227927) (lf 3227927))) (node (node (lf 98967590600869) (lf 8855274910680699322396) (lf 98967590600869) (lf 98967590600869)) (node (lf 42336231399437) (lf 74771354255368) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1125982378402332694) (lf 16040943819) (lf 16040943819)) (lf 3391821)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (node (lf 1384585) (lf 7379481342685233922078) (lf 1384585) (lf 1384585)) (node (lf 114912858300615) (lf 7305649318299359805448) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735787) (lf 9002902903167637831702) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6346382602072256233604) (lf 7526956208386795044880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93089501971846011145191444) (lf 9372026955618059157562) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 120960776315090) (lf 7305649320498383061004) (lf 120960776315090) (lf 120960776315090)) (node (lf 66528440393817) (lf 1071946878650040356) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 47832447049751) (lf 9150341748868272947224) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 10805411860) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 909805195021025294) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056895) (lf 1126010965704917034) (lf 1056895) (lf 1056895))) (node (node (lf 103914386186381) (lf 8043744270026546003992) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412128261) (lf 115459526115396) (lf 46734412128261) (lf 46734412128261)) (node (lf 17114587351) (lf 137447141310484) (lf 17114587351) (lf 17114587351)) (node (lf 3424553) (lf 135247849947204) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133315338245) (lf 3539313) (lf 40133315338245) (lf 40133315338245)) (node (lf 97318390243469) (lf 8855274911780210950174) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297806) (lf 909801896485994504) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731607728) (lf 7305649328194964455450) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 113809185431691) (lf 7527055287578597376016) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639127) (lf 945830697196208136) (lf 12416639127) (lf 12416639127)) (node (lf 65426780905495) (lf 1107962482066341900) (lf 65426780905495) (lf 65426780905495)) (node (lf 1702429936701104218) (lf 9002902910864219226148) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1253401) (lf 8043564126041450856472) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 738678859909857306) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 738672804676943892) (lf 138003676356811) (lf 138003676356811)) (node (lf 3318163) (lf 111055641018418) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614550765582) (lf 8855148809891132719132) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 40136939708425) (lf 111061479817290) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 1126030756914511892) (lf 1826977) (lf 1826977)) (node (lf 3277107) (lf 9076897071433748742214) (lf 3277107) (lf 3277107)))) (node (node (node (lf 756688309946753156) (lf 3277179) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 131403519221903) (lf 7379517376979811090472) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027399313) (lf 909801898767892488) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576181) (lf 945840589646626842) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849072140) (lf 7379400274593406222360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 945844441829752844) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 738668406630416398) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372076526007534436538) (lf 1107975676206350372) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1270046982769180699) (lf 7822239225953552613400) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819292335) (lf 141298250580004) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 891802890870751252) (lf 8389369947) (lf 8389369947)) (node (lf 3244303) (lf 115455969345586) (lf 3244303) (lf 3244303))) (node (node (lf 270353) (lf 6862999529118679597084) (lf 270353) (lf 270353)) (node (lf 129207314800843) (lf 630578717441228808) (lf 129207314800843) (lf 129207314800843)) (node (lf 958533) (lf 9002749780780306956310) (lf 958533) (lf 958533)) (node (lf 3260741) (lf 9224471046013926146158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 24740957888517) (lf 878294296514854936) (lf 24740957888517) (lf 24740957888517)) (node (lf 16174686381) (lf 7896026217641687826484) (lf 16174686381) (lf 16174686381)) (node (lf 8929188018558074372242) (lf 909804095509004300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1684412239320891446) (lf 9224443978236673507354) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 15944596496389) (lf 8043492068447412797464) (lf 15944596496389) (lf 15944596496389)) (node (lf 67623924949035) (lf 88520216379406) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 7453223274187839537166) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609204125884) (lf 108856349327402) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6862900449933387776138) (lf 7600959361861928157208) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2105535) (lf 108862456250410) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 137447141097492) (lf 16980353181) (lf 16980353181)) (node (lf 3424537) (lf 1071965570347876420) (lf 3424537) (lf 3424537))) (node (node (lf 12282355881) (lf 8043681221830785957916) (lf 12282355881) (lf 12282355881)) (node (lf 100344827939109294114897932) (lf 74774038609928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 82470620250134) (lf 7584194637) (lf 7584194637)) (lf 3195219)))) (node (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 7379508364282998194206) (lf 32438747504683) (lf 32438747504683)) (node (lf 122609439695047) (lf 9002749773083725561864) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 9224281846451064619030) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7527046286980775231620) (lf 7379400270195359711248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103366442524836) (lf 725156514947497992) (lf 103366442524836) (lf 103366442524836)) (node (lf 134155184308437) (lf 9002749775282748817420) (lf 134155184308437) (lf 134155184308437)) (node (lf 13872528070710125068344) (lf 891802890871013412) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1252047979033116695) (lf 6862963498122637312024) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094009373) (lf 135250735710228) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 1098956382189158414) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105599) (lf 1108000964973576234) (lf 2105599) (lf 2105599))) (node (node (lf 8117414157133615939724) (lf 6198817663272125448220) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 141303216980036) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 1107994367903711252) (lf 17114587295) (lf 17114587295)) (node (lf 3244331) (lf 1126030756914511940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143287027277828) (lf 3309943) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 96768634421388) (lf 8043681222930297585694) (lf 96768634421388) (lf 96768634421388)) (node (lf 5436465169) (lf 1107960283043086344) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 8781388854094412939290) (lf 16846348531) (lf 16846348531))) (node (node (lf 113811198828687) (lf 8043618164838932889616) (lf 113811198828687) (lf 113811198828687)) (node (lf 16577388695) (lf 88520081440780) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748119) (lf 945832893065232396) (lf 119311441748119) (lf 119311441748119)) (node (lf 1702429936633724986) (lf 909817291930681380) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 84628054252200188107194376) (lf 6715425574329711493144) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 891801247240732698) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 909809593067159572) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 134148203774002) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031887) (lf 6862945485923151052828) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512009) (lf 1126010968322555978) (lf 13490512009) (lf 13490512009)) (node (lf 1777873) (lf 7305604289999667413014) (lf 1777873) (lf 1777873)) (node (lf 3424565) (lf 1098989367538319434) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1071961176731410574) (lf 9150485872852442087464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1522266157846528083) (lf 1098953083654602760) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664330421) (lf 1107970178647883802) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 97316511015053) (lf 8043483061248158040088) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 1098966829160628236) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 6051207674188580175886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732019261) (lf 9224443983734231646244) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 87421711769747) (lf 9297978751853001097240) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325167) (lf 945846092506480676) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1098968476816801812) (lf 6241820701) (lf 6241820701)) (node (lf 3490065) (lf 130849266565170) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 7379517370382741323804) (lf 1319057) (lf 1319057)) (node (lf 8043708269824413548682) (lf 639585915219591176) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712081577) (lf 82467935830038) (lf 16712081577) (lf 16712081577)) (lf 3227975))) (node (node (node (lf 9887797121271134789636) (lf 900827138058944536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 32439284441139) (lf 9371783757939645825076) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 6051207673089068548108) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204444672215) (lf 909817289648717860) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 46730922074117) (lf 9371657641756916432920) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001394393243) (lf 88520752545812) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384921) (lf 9002749776382260445198) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186634747966) (lf 130849266237482) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043618171440365453450) (lf 8855337958876459368472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515697) (lf 134151224066090) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 115454224252948) (lf 8523604059) (lf 8523604059)) (node (lf 3195163) (lf 945866977925742660) (lf 3195163) (lf 3195163))) (node (node (lf 1491118) (lf 8043744272225569259548) (lf 1491118) (lf 1491118)) (node (lf 990906280989769868) (lf 675614715459846152) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722466349) (lf 1125982378402398230) (lf 62129722466349) (lf 62129722466349)) (lf 3342675))))) (node (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 6862945487022662680606) (lf 12416524453) (lf 12416524453)) (node (lf 61028331806791) (lf 9224047651573859532808) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 1071939182068793366) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 8043708259921224646714) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 693631312992616460) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310192311) (lf 1107975676205809700) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10182981046451145187332) (lf 7379454317788934766616) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1126004373065261210) (lf 17247322132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564270233) (lf 909805195020812302) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889951) (lf 108858899480618) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 51129237069845) (lf 7822347312344609701912) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630403) (lf 111061479538738) (lf 1630403) (lf 1630403)) (node (lf 6375989279) (lf 108856349327380) (lf 6375989279) (lf 6375989279)) (node (lf 3375389) (lf 1126010965704917060) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 8043600158137004769310) (lf 26941055131661) (lf 26941055131661)) (node (lf 131406606491847) (lf 909801896485928968) (lf 131406606491847) (lf 131406606491847)) (node (lf 1080995317913600174) (lf 1107967979624955926) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 43433863553039) (lf 7379409277394614468624) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 738678858701897736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426915254295) (lf 891789696731267084) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114361) (lf 1098968476817063972) (lf 16712114361) (lf 16712114361))) (node (node (lf 118209782145171) (lf 6715398552731947221016) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107357) (lf 88520752922646) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 9076689875064563744782) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195139) (lf 137447141638186) (lf 3195139) (lf 3195139))) (node (node (lf 52228882915351) (lf 6862900449926877265948) (lf 52228882915351) (lf 52228882915351)) (node (lf 179226167328839) (lf 945864784204152902) (lf 179226167328839) (lf 179226167328839)) (node (lf 1056857) (lf 1126010965704917012) (lf 1056857) (lf 1056857)) (node (lf 3440941) (lf 9224281872839343685702) (lf 3440941) (lf 3440941)))) (node (node (node (lf 110510650499205) (lf 3473785) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189349391) (lf 8043744273325080887326) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448521) (lf 74774039003144) (lf 14027448521) (lf 14027448521)) (node (lf 8389599349) (lf 891797393312661530) (lf 8389599349) (lf 8389599349))) (node (node (lf 927837191354310794) (lf 7600977371862391160848) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639543) (lf 738678858970333196) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 1125976880844406796) (lf 135804653068499) (lf 135804653068499)) (node (lf 138005018534075) (lf 945846088949710884) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 7969822190145161576584) (lf 7896017195049270280216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228243487) (lf 1098966830100152346) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675162) (lf 738675003700232212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 1098987168514752562) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 8043555121041219354652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 50033081294923) (lf 1126030759531855982) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 738672805616582678) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 1099009158747635820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 3288670225) (lf 9298140892434703007788) (lf 3288670225) (lf 3288670225)) (node (lf 133605092925651) (lf 639588117464072204) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982617780) (lf 9224263834251578359834) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252850316) (lf 6715326495137909162008) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 738678859104550926) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 693632410759413774) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792886373586534460) (lf 108856349179946) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102814874558603) (lf 7822257240352062128152) (lf 102814874558603) (lf 102814874558603)) (node (lf 1056829) (lf 1107975676205760545) (lf 1056829) (lf 1056829)) (node (lf 16980353243) (lf 108856349114388) (lf 16980353243) (lf 16980353243)) (node (lf 3326229) (lf 1126030756914511922) (lf 3326229) (lf 3326229))) (node (node (lf 99517413531813) (lf 7822257242551085383708) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388921925) (lf 9076437670186895654920) (lf 44535388921925) (lf 44535388921925)) (node (lf 16107765928) (lf 1071939182068580374) (lf 16107765928) (lf 16107765928)) (lf 3260747)))) (node (node (node (node (lf 106662426919044) (lf 3539291) (lf 106662426919044) (lf 106662426919044)) (node (lf 1450153) (lf 7527046288075924013086) (lf 1450153) (lf 1450153)) (node (lf 61028197556239) (lf 738665108498317320) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740367253550) (lf 7453376400973216923670) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 112710479093893) (lf 927848737165393964) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987412517) (lf 9150566947541339553850) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 738667307521572876) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 909817289648783396) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 30238650343447) (lf 7895963151853741735960) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124085) (lf 108862456250388) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 78072573739022) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099197104318) (lf 1071967769371164714) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85837127537679366701088780) (lf 9298086838244058185752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 5704851525) (lf 137449758998578) (lf 5704851525) (lf 5704851525)) (node (lf 17114587355) (lf 130849266237460) (lf 17114587355) (lf 17114587355)) (node (lf 3359007) (lf 1126015363751493700) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297862) (lf 1107960283043020808) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132188794928) (lf 738675004102967322) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1216014783430656015) (lf 6862963493724590800912) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424633258007) (lf 891801246032773128) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 891789696731332620) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 7748524313849688014884) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 963870386017198226) (lf 7600842268271616311320) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091061) (lf 1098966829831716886) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066955) (lf 1098956382189486094) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260675) (lf 1126034055449444394) (lf 3260675) (lf 3260675))) (node (node (lf 34636696838159) (lf 7822131141761518780444) (lf 34636696838159) (lf 34636696838159)) (node (lf 117661167575234) (lf 1098987171535028294) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827033) (lf 130849266565140) (lf 1827033) (lf 1827033)) (node (lf 3162419) (lf 1107994367904022598) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92919001391241) (lf 3195259) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567662002190) (lf 9371927861033094037534) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16174948557) (lf 1125974681821151240) (lf 16174948557) (lf 16174948557)) (node (lf 68727329169461) (lf 84669643505690) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898505) (lf 6641530511643681980440) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825541145) (lf 88520081833996) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 909804097791148044) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372081034555501002938) (lf 9224317882944665042980) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 50029859676187) (lf 7379517368183718068248) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325103) (lf 90164517175329) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 90162772344852) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 1071967769371164722) (lf 3293453) (lf 3293453))) (node (node (lf 270367) (lf 7527055294175667142684) (lf 270367) (lf 270367)) (node (lf 120410416455883) (lf 630578715964833800) (lf 120410416455883) (lf 120410416455883)) (node (lf 958573) (lf 7748371183765775745046) (lf 958573) (lf 958573)) (node (lf 3522881) (lf 1126034055449444460) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957921293) (lf 3506559) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 9297996778346138517550) (lf 11879702673) (lf 11879702673)) (node (lf 120410953375891) (lf 76968632680460) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440148023) (lf 1098962979259252762) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14161207443) (lf 7600770210677578252312) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115755) (lf 891801246435426318) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901717) (lf 738668407033200654) (lf 8120901717) (lf 8120901717)) (node (lf 1153060609606975676) (lf 130849266090026) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 120407194820755) (lf 9297996766251510611992) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564857) (lf 1157562554194542628) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 130849266024468) (lf 14832803997) (lf 14832803997)) (node (lf 3277079) (lf 909835981346619460) (lf 3277079) (lf 3277079))) (node (node (lf 94569275629700) (lf 9150422815860589019164) (lf 94569275629700) (lf 94569275629700)) (node (lf 59928551710733) (lf 891787497707831304) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 82467935895574) (lf 16846250187) (lf 16846250187)) (lf 3457357)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (node (lf 11879653541) (lf 8043564129339985739806) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 7453223270889304653832) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090799) (lf 9076689879462610255894) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7526974222789667537028) (lf 5829873768000938803216) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593222676) (lf 88520216551438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269854716114) (lf 7453223273088327909388) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 66528440393785) (lf 1098968476816916516) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1252030385236410391) (lf 9297915701458217795608) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094074925) (lf 17247862804) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 945833992576860174) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 115455969345578) (lf 1056893) (lf 1056893))) (node (node (lf 121506572230797) (lf 9150548914451132366872) (lf 121506572230797) (lf 121506572230797)) (node (lf 5167947781) (lf 10805411908) (lf 5167947781) (lf 5167947781)) (node (lf 14967038111) (lf 909835981346619412) (lf 14967038111) (lf 14967038111)) (node (lf 3457321) (lf 137447141638212) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3211639) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915460010125) (lf 9150422816960100646942) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125265038) (lf 945830694041829384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 7453223280784909303834) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938927759) (lf 7527109330774125920272) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577405111) (lf 1107974028146950152) (lf 16577405111) (lf 16577405111)) (node (lf 103367511432038939215151126) (lf 1125976880844259340) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1702429936701104186) (lf 9076689887159191650340) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 13745439023113) (lf 9150368770466037219352) (lf 13745439023113) (lf 13745439023113)) (node (lf 9298010295745849426076) (lf 88521021145114) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245001371) (lf 82466727706644) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 115454224400434) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 9150296715071022415900) (lf 87421577519247) (lf 87421577519247)) (node (lf 14027399367) (lf 1071967772794011722) (lf 14027399367) (lf 14027399367)) (node (lf 1810649) (lf 1126034055449444372) (lf 1810649) (lf 1810649)) (node (lf 3309875) (lf 9224480031222948347974) (lf 3309875) (lf 3309875)))) (node (node (node (lf 900803498022609028) (lf 3309947) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12819226767) (lf 8043618178033072422952) (lf 12819226767) (lf 12819226767)) (node (lf 16174948497) (lf 8781559980984648679432) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028053) (lf 84669643653146) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849072136) (lf 7526974227183351070744) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 1157540562351046668) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 78068681179150) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 1125990074984267812) (lf 2072701) (lf 2072701))) (node (node (lf 1270064574955225115) (lf 7896026202248525037592) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819292319) (lf 891802896977936420) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 909817289648668692) (lf 6241869853) (lf 6241869853)) (node (lf 3293455) (lf 1071972167417741362) (lf 3293455) (lf 3293455))) (node (node (lf 1319071) (lf 7822230220953321111580) (lf 1319071) (lf 1319071)) (node (lf 120410416439435) (lf 630578719186059272) (lf 120410416439435) (lf 120410416439435)) (node (lf 958501) (lf 9076536757075279380502) (lf 958501) (lf 958501)) (node (lf 3293509) (lf 9224480053213180903534) (lf 3293509) (lf 3293509)))) (node (node (node (lf 42334217805837) (lf 878297595049787416) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 7822257255745224917044) (lf 11879653521) (lf 11879653521)) (node (lf 8929206032956583854226) (lf 945832893064839180) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1684415537855774774) (lf 90163309264932) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29139004497941) (lf 8855148807692109463576) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949019) (lf 1098966829294845966) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 7748371179367729233934) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 111055641018410) (lf 2089087) (lf 2089087))) (node (node (lf 8043492070650799079562) (lf 7822320290746845429784) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548473) (lf 111061479538730) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 4563812372) (lf 1826911) (lf 1826911)) (node (lf 3473689) (lf 1098987168514752580) (lf 3473689) (lf 3473689))) (node (node (lf 12215238824) (lf 8043699236229295472668) (lf 12215238824) (lf 12215238824)) (node (lf 114912724082829) (lf 1071931485487005704) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194605) (lf 1071939182068645910) (lf 7584194605) (lf 7584194605)) (lf 3227987)))) (node (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 163830319906859) (lf 7822230222052832739358) (lf 163830319906859) (lf 163830319906859)) (node (lf 131405532717255) (lf 9076536749378697986056) (lf 131405532717255) (lf 131405532717255)) (node (lf 131407411798191) (lf 945838392368316438) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7527046286980976582788) (lf 7600761199080276983824) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1098981675520925860) (lf 725157614459142152) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1761367) (lf 9076536751577721241612) (lf 1761367) (lf 1761367)) (node (lf 16712130805) (lf 909817289648930852) (lf 16712130805) (lf 16712130805))) (node (node (lf 100615582834835) (lf 7379472332187444281368) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107757) (lf 141303753916436) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 1107963581578117134) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 1126015363751493674) (lf 2105597) (lf 2105597))) (node (node (lf 990895282853224588) (lf 6346391615862070296604) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47834058006599) (lf 134151224066116) (lf 47834058006599) (lf 47834058006599)) (node (lf 778329) (lf 1126008766681628692) (lf 778329) (lf 778329)) (node (lf 3260715) (lf 1108019656671526980) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740205152083120300036) (lf 3375481) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 103365905588364) (lf 7600977379558972555294) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 1125974681821003784) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 9002749782979330211866) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908618) (lf 9371783738148436525072) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1107989974287310998) (lf 76974471151628) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 76973062258700) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204713140459) (lf 8781559996377811468324) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 119307280507017) (lf 6862999526919656341528) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228341791) (lf 909815645750247450) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855771) (lf 945838390622994452) (lf 138003407855771) (lf 138003407855771)) (node (lf 3482023) (lf 135247849619506) (lf 3482023) (lf 3482023))) (node (node (lf 122606218076303) (lf 7379454319987958022172) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027399305) (lf 115459526328402) (lf 14027399305) (lf 14027399305)) (node (lf 2105561) (lf 693636813235109910) (lf 2105561) (lf 2105561)) (node (lf 3359031) (lf 1107996566927278154) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 9597722763) (lf 9597722763)) (node (lf 3288719405) (lf 9298059825442386935848) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 1125974681821478920) (lf 185823237144659) (lf 185823237144659)) (node (lf 1135043461982863572) (lf 1125984577425801242) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 114908697059469) (lf 6198817661073102192664) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622745) (lf 1107974028415385612) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 675618013994729486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727329366109) (lf 9076897052742051069988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87421711769739) (lf 9371765728147973521432) (lf 87421711769739) (lf 87421711769739)) (node (lf 17114325151) (lf 945846090358997028) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 1107975676205760532) (lf 8389369933) (lf 8389369933)) (node (lf 3522833) (lf 134148204101682) (lf 3522833) (lf 3522833))) (node (node (lf 1351717) (lf 8043600157037493141532) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 6051171642093026263048) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16174882985) (lf 891795194289405974) (lf 16174882985) (lf 16174882985)) (lf 3260743))) (node (node (node (lf 95117487743115) (lf 927848735823216664) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 8043618185729653817398) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158341) (lf 675616913275142156) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672183) (lf 945846087204552740) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 46732801155093) (lf 6420223625954293252120) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001528610971) (lf 88521021014036) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368585) (lf 9076536752677232869390) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 134148203773994) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8043618172539877081226) (lf 9150485864056349065240) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515681) (lf 135250735710250) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 7248166932) (lf 6376087583) (lf 6376087583)) (node (lf 3244315) (lf 111057922768964) (lf 3244315) (lf 3244315))) (node (node (lf 1384489) (lf 8855419025868775440412) (lf 1384489) (lf 1384489)) (node (lf 114362968260748) (lf 7305586267904576503816) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315497005) (lf 891795194289618966) (lf 7315497005) (lf 7315497005)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p32510 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15a42b788f511e20d9e2bc845a852b0cec14a431f86fe0434017907485631c6414b87bb0e761f1c420836b05621a620e1d0590346052c01a80310066033406780150032004c00b802f16de070c46488df11d607642af836d06ce066c2b785730aea23c447688fb1aa6079c470831f0f5642221f9c1d90ae6024c0ce43678abe0db40d18031005e004c00c801503aa033c066814b20b22dbc0e188c903b223940cd854f0ad215bc2b9857511ea23c447688fb06ce1c5c327881b0d621b8c42f88610e7a1cfc40087ef091614641f9445b89ce116c2d58487216f20543ffc85d0ffd206e19c88e902aa0d341a9877d11ce23f439482c30e2a1dac1b581190f9a139c2c087418e82206c2d547ed869e42dc47443678ab2157c19c81c3005e004c00c81d5019e00c401a81a320b22dbc0868367061e23a40aa834d06a60d3c3be88e711fa285439480a70ed6046427385810ce216ac40988150e8a1cec43387ed0dfe0fcc85ec51d0e6142de19c835506ba239c47e90ad8e2a0a522afc1a3006200bc00b80130032033c0668033029641645b781c31192076446f90ad065a066c2b98575211e23b447d88e1063e157a3d5c5590bfa1eaa3d3c71f0e421c8c47d88f911ee156c18f864909de17ec2468233100221143d3508f865a09cc0f3908ea15b00bc00b8013003200540ea80cf019a00cc018814b034641645b781c311be232400888e5215a42dc85dc331217307cc6a950b783b2066c1c285730aea09cc47688fb11c20c6c2af47f189ca13e428284ff11e623e447882cd0c9a156c259455f8abe18043d5c23307ea1eac40e87f08f531ea44188860a16b0b0c33890b386d640fc858c7c5215f21a443350ad802a005c389871d0e3e1c8447e88fb11f20c6c32582cd052e1eec39d87c706d60d041a28155022e1df4855c8510ed542a6389871d0e3e1c8447e88fb11f20d24853c31b059a426e325909a838700bc018814b20b22dbc08680a103ae070c0e2835b06da16b42cd819b1199429649580a712e9428e3368671132d426676785191d890a5618782c304fa0dac84c8294a14324ec0538990a13f249c0538952a13b24940538942919b233405388d8a1370a5c1b590998f7621743e344b38e3212343ff873b102a21042d584b30d31425e230909582b6424e3fb877f90721dfa848c2cd2079423e5aa8b510709423617b8ee4a0c70be447450598346052c0868035006200cc05080150026005c017905920c60dbc83b908d11be081c636508d86fe043483a5063a0b2068c0868031006600540098017005e418c83e88df2117082c63650898bbe23da0a0c10d0281421e2f088f8a10b07cc6364ac984e60cac0f38ac795922b1c1c24b6f821a41f22d2c3190b492db65b68b6f070941e631e85cca0eb0b8c8385063829602840eb81c3029641d40a89078853f079c195829e8b4b09f419d85a5052941668319058a0ff0cac83dc2730709418e0d1814b021a00c401980a1005e0044831907b06de41dc10381eb05be237a83dc1a302960434050907d20fe42140a8907920f54216086907d0346052c83a88e921070d34840c34f03f941fe83e814b20ee41ea83ec1db028141ee10588dea0f30dcc05081c506b616bc2c8859b209e24d4053898aa0ef075c0e1507586e602840e2835106b616bc2cd904f20e725940538928a0c7068c0a5810d006a00c401980a1005e418c1b7837f0386081c46f9071941241be2838142a0cb281c17188e8a0c708d411b81a3029604340188033014200bc83781e720c641940a088df038a0d442c8890502a22442837c01120db082c0f8506b881a0e8a834c78d06d61d043e650678ae21bd252fc917028e297a832d06303860e1446f85bf209d418e0eb81db11bd41860ad90550441417e1a68300a0bb00546c44a15942a051c471505b9dc2173c76b5059802a006400b8d52a0af118c808d0110ed541563c09053904a1e7a828c5cf1d792c1e5828b0707093fd61e48ff50441051e0ed8507028d413e0ed8146a09b0f2c825c7e50fed41263c190479022215a822c7dd095320e43aa44a38952128c2d550438bd617321d8c38707610eae1c383aaa08317ac31147038e2a1614381503f8e2a1c0a81ec7170ac20dac0c987c7207721743c450398e3618b481bc36b105e20c43e5473182b61e0439887e7079940d642e882ca0671fdc429c83910a540c600583b0900721a440147bd9fea0f2a3c5c63d0d1916963dd87bd0e761cf43e3878b06d616940c9476f904a1dba817c027080540b600d902ba01a0004814cff70efd409e0d0815a8e731ce43d150258f421cce00087350e65408e1e690219fea088a80fc3a7203b1ce43f0475390a21d4a80dc4cd0265406680983a6a02f12ac80ac3a708c6404e3ed901190a21fd23f2c8390fc9403e0c1801b00f91d864268760a01b060c0ac500b8506401423047fb90221fea804c8250ff1401e2318285200b1fec40887b6a00721443d850018306006c0854fff851e0a0a3a5c84d0e953ff641287b49ff70f2c7fcc0010fca3fde41c872a9feb1e847f9c8110fd13fc61f583ca9fdf102c7f6c3cd1fd70e9c7ee87e28fa721343e94fe985e60a127f3c05f01b6030a7f2c225043d3f8e02f800e9fc3174c5aa4fdf8f42088a7eec8510fb51e7641c879c8b9317242e38fdb899a11e27ecc40b074d) (ReplayFast.packedGroup 6 0xe924a5c36d119e079c14e49498b1a171239ac735125d249e139892682f7128c24380c9002a00640098017002205ec139894a82f7249c4a5417982f600240bc492783ce0cac58148d98b1617122d9c5b30b6a0e12251c48702c2057401880cd03aa032400a80190026005c00884a30012249c4a4834f06aa05ec63a80a511b2210c4b64949924e004400b8013003200540648161090e128c4a480f1001a00240ae81f518e2004401880cd03aa032405080150032004c00b8097089a31bc0bd856518ea029446c858d079e150c21a85eb1aa609cc11b85cd0c72400c1c28b170b9e2c6a801cb150b9e2c6246cc8d9128625942d2895298eb232447388e90b4a2392637c273002a005c192820b1605249e0098019002a31c4064810d02ba121c0088161094600240178031006a1cd44978447012e249c0bd8565079e0fea493c0c909460024008810d02ba121c0b0802f002e004c00a8949006200d439a892f124e0d340fe4927802a00640098c7104e6004404b880102f6210e2b283cf088e0fea400c0150032400a39ac0a7014a2852251c01102c2121c0ae81c3006203340ea80150032004c00b8801094609141a7817902ea142c0308069210a31bc63a8225043e1e8439a87e9124e0f32251c843019202840bb817506a6128c223896f0b1a410421844a389461c5485048018022121c0ae80150032004c00b8800a0070c945868b0b0709200642180c902ee05d4400832504e6400c5608abd07092c0e5818b010709400e0648097064a400a80ec44d12de16341e78430a007159422683030a820fea63cc35d069e0d54801492f91de028c4974927814a1fb447248cd8f8e0daa155c35d069e0d5415590028f131e8c80e83a28e5304544a944a386720754466909d063206343c4873b0f8e0dac1669072855b09b418e818d0f0e1e243a2873b10ce1f1c12e81f50c0618844a789830e2a40fc156836a890f070c00a80191a95063e47380a3124d0586086802f20f9057e23984750c8215220aec1c3021a00d40188033019a033c0ea80a1002a00640098017005e00440eb84870e520b041b79077039615dc2c885970b3a063c0b0815d02be128c48c8911121e241438a83410d6631e416d82d5122a2404335830f20eb1bfc834d0b106d531e648c8715121e240c338829512020b844cd44a383aa0b7416b9003001e16c42d783870785063e08680a103ae0dbc0e5859d0b2e16442d6857707020ddc0ea821311962464488890f0e2a155c1b3818f121a1e1c3c487450e76202440a85ab094613ac28f89150d561ab483489169057219c3a2882b0c59266e3478d928f83266c34546f19abe31e40f3809885f7065c63842ab91aa260c4b0894f0e2a0c4c0c687870f121d1439d87c10f8e0dac16382ab12fe0bec35586b30d5e25ec4c086590ace1bc2839c5e1131a029c49b47298e520d6c82cc35703f9400e8018982a0830f3c4b6496f870e003a4b6c09718e1169616185a48e53121c0eb810d006a00c401980cd0142005400c8013002e004483b81cb0b6616442cb859b0b3a1ca40ae815f02c225b4196838512de2464488890b120a1acc05388ff04e2244c3028d8f208236524b7c32d070a0cb410b829c92db25b443a800e92db25bc0ea896d214a40f60fa8b6e92db07542f0896d04da42748398295213e0afc344899b8b96003a4b6c385032a31c2394c10d0142075c0e5859d0b2e16442d985ad0aee121c0e180310066033c0ea80150032004c394896d11962464488890f0e2a155c1b3818f121a1e1c3c487450e76202440a85ab094613ac28f89150d561acc356865b120a245c19186f092df1c543b585e1130525b60088013002a043439480a120ee075c0e585b3003241fc064894b98e2233e0308094903718f43444729821a02840eb81cb0b3a165c2c88577090e070c01a80310066033406781d5002a00640098017002241643b587291202232c48a8911121e0c6484547298062121c08680a103ae072c2ce8011002e004c00c8015019e03340198035038641643b585970b2216cc2bb907703aa032440d90750e52233a3b5c7150e32266a394c10d0142075c0e5859d0b2e06840188015002e0aa415f81170ed61a24394863d0f62082c6a88d611a9e234617a8284919f252483d830d119e0ccc4a5829512be256c468895d068242424a5c8d312da25344b8896f059a0d1481e494980122002467c949119e251c4a5908b8aae0634275848aa1131d0c40f50758022005c009801501920284086907703ae072c2d9881b0b2205f4030908aa0b3043405081d7039616742cb85910b6616b42bb81d520b2240446589191222243c18c818d0e2a155c3c3878906ce1d1439d890d10122054251851f0d561acc3568905122e0ca4834c6570de1416605081d7039616742cd85b320ee0754064881b0bc242944c181f520071c545b7c94f12820a544b0484380c231c240dc1d702e2200413983250709200604a9084890f075c08680a1005e121c1b781cb0b5e050a3bed0030ed51cf634d864f8e7a210a2afc18f091716ac3c4885d1029121e0eb814086cf15441b3431fa0d206320e1c10d006a00c401980cd019e075405080150032005c0a581a320b2070c1b7837706fe41dc18f88c911be0b7416b82e511ca239c47c8719052a05543be87290ed604640cd845b8a9e)) (q (ReplayFast.packedGroup 6 0xd3c1aa85e10ed616cc22382ad063e19bc4ab8997133225a44c9899509de428c3e3466f822a25541b38958863f0cb40ec856f0336067c030831f02fd13ae0d880a3021a075439a887705be24cc275893109ce19bc389871f0e4224e449b86490ab616ac85b848c8cdf111c156893506ce1c642f0893685870cb40ec81d501421ca413681f511ce0b0c2df84f90a0a0e1447988f906ba19bc4cd42c383ea239c33888ef0e0623cc2f088f90cde0b0c47388f311f219bc136832d03b20e141ae899a8ce307d447386710e261c74390872311fa23e447b8585068a19b4302882b207d19c60fa88e704da0cb40ec838506720d741a788fd11d2161433885e111f219b43e088f109de1e9c3e388f50ad223623e3c7150aa21acc3b6c5ab0eda1bfa3e0c32d03b215bc6c9819b033e01843e08469092919c619681d904da0e141ae88fd03ea239c47986710bc2266a3d3c5850e2a113422988ed11ee156430285ab207e1db685788128e5321cc0ea87350e5216bc2db84f90a0a13fc47988f911e21c641b388f50e771cb4007816907ae0582396c32d03b205940cd4729888e21cc16f88f30bc223e438c84eb11e20d9c47a82ad06ea1e9c84788e089d70cb40ec856f0336067c030800f063f03c424a42c38e3a1a3c58f42ad83b21cea14bc011005e005c00c8015019e0334018803502ba051c0a081c303aa028418f81af03620294275829709ca16fc27c850509fe1cb42d981f504da07643948957132e264c16187190c9a0a541588969061a0ab2394c11512b6255438c82cd0c9a0d9c25989590ab2210c4a845b3931207d4394429784da04343b685b3088e178438181f5052d1c0e2c983a90e061eee1c584da852f076414b8957132e1c6414a8969064e0d3c1c2871d0d1e26643368b1e852f04544ad82970f761c744af868f0cd62c7a3ddc1d9070a0d741a7895f129a19ac22d89590e7715a44a44297859a1c64186833506d625743e3864b0e761eec14b45b384da07640fa895305861fb42f0898d0e320a544b28327070a1c7c2d9898e8fdb0d741a78991215a25923b6c10d10f2250c381872d928e04540fa893c8e07111c2c983a909b6138421b863f0c3e1732275c0a3021a07540508735124a111c27584e50b6e13e428284ff126624dc4988719059a19341b384b3126a156449683cf07fa020c049901d03e6157e0b28e3289d7111c05181b1035e07542f089370e320b3416f8933022a063c2af84eb0e3e24e42d9c31b213513ae0ec84eb0b89157e2b4856f126a0d9c49844eb89d60b3438c858d0b3224d449d866b08b624a4243827312360c5c1b5873d0f91116e16687190abd0c7e008802f002e006400a80cf019a00c401a815d028e05040ea88e5063e091413687ed03ea239c843814703b2057401880cd03aa005400b8719059a0a5422d88e901620c9c3aa83850e5a1c7c3b688fb02320c6c32584eb0561116e166871903b20a544748327070a1c7438f872311fa23ec47b83450cda0c6c30290690e050c7e47281d9021a07540508735142a0c7c27285b709f2141427f87f111e623e447888fb0e320b343268367066a12cc47a819b0ab205940b4901d11d90c7e47290a9088e076416f88f308b6178447c8719063d116e16f88f311ca239c2f088f90e320a54474845b0aef0c9c22381d90336058c0b3896f07850fce1f988ec863f0c7c22d85c4863f0b3438c85770b1a166447a88fd0cd60d2418f848711d2157e18786b320e9121e0ec8327069a0e1218fc349059a1c64139827911c223dc18b860721650b7e22383a9078505060ec814082c3057c2a2414782ba070c01a8031006603340ea80150026051c1608161063e241c50489bf05be0b9c0d78a53090e297218fc2c105ba0b8c172894111d623542af897e82c3051c160815d038600c401980cd03aa0054009802f02c216cc46f88cb035e1d1418f831912021e1e16a81fa8e8b1c6438d89150bb6244a2d9c37f0b4b04348374161828e070c00a80190026005c008816118e20324467837d06ee081c11d455f835e121e18c8719063d063605380a511c505861038d46828f05740e1810d006a00c401980cf03aa0054009802f02c2051c4838a09137e413c0d884e50a06142452c8a5d0aba1c642af414782c205740e1810d006200cc06681d50192028400a8019002600bc0a388df014606bc0d880a511fe063463842ad869e0e120c6c01100320054017810d028e237c4858d4b088e21d40308097031a2404156837306ea0d3c1aa8179120616342b281150b8a13e448742ad8022233c195826b00c2025c40085b302f205d42b283cf01e2097415085430c3e0aae31c85cc831b232c00a8013002e0c640c687870e8a219c155834f06aa24142d2890285570044467826b00c2025c48588cb002a004c00b880102f224140ba858d0aca0f3c2d280f1086a240c2a1861d0c420afc3558913123219a438d86fe82f709ac11f416182ba070c01a8031019a075406480a1002a004c00b8161090e05ec47588d5014606bc0d880a5125625d44a58ac1157e2af4156836d05550ab613682ad15920e1448f83252079252e00a80170022233c58d894b18f12c6e46a80150026005c4938c6f03ea25044b085a5129d2b261568ac9123d128e030800e82f7121c06480150032004c00884a302f6252c638496d8fb6) (ReplayFast.packedGroup 6 0x1cd6134844301a91cb6266812c8e53218c40e878c8e2718dc2e6464d8c9a28144f98153137519363268a3b029e2a4a381c3870b991bc62ec8ac68cdf0e1c077863b1fb519b63a187928cd740dc317464d82a2053452745bf85f208822d9c4650929064e0e9856101ee064a2d2c8310f2d15de09383b08abf03b4251455b908a1dd22acc7c906d5020e041836a8a9f074c09e80d909df1dd4422875889d721a43df44e5903a1de2259c067001d064e19081928473192c11c43d787ae204a245c775108a205a22dc73f0eb50fce3a1880e87af21a43c743818cee1ec41b7c851106d0d9e22f9005050101fe03f800e863f145c0ce431b8b8e197a17dc5ab0d3a193c40b42df85860b7c5b142e58e861d7a16fc5d917310b1e81a87a485871c84391820b0bc90b0639f882e8563009c12142ad83be0a9a14bc069001d0a5613484430c5d08e618d86e683d7217442d41c390221f5a0d8c7430ef506be0f385e4833b0bd4803419b80ca05fa0c7c013031b118c0b5c0010ff220943974169836e05da0b3c00100821c940b2c84d0e8d058e26683b082c303c40aec065001d051e28b846082830bd414140938e3a16642e240838c9e1f22040c44d078500ce2458192806300d40188033019a033c0ea80a1002a006400b802f0022070c0ae814702820b041c081610102237c48381af036202944858745088e058c48682c709ca16dc27c8505121e245408a83671206244416a89010c9a12cc2ac8909079e0ff4049808303d6157c80e4163888e21d41c081d90ade13fc2e282ad0b32164c4888919121e045448182db05aa2454480866b08b60634482408182c20b040ea80a105ba0b5c172816902c606bc0d880a5010221f44a7894112fe1c645b7816702d625dc277864d05620c6c4c0857502c905ae2b7816586ee0dd2040c2e505ae0b74160810d02d60594040818f05ca265c16b895706fa0dbc12e82070c421a3c4cc866d1d51063e27c870281030b9416b82dd06fa0ddc160887f1286254c4c689870e3213bc32682950562259418b80811245059624f8115063e254c49e895b09de193425984470e32153c2ac866f12a216341e7843507fa188404980830d1e257c80e81f30cd60594720416b85ca0b5c16e8377021a13fc0c7819b0e0622044ab8947132e1c6414a816b12d1066e17282d705ba0ddc43f894312a6263438c829502d625920c7c4ff0ade0b9416b82dd07020ddc0ec811512a621ec49e895b088e0ab42e289590b32257c335845b02d625320b1c2e505ae0b741be83770582075443988e511ce23e438c829520ca063c47884ef0c9a0ac418b88e10103081c11c8081001e058c719418f90e606361bb816b8ade07640cd816782ce058c007416985ae05840c6818f125e05a40518115125624cc27c82de82d305840c6892f05ae063c17282dd07020ddc16081d511d6239447c8719052a41940b488f109de1934158831711c2067427c88f306ce12cc47a855902d60fca0cec44705be0ab4479836711e905a60c6892f0ade13fc2bb416183b2043417182d902d2058452a811514b613f40a1416985c60764086907082c307642d24141828e057401a80310066033406781d50192028400a8019002e00bc00882970282237c48380a3035e029447f890b05862c34196887503b21d1417d890d058e16bc2db84f9121e04541b3890312220d54396838504d605a40ec8161033a0f5c1e7809885f70cb422381d90ade13fc2e28593121e04544818355070a09ac0f78d528587043448082c30e261c7c3908a5f214e2452161c901120e111c0ec87450586243416384e50b5e13e4282890f122a04541b382cd0c9a240c48884b306aa156c2ac891712120cd41e7838504a610d2163c90d088e0ab416f891106ce243a161c90709fe241c22381d90ade17142c9890f022a240c1aa90bb070a09ac85c4297828e07640ae81c3006a00c406680cf03aa032400a80190026005c017801102820a5c43e88eb014606bc0d880a5125625d413682c3065a0bec1c282c706ba0d3c1aa84e50b6e260c4b0894f022a25e427b84fb12ee25fc33687c712f61cb4275816982d2003a275c5b7065a0dd60ec819a85f71c8c4be871f13020dd4493891f0bf62c5a163c32d04da07641c2835d069e0d544c18961129e04544bc8593058e25fc33682fb12ee13bc3e3897b09d60ab217dc32d03b215bc2e2819b033e111403085b301310b1e4b081d9058e25dc6a582fb0b8a13ae224844512fa25cc275891f0b67079c6a944eb86221eaa163c32d0cb60a82161c26d03b2250463c82c3070a1c4c38f87211302429c4bf42c3864e0cd44c0871720790a5e008802f002e004c00c8015019e0334018803502ba051c0a081d9038604340ea80c9052e0cb416181af0362029416384e50b5e16dc2df84f90a0a13fc275826d0b660e141ae834f06aa1a3c18f872912ae26644b490a30f8e265442186f08e530d741aa868f0ed60454337895f12b6210c33586f19cba05a437844eb814604340ea873510ee24cc49b89310e320d9c39d8934858f02940d881af03aa02842758b0d058d0c7e4aa811513250b1e136832d03b204341c2835d069e0d542f0876b063e1c0c4c8896512a6263433682c70f82261c27787c7131615a42c585c5089a26142ac86718b561cf440b431f865a0764136838506ba))) (q (q (ReplayFast.packedGroup 6 0x260e0768983056a052409681b7037610d250ac5d309560fac74e8a05870e27ce75285eb12e926ee207824d0bed266e20583c90fc626667ee8fd8932f112431a49938c160914488867693230f344c7d04b08c107de1b8837d04a6083c15f81f6931b3ff4142498b8b9e33f24c4c253130f083c0fc498582ee07640cb85c4930707ec0978981842605224bfc215077a0eb41d7805b084e13f426e49098a3224223abc7570f4125f60b5845e92af087c3cd87a10f821fec4ab86108f1b174475245f787921e343f585f70da31ce410f46cf8da2171c3674979849a087a4bbc0170e6525d62e885cf0b9a18e47534973a156047210ec21d05091e463c8836a92db17447454965880a068406347bf8f361f8c3fa822110220ba43df8e3292bf142c1e6495d8ba23a724adc5d119e5244e7ee836f12260e9a4acc0110e6d1efe46f87bf0f8d255e1e3846292ab0ba446f495385d205d24a8c0db00b125360ff81fa8e130bfc384494b8e6609143d0821e929310347f583c892870d541c24941874a404c22f493b826e005449cc11b0ede1cba49bc7330f6e0a0249ac47b08bd24ce39b89318fd60f22497c0150e6d24b60fe81f9037a24ae16b82be85ff0bf417f47098c7217ac36a86d30e121bac1c249298532081c0f84927850203fc22f42ff85fe0e12492c575066a067a420c84103d61b8a491c253123f08140fc491b802a1cca48cc0cb00f5245e5fc80191b91245625584af1b95244e20286770dee18aa488c2a903f9243e1e6890d893e10141d8490b8a320eb41d78405093e24261e6904b1021241628c904d1021240e3a787a09203096c0fc48ff89060a441b348fd848a087a47dc51910220bcc3fb90070f3a0aa4111824503f923e606580130e561d3403d48f785e623ca43ac2f310d30a0c110885d850e214611281f2908b17ac41cc387055520c63a0886e904b1f1c46f824505d2088a409c3871025207e20283c88faf0194076800e82071f5c39340fd820603f4140877d023520761c3855e90330fbc1e448178a320bcc1e68815850a1ee43f548138056157a3dfc50b0f7d204628c8462891710341d34345868a42d21f9c1cf07e500ce0e8803283a7074c245415f8716057a3e1c06910e91e3e278878e8ebf1c5c3af42398e3208e234ec7190d391a6e38c869a832307440c846ff8e2a1bfa380c7150e011bf638a86fc81a7075406946998e321a6206cc1d501b103560ea80d48c5f1c6c317413d83a604f209cc1d3027104ee0e9813a8dc71c5c37146e78e2e1b9a372c7170dc91e4640e87908e6f1f0c39b47b98f861ee23c2c7c30f091dce3e187728ecf1f0c3b347518f861d423c1c8110f051dc640887708ecb20443b2474f90221d3a3f7c8310fdd2016422880490172174405480990d220223c0c8250f011d8e41287628e9b20e43a6474990a21d222d5c81f0b551f3640c85aa8f97205c2d5477b902a16aa3bac8130b550dae3e6836a8e4b1f2c1b540018e4a000239bc73700011c9e39380008367073c0d940d783aa035a0dac1cf03691c7e38f877a8e8b07743ba474383b61d0a39ac3890e891c8e192817a8e43075439a42958e360a52040c4ff01011c7638f9066853f0b7414f40eb83ba03aa072c1dd01c903a60ee80e881cf077407343df87120f7a0e5c1d70395071e0eb81c68c6b1c8c31a4475871611d2239c38b08e511c61c58470875f0e1c1d743ad870e0eb223bc38b08ed11e61c5847887b70e241ed43e387120f8a0a4c1db0291050e0ed8142828b076c0a243dd87120f721f0c38907c11bd638f86f48e231c7438846a98e421aa22e4c0ef0b9107160eb81c48393075c0e4470f8e3a1c3a386c71d0e191c2e38e870a8de71c7c37946ef8e3e1bba3aec1db0eb91e56422879491e70a143da82208f9f0dac2d590890f9d23be2e98fb88f8b1f141b547d186d61f443e748ed850a088c3dad0530f69239e0db80c091c710ac1d848e180be036c04c48df81da06dc0cd47c780ca1f1a46cc3cd2096118a21cc4ab0a2e4052219c4390b6210ca467c63b0b99232e1548284918f19042e647e98d7a411c3f4472f8e5e000245ac011001d22be17490069103032c057487f9fba1ec243ec51b08c11d5e408875690f712d41d348798a36118a43bc04902551cae395800090eb14f41f1483b904a20ea42ac82510a921ce1d38fdd0f35219e1d3861110461f72415c82b0fb9208e41c882290b73fe41e6484d8a32405a421c6f90d7920de28e83cc905f407c3dc482b9072208c30948218002088c3ce872a901f12b43f648018d7a40cc23147f981da06dc09947f1896a1fb23d1c7a30d7a1f0c42c47ed874e1f6e00087db10a21c9a3ebc85112d91f2637c86128f8f06dc06347c190a220823dfc40507991ef64e18071115d1eae1f7822f0f491e9e53286af14cd1e963de82208f2f22d446380a911511e4e05280a7142d1d560d180b100023fdc3aa478f83a203e4167813c8ca7194c2e6478d8c220f247f988268ef70cd43794779889a15942e2462d8e3618b23bac45501cd1dae38f82e10cb21aa20cfc1d9033d1d7e19086e48ebb048c16c874287af16ac1eb81b487e706cc28f83f30f251d6e14782931af11d1e000902902a9122e16984f50b56122c09c474580c60f723a1c4fd02890b4616882028e7f018c04b473d81e2128a39dc81d0eb9) (ReplayFast.packedGroup 6 0x13fc27b83aa8beb190429f80f108ed0ffe3ed83a281cb250c01e85d1041607ec1548abf048a039482785f50022000c002802b081632e411783ef043e1e84799874f1fe623b403e83cb05d20bcc0c0850b02fa3942072cabf041607ec1aa82450c0619a481a904f0bea000c0158029080a0eb41d883b707721d74072825101d603042cb812909b903961e283ff17c2097463380e504d608bc1f788b1124200dc5285071818e0304837c26f01d541a63498674a0cf0914488506588160f22829c40b0be9413e301820b05862afc0fd81ef03e2091413582d506aa0cac2fa825d070a08fc20281d703ba017c060504d84162afc0fd81f105aa411e1aa82bea083102c3f6503f8b3210ba81ec1bd04ae031a81bc4af12751d4603e87510fd540d6207824d0be9285637181eb1199208e1548a1488d3208c3f2879d081e0934234821ea0530ba480f494b92962afa5cec22f1739407e81282208e9b1d34395501d845e006c67e4ff781de37da7f5c49f1fb714fc07887089f730abc1424c7990a2088239ec38b0e792e76110801b204905861c5816097371cbc3c0815696df071c0634b43865609ac1c24ad795ae2b541c24b0d96862d041c24943961a2dbc01e85d1128600440158fb91981250e1058b9d03e207bc1958b9b157e07ec13582d512852c6e58d821e98df0aa40fd4b6f8bd62c3401e83c516de2624105825903f63f6c6378011005631e27edc2c304160aac005800703e207bc494832b02f60e142dd85c303b207741fd809698f3174463c8fb9845e33f6812821e98f3173c6614c7589b204b2637c1f103de0b5419582a0973309d431a4b6f957e00f25b1c12b09fa13625aac64f0d392c7e37085550f9d2c6e11281ee962f12ac1d24b0d807a2b261228abe958311241d64abf841607e252ed0690e0128ee2578ac092ff1e843db8874919700ac7f1407b845e01ea412c21b077a179a10ec3b3093e0eba01ec5d314ba00f410e85d11d3a102c2fa8245104a03bc6e48d53096a25fa412c5d30ba2087474e8a5d081617d412281f9042a00f441283c90fd6027c39b48258ba2102c2fa824d19e60e2c1f78c9300be003c00887399ff21f6c55f46d18da21faa2ffc8cb03f911a61e485fd0c21087601e85d314ba08742e885cf0bea2d445aa8ea7080a058c1d68dc910ce03c47198e8b05e60abc476421d807a19042e98a5d048a09340fc81fd055217442e78b5116aa33cc7538215182617fc10e83ad076213e443383b70bc213142348738843b1014214841b079220943f38a3b1ffa087474545ff8ba2173c7538b5516a217fc51d8a5f10ce37241d78d5314ab127c49d4a3b81e238cc47b8e8a904b2d545a88a3b14aa13dc4124ac1855e24ea39cc5c50dd2197a2fbc2f311d917d62fb85f50bfe184410f873910512afe2058fd90f7e0f32533c40b10f5297652e85d30f19297e2668163075e111c52a4a5d807a296e320838b2085296600c872a94ab0ebc38483b90a61293e7fe872e813f027c00c80151aa5027e609802317d1026e04f8003013528ee5a88b55140b190423b8475097214c24ddc35504b9264e36a86cb06521bd24bac2db0d51257620c8959876e0eb2489c221120b1ed4141403d8ba2174c01e488f80463542433c641076e0ee4298870908ee1314412c4910b890fce2bf83f2807b00f475047bf8a16127c38445318a4a14c42e247098c8211e201ec5d10079157e10981f8807b157c4ae85d30e121efc01e899b1d3900f64828e33137633cc0328dc908b219a4412840507620eb41d984f9077a13746098597018203246a98015026e1c9c3a4803c904b219c2fb47bf920a38cc5aa8b511d161efc3d987f708c626ec2858cf311be0ba414282a903fa07ec128821305fd1efe3ce87e507920f2c202840f0a162094679470992ba157c48285d31c662d545a88ea50bd626243df8e9d129233cc489825b0a1607e40fe82d70e12173c75347bf8ba628122afc3eb0ba625742af8e9d111e102c3df8dc910f61f743ce85ff043e219e122897f1aa51efe2e983eb0abe3a74447895d0bfe17d42058fd910ce3f74122824d0f7e33ca447c5d307d6157c74e895d1d4a17ac4478e330a32244a447c5d307d63a942f5855f1d3a2d545a8895d1312173c2ff89751d4e244c28583c70e120ddc10986a7047607e42f2861d111d244e23190150fea1034679825b1222244a4abc213056a07ea2afc95d12b2157c28c88110fea1fdc1b7879d0fca0f342ff8993043d157e1f585d312ba25646a9855f1b9217fc2fa897f048a255a4bfc1f903fa0854154893b1825157e1f585d307de324c1c38e3300c225645aa8b510abe03b42ff897f0f3a088410f82e9048a09340fc81fd19e60b5c10782b9036e0e144f9c19502e925fe008872a92b30e1c2e983eb07de324c4ae86691d4a17ac1558ea712b238cc47d8e8a92b311646a9848308be1ff480489591306304c013897e930700543974959870e25642af495d8ba6127c255898313e625741c383b1075e101422383c90ba21f9c5a88b551ffa173c4ba89bb0bee3a9c1dc85c719e6091421481f903fa17142f082a90dd23a2c3308a15850e0a024f9c4ab0ba625742e983870ba227ca4c1c4af0956127c2e983c507d63a746e483b1075e10142238a150c060ef41dc89831c6614641e687eb0e7217fc11082f31d15)) (q (ReplayFast.packedGroup 6 0xed455445b38ba22efa0f4c1dd03ae07640ed8003000a07a401586f1113a224c453894f01f2230446185b302ee23140a7894d1675230e0ee81d7114e076c449812d1186044459185d9164d25862ad8558929f07a40158b0b06f60dfc1c18373129d1bc60f4802b06fe0dec1c183730de22c2c4a7c5d91605235619086e28de307a4378801100060014015802711a925362ec8b3491ab2354475c5d90ba22d8246acaad16a22354174891b0f6e00040b2804103fe07ec1548b83051a09fa46ac1db03ae23ac0ec88d502ea25840a68b3a8de307a4013802b000a000c00886f1129a2ab409b8b27129e0a345c1494f83b6075c09582a9126e2e0a4a6c003000a07a401580270bb21bc2483c69f0bd11bc60ee81d703b2076c5538137006e2c8c09586f1135226fc0fa80bf120e2732378c1db03ae2a9c09b8b23025600dc0ee80f70de2294c50e81f5017e29a4483c0a315cd1bc61bf837b053907a61bf81dd03ae07641bd838306e62b3c4a786f1114e26a44bd8a09157a03dc2ec8a1d03d22b1a378cacf06fe0dec1c183730de225344ee91528de32b3c1bf837b07060dcc4838a9d22121bc2483cabd129e00444ee8907149e2b3407b827e92f707740ed81ff006e017454e494f83ba075c0ec81db112623544758907159a253c4a6897b057a2b0c56a849f075e2b444c683a3000607740eb8405014a030455d4ad5802224e24bdc1db03b223540eb88eb129a241c4a78acd12f6142c002837f06e60afc096849f200e2b542668ad1074a26364c687de929b001400181d703b20ba40a681751589241e154894d000a076c0eb82a902562b0c483820b159e0dfc1bd838306e61bc2483c1d703b6282408789068b6717042dd85b292f7076c0eb88eb000a000c0ec817712f6053c5625153953a00a437849dd83ba07640ed889d11aa00dc4df915303ea076c0ec88d503ae26a4002812b13ba043c561515383b2075c4d481dd113a000c05f89cd01462aea898c2d903f51e1e225913085bb0b743c3515180ca06dc46f80ed229f05d42b4819e8ca30ef41d642e18bca0b84120c651054108f611e83790481453620687eca29709a4221862c89df172c32f8663065e0b7418544e385a613d409d84ef01ad137e27185af09bd452627c84d8a28f13fc27b83ae846f16b42dc8434846b08d411b830aa1d343a41d8505980be095c82c80bea28b019c21083dea2870ec431386290bd6439a8a0c5ed084a0f7a89fc2b903f944f6256845ea27707fc01f5139841200a455f81f1211e0b0e0fd835505aa0b0a89bc5670de544d60f481f8a267082c16d81faa26309bc05c80e6a25f1b3c36a86390de944b62cc83590e1944ae1d683b10b8b162c2e251298b2e1f6a4c8c5171321421684286e2a24f15cc0cf51258ade067a3c2c7850fd5448e12d81fca24307bc19581f0a23f082c0fd511d8a2e118a88dc5990e1d4466171812aa22f04dc02051158a2e2362889c53b0e11444610a81f88b8b13e42e2510f881e0f32139c2d704e510ce1ab859b086610d40e5844702520eba886c59b0b3a18aa139c273064a0c2a885c20b0bd11d9e3b387fc95472c8c551910983ba076c014820900a940562569014a20f0dec1c1823aa20b0c0c0ba51038bb22e0a880cb8321ff17645a650fd8b2e07123b9c11d074e1dcc3f050fb89ee43e62c98384a1ef1c1434450f58a760f82879c3eb079143c603385ef07c143be3408974942b17ac15545a98b46169c2d486af06822852876c0ef099e18fc23a50eb859a192c34c50e78b2a439a874c0c50186165c094835700ca071a873c3590d0e1c32872c50905ce0522871c27b01d543862848144a1bf185c31a50dd8c6a436e37985eb21b30aac37a50d7804e067a86ac4d70761240e117807b1206087a32ac655065e17342f586f29a9315942b5847696871d4c85580b1121a047252fc213056e07ea161c2c31685219e1618866940b0b0c52f4985858626123bcc2c3140914c6161853085ff0b0c17f45c585861de2243c2c3090d0e1616185c486170b0c1c2430985ea0be46a442a586120db418542a3854a0ddc15150d38a1610141f150d1a16a2932867c14f13e143362f685cca19700441548a71949e0a12537ca6f14e21ab453641af835e08ea436c86d0c594326117821ea18f16241a5876ca18b260c542c76f022d2906154849f11fd27de4fb8a41029a2a12861c0f10a7e05da860ca63138a05345074a11933e28440a88a0ca17f029405186d09fc3036c02b45ff848a17fa16fc24511d90b0e16182df1fc2174416f460190a61e7411086010d7542ee013873ca1730be411150b7826e25aa473c06511cd42d6548814d140542ce17a88eca163133423c50ad8a3a0be481148e1804e2382854c3e50135429e37c8800a14b01a429e83e08eaf1d5c0584a259462289408988e8a147022c07550a18476025284fc6e10f9d42761c39042a137017c11f50918c7a1372847c029211d408681083c8a11f08240f74fdf92363f7a368c6d10791422e0d180b08f471e8c111508990aa1e7a843c2bf03f5049609281c6a10b07ac3bd507f80ca05d404380bea0f7004c399486d858221b283bc20903f141d617a88f286d307543e687cb08b6156c06b8369027941ce2b18548a09f0cc411f4a5184e218d24c0c25d04da07ea3edc35b0391014e02989808757) (q (ReplayFast.packedGroup 6 0xdec2dd89b311420cfc0698a030dea06bc32c865713b227ec18782cb01fe13c454c8265138217744ff82690ab2156c09e80390bc227d2132c03704ce258409e41af83b2034c501864714020b4c27a81d914021c642dd837b0de61bd432281d713660cfc0ee88a1110e07342e18383142a1a7431a884b13fe09a43e88311061e271c0d789d8836b16d41b986bf0e2645aa069c1d703b226cc19f81dd1142191c2e186d7062a034c50082d309ea06d436782b304ca098413489c713a627fc30d8b98856713d4169871703b20dfc0e6837b0fa2212c34e86450c960a844ec41b583b2075c06885b506e62f140da870d0c9a075c0ec89b30b121c5c0ee88a1039a0acc4ff826908861f443e7884b0dbe1a72159c1d703b226cc2c4871703ba22840e685c3070618d4301870110d621bc438864f0fa21a7413086df13a61d0430e843d13f106d638b81d903ba228406881d7039a170c334869b107e212c85787d104ca098413489c713a627fc5cc861b0c061bf432640d38dae191c06986cf01a22f140ec81dd1142075c0da89ff0bf217ec4fb89c705622ae401c803713ea17844e042b183ba170c2dd81db056217848178054856307741bd838303b6017402b821b056106d60ec81dd1142076c2ee85db138204ee02e80371571034e36b85c10b6a0dfc1b980d30e221c3435485eb0c721b4a069c3150e2e075c0ec89b3067e0774450864701a207342e1838303b619a433f867d13be04c408782c516661c1431a89ff164a09a417987c509d60aca068c5b503ae07641b981db0d56034c38681b50cfe19f409880d102760be432384b7029a27f44ef8115164912de0eb81db0262289c5238113164904ee0eb81db026216ec1bd86ab0de628cc5488a8b14fe045459586d90d3e2cba068c6ab0b6a0dcc38686690e1e16ec1bd86f303ae07340ed850f0a36145434386ad0db61c5c068814f0d5e289451884ed0f96201425b40d18e2e075c0ed813103ba07340ec89a71136276c4f4810f058a0d0c27684b71656201c40186dd03621f143ba80d102751a1e0eb81d90d6106d606985bb06f61aac37981d703b206d434386b182a6054435889b88d0f1aac2da83730e1a19a438781dd03b21c9434386af029e226c221843d13da18644f246878d0e1ab23c8c1dd03ae22941348a348e4b075c0ec8a37029e27ba36dc1d703b2433a357c1dd03ae2294221843d146a186451646ad83ae07640ed88d3029e23a2343c5150a1e0bc60e6836885db1c840c18138836b1aac2da837301a61c34334870f0b760dec37981d703b206d417b82ed05e21ab43438a01029a292a343c6470cd207740e681d90e320b4c27a869b107e211c42584eb05821f4435783690db605342c38583034e22844fc89fd05660984310868713911b6e30181dd03ae22ac8a582611492186c50b46af8c0607740eb86af029a22ac8a5843d1492186452146af8c0607740ec88a1229610f44ff861913f11ab617c85bb06f61aac37981d703b219c450186db16f519c60a685611499191e0eb81d903b623d40a688dc86d31c6416984f50ce106d630181dd03ae07340ec81db146622f454889eb12d62a3c38b856105a613d434d884710920b048a58a8d0c322a1c2c3843d0e81034e2dd837b0d561bcc0ee81d7039a07642e181db0c9a1c5435786ad146622f454889eb12d616242b081b50c8e0994134826704c21e9c5468a5714de2e642ee85df0c3a2a3c5408a8709ea00e422080a50f9a0da422d818301a5191e0ec89eb0b760dec35586f31522158419081d7146616241a581db12d6077445e8715039a1c943e8884b0f222a343238a8f0bb62a0422084f30f9d191e2dd837b0d561bcc54881db12d613d4323869c8f2307343e8883503ba452c45e472583ae28cc2c481db12d6077445e8715039a0b3c1698a57151e177454684430bc218b4540883309e61d020dac5bb06f61aac37981d703b2193435786ad13d62a441908a330b120d2c0ee88bd0e2a170c1c186030c6a2a343038269088629bc0ed896b03ba22f40eb8a33039a0e0c1b9825d014206d453f81f514ae00dc16780d781ae116c39241b5821e0b143c881b48d5f075c0ec86b30d5e4342356c1d703b21ab4867d0cf147145d617b851d106e1be43f4517381de001410a81fb00b617a416c90e0a2e3451c1c2516fa2de35742408ea6a2df11fc2418d52a2db1dfc0ab4611849a18428b5c70d142a1c428b4c2bd2245459e1d7844707611d5e3ab8222a12b21e428d9094a2cb0f8422283e2a2c71cbc3b18ffd021605441415161881e216a0b4c005000605a28afc5c708f1264e2f7899284e70d340f9827303e143ee22286411a92190438490fb08ed45762408460a2b717b41f15159804e3f8a8abc46120661aea8aac20b0bcd454e0ee81d906f6170c2dd838307f6026c591823aa143001404b4b2383ba076401580969607174456c4ad583ba07641bd838321412b1e257900694d32e342ea8b8294a717542ec8b64943b075c0ed80ed14130af409549dd83ba075c06049cd978217545ca497b92f62e9a4dfc1dd03ae263621080c092f714f459e494f96a2174c5cb43cf83ba075c0ec8005079e025a4a6cb3b118b17445a248c3967a0ed455243cf879e0302460c5d116f5229e1da81e8913b0a34141472d83ae076c077872c91271a7c33046f196ea) (ReplayFast.packedGroup 6 0x1ab406881cd0db61b3c2aa8bc50bf617e44e189e3034a1c9416984f50f9e1d0437088490d3906960ee81d911360ac455c8039006e27842f089bc827b21b4380413b83ae076409c864d0e2a035c0ee80d3029e226c442857f0d5a03442e1838303b618d430181890e021b6c367886b10de21c42aa8bc50c9e04f439285dd0bb604ec4de413d83ba076444d81cd05a613d434e87410dc210f43e889e504c218744e5413981ae07740ec80d3029e226c442857f01a217041bf81d7039a170c1c1813913da18d427586190c2a06244e589e5018a04f436d8261014610f457a8afb0e2e1c1450a8af90d522bdc39286950d2e427a09cc1d901a6053c44286ad01a217042da837f03ae0dcc0ed81a502721c942c2826513b604c40878b330e0a06ba09cc60303ba07640a7889b088609a438d857f0d5a073427a813903b222142aa818913e10696069814f03b2035c2da83730e221c3c33481a50e4a069c2aa89f10d7e04f20d3c0d30d5a07740ec814f1136110c2bf82f0834b16d41b9871103ba07640a7889b088609a438d88850afe1ab40eb81cd06f616ec0ed858504ca276c09889e9021e0b1459584ed0d3e1bd45978b1f0db504f60ec888506f616ec2aa855113e2279c32986f482731d04419862c81af07740ec80d3029e226c44286ad03ae0d941a581a9034a0d1c1a1864d1396276c275858513da1c9422184e3006e07d44de40d383ae07640698a3302722a3406b834b068e19342758a6c81af076406989eb03ae28cc44885c3070604e45468635031242d419085610c06076c4b580d7151e13d4169813d03ba22f406881cd034e19342c4870110de21c43a087d1087a0984543861d14d9069e2e183830c6a077445e81d714660734275861914da2a1c1308587087a1f3a0c5c8410d3906261bd85bb21b504e60ed80d312d6035c54784f505a604f40ec89eb03ba22f40eb8a33039a0dec2dd838304d2110c0d590b50de61bd40c5813906320c740c2818914f629942a7803714ae079c11d418b9122075c51981d9069606d43264139834e110c13487cf06d6061c0c5873b09ca1c840d18138834f09a40d341ab84d213d4169832103a6069e0d681ab034e0dac39d84e505d9074e1908561088609a427a82d30f9e16ac0d481a505ca1c840c181d281af04f4069889103b625ac0ec89eb03ba22f40eb8a3301a217041bf81cd06f616ec16080d7059e0b141658a5714fe29ec2ee8585151a1934221858904061bd435485e1216a19a4540856109e6431a101c1db12d607644f581d714660734322865b0cb22a2485a855d09e2421209ec0d31122075c51980d103b20dec2dd87150e2e2a6c32690b50d7e436206bc0d306260b0406b81db12d607644f581dd117a075c51980d1039a0dec2dd838306d623342ac873b09ca0a7c0f5879515020acc52b80370f1e2a2409e86f5216a176c2b0875f04062a340ef84430bf60364532806d04850ace06983130582035c15943139122075c51981d906960d0c326858514fd0b060ec80d313d6075c519837b0b760c641908a7b0be642d2159c1db12d607644f581dd117a07341b5829f0bc22a0214fc4e50e7613cc19f413d8c8a195c85a85610dc5035e0ee88bd04ce09a452b85dd1519034e06881dd03ae07340ec864701a60534189888b1156035c2cf85a70b4613c427684f309ea29145238a3d149604f4132864d053e0acc3e8826704d2282c2ef8a488567075c16785e114150a7e2e0837f03ae21c443286ff0cd21aa43228657096d09962e085b506fe0dcc33e81afa2d61aa209ec1d71116076419d8341144e161432640d783ae034c0a681dd1156222c189864701a20dfc0e681d906f606bc505803704ce0b3c14f864d01ae292438d844304ca0cec5138585149604f42a780d901ee1d64511864f0f2a1a741688645055904f61678267006e075c0ec837b070601b40378183142204f4121877703be16941684265859e099c01b836b04ca1cec15940d783ba075c45581cd0b860e0c31a861909d6290c0628a17087a1e4c19e8a9701ad0a7e32382cf03ba075c0a688ab04ce00dc18981cd0b860e0c38a834104ca1f441b5818310e21cec06c85a108861c0452486030c6906be0eb80d3029a0774455888b0c8e03440e681d906f616ec0d7829f06c60b1416982cb144e292c51185dd1492110c2c2864d058219a43408a470b021bfc43787410ce217ce32c86f48583075c0ec814d1116161432681dd1156110c18985c1039a1dac4ba8671149a1b3c3228bcd0dc6218443182c10e821bec8a545858b8216d41b9867f22d625d214fc0d3029a075c14f833d0676285c0fa8a268ab717cc5e24515836a1bd2275c5c30706186c31a429f81a605340d781dd03ae22ac06881cd03b20dec2e185bb07060a7c1308269142e292486f86350bbe180c30e861b147a290c326912f0882161437987010ce220c214fc0d3029a06bc0ee81d711560c4c32381cd0ab20dac2ad873b067e28f414f85e1149512de3718a4c853f034c0a681d70c8e077445581cd035e0c4c2ac855b06d61cec19f8a3d0bbe29243e8886510960dec2dd829f0dea191434e429f81a60c4c0a680d103ae07643388a4d0ebe1b8c32585fb0c8a288c14f8a10867f00e42208311827a0ace0c180d8835f075c38d87191492177452540d38c8e07740eb81cd03b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c2fc8605135626b406c84ed09ea26c44db86a90cf20fec1e885cc81b3075c0ed81d9119217040e687750f9e42bc16282d30dfe26944db866912e900de0ec80d301aa054c0eb81510272268c2dd837b0dea26e418a855501ae077444b8039136a110c134871b03b6232406885b5039a170c1c183730e221c3c0c4863d0da61dec3e685ef03d6116c37285f90bf626ac5088401047601b40f380d9006e267209cc0d503ae034c0a9815103b216ec1bd86f513720c542aa80d703ba225c01c89b5088609a438d888303b623242da81cd06e60b2c09c87110cd206243e587cf0c9e0cec87589a50b0a26da0c4c1d903ae220c0ed88c909da13d44d88265136d04e606980d502a6075c0ec81510b760dec37a89b9007226d406886cf0ab503e606b81d901a603540a981dd03ae054444b8039136a110c134871b1106076c46480d1039a191407c89b90aaa0c5437188630e8213c427684f5135e26c44db865b04ca268c32682cb0b5103e632280d703b2034c06a815303ba075c0a88897007226d4221871b03b623240e680f90cb219744db89af05a613d42a882fa81f316ec1bd86f301ae076406980d502a607740eb8151112e00e44da82690e36076c46480d1039a170c1c1837313460c3c16580f90c9a44bc1a085ef06d61f4439d88710e02181c4d0825d01421c840368401047e26ac0398a1081f307640eb85bb06f61bcc31c88830d7e173206bc0d301aa054c0ec81d702a2220c2da83730af215f428985110af626c432689ad0316076406980d502a2054c0eb888306f616ec06b8315061e26e44d186550de9035e06a80d302a605440eb81d90afa19342bd89ad0c42268419e860303b623244418579136209944db82d303ba225c01c89b5088609a40e690388073034c06a815102a6075c0ec85c3070618d401c857d0af6193430c89ac8073034c06a815302a203e406b81d703b2220c2e183830c6a06244dc83150aaa1c5c0ee889703b6232406885c106fe07343a088630f321b8c3228139135200e40c989b70bba1aa402e8ab90e0a1b3a0c9c64503ae07642e085bb0c9212744d741398c8a075c0ec88830b860e0c31a81891372077444b81db11920dfc1bd85db0bbe26dc4ce864b006e099c16882ad134503e60eb81db03b2232427984f51352176c4db40d781aa075c069815302a2076444185c3070618d40c489b9062a1c5c30181dd112e076c46480d1039a168421e8441135a26a40c9861d0bb619344d089b7068209841698a5c81ab034c06881dd03ae07340ec837b0b8616ec1c186ad01ae22244d388a5035203e439282d301aa1684221843d146a28b431a81930c3a4374301864d14261b6c1a482610642297206ac0d30d5a03e439284f505a606a40eb81d901ae269c2ab81dd114a03440e685c307060354326857d0e8216ac43782e5036204e431a86030e020d9419f81ad145200dc2ef8a068273034c35680f90e4a13d40e681d703b2035c4d3855703520354326857d0e8220cc42482d303ba229451a869d0b9e0a5206ac0d30d5a03e439281d703b2035c4d385570b6a07341b9813901aa1c44334836881ab06a406986ad01f21c9427a81d703b2035c4d38557039a04e42d582e503ba22940da8a2d035e13ac5098261014e069406a41af83ae035c30181a901a61ab407c872509ea07644d38557039a04e43a08833035d06d630181a901a61ab407c872509ea075c0ec80d7134e155c0e681390e8220cc0c981af946a1e4431641ad83620b9418841ab8d0617320c5c7110e1e1a0c0c581a78bde17320c5c5b50b8610bc2658bb28273035c0eb80d30af628b40c987910af228c435680f90e4a13d416981dd114a07644d388890b6a0dec2e185bb06e604e4388870f0cd21a0c34d8849053e28a41d4903f0bde1c4c37a86d28273035c3c881d7146a034c35680f90e4a13d416981d9134e155c0ee88a511120344301818922961b6c419882d06421cec0f5818b0ebe191432585f90bf6286c51581391421064e2e183830c3218d207cc1a903ae035c44480d303b2064c0d380f90af215f451882650c9906a60eb80d7111203440ec837b0b761c5438b8a9b0c9a145451c41a783ae035c06986ad09e628a40d285db0f22075c0c981dd114a17845038037059e03643ac8795040106960eb81dd114a07644d385c30b7601b403884031455064e0eb81dd114a110c2208a350bb628a207cc0d303ae076406b89a70aae077445286ad039a1d043bd85ab10c640ec3ff82e5036203e451a85dd0bb6281c5148267059e0cfa07cc0d303ae076406b89a70aae077445286ad01a20dec2e185bb04d203e432286f50db61d7c2fc85fb1456284409c8a1b032604ee03684028273075c0ee88a506fe0dec09c806d01b200dc15381e7140d04e62e185bb080503e60eb81d9134e0dec2dd88d514721bd432b8a2f01f212342e88b1481af034c35681dd03ae07340ec837b0b76053c2bf889b0272193438a813b13da110c06b86f30dea44bc32285ef034a1c9432b865913ce27542a884f101fe1dec58887ff0a3212220d2c1d901a6053c09d857f03ae04e432687150b760dec06b86f50c8a1bcc89785ef0d5a0b4c27a81dd03b2226c4f68443039a170c2dd869d10921d042a983fb13c5035e0ee81d901a6053c44d813b13da110c13481d70272193438a80d70afe) (ReplayFast.packedGroup 6 0x14c05e81d28c430d74310911a868f0bcc28c88fb093e0ec4202881720ce408a029c2bd09ae014c1a3497385d20a12029c1fb00a604c24b5c01f19312596148828092c3068c1798756929b08ac10f4947890a35aa49fc24d0ea924f61c28531092211c2214c4cb0761106e214841b070924c62688429076124ae2cb80c08f0b0f2c3c2815a8e3b1c7414249198a321ff43f5890f102123d628c83cd209645722fcc54107c116a622c80e48a6b16a429a85290bf123961268cfc91bb056c08a828491ab1e040ad48cd8ff620f22d4c3e30b520f821ddc4bf07760eba464c1a3212d0c4e153831291870bdc78448bd800a002420f843d07be16ec2e18ad5080522ae34688a186b2446a44dc2af01f1223e1dc84bf075d222e11888f88627451421083ad06260ec2444c5191fe1221e6f780ef1e6d2216206885a910737bc0768e4a90df10347f6486d90da03c40778db890db38e40768dce90d73a840778dc890cb0f9447048639b9203b4719486181e203b470148599a7203bc6c5484981da34e2423cddd01de3be2420c0ef19bd20d672a80ef1b7520ce1228964906312b440847b5842a240237ac6f50d991db617986af0f6a3ffa306c76d0c1920b675d80f11c6d201e17a8222900b04540ad48039a6a03bc6ac47ff81e235623e7cd0912023c823ccc79901e203bc6df47cd9d8e03bc6e847cb8e6e103449847c5804a007c64b47c38f1e324a3bbc01f0eed1ebe117807c8f4f08bc11047999c3e03b473547958b36071a3c9c7050da91e463b290008f1f007400d8d528eef008c636461b8c36404c89e47738ec21eba3b5c73305e61b7a3afcc8f003e39e23acc759003e006c6ca4759998e008c63d472189021c8239dc48108fe36c2392c28f051a35c2390c47f1ae102b63a980ac8e3f38cc0108d4a8e3b056c3c187b68a9f0a442a74717896a0abc3b946fd804235da37dc025111d02ae3a980aa8dcb104c12681a30ead1b8e2a083e28dc30b5414e46df8f42088236ec4a901611b6e12281d28da73c0c72f82f31e811b264b987b08d63036c02a46af85e60882356c1fb03f20b7e15482de8d37142c803469780121fb4869818c86d31f843fe83688d2b35340768d408d0f12b40ce46839fee3d5a33fc3b507450e0615783808cfb0854637467985220422338c7b910b119ae39b91630ffa118232ec4ad0205080e06d800504050b3e2428fc28477146417d409984760262101c2cf0406016232cc5ad0b7210ba32ac14500a9194e38e86d28c9f005c0108bec8c9b12b41d34649895a406489e464783420302322c35b038d18b639b87fd08b9186e25683a48c3312ac1d34145a0fa051428380588c0f13dc24a43758b5a16dc26d4099812a02642b983748c0b163483945fb899a0eba2fcc063063a0e1420a83de8be7127c1b145ab87c60f7c2c585650a8d16a620e831c8b4f00141de805a86570cac11d45a583b2077404a45a389ee12722d0c45107f5167e802845e8b0f0dc41be820f210d038e013821501c60efc02c45858b7a13822bfc35d0d1515f61a6830a863b0fdc18e4575883a13141d8455b876a0e922acc1fd125607e20c5c21503f505462ac818b13460544511418b82a6062a2acc9d514f6053c50d45558602417c840454f85e60a0a2a6c3e322ca43e22a5c2b5223207ea28ac5ad0b5e1272289c5b90b7a1272288c21103f513ce53a8a19022224f2278ca791436044449f44eb8b220712089c1131442043c4a34113822a044c47244e5812e0cc404c449988ea126423c44e38286251225bc35b0395126e13780e88933158c24e448d89720ee41d74489864a026a22dc6f70d15110e28c83ca8883404408d443d883e10061f1912b07bd0fe61dc84c1075d0f3e2b1856b07c1010609a804086d30e9c869846286cb14ec15990fb07c50d8e1de83ae869714647fd434789ae0eba1a2c49b0b6e12621a1c2f3149e3ffa19fc2850d7a0aa437b8690867b12b419dc2f70a36401a18ec3f907090c662a38036862b0bdc28d900a862717141f14311883e1942187c4ad12f90bee0b5846083ab1c541a241a983aa06a2178c34d057d0bb60308984835f0c940d742e780120f3a172c01312310b462f59078859f009c7f042cb80ce2632162c0ef21610b0613590de856717bc87a42b18c7a43da156c38b0f850a9e03389be853f442489c429589f643ba134c45721c5099e17390e080a7141c02942658aea1c7a121c50b093e11e2101c2e30289080614d81ec83d715342d6854a83d312d41d241d3857a07f20dac37d06f20a720d8c58f0e1d06be3648302835b158437341a984d2110c33541a58956064e28c818c831705344ec418983ae076c002812c827b18fc2658478827310948ad40f98df219da06cc06f13c5035e2e185bb07120fea06acb3b0b82170c46180d3878607a201bc1d703b205e401b894c81a31a7c2f140398d3e179201bc1dd03ae076406880d301aa054c0a88897007226d4134844301ae00dc30180d90c9a0d0409e40d9806e180c06b81d901a603540a981dd03ae054444b8039136a110c38d8883039a0dec2dd8189229620cc3a085550aa226e44d786f30dea1afc329403781ae076406980d502a607740eb8151112e00e44da844304d21c6c44181db119203442e0837f06f6170c2dd80f90dea26e42aa8315006e19343678341178a)) (q (ReplayFast.packedGroup 6 0x1ab41058d5a94df29bc6b64ff98956429a7fbc5d10309224e31b88929adb17446b64ff1803e1cda7f6c5d50ba23c8a7f0c6370d3e197a70bc5d11e89268e31b8ffd10aa0a0c4d186ba9a4f385c40d8d26922b3adc48a82af06752b1e1578ac69f870abc25789f48f5317b431a46e7871e19720c3c5d11b31061628d887d05f21fdc8ab877f0f3a40340ac90b90442061c0c2825f0dce1ea41194f5f88b22702735c6f90d69387e2ea8e3e9b7f12bc0c64db1890208ea6a6c5d91d1d31e62e88c78993b08ec7a64c8f8baa3a5a63dc5d50bb23a5a63cc5d51ebd31be14389f698db14641e64bcd84ee03a25e3c5950e152f1631b869f11412d0e2e88eec965f1be43d14a7b848a42e24e1c225203d270601785d90ba200145c582c31d2515de33886bc805f17644e0810d0aee00bc2e889b11d8d270653d89c1004615dc597800513862d061058b3385e61ab2597ce7f147b1ccc51e49c18aee00bc002886d138203b44d84b1f895e25f21afc35f0e212c6e00c8c1e9537174467c4a87895e0abc397818d0ede3ff408e81531f7129be2408a6f10f9272e2ec88ff8ba23b5a2bbc577005e2a1c53d85d10bb23a0454d85d9055e12bc47f848108be1ff43dc8fb905ea2c6c2e889cb206e306a58dc5d11da63b5c57bc00d14292a6e2ec8a998ba23b5254bc5d51dbd2a3e1b79068951b17547424a898ba2356a543ca7b0aee2a0454385d10bb22a24545ca3d1d012a2624080230ba200240e187fb22ba21f422f850b093e0ebc1d9839b07ca0f842f78ed6950f2a042e885d91d0217642e883471d792a062e885d914ff37440768e3a94f715dc53cc5d10bb2356a53ad093201929be3fe8a6d80461cda2bbc577021a00bc4d84a658bde0aaa4dace7101da38a22bbc9b50aee17440028a5785862cac0768b448aef052c2bb4a4583462d0a466c51701f2233423145a7826e046a133c5d11c3504861338363043604842d349b5805e26c40768005058615562dd837b0b6a15142aa80369363001482648bd8a8a00da18cc0051369087610581ee805f00bc2e88a45005e087418c810d136e17440048bbf087900be2ec800d043a276c2e88009117a26c45b0843d005d26c62e8800516f60b0a45ec5d9001a08744ed85d1136222f4017c9cb005e306a4d8c5d1000a0b0c10589b1178927de31b89f6843b26a410e877d8ba22912271c77d05010876271821d0bb224d62e88ebc8ecf175476046bf8baa3272017c88f126a120418c85d1026e1d9c1a282a3005e0a341488ed289c7087435f8a57126900be086802f026e138a52ec5d51dc1295e01185d10bb228bc76b4a4d8902145c17a915d20161fdc143879d18f11d9e44789350902008c31b869f13ee2284143849f02121d9c22f421d926a0c6435f8023021a087413385d118be28bc62a46bf926a0c644d4800d05a217442ec89cb0d7e306a4e5c00513951afe006863d0b9a120401185d1026e260c3b19009021217642ea82870d7e3b4a4ecc773021108762408023000a04dc10e898303fe1d8c4ec81f0843b260c000900902ca117c10e9116949700643994a4984161ab2523c1a302b529162ec8ec6931f14644c7844294871fec43e4a3d8f6e1e8417989b891bb0bdc28d88dc946b0bdc79348dd94b21cbc0c6877f1ffa2372519c24d044524d600689350b9a18dc505c5d1141528be28b8a2d8e6e06343f5890e944b0fb411487a4926b176451246bf8b8e1afc331849f126928962e88a251ab528ae17a8a709453182c35e4a27893e0632512c319021a26a4511c5ed136d26a60028009135128862e88db28d2b174434a4a1b8a2e0bd481143198bb20c6250cc5d51f85285e7fc8836942717546974a078ba2281a508c51910b5282e2ea8db0940f17547374a038ba217547124a018baa38b24ffc5d51bd127ee17a882086331a644fd430586e616ec1bd8305063127ee2e889fa93fb0a4418a49fb800a374459582c28d3303b4029408381061a624fcc2bd01e527de34f86630cc215b424a46b1800a1ac24fac1a313cb279439748f7845623da359c4630d6619da46ac51b05ee206e0d188d50e5d1afe2e3869f10361afc33048ab91561a224f7c69f01a217a413c899693db29442f249eb803e1cca4f2c76f0239278e72080ed1bad22f62f688bc8aef0034002800905862afc105837307060a9c0fd825d083e15dc2d549e1849a20824efc5b90b6211342a383dc93671cbc39989b28b3f12bc2cf8fb8936f00144db48718c6e198a336c66d10e1276e2f790788cc71a7c33145ab883e17b421e83b10b9a16ac2da85c121212766143810893a71a7c34449cb877a08540fc85e700b2115c528426784360ef413385a6939314741e549c7824e07ea4e1cb79058527065a082c28dd3198c33086e9092926fe1db8634937b0c741c2852b07b926e62ff822284cf099c2f449b784160b0c0fd81f103de44841b985c306fe0a845cc8039057d0b0e55f820b03e20b0c0f749b5957e082c1228b1a93673ff43d088749353082c4d448a18d1a1a2445083b093630bd435649af8856096c8a19122935307c40f7912103f607e416e826b047e0d548a982348a6b17bc29a405380a6074c4c290d50b361f6a21ec5ed0879268e36b89a2934b0bcc17b8e88918f17bc46349a3850e19924d0c79d14b12676207893e931b0a4475a4985a1aa) (q (ReplayFast.packedGroup 6 0x41a47218e390a2e38da834d0990a3a146c75d50578866166c3ed81fc9c7b3b7471e851d1d7d41368b884368a9b0f3c2a6444988921874528503f8f821f2281dd0570239137e26f84dd09f20eb23cac49f10dd09ee05f87950185039e13d80e6a06318ec23b502f86aa09c418542c1841607b41608abe821304dc00a81089fc313040a4812a8a9b13dc2a64fc38ac613dc2c583849f7f0fb41e546b58a2e1ad27dbc58d07092b061db8ac10bc5251e23f8946910312a44404fb58ba2317a693c5d119913186031800e985717445fa4be58ba230aa54ec1a10161277e0318069190126f60348e2e927b01844de45818c8224f20eac58103a91c6e22389de83531c6c0d44a8b800a41fa463c389118d218600a9116906b218441a43658bde0d923c7c01f0f1d17e603485f88dc701a43714951804e2542543c0b10a16288e17489ef834205fa4d9c50b02fd2456031843c9217174460d48d58ba23492464c78312fd19c61c489da88b7100c1ee4393883e0eb21a5c41f0761064e373845b0ba2043422c8193004600641cc8397131e365c1a58be718a90d2e2ec85d10baa116c0c98399072e263c7de80231b2e0e1c1a58a1514463af21a5c6711365064e22d85d103260d2c5438fbe832723241c983870326285451189ef11a9064e338863708b6176448a819312160d1c1de8c30922b3c545a08ec48727116c2e88fa5069708ec1c9834a91bb0ef42f448d58c6e116c2e885d91836064c75e48c988b617542e886631f7a0d1c79146638baa16ae2e88fac88b71b9c1c485d9030a3f8422d8011003e006400780631539116e7f0845b0bb204340c284590b56208c3318a8b150e245446a8ee316823cc2331c5ab1046116c2ec810d030a198c46488dd1f6e3f0c69448dd821a146c17b8ac71a4d232610589a9157e07ec01588a186aa0afc1bb82dd02f607b22d5c45b071217542ec814b021a061422c8fb51516161c817820b157e07ec1aa825d057e16ac1bf80030585116e373838913b617542e881851fc222840088019073226a4464845b18bd23265f288c918c122861c489db0ba2176481886370d3e1c4c2f688dd1446228476b8a81893e357246ec5d10bb22a0446e8fb0a0633f841c489db0baa17447e788dd18b93ed65438fb48ce3146c3384fe18baa176408684591fc20a7c5f3866310463ad2817ca871dbd3f861c485d10bb20a7c10a81f90316276c12282a9134a23b47404f5f88a62e626aec51b031934ce22984f907852a765e98a9d05852f9e3288363077a08542c985e909f61372545c3131352019c21083ad076e0ee426e85ad0b16165c1ee82cb0116100a48acd3311ba2f9a411c38914c9198e08689151d71064e34f8a4b032608ec3db849f08f61a34411866295033ac414f8c528ce3116c23d82f70ce1288e34f8abf0416442c01c83b714a127be32883bd13dd278e00382c29367008c6d346b9883e118422f850b093e40c48ad445b8d3e18dc17b851b10fa0c543fb87fd050e214c3dc8893050a1b5c154845b0d71232617b851b119119c631b86631fc20a1c36b82830ce21aea4d4c38909650c4e21083b0830f019c1894185830a26a44d9818715011a562f7800d000a278a0c2c695030a17bc006800520f2278e54589b08d2b1a5401181850bde26cc0c3800d1aba176483c8a2313c51a564d981870d2926ce2e889b2993b17646e94a798956375a4d9c9b314f235fc0118481193929e64d98d7f1ebe3d1401181850bde003434b84ab20f23d824dac5d91ced26ce2e889b514f2008c00289b3205e29e4240802304763c32817c005001a061422c814b01e626d42f78a8b8586082c4ab837b03e20aac15049b594f212042ec89b50ba2008c11d8ebc936b176453c8481030a17bc4da85d1205e12ac22f87fb151540be006902e936b06142f785d91ebe003400285d5136940be83c8ed49abb3d7c2ec8b1f8ba23ac253cc185163e17bc4d48a78963f2c7c5a08005160a0b0a58fc5d9030a00342ea82ab1ab9288e2558696830f288c0c34831880a19222fcc5ef0bf11b8e2f786e2830f1b9c0c38f5f0bb217444d48eb0830f06142f78f5f030e12042e88831163e3eba7fbc2150bd129fe2e88f068dcf40bc25686e712f928862408d98936b0aac81d4831801a41e20c2c185106228842e889b4949b17447b14a21949a28840118481061d28864188a2094af19d41d986930bd129367fb88319062008c0c286951062288e0118f5f0ba20e641c8861b1b3120c641881850bb217440028a5714fd20c64188481061e41344188481061e40fc41885d920d2174451146b18576095c0fe4145828a1ac2511cf5f000a42045118a4d2109288e0868a22a10b00145d282c2a1033d7c75850698ba23d7c783504d9ebe385a81fc83109020c3c2ea85d1106212047af8b1f001a3eb43898faea0773ad45d782c29063174481d8d7e889f113c418503b9ada40e617a89b98e661e843db89b8a033145c205901490eb17a4418c2790c69061e7af8186830b06142e888310ba206147b18185203217642e880050e5e1ccc7fe87a110ea3b5a817c3990722186a80cc185202717447934831804636ca0b5c16b10613fde7af8a6f8ba23ec20c2cff714de17446bf85d50ba217642408184a00b17b438950018ba23a4a7fbc5d914de4004240831505223fda800c2f70ba2) (ReplayFast.packedGroup 6 0x75c0ed80f7025604b4154849f05021edc3fd889908bd03de07681d703b604ac520812c81eb0dec1bf82a10b76170424b81af03b2076c07b8b470522120c4eb894501ea0dec1b988ac81ef16ec2e08497035e075c1bd837303b61b4445e80f7020223c40a6830112cd22f614885bb0b82125c0ec837b06e6076c44c88db01f622b617d889f8a160c0401b489989022e7a368c37b06fe0a842dd85c1092e1b442408483173d211652782828da3075c0ec89d7143e053c0a6900a835f075c0ed8ba70da20aa40d7812a8da32c4c5ca802f139a0e1c36886f50006075c0ec828505d2044c0ba8a6503cd1b465ca86f505020a1c36846f58046293a368c281051a41b45ae43a183ce075c0ec837b06e6452c181806902e90c162f7855483cf16d418241af805e2e52089c005000616d40eb81d90b7600dc0ba85448153132c24c40a583ba075c08980a5035e01dc45180a9115906be0ee81d703b222640548896814b075c0ec8073014a01c44cf4113822601c44d6411383ba07644598077113d02ee88c838306e616d42e180bb085e044c12e90ea822707740eb837b0706426c06040bb86f60dcc05d9153060102ee05d9143022606bc883837b0b760e0c11f802b0e7a43ec2f588450e0a1bd205dc1132286132c1d891070b6a170c21a8abf017644ba0d7c63f0c7a452a0b9c1d703b61a6426b812c8227441c88481dd03ae07640d78173022643ec03280f1017e03040ba8177048a1014174850b03ce408c1e68aa916e61f9452c41e783ae07640d7811321f601940b980f102ee142c0ba82e903ba02fc12290e3228a2ddc5dd8fc1165e2eda089c1af06f60e0c84d81730c820e2c0d79107044a0dfc0ee81d703b20dec1c1837303b6441487180bf01820c0439688bd048a101401b85cd057e0014237846b047e1b040fd809721aa079c1f283a10226257c3688b7116fa0a445824173835e441c1bf83730aaa01940b986c692bf2e1c5888291177122f61bd8383070e232c11f47c9881e09343e441afa20e0dec1c180d712be43dc0b980ef001e00ac11f4173a2d6075c0ec8373117a15540ba8177035e05ca4afd10706fe0dcc36343a196521b4459240d7a20e2afc11282450742257c3cd80d715461cb410f8b7481af449406b8b2495470dec1c1913892bf0e841c1912506f61d4c4af8ba516521cb489c495f874209148928009220e442411281d703b6035c5ba8ae9164a2aa4396812d222e2de424f8acb0196004c47c80af078e063206bc245044a087c3d0838306e6097489280090006441c4af81f503e20dfc1bd82a101ae18e431d914a81af002c06b495f83be075c0ed812b1546246c57e43a1a20e0dfc1b983a10d8f0afc88f43a1848a00248839109044a075c0ed812b025a0aa424f86c717762adc5bf8af9081a087c3cd8fdd07420ed45d046c7893e09148839109044a45b43cd87e322e21b1c10f8b768d8f0024112840d09161f7425480af043e2aa40658acb12be1b1a8b8c21f15d145b67ee836f0cea1a4c1d283b3221544961bf8373021a0afc88f9106a23344bc005800906f60e0c11f806121f6446482140d781ae17323d2c3e50f492eb68b68ba5224a2eb28b6c40d08262eda06bc5b506f616ec1c185eb047e433c06b516ba1f644148a549d181da05da4d6c1d703b2274405189aca2c703bc45e515796e62e845cb85a91729454e1bd8383047e01848a9514386f60e0c8a1514b8b6a0dec2dd83730606150c01b514583ba075c21580c0a20b075c0ec837b06e603c48619104a28744bc89cc23f222f00242da85bb00c2445a897c37b0706454c11f48bd8b6a0dec2dd837301da22f2850c1dd03b2002485051258816103c5775119a1f616d42dd8641222f151436350fb8b6a16ec2a480d6a1f3085402a48bd860222f287bc5c10b6a075c0ed8387001a0e2c095812d21eb0af426c50ef90de2e12561c4ad031926862e185bb07f516ce1bd8383010a08fa1e9c9a10b7d0b9e5658acd15862b14179881a8483008c00f8abc81af00dc1bd837306050246590891b1571021604291530122035c4d482e7030a00dc2d9837b06e6058418040d7a20e021404890eb22a60e0c1b9825d01ae0f4c88485c10b86082c2e6824107860d2c00781fb024e1a144d84241841607c42e6837f06f6090488550eb957e441a550c01900462a821e9c37b06e60f4c2f78303006d438e2da81dd03ae170c05f80c104b610ba870c50b05d200da363c5c10b6a075c1bd85c306e600dc176830082e71b1c2e085b503ae07641bd837303b61c0c18081732186287463a490f8ff63fcc4878462a1bf019c06350dd83f609b40fe46f3841a09440fc46ef8dde44dc84c86f289fb13f42818474a1b70d3c89f50d984ee03aa86ac1e70cc9434e17c82f51c61434627b856d0709433e03080630a91431e1ab812f038942d61c482968ef70f1c2a985218ef6202c2904b558c76199242fcb5510bd039e22b80e6811b023420150b1a2da1fda84fc32d224942662489030a12f006c393457d85aa15f2849c2f3120a1aba4ecc483052227644b2491f84a2247a848c2f30f421edc357908783c20a0a4fec48313f9421612c913ea1030af40fd4fc19f0e17447e044f3850e0422089c11309e541fe2b1858f07093df683f8f7d0a32146c7c34f7d9f1e14747be507f9cbe395428b8e52a0d3)))) (q (q (ReplayFast.packedGroup 6 0x1a5624f81028c5b06145c4455583ba0764013809688cf0074098c229203d035e09880d7220104c623380bb22c604c401b81d703b20dec1b9830102ee000c10e4467826200dc0eb81d906f60dcc180869b13a1117681290b887fb07740eb8a6b1462028c45d40a583ba075c0ec80a50f2e0ff4530806f139d0ff605180a7147d062628583cb079a1014052413181ae04c407683c703122e0a1e3c53d0a820e820c4c0d7026203b40c48acd0a16075c0ed8b8707da0f2c3f39009034e01940968aeb093e0f1c24f80d70e5a43ba1e3cb891612120422e41a783122e1c5668b710a16075c0ec817505d21eac5c5418980c2021401590fe8263142c06b8131171215540d38063170602140c4849f16120044240862c81eb17042e1839d01e902160ee81d90b4a021404b41a781ae2b345c1801f02622e240c2850b03ae076c513812c82630dec1b9830101ae2ce45b88131159a069c05d8b87159a075c0ec85c30b762e0c1fe83ed218208bc5c541a781ae2ce429d8b8f05f22ce4285902d161104c606b8131169a035c5c181a7017602140318b22834f00ac06b872d170a03bc28581d703b61694031805f025a2e1c3ca8aea8263035c88140f58786229a06bc1dd03ae07640ed80f501de1cb409880d702560aa48848b5716ea0f1c1ec8ba50176069c285853f167a0bcc14288f30f6e08a47f98ad121520f2a0d3c0f501ae0dec1b980370602069c88243d986f60dcc29d803706021a6c88243c7826203d43968b7501ae44245ab80ef03b6075c09582a908b20dec1b98303006e0f1c4bd88f717510f1e06b916b034f000c23340d7826203d439680ef03ae076c09582bd05520f640d38b3d01ae0ba401b853f17620bd45ba40d78552069c59e80a1155e16d40ee85c316ea4414001806901ae01845d2843115a2032c34a821d16ae08a411088b30f420f1c3a782e48d2b1eac5d441a7955e069c5ba849785e629c21ecc38b15de2dd41828b3d17520bcc47b88f316ae08bc4658ad0860b019488241a7802a2c3a098c1310a1603d439680ef03ae076c182801100060624095849f099e11b415481a721c60f64014916b092e1a542a2c28d126d0f6607a80ef0e5a04c418281d703b604ac0c4849f08da069c2e1800321c60e2c2e083c307b200b455f85cd22aa185c36843d98552142c0158898834f0aa4008853d07b200ac0d343d98a7a0aa400883d90052069a1ecc38b0b82170c1e1802d041617342f385ed0da10c16098850b01ea03bc1c585b503ae0dec2dd837303b6119c182812d0256127c23682a9001e433c18183d9105e08742a286f51133151434a87370e661f843db828110260a342ad8aa6905f16d41bd85bb22a226a42a446958d2a2b8a37ac53d034d0f6605d83d90b991b462e183830c691516550809f002e2ab2182c30508cf07740ed90f8860b03d4098853b0c821cb4077838b0b82075c2e1838303b60f0c182812b001e119c2a281f504b618d42f3454583ba075c2da85c30a8a0312233c0f5026214fc29d806a860b07740ec85c30b760fec0d7c0bb013504c61bd8373006e0c040ed81d701ea03bc0ec8177025a0c14233838b006e0dec1b9830300060774396812b099e1b4402b82a9093e01a403282e90b9a17ac09880f50e5a06ba368c5c103ba170c0ed90f907851a6e1bd837300d20c0234ac86f16211516821842e892f2da45ac8b4b007a2d820d7cbad035d0c161bd8373006e11dc320830282632be45718a9f002a1ccc3db883d050219d409881e78d26442a0d7c49f105e0a120d3ca4f05020a1417480370a7605cc1468b2105ee2bfa0b9c37f06f60e0c1b98b6d05ee2cd2098cae3051a2b9a089cfff002e293a07ac0f5022603b40f386710aa9044e0b980f481ef0634399850b0f6e25cc01b40f581ee03d41ce85c10b6a075c0ed84d9031204c4154811301da06bc2028305030a2e7c2028305034e259458541a786f60dcc3db87fb113e069a182c1dd03b62f0458989650f621edc7ee8733074600541d98057156506be07b85c101ea0e740ed81d70b6a136409882a9035e2f0458989650dea2e520d7c0f5073a076c0eb85c10b6a1364098811301da079c00482a901ee06140d786950bde0f8c28581a70ffa1ee44098280835f03d41ce81db03ae17042da84d90262044c0c285bb01ee03b41548545006e0ba414287b70ff61a6c0d3c46308c212ac5e48483163903de07a839d01ee03b40898a1d01ef079c07a839d01ee044c0f380f702e7075c0ed8a0881ef208c8b140f582e603dc07680f503ce18e4182870282e703dc0d781851721044e2e085b503ae076c63a40f781ee2ea42e88b9081ef03d41c38173074203dc5329157172503de07a81af03ae076c0958173025a127c154811307420e1c0d384810bb203dc22f82870ffa1ee414282e9006e299400185b50b7615148a985d103e62d820d3c3a1163a2c540d38b1101ca2c120d3c00306fe0dec1c18373216a018c57f8b07157a0bcc11788f282270aa41c3800f092e079c31c86d1034e044a409cb0b051a2d42368c37b06e60c0234dcb3b0a322e4a24bc1d703b205d40bb82e90d3503de0eb81db025604b4154849f06cd03d680181af03ae076c07a80ed01ee0a341488b65175e204c56e812b025a006c154849f1132117c3fe87b9050a0ba401b814d8a16063207bc0ed035e) (ReplayFast.packedGroup 6 0x1948618073030a03dc0d3817680e7277420283c9176501c6039807080df07640ed806f11ad028e21880bb0e561e74000874b014a2ddc5da822f043e01ec0518070814b02ec39b87eb0ba22dec1e483cb080a142c0528037048a0ba4410446f845e23f2218caf108622ba2037c1dd03b62484037889488631cdc3f583cb0a162bd401b822f205101de0d1815521c203d2039c1dd03ae076403989ab00de22a2039c1dd03ae076403b8073112d03fe07f80bb03b223042188b11176a060c1f8822f138910c67f887eb02960dec1b9889f1f7d03fe0ee81d908de02ec218809b15a61cac3ce8223048a1cdc3f581dd03b2026c0eb84931576031420280fe8927052c368837b06e6227c40d446f85d200dc39b87eb0a1607740ec80bb01362b4c1e583eb15b111ae0118abc886307740ec81af15950ff61f683f117690f1e28b8ffa8743147440d439580ce4502173c06713b9089e28b8dbe80e307740eb81d9141e267c03888a2839b08bc5cb418987da24ca0b9c3b507fd03fe8798ad881eb068c5cd40d9802229c206bc8810e5503561538aea81a7021447540918b820dfc0ec837b0b760e0c1b9830301ea0734150849d01b2024406980d717022cdc5838b7d05ee035206bc1d903b61cb42ea8b471632060c4f388d301fe275206ac183090a279a069c1d9173e2dcc59d8b0b05221cb40c189d48123036487d81cd01ea07740ec8091173e2b3c5b98b3b00c6026c59182250eda2d42048c0d921f603d42e085bb093a0dec1bf82a1039a06241d0837306060b9c06b8067054e02441138adc81230b9c2e085bb093a07740ec809b010a155404b80d3044a035437881730e5a0e5404842e783ba076457f8abd16422c1404d82f5044a0e5206bd0fb06f60dfc1508373060600dc28581dd03b2008c06b8063013602142aa822502e6292c0488aa9154a0bd41ca41738f4205cc5a38bcb0b7e2df20b9c291090a175c0b98a7681af035c1738aba81b303d42e085bb093a0dec1bf82a1039a06241d08373060600dc2da81d703b205d41e38305219e036455e8add159e089e57082271595036640280d8845b08a43b641cd81ea29a20c4c0f506f60dcc181803706fe0014850818901e211bc23582a1039a08b45c68b8f16e22b3459c8b09090a0be437a8a82845b1b440eb81db07fa1cb411684f116322bfc590828f072a214458043fd8b662b2a116c0370a161b440eb81db0e5a13c4148828d168e2b745b288c9201907361bd837f03120a841b98303006e11bc07886d103ae076c5c18b9f16e62c2c396829109e106261bd8373060617041bf85bb09260624150822d173e2dcc5d18b9516160bd424181cc845b06145e08bc316f22c4c113c2f5090a07361488a7681eb0dec1b9830306fe0e0c07a83a1214206240e68ad7030a2b3a0e6c5bb0b82125440281cd044a08b40c28bc3044e2de2116cb731746089e17a901e839b00dc28586d1039a2dcc5d18b9505ea2b1c39789a3174107360c28bc316f20bd44178bbe831318b45c140f586f60dcc18180370a1616d40eb81d90b761e5c07a8175078e0c1486786d7100a03645c18189170d036605d80370a1603645b9818916ed036601b850b01b22e8c5de818987da3fea06cc1dd03b20bd40c48aed15e20fb453180d9116d062617a86d1006e142c2da81cd0b861ccc39587a10f6e215c3f28221044623447dc82830d7a089c1168245049a07540c480a507fa2eec2658430900b007c3d5c01b16151b5e5668acf15c22b2c12090388d771ccc3d087b704460f4e83388d081eb1e5c1bd8373060600dc28586d103ba076487d87ab07a61aec5b98b8115962cdc031855505ee025c55480f500222dd440d82a715d11aee0ee81d90e5a1aec5628b3b00c6026c0428555044a2cd455289770dbd1aee0ee81d90d762b3c031809b1646089440990928d7700dc28586d103ba076435d8ae100c6155404b8ab901ea00445d8881b054e2bea35dc6d1071600dc28581dd03b20e54112809b100a088c12288990f6e215c7dc82830d762b7c14386d71125226628586d103ba075c3c18a471576019c05f48058da200dc28587a10f06291c55d873300ce22d21cac6d1006e142c0ed85bf11e61e843c1815b021e0454399896312d20e54232896687a743ec0ee81d917062e3c5b88acd1672018c04d8555044a0f4c55547ab86f60dcc18180370a161eac5c18b8f16e22ce400f82f920562c223d5d0fb006e142c36881dd03ae1eac5b98b81166e007c17b881b15d2019c1538b7501821ccc202872b0f6e1dfc14288050fd91eae39687ab1676007c4e1882f16891eae39680370a1622645d188ad0f5501d603a8732915b08942df87a11616229e3c1900c91331cb401b850b003e01b41bd8383047e20bc8158b14905f0fc41178a628f571b440eb81db172e08bc4798a0d021e24723cbc00922d60dec1b98303006e11bc07890a10c760e2c1c185cd0bda0f5411f89dd076209743cb80a515d22bb45758ae515ea007c117876a8f2f1b445668ac515962b6c55d8ad10f2b0bcc372472d85e60bd45a446f583ba076445c807113cd16ce368837f03ae07641bd838306e6076c5c08b07166e0bdc0c188d3134e04444f44555804e16cc2aa46d181ae2cac2e88b26878f075c0ec8069078e05da2d9c5b30b490216015808481a701b42e085c301a5)) (q (ReplayFast.packedGroup 6 0x24f649e8bed002631c249ec01b002a2f5a493c5d51f8d1f6e69685d11a3516462c887da815b032c05687269243068424f813284ab017c0db80ed04aa075c0ed89f284ab017c12a80dd017d247600289198996245623c836b88ea0ec48b3858d0ac6451c0ec40a98c7e02a2131c263062e0daa1bdc06306f5100619184009207141435448fd8bd226fc2f248f187c21732475c06306c9236e77d80050bb20b0c740487f85021dce3b9810881ab246c06a487b90f621fc7dc48d7834612b484a48d382fe05dc1939126893702e424d43c9881e0fb41e448c981960fbc48148398bde20e2462d13f05720d6c095435182ee0d440be48c18c4e228c31148bd9fd63b120ddc1bb02ed22ee1d89167012522e629d8476916f21ec25a87df1076226a2b0ca850e5d0b5e13c82d703ad0c8638285eb0c4906462b08321032122ce2de84fb075e10da458c36d06f20972456c17b04d60db412e48a98b1a10d2451c35d0e191b5e64186d71919227e27c81d8835b0c840d6474183a2155c3a048999ef60bd477a457b8af63204717822f1c75225e26983b086a30d440e5489582d21f5a440c56b089a0762040c56b010211340ec84c50c0d12261938488846322544408f070462329a44aceb1192a08bc73d4881845608a466444c78c7e131c23c486792ba12340ec84c510bf109c1d8485188964362417c019003e2f4a1e7d165099a0c2c210841d08e60f3c1fe438187023ee240fc51705ea264423087f70f3a214c51482229027141422381d88ef31de474b46ff8bb230ca336c4650cc9162608a8dfe83670bbc2c482f305ea06cc33686fe900b3a642e98f608f7b0bdc42247ab9d0e17647804419883207623c2c51905e61e123cbcdd70bb2382a3c9c229003a33f23c5d0c703911dee6b082911dc11de62ea8e8a8edb45bc7508ecb090a356239fc5d91dc91cee4a38ef909063592390c7211dfd192e3d0878302b10b3e325873f0e760b3a325cf891f26120c6c642cd8bb23ce211cc2cd0472192c42f473f9b1a1cec6d446d18da23a02396c5d91e051bd679c83ed1e991bc636b8cb705e6323236bc2f905ea3212368c5d11cf11a6e3dc89188af715ec11882291c9115ee645822b190510ee2bd843b0ef51a3e2ec8f7e8c5b3a142ea8e7886fb3c341f68efa85430de41be82a08c4316341d840f58036060c07a4105825a04cc28181048c0b06dc09645c582ee0c9c18145b382c60b1426682a707f216342d991670a4e07622e1c2bd09ae17061d883af03fa07ec2f0878b0c421a3a2ddc7b10fea249a108c2f90f450836106821103ad16d631e85eb0f2516ce23a860508f1169615480f88b0317642bec5d31cad01fe1c38027211e086c090807f00b30ef402c45558ba638ca2a6c4ef1c5d14d62e88ec68a6339fc278c5d91df113be2ec8e44894717bc0c34495876a186a249c40d222911be2858472806f00dc868446b806e40ba21ec0370a9910c601b907e883700dc7e14401806e15f21fec03720990f8601b89e2858700dc16143d9806e24f21c2c03708010e0e01b858086ff00dc20d437b806e14d21b2c03706c90c7601b831c86e700dc48a430b806e10f2182c037225508d601b823485ff00dc27742e7806e1712139c03704e50b6601b8866854f00dc5024241806e1de20eec0370a61076e01b82fe812700dc04941d9806e0e120ebc037061504e60338138839b01940df9070835f10341ff41a7895625220a6c027094504ee01b8563092a132c8b38fb7076104460db87f9021f04b4082c2d9029103fe1f2881e81ef1ccc06ac7b71f71034e2658fda818b145c0c640bb881a0f22052c64108e102462569040810b09144104071881620da037c517079500de038803700de170c2dd840300c6034a03bc13713061d8c0824071934200da037c06f0b76170c09d803680df170c2dd803707f62b3c037806300222b548848aad002a2c2a037c063129e00ac5b985a5044a252a01bc091006e01bc0388acf00c62c8c5a885d710462e7a038c03700ee2bb4048806f0bf201c459d4077806e01bc04886d100ce0a9c17390f105662e44202850b202a2e52038c7ab00ee01c2037c0bb00dd01de0c18b0a80e31b44397878100ed01be01b8085159e2e0c0ee81d703b20dec1b98b73014a01bc59d830105e61ef4860406f806e2e4c0428acf014a01c45b98b830da207744028b9707de01bc458810f022242fc07b8aed060a2e52052c037039a2dca039c3ef11f100de01b8073048202160ee81d9035d01ce01b801f002207740ec873f08d500de368837b070600dc036808500e6068c11f807080e7024403985f91189021604880730bf21b441bf837b07060dcc0428ae500ce0a9c17382b3167a10144078b0c810b024403986d1014a019c1ec808515e5029604880730bde07740ed82b307be10140528af3054e2e9c39b87e107460ecc1da8ab3042a0172052c0730da2064c06a86d1032602942568b84814b01cc04885ef029a0f82042c19315d500de0488073010a0dfc1bd838306e61cdc3fe80370a1614ec56b915d157900de2f780370d360f82042c073012217bc1c48063010a0aac529407380e607740ec80bb01362c0a051c287126d01ce1fe80ff01221b440ee81d7014602ec03780710222043c39b872b0fd61e740398b37167e0f242028b4508de0312039c1d703b2) (q (ReplayFast.packedGroup 6 0x14bc29183ad069613e42658b0708a6230203ac34b083e0eb426284b9063a132c0868a0f0bda107c15690fd07ca0aac580844d05ce167420190310ae615c403a83058da60b3e16782f905ea392a167d08d1c8901d603a8cc71f2e0b3c7814075854a0c1468c8e571f2a32fc77d8f3903460abc7dc89a711e601d43db4305860a319c1678d04860b0a941828401059f08bc16744019dfe10047224305990e100466142cf84421e843cf874f1ffa0b3c1828e4b201e32b2182c2831f720a447cf42cf9b263ee46bb41558556107c5078f89059e456c03180691caa345c7c78ef9197a068c17c822f04421e843c181550306362a167c41f060a3e24155841f0bda283c1ef83db00c601a42858e551a2e3e3c77c8cbd03460be41179060855717b41c482ab083e0dcc58086e30ca226fc45c8b0b059e14a47c48f931b1a395c623866b1e7114a65808373137e22e458582cf0bda107c1a583ad09f22574583852907b60f94328893d07660e6c3ec87d520121ae45368da896172be41618b088cd70a443354b098ba2173c2e98ea6960f0764201858b07b52c162ec8cc296073be42e88f1684a7094c2a581d6960300241854aff95fe00740098c1295ff324c00b8bd695fb009400c8c1895f708bc1158c92937f107c2f6895d137e15ac2014af980060c2a538c5ed14e20d2a57ac5d91f1d09d60bd823f04ea189a579c205040e075a578c29b03ad257e14a82db12060eba330c6390dd6198245dc01103de07c4112828712bd1d16255848a8c2b3a3c71b8ebb032637322f1c593018109be45d868881670bcc38e405b8006016c02a80b304de1d12218c63f08ea11e41c5871313a606c434f848f0c2a10c41df85e295df439c89683b090e7104c4398a3295db01a4078836495d712ac1b44ae9839e07440ab4ae7804e025a572c023004a356a180c34f11620c02513c4fb08a2289a3ddc3870f75013e027812a95c701940634acb808e115407549f380c2074c4b381b713e51e961b88aca812f0e246304095812a025c11287a495c3103c1269022948b09345198a450f351ebe1f7818300361eba4a0c4ab12812b7e20983fe95bb108c0ec4adb830a14d256cc5d11ba12b5e24784bb08e12b56305838095a70ba443d4ad18a6a3a8254cca991d5116ee44d883d06de1dc408dc5bb02352b3e17c8a0c94cb00345324acd85c641f2487c517121e1e843db83d387a6201a335c0150cd52b2e13b827a838b43f40e2859b07610b8e1719130958f146428d8f5292c309344b0492b9cae03b4702454f8a9e0bcc49587b2958b005c5fe49119222234255ec50b0b692aee4c18763021124ae3ce8a3290eb00241d8892b0c89113e2f4844f0bc51e660c287988d1b21d42f143598a4607620d8c69f13a61a341ac81b08de33f84099412586ae049236bc6f10dae328c17b8caa92cf094450e896695730af40994ab78d3e00e42f484530785275e45d8690879f03bc1e748b381e2275a164c5051165098e1648262815b004c056411181da04420e6c5b1039916ce07785b2810313fc0404ab387124012361c44d0d85274e31b89d29173190445c482f804a20ba302c0ed0c09247600685cc854f03bc153442b88560eb2360c3290d81220631f891c8b3b13fc440435f8b3a0d7a374c6390dd12abe34f86370cbe0cbc4384aad85e609fa555c2130d4e1792028c45500a22f3226dcf390ba63a2a20dc4db08350dd6348868b06ea136c2cb84fb03b12aa62e98da2954f11448374aa58ba63462551c5d31b192a86004825b018d2a7e00282c2878f0fbc1e345958b2616543154a858ba63422541c18d004a3bf253bc2f3104129d601080230f8529c62c985950c4529ae27c845503b112fe25f81d894d33b642ea8ea494c70ed4081498d8ba62fd23adc98d1e8e1d6c74649cd8dd627323c6c78d1da129862ec8cbe94a73abc2ec8f70949f114c2f2498d931a0a341478d9a931b26346aa4a418e7e39da51fc5d31be928c63999090945300846c94a278aca162c0ec4a1f8bb237fa172c22f05c9287615d82b703ad15de2bb8fb89027132c20e8813075d283e033830a941b28cc126903f0f35282631f8478940b146c53a887c8c9716fc17c864a93d30ed420583fe93cf017c06d827a93c70e1c017800e80ef005403b49dd857e075c13a803893af14f403490a507ba171c20e841508ee11e41a884f70ade07624eac44d13a314141e149cf8ba232ca322c0c10c8a030a23fc47f1a8638242408e2088ff11fc69f84851c0511fe241847f1a71273617e86cc8e77176470342a1854207b2390c73b0e423c6a4e3cccf0456325a361c04721451b06361913689b716c42de84da86371b0418d49c597ca30924e1c005057a109a225c0e9089609dc0fc49bf87b6106c1d8445b80d214bc2d885ad08b5258e033836488031b644b141b5836a10022d0c009000a02542d0809c935b111c22a80c0935700845f549a3882e0f7a25bc59b017a12da4d0c89511be067e193819e884f04bc872868c8833109c20c499f938e0eba3b4c56b03b1126e0e881cf0a3242c4408444b8896126a0b2c1650ed126462e8897b8baa31724b9c4d7069525a60d190bc92cf1ac486e81d692cb095c89f4963834628e24afc2f51225253e2ea8bda929700640118c2a898704ac2618148928f01840bf493d927a008c00f8019179d) (ReplayFast.packedGroup 6 0x28aa3f4c7e90799281e0ec83b70a8d27c60108732863718fc56b86a10635272e01089bf8a2e2b0a4d3c28d0501268e12289e692e7008c6a3496b8042151247cc5d31819230e205843891830dbc393489f87d602ea412c4cd1145151e44f83ae84ff09fc719436b8a8e176413f42c5899a0b14077836a8d8b04ac894812e808304bc0ff80408aff082c05a455b895e0d2e1a580f8843728740eb857f03f902d60fc863700721a7c38182710c2e23f203fc4ab0ab50166014821b0ca201fc4128059016a039a348c28d09020d9a2c7c63f071603bc87682bd14121a442c790730d8a1732218c38b08621c4c36289d291730a7c1058ab69167082c2f28d33221521c6557829d10e122ae01189369117222c72948a38c7603bc1b5866e913f0dfc1d6488b8ba239a2279c47b09e521be31f891890573f64205882a8ed307e4528803889430af40c5443b894210ea292c5252131140e0088a2c80af140c27f80568e5311143b441ad899a03bc239419183221ca40d648138ba63c82400c28d05ea21123eac5d91e791e2e14688448ee3162c44f474f85ea21ca38cc5af029117162e2817e8e170dc41bc83028ddb37442ec8e048db3389c2e88e0a8da717645f046b9a29e05fa333d14f03350dfe25c837e8c9708a483a46438ba215922ccc5990e15020e38c828f0516020a319c5d91bb9189e17a8e748c47176479945db8bb23cd22e4c40b10b504b63c5812c8af7174c7b1456b8bb23a6a2b2c5650ad628d4724456b85ea0bcc73845659dda3d8c17c8e4e828f412c0a344fd89fa050a2aac4cd01de043a200c40121491546078915f2149111e17b82828127111c049454d882e2b721f8c0690a7a42941ee85c907e114a6077901a84df18fc137410f821e04ca280c0ef020913ee0ee80a488a315942b5847281d7076427d850102bd022e13b84510116011407545218df215da25fc4bf1dce230c72344bf8a4212fc17c8f4a8a43393417a8e668a2b060c325410b8ec6042a268c47908e618ec28a44c18c7e204c45544bf85ee0bcc784441f85460cda200c5c708ed0c2e03382e503b20f7418e8d4901e20c2a1f8c42111650dce033864514d60eb20b2c5a702ca21821a5c83d0ee2169a188c4d1097d0c2e32280eb20de0dc45b742ab85f242e482a8a4684eb3d0437c8f3a84a7019c4d14221848a44420d5c5510a41063e17c852881eb12b443740758712283c2f6841f15f22c04155807501ea0eb418589730762134c260837300d2088424f845303b2177c32889bf0c66176c2e68275031e20bc12981ab1aba30c47448cab1a163c9c1f8888a835706ac4e542538bda107c57c80f506e60eb44b982210bbe0aac1d884d308a609d418580690712283c5808075098207644df86330bb61734129818e84ff174471d42538af6116484281fb03f20724154824504a6190c3768667050e09fc10f854c84ff1e7c7fe85d9050238c20c7c547210a0ec424f84d308b207242a581fb03ae0aa418286430dda199c143818f04fe21e42aa427f8fee1ff43bf87b9062209fc28d8f408623403466381ab1949063e6b28d950356352a07ac41f0bda03d4031838481eb0c4407a818f0ba239240c7841f055601d41a580f5093e188c0c685d50a3610047974623803e00643288bd4831f03d403a82ab1e060c44722851b083e194418580630696127c0c745559f2e174c75545478aaa395a0c7cc25031e3292291ccd9002a2f82201c4632022169a07ac37301e90f6e2e88e2881eb01d42f6841f055603d4291915b00d20d2c24f83db075a11341f28459141e100c2d684df1566151c0d58e5b0b9e395a2a3ccc71a423e5c11788f90ca2313a294c51b1001148e20f8651069601d424f850b127a063207ac0f5062301a418540f5862201d41a5849f031a107c2f6850b07b603d420f85ed00ea11641a583ad089a0e2420185ad09be1c4c503431181ea007c00c831117a106ae28d81aa81eb01d415580f50a3617541c98401883e17b403a845906960eb428583db089a13e41c4871309ba16b458340f5883e0aac2f680750696127c50781ab01ea338c0c98d1081eb01d422c82ab083e17b41c480f507b60eb41a5844d0baa100c2d684df0e260e4e2e88fce81eb01d422c82ab01ea151c2c5834a81eb01d422c82ab083e17b41c485ad0696137c2ea87131c5a334407a8db686b317646ec41ab85f221e440087f70dee1e7453d862a80eb01d4185841f075a018c57c85ed0356177c13ac1ef224209d20d5c34b083e17b41c4862303560882173c02512d505562e88a1880eb01d40aa877c84430aac20f85ed0c4e188c53888a282ab055420f83b1075a12e417382e482ab2c040aa903115f217642ea85d105863b4a0a7c22f0d5d01d603a822102aa107c0a783ad05cf16c4155841f0bda114c31386230762132c451414f8726053c1dc82e4829f107c0b185ed055a36ec1558e0d1602283c23983db2062131425c90fd054a0c1470481d91c0a1b642b98571147227c40a78a9085cb14bc1ac4221883e17b417283db05560f7c285806900c63e247c78cbd1df2395411782f904421e843c1900d1b150b961f282ab083e283c185837300d23be47c48d171f1e32f472a822f05f208843d0874f05ca19446224155883e17b41d6834b098a11942ce83da80eb0554155841f0bda01d41ef83db00c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc078891880d7020c07c806b06d504f628e852081d3175c7d040a98ba63e5a035c0f900d613341d884050152285c74440a9899a0ec41b185c301de1234054908510be072408740a9880a1cb42ec8ee51e02026e8ba8efc80d7026c09e806a813739dc4d28e8919de0e846e2406b81f201ac54284590912026c2e884d11bc9026e4238305074101ae5428915093e21bc2c380f9078a0e2c05489af12ba219c0748d490a4e426424885690ace1994195809b00d600b40074527963a149c2eb8f2e8a4f2f44268c643074102a622080a90e5903e607c886702e22ed431641b18f6e06c207cc0f110de03e473b8e831cf23a2474384d109db18ec54644d1878a16cc48a8b6d093e230444d40f981e20f1407c8117899a045c1d84489a0263c0a225ceff0b9e3bea07cc0f110de110439680f9027b18ec5da40f981e2245424f886f015317647728f011dfa377461282af01f225dc41e4083878a02a4041813d06d62ccc07784cd122a171c43783af0bbe112c842885f03921c3480d81f50c49112e2668363091a0ec482b8554883320dc85687e7079309147fe8910822f459c08b424991fe3aaa0e8c95b19f106b67528a0d1d5104f607784cd11460ec48b383c506c6112c09e81179152134421a4083815206b41b581c5054a020c29381172072340208bc2f3078a1cdc1d0881b133a068c53b87eb1c7a26bc4c4895d01d222940538ed721e63aaa041c1c508a20a9404183c90911020e179873303461c9c53b87b70e8e42ac1228249048e3ee40e881f903fa0aa44fa8aad022e127c2768289075e020c2f08a36879303f41498b33042a1b4a0d6c0a9035a03c420c87370e661cac81c87eb0f4212a46808eab221e28cc207824d0792142c17480b1194206844a344198832149e81c8dd8883303c443790391dba3b8c43382af02e21dec49b41ad815210640d68450866f1aa44ba821303f506b630180f110de0f1439990390f6e06b419b44898bb2348220cc41908a340e42ec8e0c883303c443787330f6e40e419b817110ce17647ce417181e205c219bc1b1051e17647d041b18502175c2ec82af1f3d06b62f88a3882e3149c84c40a9815213340b888a30ef105c605484cd11461f5209ec957099a1234077838b13121064842852708a2075c0d682a30aaa06642b6813d005a08f40078171066d04f6030848902f902a60548cf11b8e3a6c07e8e3101e221bc74c813d0ede3a5209ec0f11d16219c2939099191d02a6054836b027a344439b851d05f21cac3f589c90c02343a09eca3f0af603f617c83a081530f1407880fd0c061bfc265863f027a06c405446ff8c06110437f85d91a1a3cfc7a08d770f92246c413476f8f921ccc41344418b0e062c4dd911081fb2f0c07888670a4e42643ea40fb81fa0d9c22f80fb0881015e002805682371f7c7ee876f023500ee09b803a97db32b48ac8c32967b2cf46384be18a7e26842fa48338a320bcc2fb881710661c725edc1e51461080e81380c680af015c1014bd78816405a383c70713a52f565de8ef697a7241c7af8038940f13145034bd18bae37a24d0c8950ade268216cc52505b2151a5e7c6f519652f2e2e985d91f212f262e9868e9787176479d4bc19c0a16a47054bbf8ba63e425dec5d11e1926ae00b89aa954700840128aa2970717645c149b3834226ca5ddc5d919751f562eb87d4977337942e88ddc976f174c2eb8fc6976b174c2eb8f229767127c4844bb1804233625d7c5d119c12eb62ec8f8297533cec2e88f5c974f17447904ba5820a11d21d5c5d71ae102a6265813d015211d42de88a907552e8e2eb8e0897430e2c1684b9f8bb238025cdce171e652e5e5a18ee483cb078c0f29092970b005c5c24b95a11641143264b93807a3d125c8c02516fd24861548920971f17645524b8d8ba6175c7de4b8b8bb23bda5c4c5d91edd2e1e2e98fba970b174c62a4b838ba632fa5c0c5d71f252dfe2e98f7e96fb175c7c14b7b9aaa008c74e4b7580d22dd44ef4b7988261fb25bbc7d7011e22525bac01b1a8d2dce0c2886296e3175476c4b6f8ba63c1a4c9c5d919d50d4e1a9899296db2b646e44b69963e3a723e1c7770f852d9674e81931b95262e4c58cf896c333cc00f8c6296bb3aa400f8c9e96b339ec03a8e8296af00444d44b51804633525a6c0231ab124762f786411239015e06d8056969717645a34b49804a2d1e2e98f88968b176459fc5d31c092cf68ac8bec8dfb009437e4b3b8bb2174c79c464f804a193a59cc7a112992cde0128d76965317645944b358bb22cae2e98f949653175c7c64b278ba6343a592c5d31afd2c8e2ec85d31df52c8600e85d318d52c762eb8efe9633174c6234b158bb2175c68e4b138bb229fe2e98f728e2317647ba465394fe3bd21a9c71106da0d4c32947298e52138427d4b1191aa344a587c5d91ef12c362ec85d71eed2c06012801d194929b62ec8f8a8cc30094536429385ea2c020c6c4ab0319083e1498aba816b18f405a869f041e198410d4b0b8ba23982583c47b155d261e12889869603005c35d49af842a44441de86510892179a215c42b135e177c4804af9921a447256ec49f14112ace83388209523252c16fc18b05be44423dfc7ed0f7e216a2c7c4cf0b1d29c623d8aba91bb085446e4a6d802e302a51cc63b0e0528d615789369433292c3db4a0f855e) (ReplayFast.packedGroup 6 0x8de2f0823716b905460a880f11c660bdc2488ea9085210144b08e788923354c37c80d5070217cc609415190de42d475483051cf208dc719401d806e024c137801d0bb205440788d8f1cb211c601081c5851a1ef20a8c86f216a025c7cd83051dfa3304157822911e500762ec80370126043400e80f1038a1c7c2d084cb0c7e10a4260870307aa0a94182847113c212442b78e4505461c940a845a1860a168238fc0210e3e280c214840512c2359200ec86f216a025c182801d0b4303dc4f08f00803b178400e824d11da0abc662426f84de09242d08f9d0ba23f2a2d0c0f10bb216823a1c2f313c1168672f8d9500420a3451a8fa30852101449f8f0284df21bc85a85a11dba3b8c744826f1c8516862d08f9d1e5a3f5c73a80250caf0bcc07b45a18bb23c0c7d18305046e397a27dcd4d1e690eee2ec83af9c0220945be430182c60bd4133c4051419077617a89e0812701ac069806b179100de463806b03ba00dc035809301a724d474f4093970e2f54126805117aa23943c989c680a31f1465d801d1d3d00de463803701e20dac077800900d62f5404c80f90482014404f80d30125090668a85d11a550146028890d127d03e67c085d11f7502661338e0080a327d407c82a9080a43740fd81fd075a014445880988127110404f40378126231c035873d006e07765c78cf4806f0dac3208915098a12e424f82c500d607744fa80f9055210140fe8981075a0c041ae83b7006d077670085d91b9903e64fa90670ea900de12081dd006e1b3a049c86f0c82024c2668914812701ac46380930e7a0dac22080f884e70b8c3a140f9929603e440e81c91f023e14137c2f3046f0abc52240939a2a009467a40839c1600946eb406b80d6168449e85a11512132c041864100d600441e2838707760ebc8b383b105a2077427d82370126149c137849d13ae196c32b82730d9d16861e2808315122954069c0d3099619041c383bb10de0ebc8b383b105a2077427d8237012609bc24e89d70cae1b3c82f8327064a1682544c08314b62a22542ca85004a008c69a4a29945200940118d5e9513295404182a708812a166e480211a71280e50182f314520abc5228ea50042363a514ca291d5129d6207896094ab01ac1e28433013d03e65628916810703e4265836301f218fc265806b137627140418a37067e10142144a379296302c00a8d4a942f252c5fe80151a71027e327809e92db1c745d88cf28e3b00945a840f992da1c7407c45278f1e29d42938c708e3b1c74509c4cd06c5281e4f48a039aca008473c49e9804a008c6a7481d93d2009400c8c108393309400b8e7881f30f1403580110e3a134440e836b099a252c18289e90762072441284050a5203a415480f893d33a2c00b8c328e3b27a402c871d0a4601aa4f4c9af13d127ce5908b6093d31c7403589e917be00845ee49e9802e005466a49c99e7e006461e49c5929630cc00a8d76937726ec7da8c4e9377005400c8d94933b271400c80151ac91c7638e896d878a10ca38ec06b0e3a25b46e380211a6d25b64b680111b92245c00f8c7d0e7a37144c5c36b12eb0854599496d8042009469c495d96363aa2155c51d0555251e467876e92570bdc495471d80d61c744a38e8b002e26bc6194947804a00644d78c108e3b01ac4a3871d055e256e5958ea88e3b004438e8eab1cf23a8c17a88d111e61edc4ad8afa8e3b0044010895d0e7a0dac18281a30e3a14746ca495d803a178465f8cc7045641d24adc73d0f060dac28e8a46928f01ac4d7894a9257147438e4927924e34642e78d1c924f174450949199e42174477e48a9940622a2488c5d11c9522e663c88a0916736342e78d90915338242e78e04914b175479448a38ba2249a450cf3d0b9e3ce244dca551229219e59a8a9890bf2a246a9482f9e02206e2e88f24902b17c42e647e7967633c23e4cb8f03a11e963cc85d917451e666ea85d51b911de63ea87788ef72c544c547779c521744706476f96121dbc5c08ea28edf17542ec8ed28393415c2cd908503911d7e283812c814f20641f790c9014e01ea396cf610e1b174479f46ff9f3617447e4433f8a3a20dc17b87e71ffa215419f40e981d23aaa237c47b08dd18761468a3480d70f14035843380b2082c246911f03f20b0c440812112ae058c41285550d5210cc30e85e482430b0c015911f041622840fc4113880a20da02cc121070e00a402c800e80d701ac08986ff0e0f25b474946ff8ba60b34089c2a702262db408982a71689044e316872f1ffa044c1b586d185e617fc53b4113822618b406986d10ba200f475446d19fb6127c0698113135e306c76a82af1276356a089c62d078a0e1c2e986d106d60bcc089899d0bb20d0c7c886d3942a3e4a089c9af17c625dc08987b71a5e3ee452d8d31099610a48b3870708691b467ed849f01a626bc2ec8f95188e0abc49d8d8c8c5b2c8c3684625853e22ca260c0750981188607689f2886310c4504457f8afe22e2137c4cb04dd09b613687a4879f0f3c0b145e196021d7a2d9cb7310d90c6e247831a8a47252c291456d8f3224aa046c57301190b262d782c88aa3162c3104527804a1dda290c53d0aa113464178afe88cb0e2c467441b8c7e2b5a1ebc4650835073e0e783d6891300644f4432b8c7605c448a828f8972281a0d8c28f036103e640a88368107)) (q (ReplayFast.packedGroup 6 0x3540a582a500b204f41018df11bf637bc6fe851d05f22cbc2ec8245157e371a101c2f314921e5c1798a490412080c1dd8dcc8407080c599420986b23832101c2f30c061be420c851d080a2cbc1d883ad0c122f1c2ef8a94827b37846ed8deb1bda377417b86f922ea147420286bd07621764427849f1b8a0dbc2d2911e81ab016c02c80d50c0600742468587027a0b640a9c33711fa082c3b7413d9362026436c803d0dd9035602d80591771016e0a5801d0842061c18985c7097213141b985b90ca20c2a02cc05b027a035402c8b411eda0a7c4e4820880b3035409e805b07e2054c101805912960826564845c8407016c09e80d507e2054c02c8c3f14961e842ea8f6b223e0c6431d82a9113636120a9c6031e823cd413a851d1592084206ac0d5105d050e7df8ff10fd5035609e805b003a0e1c10480d51dd23bcc28e829f184629643f28fbf194626c446540d5936200741c388cb01aa0bdc37c81210aee127c2ea851d122a18ec78840d5855e3c546558d750eb20fb402c8c3114b2035409b87e50ac2054c1e5413d80b600740a18009027a08e451483cf1d323d4479f8f6d0a3a0be45128cb5085230f452c845d10b61dfc1228405040510a60a580db10ea416420289e7060309148564239803a016c0a1813d02960a9411c83011d363a3c6a882f90df2147410886bd048a215c888891b18210c0602d801d028604f40a582a5047217640a58603060a3a2c7a08f3504ea147410886bd048a444442b8977186508e600482af05e623b447982850d5a09143d887b70f6607f42af836f10a62bbc15f836d06ae1b840638405060217442ec8a4b08521be409085770ce61adc53e84a70a1e08e2214c21518410c067f983011d5620dc74f430183c225dc53e86f92222313a09ec7ab041226d42ec89a51d1204f473e414380b60c040a18805079f0f3c4ba894b0bb20ff681c8ee2879f3e8c75482931666085462641438602016c0a582a50c0600741c383cf07fa10a430187790bb218ec2468e9b1822354448a814305f21be409b8bc712e110a627d856b05f21be428e82210f450ff60a583051d163d0479a827507fa147403686bd17da25dc42b43fd82960c147458f411e6a09d4656851d04521af484485be879f0c0415782f311da091415782850f6e0dfe888809f0e650c063d58a4100b60824139863b122a127c2ec89a502423a22139c5d50bb23a1205cc0b900b908260a583051e063b9409e8ef680b70f3c4d88641070e0f3c00e88cb122a09cc02d893d04120ff4180872d05e60dfc4c88a4b14ee1edc2ff437f803a190448a84c50a4a0dfc2a38a6b14ee091487481fc86030c0463c82f31f7228644c843fd803a0e1c465805b127a0ff47c28d931f2a33143a687ae87fb0c0445083f1855e0bcc56488ec841300741e783871196190448a827300b624f424f820906023fb2104cc251aca3c047728137055e24e202dc02920ee082402d800e879f18b44d783cf10ce17442ec8e931836356c1e8c2f301a90f3e04f84db0cae256a180c2d900390b167f6844a82a328647dc41218df20e0200ec30102a2007409082c505850c0644082c300390b9670085d50ba23ef211bcfdb11150546219801c822f004404b852681273aac00f8ca080d710544ac401d803a01d4049401d822e1f9c0a88117003a01ac11b82c51b8d054608b8151021a045c00e8005000600440358365046e3a6c1728e311cee093422e4237822e2cea035c11700d613ea08bc117003a22040028003002201ac11b8ebf1db60c041628dd2860301ac75f83651dba0e745078b5885cb14f41f8835b0b8e0e148b2841d060108de5e58117822e07445c78117803a08dc1728117058a2db208bc2e5000a01ac08b8dcc85cb0b944408867002200140018365049200dc002800306ca092400881dd1c5e39e4276835a85cb01ac06942c5800a000c26682c522ce17ec0b185c7083a0f3c29e875f05c90c061a8857307fa076425c8472846f007411b830104dd0d6e1f8853d122a1c0c23b84c507a216741d6430180220774591426f8bb202a2133c5d91f0d08de002800300d60d945e441519e76176474a403785ee03da00ec093006e00743838151178508b648185e482a3054459386fd01e21764772830513c1054604b8b270e7e09342ec87931959007600e8151046e08b466e423782a200742ec8cdf045b20943bd4151803a05441168ea51ba620945b8422d82a2007422c822d10d617443e6422d82a200740498037070e21bc85a8097001e08b411b8267137a36e41808e4084cf0bdc133824d146623b43d082a903fa26041ad852913d631f2133cdc5104a2a3211bcdc91cf20c140b18405035908b66ec8eab104a29720a8c01d0126054411680ef0e7508b685a80970bb2381c77e8e59198220941168f9882a30074049803702a208dc2ec80ef08b2216441a828d05ee0a0c3d9879d1466377211bc0ef0eed054643790b5012e05442ec8305046e382c72e8f01198a20941168f9e846f08dc6dd8e4504ce058a11bc5d7046e2834848840512ee058c2208bfc846f37744128efe82a317647068e5f1e06331c412822d1f41007600e81d10bb22a9400ec093006e09bc00e878d02a208dc07885d11d02159457289e0846f0e1c4378097001e08dc4de89df05ea007c4f0423785ee08dc0ee80f71d0d) (ReplayFast.packedGroup 6 0x26a4358801109da324c6a98119080a108c20b911b0c9a4054324811b0a1645bc154863706ea1a2c35082ec8233354c09b8ea30b9e3a9c068c4ad14be1a7c438847b227a186c3fa83b321560344346811908ae191a21bcc93182633cc209824d01ad0cfe0db8b630ff106ee19f8069073a42d400885990b3a10142d085f90a820fdc04781bb086d16862b9817318422f7c0ee8c108b3b1b8c2b98a9b08260ffc1da890a8b3300b485a44b9897230446788577876a2b7a25cc4b908260774262c3ff076a308225ccd01097213122b9ce8b1d560774679433f867e0e243eb8011036e15cc20283ff0fda127c55c8575076a30642558c1e8aeb3a842558ea88ae70e243eb8011036e01a486f88e7048a021c4a98820867f0e2419f456b8a16158a07ac51901e9158e2678a088ac30f5c270859702ed156e31f885b04861fb2213c63f057a133c213455586d63b3c83486f905f21fa22a3c061066d00c6018880e8a53104c1268b948063104c12680310c9a41140574035806a0e8a292c1dd117a1fb206bc01301ad13362668c208a1f004c276d07b098900d601a80ae89b70fbc00d893289a70bcc28c9022899b00546b044cba0f61eda262c7a107930bd41e48222898329dc1e4c3c90e5d12e6631907b17bd129e11782f520f61b7a1a5c2af06951246209880e891b1a943464485836e0524087848508461362242c1b70222073487a812a88e7141c302444b85f23fe2220c413159d10ce209861887e3357c7718e41193e0fc428d902c8853146c0c643f19dc60be472043d18a16056a1ddd06f11cd0ebe114891287071a6c223435f855e156a1adc92506be1b3a107c5d906b6083c2eb85d307063bec1498f9687070e1c369420f8ba63e4459a835b02c6005c4d783870706016c1dd820f06b2365414683af1a4228ec10483f912ae03b43eb81b7021e1bc424f84d305520a043d887b706de1fec33a84630d26142c56082ed00590ebe00b873306e628d439b872b0f42331c10487eb095201841d7435985ea0d62107c9af1e06145c8b08d05079e377415784af041d0f3e1fc895701da06dc08786f1093e0aa446643bb82c60f1400e836b060a0a947be81eb068e2a4c37c8f028707174c1c18efa875f03b419b438382c6174c6c6834706d626bc1c38383005a32fc1b98b8f075e1f5c81b8bc087070a341a385d3002e26bc0308383171e0ebc14090370f621edc5e0856d06de1fec1fc81b7021e127c26984630cea142c3498ac105d90ebe1a389af05520abc0fd8bc10ada084c0db86f087071ccc51a87370e561e842b687eb09520cda0dec06511be06f21b9c24d0f250d6e4d78b1886b3145c37c90a7121a1fa21a1c5430ad205d219fc02d0fad0cde887840f049a2a1c519432b944602c218ccff321210a764bb9090836b223c52f801d0c6e2f1434f89f70d162b0414e832d036a0c44557856302f90c2e2e882d98902356a153c49f115d0a3e2408d5e84db0d8c0c5868111b908e629685b4814f1cdc39980010fd61e843a580a6837f019400e88e7076203040df84de84230bdc50240b986c60ef432880b90315058e00e8163003a1df20b1cb471d41026e5d9833e80b3064c1a38dc4803b0164266801d062608e40b1823904da026c10885d50bb23b02108c09b00b204341d78e9e8137026c02c88250472058c63d823902c6007402c84cd07f20ec4088836b080a209410885d50bb209cc20c8ee08137026c11c816284db084402c80ef099a007431d866f08ea154483981b70209058e02c84cd003a0ec41fc8abf017a155204dc23900b220941fc8779003a0164266816302220dac20288250422238c13680e90832026a136c21100b203bc4378f0108323e8a11cca1300b108461538059803a0164265863f11c6084418983871029084602c84cb003a21bc47189b700b2132c00e9167091a24c41c1876e841f3c0c6b28efd1bba0d2c612420384a209b40fc40b9842a44443ae80b8836329347a04151918219d209ec851017d035617a82f31b85016e5e385990761016600e842b00b22ea402c805b1bce381c0a8814b027a38ac17a80d482a3370417980d59492327202dc01d0b0e016406a805b0296058409e801101f222940a882af20723f5a0a8c01d02c2004481c89371faa0a446da40f99dfa40e47ce405b891a0cdc46e8239129603e402d8e731fa60bcc52483431db5016e246833711ba080c02d888b18ae0bcc0a8405b891a0cdc46e821100b6250c62d8fc71da2292c0d840f992963cac79482af126e0a446b740d58406016400e80d50472083c37f80d5174e03e4108c94b0422176481c8edc8423082c5248b330c4d083e46e911103161a9c10840f981aa26bc10780f884733e6c72c8efd05e62ccc5248fb9042a3a943db89771891084612b82be841f250c7368daf07a2316a101c48d003a10840c3831300d619442e384c5061506f615f81bd02fd054e242820e81ab03c4195801c80b3016406a82030c0617c451c848d0b0e054a06ac0f1003a061c2e3835a80b3080c02c8603003a12342c389af01aa10840c3806b0aea171c18540d586d617c4105911f08ca0352101c0590c0604f600e848d0b0e016c09e836a80b7123402d801c827b01940788fdb0a7e17d416c828f066e15bc0be81db042623f206ac95f11f9016e10589b111fa0b6419b405980b6))) (q (q (ReplayFast.packedGroup 6 0x355a097c12f1d1e04bc2488cf5049a104c0188a770a4a0daa248c12f1d1e12444c5812f00620e2c248915906563b1417a82df09210cae1c58be0825f12440d5812f00620cac2c885a50b3a177c2d04591899e074c2b185911571177e86984b705be33c22d2d113093e2de454d459d9d36390c3a18d0086572b9c03483650a7a167419545998b3212da2d0ce9903ba33fa2cec5770b330bd4800432b994234046b08413049a425c4108753065515064f780b0825f12440d5854100610126024812e8a832b9c20089630a8240022bbc2211041150616c84b8887b10f423c44b992ea390a200c067071614f40db88d313421002248c1ab032e24d21a7c1b700be237c44a8327010e0c0c1a780be860f0c9c1834197835600c424884b911d6065c47f45299abe12dc66a44b9918e12e225bc4131419124623e8197a07240020b4c38b0a7a065c0b4447d92c623fa20bc63f099e270a0d5c1ab1d3d0bb64398757022a23b20d5c2ed15ce149c0d54407893e21ca1e4c2d91d550bb604f81ab806206ac745419796ee065c2908735097a15320d5c7330f420f244638eaa80631e340188ad081f70854071876880831ccc3d085d51d960f244118ece806b101c75440318c5a00d4018804101f606ac3738a8483571744205880f1ba103ee2058dc91d1612b4407867d01f6354a020c031006a06ac020861508fa4002020ce9f1b9238cc294804119e506ae0188035092206ac6e685d51d82062c10a911105da297c4838039076611ac583861a85db062c8888355057e13b455583bf14a106ae018803515ce42d400882ed042a444420b86e3096e06aa20bc41707661b9c48387a485db00c401a90b50022062c8888355057e13b41d982ec89db062c16d8ff68923052c74f8b53169e372474590b5095a004408cc1191aa500d601a8e7f00623a4424884a592ea38e2248c0351d42124475d840b1ab21256011830a892300d474880350062356473f8ae71932124467b824d203a3b1a248cae7036e06ac208cecf05b30bd416f403585b239e401a80311a9e120420884a11d0d104625584a4872f24840ad42d985b2128401842d9806a102c01882d906d621344ba8e9885b300c401a840b05b210420d3c397034d0b6616c8491092a12ac4618d611a02008c8a642d990ce12ac01e82d9094b117c4cc87f48923124424ace991abe3b8c240881e8923102c25588c31d362364285895505bd10462ba8ea9222a3aac203c03d1d4504ce0db8132806b18b401a84071d1e0dac17982df0061101e0188411200200c4203841088fb0b7c21bc5d505e6434c71f88231c85101e5738407003e2d5c6408c6305e6104c252441195ce3a2c7198c930f1e2b9c2088c92826704ac099813f0086178c26c441185e61cac3ce87a71d4500d601a803108fa10420dcc2bd03a642040dc90dd0092231421b447d8022008c85a8d56886f06dc12e441188220e3c2508ec288234004203c4a10baa12541c7c7370fc212ac58b838f12f900d601a8e8a83730af443b9080835701a42fc854111a500d60188e9f216a354c0088b4f16a6052c08c8575006a074c84081b7037222c410641198e6e1ff4395879d0fda25f42318411080e11f41e481aa80631e343168031023210dc131c48904c6306221bc40b1d42372404f880e86d3102c2448c191822146442682f3183e1b6c81141198062046404f833788160c2e1ff81bb871a24ca08cc03108163a8408c836b0a323fbc01a81a11d160bcc39841198062046404f8cf3086e1ccc39b872700c21e843f58753066d04660db840b006a027c3f64035893e2ae42ba4031823200d401881bb1d760c2c60b41bb8376306457e8e39076a2b7c1ff872719ee10143a480671d2229dc12280c303f2032489d42638dce2fe20ddc94b0aee0ed41768671082d00c674f8e331b923a84018804180ce3a8425689a900221cdc56183690a3617bc7554035823200d474f8ebb182e00641da81030e4e127c255874900823b0a01ac1bb006a124401a826318222f7c60482f308261d0c252ca3307221e22131c3b500321c9c1ff81030e92104c24f84ab008233fa01acc1319e638cc745824d08261d0c1798a330f363f743a98034837706ec7508c191c720ed41c48067001e0044748803f87fe101c20884050e661edc395879d0efe1c9c3a4810316b62d7c03382f314ee1abc122824b03a6030c86f8ecd019206842528283007e1d1c0ad874104c506ee0dd838900ce003c00884ed0aef304451e8c0889db0e24033800f0022298c255849f076a0e24033800f00221c9c3a485d50082125474c4041857a010484044958e561e7476f83c910463b8a0ddc38900ce003c0088e330e661edc3688e8a8233046474f8ebb182e00641da8adf19ea06ec185cdcd061612520ddc1191d3e3aec0dd8c17076a13b20ddc1b7037513b61d287df2012117c185c4811aad06ee24f84ab15723b0a08cc1bb02320c2c7508491983233dc57e8576861700c44a580310922245c185449189da12445ef44ed876a1972185cbf90aee3372018cc1319e6372420980308233046429a890b15b20c2c24a44178cba1cac6e38dd90f3a0f221bac2f502410bb632e8a79020504661c48ea11d16304c6e484ad023217bc37184050c9a41e475482af0236354a08ccea11b9212b47458069073a3aac17a81211d52) (ReplayFast.packedGroup 6 0x3af40fc827b045e07fc0648c970076046e06d8c16823300344368a8505e641e43e685ef1b9a102c24483eb17f21f2c8108ff519ba091411786b113ce31f2086c6ab023605c4179810d16d62d9c514891d1d86046476a417181e20daa08dc0ef08b2375c48e8dcd007a1f3207dc031008203c422c803f0d5600347528b53169e39e44358e8b1aa638cc179810d1d52276c74f8ea30816173c26d8ea71926046407d809e8233102c179810d0ed629dc39b87ed10b60ffc499824b105213a4258850d087e17f4306410d855e12d40d640418062065c01880411d16061474840418062035401f800d023606140208119021a276c75d840b04c605c471c82f30dca33dc3588ec707d624cc81089a305cd05c62058185092a1ffa08cc041030a00346e7886d01da41e42f78170808306147668041055e12d408c87ff04ca38e208cc185004617547658a65023101060c28dcf10da03b402081719d7612941b44041830a200c01181850081046e018803f001a3a8408d89db1d3e102c0b8864908f605343b7417188163a8406a8dc910c61b6c269411b9d4200c406a803f0aea3aa40b882af023638cc132c2f3035b0e0443d860b11d905c60b8803101aa218c17982df013d05c6750803101aa00fc0068171035a41e42f780911d3d06b60068dc920f2074c75185ef048a414c74f41719d4200c406a803f0aea3aa40b882af023638cc1798a7715aa203a08dcd53023619347ec84050dc63a7a0b8c5751d4200c443181711d3e102c48441718aea00c4750803f0bde1a5a01fc031007e05c4316900101e206b4110c023013e358418482de835b03c481c8a3d1c8505c673c8eab1d1606ac0b8403f806200fc0cbcea5030a3b2201fc03115b600fa08cc3371d7500fe7508eab0062035401f8e8b032e3a7c08c81ab85b2027a0cbc40b2032286c0b4c6db1b91046601880d51d563a2c17a8ea1007e046428d8ac31b92021604281d282330f1401880d51d163a845a78b5310c612b408c414581b6001410a8a5f0289053652f887081ab39e40c28e7e807f03540c28ecf1d9a3a4417a81211b9e200c076814d004600fa0a6cebb0816155201fc1851d9a0bd4090886d1b9e12dc67b803f12ea306201fc3b5007d048625a812081ab3a847458eab0aea3aa417a81210df2063c431403180621e32041c38b096605a42004049899e0af48408049082d00c63168031010603540cb814d03561ce400f894b0df606b41a8870906d6127c85d894907d6326a0d5ce8b035a1c2424f848b0fba11a4751414d92da1ce206ac1970356020c205803107160994126829701aa371c74d82ab06d608840a68c91003e0cda06ac40b052e093406a82f5100e40841c6879b1fba41aa06ac40b052e0e2c6ec80d5066e252c0a68092852f09346e48e8b1d560bd4176426599e6340467882f515220cda0d5c0310106065c08681ab052e2a6c132836b06821bec1a8c1ad05e6101c38443418062020c39c81aa84cb0934355840b08b2052c7ed849f10e63fbc4cd8fd910560d041f48264852f1aac20584591d1633cc12681ad0e12127c4398fef13363f64415834105e6154c132c7dd07e61b720d6c50b0a7e2b84179836a8357020c0cb8031081606b40d585630a160f343f18fdd07460e4419b41ab866e008c37d81ab1ac106b67458eab19e60bd40d6856b15c108864a5833683570bd42944197810600c40cb81ab07164564293873883570e2c8ac840b0356149c18541ab87923a2a0cbc38b025e1ce41c5812f066e05c674590391d5504be0088fe309a1045e3eb834f005904561c588df112a0c9c86d8302810706ac0418934811f08bc75e4083822e06ac018808f16ae007c04188eb06ca2dd44f98c910f2a31f2041cb57025e252c4b68413049a020c06a90d310e61d5c372811511da38c206ace430f2a3a6a041cdd91b8e36e406a844110e61e94041849f086104be008838b052d023e08b81ab0062023c0cb812f02e21674889849f16f233c4672822114ed05c68698576825f01a429e836502e20994209824d06a204bc504849f10e60e9c17487dd02fe12a454e43519d360ab45bc8add1dc5099603483650a7a3404097863f098e282423b8351217615bc132909f1126168a0b8c06906ca14f46ec8dc719ba04bc17a8407141104be09785a10b3212d41ba8cf0825f375c2cc8cdc811f00c44b18067022e06ac1c5808f025e26a48ac81711d3638c46488d5121a6060c4108747048a068405f804503f105c6097817121a60b7a18ec4b506e905c64b184b8825f258c0978c111b8e3a6c71883b508ba040c1ff8245093e12d42028e9921be2824358852f038d04be0338963025e17442608e3a825f37646108e43076a29dc179872b07fe040c122877f080a127c25a80c71dc606841e88a08811f045c0d580310716023c8ac900108fa14f41ce812f063a282426384bb02e10c7618e863b152d04be1ce8669025e0c7629e847708f213dc270859308b50ab639987b71f720abc25a82e913de2792047c031022e023a0b8c76f0a7a019c0b8869f0a9a07641ee844d089d04be2e3863b025d023e4d4808f0a7a00b4433863f1412131c23b84f7063a1cd42a681710edd023e1ce808e825f0ab420288b70f49023e334853d00ce00b43b7863b02e240c424784790a9a158404783dc822f06ac0978023022e)) (q (ReplayFast.packedGroup 6 0x3463b78d8d1c0a311c0a6813708f620c406840df81be010c1c4915900b20c742ec8f331ee2361c7bd8c411bfe0d7c7bc434f876a07a218ec05904a717642e9862d16762cd4702831d1f2d037e021838922b226a40db834f054e14dc06f833e83eb30f433f8f3e81bf0e241a785370c06037c12981d903ea12343b741f5a29211ca06fc53707aa1f1c473825103ea037c3d485e70bca14141ec40e196260162021c0e10086180c888818b04ae011415f82c78ede04fe10a8907077e1da2099c5d30c5a17643c98cbe808b062c10a911109da0b6c1df89ec8087180c03389a9036e0d4402280e1037204cc15c82c706f214ac0339111042a04fc47383df1596010c3028a270bd104fe2a68787078204fa070c02d1351011603381b706a226a41ea854b0f8e239c1288acb06f6038402287a90bcd0dee18482970b7a12121bac92d15c50da614d8664818712b481d408b8186022c0fc435182fe0c9e0bb832705d7420c18142cb82fe121c0bb42c78606199a063c067018e030455383dc822301042a185af0221067e0db806511be067c0bb42a78b5a16dc26c810e846700548b041d1895e27944d98dbe82af37346eb8dc50b52374202cc60300b105260c181568097141c0258148832f0ec40e684de819f146c165405980b60162066c0ef084d016615589af00b102be02a82e303ad0166383805906a218b404f81d1054e0934207873301ae208439387a1104e0bac3a98979015e033c066840f206a184411982c70c5d0166155809f06a201640698823032e1db41ba836918122fa46078bdf0a9e30721bacd591cfe38e467b854f1d950da61b487330f421dec5198743086e38ca1b4cd4f1c5e19ac742419780d21b8c2028359005a065c4f18e7886b301ac164c37b05920ee43464197805a065c4f1824d19e50d46383862d055601642518163016a0dac1a380d2816b1c1c1558059054e18b404f816302960d442d9802f1aa604dc51d89831d521d8c05a876d0cf23a9a1a8c85f0946058c06983511476260c3b1835906cf1dbc05aca5f029a13cc05a435986963b521a8c3510b862db21a8c16306963a8c6e88ed5090206dc2a583f90de20444154849f0baa0d9c22f8ed3050e1fd454786e8869700f44334309836e0af455c854b098509fe75b803d1d61041e2e78eb080b300fc02c801d16d1016e00e82aa80b30aac4d7810700b23a446a88e9b103a38c428d87370ffa4574745405980b2041c02d8d59183233dc71c80150e8639fa080c2f70a361cdc399872f0ffa1edc3c0810110f9016e02c810700b609fc28d809f06121cdc3fe915d0ae639e2184cd4f0e86335213fce2f19ca30246a390d3049a3f7a02dc4cd1c8634043a18e8880b30aac083824900b23a446a8881d1c62016c7478db11d15016e74883091c61016615581630492041c13f82ab06d641a40f582a500b6016430a8e9e80b30d1c02c8e7884ff2b44155809f0492041c13f830995020c4a165d00d2092210a02dc36b05ee014c02d8a930df23b0c1a38e86820304040ac408f9cfa023c64b41018202111a153c90b1825065e01689e319e6065c60941918b1a150a083c03f0596064404f8106851f353c00a8c0e832326bc6aa8e8d1d723abc73d881f09023a72083c3090596041c0c88163145e3a246808eab1842103c1268733005e1cdc39380d70f421fac3a985471941041e18482cb020e06467488a2f1d35041e032830905960f140a58163051e353c7448c0f1cf2035428b89e30902457401685d10fee1fcc03688530ec2045c6e28137020e19e40c88e850d6a39ac37b81b51d0d0a3e0b183c5054e0d6440f847b0eda05341478ea8854f3aac6b08c21005e120408b8dd914762aec77182870522223c4fb8ee0822f01941c381b7022e255c1fc850b0aa2150c2b486f1022205d415482a686870d0c0de43418ad2150a184c03f1d1a39ec01f90391d710b2e01f82cb013e26bc5bd42e79d5a355c4d78015182d0b2e1658707049218b42b985d103ba33e2165c065007e0b2c7568e7d1d763a3c6ab8ec51d3e26bc17a802f0902305c1738dcd0b3e04dc76189310d621c3c184845f093e170415489d913a63b02184cd571d1e00fc75687f30ec219e40da8ec085cf3b147478e7d05ea26bc1c38e9f0b86045c761850b108640cc8ae42cb84920aac4d782e6809b10841d8849f075a011c02682cb03f6068415486c911a10b9e21083b1075a1c1c17382ed0c5a217c17a84210762127c1d68b6d09f20c2429a848108be167c3fe87b90baa17441418ed318de3b52184c42107620eb427c849f18260d2c754893100d60f62176c38900ca06dc08b89ad0a561dc2173c02d135203544e08e8b1d46304c2538c92855700fc5b4429787761f1a09fc13f00b9094e1fb825284cb0e2c07784b284874534121885a84c712d41a541bb881a06ea0b3c3b502cd05c65698170837706ec0d7424b8b5e164c2cd810e835b0abc2dd409b8816026a0cbc0d7192505c680a89b30e2d046620588b6821b102c50840fb8a360bdc7fc40418b16150c2db84d8807f00c401f804101f61e3408c810d0df6247439b8e8f0fd6102c8798e928233281c48e8e7d0e6e1fac83283eb1d01043607780f108b2043408c817105e61b9448e81970a4e027c0a2871c832f0bcc372876b14ee1c9c1228749066e00246ab8cf50d62) (q (ReplayFast.packedGroup 6 0x3cac6b9840b11ea3c0208cc0430082013c1b580c3023204ac89182a9027a30bc6b980170e661edc4d38ef0827b04ac89184ab10221ff43dc82a9027a050619d873e827b35d44d38ef2825704746178f2b002e043208ec519095621342058a8282333c4c78a888b170a10a2061c04f008200fc7178e871d12448c25582a9067639da027c0430082030c0274111804205aa06ec5190552180c255884d093620445398995080a10243fa87f706de1e7433b86750bae1bdc38a834909ea0b4c314869d05ae20fc425830d215e1f44380825f0b7d03165618b9e818707ac062825b06d6444489182a901862f6c40e81a51b0608ec2408f3e81872e1424b80c2818b0a9406280dd06d614645ed81111eda360c17c83811122456465a4111909a102c5e140dd911625d45638f511e9e112c7a940c5818a0dac06e881d034a04347b240dd813e28c2062c88b170a28c4061cac7031a3d42027c041008600fc834825b22460aa402740919d8a355c6e682f9062a305c81689e7192d013e1b5804f2222024402f809f1066063474c409189a206341f8404f9d1e3b1476184ab0675010606280dd09e2030c3da80410086013c06e8a070279013e8b4804e808303740618a07018a010c3da804101223c2c78e8f191e3e3bac08c8de281230474256812b0122145c80c817102220abc7954041833a142c02087f9055213c4088c141022235bc6ba88c31ae504460888171134e1edc3fd911d22ba12ac78041719dde230c77841119e623bcc0888f0282833c4c6b48ee91dee044625586908187037406280430222096c89182a9028245a40618d6b1dd630a46f1828d10fe175c23d814d1e35030e0328633095a05c40cf8d631aea145c061900703420ba4571817f02ea10b41a0419f895a067c28b911d062a1ff461187b9134d067e256893b186105c66b48c271dd2169c14684e282830504088c0dd018a13c40218111009e027c06e813d818a18cc5c589bf01230244796411181ba01940218111027a3c7478c8d6b1e3e3bac61482631bc504f608e84ad025604f428b9019185a35bc7958eef055e0c5209ecf2d1e623bcc205817082573c3c7898f151ad206b4774411d9bc237ac6f688c31bcd0376095825b222204ac0628043013e067c8b480dd22460aa42e98fc514563d5206ec90103fe448c154825b0abe019409e811d032212b44f281a115c602fc20280dd071a216a0c8c1d1207228fa08ec06504ce261c08e413da2460aa4480825b00ca04f40c881d1207231fc1e38df483a335142a28dfc832337c45158190833f0504095413d895a27940d0813d15c5050612d855f2246019402181110ab209241ba412b818a010c095814111de2bd45a490391eae102c81c893307fe3cdc1f683b3196208544a841418256031404f8af50e661edc2ec8140833b06dc032832711bd05066c58f37051a0502027c6b100ca06dc18482bd210206e455c820d009e1354060842f0cb211142a184e5033d05962568ac30e4e1cdc28b8fdd0ffa3f6489e8f9d090236d2088c1b700ca010c153811111be067c0bb819505d504ae0958a5f008603140b29111042a062c2508245055206741ce852703a20cfc28b8ac3147d074681c81d0873b1e4c5dd419d81b6009c32a41658256010c062809f061205940ce839d067d067681c85d9041202447ce41658612099c55485db05ea2e7c14682830f6e1fec89e847b029a2e3208ec2a9023a37c46bd8c351e6a12b41da8164823b0aa446887b121562e7c256811d033a06841c6c50b059507462e981d0867f3d9c0488dfc83a324dc1468db28323316470e8da7026e12b449c412b8086064412b8245018a0194095838d042a062c15482bf06ee0b8c1818055067e149c0e890b30a2e176a02ac0db004e01520e8c5d91f460744706438d813e0e3481c85db073b145c42d8ac3081637da1c6c5d9071a3e8c7a082af1c190e566c48e011f0a0d7c621438d8bb23e8c6278d95206e3832095c191048a261c03281b712ae04ac0c582a90596142c19fc5d9067e42cc79a8f3f11863cea19fcf871f462f5c7ce412b836e0e3419f8719025506464c381fd0abe44441c6837505e219640c881bc871b01940db82a702220b2a062c03f04b603147678e7f22220d0e04f8275a0723a42062c03f008603147448e7d0a2e353c89182a904b6444460783151b8a45a413a4315895a100a13ace87087210143e38374818b00fc02180c484930bc421683570685031612d9111018a45a404f82491d1e3a6c4df8dc6849340e412440c584b6444413a8e991d1e3a6c40e84ab018909d612d911122460aa443384ab0492234418f87b1182e3a7c7ee807e808726a404583511352022c0218b4b007d010e13a80431352022c01f85d30bb23e5c2ec85d30b02363479c876f051a053423d8314870308a428a437b851a111a13ac9a9011609d41a8cb130555094e01f825317950386888818b04ae038213ac0431352022c01f8b4b04ea26a40458bcb007d09d64d4808b007e0d44433418f9c963d0413a818e86a317642e98e571f2e03ec59d431d896a295c0f4422d845a179a0dcc1b90611010e02189a901160c744d4808b007e010c5e5408b80ce109412d808b07290c763888eb281c3011415f40438086038206fc47b0299010e1c4804322b2037c184860300b2174c2ec8b4b00ce) (ReplayFast.packedGroup 6 0xc0c19183290cca1dba04dc0591d4902160688041030a049404d8f33030a3bd47b78f7b0a2e22646c3828d12260a0c1d782250f6e32e47f9808510ca0f2a04dc041030a026c77b8ee51e0602bc18281171ac902be0c280ed1aca37742569019223a3bf43fe91230f720aa44d3409b80820614086814b03d6026c12d912312022f6c79a814b030a03cc4fc9085023e049c06e8f3e813706145ed8f351e763d04057840b0256026a086c041030a0434891836b01da04c479a8f411106272c6bb413185522dfc0989039063e12b4542413192d63652086c041030a043479a8f3b1e824064441410d80820614086813105ea045c6c78d4b20322122098c1851cbe03b46ca820900420592086c18511163e1c7c080ed05ea362470085d7051a12b40908f8305063e143db87fb021a117a092c0d1008206140048e9f1d16035474e8eab007e448c1548833063e12b42d9411780421e2a07dc0211b1903463168117008204940688b3b030a29fc08881850ba6395c7c880fb02623e5423d85d7009a3e4a068cb3b030a29fc17a85d301da052c088818500122efc2b681210bae3e547c9813f01a104c65219090824b045c020811d830a02a208cc2f50261045e02082ab0223096c8918139084a17b486f816f221a0492086c47b0099022e04589a881bf00fc75740c59d56030e81c8e78815f3d046f790191e69026e7a08f3f11863cd2048c25b00a702440db8052812b262450e409183fa15641ab80528113083405740859dea3dec1498c4080e301341eb89d280a7019457180bf10a207e2026c6b1130e297c55781d6808704dc862404180860104215804d14da3b22026c0591696010e0388041008626bc026836b00a602146bd881d158e28b2042c0851ad22fac28c801714590216848834712ee2fc2029c36b00a62b1c2ed80211459014e1b585d9051a014c77b83831e05014e08c836a809b010402189af013e01340298d7b145e3612029c04d0082010c4d7809f00a635a45178d7480a7013402089af00e20214149898c809b010402189af013e014c0268ee9145e3bca026c053008226bc032896f085601340dc8acd0d6224c438780710bb20a346ee8c25026e06d415183450e422512029c04100ca25bc215804d03721ac4498870f008626bc03880530bb6022428b850281133d0461f8dfd02a606d47b54053808210ac021806512de01340dc86b112621c3c4d780710bb20a34029808905ea145c805847b090605341498c4a811317640da80e880a70a344d78c431c023e1c17a82830f6e1d940848483036a3e0a026c04d00e22c940208043009a01c41078aa8809b010402189af013e01c4215804d0af626bc2ed85d90a2e3cfc79d8dbf079e37ba026c0410856010c4d780710bb2083c7c28c431f0e3e041af81171c01010e02089a900ce108418983ad09f2010c152871b009a014c49886b10622080c32281c70d862b2c86f83dd010e022409d856714be053420f8966809b01040218071085618b4189849f0bb201340c78f3e809b127c2ec85d31cae011c7cb4043808201c4021804d0c5902162e98db2809b0c4c26b89a9126209bc59d8421075a0c4c27c85d90ba63814026802d076e0f62038c04100b210ac3c6404790f20cec3fb82a90f3a29ec0fe4043862610841d684f900ce26a40df903d008e010c0cb855909ba021c05b853702ed010e21083ad05da0c4a020c04114a60104021807116de010c0208071010a367c6bc82f505260b7c5f74085812207f412280850c460a3417a8905100d024615480910bb2008481c8f32812300842a28f4a80e33ae40388e7a810b17647bd407185563ab428b912305523a34027c2f511a21edc3d98ff307961804758404180820dac042804f1cfe35ac78f84711dd5013e02180850082013c1b581eb018601c489191690552024417c88ef0a3a026c6be829311e62fcc114809518ed026e28e82f9054a026c1c08cb11be6025456690b7186d02466d68f5b051a27c43db8aac80e302440628da11b5635f418c8070818b0084477851d013617247ab409b804240e2048cdad02323d6a042c0410086013c1b580850122026c8919169055218cc25681411e2a04446ba409b818a037c0868d6f1ac6026c31b83aa821b008439987b706f63bbc20588f51dc9037e28d8d691dd20bdc14689fd2016037c78840c59e2a3cb46ba840b11ea3c0a048c03f1d1239dc891916905520cf46e24085809e0104021836b054a0244042912322d20aa408680c517b6047469b8b3702d50476010816b0321031628d80c51af61a1c69e40c58a360084062410d821a2f6c6c281111bf904367a9896b1b4d02160218041009e0a94048836b021a04745ed80851b02102c80c90ad0db634da042c021010904ae18081d2810b05ac17c8a11081602146fb411d823a35ec84885d70ff6369406f887c823b04642ed410d823a2f6c6c28bdb004204347b3411d9ea6369c08cc9f1212102461b586b103d600fc834825b224645a4154811905f20244448811d0022003c02f87c2823b05ac81c8dc682333a6c7628dd9095a23ea027c04f0a62013c5a580c2812b456402f80db004e224404a9083060d030e021804103d600fc8348d591d9e448c15483431c723b3c17c82a51d22224446891590f6e229c64c404f8082010c02780c306d604643da8b8b023a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc0058963135200442e98fcf1f8e3f3479182f5024238940418a311cdd011601f8eb4801f0114007882317910116007882300160074756804194b600fa007c00f008200cc5e44041801e034c019c1110115003e00785d9001e2f24316800b006644440c5804504ae0aa415f80ef15ce02a42e98b3b0c9632fa019c00b003a00cc0778253162500ce005838b025e174c59d8f9710023632007c05b0017002c215800f169602ba007c00b006626140208071011a003c0c280279c0a06144d78c47002e00043b083671b19003e03885d900160e1c02084a3006626bc097808d0d623bec7bf8f39068e261c52f836b145a075c03281db0a16003c013817c811b174c038c00b0856023403840b7830a026a046c5d1001610ac04d4033801600cc046820f1675023601980410016128c5e44033801610ac019807180b23b42019c62d0082002c251834b01a5003602c8e948017002c0198071001a010457b8b28801b010400682d1022239fc06f8eba80e302dc019c00b0066010457b876e806700cc31682ab1626023400582ab030a174c5e48bcb17b6102c2b680fb101d002e005853100e2002c5a5407181b20104005808d01c601c43b740e39d76010406fcecd01ca3b1a06cc00b016d03465588ab50ee9024620588188017002c0468041012213ec520877900e22cec74985a91d3101c631c85eb1202448c12d86b122d20c8438282d700e21bac365409d8ba23cca048c00b00672cec01f8e8c8017002c046809d00820dac019809101a22dbc068851905e6424447d87831fe6127c0ad81a1157203647b981931c21036647b88890b11034673d8eb111f6127c5b28e9d15720fac0d087848067024405f86530a320284179909101a228943c18ff30ff6064c0ac815b08862224408846122ba15742c183e71756139c0e7836100650276005808d0082019406f825b224624042f5855f01b218f4358916906421c1413c82d703b60b4431882390b6a1b3400383fb00e20cd4199832f013a1d6c118888c818f031c6b340df80160d4206ec0591d6503660488b13017d03467b9803d1ef1031e6cc803d1b3902fe13f8e7a81232e24756405585fa076c50e8510805b261c03281b712ae25940ed81d702ea009e0ca802c8017002c0468041004e096c48085eb00aa45a419087050c560b442ee842d05621eec27b804d0edd015602a836b17b618b202acbc90102096c2af80652246240405f82770596142c57184050bb2405402a91110121015606f8bc10c59009e316808d0016010401380d9058e015403286b1130e297c0ed81d70c4206540be850b0ba617646238e05002e2b0a02ac0550ba617642688bcb0816203c1848e0480ab175c2e98fbd18aa053400b830908f60c3c70d4027811a002c02080c71316444412b82150316261c03280d101b6009c07180550112139417182fd07f614b40de40d197920b7c17480f30a160342063c00b018e03665ed836a818f261c046800b0082019406e824504ae031c15481fb0426076c0eb8133032a03640be40c78082023400580dd048a03a447682e9166a019407284ab018e142c46f809f055a35043488bc081e701940be835b033503a60468bc9001503764c381fd0abe076c0de80d98a162f24068cb35018f12ac46c840b1795020612d8080801718b401f825b008217ac4808987018e03642e5800b0d6245a419087050bba1a242ca87bb09ee0bfc3b7400b8082023401f825b2222180c005894b12ba3a7c4a18ea2801700fc89182a901a20104046803f018e036400585cb01ba261c891825b0abe076c0de850b01be2b0c0ab40df84b6157c842825481bb096c888898722460aa42af890109a20374358916906421c1413485dd0d121cdc13d849f0ffa076c55e846281bb444402980d081b3096c8889123055204bc007806501a31cbc1b58ffd1fd1031e12d9111130e448c154800705a20344063825b0abe076c0408a8a81a3014c063c36b05e60362046c047008102060db892c808f208c3b740418082011c0408b4b1d2200bc7504081808e2d2c02080c702220204046836a818f011c05bcb4b01bd02be02c8ec8810b0bdc0428284811b011c0208ecf01be3a4473f8ebb22460aa4468808592561edc0d08ff302262a82040c0410296011c6ac8ecf01be3a4473f825b2246044417a82a9105a0a1413a87b7002a006c4798ff3183232641128fe701fe2382023c0850082020402381851efa26bc04680af1dee072451640af935e0dac0578f35016b207451640afa1220d1c4bb8c42811b061474f8e8b01aa243c7554047808202040428313093e0614046811d167618b4023857c811b061474580d51d56011c7194081810a10ac0208185029603b404089af013e023405780b5016e02e65178f34816f0614076842b029602bc05a862d135e061417a890f1b123804621828d05061edc3b2810908f6120c0a68f82816b26bc7a08d951c1a313c1468abb14be11ec43880e8815f26bc04f8185015e02d479f8883044e3cd205ac09f041e0e5407c40af9f0e083c7a0408d816a3a92040c041010a023405c893108420eb418984f9001240f4035898714be0c441ec81d70a5608f4063819907ba05b40408571029a107a046c041010a10841d6831309f2002481e81870b8e03b42ac81bf09ba02dc22a85ad0a6e181c1ee808d02f2) (ReplayFast.packedGroup 6 0xee31680090076176402882f5005e01d402682a903fa091411187a10f3e25dc7fe889d17ed014603a8f9c809b0bd414288f30f6e08ac4bb8c5a8077176413782f514661e7c7fe879b0f821e84017806b049a01d4141828512ee3ffc144828b055207f40fd90dd130222c41098bcd0672420c1ae803b18961a7c31b821a8077313437c85d30c1e06a445f403185ee146c43c8397050900be00e826d06c608540c583bd17ce267c091805d0bce2b9c073400980121c1c0048b3a804b3cec79c822b12f10026004802516d100b631c89cc804f17447d2402580122c4a00bc3ed1ee500263168387002e00244d7802502c6009c67a8bdf068e3394076805919aa337467d8a3b05a233fa013c01d005e2a92012c62d002e00244d7801d005e0e1c01281631d3e02dc609834705a216cc7548a3b1aa5009600489af003a00bc0b1876f15ee009410786990ba6009a012cc431f023dfc4bb824d1671002641c877b003a01d4017809b0bde00241c2841500ea0b2400e8839005e01d42eb802d1f31005e3e480170ede18e402c909d0f19005e3168031135e005c0128387142a2f2a012c3870bae17647cc8f8305a2083a00bc24d0076017c00b89770e8627843d0836b05d2253403080250d1d00ee2e985d906e632fa018c03100ea208c02c8a68806301d42f785d70062018c1ac83848063208c03a8bb7005b0dcc58240258e5612a48b0840f0a161502010c02116761c1c010c00f001600b45d0803f00620084012804d140e1cdc3f087eb12320004077840b1fb20ffc42d849f0766142c052847b11b6174401d881900ae3292026c0ef0c650096010800b001e00b45d088c700990086005800f005a2e8401880f106d60014004803f0d620bcc0288a31004a0084293809f1b1e363437980db081608ac04484e507ca3fd2028c00b118e03c41b58b91146100c6005800f005a2e8401f803100a2002c5d08a070e72204a028c00f001600b44638031174201365c5803e806300b4007800b00620dac1798ba1007e0e2c2338a31004a008400b8b3c80833f641d28c2d076a3bf201dc7610ba23594612828d021100c6005800f005a2e8401f800b118e2e840b0801117921ce45e5402d8c5a003c005803101de00b401d82f5168a119c5c1800b01de174c0a28040806300c412d911100a218b4005838b00990146016803122460aa42e9896b1b6500c601d800b071600c48ac802d0a4e18b42e9811914c100c60168bcb001e00c4205800b071604bc2ad404d825e40e2018c0310c5a00b4007803b05ea174c020c5d90ede311c026847b1b1a0a343b9889c807709bc0164031805a003c0058031008200ec6f04041935201243194031801600c401d8e1d0526300201dc58f082e0582018c00b135201240088450805b003c358800b007e096c480916903fe00b4020800901e20dac13d89a5019200ec7448ed71ac200c44f38b9d194100c67448051099a00c201dd12305520212018d0390e4e00c46108749007501466e28dd9122e1aea020c03f04b64444005838b025e031401ec5d11dae40e474040319ac240e46a7402d807e448c15491690066096c358800b08b23b1473e82f5050a1ec43db87b30e921e74016800901e220b46ab827b0d5e246c08d808e805b00fc01991691b9a24040ff800b07163a7c0168c1722b20144399402d876a21846ab400f801600740298a5b00620374311800b003a014c52d803101ba003c0168021018d00b60058053005a296c018800f01de002c00e80dd018e287c30e8b0e8063014c016800b14b600c407780e08063002c029802d14b6003c0778459006220743938fdd007a30f461d8a6717f500f601e8f650d060d3c79d403d881612247ec81f5096a221a018c00b00a600b452d80f106d600fc2e985d90c5a0a74623402d801e002c00e802d00623b9c7a48b9300a500c60168a41001e00b40298031007a1c32018c00b005a014c1668040805b003c029802d0062002c033c01d162500c6005801d017d00b6005805314b6014c016800b00620dac888818b048a0aa42fb862c80630e2c8ac801d1fb617d429f806502c20cac07984f709c2158417e85ad21ad00b60298067005a0dac01885d300be0a747904067801e002c029803100be102c00b87be80bf176458c402d801600747ed85f502c200b427b806509c215842cb85930182021c0e6405380be014c59d405f8e0e014e316800b00a603c41b58bdb00bd014e316806722460aa402f805306d60bcc47981e103c624da029c0530edd019e00783c5001617c41c5894680bf003c005801d00be03c4077805906d6019c12d91230ab20aa41ab8aa1080a269414287b71fe620dc7718eb910f63762033c03f1d65017e3b7800f00a60f14005836b134a0e2c31d85cd0be2448c15482850f6e096c1bf4053801e0f14005838b0c7617342f8825b0abe4444891898700ca0584029808115160b2c360834d05e2075c005838b22b2017c31d81b7022a06540228ba5064619b2022c1b702e9003e00780450bae4142022c033001600742eb803f020d003e0078045175a3b02022c00b003a019c019807101de011432085ef0a760acc1f1916508461ca42db8352808b002c03880ef01e2007401980450faa00742e98fcf1f8e3eb47e6856502423892038c00b003a00cc0228b0d001600cc00e80450faa)) (q (ReplayFast.packedGroup 6 0x1ba041c28703d901a61f68fbf08de0e6a031c7d9073501562e88ca880a73e842e78f9680a31cbc39582f51ffa1e7443440498baa0e4a023c23503dd00f601e8f76808b00f42d58f76807b17542e78f728077004c464403781da011201ac0ef009100c6076808280430084004400f801e0022005c00b001100be6e7801d1b9500b64a580fc804b091480e400d803a29fa004c025001240040128e8b001300940048a9b004a33cc004c00d004a00b40178031001200d44a5803705b200dc0068009004a00b4018802f006a252c04990bb044100de0068009004a00b4018802f13d200d60088eab1d3e39e420682f508320dac39e82df09a10036012802d005e00c4004800d06d600d401b90391cfa1cdc3f5889f1d0100de006836b018600d67558ec5081a131485d81891941003639b80530fd61034185800c805f00c41c5803501e201a445a8009004a00fc2f68031006a00b401b80c500d203c429e802f207209ca01bc009004a00fc2f68031006a01a4078853d005e00b482d4035804a00b401a803712e638ca01bc9a5013e00dc16f89e8806f0b7c73c40358012009401f8031006a18fc03840358012009401f802d018a17b401884651c3e0094016803100121ccc4d287b7050a0aa40fe81fb031607fc01a80ef0d8a04d40b38c212072303a01ac9a5006a376407b8ee2806b40e474380371b890036755800d1d3d00c60168025006a00c44a5803b1d9e0b6473f403b804a00b401d80350062008c4a58009031644441548245007a12840238d61092642cc2568dc4808f3b148598e7c807b008c6ab840d034e3a1c50d8ee2807700d4018894b004a00b40288411004a00d4018894b00a2007c008802d030a42d404b86d705bd00c601a8025005a002401881bb00a500c60048025006a00b40188ecf207239fa018c03f0bda0e2401887130c5a175481c8ee080631b9c0c2803f0bda00c4034862d0e6e2bac1fe4031807e180c02380630e661cdc39787a10f6e215c3fe8781006240e401d8e4280633a2401e80311c5d011e01f85ed0e6e1ccc39787fd15d61edc3c08dd71dc600c47204035804a00b40628eab035639e2016c009004a00fc52d8025005a3a845a6802d001200940238ebb1d421cdc3f5889f1d8d00b60048025008e00fc2f58035030a021c4a58023003e062c888898904b20224045863d0e0a00b42508a1d00aa1b543668539066a072c0ba80610d7d022e0048025008e00d404380231aae069c514408983160aa4004802506d6064c04484a10c2a371420688168113355c2068519102e405c7434087806a00240128047007e021c1b5808903760e3c7614087806a00240128047007e064c39b87fd010e18f4382808b0d3e274c345849f057a20446e6408b83761d9a043c7370fc21ccc3db808703160aa414282f3011639f2043c7370fc206ec043408b8e8a3a1a043cec300fe305a01ac009004a011c01f8e9f010e0dac01a80898ede00b6382863d0bd61a7c01680950d1500d60238e9f006a39e2043c40d0a32405c7548e7909a603d40b4405181aa2b9c2f0403d9d1239fc7178dc505ee235a01dc2f30ed60a0c1428317011632843d38ed6804b2a8c5c78b3b004a002401d803d0bb2014203cc40d103101462e98f7f035e1dbc1d9863b22e6021201ec0250bb2174c77d838b007a3e442f685d7119e3e4a01ec1dd008e09ba012cb3b001200ec01e8bc9169618b420682df2072009442d87ed05d209bc5e5850b095616d4433403d80760f14316805105b209ba01dc64f16762e3c3b7803d001200ec03c863b01e20216206824280f31dbc01d863b007a00245918bc901e201a41b2853d00e211e424f826f0e9e2f2a02bc69f0c76197c55786ee807700f4004862d010a021c2ec85d3081a052c000893310b600ec0d7914d0e96142c2a982e905ea13a421f85790a3e203440487ef01a20fd411480cb015a01e40d08056810f103442d851704de1cdc3f08745081a216c285802500760ba45e585b516690216316803b05ea09bc028c047179100f659d80510cc200f2028c03d03ca26aa01ec051007a264a028c00900a20dac04280871462176439b87eb011a02240068f02811b0e2c77b808d142a204a046c4590e6e1fac5bc910f0e7230946b2849f0a16211c1468a710149021e004805106d628c4043408b8a3642e443c8ae90d7a091c0ea408786d6176404340899e2a07146b440878e6e1fac5c5840d18da3be2042c36b0e6642445da4081876a309a038c389219901762f6846480b3104c33f4051807a13bc47c85d90bae396c14988231cbd00f639990910c59009639387530e6e20a43f08413049a2784219880f0c2606cc058400d881a20da004c02516d2009400e803d1d22002474d800d1d1e145c4d780b4801b009401e8075001900f64d78025007a01640b180510a2e01743d087b707a60a3c516405185ce014202fc94b2071016601e802500b2027c81c8b58807b009400484cd007a3aaa02ec5171fe61fec57c83cc80af06040bc40539d8a014639987b71cfa0bd455988d0809b0684055403b8e66407c3db9086805f18ec21e9030804b2c4c01d8b270076002401285d9135e207400e8f4101723cda012c04d007617640178c3300ea25dc3d08024809b1cfc01dcb8f02c618b4004826f052618b4004803b04de26bc2ec890f1885) (q (ReplayFast.packedGroup 6 0xbe00e86528037019c00e801b05ea02a416f850f1829006e00e809a8033006c04c802f01262ebc01f809312962ee400c87370fc2017402c81dd118e301a02ec0930ba2175401f894b00322ee481c8c03076a040c24f80f31c5a017471540938126231c7064093803200840548bb8805f2ee401780ff07b600640548020805f03dc00880ff2072383200cc01d0036383c04b8e15003201747094019807e00745ff8dff0032006c7078ddf005e03fc0638aed012500be017801d1bbe02a470c4097803a025a049c7431b7900fe00d803f012602ac00682e4815701744544093853e1cec6e9403f853e00fc017c459005d021614f8020807f0a7c301801d007e1764042401b81560f1400d80931bce00344ff40938036024c05583c50ba240e4711800d14b6280200dc09301560cdc00d4093812602ac14f894a8157377400d8093053e02a47068a5b1c0e285c08440a9841622ec81c40938126006c1e285d50bb200fc0068dd48127006c1e28b3f007e00343cc402f805e007450f40738b1e0994032403b801a18ec1c58a1508ca02e4161802d04162afc88f80110402091430b82a9044a0ccc8aa8369076611ec01d809300e61ccc3d0821f2025024e5a1821f0f42070c1cd85d1179d01ce8598057977a00042e887d319520fb41cd403ba23e0aa455f82450716285401d8f351dee42cc7c3403b8716285400680b904160804112802d1202447c1548abf048a0a7c01d8f391df642cc7cb403b80e6015c6278d21198e00ec781407398663434772803b1959015e8598ca5184a01cc682402da10a011a006c02d00ae0032046c94b011a361a006c01d00422da42ec8021001902160108dfe80af296c31d801d009e015c07d80ed0a66189435284e080af07dc105829f003a123c04991330cb6447c0f881ed057e00ac1b6823e809f082c2bf805709fe241a016c02d009e096c55f402d809e18ec00e811b010a00b44458d231c1e3c140628a5b03460be414f82a518a204440928d96805b021431d811b009e007452d829f097e008c00d802d1e12391c4ce83a0805b0a7c00e801b097e0a940168e4d146e26e2016c63b02220074054802c8037007400d40a9803a068c4748137015100b669d8d87005a367a042c04f0156049c31d829f133a021401141278c76046c0278d071116378452d81a3053e0a9478a8c2702223ba46b482f7024b04dc47440ab809e0494011812711160bcc14f80ab1371049e31d8a5b053e049c51b8084825717fc4104127881a18ec1798085137625a450b4125824a244472741258c76046c027812514b60a7c1528c350222008c6f88f531af604dc0d19062824b013c52d829f138a008c442851d0361013e004836b003a448c010800f05522e8402785d91e663dcc47b8ef4809f00747468ead1cf6013c75c41238b6e16e431a83c322a904868858f5f0bc9047e15a82b903ad035e06b80cc823b114c31a411ba1fa13ac07340d581ae082c1168f5f01aa2e6208cc5bd0d51035e06b91331ebe442a08bc40b10b61fb424f850b01cd0016002815c80ef001403b4115800a092a089c0050d7101a60028068810b00140424111800a13f202bc00500ad043e0028ba4821b00142e2410b800a04b2084c0050e71041e00287be820b001408740eb800a03aa07fc00512c503f6002810481f7001481840f9800a232a07bc005135103d6002849881e7001488940f1800a1c22077c00502bd03b6002847481d3001423b40e7800a11e2071c00502e90386002817c81af081c06b40c98892179205fc8e7052e11541d640658192002201bc065006d02e605f80b881bf1d441e5400581c6001406f80e701c2007400280e905863a32074c0f1003a03a454f82ab001238d452d803322463ae475682a9009f147402740e9803a00141618e7a81cf17645a5801d03be008453f40e388b2037a070c2c30041037e54f800a81bb042c39740db840a0a8206cc20b22aa27542f240a5853e082c8aa89d10bc9005600a80a481af44cc2f2407785d205f40bf8181034201dc13e8042810f093404340d58b7a1aa488540d38012082c06481f912ae447c458846b0459033610382dd03d9008e06380cd1a1a344466b8ce900462afc122845d1a05033606680d319d6008c0638ced157e09144fd8ce681a7031c1618abf223e004401582450552034c53b8d0a81a70bdc14287b70f661e7485c8d0513d63192066c0c719b6334c17b82c32196447a064c29f0199031e00e80c71a26031c00e88d4818f031c004838b20f2032449340d18e26032618d857e818f296c3ed8009053e148c063840b0616031c2058009053e148c68f87f110821ce2063c8c7048100ce0198008818b007452d8fa68187107444b40bf924642140eb82b5210a2bcc0fd40b9801245a400740b7852222aa05ac29f001502c61c7839107322502057c5d11edd011e0158929046a011c0f9821715e1009e0138f6e80a70a64029403d803a00f2056cb0b1ca1006e70885d11bfd005e1f78016802b005400d8bd88157252c0558c42808f00ac02340ab92964172054cc530ba23102029c21903d901260248052814b2fbc0098c72813f282c459409b94de3dea04bc5cf1c2102562e88c0c812717942f486310785023e2e78f76811b0054620408b80ca0bf419880368113211442e901e810f103c06b406f828e) (ReplayFast.packedGroup 6 0xec1e1400d804e0084232800d0afe0c6c027400d804e0064010829f0416271431d803d0036010410e805303da080489a846b22aa00342f24041804e00844568abe8037009c010820b003a011c0158371043a07c4090801b0c6a029201ec0270042082c06b8abf048a016c1008225004e006401e821f0f42008414f89c50e6500f60138019172d009e013803d223e003a01ec005000200745cd4027803a009c019c00500023ccc00e8e16804f00d4232800f003a009c0528b9914a20b04017d1350439009e00e800f053e082c01a808d0c7600bc01d803306e20de44c3804703f209140bd8b1103da196c0748027118e14f425f8820804f142c01e801d004d00f600e803d0ba23dd462082331b0d00f600e8fab18a608cc6cc4033801e00ec16d8035003600ca01dc20b149e442a019c5b9003a003c14f820b006a023431d802f03e207b4001802b044a413c55f823f048a0d54823872304ba0ccc0198b5501ce142c02080370a0245540d083b3043e1e843cf878303863fcc42a803b118e00f40ad82f31e863ccc0348cae808316e4007803301ce142c55f8245003a00bc4cb845711ce03040d0821f0f421e0c01e815b05e62e6a01ec01d015900ee00e84bf02b6398c73288431ccd006e31d801d0536196c08f801b01d900d6007820b01aa036c0f682d5045a00d408c8634806b08b408e85e880630a7c61c4005800a0192011c63b00e200ea00dc5b10b0900161c58035000a01ca00cc001003a00844ab82c3157e447c14f820b082e00ac12282a90032006c48f805b0046010c019803100a21904078810f0082142c0d0822d0402089401e80550166321a02ac21f0f4241ec2fb8c0a807b0084000829f058600ac55f8245223e0aa400c801b0046007448f8043006600c4028864100223bf408b803c80a30c144768285194a132c612404180420004161802b053e09a400c801b0046007420b891f12ae2afc02d8043006600c412280030022082c2248635018216f422981a122161aa431d820101ce0894285872b0efe1e7410f8ca51c8a05246b24033858600ac001829f223e2afc26484bd025207644d6915504d2112406040318042006400d82c3004600c407f911f055200443978ffd0c860a12018c02100020b0c00c801b004600ac00e829f082e247c4ab8abf00b6010c1228011041600c40e0803301de11ec020822d0a2618d2020c02104020894020872b0f3a087c02b83b5073e041c61340418e4e1cac7ee879d043e0104040810280870a7c091403381de1524073863b0a26127407584ff221500c608280fd0b6e16bc07740238002447c15c82c30056000c14f8957006206dc195810d00461814082804b0a12442a011c46d0be223c200dc001223e0ae4161802b00060a7c55f801d04ba22c406980c704e2119401185f10e1603642908129022500660008021223e0ae4161801104162afc050825d01a609c4135863b22aa17940f6800d8766196c34a80ec80030034010803f00020034010829f12790006019800d0e561f9400d80210416000477d8019012201e477e89011a0900660198001007a1ccc3db8ef7001a008414f8c251e0600641618abf223e000c1aa82a91aca0a1402182cf034214f4086403d918e3bda000c00d004200cc39987a1003640e40008abf048a43247bf88c71f2d000600690390e561f94000874b0e661e8400d8459007a024411783ef014e1e9c864814f103201ec03e83cb05de10241308557049e147c40587ac807b00640068733107a1c9c7ee80210416447c154831d207200cc01e8f91022e042431f8fd0807b296c7cb40338032003439587e50e4e3f74399883d0036008400e8033053e082c01e911f0ba240e4154831d00a2296c02a83ed028641942858fc91146106c55b4055801a008414f9039223e0aa4028820b18aa0ed40fc8103048a127c53b8236807b00345de872b0fca0fb483280bb0ba21f3a019c00d004200cc01e911f118e40e415485d100a3003401080190e4e3f7462f83b503d23f440278db3016e3f3a01ec085001900ce01e800d0042231c019403d803200343938fdd10361ccc41e8021096a0abc0f486750766079a019c04f0589006e00d80551949006e00687330f420084105911f05522afc122821f044a005605181ec801b007400d800d007a0164653801501fe014200ac01d003601640068c69053e007400d8059194e00f400a8aed1972017c6664015803a016400a801d003601646538c8905e627843978ccb1ffa296c019403d803a01b477a801b00da007401e8cb880a302a4666403d803a019c006806d18820e2c07c8d13003201dc01580931ca201840468d8700a202247bd8a5b0079024e0068019003a0bcc53a897f1eea1e0c52d8a470a3a3dea03bc01d1ede01b600d801d00b2349a033c29f00190166006803f80560b0a01ec01d05ea01dc285853f10b63ecc2078d288067007425f812a801b019c00e80091d3a3554155912300660aa400680b71d69006e033801d007a2c7c00d803d003a198a00dc20b157e006c02c81ed053200fc823911e80b7094412b81d680b3006c0368a5b17a62afc52d88ad02f6095c1bb86c6807b006c52d802f00ce006400e805b007a00fc7bc805900bb0a7c6204059855e0074009872f1ffa3ee41798e511fb6127c49d8d86807f0e2c068401b8036)))) (q (q (ReplayFast.packedGroup 5 0x8944808bd3003b2644003821f0f42006648d809e802f3fa40034015840e240406b400f801e0022008c20b01922afa007c00b1e720b0c003802b157e35dc0128cac8017001c10582c300220072004c0010015001e31682c30c5a0b14002882f000e004c00c80b10011001e88f8abf058a00140038015142a035c823882f10460aa41058029002200341fc83b7001e29441d885e5093e1a4c0a84015801235b4014911f055200ac1628005105e008c0098019001212042e88ca91e4e3bb41088e49002a3c341be806e802b3bb488f82a9157e082c01580290022007c03a8017115a0052011c00917ca00241da801900fe12ac4a087df09023ff4804883b1aea358c3598284803f01d4002911f157e035c823401980022c0a004c0011df2006477e800900023b940118c2500160f841628a151e0635944ce81011c8a007c51d8ddc803f0004011800b0416267461289011a0a0b0c0fc80b9005a2624001824504023294391904f01961c9c02680e28033002477280191bba008c6128a3b1ac9006600086690c06002c10582c312ae07e4008802b1aca329400f805b004e089419283311df6006401b8e45030600bc77b88231e060c14067402f8a320fbc06f40278002002c10581f912ae016c161802b194a359488f82a903da08041438323065a1c8414080370f6e1e44722401f8002002c88f82a9041607e41aa82c30022097449b826b01050026000800b04163c048408ddd000a3bfc7728023223e0aa46b287210011005e21080be802700040058013007e33240138fa5002e004c7b9800100263d147d4803f1992009c7d28653003e17547d6802f131e3984011820b07c240e462980051b323ec47d78a1514763eac708808712ae07e4692805b01160802017c00114423ea2009c09d007e004c2e88cb88027004c2e8808e8027004c2e8805c802700bc00985d10002194c81c80051ef603947bc402f815e009e32980271e66385c013c045104602a404d401da23e07e415482450039008e00080b48043000400582c30056082c0fc837702f6033200ec9370e660a1c3d08fe503d90066000800b006a447a007c115075210d405e8104801b0004005820b03f20eb4224915480130a442ea887f18490016000800b04160f84840803903f6241c3898453056e0aec160829b13ba11ac0174001801a0004480800504160082002c01d0066003a000c00f000a000400480191171003e0078019001a296c45c82c50152012200cc023001b009c006911f00410036013801d0042003401a863f0076442c312801909fe03b201dc63f052a1a8c07a401b8416087406d81ed04ba44d200cc29f2216) (ReplayFast.packedGroup 3 0x127c1d8810b07aa03840c080dc804300341d9829f1296007c24080210ba2002c61c86f5125e018a010c5d1001632ca00fc5d1001635fa00ec94b12f9004655f8355001a0edc1058011115a0974528801b0072161a008cabf06aa082c01082bf003a0ec4008861f0cf623c200ec6810d0a179430b87028033447c00440158012003c88f801f050e0aa401f8015053e2afc122805b0536001c00c894f003a08bc4bd401998f20a0400c87b6803f001c10581ed002a2afc12b805b0662089401f8723048a0aa414f801f057e00dc011821f0f421e7c7fe907b004a17440184025802e0252011c007139e17442fb8c8a803f)) (q (ReplayFast.packedGroup 2 0x1edc3fe87d90baa00443738c0508fe2cb45988df9076a05cc22f82fb073640e400b843a802300040aa400380320054004800f0ba2000c000800d80163d52001c03f004201d414f894b04160b0c0068abf00d6035c0018355115a0974458801114a2012c0f6801b01860a1c17088390e061c2c00f8481003a) (q (ReplayFast.packedGroup 1 0xc00980070002174400685d1002602c400580051ec1001e1548007057a00042ea80110162002c7ac401180163da2003c001000e0a7c4a587330e6e) (ReplayFast.packedGroup 0 0x4800f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32510 : (runProg 6 (evenMask 217) (s32510,get4 s32510 0) p32510).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h83 h85 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s32510 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3710,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1014 u19 19) u52 52),Z5184,(R (R Z1014 u19 19) u52 52),(R (R Z1014 u19 19) u52 52)⟩,⟨(R Z1974 u118 118),Z6771,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2754,(R Z7354 u98 98),Z2754,Z2754⟩⟩,⟨⟨Z281,Z4100,Z281,Z281⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5712,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2145,Z6932,Z2145,Z2145⟩,⟨Z3035,(R (R Z7507 u85 85) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z478,Z4939,Z478,Z478⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6178 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2280 112),Z7094,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,(R (R Z7650 u85 85) u98 98),Z3235,Z3235⟩⟩,⟨⟨Z671,Z5019,Z671,Z671⟩,⟨(R u96 Z1654 96),(R Z6490 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),(R (R Z7244 u74 74) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3446,(R Z7744 u98 98),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3820,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5241,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2016,Z6805,Z2016,Z2016⟩,⟨Z2833,Z7380,Z2833,Z2833⟩⟩,⟨⟨Z300,Z4763,Z300,Z300⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5962 u74 74),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2191,Z6958,Z2191,Z2191⟩,⟨Z3081,(R Z7524 u98 98),Z3081,Z3081⟩⟩,⟨⟨Z542,Z4957,Z542,Z542⟩,⟨(R u32 Z1535 32),(R Z6230 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,(R Z7136 u98 98),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7678 u85 85) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z724,Z5059,Z724,Z724⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6562 u98 98),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2458 48),(R Z7265 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3524,(R Z7767 u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3859,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5280,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u48 Z2048 48),(R Z6839 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2936 113),Z7409,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z348 u67 67),Z4861,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1413,(R Z6036 u74 74),Z1413,Z1413⟩,⟨Z2224,(R Z6997 u98 98),Z2224,Z2224⟩,⟨Z3139,Z7543,Z3139,Z3139⟩⟩,⟨⟨(R Z612 u74 74),Z4981,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1576 32),Z6322,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2341,(R (R Z7183 u74 74) u118 118),Z2341,Z2341⟩,⟨Z3337,(R (R Z7696 u89 89) u98 98),Z3337,Z3337⟩⟩,⟨⟨Z768,Z5083,Z768,Z768⟩,⟨(R u116 Z1864 116),Z6642,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2483 112),Z7303,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R Z7811 u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),Z5422,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6882,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z7456 u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z386,Z4922,Z386,Z386⟩,⟨(R u96 Z1452 96),Z6098,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,(R Z7063 u118 118),Z2240,Z2240⟩,⟨Z3176,Z7565,Z3176,Z3176⟩⟩,⟨⟨Z647,Z5002,Z647,Z647⟩,⟨(R u32 Z1627 32),(R Z6382 u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),(R Z7214 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3412,(R (R Z7725 u89 89) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u50 Z901 50),Z5138,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1922,(R Z6738 u98 98),Z1922,Z1922⟩,⟨(R u116 Z2674 116),(R Z7335 u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z1018 83),Z5198,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1988,Z6779,Z1988,Z1988⟩,⟨Z2797,(R Z7359 u98 98),Z2797,Z2797⟩⟩,⟨⟨Z285,Z4212,Z285,Z285⟩,⟨Z1309,Z5733,Z1309,Z1309⟩,⟨Z2159,Z6937,Z2159,Z2159⟩,⟨(R Z3046 u115 115),(R Z7511 u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z483 u9 9),Z4943,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6190 u74 74) u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R (R Z7113 u85 85) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3252,(R Z7659 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z679,Z5030,Z679,Z679⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6506 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2411 48),(R (R Z7249 u74 74) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3452,(R (R Z7749 u98 98) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z5258,Z1101,Z1101⟩,⟨Z2021,(R Z6822 u85 85),Z2021,Z2021⟩,⟨(R Z2838 u115 115),(R Z7391 u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z320,Z4775,Z320,Z320⟩,⟨Z1360,(R Z5982 u85 85),Z1360,Z1360⟩,⟨Z2202,(R (R Z6977 u85 85) u118 118),Z2202,Z2202⟩,⟨Z3101,(R Z7529 u98 98),Z3101,Z3101⟩⟩,⟨⟨Z557,Z4968,Z557,Z557⟩,⟨(R u96 Z1549 96),Z6262,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,Z7144,Z2329,Z2329⟩,⟨Z3320,(R Z7682 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z738,Z5063,Z738,Z738⟩,⟨Z1796,(R Z6582 u118 118),Z1796,Z1796⟩,⟨(R u48 Z2467 48),(R (R Z7273 u74 74) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3531,(R Z7777 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z181,Z3863,Z181,Z181⟩,⟨Z1162,Z5303,Z1162,Z1162⟩,⟨(R u112 Z2064 112),(R Z6844 u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2958,(R (R Z7429 u85 85) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4904,Z353,Z353⟩,⟨(R u32 Z1424 32),Z6048,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2228,(R Z7004 u118 118),Z2228,Z2228⟩,⟨Z3151,Z7548,Z3151,Z3151⟩⟩,⟨⟨(R Z617 u74 74),Z4986,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1581 32),Z6346,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2345,(R (R Z7191 u74 74) u89 89),Z2345,Z2345⟩,⟨Z3352,(R Z7703 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z774,Z5103,Z774,Z774⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6702,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2516 113),(R Z7310 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3616,(R Z7844 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1221 32),Z5511,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2113,Z6892,Z2113,Z2113⟩,⟨Z2999,(R Z7463 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z404,Z4926,Z404,Z404⟩,⟨Z1466,(R Z6122 u85 85),Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R Z7071 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3190,(R (R Z7635 u85 85) u89 89),Z3190,Z3190⟩⟩,⟨⟨Z653,Z5006,Z653,Z653⟩,⟨(R u32 Z1636 32),Z6394,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),(R (R Z7230 u74 74) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3422,(R Z7730 u89 89),Z3422,Z3422⟩⟩,⟨⟨Z923,Z5142,Z923,Z923⟩,⟨Z1929,(R Z6750 u74 74),Z1929,Z1929⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7340 u85 85),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,⟨(R u83 Z1023 83),Z5217,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1994,(R Z6795 u89 89),Z1994,Z1994⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7365 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z292,Z4536,Z292,Z292⟩,⟨Z1317,Z5745,Z1317,Z1317⟩,⟨Z2168,(R Z6948 u89 89),Z2168,Z2168⟩,⟨(R Z3051 u115 115),(R Z7515 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z519,Z4947,Z519,Z519⟩,⟨(R u32 Z1521 32),(R Z6202 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2308,(R Z7127 u89 89),Z2308,Z2308⟩,⟨Z3262,(R Z7664 u85 85),Z3262,Z3262⟩⟩,⟨⟨Z695,Z5035,Z695,Z695⟩,⟨(R u50 Z1728 50),(R Z6534 u98 98),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u112 Z2431 112),(R (R Z7254 u74 74) u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,(R (R Z7759 u98 98) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,Z3830,Z152,Z152⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z2025,(R Z6828 u85 85),Z2025,Z2025⟩,⟨(R u116 Z2872 116),(R Z7400 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4804,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1379,Z6001,Z1379,Z1379⟩,⟨Z2207,(R Z6985 u89 89),Z2207,Z2207⟩,⟨Z3115,(R Z7534 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z563 u67 67),Z4972,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1559 96),Z6283,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,(R Z7165 u118 118),Z2333,Z2333⟩,⟨Z3324,(R Z7687 u85 85),Z3324,Z3324⟩⟩,⟨⟨Z742,Z5067,Z742,Z742⟩,⟨(R (R Z1817 u67 67) u115 115),Z6598,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),(R (R Z7284 u74 74) u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3555,(R Z7790 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z186,Z3868,Z186,Z186⟩,⟨(R u83 Z1180 83),Z5318,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2071 112),Z6848,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2976,(R Z7444 u98 98),Z2976,Z2976⟩⟩,⟨⟨Z372,Z4909,Z372,Z372⟩,⟨(R u32 Z1431 32),Z6066,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,Z7035,Z2232,Z2232⟩,⟨Z3155,(R Z7557 u118 118),Z3155,Z3155⟩⟩,⟨⟨Z628,Z4993,Z628,Z628⟩,⟨(R u96 Z1601 96),(R Z6362 u98 98),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R (R Z7204 u74 74) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3380,(R Z7710 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5107,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1900,Z6716,Z1900,Z1900⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7315 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3620,(R Z7848 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z262,Z3886,Z262,Z262⟩,⟨(R u96 Z1236 96),Z5541,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2130,(R (R Z6907 u74 74) u98 98),Z2130,Z2130⟩,⟨Z3018,(R Z7482 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4930,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z6138,Z1482,Z1482⟩,⟨(R u48 Z2255 48),(R Z7084 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3207,(R (R Z7641 u85 85) u89 89),Z3207,Z3207⟩⟩,⟨⟨Z658,Z5011,Z658,Z658⟩,⟨(R u96 Z1645 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),(R (R Z7235 u74 74) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3428,(R Z7734 u98 98),Z3428,Z3428⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5146,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1943,(R Z6756 u74 74),Z1943,Z1943⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7345 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1030 116),Z5235,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2009,Z6799,Z2009,Z2009⟩,⟨Z2821,Z7369,Z2821,Z2821⟩⟩,⟨⟨Z296,Z4754,Z296,Z296⟩,⟨Z1348,(R Z5887 u74 74),Z1348,Z1348⟩,⟨(R (R Z2186 u74 74) u98 98),Z6952,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3075,(R Z7520 u89 89),Z3075,Z3075⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4951,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R Z6222 u74 74),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R (R Z7132 u98 98) u118 118),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7669 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z707,Z5046,Z707,Z707⟩,⟨(R u50 Z1732 50),(R (R Z6552 u98 98) u118 118),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u112 Z2435 112),(R (R Z7260 u74 74) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3514,(R Z7763 u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨(R Z1142 u85 85),Z5266,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2029,(R (R Z6834 u89 89) u118 118),Z2029,Z2029⟩,⟨(R u113 Z2924 113),Z7404,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z336,Z4852,Z336,Z336⟩,⟨(R u83 Z1403 83),Z6026,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2217,(R Z6992 u98 98),Z2217,Z2217⟩,⟨(R Z3128 u57 57),Z7538,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z588,Z4977,Z588,Z588⟩,⟨Z1572,(R Z6306 u89 89),Z1572,Z1572⟩,⟨Z2337,(R (R Z7178 u74 74) u98 98),Z2337,Z2337⟩,⟨Z3328,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3328,Z3328⟩⟩,⟨⟨Z762,Z5071,Z762,Z762⟩,⟨(R u116 Z1852 116),Z6618,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2478 112),Z7293,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3561,(R Z7798 u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3872,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u83 Z1192 83),Z5375,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2083,Z6862,Z2083,Z2083⟩,⟨Z2985,(R Z7449 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z379,Z4913,Z379,Z379⟩,⟨(R u96 Z1445 96),(R Z6082 u118 118),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R (R Z7043 u74 74) u98 98),Z2236,Z2236⟩,⟨Z3163,Z7561,Z3163,Z3163⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4997,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z6370,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R Z7208 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3394,(R Z7715 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5122,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1917,Z6722,Z1917,Z1917⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7319,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3641⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4072,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1245 96),Z5602,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2135,(R Z6915 u74 74),Z2135,Z2135⟩,⟨Z3028,(R (R Z7502 u85 85) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z472,Z4934,Z472,Z472⟩,⟨Z1486,Z6162,Z1486,Z1486⟩,⟨(R u112 Z2273 112),(R Z7090 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3222,(R (R Z7645 u85 85) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z667,Z5015,Z667,Z667⟩,⟨(R u96 Z1649 96),(R Z6466 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),(R (R Z7239 u74 74) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3437,(R Z7739 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5167,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1959,Z6765,Z1959,Z1959⟩,⟨Z2748,(R Z7350 u89 89),Z2748,Z2748⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1015 u52 52),Z5185,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6774 u118 118),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨Z2787,(R Z7355 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z282,Z4124,Z282,Z282⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5718,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2146,(R Z6934 u85 85),Z2146,Z2146⟩,⟨Z3037,(R Z7508 u85 85),Z3037,Z3037⟩⟩,⟨⟨Z479,Z4940,Z479,Z479⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6180 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z7107 u85 85) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,(R (R Z7651 u85 85) u98 98),Z3236,Z3236⟩⟩,⟨⟨Z676,Z5020,Z676,Z676⟩,⟨(R u96 Z1655 96),(R (R Z6494 u89 89) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R (R Z7246 u74 74) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3447,(R Z7745 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3821,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5242,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2018,(R (R Z6818 u85 85) u89 89),Z2018,Z2018⟩,⟨(R Z2834 u115 115),(R Z7388 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z308,Z4769,Z308,Z308⟩,⟨(R (R Z1357 u74 74) u89 89),Z5966,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2193,(R (R Z6971 u85 85) u89 89),Z2193,Z2193⟩,⟨(R u116 Z3086 116),(R (R Z7526 u98 98) u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z548,Z4958,Z548,Z548⟩,⟨(R u96 Z1546 96),Z6238,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,Z7137,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7679 u85 85) u118 118),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z735,Z5060,Z735,Z735⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6566 u98 98),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R (R Z7267 u74 74) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,(R Z7768 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z178,Z3860,Z178,Z178⟩,⟨(R Z1147 u118 118),Z5287,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2050 48),(R Z6840 u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u89 89),Z7410,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z349 u67 67),Z4862,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1414 32),Z6038,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2225,(R Z6998 u98 98),Z2225,Z2225⟩,⟨Z3141,Z7544,Z3141,Z3141⟩⟩,⟨⟨(R Z613 u74 74),Z4983,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1578 32),Z6324,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2342,(R Z7185 u74 74),Z2342,Z2342⟩,⟨Z3339,(R Z7697 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z771,Z5091,Z771,Z771⟩,⟨(R Z1866 u98 98),Z6650,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2485 112),Z7306,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3613,(R Z7824 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1212 32),Z5455,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6887,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7457,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z392,Z4923,Z392,Z392⟩,⟨(R u96 Z1456 96),(R Z6102 u74 74),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,Z7067,Z2241,Z2241⟩,⟨Z3181,Z7566,Z3181,Z3181⟩⟩,⟨⟨Z650,Z5003,Z650,Z650⟩,⟨(R u32 Z1628 32),(R Z6384 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3417,(R (R Z7726 u89 89) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u50 Z902 50),Z5139,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1923,(R Z6743 u118 118),Z1923,Z1923⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7336 u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u83 Z1019 83) 116),Z5203,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1989,(R Z6783 u98 98),Z1989,Z1989⟩,⟨Z2807,(R Z7360 u98 98),Z2807,Z2807⟩⟩,⟨⟨Z286,Z4236,Z286,Z286⟩,⟨Z1312,Z5738,Z1312,Z1312⟩,⟨Z2161,(R Z6941 u118 118),Z2161,Z2161⟩,⟨(R Z3047 u115 115),(R (R Z7512 u89 89) u98 98),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z484 u9 9),Z4944,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6194 u74 74) u98 98),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2295,(R Z7117 u85 85),Z2295,Z2295⟩,⟨Z3258,(R Z7660 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z680,Z5031,Z680,Z680⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6514 u89 89) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2428 112),(R (R Z7250 u74 74) u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3454,(R Z7750 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,Z5259,Z1102,Z1102⟩,⟨Z2022,(R (R Z6824 u85 85) u118 118),Z2022,Z2022⟩,⟨(R Z2839 u115 115),Z7394,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4779,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1363,(R Z5986 u89 89),Z1363,Z1363⟩,⟨Z2203,(R Z6981 u85 85),Z2203,Z2203⟩,⟨Z3105,(R Z7530 u98 98),Z3105,Z3105⟩⟩,⟨⟨(R Z559 u67 67),Z4969,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1556 96),(R Z6274 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,(R Z7147 u118 118),Z2330,Z2330⟩,⟨Z3321,(R Z7683 u85 85),Z3321,Z3321⟩⟩,⟨⟨Z739,Z5064,Z739,Z739⟩,⟨(R Z1812 u115 115),(R Z6583 u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),(R Z7274 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3533,(R Z7787 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,⟨Z1163,Z5304,Z1163,Z1163⟩,⟨(R u112 Z2065 112),(R Z6845 u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2959,(R (R Z7434 u89 89) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z354,Z4905,Z354,Z354⟩,⟨(R u32 Z1425 32),(R Z6054 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,Z7005,Z2229,Z2229⟩,⟨Z3152,Z7549,Z3152,Z3152⟩⟩,⟨⟨Z618,Z4988,Z618,Z618⟩,⟨(R u32 Z1582 32),(R Z6354 u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2346,(R (R Z7192 u74 74) u98 98),Z2346,Z2346⟩,⟨Z3372,(R Z7704 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z775,Z5104,Z775,Z775⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6706,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2518 113),Z7311,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,(R Z7845 u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3883,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1229 96),Z5536,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2116,(R Z6896 u118 118),Z2116,Z2116⟩,⟨Z3005,(R Z7469 u118 118),Z3005,Z3005⟩⟩,⟨⟨Z405,Z4927,Z405,Z405⟩,⟨Z1471,(R Z6126 u89 89),Z1471,Z1471⟩,⟨(R u48 Z2248 48),(R Z7072 u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3191,(R (R Z7636 u85 85) u89 89),Z3191,Z3191⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u32 Z1642 32),Z6395,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R (R Z7231 u74 74) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3424,(R Z7731 u89 89),Z3424,Z3424⟩⟩,⟨⟨(R Z930 u81 81),Z5143,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1930,(R (R Z6752 u74 74) u85 85),Z1930,Z1930⟩,⟨(R u113 Z2718 113),(R Z7341 u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3758,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u83 Z1024 83) 116),Z5224,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1996,(R Z6796 u98 98),Z1996,Z1996⟩,⟨(R (R Z2813 u51 51) u53 53),Z7366,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z293,Z4741,Z293,Z293⟩,⟨Z1327,Z5746,Z1327,Z1327⟩,⟨(R Z2183 u98 98),(R Z6949 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3052,(R (R Z7517 u89 89) u118 118),Z3052,Z3052⟩⟩,⟨⟨Z522,Z4948,Z522,Z522⟩,⟨(R u32 Z1522 32),(R Z6206 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2310,(R Z7128 u98 98),Z2310,Z2310⟩,⟨Z3264,(R Z7665 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z697,Z5036,Z697,Z697⟩,⟨(R u50 Z1729 50),(R Z6538 u98 98),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2432 112),(R (R Z7255 u74 74) u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,(R (R Z7760 u98 98) u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z153,Z3831,Z153,Z153⟩,⟨Z1121,Z5263,Z1121,Z1121⟩,⟨Z2026,(R (R Z6829 u89 89) u98 98),Z2026,Z2026⟩,⟨(R u116 Z2873 116),(R Z7401 u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z329,Z4805,Z329,Z329⟩,⟨Z1383,Z6002,Z1383,Z1383⟩,⟨Z2208,(R (R Z6987 u89 89) u118 118),Z2208,Z2208⟩,⟨Z3121,Z7535,Z3121,Z3121⟩⟩,⟨⟨(R Z564 u67 67),Z4973,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1560 96),Z6290,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2334,Z7172,Z2334,Z2334⟩,⟨Z3325,(R (R Z7688 u89 89) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z747,Z5068,Z747,Z747⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R (R Z7286 u74 74) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3557,Z7793,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z187,Z3869,Z187,Z187⟩,⟨(R u83 Z1181 83),Z5342,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u112 Z2073 112),(R Z6851 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,(R Z7445 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z375,Z4910,Z375,Z375⟩,⟨(R u32 Z1432 32),Z6070,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2233,(R Z7038 u74 74),Z2233,Z2233⟩,⟨Z3156,(R Z7558 u118 118),Z3156,Z3156⟩⟩,⟨⟨Z634,Z4994,Z634,Z634⟩,⟨(R u96 Z1602 96),(R Z6363 u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R (R Z7205 u74 74) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3384,(R Z7711 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5110,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1905,Z6717,Z1905,Z1905⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7316,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3632,Z7849,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z263,Z4056,Z263,Z263⟩,⟨(R u96 Z1238 96),Z5572,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2131,(R Z6908 u74 74),Z2131,Z2131⟩,⟨(R (R Z3021 u51 51) u57 57),Z7484,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4931,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1483,Z6142,Z1483,Z1483⟩,⟨(R u48 Z2260 48),(R Z7085 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3208 u118 118),(R (R Z7642 u85 85) u89 89),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z663,Z5012,Z663,Z663⟩,⟨(R u96 Z1646 96),(R (R Z6454 u85 85) u98 98),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),(R (R Z7236 u74 74) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3430,(R (R Z7736 u98 98) u118 118),Z3430,Z3430⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5147,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1946,(R Z6757 u74 74),Z1946,Z1946⟩,⟨(R u50 Z2745 50),(R Z7346 u89 89),(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u116 Z1031 116),Z5236,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2010,(R Z6801 u118 118),Z2010,Z2010⟩,⟨Z2822,(R Z7372 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z297,Z4757,Z297,Z297⟩,⟨Z1351,Z5951,Z1351,Z1351⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6954 u118 118),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3077 u52 52),(R Z7521 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4952,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),(R Z6224 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R Z7133 u98 98),Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7670 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z720 u74 74),Z5055,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1734 u33 33),(R Z6554 u98 98),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2436 112),(R Z7262 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3519,(R Z7764 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3855,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5267,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u48 Z2032 48),(R Z6835 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),(R Z7406 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z342,Z4853,Z342,Z342⟩,⟨(R u83 Z1404 83),Z6030,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2218,(R Z6993 u98 98),Z2218,Z2218⟩,⟨(R (R Z3130 u53 53) u57 57),Z7539,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z590,Z4978,Z590,Z590⟩,⟨(R u32 Z1573 32),(R Z6310 u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,(R Z7179 u74 74),Z2338,Z2338⟩,⟨Z3331,(R (R Z7693 u89 89) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z763,Z5072,Z763,Z763⟩,⟨Z1853,Z6622,Z1853,Z1853⟩,⟨(R u112 Z2480 112),(R Z7297 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3564,(R Z7808 u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3874,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u83 Z1193 83),Z5376,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2084,(R Z6874 u118 118),Z2084,Z2084⟩,⟨Z2988,(R Z7450 u98 98),Z2988,Z2988⟩⟩,⟨⟨Z380,Z4914,Z380,Z380⟩,⟨(R u96 Z1446 96),Z6086,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,(R Z7052 u74 74),Z2237,Z2237⟩,⟨Z3166,Z7562,Z3166,Z3166⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4999,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z6373,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R (R Z7210 u74 74) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3395,(R Z7717 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5127,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1918,Z6728,Z1918,Z1918⟩,⟨(R u116 Z2671 116),(R (R Z7332 u85 85) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3644⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4076,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1247 96),Z5603,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6916 u74 74),Z2136,Z2136⟩,⟨Z3029,(R Z7503 u85 85),Z3029,Z3029⟩⟩,⟨⟨Z473,Z4935,Z473,Z473⟩,⟨Z1489,Z6166,Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z7091,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3228,(R (R (R Z7647 u85 85) u98 98) u118 118),Z3228,Z3228⟩⟩,⟨⟨Z668,Z5016,Z668,Z668⟩,⟨(R u96 Z1650 96),(R (R Z6474 u85 85) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),(R (R Z7240 u74 74) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3439,(R Z7740 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5173,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R Z1971 u98 98) u118 118),(R Z6768 u89 89),(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨Z2749,(R Z7351 u89 89),Z2749,Z2749⟩,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u83 Z1016 83),Z5186,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1977,Z6776,Z1977,Z1977⟩,⟨Z2795,(R (R Z7357 u98 98) u118 118),Z2795,Z2795⟩⟩,⟨⟨Z283,Z4148,Z283,Z283⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5720,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z6935 u89 89),Z2156,Z2156⟩,⟨Z3041,(R Z7509 u85 85),Z3041,Z3041⟩⟩,⟨⟨(R Z480 u9 9),Z4941,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1515 u89 89),(R (R Z6186 u74 74) u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z7108 u85 85) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3248,(R Z7652 u85 85),Z3248,Z3248⟩⟩,⟨⟨Z677,Z5021,Z677,Z677⟩,⟨(R u96 Z1658 96),(R Z6498 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2409 48),(R (R Z7247 u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3449,(R Z7746 u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨Z2019,(R (R Z6819 u85 85) u98 98),Z2019,Z2019⟩,⟨(R Z2835 u115 115),(R Z7389 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z309,Z4773,Z309,Z309⟩,⟨(R (R Z1358 u74 74) u89 89),Z5970,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2197,(R (R Z6972 u85 85) u98 98),Z2197,Z2197⟩,⟨(R u116 Z3092 116),(R Z7527 u98 98),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z550,Z4966,Z550,Z550⟩,⟨(R u96 Z1547 96),(R Z6246 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,(R Z7140 u118 118),Z2327,Z2327⟩,⟨Z3317,(R (R Z7680 u85 85) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z736,Z5061,Z736,Z736⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6570,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2463 48),(R Z7269 u74 74),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3528,(R Z7771 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,⟨Z1148,Z5293,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R Z6841 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2946,(R (R Z7424 u85 85) u98 98),Z2946,Z2946⟩⟩,⟨⟨(R Z351 u67 67),Z4863,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1419 32),Z6042,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,(R Z6999 u98 98),Z2226,Z2226⟩,⟨Z3145,Z7545,Z3145,Z3145⟩⟩,⟨⟨(R Z614 u74 74),Z4984,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1579 32),(R Z6330 u118 118),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,(R Z7187 u74 74),Z2343,Z2343⟩,⟨Z3341,(R (R Z7700 u89 89) u118 118),Z3341,Z3341⟩⟩,⟨⟨Z772,Z5093,Z772,Z772⟩,⟨Z1871,(R Z6686 u118 118),Z1871,Z1871⟩,⟨(R u112 Z2487 112),(R Z7308 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3614,(R Z7826 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3879,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1215 32),Z5459,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,(R Z6889 u85 85),Z2110,Z2110⟩,⟨(R Z2997 u114 114),Z7459,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z401,Z4924,Z401,Z401⟩,⟨(R u96 Z1457 96),Z6110,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z7068,Z2242,Z2242⟩,⟨Z3182,(R (R (R Z7633 u85 85) u89 89) u98 98),Z3182,Z3182⟩⟩,⟨⟨Z651,Z5004,Z651,Z651⟩,⟨(R u32 Z1629 32),Z6390,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7228 u74 74) u85 85) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3418,(R Z7728 u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u50 Z903 50),Z5140,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7338 u85 85) u118 118),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3738,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u83 Z1021 83),Z5211,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1990,(R Z6788 u118 118),Z1990,Z1990⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7361 u98 98),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z288,Z4320,Z288,Z288⟩,⟨Z1315,Z5743,Z1315,Z1315⟩,⟨Z2162,Z6945,Z2162,Z2162⟩,⟨(R Z3049 u115 115),(R Z7513 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z512,Z4945,Z512,Z512⟩,⟨Z1519,(R (R Z6196 u74 74) u98 98),Z1519,Z1519⟩,⟨Z2304,(R (R Z7118 u89 89) u98 98),Z2304,Z2304⟩,⟨Z3260,(R (R Z7662 u85 85) u118 118),Z3260,Z3260⟩⟩,⟨⟨Z692,Z5033,Z692,Z692⟩,⟨(R u50 Z1724 50),(R Z6522 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2429 112),(R (R (R Z7252 u74 74) u98 98) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3456,(R Z7751 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3827,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1103,Z5260,Z1103,Z1103⟩,⟨Z2023,(R Z6825 u85 85),Z2023,Z2023⟩,⟨(R Z2865 u52 52),Z7396,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4799,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1370,(R Z5990 u98 98),Z1370,Z1370⟩,⟨Z2204,(R (R Z6982 u89 89) u98 98),Z2204,Z2204⟩,⟨Z3108,Z7531,Z3108,Z3108⟩⟩,⟨⟨(R Z560 u67 67),Z4970,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1557 96),Z6281,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2331,(R Z7163 u118 118),Z2331,Z2331⟩,⟨Z3322,(R Z7684 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨(R (R Z1814 u67 67) u115 115),Z6586,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),(R Z7277 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3538,(R Z7788 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z183,Z3866,Z183,Z183⟩,⟨Z1164,Z5305,Z1164,Z1164⟩,⟨(R u112 Z2067 112),(R Z6846 u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2962,(R Z7435 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z359,Z4907,Z359,Z359⟩,⟨(R u32 Z1426 32),(R Z6058 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2230,Z7008,Z2230,Z2230⟩,⟨Z3153,Z7550,Z3153,Z3153⟩⟩,⟨⟨Z621,Z4991,Z621,Z621⟩,⟨(R u96 Z1599 96),(R Z6358 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2347,(R (R Z7197 u74 74) u118 118),Z2347,Z2347⟩,⟨Z3375,(R (R Z7707 u89 89) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z777,Z5105,Z777,Z777⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6710,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z7312,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3618,(R Z7846 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R u96 Z1232 96),Z5537,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2121,(R Z6903 u74 74),Z2121,Z2121⟩,⟨Z3006,(R Z7479 u118 118),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z443 65),Z4928,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1476,(R Z6130 u98 98),Z1476,Z1476⟩,⟨(R u48 Z2249 48),Z7081,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3203,(R (R (R Z7638 u85 85) u89 89) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z656,Z5009,Z656,Z656⟩,⟨(R u96 Z1643 96),Z6398,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R (R (R Z7233 u74 74) u85 85) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3425,(R Z7732 u89 89),Z3425,Z3425⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5144,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1931,(R (R Z6754 u74 74) u98 98),Z1931,Z1931⟩,⟨(R u113 Z2719 113),(R Z7342 u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u83 Z1025 83) 116),Z5225,(R u116 (R u83 Z1025 83) 116),(R u116 (R u83 Z1025 83) 116)⟩,⟨Z2004,Z6797,Z2004,Z2004⟩,⟨Z2815,Z7367,Z2815,Z2815⟩⟩,⟨⟨Z294,Z4742,Z294,Z294⟩,⟨Z1328,Z5749,Z1328,Z1328⟩,⟨(R (R Z2184 u74 74) u98 98),Z6950,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3055,(R Z7518 u89 89),Z3055,Z3055⟩⟩,⟨⟨Z531,Z4949,Z531,Z531⟩,⟨(R u32 Z1523 32),(R (R Z6214 u74 74) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,(R Z7129 u98 98),Z2311,Z2311⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7666 u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z705,Z5042,Z705,Z705⟩,⟨Z1730,(R Z6542 u98 98),Z1730,Z1730⟩,⟨(R u112 Z2433 112),(R (R Z7256 u74 74) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3510,(R (R Z7761 u98 98) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z154,Z3832,Z154,Z154⟩,⟨Z1133,Z5264,Z1133,Z1133⟩,⟨Z2027,(R Z6831 u89 89),Z2027,Z2027⟩,⟨(R Z2890 u118 118),Z7402,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z330,Z4817,Z330,Z330⟩,⟨(R u83 Z1394 83),Z6003,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2209,(R Z6990 u89 89),Z2209,Z2209⟩,⟨(R (R Z3126 u53 53) u57 57),Z7536,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4974,Z565,Z565⟩,⟨(R u96 Z1561 96),Z6294,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R Z7174 u74 74),Z2335,Z2335⟩,⟨Z3326,(R (R Z7689 u89 89) u98 98),Z3326,Z3326⟩⟩,⟨⟨Z749,Z5069,Z749,Z749⟩,⟨Z1822,(R Z6610 u118 118),Z1822,Z1822⟩,⟨(R u112 Z2476 112),(R Z7289 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3559,Z7794,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3870,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1184,Z5353,Z1184,Z1184⟩,⟨(R u112 Z2074 112),(R Z6858 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2979,(R Z7446 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z377,Z4911,Z377,Z377⟩,⟨(R u96 Z1440 96),Z6074,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2234,(R Z7039 u74 74),Z2234,Z2234⟩,⟨Z3157,(R Z7559 u118 118),Z3157,Z3157⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4995,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6364 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R Z7206 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3385,(R (R Z7713 u89 89) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5116,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1911,(R Z6719 u85 85),Z1911,Z1911⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7317,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3637,Z7850,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z264,Z4060,Z264,Z264⟩,⟨(R u96 Z1242 96),Z5592,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2133,(R Z6909 u74 74),Z2133,Z2133⟩,⟨(R (R Z3023 u51 51) u57 57),Z7485,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z470,Z4932,Z470,Z470⟩,⟨Z1484,(R Z6150 u118 118),Z1484,Z1484⟩,⟨(R u48 Z2261 48),Z7087,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3210 u118 118),(R (R Z7643 u85 85) u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z665,Z5013,Z665,Z665⟩,⟨(R u96 Z1647 96),(R Z6458 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),(R (R Z7237 u74 74) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3434,(R Z7737 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u83 Z967 83),Z5152,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1950,(R (R Z6759 u74 74) u118 118),Z1950,Z1950⟩,⟨(R u50 Z2746 50),(R (R Z7348 u89 89) u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,Z5237,Z1044,Z1044⟩,⟨Z2014,Z6803,Z2014,Z2014⟩,⟨Z2823,Z7376,Z2823,Z2823⟩⟩,⟨⟨Z298,Z4758,Z298,Z298⟩,⟨(R (R Z1354 u74 74) u89 89),Z5954,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6956,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R Z3078 u52 52),(R Z7522 u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4955,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),(R Z6226 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,(R Z7134 u98 98),Z2315,Z2315⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7671 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z721,Z5057,Z721,Z721⟩,⟨Z1765,(R Z6556 u98 98),Z1765,Z1765⟩,⟨(R u112 Z2437 112),(R Z7263 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3521,(R Z7765 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3856,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5272,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u48 Z2039 48),(R Z6837 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z7407,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z346,Z4854,Z346,Z346⟩,⟨(R u83 Z1406 83),(R Z6034 u74 74),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2219,(R Z6994 u98 98),Z2219,Z2219⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7541 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z591,Z4979,Z591,Z591⟩,⟨(R u32 Z1574 32),Z6314,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2339,(R Z7180 u74 74),Z2339,Z2339⟩,⟨Z3333,(R (R Z7694 u89 89) u98 98),Z3333,Z3333⟩⟩,⟨⟨Z764,Z5077,Z764,Z764⟩,⟨(R u116 Z1854 116),Z6626,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2481 112),Z7298,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3566,(R Z7809 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3875,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1198 u85 85),Z5379,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6875 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2991,(R Z7451 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z382,Z4916,Z382,Z382⟩,⟨(R u96 Z1450 96),Z6090,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,Z7054,Z2238,Z2238⟩,⟨Z3167,Z7563,Z3167,Z3167⟩⟩,⟨⟨Z645,Z5000,Z645,Z645⟩,⟨(R u96 Z1607 96),Z6374,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),(R Z7212 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3397,(R (R Z7723 u89 89) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5128,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1919,(R Z6731 u74 74),Z1919,Z1919⟩,⟨(R u116 Z2672 116),(R (R Z7333 u85 85) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3645⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4084,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1255,Z5607,Z1255,Z1255⟩,⟨Z2140,Z6918,Z2140,Z2140⟩,⟨Z3031,(R Z7504 u85 85),Z3031,Z3031⟩⟩,⟨⟨Z474,Z4936,Z474,Z474⟩,⟨Z1502,(R Z6170 u74 74),Z1502,Z1502⟩,⟨(R u112 Z2275 112),Z7092,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3233,(R (R Z7648 u85 85) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z669,Z5017,Z669,Z669⟩,⟨(R u96 Z1652 96),(R Z6482 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),(R (R Z7241 u74 74) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3443,(R Z7741 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5178,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R Z1972 u98 98),(R Z6769 u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2750,(R Z7352 u89 89),Z2750,Z2750⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u83 Z1017 83),Z5197,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1983,Z6778,Z1983,Z1983⟩,⟨Z2796,(R Z7358 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z284,Z4172,Z284,Z284⟩,⟨Z1307,Z5727,Z1307,Z1307⟩,⟨Z2158,(R Z6936 u98 98),Z2158,Z2158⟩,⟨Z3044,(R Z7510 u85 85),Z3044,Z3044⟩⟩,⟨⟨(R Z481 u9 9),Z4942,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1516 u85 85),(R (R Z6188 u74 74) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2286 112),(R Z7110 u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3249,(R (R Z7655 u85 85) u118 118),Z3249,Z3249⟩⟩,⟨⟨Z678,Z5029,Z678,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6502 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2410 48),(R (R Z7248 u74 74) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3451,(R Z7747 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z5253,Z1098,Z1098⟩,⟨Z2020,(R Z6821 u85 85),Z2020,Z2020⟩,⟨(R Z2836 u115 115),(R Z7390 u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z310,Z4774,Z310,Z310⟩,⟨(R Z1359 u74 74),Z5974,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2199,(R Z6973 u85 85),Z2199,Z2199⟩,⟨(R u116 Z3093 116),(R Z7528 u98 98),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z554,Z4967,Z554,Z554⟩,⟨(R u96 Z1548 96),(R Z6254 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,Z7143,Z2328,Z2328⟩,⟨Z3319,(R (R Z7681 u85 85) u118 118),Z3319,Z3319⟩⟩,⟨⟨Z737,Z5062,Z737,Z737⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6574,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),(R Z7271 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3530,Z7775,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z180,Z3862,Z180,Z180⟩,⟨Z1151,Z5298,Z1151,Z1151⟩,⟨(R u112 Z2061 112),(R (R Z6843 u98 98) u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2957 50),(R Z7425 u85 85),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R Z352 u67 67),Z4868,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1420 32),Z6046,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,(R Z7000 u98 98),Z2227,Z2227⟩,⟨Z3150,(R Z7547 u118 118),Z3150,Z3150⟩⟩,⟨⟨Z616,Z4985,Z616,Z616⟩,⟨(R u32 Z1580 32),Z6338,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2344,(R Z7188 u74 74),Z2344,Z2344⟩,⟨Z3351,(R Z7702 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z773,Z5097,Z773,Z773⟩,⟨Z1873,Z6698,Z1873,Z1873⟩,⟨(R u113 Z2515 113),(R Z7309 u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z7843 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1218 32),Z5501,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2112,(R Z6891 u98 98),Z2112,Z2112⟩,⟨(R Z2998 u114 114),Z7460,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z403,Z4925,Z403,Z403⟩,⟨(R u96 Z1458 96),Z6114,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),(R Z7070 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3184,(R (R Z7634 u85 85) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z652,Z5005,Z652,Z652⟩,⟨(R u32 Z1635 32),Z6393,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2377 112),(R (R Z7229 u74 74) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3420,(R Z7729 u89 89),Z3420,Z3420⟩⟩,⟨⟨Z920,Z5141,Z920,Z920⟩,⟨Z1925,Z6746,Z1925,Z1925⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7339 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3741,(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R u116 (R u83 Z1022 83) 116),Z5213,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1993,(R Z6794 u85 85),Z1993,Z1993⟩,⟨(R (R Z2809 u51 51) u53 53),Z7362,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z291,Z4340,Z291,Z291⟩,⟨Z1316,Z5744,Z1316,Z1316⟩,⟨Z2165,(R Z6947 u85 85),Z2165,Z2165⟩,⟨(R Z3050 u115 115),(R Z7514 u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z518,Z4946,Z518,Z518⟩,⟨(R u32 Z1520 32),(R Z6198 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,(R (R Z7123 u89 89) u118 118),Z2305,Z2305⟩,⟨Z3261,(R Z7663 u85 85),Z3261,Z3261⟩⟩,⟨⟨Z693,Z5034,Z693,Z693⟩,⟨(R u50 Z1726 50),(R Z6530 u89 89),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u112 Z2430 112),(R (R Z7253 u74 74) u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3460,(R Z7753 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1105,Z5261,Z1105,Z1105⟩,⟨Z2024,(R Z6827 u85 85),Z2024,Z2024⟩,⟨(R Z2866 u52 52),(R Z7399 u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4802,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1376,Z5994,Z1376,Z1376⟩,⟨Z2205,(R Z6983 u89 89),Z2205,Z2205⟩,⟨Z3109,Z7532,Z3109,Z3109⟩⟩,⟨⟨(R Z562 u67 67),Z4971,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1558 96),Z6282,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2332,(R Z7164 u118 118),Z2332,Z2332⟩,⟨Z3323,(R Z7686 u85 85),Z3323,Z3323⟩⟩,⟨⟨Z741,Z5066,Z741,Z741⟩,⟨(R (R Z1815 u67 67) u115 115),Z6590,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R (R Z7283 u74 74) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3553,(R Z7789 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z184,Z3867,Z184,Z184⟩,⟨(R Z1173 u19 19),Z5306,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2070 112),(R Z6847 u98 98),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2965,(R (R Z7439 u89 89) u118 118),Z2965,Z2965⟩⟩,⟨⟨Z360,Z4908,Z360,Z360⟩,⟨(R u32 Z1430 32),(R Z6062 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2231,(R Z7011 u118 118),Z2231,Z2231⟩,⟨Z3154,Z7551,Z3154,Z3154⟩⟩,⟨⟨Z622,Z4992,Z622,Z622⟩,⟨(R u96 Z1600 96),(R Z6361 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,(R (R Z7203 u74 74) u85 85),Z2348,Z2348⟩,⟨Z3378,(R Z7708 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5106,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1899,(R Z6714 u74 74),Z1899,Z1899⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7313,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3619,(R Z7847 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z261,Z3885,Z261,Z261⟩,⟨(R u96 Z1235 96),Z5540,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2122,(R (R Z6905 u74 74) u85 85),Z2122,Z2122⟩,⟨Z3009,(R Z7480 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),Z4929,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1477,Z6134,Z1477,Z1477⟩,⟨(R u48 Z2254 48),(R Z7083 u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3206 u118 118),(R (R Z7639 u85 85) u89 89),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z657,Z5010,Z657,Z657⟩,⟨(R u96 Z1644 96),Z6400,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R (R Z7234 u74 74) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3427,(R Z7733 u98 98),Z3427,Z3427⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5145,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1934,(R Z6755 u74 74),Z1934,Z1934⟩,⟨(R u113 Z2724 113),(R (R Z7343 u89 89) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1028 116),Z5230,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2007,Z6798,Z2007,Z2007⟩,⟨Z2817,Z7368,Z2817,Z2817⟩⟩,⟨⟨Z295,Z4751,Z295,Z295⟩,⟨Z1333,Z5883,Z1333,Z1333⟩,⟨(R Z2185 u74 74),Z6951,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3056,(R Z7519 u89 89),Z3056,Z3056⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4950,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1530 32),(R (R Z6216 u74 74) u118 118),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,(R Z7130 u98 98),Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7668 u85 85) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z706,Z5044,Z706,Z706⟩,⟨(R u50 Z1731 50),(R (R Z6550 u98 98) u118 118),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u112 Z2434 112),(R Z7257 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3512,(R (R Z7762 u98 98) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3852,Z158,Z158⟩,⟨Z1138,Z5265,Z1138,Z1138⟩,⟨Z2028,(R Z6832 u89 89),Z2028,Z2028⟩,⟨(R u113 Z2921 113),Z7403,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z334,Z4850,Z334,Z334⟩,⟨(R u83 Z1395 83),Z6022,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2212,(R Z6991 u89 89),Z2212,Z2212⟩,⟨(R (R Z3127 u53 53) u57 57),Z7537,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z567,Z4976,Z567,Z567⟩,⟨Z1570,(R Z6302 u85 85),Z1570,Z1570⟩,⟨Z2336,(R (R Z7177 u74 74) u89 89),Z2336,Z2336⟩,⟨Z3327,(R (R Z7690 u89 89) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z761,Z5070,Z761,Z761⟩,⟨(R u116 Z1850 116),Z6614,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2477 112),(R Z7291 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3560,Z7796,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3871,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u83 Z1191 83),Z5368,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2076 112),Z6859,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2984,(R (R Z7448 u98 98) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z378,Z4912,Z378,Z378⟩,⟨(R u96 Z1444 96),Z6076,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,(R (R Z7042 u74 74) u89 89),Z2235,Z2235⟩,⟨Z3158,(R Z7560 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4996,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1604 96),Z6366,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z7207 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3388,(R Z7714 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5120,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1912,(R Z6721 u98 98),Z1912,Z1912⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7318,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3639,Z7851,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,⟨(R u96 Z1244 96),Z5601,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2134,(R Z6910 u74 74),Z2134,Z2134⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7501 u85 85) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z471,Z4933,Z471,Z471⟩,⟨Z1485,Z6158,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z7088,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,(R (R Z7644 u85 85) u98 98),Z3211,Z3211⟩⟩,⟨⟨Z666,Z5014,Z666,Z666⟩,⟨(R u96 Z1648 96),(R Z6462 u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,(R (R (R Z7238 u74 74) u89 89) u98 98),Z2401,Z2401⟩,⟨Z3436,(R Z7738 u98 98),Z3436,Z3436⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5160,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1954,(R Z6760 u74 74),Z1954,Z1954⟩,⟨(R u50 Z2747 50),(R Z7349 u89 89),(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5240,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2015,Z6804,Z2015,Z2015⟩,⟨Z2829,(R Z7378 u118 118),Z2829,Z2829⟩⟩,⟨⟨Z299,Z4760,Z299,Z299⟩,⟨(R Z1355 u89 89),Z5958,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2189,Z6957,Z2189,Z2189⟩,⟨(R u116 Z3080 116),(R Z7523 u98 98),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z541,Z4956,Z541,Z541⟩,⟨(R u32 Z1534 32),(R Z6228 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,(R Z7135 u98 98),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7672 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z723 u74 74),Z5058,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1770,(R Z6558 u98 98),Z1770,Z1770⟩,⟨(R u48 Z2457 48),(R Z7264 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3522,(R Z7766 u98 98),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3858,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5277,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u48 Z2041 48),(R Z6838 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z7408,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4858,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1409 u89 89),(R Z6035 u74 74),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,(R (R Z6996 u98 98) u118 118),Z2223,Z2223⟩,⟨Z3133,Z7542,Z3133,Z3133⟩⟩,⟨⟨Z600,Z4980,Z600,Z600⟩,⟨(R u32 Z1575 32),Z6318,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2340,(R Z7181 u74 74),Z2340,Z2340⟩,⟨Z3335,(R (R Z7695 u89 89) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z765,Z5078,Z765,Z765⟩,⟨(R u116 Z1863 116),(R Z6634 u118 118),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2482 112),(R Z7302 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3572,(R Z7810 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1203 32),Z5380,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6877 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2993 u114 114),(R Z7452 u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z383,Z4921,Z383,Z383⟩,⟨(R u96 Z1451 96),Z6094,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,(R Z7058 u98 98),Z2239,Z2239⟩,⟨Z3175,Z7564,Z3175,Z3175⟩⟩,⟨⟨Z646,Z5001,Z646,Z646⟩,⟨(R u96 Z1608 96),Z6375,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R Z7213 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3399,(R (R Z7724 u89 89) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z883,Z5133,Z883,Z883⟩,⟨Z1920,Z6734,Z1920,Z1920⟩,⟨(R u116 Z2673 116),(R Z7334 u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3647⟩⟩,⟨⟨⟨Z276,Z4092,Z276,Z276⟩,⟨(R (R Z1275 u9 9) u17 17),Z5658,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2144,(R Z6921 u89 89),Z2144,Z2144⟩,⟨Z3032,(R Z7505 u85 85),Z3032,Z3032⟩⟩,⟨⟨Z475,Z4938,Z475,Z475⟩,⟨Z1508,(R Z6174 u74 74),Z1508,Z1508⟩,⟨(R u112 Z2279 112),Z7093,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R (R Z7649 u85 85) u98 98),Z3234,Z3234⟩⟩,⟨⟨Z670,Z5018,Z670,Z670⟩,⟨(R u96 Z1653 96),(R Z6486 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3445,(R (R Z7743 u98 98) u118 118),Z3445,Z3445⟩⟩,⟨⟨Z989,Z5183,Z989,Z989⟩,⟨(R (R Z1973 u98 98) u118 118),Z6770,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u50 Z2753 50),(R Z7353 u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32510 ok32510)
