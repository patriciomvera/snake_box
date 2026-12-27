import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s19584 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9298239962830412316700) (lf 122889) (lf 122889)) (node (lf 138001394393259) (lf 1157559260223012968) (lf 138001394393259) (lf 138001394393259)) (lf 17114587343) (lf 3440961)) (node (node (lf 963870386419859607) (lf 7379481348182792060968) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 96718788214909369626001440) (lf 16778379278) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 68727060930605) (lf 3309941)) (node (node (lf 3691323431) (lf 9150548926545760272430) (lf 3691323431) (lf 3691323431)) (node (lf 5436465225) (lf 97867675353126) (lf 5436465225) (lf 5436465225)) (lf 69827109511223) (lf 8855337954478412857360)) (node (node (lf 11879686289) (lf 9298239994716249522262) (lf 11879686289) (lf 11879686289)) (node (lf 14564368537) (lf 135253487173706) (lf 14564368537) (lf 14564368537)) (lf 1056895) (lf 9371657643955939688476))) (node (node (node (lf 5167751197) (lf 6862972508620426952734) (lf 5167751197) (lf 5167751197)) (node (lf 4094124085) (lf 801731996492808200) (lf 4094124085) (lf 4094124085)) (lf 1826977) (lf 3359055)) (node (node (lf 120409073885339) (lf 7896107275837910876200) (lf 120409073885339) (lf 120409073885339)) (node (lf 1459212463857270853) (lf 135249997512726) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 69826572574827) (lf 3473789)) (node (node (lf 1400875) (lf 9371846809433940754486) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1125997774786412586) (lf 1728595) (lf 1728595)) (lf 66528440393833) (lf 8855139800492854706200)) (node (node (lf 134702591025331) (lf 9530515470) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610245066907) (lf 134156391448686) (lf 122610245066907) (lf 122610245066907)) (lf 3547567) (lf 7895990175650529263644))) (node (node (node (lf 1187857) (lf 7600896314765679738910) (lf 1187857) (lf 1187857)) (node (lf 12684992669) (lf 557064) (lf 12684992669) (lf 12684992669)) (lf 1958055) (lf 3391835)) (node (node (lf 52228882915351) (lf 9150548923247225389096) (lf 52228882915351) (lf 52228882915351)) (node (lf 1486246157188956235) (lf 134150754304026) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 140203773255855) (lf 5829873768000938803216)) (node (node (lf 130304812884139) (lf 8855419042361449857082) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443416787) (lf 1126030760135737386) (lf 16443416787) (lf 16443416787)) (lf 1144052860663316666) (lf 9297978751853001097240)) (node (node (lf 105015642841255) (lf 2105380) (lf 105015642841255) (lf 105015642841255)) (lf 6241869853) (lf 3522841) (lf 7896044218846057807900))) (node (node (node (lf 1237015) (lf 7896161313535881281566) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 9529753614) (lf 17114325179) (lf 17114325179)) (lf 136905372803273) (lf 3211625)) (node (node (lf 270365) (lf 8043618181331607306286) (lf 270365) (lf 270365)) (node (lf 129757137731789) (lf 11945787428) (lf 129757137731789) (lf 129757137731789)) (lf 68727597867093) (lf 7895963147455695224848)) (node (node (lf 105015105872015) (lf 9372026963314640552008) (lf 105015105872015) (lf 105015105872015)) (node (lf 1777753) (lf 1126029661160964146) (lf 1777753) (lf 1777753)) (lf 2089087) (lf 9372026936926361485336)) (node (node (lf 8120639529) (lf 13557047370) (lf 8120639529) (lf 8120639529)) (lf 6376087631) (lf 3326245) (lf 7896134290838605381660)))) (node (node (node (node (lf 319503) (lf 6715371534432717832222) (lf 319503) (lf 319503)) (node (lf 138001528610995) (lf 137455463571574) (lf 138001528610995) (lf 138001528610995)) (lf 778329) (lf 3547567)) (node (node (lf 10330573028833030774792) (lf 9150368779262130241576) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105535) (lf 91269531746326) (lf 2105535) (lf 2105535)) (lf 13429734148749316948012) (lf 3375481)) (node (node (lf 12282355879) (lf 9298239972726016966702) (lf 12282355879) (lf 12282355879)) (node (lf 5436448785) (lf 111061815083046) (lf 5436448785) (lf 5436448785)) (lf 1684415537855774774) (lf 9298086833846011674640)) (node (node (lf 16174686353) (lf 9372063014101892137072) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 130855977467986) (lf 1794139) (lf 1794139)) (lf 2105599) (lf 7600815248872875294748))) (node (node (node (lf 2080514063) (lf 8855220868584682405918) (lf 2080514063) (lf 2080514063)) (node (lf 4094074925) (lf 1098969576328445960) (lf 4094074925) (lf 4094074925)) (lf 1810593) (lf 3227987)) (node (node (lf 981886983952629915) (lf 9371864816135868874792) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 57729796874309) (lf 6272640667264605274138) (lf 57729796874309) (lf 57729796874309)) (lf 62129856700463) (lf 3383707)) (node (node (lf 1342130966965370923) (lf 8855392018564662329398) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 120410953392339) (lf 115460130095146) (lf 120410953392339) (lf 120410953392339)) (lf 136905775554793) (lf 7600770210677578252312)) (node (node (lf 16443187381) (lf 17248206870) (lf 16443187381) (lf 16443187381)) (node (lf 120410684874907) (lf 16779214964) (lf 120410684874907) (lf 120410684874907)) (lf 3244301) (lf 8043591149838238384156))) (node (node (node (lf 936845490254913678) (lf 9150422816960100646942) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341807) (lf 14093533192) (lf 4228341807) (lf 4228341807)) (lf 66528037642313) (lf 3440993)) (node (node (lf 86441664369572614550798358) (lf 9372026945722454507560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 13826097355) (lf 1126034057596928026) (lf 13826097355) (lf 13826097355)) (lf 111225898279995991998988336) (lf 7822122127965194256400)) (node (node (lf 1433647) (lf 7822347338732888768584) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 111062620389426) (lf 1761367) (lf 1761367)) (lf 68727329366109) (lf 7822320290746845429784)) (node (node (lf 135801968320663) (lf 17248337958) (lf 135801968320663) (lf 135801968320663)) (lf 8389369933) (lf 3391773) (lf 9297996768450533867548))) (node (node (node (lf 47832447000599) (lf 8043744273325080887326) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 8781397854696597929998) (lf 12819226783) (lf 12819226783)) (lf 1117024664621220008) (lf 3309933)) (node (node (lf 1319069) (lf 9150485876150976970798) (lf 1319069) (lf 1319069)) (node (lf 61028197556239) (lf 14093533220) (lf 61028197556239) (lf 61028197556239)) (lf 1675407238955171892) (lf 7895990169053459496976)) (node (node (lf 3288719401) (lf 9372081008709192351820) (lf 3288719401) (lf 3288719401)) (node (lf 5973401625) (lf 15838576708) (lf 5973401625) (lf 5973401625)) (lf 14093889002892771967038) (lf 6420178592157042720796)) (node (node (lf 16711622839) (lf 17248911468) (lf 16711622839) (lf 16711622839)) (lf 8523604055) (lf 3326251) (lf 7896161312436369653788)))) (node (node (node (node (lf 2751668233) (lf 7822176178857304195102) (lf 2751668233) (lf 2751668233)) (node (lf 102816351084699) (lf 801718802353078280) (lf 102816351084699) (lf 102816351084699)) (lf 761937) (lf 3293509)) (node (node (lf 972878685320454294) (lf 7822239234749645635624) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105533) (lf 97866601611286) (lf 2105533) (lf 2105533)) (lf 132507057627309) (lf 3506553)) (node (node (lf 57727112241189) (lf 9371846808334429126708) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027448525) (lf 130853024677926) (lf 14027448525) (lf 14027448525)) (lf 16712130775) (lf 9372026932528314974224)) (node (node (lf 168229171806259) (lf 1318920) (lf 168229171806259) (lf 168229171806259)) (node (lf 12765570287955625000986) (lf 130857453863016) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3187075) (lf 9297915703657241051164))) (node (node (node (lf 3154370575) (lf 6863008537417445982238) (lf 3154370575) (lf 3154370575)) (node (lf 8389107757) (lf 1044928579017981960) (lf 8389107757) (lf 8389107757)) (lf 2105553) (lf 3375445)) (node (node (lf 4093878299) (lf 9150512894450206359592) (lf 4093878299) (lf 4093878299)) (node (lf 127557846040777) (lf 97866870046746) (lf 127557846040777) (lf 127557846040777)) (lf 17114734831) (lf 3506559)) (node (node (lf 12483657899) (lf 9298239977124063477814) (lf 12483657899) (lf 12483657899)) (node (lf 1744981) (lf 134151828045866) (lf 1744981) (lf 1744981)) (lf 136905641107641) (lf 9371657641756916432920)) (node (node (lf 30239992635415) (lf 1071945232067444758) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 8781713139655863271498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3408145) (lf 8043600157037493141532))) (node (node (node (lf 1482905) (lf 7822320294045380313118) (lf 1482905) (lf 1482905)) (node (lf 4228309023) (lf 16375513096) (lf 4228309023) (lf 4228309023)) (lf 1621361844068098120) (lf 3539297)) (node (node (lf 122606218043535) (lf 9371864818334892130348) (lf 122606218043535) (lf 122606218043535)) (node (lf 59928551710789) (lf 909818389160312868) (lf 59928551710789) (lf 59928551710789)) (lf 132507057856721) (lf 6198817656675055681552)) (node (node (lf 97318524510375) (lf 7896161336625625464904) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609976631447) (lf 130853829984306) (lf 122609976631447) (lf 122609976631447)) (lf 14020102025498824769596) (lf 9298059816646293913624)) (node (node (lf 9076626847213796245654) (lf 11946696754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16980353243) (lf 3440927) (lf 7896107269240841109532))) (node (node (node (lf 5838921751) (lf 8855419026968287068190) (lf 5838921751) (lf 5838921751)) (node (lf 516145) (lf 9530015758) (lf 516145) (lf 516145)) (lf 7449960523) (lf 3408241)) (node (node (lf 1315079681447624741) (lf 8855364992568851546158) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 122609439694991) (lf 16375513124) (lf 122609439694991) (lf 122609439694991)) (lf 139104664330421) (lf 7379517363785671557136)) (node (node (lf 3288670225) (lf 9372026966613175435342) (lf 3288670225) (lf 3288670225)) (node (lf 8120901705) (lf 2048068) (lf 8120901705) (lf 8120901705)) (lf 140204578889919) (lf 7526983236581629083676)) (node (node (lf 16711622825) (lf 16510099574) (lf 16711622825) (lf 16711622825)) (lf 8523603999) (lf 3277107) (lf 8043744272225569259548)))) (node (node (node (node (lf 40134926016521) (lf 9297915704756752678942) (lf 40134926016521) (lf 40134926016521)) (node (lf 7010609527555859234970) (lf 10334978056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1827037) (lf 3162443)) (node (node (lf 50031738724379) (lf 9297978760649094119464) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 115458787917846) (lf 1450145) (lf 1450145)) (lf 131957301805228) (lf 3375485)) (node (node (lf 101166882300070) (lf 8043618185729653817398) (lf 101166882300070) (lf 101166882300070)) (node (lf 16174948557) (lf 9076707902657212792870) (lf 16174948557) (lf 16174948557)) (lf 17114783927) (lf 6862891440528599253016)) (node (node (lf 12483739827) (lf 141303619682312) (lf 12483739827) (lf 12483739827)) (node (lf 138003542139083) (lf 130857722298476) (lf 138003542139083) (lf 138003542139083)) (lf 3416479) (lf 9297933718055750565916))) (node (node (node (lf 113260302041231) (lf 8043600158137004769310) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107357) (lf 11945787400) (lf 12685107357) (lf 12685107357)) (lf 1958121) (lf 3490133)) (node (node (lf 990895282853224602) (lf 8855392010868080934952) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127557846040777) (lf 115459056353306) (lf 127557846040777) (lf 127557846040777)) (lf 140203907735727) (lf 7600743184681767469072)) (node (node (lf 59926403964965) (lf 8043681238323460374586) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308438262711230546) (lf 8781559999676346351658) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 139105067032763) (lf 9297915701458217795608)) (node (node (lf 93696104730989123407757334) (lf 10805788698) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 9003083080138081812562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3522833) (lf 7379535384781250838556))) (node (node (node (lf 1745053) (lf 9298059819944828796958) (lf 1745053) (lf 1745053)) (node (lf 8523341855) (lf 1071972167417741320) (lf 8523341855) (lf 8523341855)) (lf 16175145129) (lf 3260771)) (node (node (lf 8191210140627843104910) (lf 7379517380278345973806) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7315497029) (lf 11408850980) (lf 7315497029) (lf 7315497029)) (lf 9445818464107209818288) (lf 8043492064049366286352)) (node (node (lf 96218744414351) (lf 8855401035659521736776) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571222) (lf 8560199075189475590194) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 139105067245757) (lf 8855392002071987912728)) (node (node (lf 3825655833) (lf 2105412) (lf 3825655833) (lf 3825655833)) (lf 16980353229) (lf 3195173) (lf 9371846795140289593372))) (node (node (node (lf 118209782210711) (lf 9298239963929923944478) (lf 118209782210711) (lf 118209782210711)) (node (lf 466993) (lf 129751902421006) (lf 466993) (lf 466993)) (lf 68726792478797) (lf 3506545)) (node (node (lf 160532187676709) (lf 8855392014166615818286) (lf 160532187676709) (lf 160532187676709)) (node (lf 1071978771065200782) (lf 765703200681836582) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 138554908508340) (lf 7600959357463881646096)) (node (node (lf 11879702697) (lf 9371909876321398472788) (lf 11879702697) (lf 11879702697)) (node (lf 16711885015) (lf 127556905664586) (lf 16711885015) (lf 16711885015)) (lf 9445881521099733975230) (lf 8043492070646436053020)) (node (node (lf 103916399648939) (lf 2048129) (lf 103916399648939) (lf 103916399648939)) (lf 14967070879) (lf 3424567) (lf 8855419025868775440412))))) (node (node (node (node (node (lf 188425) (lf 9372026939125384740892) (lf 188425) (lf 188425)) (node (lf 138001394393243) (lf 137454524047464) (lf 138001394393243) (lf 138001394393243)) (lf 14966972575) (lf 3473729)) (node (node (lf 117659959279767) (lf 7822203205952626606120) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564857) (lf 84672461881366) (lf 1564857) (lf 1564857)) (lf 62129722466349) (lf 3211639)) (node (node (lf 100617059377319) (lf 9298122879135705120814) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965263) (lf 7453286337776762372134) (lf 7583965263) (lf 7583965263)) (lf 66528440148023) (lf 9298059812248247402512)) (node (node (lf 16174686381) (lf 9372026971011221946454) (lf 16174686381) (lf 16174686381)) (node (lf 16711885001) (lf 16778870858) (lf 16711885001) (lf 16711885001)) (lf 1056893) (lf 6715371533333206204444))) (node (node (node (lf 147339658756112) (lf 7379481342685233922078) (lf 147339658756112) (lf 147339658756112)) (node (lf 4094124077) (lf 11140382728) (lf 4094124077) (lf 4094124077)) (lf 1810649) (lf 3457359)) (node (node (lf 120409073901723) (lf 8855337967672552390696) (lf 120409073901723) (lf 120409073901723)) (node (lf 178125984563269) (lf 16778444822) (lf 178125984563269) (lf 178125984563269)) (lf 62129856929839) (lf 3506557)) (node (node (lf 1342104577880981547) (lf 9371864823832450269238) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 185823237144659) (lf 11409063978) (lf 185823237144659) (lf 185823237144659)) (lf 113643749955258445950812216) (lf 6198817661073102192664)) (node (node (lf 12685058227) (lf 17248141326) (lf 12685058227) (lf 12685058227)) (node (lf 138003676356811) (lf 135255903092846) (lf 138003676356811) (lf 138003676356811)) (lf 3358983) (lf 8043564128240474112028))) (node (node (node (lf 3288473609) (lf 7896044219945569435678) (lf 3288473609) (lf 3288473609)) (node (lf 16980091053) (lf 127550328700936) (lf 16980091053) (lf 16980091053)) (lf 2023591) (lf 3318163)) (node (node (lf 34636696870927) (lf 9298122875837170237480) (lf 34636696870927) (lf 34636696870927)) (node (lf 1486246157188972619) (lf 135250265948186) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1144046262788145326) (lf 6198808649475800924176)) (node (node (lf 103365905588394) (lf 9150566947541339553850) (lf 103365905588394) (lf 103365905588394)) (node (lf 16443449557) (lf 1126034058670669866) (lf 16443449557) (lf 16443449557)) (lf 138555311210682) (lf 9371765728147973521432)) (node (node (lf 105015642841239) (lf 141302814277668) (lf 105015642841239) (lf 105015642841239)) (lf 6241820749) (lf 3244315) (lf 8043618171436002656284))) (node (node (node (lf 2080579607) (lf 8043735266125826129950) (lf 2080579607) (lf 2080579607)) (node (lf 12819292335) (lf 1071934784022020110) (lf 12819292335) (lf 12819292335)) (lf 136905372803241) (lf 3309929)) (node (node (lf 270361) (lf 7600959373956556062766) (lf 270361) (lf 270361)) (node (lf 1695823) (lf 1044932977064558628) (lf 1695823) (lf 1695823)) (lf 68727597867061) (lf 8855193839290336739344)) (node (node (lf 8781505959783715651726) (lf 9372062992111659581512) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401685) (lf 13556596804) (lf 5973401685) (lf 5973401685)) (lf 69826975227999) (lf 9372062965723380514840)) (node (node (lf 8120639513) (lf 17248632906) (lf 8120639513) (lf 8120639513)) (lf 8523604059) (lf 3522857) (lf 8043708243428550230044)))) (node (node (node (node (lf 319511) (lf 6862945487022662680606) (lf 319511) (lf 319511)) (node (lf 105015911211163) (lf 675618010907656200) (lf 105015911211163) (lf 105015911211163)) (lf 778321) (lf 3178821)) (node (node (lf 12416393367) (lf 9297942731852075089960) (lf 12416393367) (lf 12416393367)) (node (lf 1548473) (lf 93468555034646) (lf 1548473) (lf 1548473)) (lf 13429788191944845393964) (lf 3408249)) (node (node (lf 100067236446375) (lf 9372062977818008420398) (lf 100067236446375) (lf 100067236446375)) (node (lf 7583965257) (lf 115459861659686) (lf 7583965257) (lf 7583965257)) (lf 17114800375) (lf 8855391997673941401616)) (node (node (lf 1466419) (lf 9372081028500401651824) (lf 1466419) (lf 1466419)) (node (lf 52232909905995) (lf 134154512400466) (lf 52232909905995) (lf 52232909905995)) (lf 2105597) (lf 7822176177757792567324))) (node (node (node (lf 25840603766799) (lf 9297942726354516951070) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 801734195516096520) (lf 4094074909) (lf 4094074909)) (lf 1777873) (lf 3277139)) (node (node (lf 119859250954395) (lf 7822347321140702724136) (lf 119859250954395) (lf 119859250954395)) (node (lf 57730333745221) (lf 91269800181786) (lf 57730333745221) (lf 57730333745221)) (lf 69826438324271) (lf 3408255)) (node (node (lf 102816082665643) (lf 9298113876334496874550) (lf 102816082665643) (lf 102816082665643)) (node (lf 14363033811) (lf 127554758180906) (lf 14363033811) (lf 14363033811)) (lf 136905775554777) (lf 7822131139562495524888)) (node (node (lf 16443220149) (lf 1044923634303172630) (lf 16443220149) (lf 16443220149)) (node (lf 138003407855771) (lf 16779231350) (lf 138003407855771) (lf 138003407855771)) (lf 3293453) (lf 6863008536317934354460))) (node (node (node (lf 114361021759633) (lf 9297996769550045495326) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228341791) (lf 15570108424) (lf 4228341791) (lf 4228341791)) (lf 66528037642281) (lf 3473761)) (node (node (lf 86441664369572614550765582) (lf 9372062974519473537064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14631403723) (lf 801731996492808228) (lf 14631403723) (lf 14631403723)) (lf 111225898279995991730552880) (lf 8043483056850111528976)) (node (node (lf 61026049810471) (lf 8855365006862502707272) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 115460666966066) (lf 65426781003799) (lf 65426781003799)) (lf 68727329366077) (lf 7896107267041817853976)) (node (node (lf 7010591510958326464662) (lf 11409825834) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369885) (lf 3440925) (lf 9371783744745506291740))) (node (node (node (lf 3691241495) (lf 8855401012569777553438) (lf 3691241495) (lf 3691241495)) (node (lf 17114325167) (lf 9076545759876487626766) (lf 17114325167) (lf 17114325167)) (lf 7449976939) (lf 3244399)) (node (node (lf 1319065) (lf 9298059828740921819182) (lf 1319065) (lf 1319065)) (node (lf 100949364644900102929465358) (lf 15570108452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104933028053) (lf 8855220860888101011472)) (node (node (lf 3288719377) (lf 8855392031758801862734) (lf 3288719377) (lf 3288719377)) (node (lf 5973385289) (lf 15972810820) (lf 5973385289) (lf 5973385289)) (lf 115457138711701987074490430) (lf 6715326497336932417564)) (node (node (lf 12416622761) (lf 17248927854) (lf 12416622761) (lf 12416622761)) (lf 6376054815) (lf 3162419) (lf 8043735265026314502172)))) (node (node (node (node (lf 4899282953) (lf 7895963155152276619294) (lf 4899282953) (lf 4899282953)) (node (lf 138001260109995) (lf 9529573384) (lf 138001260109995) (lf 138001260109995)) (lf 1056849) (lf 3342661)) (node (node (lf 1269787) (lf 7896026211044618059816) (lf 1269787) (lf 1269787)) (node (lf 1515697) (lf 7453286328980669349910) (lf 1515697) (lf 1515697)) (lf 139104127393965) (lf 3539321)) (node (node (lf 57727112241161) (lf 9371864822732938641460) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948559) (lf 134151559610406) (lf 16174948559) (lf 16174948559)) (lf 16712130743) (lf 9372062961325334003728)) (node (node (lf 102816619602099) (lf 2105352) (lf 102816619602099) (lf 102816619602099)) (node (lf 12765570287955624935450) (lf 134155988795496) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3252619) (lf 9371702679952213475356))) (node (node (node (lf 43433863667727) (lf 7379517371482252951582) (lf 43433863667727) (lf 43433863667727)) (node (lf 8389107741) (lf 1062942977795899400) (lf 8389107741) (lf 8389107741)) (lf 1712289) (lf 3391829)) (node (node (lf 6241361947) (lf 9298086847040151207976) (lf 6241361947) (lf 6241361947)) (node (lf 14497218761) (lf 10335322138) (lf 14497218761) (lf 14497218761)) (lf 16175194319) (lf 3539327)) (node (node (lf 12483674283) (lf 9372026953419035902006) (lf 12483674283) (lf 12483674283)) (node (lf 48933972369477) (lf 135251339690026) (lf 48933972369477) (lf 48933972369477)) (lf 9445854497302812229816) (lf 6715371531134182948888)) (node (node (lf 65424633258023) (lf 1098966829831716886) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 9003083075740035301450) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3440913) (lf 8855256896282189807644))) (node (node (node (lf 1745049) (lf 7896107270340352737310) (lf 1745049) (lf 1745049)) (node (lf 8523341879) (lf 16509747208) (lf 8523341879) (lf 8523341879)) (lf 1621357445551554600) (lf 3162467)) (node (node (lf 122608365592719) (lf 7896161321232462676012) (lf 122608365592719) (lf 122608365592719)) (node (lf 5167996997) (lf 945847186716147748) (lf 5167996997) (lf 5167996997)) (lf 132507057856689) (lf 6862900443329807499280)) (node (node (lf 97318524510351) (lf 8855392028460266979400) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804116164759) (lf 134152364916786) (lf 135804116164759) (lf 135804116164759)) (lf 14020102025498287898684) (lf 7822347312344609701912)) (node (node (lf 9076653869361651826838) (lf 17248436274) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853149) (lf 3490079) (lf 8043681221830785957916))) (node (node (node (lf 100615985504407) (lf 9150566932148176764958) (lf 100615985504407) (lf 100615985504407)) (node (lf 516129) (lf 111060204470286) (lf 516129) (lf 516129)) (lf 7449960491) (lf 3441009)) (node (node (lf 1315079681447624741) (lf 9150512897748741242926) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 131405532717199) (lf 16509747236) (lf 131405532717199) (lf 131405532717199)) (lf 138555110105300) (lf 9297978747454954586128)) (node (node (lf 7583703081) (lf 9372062995410194464846) (lf 7583703081) (lf 7583703081)) (node (lf 5973286937) (lf 137452510068804) (lf 5973286937) (lf 5973286937)) (lf 140204578824415) (lf 7600770212876601507868)) (node (node (lf 16711622809) (lf 17248993398) (lf 16711622809) (lf 16711622809)) (lf 14967070935) (lf 3309875) (lf 8855401011470265925660)))) (node (node (node (node (lf 40134926082057) (lf 6862963501421172195358) (lf 40134926082057) (lf 40134926082057)) (node (lf 9224227824150620029098) (lf 1044919782924828680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1827033) (lf 3244363)) (node (node (lf 50031738740763) (lf 9371765736944066543656) (lf 50031738740763) (lf 50031738740763)) (node (lf 2105521) (lf 127553416003606) (lf 2105521) (lf 2105521)) (lf 138554371571884) (lf 3391869)) (node (node (lf 1044936280432255142) (lf 8855337975369133785142) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027432081) (lf 9076870032243798425638) (lf 14027432081) (lf 14027432081)) (lf 140204310192311) (lf 7822122132363240767512)) (node (node (lf 1482805) (lf 16778534920) (lf 1482805) (lf 1482805)) (node (lf 121510733373595) (lf 134156257230956) (lf 121510733373595) (lf 121510733373595)) (lf 3449251) (lf 6862972507520915324956))) (node (node (node (lf 113261375783055) (lf 9297978755151535980574) (lf 113261375783055) (lf 113261375783055)) (node (lf 16980091067) (lf 909824986230177800) (lf 16980091067) (lf 16980091067)) (lf 2023657) (lf 3539285)) (node (node (lf 1302559) (lf 9298113868637915480104) (lf 1302559) (lf 1302559)) (node (lf 127557846040777) (lf 127553684439066) (lf 127557846040777) (lf 127557846040777)) (lf 132507191861423) (lf 7822104113566684741648)) (node (node (lf 7315234859) (lf 8043699252721969889338) (lf 7315234859) (lf 7315234859)) (node (lf 12544308438262711230532) (lf 8781713122063677227050) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 140204578660539) (lf 7379517368183718068248)) (node (node (lf 101717107957927) (lf 1157559254988521498) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 1126030764564922476) (lf 6241869909) (lf 6241869909)) (lf 3408153) (lf 7527109337371195686940))) (node (node (node (lf 14295670941) (lf 8043699237328807100446) (lf 14295670941) (lf 14295670941)) (node (lf 12819325111) (lf 1098993765584617480) (lf 12819325111) (lf 12819325111)) (lf 16712016073) (lf 3309923)) (node (node (lf 8191210140627843072142) (lf 7896026214343152943150) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 130306155323595) (lf 909820588183601188) (lf 130306155323595) (lf 130306155323595)) (lf 9445818464106941382832) (lf 9297870661063897497616)) (node (node (lf 131403384971431) (lf 9150548940839411433544) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108004270019068054) (lf 8707773027779420438578) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 9445872513900345000124) (lf 9298113859841822457880)) (node (node (lf 3825639449) (lf 141302814277700) (lf 3825639449) (lf 3825639449)) (lf 14832738461) (lf 3227941) (lf 8043699236229295472668))) (node (node (node (lf 100066162573463) (lf 9372026940224896368670) (lf 100066162573463) (lf 100066162573463)) (node (lf 1056825) (lf 130851414065166) (lf 1056825) (lf 1056825)) (lf 68726792478765) (lf 3539313)) (node (node (lf 1368103) (lf 9298113871936450363438) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 93469628776486) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1135043461982617780) (lf 7822320286348798918672)) (node (node (lf 11879702673) (lf 9298239993616737894484) (lf 11879702673) (lf 11879702673)) (node (lf 14564384921) (lf 129755928952906) (lf 14564384921) (lf 14564384921)) (lf 9445881521099197104318) (lf 8855148809891132719132)) (node (node (lf 103916399648923) (lf 2105594) (lf 103916399648923) (lf 103916399648923)) (lf 14967038159) (lf 3350935) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 319497) (lf 9372080982320913285148) (lf 319497) (lf 319497)) (node (lf 105015911276715) (lf 137454792482924) (lf 105015911276715) (lf 105015911276715)) (lf 17114587295) (lf 3506497)) (node (node (lf 10330573028833030774806) (lf 7895990182247599030312) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564849) (lf 1125984579304505366) (lf 1564849) (lf 1564849)) (lf 68726792233005) (lf 3252619)) (node (node (lf 11745435815) (lf 9371909855430677545006) (lf 11745435815) (lf 11745435815)) (node (lf 5436465169) (lf 8560090982201348735014) (lf 5436465169) (lf 5436465169)) (lf 69826975031351) (lf 9371864802941729341456)) (node (node (lf 11879653521) (lf 9372081014206750490710) (lf 11879653521) (lf 11879653521)) (node (lf 16711884953) (lf 127557442535506) (lf 16711884953) (lf 16711884953)) (lf 1056889) (lf 6862945485923151052828))) (node (node (node (lf 147339658756124) (lf 7895990176750040891422) (lf 147339658756124) (lf 147339658756124)) (node (lf 4094124061) (lf 909818389160312840) (lf 4094124061) (lf 4094124061)) (lf 1810641) (lf 3162451)) (node (node (lf 102265185861787) (lf 9298059825442386935848) (lf 102265185861787) (lf 102265185861787)) (node (lf 178126521434181) (lf 1126034057328492566) (lf 178126521434181) (lf 178126521434181)) (lf 69826572574799) (lf 3539325)) (node (node (lf 1342130966160048171) (lf 9298086854736732602422) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 185823505580115) (lf 137450362535978) (lf 185823505580115) (lf 185823505580115)) (lf 113643749955258445145505848) (lf 6862900447727854010392)) (node (node (lf 134702859460787) (lf 1044923633766301710) (lf 134702859460787) (lf 134702859460787)) (node (lf 138003676356763) (lf 16779165806) (lf 138003676356763) (lf 138003676356763)) (lf 3383707) (lf 9297942725255005323292))) (node (node (node (lf 82209907429036952849072136) (lf 8043618172535514284062) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564735) (lf 130849266237448) (lf 1564735) (lf 1564735)) (lf 135255904026790) (lf 3375457)) (node (node (lf 52228882915343) (lf 9371909852132142661672) (lf 52228882915343) (lf 52228882915343)) (node (lf 120410416455883) (lf 16778477594) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 6862891436130552741904)) (node (node (lf 1062952877965025450) (lf 9298140900131284402234) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16443482325) (lf 11945934898) (lf 16443482325) (lf 16443482325)) (lf 139654822838458) (lf 8043618169236979400728)) (node (node (lf 100617327796375) (lf 141303082745892) (lf 100617327796375) (lf 100617327796375)) (lf 8389369941) (lf 3293467) (lf 8855274910680699322396))) (node (node (node (lf 30238650343447) (lf 8855392005370522796062) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 747675608032788494) (lf 12819292319) (lf 12819292319)) (lf 132506789159081) (lf 3178861)) (node (node (lf 270353) (lf 7822320302841473335342) (lf 270353) (lf 270353)) (node (lf 61028331806795) (lf 557092) (lf 61028331806795) (lf 61028331806795)) (lf 68727329169461) (lf 9297915697060171284496)) (node (node (lf 8781505959783715618958) (lf 9372026965513663807564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5973401673) (lf 14093533252) (lf 5973401673) (lf 5973401673)) (lf 14093889002893308969022) (lf 6198817663272125448220)) (node (node (lf 12416639157) (lf 17248698450) (lf 12416639157) (lf 12416639157)) (lf 6376087583) (lf 3244331) (lf 8855364982673246896156)))) (node (node (node (node (lf 1179963994568507400) (lf 7379454321087469649950) (lf 1179963994568507400) (lf 1179963994568507400)) (node (lf 138001528610987) (lf 693632409685573640) (lf 138001528610987) (lf 138001528610987)) (lf 778273) (lf 3227973)) (node (node (lf 14563877015) (lf 9371729708147047514152) (lf 14563877015) (lf 14563877015)) (node (lf 1548465) (lf 7453250300183650320406) (lf 1548465) (lf 1548465)) (lf 139104396091597) (lf 3424633)) (node (node (lf 1384489) (lf 9371765743541136310324) (lf 1384489) (lf 1384489)) (node (lf 5436416017) (lf 127554489745446) (lf 5436416017) (lf 5436416017)) (lf 140204444672215) (lf 9298113855443775946768)) (node (node (lf 168228903354419) (lf 134151224172660) (lf 168228903354419) (lf 168228903354419)) (node (lf 50033349713947) (lf 16778936402) (lf 50033349713947) (lf 50033349713947)) (lf 2105593) (lf 7895963154052764991516))) (node (node (node (lf 43432789811215) (lf 9371729702649489375262) (lf 43432789811215) (lf 43432789811215)) (node (lf 8389107765) (lf 93463052107784) (lf 8389107765) (lf 8389107765)) (lf 2105561) (lf 3293523)) (node (node (lf 119859250970779) (lf 7896134297435675148328) (lf 119859250970779) (lf 119859250970779)) (node (lf 57729259970569) (lf 93468823470106) (lf 57729259970569) (lf 57729259970569)) (lf 69826438094895) (lf 3441023)) (node (node (lf 102266259734699) (lf 9371900852629469298742) (lf 102266259734699) (lf 102266259734699)) (node (lf 14631469267) (lf 129753781469226) (lf 14631469267) (lf 14631469267)) (lf 136905641238745) (lf 8043492068447412797464)) (node (node (lf 1098981675520925874) (lf 1157552657650221078) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 138003407790235) (lf 8707809069770579001418) (lf 138003407790235) (lf 138003407790235)) (lf 3326221) (lf 7822239228152575868956))) (node (node (node (lf 1286297) (lf 9371783745845017919518) (lf 1286297) (lf 1286297)) (node (lf 8523341883) (lf 15838576648) (lf 8523341883) (lf 8523341883)) (lf 62129453998121) (lf 3490145)) (node (node (lf 87421577519247) (lf 9372080988917983051816) (lf 87421577519247) (lf 87421577519247)) (node (lf 14631420107) (lf 91264028819492) (lf 14631420107) (lf 14631420107)) (lf 111225898279994892218925104) (lf 8855139796094808195088)) (node (node (lf 61026049810447) (lf 9150512912042392404040) (lf 61026049810447) (lf 61026049810447)) (node (lf 12618104422856315822102) (lf 127555295051826) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 14020102025498824900700) (lf 8855337958876459368472)) (node (node (lf 9076653869361651925158) (lf 17248370730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14832853205) (lf 3490077) (lf 7600959364060951412764))) (node (node (node (lf 5838725143) (lf 9298122870339612098590) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 93468018163726) (lf 17114325151) (lf 17114325151)) (lf 7315742795) (lf 3285391)) (node (node (lf 1319057) (lf 9371846805035894243374) (lf 1319057) (lf 1319057)) (node (lf 12322920488879407095822) (lf 15838576676) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 139104933028021) (lf 9297942718657935556624)) (node (node (lf 7583703087) (lf 9150666037728258162766) (lf 7583703087) (lf 7583703087)) (node (lf 8120901717) (lf 16375513156) (lf 8120901717) (lf 8120901717)) (lf 140204578889967) (lf 6862900449926877265948)) (node (node (lf 12416622745) (lf 16375619700) (lf 12416622745) (lf 12416622745)) (lf 8523604047) (lf 3195187) (lf 8855392004271011168284)))) (node (node (node (node (lf 22541666230281) (lf 8043537107742221467678) (lf 22541666230281) (lf 22541666230281)) (node (lf 138001260109979) (lf 945833992576417800) (lf 138001260109979) (lf 138001260109979)) (lf 663585) (lf 3490121)) (node (node (lf 32437673631771) (lf 8855256902879259574312) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515681) (lf 10066886678) (lf 1515681) (lf 1515681)) (lf 138554573168844) (lf 3187075)) (node (node (lf 57727112224777) (lf 9372026952319524274228) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 135251071254566) (lf 14027448465) (lf 14027448465)) (lf 136905775308983) (lf 5829873772398985314328)) (node (node (lf 12215287987) (lf 141302814277640) (lf 12215287987) (lf 12215287987)) (node (lf 121510733439179) (lf 135255500439656) (lf 121510733439179) (lf 121510733439179)) (lf 3318163) (lf 6862963500321660567580))) (node (node (node (lf 113811198828687) (lf 7600878300367170224158) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685107381) (lf 1098971775351734280) (lf 12685107381) (lf 12685107381)) (lf 9445732885817342951584) (lf 3424597)) (node (node (lf 10478164998020239958042) (lf 9371873823335123632168) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15570960585) (lf 137449288794138) (lf 15570960585) (lf 15570960585)) (lf 16175194287) (lf 5756068777307456864272)) (node (node (lf 1417261) (lf 9372062982216054931510) (lf 1417261) (lf 1417261)) (node (lf 51132995625029) (lf 16778608682) (lf 51132995625029) (lf 51132995625029)) (lf 9445854497302006923448) (lf 7895963151853741735960)) (node (node (lf 65424633258007) (lf 137449759227926) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 8781713144053909782610) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3457297) (lf 9297978754052024352796))) (node (node (node (lf 14295670937) (lf 8043681222930297585694) (lf 14295670937) (lf 14295670937)) (node (lf 4228243487) (lf 2048008) (lf 4228243487) (lf 4228243487)) (lf 1621361843598065704) (lf 3195235)) (node (node (lf 7010483411371519295630) (lf 9372026947921477763116) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7315497035) (lf 1071947978161569828) (lf 7315497035) (lf 7315497035)) (lf 132507057660081) (lf 7379409277394614468624)) (node (node (lf 97318524477583) (lf 9298113886230101524552) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108007568621101266) (lf 135251876560946) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 114852675792886373586534460) (lf 8855364980474223640600)) (node (node (lf 9076653868811560468630) (lf 557089) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832804045) (lf 3522847) (lf 8855337961075482624028))) (node (node (node (lf 118208171548823) (lf 9298140884738121613342) (lf 118208171548823) (lf 118208171548823)) (node (lf 499761) (lf 115458251046926) (lf 499761) (lf 499761)) (lf 7181262891) (lf 3457393)) (node (node (lf 160531650773029) (lf 9298086850338686091310) (lf 160531650773029) (lf 160531650773029)) (node (lf 1071978771065200842) (lf 2048036) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 138555110105268) (lf 9371765723749927010320)) (node (node (lf 7583703057) (lf 8855401042256591503444) (lf 7583703057) (lf 7583703057)) (node (lf 8120901657) (lf 137454792048708) (lf 8120901657) (lf 8120901657)) (lf 140204578824383) (lf 7822131141761518780444)) (node (node (lf 1531963) (lf 2048033) (lf 1531963) (lf 1531963)) (lf 14967070927) (lf 3326259) (lf 9298122869240100470812)))) (node (node (node (node (lf 3020136465) (lf 8043555122140730982430) (lf 3020136465) (lf 3020136465)) (node (lf 9224227824150620029082) (lf 91262015537160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1827025) (lf 3293515)) (node (node (lf 1270064576834273307) (lf 8043618178033072422952) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 2105505) (lf 130851950936086) (lf 2105505) (lf 2105505)) (lf 1135039063399170220) (lf 3416479)) (node (node (lf 1044936280432255142) (lf 9150485880549023481910) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 16174948553) (lf 97867943788586) (lf 16174948553) (lf 16174948553)) (lf 16577650871) (lf 7895909108658213191704)) (node (node (lf 64324987412517) (lf 9529729038) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139035) (lf 135255768875116) (lf 138003542139035) (lf 138003542139035)) (lf 3482023) (lf 7600842270470639566876))) (node (node (node (lf 927837191354318991) (lf 7379535385880762466334) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058221) (lf 1044932977064558600) (lf 12685058221) (lf 12685058221)) (lf 1908903) (lf 3424599)) (node (node (lf 17044242358287) (lf 9371900844932887904296) (lf 17044242358287) (lf 17044242358287)) (node (lf 1663051) (lf 129752707727386) (lf 1663051) (lf 1663051)) (lf 17114718415) (lf 7895891089861657165840)) (node (node (lf 7315234853) (lf 8043708259921224646714) (lf 7315234853) (lf 7315234853)) (node (lf 134704738771155) (lf 1126029660624093226) (lf 134704738771155) (lf 134704738771155)) (lf 139654890217690) (lf 7600878297068635340824)) (node (node (lf 101717107957911) (lf 141304022646810) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 1126034063234072686) (lf 6241869901) (lf 6241869901)) (lf 3424537) (lf 7600896313666168111132))) (node (node (node (lf 1745077) (lf 7896134291938117009438) (lf 1745077) (lf 1745077)) (node (lf 12819325103) (lf 82472901722126) (lf 12819325103) (lf 12819325103)) (lf 16712016041) (lf 3342691)) (node (node (lf 1318945) (lf 9150404811357684154414) (lf 1318945) (lf 1318945)) (node (lf 130306960629963) (lf 945849385739436068) (lf 130306960629963) (lf 130306960629963)) (lf 9445818463007429755056) (lf 7379454313390888255504)) (node (node (lf 105015105904783) (lf 9298122893429356281928) (lf 105015105904783) (lf 105015105904783)) (node (lf 1108007568621101206) (lf 8781560004074392862770) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 9445872513899808129212) (lf 8855401009271242670104)) (node (node (lf 8120639541) (lf 13556596769) (lf 8120639541) (lf 8120639541)) (lf 1826911) (lf 3260709) (lf 9371864809538799108124))) (node (node (node (lf 117658348617879) (lf 9372080983420424912926) (lf 117658348617879) (lf 117658348617879)) (node (lf 401441) (lf 134149948997646) (lf 401441) (lf 401441)) (lf 59930564993069) (lf 3178869)) (node (node (lf 30239724216359) (lf 9371900848231422787630) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712209) (lf 7748398214159633039398) (lf 1712209) (lf 1712209)) (lf 2023543) (lf 7896107262643771342864)) (node (node (lf 16174686383) (lf 9372026969911710318676) (lf 16174686383) (lf 16174686383)) (node (lf 14564368585) (lf 130855440597066) (lf 14564368585) (lf 14564368585)) (lf 9445881518900173848766) (lf 9150296715071022415900)) (node (node (lf 138001394393267) (lf 1157552661676752978) (lf 138001394393267) (lf 138001394393267)) (lf 17114587351) (lf 3375425) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 188431) (lf 6420223629252828135454) (lf 188431) (lf 188431)) (node (lf 105015911276699) (lf 137454926700654) (lf 105015911276699) (lf 105015911276699)) (lf 778333) (lf 3522881)) (node (node (lf 84628054252200188107210760) (lf 8855220874082240544808) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564833) (lf 10066624534) (lf 1564833) (lf 1564833)) (lf 13429788193594314408012) (lf 3309943)) (node (node (lf 12282306727) (lf 9150666020136072118318) (lf 12282306727) (lf 12282306727)) (node (lf 5436448841) (lf 11140628518) (lf 5436448841) (lf 5436448841)) (lf 1684412239320891446) (lf 7896134284241535614992)) (node (node (lf 16174686377) (lf 9372026973210245202010) (lf 16174686377) (lf 16174686377)) (node (lf 9150562459341049888920) (lf 129756465823826) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 1056881) (lf 7379454319987958022172))) (node (node (node (lf 1171471) (lf 8043564129339985739806) (lf 1171471) (lf 1171471)) (node (lf 8389107771) (lf 1062940778772611080) (lf 8389107771) (lf 8389107771)) (lf 2105565) (lf 3195219)) (node (node (lf 119857371906203) (lf 9371846801737359360040) (lf 119857371906203) (lf 119857371906203)) (node (lf 178126521466949) (lf 10335059994) (lf 178126521466949) (lf 178126521466949)) (lf 69826572574767) (lf 3359103)) (node (node (lf 1342130966965354539) (lf 7896161326730020814902) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 185823505596499) (lf 111062083518506) (lf 185823505596499) (lf 185823505596499)) (lf 113643749955257345633878072) (lf 7379409281792660979736)) (node (node (lf 16443154611) (lf 10805755926) (lf 16443154611) (lf 16443154611)) (node (lf 138003407855819) (lf 135256305746036) (lf 138003407855819) (lf 138003407855819)) (lf 3178765) (lf 6862999529118679597084))) (node (node (node (lf 936845490254913678) (lf 8855274911780210950174) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228341815) (lf 13556596744) (lf 4228341815) (lf 4228341815)) (lf 1908841) (lf 3408225)) (node (node (lf 52231030431771) (lf 9298239969427482083368) (lf 52231030431771) (lf 52231030431771)) (node (lf 119860593524939) (lf 1126029659550351386) (lf 119860593524939) (lf 119860593524939)) (lf 62129856946281) (lf 7379400270195359711248)) (node (node (lf 129754989985965) (lf 9371927876426256826426) (lf 129754989985965) (lf 129754989985965)) (node (lf 1098999269854716114) (lf 137450899406898) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 2072701) (lf 7600959361861928157208)) (node (node (lf 105015642742935) (lf 11141390374) (lf 105015642742935) (lf 105015642742935)) (lf 6241820701) (lf 3375389) (lf 9150422815860589019164))) (node (node (node (lf 47830836387863) (lf 9298113863140357341214) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 91268994875406) (lf 17114325175) (lf 17114325175)) (lf 136904835670185) (lf 3244397)) (node (node (lf 1319071) (lf 8855337970971087274030) (lf 1319071) (lf 1319071)) (node (lf 61029271330891) (lf 13556596772) (lf 61029271330891) (lf 61029271330891)) (lf 1675405039931916340) (lf 7379481334988652527632)) (node (node (lf 1450033) (lf 9372062994310682837068) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 15570108484) (lf 8120901719) (lf 8120901719)) (lf 14093889002893308837950) (lf 6346391615862070296604)) (node (node (lf 12416639145) (lf 17248878696) (lf 12416639145) (lf 12416639145)) (lf 6376054863) (lf 3309867) (lf 9298086840443081441308)))) (node (node (node (node (lf 1677860873) (lf 7600815249972386922526) (lf 1677860873) (lf 1677860873)) (node (lf 138001528610971) (lf 747675606019325960) (lf 138001528610971) (lf 138001528610971)) (lf 761945) (lf 3260741)) (node (node (lf 14564139161) (lf 7379517376979811090472) (lf 14564139161) (lf 14564139161)) (node (lf 1548449) (lf 1125993375397658646) (lf 1548449) (lf 1548449)) (lf 139104396091565) (lf 3449251)) (node (node (lf 22542605918217) (lf 8043618184630142189620) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965201) (lf 129753513033766) (lf 7583965201) (lf 7583965201)) (lf 140204444672183) (lf 9298239956233342550032)) (node (node (lf 168229171789875) (lf 16778535041) (lf 168229171789875) (lf 168229171789875)) (node (lf 104575551798932480008470554) (lf 129757942218856) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 2105585) (lf 8043537106642709839900))) (node (node (node (lf 43433863553039) (lf 8043591150937750011934) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094009373) (lf 11408850952) (lf 4094009373) (lf 4094009373)) (lf 1777825) (lf 3342675)) (node (node (lf 1286173) (lf 8855364989270316662824) (lf 1286173) (lf 1286173)) (node (lf 12101532535098593320968) (lf 8781415875692177211418) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 13503521126143666798638) (lf 3473791)) (node (node (lf 11678351531) (lf 9150666024534118629430) (lf 11678351531) (lf 11678351531)) (node (lf 14631485651) (lf 130853293113386) (lf 14631485651) (lf 14631485651)) (lf 136905641238713) (lf 9297870665461944008728)) (node (node (lf 1499191) (lf 1062938032812687382) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 8781596046065551425610) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375377) (lf 7896026204447548293148))) (node (node (node (lf 12147990681) (lf 7600959365160463040542) (lf 12147990681) (lf 12147990681)) (node (lf 4228309039) (lf 15972810760) (lf 4228309039) (lf 4228309039)) (lf 66527500509225) (lf 3514795)) (node (node (lf 122606218076303) (lf 8043618180232095678508) (lf 122606218076303) (lf 122606218076303)) (node (lf 1679437) (lf 11140382756) (lf 1679437) (lf 1679437)) (lf 132507192107185) (lf 9297861653864642740240)) (node (node (lf 61026049777679) (lf 9298086864632337252424) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311441748119) (lf 129754318340146) (lf 119311441748119) (lf 119311441748119)) (lf 14020102025498824900668) (lf 9150485864056349065240)) (node (node (lf 9076653869361651925142) (lf 1157554858015686698) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14832853197) (lf 3359007) (lf 7822320292945868685340))) (node (node (node (lf 47832447049751) (lf 9371909846634584522782) (lf 47832447049751) (lf 47832447049751)) (node (lf 516153) (lf 97866064740366) (lf 516153) (lf 516153)) (lf 7315742763) (lf 3375473)) (node (node (lf 29140078370853) (lf 7896134300734210031662) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912858300559) (lf 15972810788) (lf 114912858300559) (lf 114912858300559)) (lf 136905641074869) (lf 9371729694952907980816)) (node (node (lf 3288702993) (lf 9298239990318203011150) (lf 3288702993) (lf 3288702993)) (node (lf 5973385241) (lf 16509747268) (lf 5973385241) (lf 5973385241)) (lf 140204578889951) (lf 7379409283991684235292)) (node (node (lf 16711622837) (lf 17248977012) (lf 16711622837) (lf 16711622837)) (lf 6375989279) (lf 3227955) (lf 9371900838335818137628)))) (node (node (node (node (lf 40133852274697) (lf 8855193846986918133790) (lf 40133852274697) (lf 40133852274697)) (node (lf 138001260044443) (lf 10066509832) (lf 138001260044443) (lf 138001260044443)) (lf 106390194915959185433296928) (lf 3539273)) (node (node (lf 50029859676187) (lf 9150404808059149271080) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105529) (lf 111060741341206) (lf 2105529) (lf 2105529)) (lf 138554573168812) (lf 3219847)) (node (node (lf 89464347826477860678582280) (lf 9372062981116543303732) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027432137) (lf 16778575910) (lf 14027432137) (lf 14027432137)) (lf 17114783959) (lf 6715317487938654404632)) (node (node (lf 12483723443) (lf 134151224066056) (lf 12483723443) (lf 12483723443)) (node (lf 121510733439131) (lf 16779116648) (lf 121510733439131) (lf 121510733439131)) (lf 3350935) (lf 8043555121041219354652))) (node (node (node (lf 95668115996815) (lf 7896026205547059920926) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107373) (lf 97861098684424) (lf 12685107373) (lf 12685107373)) (lf 2900074) (lf 3473749)) (node (node (lf 12684861595) (lf 7896161319033439420456) (lf 12684861595) (lf 12684861595)) (node (lf 15571026121) (lf 111061009776666) (lf 15571026121) (lf 15571026121)) (lf 140203907735759) (lf 7379382255796850196496)) (node (node (lf 3020251173) (lf 9372080996614564446262) (lf 3020251173) (lf 3020251173)) (node (lf 64327135158341) (lf 8707773023381373927466) (lf 64327135158341) (lf 64327135158341)) (lf 9445854496202495295672) (lf 8855193843688383250456)) (node (node (lf 93694038668630720082395158) (lf 1157522971104264218) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224362949183415074970) (lf 9003074072938827055186) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3490065) (lf 9371765730346996776988))) (node (node (node (lf 1482909) (lf 8855337962174994251806) (lf 1482909) (lf 1482909)) (node (lf 8523341871) (lf 1044950569250865160) (lf 8523341871) (lf 8523341871)) (lf 16712081641) (lf 3228003)) (node (node (lf 8191210140627843104918) (lf 9372080991117006307372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436448837) (lf 93463052107812) (lf 5436448837) (lf 5436448837)) (lf 9445818464107210014928) (lf 7895918111459421437968)) (node (node (lf 105015105904807) (lf 9371900862525073948744) (lf 105015105904807) (lf 105015105904807)) (node (lf 999917878962176150) (lf 16778674226) (lf 999917878962176150) (lf 999917878962176150)) (lf 139105067245805) (lf 7896161310237346398232)) (node (node (lf 3825655849) (lf 1056836) (lf 3825655849) (lf 3825655849)) (lf 16980353237) (lf 3178789) (lf 9298059818845317169180))) (node (node (node (lf 118209782161559) (lf 9371927861033094037534) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056829) (lf 127552879132686) (lf 1056829) (lf 1056829)) (lf 1941613) (lf 3482023)) (node (node (lf 160532187643941) (lf 7896161322331974303790) (lf 160532187643941) (lf 160532187643941)) (node (lf 1071971074416656526) (lf 1099005860212703268) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 136355885252788) (lf 8043618164838932889616)) (node (node (lf 11879702701) (lf 9298122900026426048596) (lf 11879702701) (lf 11879702701)) (node (lf 14564384981) (lf 115462277578826) (lf 14564384981) (lf 14564384981)) (lf 140204578693311) (lf 7895918118056491204636)) (node (node (lf 32439015923739) (lf 2048161) (lf 32439015923739) (lf 32439015923739)) (lf 17114587355) (lf 3359031) (lf 9371909845535072895004)))) (node (node (node (node (lf 5167620113) (lf 6715398556030482104350) (lf 5167620113) (lf 5167620113)) (node (lf 9224227824150619963546) (lf 294920) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2105567) (lf 3342667)) (node (node (lf 1270064576834289691) (lf 7600959370658021179432) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9445588753034933305504) (lf 134150485868566) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1957999) (lf 3441021)) (node (node (lf 127555698294953) (lf 9298059833138968330294) (lf 127555698294953) (lf 127555698294953)) (node (lf 16174948497) (lf 8781451913285289263146) (lf 16174948497) (lf 16174948497)) (lf 2039929) (lf 8043483061248158040088)) (node (node (lf 12416622771) (lf 10805690382) (lf 12416622771) (lf 12416622771)) (node (lf 122610245066955) (lf 16779149420) (lf 122610245066955) (lf 122610245066955)) (lf 3514795) (lf 7822203199355556839452))) (node (node (node (lf 113261375897743) (lf 7527109338470707314718) (lf 113261375897743) (lf 113261375897743)) (node (lf 16980091061) (lf 1098976173398310920) (lf 16980091061) (lf 16980091061)) (lf 2023663) (lf 3359067)) (node (node (lf 34636696870935) (lf 8855401018067335692328) (lf 34636696870935) (lf 34636696870935)) (node (lf 1486246156383649867) (lf 130852219371546) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 17114718383) (lf 9297843639466133225488)) (node (node (lf 130304007577771) (lf 8043735281518988918842) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564368595) (lf 9003083058147849257002) (lf 14564368595) (lf 14564368595)) (lf 139654890217658) (lf 7896026202248525037592)) (node (node (lf 101717107859607) (lf 1318948) (lf 101717107859607) (lf 101717107859607)) (lf 8389369947) (lf 3490073) (lf 7822257242551085383708))) (node (node (node (lf 116560313417880) (lf 9298086841542593069086) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325087) (lf 84671925010446) (lf 12819325087) (lf 12819325087)) (lf 15638012073) (lf 3178857)) (node (node (lf 270367) (lf 9297978763947629002798) (lf 270367) (lf 270367)) (node (lf 120960239378634) (lf 1098971775351734308) (lf 120960239378634) (lf 120960239378634)) (lf 2007157) (lf 7600815242275805528080)) (node (node (lf 131403384971407) (lf 9298239987019668127816) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951382) (lf 9076707909254282559538) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872510601273245884) (lf 9298239960631389061144)) (node (node (lf 3825541145) (lf 13557309514) (lf 3825541145) (lf 3825541145)) (lf 6376087639) (lf 3309861) (lf 7822347314543632957468))) (node (node (node (lf 117659959230615) (lf 6715398561528040243240) (lf 117659959230615) (lf 117659959230615)) (node (lf 1056817) (lf 135249460641806) (lf 1056817) (lf 1056817)) (lf 68727060930637) (lf 3277173)) (node (node (lf 3154452519) (lf 8855401021365870575662) (lf 3154452519) (lf 3154452519)) (node (lf 5436465229) (lf 9076563787469136674854) (lf 5436465229) (lf 5436465229)) (lf 69827109511255) (lf 8043681215233716191248)) (node (node (lf 11879686313) (lf 9150666042126304673878) (lf 11879686313) (lf 11879686313)) (node (lf 16711885013) (lf 134153975529546) (lf 16711885013) (lf 16711885013)) (lf 2105473) (lf 9297870667660967264284)) (node (node (lf 103916399583387) (lf 1157554862176436328) (lf 103916399583387) (lf 103916399583387)) (lf 14967038111) (lf 3408193) (lf 9371927859933582409756))))))
set_option maxRecDepth 524288 in
private def p19584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ce0ee80e106ea0212300c281010e18042dec68f0b79182e2de868f0b6517de4be805b122916fe218842d05360a5c08e82b9115116462cf863880ab162c2c4858f131616344c484e109c625f402a891489cb1aa42fb42a18c9e16fa0f0c16d099904662c7858d086210b41598119085a10c415981e109ca16342c482a112c6255c2c88a0109c601744884591885a162421882b3054216344b1829b052e11a608f85b486cf138c44d41e18b1a1624218842d056611a415081e112c50a8646889d883c311a4272829b052e047c2c4842d08620acc4ab834108d21a3416784df0afe16d445389db13fa0784150860b0b22189419183670c22235c3ec44e58c6613922dac58f0b1216d422489328b6b163c2c4891312c1139627285b4922f173c3224763882e1c4e2de868f0c9116d62c4858d0ec610c4216829d05360acc4b1804b0e26005c4c944e58b1a16244b484e500a2245a2cec59d0b6925a619880510b1a162c27d89ee92cf19bc2e7c6a90b9d259662786348c670cc431949358bda1a0e34b86828d1b03bc621868d08fe27a2468c993055a279a234c42d08620acc2c7858d02330464234447f8b1e162c2c4847f11a2262a499c44f1191244e22588a691af16342c584f500b613ca468c48311ad11fe2c7858908fd22a62c7858d08d216244c4876111922584227801b132911fe23f848511a9046614d829702311f7615389c301ed1c162d085b881df162414b8933053603bc4548119887a0462077cc430b12162c4b4858f12ca10c414e829b0522051c02588d10e0a12044e280ef003a244c02b87dc9267310c14d8291028e310c2c4858d12ce162c4b4858f12ca0a6c14b88d1090227fc225811f115124b662582a69247194c21b4921886e2f0c15f47b785461bd64e180f48ceb167433a45e38b42178a346c29b0522051a319c4e10c6627ba339c42d08620aca319c58d0b1613ca078c4470575013e02785890b1e24cc2c589370862109c078847f05c2248a078c9e9009f16242c689350b1610b421380f1009e0db41ba892d0e860d1c02a84f4809f03c42c585890b1a24d449b842d084e013c26f84e1068e24b2027cc4d08ee16242c689350b1e24cc2c589370afe10c414e829b009e1edc1e582330c22155413c869b0b3219c4319404f8b1e313423b85890b1a24d4499857f009e149c346859b0ce62fa437a890d82ea0c3c266489b845a1552027c1e303ba1d0c027890c8c2308cc1e585270aaa1a2c1b8c69d0d3503c62c4858d126a03c444d81e10642162c62689370afe184449689c106e2149c271890d12422fa437a801500aa1d0a5f4c431053a0a6c025492197d226521b8c5890b1a24d4218842d06e20acc49049c18b12163c4998173189a11dc2bf8431053a0a6c346859b0ce618ce266830f00961bd2308c4e106da0f1429383390c661a2a079c0f3054d165621b8c010ca503ce3098c0501f103c62c7858b092a0b3c24b81350b1a043407984f309ea0cc40cd89c101e2177c2ca8611054e27624e1c5df0bc3190c30840f38b12163449a858f021a162c24a82cf092e04d4626893718a227bc2708c3d1386276c07985e1181a0a9a61ec58b0b1e125c14b843d187931462c4858d126a162c49b84e313dd313e347869e8b8316842e04c4d8b12163c499858d126a11244908447177d312e21b860b18931a5432949cf939e04dc4e24c47842a0662622c0cd014d310e2c7858b092931062c48401086930fe2318536987b05fc08c4799987a089c1118798987b1e5411887c898770c5c1594c398512107c06c4c2b882e30ac19d4c37882e159c3538644978b0cac1d844dd8b1e13722ffc5ff0501213e21b8bc50249208e427802f005a208a427c84f0056238a61ac119186710f408f45fd8bfa0a02618c5a10ca130be2cd868c90ff226c12b887e985b03a41ed80b89857191c319c69d0c6519362cf864d082d17f62fe86a78d521a9a614c09f0c52170e34285c2984f0824612c1c10331308e2338536984305fc60fc23d028530760758091085a0a7a60dc23d0359306611e817f053d2f4e5e98126812303ac04840d581ce097c06a4c178c3618a260ac213026515ae2c0856a98270a0433a86770c05304620b863f0d521912607c66f0c431aa431046658d2a199232ac655086d25fe218829d0536011a2f4c58f0b1a25fa2cbc5970bd130362cb8612981700144c9492f8b1e1634226844f125d25fe226844f12fd30262c585890a79186e342861a8b27179407a85930bb5301e19b8bf4980b165c2f04c0388e604a2600c5910bae03e25ffc33717fb0c945fdc2a7179e18925fcc19b17ef063c5f683248c5b190c31646598cb210da5fac437064a196632c862b8cda18aa5f9c47317e307dc5eb4bef864e06445f6c62d0c8617ca5f5c1b317af10dc5eb819097d3163c2c68431085a0acc2344be78cb210da5eec19d17ba2f9607c85eb17c71a542eb4be197ba2f7e5eb843697bb06740c745a78d2a169a5edc42705bd2f662368bd097872f0c30d4bd78cb217c633685f0978f2f1c0934bd585aa0b02485c50512152f2e5e582c297a7179c30ec6430c392f465e582c0978311cc5e04bcb9796186a5e7c6950c1504a621b8bc502512f3634285e49797164c5e4c657086d2f065e08bc7886e2f162f28bc38d0a195a5e0c14b02512efe218842d0561) (ReplayFast.packedGroup 6 0x1c1a32ec02f00661b5a15dc2bb13f5129e2c684a68bd3163c2c6869a8093009c14e8431053623bc412802d00921ba2213c42713d5129e37a87ff1112112444042918b1a0a44442442785d2278a15dc58b0b12084c29f42918b1a1a342f4865c80e7268c2c4858b13f614f44268441094e056403983a70fb101ce43d8297109a110c14484a713f616242c5853f0426073c0ac842d110e01cc10b858d053a109c14882bb035a0d1c05c805e90f7129c426815910f5221e5f48036910b1a344ad844b114121de21b8c490bad20a62358be68fb30a74218841f05360bd4025803a8cd71a143354713814a1c460fa8bd68deb163c2c687d88b6b1c4c4f944a7939a129c221884c8a0704dc09344a793f6213437a89a3085a107c43b8355088210f42c68bbf13d627cc38884a7021204142da85030a0a20a2253c87b038a041c253871393ca0d2c4d444a78b6a1c4c253868d8b1e1a3243dc29b052e21ea43bc5890b1614fc10a84410a7a07d4218841f074e0bd443b8473110a05240944885853a107c14d8297051200fc06b81c510f730d40854877888227aa37ac84d088216242c589fb0a7a14fc218841f05220a2410c83ad01460bd437a89a2909b302c4e4468d917e17a44ac45b58b1a162402885b50d1a11344b148298a0223042f4895a8e27163c2c687128fff112c22688e88fb3241c443844f11cd1f2e06680828ec3033405647139202221422588fe8e2310f44f346598cb20c9a37ac29d08620a6c02580388a07163c2c68503125e246c225891c8a07163c2c68895112e112444742b78a060adc25388af12da113c4a5469b915e22c4224889e8d1b16342c485b51195013e2c68589009d140e2c7858d11e623c422488e2856f16342c485b512e5013e15b804f0a0213fc46d404f8b12163415b804f0a062412345c0cd007d197622488c08c7f197421b463988ea2482319c46f178d185e25286eb005a20a22fbc4ad095201422eac0e103be02222e6c58702e6113426645cb87ee15f22e4c3fd06a90ade46e890b12010ad615a842b056d16fe18b83cf0869132e2c384ca8b7305b426443d789e20f5c2ad45b78b1607bc27685328b4b08cc2a945a1880a09b421d857c85ff037c17f80330b3f105c48b80ca8b370d04196459983c60dd42bfc4170e26021227dc159026511fe37a82a488d316e43048616871f19e41b3c64f0b6d0b5e221835c857713d402e84f28567056401f4145879608cc2aa80b502331a8c32785cc80a7014c3ff87cb01361e02029c053109a025c4a340ef8b42175202acc130999014e04c809510ed014602985890b1e014446b880280a716242c7843105360a74025871100a610b44cc80550ec2005c159896080ab16242c78051009a200a029c5890b1e0144401858b131616344c484e109c617da028c5890b1e10c414e829b00961c44319843117b6163c2c4805100a625f2028c5890b1a163c4c4829b05120a4414b805100c230743b081e306ea10c414e804b0e22162c4c580e10afe10b427086390b3216ec34580890a4e005c22382bb12c1014e2c4858f00a601544c383a90b1a162c2168427068e017427a405580a201842c4858f085a107c14d829705220a2402a83df13060d742218c1d087616fa02ac38900a602bc055838900a60154077821101260af42c585890b1e262c11983cb01c210c4213829b052202d42e385cd0b4a167c31f86a3071e0c8408c814511aa0b8423f41198b1616242c7898b04660f2c2c689890afe10b421384770aaa137c270834712f903be029805100c202bc2c785890b16262c20f829d05360a44144821b059a029c06d8035025e051c23b811880ab0e24604405380a201842c7858b0b12107c14e828901ae21ec0298987012e14f44de40538b1616242c7898b04660f2c070805301de1d8402a80b5137617342cf86a306cd03be02985890b1e0a2420f805100c20a7406b887b0b16262c2c68989084e019c0328983009e03bc16b897d065214fc1d942d783c60dd411983cb01c216342c5857f052e0a2419884e1137602d427d81a70b920b5c0e740ef80a216242c78289083e018414e80d710f60194033858d13120dd402983890b16262c11983cb01c207d4234897d09c226ec05a84fb034e172c4db859b17de18d419c40538b12163c144841f00a2018414e80d710f6030402980ef12f9014e2c4858f08d2014c3b044698b12163c144841f00a2018414e80d710f610b403380651306013c194851d06b10b5e2cc84fd0d16148a077c58b0b12163c4c58233079603842c689890afe10c414e829b09c20db42a8869b0d3e16642cd86470c6a105c19d82d701de0b144b8830508d111fe148829b0286163c2c580ef093a11fc4e7436784660f2c2bf84df0aa101462c585890b1e262c11983cb0b1a26242bf80510b321a6c346847706ce155448a84e100ba25f2346c5890b1e0a4414d814711aa10c414e801d08d118e62c4858f08620a6c14e804b0e221a6c2c5898b04660f2c2c689890afe109c270855508ee007c17080ee8c67007c07740518b12163c070858d131216ec028876106ea078c042446980961c42028c5890b1e11a4028891488d316ec2c4858f0b1a2624319876108d20db4029897c88d316242c6858f131207742c5898b09c615fc3458527088e16242c6858f13120a6c14b8bbf08d1)) (q (ReplayFast.packedGroup 6 0x35a4e0c04b02f604ba4dec51303a9181e1bc84a689c707c430341dd83ba138c29149bb8302051a4dbc46f024926b61d382ca91a30f3c1ea832c809301244684661809219822dfc0490b7d18260248608886b012421a429f80920a7a26bc4db09ae05f44d4c13f025d268e1988bf4933325c443a4995827a16524c9c0970f911a0615385e10d01262609a812e90ef21dc329498787e2096461b498384b215a24bfc3370c791c763bb80650e391c5e3b580670e2d20763ed885b012a24ea40dc3ab014d191623686448ecf1d9c40e8099103525f610b813092e70d2c3394971928a02543fe496d838a01ea4b4cbe301ed258e1c6832492c30cdc152495b8be206324abc2d1054617842368436929b113407a49478bae122232cc34b0cb119260da8648926713f42b346ef8dde122a497c5cb12451a5e23a8697057d242e48584c892430cdc339491d85a624822c9c593024d246e1b8858a922f312c152491597be0632489c217026524461088132921b11c449045b98b72213e33786a70ad1052e0a5884e921719d43574073826e01ca483c1e9094d163e07285a30b1e16742de804504f20222482c2390171240609982c9006a09a613480d891ff131c37784888c370ba40a6861a905b0eac196461b97922f3430d866b105900e601f803911e705ec02548f1935a26ac14f48ef86e217fa416c82d02491ffe16887fe91d30cc41c4832c91c700bc02248dd82762f1a46dc005149d235e0da819091ab001452848d1847a05dc14f48cb88822c2a460c2ed181e132a458c52108a922a60028a38914f0cdc274489b8306136244bc00514910dee03d837b06a922262a583bf056d221e2f082a28bfb17f42b448858002288a43dc0af0049213609d80228d2f1a5c30f482d857e120c25748258a8614fc133857883ab07a421841d183aa0a0c0e84711871210dc2f087108fff0b043ecc3890e230cb419882a68e0f06d45eb46f5836a2fc2377c66512451ba60008a608daf16ac01246a9982e0c9234ec2850526073a34dc5610a1119fe0da867e8d2f165c0924695829a0492347c2bf09521222343c5d30501190632086868d1b00245304685800a287a33fc19d031919f61568a188cef148427346738c8210da0fec1fd032d19b61688667871a2f42330c203041e0a7a32fc1f5024d19760cd818e8cb7066c27b4657834e190a32ac34b150d194e08a80f48ca3049c30bc0f903ea185a121c2430a6d193e5f2818c8c9707140cc46498caa1a0c28342ff84aa0bfa322cbc9179a191409d81268c8b07d45e485d7086e18745ea83890a86151c322464785a20a9a322c13b05aa122a321c215032d190631683228c7b2fec191463585aa0afa311c13917922f3409381f51602065c0cd859485870e3416146178336065a193c38d064d185626486118cea168a2ccc0e30b3116862c186108b1316242d0414581c205122eac36f0ba916e62c385b88b4b160c2d241e18b0e07822c6c58d187d18260f58c188c0f163461145278b0a149a292c5850a4902d607080b48acf16042b345698b0215a22b2c5810ac9148e2c285228a9f160c2a744cd8b0e1332044c0e3011102160718084810f038c04345518b0615422aac5830aa915362c1854c8aa7160c2a944c98b0e13222fdc64f0c29174e32785d28beb17ec2fa45ad8bf616b22e2c6430b8916ae32185aa8c0b19dc31146038d1e18f22fcc68f0c6917de34785f88bd31a74320400d8d5200322f2c66d0cfd175e34286668b531a142d445cd8d2e19822e5c6950cf916d634a865e886f196c21b44178ca2105a2d1c64b082d163e32484168b17191c20b457d8c8a105a140c605050115ee3018280801b168c00640c981be0322022c0e50089032e06f80ca86170c2c2e645798b12172a1ebc58b07ad157e2c3890c86fb0df461d455d83d6306a025c0ed0095011e0768046817303a405c40db81ce036a06bc0e701ad136e2c784da89b3163c26c44d78b1e135a2adc475058114de2c5855e8a6b163429b45338b1215f2253c58d0a6910c62c6853281b3039c06c442d8b1215ea213c5890af1107e2c5855c85f7162c2ad42f7848230b215dc5470a850ade14084171862181a14ec2810c12181a14dc0cd00710a5e09c84370cae194c34286950bca175c148c12501fe03d2144c47308d62cf20b1c2fb083a0bda095c2d117b104161a4865880e721dc07a404f835e1c42024c04905360a5c619884c8093213421e89e7109a107c2188073004e110417c8673009e109c02489fa80a31484283404f8b1e17a4027844f0896252a027c58f0b1a25b4226894c809301242c58589074e14f2024c073004e10b420f829b0512213421e844108860d54024816313ce27344f5814d13e6013c0838bbf094d0126216841f109a110c1aa8073004e110421e858f0b16162414e82bb13f614fc10b81f5187201244f389eb020a04ac24b89e9098e11ac02889f313a614145eb4105909a11042c4858b13f614fc10b829d00e6009c61c89eb0b1e25fc08285f70c2e1bbc016882c820b107c0398027109a11042c4858b13f614fc10b8443085a0d5414e8c39009216d44f5843d13ce04140838082820b107c2188073004e110417c843d0b1e16345df82b68093107c2188073004e110417c843d009204144f38bbf052101260398027009225fc32e885d0056) (ReplayFast.packedGroup 6 0x143c3e287c7061e003c1af41dd83ba10cc14c822b1282120626c843909b90aee1f88982845703ac0ee87450456250c1ba81e3187a03a43e180ed0dee039c42280dd02ea0c3c15d80b101090aee075874501da1bdc073884501d2096406180bf04aa0944029835f11c2246415d801503ce2272042c085061e05d4059c0b3056d02160ba8084818f05d41ba81e304661204042c0c701820a041508084890308cc1e5830f02ea0dd40f182b7017e1662115cc3d03ba03ac3a280e90f8603b437b80e7108a10bc14a80dd051e10a4115848103be07640ed889d1232243c4c9850f1282014c18783f1188614dc21884e312e213f449c83cb06e6261a621c0eb0e8a03a43e180e7108a037426f84ef09da24fc4b883c706de27ca61ec1dd01ce03a421982990b0e16044a080530bff12c426c448183ba158c1158c3d01d61d1407487c301da1bdc0738845085e0a5406e828f08520a6414085ff054231341b88939189e227400a85d5127e310c29b853512e211841e585a5128212040a388ce989f07742b1822b187a03b437b8993189e0c3c4a0456381ce2114074825904a2014c2878918845703a40ee87c301ce21141478429045608cc487856312e1313e075874501d21f0c07686f701ce211421780dd050217fc1508371189a24e42718c43127e0f1c1b782b701820212626c2a106e60db2621c4df09d625c41e58550987b03b437b817102ea22744c98940986310bc07381df03b6205441784ef09c51576217829501ce1acc352856709fa10c426f84eb0ab914362178421052a0a1c286889a985f039c0748247049a20e4504c50f00a5077607381dd012a03b436c80e701d20a3c14c801d028e1d9a2b1c4ed0a6d075607380e9012a143c02980ed0db20c3c112842f052a03742db84a703aa30d443a8541088e137c50485510d421a8c33a864d0ac6182a287c42f08420a54143850f113730c425347fb88420a1c3fd47fd88420a1c25f85190a651fee2a1842c8acb10cc14c84b909b115762a8887486db005c04441dd81d20a3c21480eb03ba1ff429b836d0a9313b4275805e86db10a414780e903ba1ff429b80e70ef2092c396843305321fec1b684dd0ff2152411181470f2d152607480ed0d9605d41ba81e30b0a137c06e829d0d26149c22487d3085e10cc15c45258a8a107a1b6c429051e107c2a282bb88420a1c21d8c3083bb039c074877904961cb41138c3d0ff6078c1ba82bb0b0603a407686cb01ce1de421080dd08660a641438a0503ba109c02983f106da111c26e87f902ea131c2fe436d81ce03a43bc83f10b0603b436580dd06da1fe40ba830f053a0adc34985490a4d0db607380e90ef20fc42c180ed0d960374219829909b2127c2b486ad0d621acc617829d0a4e05ac2a487a30c9a12ec18287e283bb160c07480ed0d96039c06e843309fa077422385250d121a4c353829d02de05ac0ba87970f461fe444d84b9093e159402941dd89fa28142c180e901da1b2c21780e701ba10cc214829909ba280c3fc84c702ea112c240829d0f1e1e5c35986930aca148c1b681dd00a6137c3f587a90aba0d1c0cc851b065d30f611385830a8e039c0748779049603b4365872d085e0a5406e8433053230f42a08053140a310c26e84a70a6a280c3fc84fd09be131c0ba85650d561acc1b8829d0aa2076c1e287a9189313bc3f54c4381d203b4365899b002e00543e984670f1d30fe00a899a987b151c2108287187a150c2134c3d8a8e039c07487790e5a03ac287850d0f6202040328543136930ee213843f085930e607680e70da605d442347c781ce03a442480970f8d212e07380e9109530de07680e70da60c3c1828847096e210238cc0e701d203ac38c80970e4921ce3fd809510e530d604a83cb10e91cb607380e901d61cb404a871e932710cc14c846309b91a1e03281d90d0e032a425c9931095059613584bf02ca110c2994c3382ee051a270c1fb032d0db61b684e10a4502e61e980b8986310e42994c2d8302012a611c15f026511ee23d84e8983b0b2c18882cc9837155c2a145d9855a045432984530b9b17342ec44b389660c4e18984da98330cdc33b4c1788e610da0a9c15d02a60a7a609c0f9031e04d40fa8130938b0c44468832f138a0cb2606c46b1245302e587846b1621302609e80f4980311ac47f4bfb86962fba5f8c52909e92f4e2ad847517a5171e05a80c90b9e171a5f4c2330aa10b5e217842105ad2f9609a80f897bf0ab429082a50cc61152305c175061e132a1afc1e306ea021c305804486b70d7c20d835a910b00ac12a80ca83cf079c0bc810302390d460f1852281b30024442407980f2066406ac0d504be03641a88bde80f3099403c80d917bf0fe41974bdb847e0f5a331c5e10cc52f6617982c897ab09b420280d89787107c27c4bbf87ee14ec2134a0184d6098409949e384c6278a4ffc4c7091127f616982a293f70ffc13449f3923615424f7c2ad054527ae1bb835c93d30e9c19749e7826608dc09741418282080409840db8266279c097407984ca01e41ff80da93cf05fc11b829e93cb042c4f1c25b026525b607380eb12d9276e0ac803693b3086c05249d3892e126411f83d905f5058e4e7831309b60bd40b18189080600da4e7c313097605f426d49cd8936125c4e4c31909b527161bb83fb0869270e12f83f90146))) (q (q (ReplayFast.packedGroup 6 0x1d14275856d0b0a0dd427780b101d205940618c1b097e014c12c808512820fc43488477060a02cc0b788cf091e16641e5864d0d461552061c0eb0e8a13ac2b683750b0a13bc05880ed0dee039c42280a901ba031c4a08175061e021406180bf04aa09441af88e10aca005400b889d1272117c0f340c781ce2114054842101d210cc14c8287018e096412a805311c212e411684da818f03ac3a284eb0ada0dd42778691016203b437b816501ba10cc14c8527088e136c2b180c70f811a261e585548ac703ac3a284eb0ada0dd42c28691016203b437b80e7108a02a40b2847701ba03a40b7816b119e23843e484910972166449d80530796155418483f11235149e2c284770b42149c4a28693091e0a740b788ce89d713bc34880b101da1bdc07587450152059423b842f052a03742b184eb131a14d422380551282163444e8015132d13ae054856309de1a4405880ed0dee03ac3a280e7108a059423b80dd01d2306c25f80530b021a244a08175010a0a74207836f0d4a24fc2aa84eb12891a260b28c1b0d1113be34880b101da1bdc075874501ce2114054816508ee0374074827b03b2078c0ed85650ada243c287805307e21fe427684ef0b3224fc1e5836f0aaa1a8c00e801f0c9a233c40e830f092225023fcc0eb0e8a078c2b681d90aca10bc4de469181da1bdc34887c1803a233a348c4df01da1bdc0b280c702ea1a42063c7c90b3203b437b8165018e1a464a084910f81031e1e58583016203b437b80eb0e8a039c42280a902ca11dc217829501ba03a4063830f0ada14d42b184470abe19ec33a829d0d22076444e856509c6143c49c805306e60fc42d147c981da1bdc0b284930f83007c49d40b1816202a23d5c5550612246a02ac175061e0152308c0e901da1b2c3e180a902ca05bc0ba8797091e1bfa2a4c30f0c22157a213c0a90f56059460d84df08ee039c07480eb084e014c2a480e701d21db412c83e501da1b1438c842f052a212c1df854d0d321a8435386750ace13f425384470abe1f142318c3f0f091eae0b28c1b09be02a423b842f052a03b407380e901d6026404d86c10e2a109c02983e3049a1e6c3bf82270a9e1a6435086a70cea159c27e84a7088e157c3bd8463187e1d923cdc0eb01d2152237fc0e701d21fe404a88708d2f02a42178295094e1cb4076846308c21a5c4cd801500361bfa34bc0e701d21e3c04a88148d131854344469183be02c414e4689885e0a5425380ed0dee03ac3a28463187e227230ac433053214a42ffc43f09b5109e21082870a16109a2b6c0a90ada250a2ccc0a901ce03a44cc456d81ce03a443945658152039c07489191062025c3d5454b826e165229bc443088214ca260c4c10ff5052e239814a8a4b0bcc16644c982ea1322291c175061e185216bc199065e071416b43d7832e0f5c19640a981ce03a405489b88a2f0b3c16544bf88420a1c61d43518662066c27c416581ce03a4054816513710776174814d0d2d0596217829501da039c06e80e9051e10a407581dd02ca026c04c87150d820d443bd858702ea0c3c2918517093e12fc0298545049a107c2b4877f0d561abc35383bf044e0dc433a857d0aa2132c1ba84df088e14d43be44bf8a2e07740b2809b013212fa28cc3710aa512fe07480ed01ce1b0425f84bd0ed200f43b9802f133d145e07380e903ba059404d809906a21dec075871508420a1c29285330a2e10ec28c80810eee1dac03489b1135e131c4d545258a8a27da291c1dd02ca026c07480e70132108414383df07c61ddc02982b701d207740b280990136039c1f0877307c612f402944dd8b82022226cc4bd08420a1c15bc5170a6508b621d853282cb059407380ed0da603a43b684330852007c170883e845714d421d843082cb0a3c21481650a4a08b407680e903ba025c36283510f8a0c3c0ba80e702ca014c2c0822b07ca1c6406e884b0a820efc5028a07098e280c26c87c703c60dd415b864d0a961a4429344d981da03a4362899b002e00543dc84670f0908b607680e903ba025c36283510f8a0c3c0ba80e702ca014c2c0822b07ca1c64217829501ba0a3c214849f0ad21abc35886750996111c2a2841f10960efc32683750f8e14d426f86ab06e21ac406e80e9077e1544326822d06de1e9c27787be86a310cc14c848082cb03a40ee809708660a640b285ff0f89059607481dd012e1c642178421052a039c14380eb02ca0d4426c87c70a1e14343d5808100ca26d42b6889a89b303b407480970d8a1e6c01580e9085e03b40738433087212f401e89a508920ac43dc435183ba025c07481650f3608ac07686c507ca1c64210828f08520a1c299842d09b213f43e3837509ba0efc3e4853709be0d4428b85190d121f043d585cf00de22120b2c22b03ba0f9404b8719084203a4147842905320a1c25f8533085a13f426c87c706ea13741df87c90a6e137c1a8851702ca146434487c1004e1eac2e7806f019513760ee871906ea078c07680e9012e1b14187858707ca037414784290c9a1a4429184df0a6e150a26cc421050e14cc07680e9012e1b1418781750b0e0f9438c829501ce03741478429053203ac287850d0f5602043e0806503b226bc1b489b1098e23c4294853713662224425422b81da03a40ee80970d8a1c64073827104b2030c05f825504a2014c3cd87ab0aca) (ReplayFast.packedGroup 6 0x1c640f183750b0a059423b80dd010a031c2238459023b152442340c781ce03b4369842f01ba10cc14c811d108e136c61b84170b820db4063411d88ee108414a80dd05320a1c291849f020714cc221811c810b039c054801d0e32010c0b2847708420a1c20583e107be21044218085018a211c15b80e701da1b4c0f1842f0866127c2648679189a031e15c883c818b10cc14c84b709b50216073840b08ee111c04284cd08b2211a042c0e701da1b4c38c81e30cf2313422f883c80870074054816508ee10bc14a80ed01ce037407480eb0086025c1e080990da61c9442480c5018e138c29a858d107a111c042884706e6161c2af8679189a19340ec83e314121592063c0c5003a02a4021809701ce026442483c102ca11dc07484330532137c60d84bf0f36014c42583e30466155434c86a7018e09c461c856908c6127c26d40c789be010c054801d0132025c07388490f36212c11983c102ca11dc2aa86a10cea1a6435380e9183612fc02983e3018a03b4369842f052a031c137856709fa129c2238463010a133442340c789be010c054801d0132025c07388490f36212c11983c102ca11dc2aa86a50d4603a460d84bf00a6160406280dd053a031c1298564818f039c075872501da1b4c2178295189a20f42338513094d031600e80a90086025c073809901d61c9407686d302ca202c00a80c51836266a062c0a9003a010c04c80e7012e2124217829504550216187830d108e118441e4043803a02a4042842700860a54217843b0a69030633c85fb055d021607380e90f8e026c3be4043803a10bc14a842708610076054842f052a03b4074801d0f861b2c042817102ea1e3c37f80430ada16342318615094d010e00e808501d203b4365804302e21e3c0b587a304f2039c3bc80eb0e3e0a5414383750182021c030806500ce1ec43f881030a3a074a060c01d010a18442cc80e901da1b2c0b7879702ca02a43e181750dfe12443ed83c904ea11dc28c85ba816702f40628763010d010e07480ed00861b2a04ac37503c61802042c0e901da007436580e70ef200a4074801d01d61c7c07686cb001e025404280e9003a1f0c0738779049603b43658165085e0a5406e804506ce0304063856d086202cc2db8c1b0f52263c1108280818f03a4076801d0d960214073877901d61c7c2178421052a0a1c1af806100ca019c3d887f1039e074c16b8358818303a4076801d0d96021402285af0d4e0d9c3e180e70ef2092c075871f015213f4063856d06be019403380c10f621fc42b3851b00a5031e04a80e9003a1f0c07387790496037405981d5050208843d4850b018d075607480a901ce16042858052816703ac074801d0e3e07640ed87b10f52143c0634095810a03a400e87c30152039c3bc824b01da1b2c04a84070166014c0ea8225008a16bc0f386a71265089607580e90e3e03b400786ca83cf03a400e87c30b32089c2c180e70ef2092c075871f02ca11dc217829501ba16c41b383710502153c0f184df086215b20eac0e701d200743bc80ed0d9610842198027005a1f8c17c801d01d2039c3bc80ed0d9600b43f1802b0f4602a40598053010a1f0c0b28477093e12ec15d890b0dfd02ce07480e7003a1de407686cb03aa1f8c059802b09821e8a059c01d01d2166404a83c50fd6039c05483c9103a101c3e182270b0602143bc824b01d61c7c07686cb01ba02ca0eac0e9003a166404a83c50fd6039c05483c9103a101c3e182270b0602143bc824b01d61c7c07686cb01ba00b4059c6870f62143c2b681e30af61674022801706fa1f4a04ac59901d200743e182270b0602140738779049603ac38f80a902ca11dc217829501ba154c34c86a30d4a1a9c14e81d903c6076c3d8856d0f52143c02983f10ace193427e836f189210c2042c0e9003a1f0c0738779049603ac38f80ed0d9602a40b2847701ba0a64209841106120c3c182881d0dfe1f8c248848d0b321e642a986a5053a077c0f1878f0ada118c259401d8152059423b80e7010a1cb404a822506d202cc1378c2f0ada0dd400e8599186a169434f85bd011202a4042809501ce03b436c872d044a0da4059826f02ca11dc00e8c350b3216943518c4d10aa1a8433a8249104e091c41c8015102a079c22384650abe1bfa00ec0a9010a025407380e901da1b640b2801d0ece124c0ea436981da039c0548085012a1b640b285870b061bfc43a848d03a9089607680e70152021404a86d902ea1bfc0b280e902de1d9c24881d5803e216a059c0e70152021404a82250e5a037407480b30812103c1b4836f06ea0dcc43488630ada21542868c3100a60a742ae40b381ce02a404280950e5a059423b80e9016607640f181db107215b4417850f00a6031c2cc8c350a82169435186990d4e13ac1f488690a2a1a5c0ea86fe89d703b407380a9010a025436c80dd0c9a0c3c2b386ff09fa1a5a063c28f085213b4061c54505f502ce06e8085044a030c14e86a501da039c05480950db2059423b80e90166101c00e801f0ece207424985530b31030e07680e70152021404a86d902ca03a4184830f103a1bfc058c491003a1d9a042c0a902ca03b407380dd01d20a6407588450e8a1bdc058869109de13ac2b6858506ea030c60d84bf00a6096404289410a4e111c06384b31279031e06e80a901ce211407686f701d6)) (q (ReplayFast.packedGroup 6 0x9c66258042828b051407c426f871a05aa0b2c10d01ed051609a8130823b051408e816484af2fb4191424d84c60122125c4730c7d09260fb85f500e20642123c42b06b908be12d829e845b14e411d82fa845707dc5f04229822a2f7a113c0f712b61772112cbe3179e172c07b82a5089e139a111c38d058108860e2819483cf0f341ea82ca83c7001450941db869e0caa0eac3a7135a074e4e282cc82df11b4336416d8422065a0b5c6a90581059615386130c1e30142f2847b01f105165f3863f125a179460284e9090a03e208ec47d08f203e445385e50bb9040e16482cd059e0e245fe40f197ea24b406ec3890a2d031e236868e818b161c2a440c381ca148a05fc0df130d02ce236861a803b05b400e40b182ae2792054cc2d1381026e2c1814481330c3c264409787962fa204ac13b136d021623a82be80ab0f2c2d2405384c22efa021c2ad054900a61dc8419076d007e1e882fa803b12a4265400f81ce03a4054800f00a6007400f809b013200a41f0877307be13643bb40298152007400f80990136039c0748029001e014c123876b04921ff43b4402981ce03a40548043003a007c04c80eb01361c540f1837501da1b042c2816508ee10bc06e843300aa02543b38223010a0efc1de877f0ee21234014877a810b1a9423b80e701ba03a420b8553010a1dfa04ac0e901da039c36080dd012a105c184830f0ee212443bd409581ce03a404b4055808602a400e801f0132039c07580e901361c540f180ed0d8216140b280dd012a1d9c02a8097877e0ef43bf84930ee1015605480e901ce007400f809b01ba010c2c2809901da1b04075871503c602543b3800f00a60dd40b2847708420a5414c828700aa1dfc04285a30cea123c3bd85230a92047424f844702061d9204ac22302de0a7202ac0430152007400f809901ce03ac074809b0e2a078c1ba80ed0d8216140b2847701ba089c2a9829d0d4605d40b7864d0ef61d9c18484910ee1003e02180a9003a007c04c80e701d603a404d871503c60dd407686c10b0a059423b80dd07c60934007877f077e089c2a986a30d4a193414e8309061e05bc3b8877b09221d9a007c01f049a007402180a90132039c07580e901361c540f180ed0d8216140b28477085e0374219800f077a1dc424684930ef61d9c111802980aa111c22482b10edd003e0b280a9003a007c04c809b010a09341f185610086039c07580e90e2a078c1ba80ed0d82161414a80dd051e0a1c2be84170d4e17042b384fd0a0213fc3b58777012a003c04380610051025607380eb01d21c5407686c1085e10841ac8061001e021a042c0e901da039c3608309061e1dc4246877a8053073c2a283d6803f010c2c2801d0152059407680e701ba03a438c837503c600a460d8085012e0f0436984bf00a60f8c0e9801d01ce02a4042809701da1b4c00f801d0152021404b80e7107a03a40b28029183612fc02983e30782137c021871903c60dd42c28477085e10cc41f80950162123442580f10b4102c607380ed0da60374423830f018d025607380ed001e1b4a042c0a9003a1c6407680e90d8a003c07380e9015205940148c1b097e014c00e876d07ca03b436284df00861c640f183750b0a11dc06e8085012a1f14058827502de1e54248848f0f761eac42540b181d2037438c80ed0d8a039c3b683e5012a1f1412c80b1016502560ba830f0165021607380e90eda02a40b28029183612fc0298259003a03b436287190086161406e83bf077a0eec0b5884b0f761efc3e2849309e205d43ca87a70452018c04a4029803a02a404280970e320314054801d010a025c07480ed0d8a02fc3e280430e3200a406140c581d203b400786c4818703b407486c5061e05d40f18375011301142d985bd011102fe074801d0152021404b83e500861c641ba858502ca03740b580bf0f0a030c20b85c101da03a4362871903c60dd414a82990112005c08f84650f71030e00e80a9010a025c07480bf0f0a03b436280430e32078c2c2816501ce0c24182830d0f761ef43dc849108ca1e54062816f00a6096405840bf82ca02a400e80430e32078c1ba8585012e03a407686c501ba1c641f2816b01860c243dd848d109612443cc801502e211dc0588553017e1a7c2de808682d703a41df83bd109612343dd40c3802a05c4059c0b3082e1c1402240b181da03a4362847701ba104418487bb092212343cc884b053a1a942a940858152059407680e701d21b4c3b6808501860c24187883f0162211a042c0e7010a202c07686d300860074054816508420a1c0b58309061e30dc41f8847085a12342a1416b8e32039c07686d3002a03a43b683c103c60dd42c284770842037414384dd0cf6105c1f08841023a211c06284b704590476225855e810b039c07686d30152059407484330532021461c816f02d61d9c4108491107e0c2406184590972136a042c01d01ce03a43b683c101da1b4c02180a90e32078c1ba858502ca11dc06e808500a60f8c0e9883d023a030c184830f060a20fc4238841092212344e7876710962084117855304ae23ba061c0a9003a039c074805307c61db41e080430e320dd42c2816508ee037414784290c9a1a8c2d280c31095047607380ed0da6037422384650239074e00b830d018f137420b4085803a039c074876d078203b436980430152) (q (ReplayFast.packedGroup 6 0x162c2f4839284e7105413e8273081a129442784ca8183030418542638aae13d20bdc26302f50d6618d82de839f06040a141cb839613ec2218211039d072e0e582111222065c024813080b7064c196805b015508be0f2822e849b07941ac824d18290f362ab8c1b0a7e0fdc1e683b088c708140ab813288c3070408543b5879e0b141da4433837610cc0ca4453887a2732120c241014910ce0de81ed00f510b61e782c8881f00dc207803a88070c7c26d43db838a042a1b4c4f909e60e0c0f784a683a7074c165435f879a0ddc1f98434868f0b4c160431d863a1252132c531070a01fc03e826503990bfe60e8c4105990b8609e80f885af100c17c4249983a0f6c17041d187de0bfa062c0e50189030e2c380c2817f160405f407180e211820c6c46f099101c62368452803b0c0c00e406d88da1ffa031c237043101460c680630492074416b806d03ea07dc1a38051000e01c2028cb33166a0d2c0da8051064e153c59886270aae154a038c4fb088201c21a3cb2b000e13ec53b42d783a209240c6806316f22e0c5c0834b036a01440038b7f14e60b5c59381f70e0e11ec23783310a822dea16bc34b13be056422084fb025e2df40fa820d091a11ec235833116f6155c2b541d1800e0742124c0070491095e2ab853c8493110c0e84071871a29ec238807083a309240c6843303a201b2124c18d08660da403681f5071a0634611800b0aba01c61698bd080db0e34036809f0b8617bc314819100e20c9a036c06d06bd08960028a46831b001c25c822505ae0d2c0da8257076e0ae41248331000606342ab8a4c84af095c0018a2e85af10b428b8441044a095c26f8b3305720924198847c84af1374216822502b213ec09781f504ae0d2c0da847b0a1a0cc41c4818d0596307424983d884af145c16b42258a2e10b40318257044a118c1a3855509fd118e03184fb03ea118c16b805115e1118e5ca853508f5089611280dd08c5155602882d684af29fc53b805114f9089628b842d00c6095c1128347974e06d41a34257972a095c5c94535866e2bda28bc443085912e60018a1e849307dc12482cf05960e24192843109720d7a27fc06315d513760038003142510b600584298006288a06ec33701b9018e21e8062868f110429a40638876018c2ce800b036a0d2c26f8b1708722c44246846b181615542ab83310319018e21683370876018c28b847b03a307dc2144063885a0cdc21d80630a2e11ec00381f500162c2453384dd18462c42031c4ff087610b4190806106b60cdc0c581d1012616741a581b508f618f449381f5059e079c165834707460e04480873f00c620da2cec43b0a2d12ee2358b7a84930a9c31e82490c2503760ce84bb0c5e184c06e459988822d422c6c0011471152e239854a8b0b1104597457b88ea11cc5be456d8aae125a2b5c4f9031a18242b5451592462f5c5f181af0a2a03d22b5c1af021515963178613066e03722b1c47516111586577847115cd157658884711611155658a8b13161e0d2c0da847b0aae0c8c0fa86270aa714fc341869a82cb066c0b2454f964e15260b78b2c8a83155c0c6450788e62e620c6c4f909e6066c28f818d126a141a29acb3117e62e8223ecba316662e9c23981f7076e2f9c5ce85f10aae11f2294c1511351149e09a85238aae126a28dc4410a01146629484f28a2f002c58a4515821a042a287ca3900062a42286c1b517f512e631485c3097114065d28473166913fe0058b1689e3110455f44ef8aae125226ec47109b913b62ab8c1b0a7e2734142857889d711d42388b1e89d309b429944018aae11e4200853c84af0d2c19b82570cfd12364b981b506961232273c135093111e62ab84791835138e2ab84f8817b02f40a7881e88c3118459b44dd871a196226cc4bb0c7d13262398bba80d70644035809e89830b4c09b8bd28773066c1dc84f687370b741cd82ca897f14cc29e44bb980a17d460944b980da027a246c9150c920cc424644b78336193a247c915091b147c32d4051866e0142242c54709f1120e5e6813506f911f632e84f888f70d2c12b88d681df15ac06580ef0d6511e629e82610a650f661ec82e088cf07bc30344659512002452e429985b204f414c446380062942230c4731761117e238863e882711b4209442588de1092112c337033a08942f58625064601c40c643d587aa064222cc47105d22f2a229c47108ea2cea227c471086d112e1d682ca88930b6409d8c0080a30d2c0da864100a1104e23784128867002c584443198520c92216c00b1625037615380dd064910a60058afa884f11ac16c813d11fd109609c837c882f270c01f422b88ea08aa209c46b1671104619b8962881f100c06b402585b204f4012440b826e11bc16c829887cb11bc46e43e385b224b2120c24102610f5e2e086a4822f045c2f1867a87ab027c2e285f2879311bc09343c18bc2305a1dfc3ad05990ee628f8454876f11bc09c81f7178d0e9e5928ab503ee2d1a1bec1f7024d047619b819d02390dd6571811315950db615681150f6d0da60058a66853310dc5e489230bc2175c5f1829905450d7e0358bee84f3194c13c82a286b3084c09843098832109417a42fb928e18320bdc17b053d0b5e0018a52857f2a8c15cc00314a90ade235846f165d0a664a6848885030b3c5fe42798906114a13ac2cf1259) (ReplayFast.packedGroup 6 0x138c29f82350102125c18c81ef08ee137c02b82df017a0eb416280610432270c24f84cf088212d401f822f053e01a412282870236019411884d705760cec0be809b0afe25720bec061064201440038375085902f629583790a460f3c2ab849706320b7c1d682c50432133c22084b5053e099412f803f08c9020e2918557092e0c6427984e301060f3c1fb837d0a5a14ac27640838a46155c24b831903de306c11a8261053e134c26780830a1611e2041c41b0bd502062ab849709e6115c04085430a7e142c27640818aae13cc24b845703560d24291831909c6069c1958081070a07cc221850b087e17fc289825702fa06241e785a506fa0e941fc803d01062a645c48b4b157229d458581b1017902060d583490656138c11a855709e6125c22b8523063207bc23b83f1050a0984107825f0bfe12cc12b84a70172096c1a480810bda2a621f8c4e3034e08d42ab84f3092e115c29181ef053e133c2f983f104ad17ce18c860b043117b61b0838300d317b403780690e521c9c38a85cb0e5d17b638b85e307d6019c2f9873b0e7a1d042c083010ab5178e41a88331076172e1f383010b06156a1f8c50b094e106c23c41ab8aae125c27984e303de06ac1f883610b96095c60d8261053e134c28584a68b970fc42918557092e0c641b083cf0aef181c1be43f189c606ac2bb84e3034e06ac2918557092e0c6427981ef08ee137c30483cf06fa14b41c283790a5613b429f860b0432127c22084cf096a02e42f1829f048a097c11883f109af0f1c1e287f487e30aec19c423191ee17b44bb886112f222dc3ab88d302d208c41f881df0b950aee31885910d4e1a8c2a6886d0576261210cc4db050a135c10c460b879e0eb416f44ed8aae125c02984b109d9182627181ab0aae125c27981ef04ae306c130829f099e142c29945778a46155c24b831909e6138c0f7841b0c12095c2bb85eb09a60a7a304c4190a46155c24b83190c0f0e8c16f460188d627fa2d9c1c5019a10cc2d98199040e0a7c2d18155030a00da2d9c0b703f602920d2c1a1034a0a7a1e9c1a7032e15ac1a0859b00be16cc1e989048bfb0b546004211842204c22a7c15f025e153c01d45f38e8601bc39845ef8f5a1fa428287ee8bdb037c071872a8bd715bc2b984a70526136a2f4c25501dd178e0c3811a8b9b05a400a88e28b9716042fe45c787ce0fa445a41f3870a07cc25345c190fe094c127888c87271f2c1c9448d8b82123437d45c1803200543a445bf821e044451845bb95ba2b7c19b8ad689030c7c0c4848086af107421583568b6f0fd41fc803e8347068c0fe45b38652028402f45b1925e19da2d7c1a7032910b650a8a0b14220144506426986361262014c3f904d20ecc0148035085909a61fc82688aa315444b28338845f08d411745a587ea0c441be417982f20a4c14280da8b47055408545a185b204ec245459d842604c60cb81310331076e19f81da87530ea40e941e5826e1372098c1e5026604c44f180488b27064c412458f806e103401f449d863e0c6c24e457f8cfa2aea22ac2ad022a03dc2e684548aa720b41d5821700b202aa0d6c28d052606b22a2c21718451506574819d171509361a0882c82db311c126816c89ff09b42a944e787d215020dcc1d701fa06e21b9c0e3078e15fa08bc30b0032113408b40ef87e200cc25680ee803b0074019825509fd0bb618188c084cf0c0c254801d181e0bb2104c2090a8a099c0cc40cb84a20fbc0654017802e07641b98086871f001452a427f8c160e3c273427b8b1e09ec13f80888ad70d04195455d84661a222adc0e10796246c02a430581be0c14016855587de167a048c1f3070a02422a9c40501ad153e18d8c2c8a8314142b340658a82019439a806f0e650196032806711251506409872300d2202229bc3e705d914d61f5806f0b8d139e18784e68a3b147409b813d16591476576813b15b1145e5958b2d098e2cba286c23504ba0a7a206c315081914262cb824a89ff259c065437586ea043c08a8b0482330ab45a240b5823202d2273c1750089132e1d58c4700b6190a262c0cd00f912ae09b80f886ef0fe41ff832e84831014136853683ff07fc12041cb86ee0d52089c11317bd003e00781ca82f7003c0bd42ff801e0bfa0e9c00f03a50936007824c86bf003c1af422f801e08ba0eac00f03a9054e007815281b7003c06d4049801e012221ac00f0cc1108600785be8827003c62043d5801e18221bec00f08690a7e007829e82d70cdc0b54295898a139a147c4710ccd0a1e38e87ae80e3104c038400f8996003a12cc1370b250726169855a801f003c4d340ed88da18d2075c2130331003e4c8800f12da00144e340e9911622cc0198818801f003c4e840e7826e2f1a007c42100c2039c075829500f6072403e89f1035e003c0008990801f0d240c580ed01ce0a3c143899f13b6272c07489b9043207dc0078191071217b42f783d50d062f3428483f104b2032c2e986b1137e04dc0fb837d024612ac15d42958842062c14a80e7050e03ac03e807b06a60732217c147025d1086217842101ce03ac03d807d0a3a0d5226ec4750249132e001899081d3039c074828f050e206c4ec44c988e61a52249c3370fb9123600d86ba88fb041c0ca43fb865e0cb41bb83fb06b91056253860706fe0caa206c18500950e4e03f80d684fb))))) (q (q (q (ReplayFast.packedGroup 6 0x20618184cc80d310e40d54033862216942098256802f155c27980150a5a1464223849509c6019411e81ef08ee137c0198439087a116c03381ab010214fc12b80490142020c1f982fd06360d74030806900ea097c14f8167002e022445d88cd114a22643c887390b020dac0ec88b307da0dca044c2310aba1e2a00bc69f0d4216f433a84cd11461cdc37180171129020622384770b12045c1fe85c906fa0d7441682fd0636018417b806980d2101c040867106e2153445983ef1031020604083ef0dbe157c4574081902e0784403406980d21e2444f86df115e22ac45983cb06d60312034c08100d2231c445801d103102064088883003a22e2034c089046206c434c836b0b9e203444088850db900ce00a855709e6116c019855709c613cc0f780150a3210f421c8067088e1254032847709be021c05e82fd063601a408b8089010222b440988a1116e230c1f780c0810302041f383eb101d020604c80811166231c44580e904cd02664488811110622ac0be88b88113037c07286d080d302f417e8089002a10e4043855709c613cc0f78519087a019c223849500ca11dc26f853f009202842e080c30b8e02fc04c8583019214143c1888f00d22242064c1771179030e45688c5114222dc46188bf04e60fb4060c36b036102f600a84390aae125428c81ab05bd026646685051131022600a84390aae125428c81ab036e11e2043c0150aae12542c4832b0179019e2c9882504b60732024c25d009100ce00a855709e614b424a802b85b60b741be83a3059900562ab849509c6019411e84f303de11dc26f802b094e07cc23383690856106c1b080c9022e05d4127822f13d20efc17b8033002a019c04c849f0a660a14500814280cf0f545008c20803705fc08f401585ee005403380e30036021c04480c301820f9c18081b103721c3a060c7e5018225ba0dcc0e307ce06c44008909078e00bc13d40c38fe62604060c5d507ae0152044c70b0fda25ec4ba896b061a160c04440878036077c226830b14ae286c51e8a430cf20144150808680cf06e418680670e361d643ad87570ea6161c044c3e70ab5019e18680e500ce1d7c3ae80c30ea9019e00c830d089a030200ac2f7002a06e43a487510e961d343a380e5041d00ce0c08047053e09b401f401581c60bdc0198251002a1104274403381c60bdc128801504da13fc5ea81cd0725005600a89530df625444a4895511ca21442c383cb006500561e380150e0225644af894b11ce215c2c1803384aa019c18240158b0e005437386f90daa0c0c12a80330dfa038c1f380670b3d00560b981df002a208c187808884a31b1c3ea87cd0fa21f5c10787ce849f069c271420f861e030e1f380808133093c04c86dd114a2284451889f0796030a04cc251041e0c342c1855d0ab61a8433a8099117e0f9c45742518dc21b7c2e586e4849f1e243c386c30f161e343c883e7060203940d8420f9176230c45988c7078e030e1f380c283731af435a86b90d6e172c35f41758aae00ac27184f303de129c24a81750a860b1411741758192155c27984e303de00ac253841b04c212f429940c989c6155c27981ef00ca125401584a70a7e05d40648285027e069c031417584ae0eb411740a181420bda077c17501dd02fe0dc88b71122204403780be837305dc2b386ab0d620dc42e982311186226440c80e9116601bc0654177918a233445a88c90f260d8c2c183030ab502fe45e8811110617a4455402b89c6155c2798065047a07bc24a852b017e00ac14f857101930194271823d0aae13cc0f7829f0a7e08340a140bf85b60b741be83a30ade095a015c55709e600ac285853e81030d8c0d8402b819200ac03281770aae13cc29584fd092a11dc26f850b0a26144412b8081041e0e7405085a501260b7c17e81b912ee25744c284d706d602fa0dcc09b0fc21ebc3f987a10fee0fbc12884a90b710326015855709e614ac24a84770a16144412b8081041e0e7405180a10b4a0b7c435885d0eee21bc429886d10c20bf42c383ed00d30dac2ad402b8aae13cc24a8349041e142c032855709e620b4049818102fe05dc0b3852b09fa125423b84df04ae02f41ce83a501420df42d2842105fa144c0dc836300d200ac064824f04a6139c35586af06e21814118882b10be1b6c01784ad0a6d00ae1b180df07d601bc0d8891f1132249446f89310de624dc256802b089a0bb2034c36300d2093c06f83eb0362249446f85e9126d093e2f1876a80d301a4064825309ce0fa41b186ad0c060d32118c3c50a99032643e809b0f0101a61b180df07d609440d880c900d2173c1e3853504ee15f20dcc23107d6093c0378251019217442e985f70d62139c45e81b911f9093e3d6809b125508c63ba809b10cd06c62c183c50361083e2ab84f30656083c2858256845f108c21582de8433060c26d408181020c5c18e420f879e0ec40dbc41d05bd06c62c583710a9906ae20c83cf08f105f6037801c8237075c07e824f036d045e135804881df075c07e8116817b155c29f8257079e0fe405183b081070f3c1f9837c81030e0c15840658aae125c279845709c6069c291808304ae0f3c0328557092e0c641be84f309c607bc25383a5087e14fc11a821880d31f9c402877f0f4a1ed412980ee80cb138c0d3855709e60de41c1838506c2148c0418257079e) (ReplayFast.packedGroup 6 0x2aea104c443155507f62208aaa8143248c5f180a1055a04540ba8ac081cb11d409b82d301c907e655d8aad03e711d40f7c11100e5078621e8aab03bf001450c41dd957e076623881a2836306740d841b9812e07d40dc41d7869625cc4908331002a2b020e6cc0508bd06f60ce833717ed06e600a8331179224b45e682cf0a4e049a0dbc19b17e106c619885b083570b4c49641a385a61c445e8417d8a8e0d420bbc331002901fe03d89fb00fd05d631f8923122e30142da8331077203da0b9c9610cc622c20b8c14d180505a61658c1d07b101861f9806082cf2d8459e81f7158d030e17780c282a3053c253828b03de2f0a0a7c4f7029e13ca08dcac502362d5a0a7c23f083d046e0fb8b3482330a140a3406d8c3e01b208bc2d9054503f616c80fc821f066411a819481fb0bec15140ef85ba0b6c1be40e985a2122a072c2a701e618340cd8bcd0cbe065a070c0e1079627ca071cbd90a4a0bcc1e7868b007e03441d940df800a28da06ac15103f20a7a02bc2150c860eb402b80aa80b7066402d819680db184c03640d3869625fa065c0011491006e00d8194819307f40ca81bb053d03160d1829f033e06f40ca40c385e20df2060c00b150d02fe237863e817b04ec2fe40b5859a0acc4e184fa8143067404c409b89ea13e41bf89068133045407b4097879a0052043c1191471009e1198026810711bc2d0401b83d6006a040c3f5076901d61e785a480df0f441164069880a13a2033c24b0b2e1322032c209097d018e1ab835e80c30de41be4055826e052a024c31f04d1011e09d814a808b0d0c00a402d8312100a013c097079602d200ec645170d00562718065002a060c2ab84f303de08f414f801d041a307a00ec5570a7e15c42ba845709b610ac253401784d6097429f401589c6019411e855709e607bc23b84df092a005422385190a5a01a4019845d002e10e421e845b00ce009c2a1853f0112162408b857906fa011c12282fd00de17241ae8321105a018417b804500920f1c02a80c1003a0ce431886370b9e19d404d88791262032c016870e803b10241b5885912be00744754055878e0384031823300aa075c2a8869908120dac2e786f11066221446c406f8aae138c27981ef002a146421c849500d214b4013808906fa0b6c2a1853f0af20a14032823d022e0cac05f814280c7160c11980550d421a9433a829d013605a40b886ea8093021c02a86990d42173c33a809b00c5011604c80bd0fae1b3c40087a501de1ed2013c0150872155c28c806f004e095c1fe8478804f01bc2ab84f309c607bc032823d092a0054296851900d200cc0248047087a10e4033845b08ba005c223847709be020c1f9853b01420bf41aa835d064220b40308027008a030404383c7010201d406183390c7618dc382867501361c3c48485cd0ebd030e1b7836b0ea1020601e8080810f25544bd892b0e1a03bc47d408181c2137c1e3808702e6020433c859106720dac47580c30e05021e43c895f0e1e24244c58255005a0dac2c08554808b018423b83cb00aa1a6434f86a10b9e13942fc8675008a026c031833908120dac38088e7110a215a031c96b10ca24a4043870a808b018423b807504be0a7c0b3813f099a018c0c5804511f2046c494404586720dbc1b5874c804f018426f80c500ea097c06a829f004e059c02287e51002200c3ea86cd0fda1c841f6836b00320f1413d4045899a19bc33c86710d4e0d9c1b880450462032406040458d92123402240c9900a1ed412983ed094a15a2062c4df007a026405e80c10d9e200406187a4817b153411884070fda1f7c3cf801d0ee9026634c86a10b9e19d404c809b82e6133204cc7e50f661dec3668087805a032a037c55709e6138c0f78065047a125400a852d0a3201a40198049008e10f421c8067088e11dc26f806f01320bf420e82db08f214ec0508087013617bc11886a10cea2f1421a8167099a200c3d985050fe5026e2ab849509e60054296851900d200cc27181ef00ca08f402480470872026416d841d08f201bc23b84df0135021e2ab849509e60054296851900d200cc27181ef00ca08f40238439010e00f423c843d059e04d423b84df018a02f404dc09b01262f12062cb1b163229ac0ee832b15fe02fe48983b0817b00f453f8b811746053c174879c8133155c24a8099002a146403484f30a5a15da04cc557092a005428c806905be095c2ab849509e60054296851900d20bfa023c31b0302011c1be829f01a600fa037c4e30aae13cc0f780650092005428c843d0872019c22d84950a5a01a4019845d002e11dc060806f06fa0f7404c406f88ee155c24a84f3002a14b428c80690066138c032845d002e116c0f7843d0872019c02480c1088e0bf420e82db08f2021c29d803d017a2604484893110f2262c03785050bd102f60b980bf099a19e42fd80bd018712a4017827f14d2043c53140c1929e249447a870901de25ba04cc0150aae13cc22d84950a5a1464034803308ba005c223809912be1c3c4bd890906d60c0400c8171005e0abc23480448133155c27184f303de005428c843d0872019c22d84950a5a01a4019845d002e111c23b8099017f1bcc37680fd09522c4204cc173010219e42fd866f0c420c0c04c80bd91f6240c475836300320aba04cc303095200bc17582bd05bd02262a183f70a7d)) (q (ReplayFast.packedGroup 6 0x4a2031c06306ba0ffc053428f81860b32143c113143d010e0218a1e842f23cc14d41ff818603bc1644101866e06aa04bc2ad0202113a034c2d308ea24b421b8bd10c7217841dd83e113fa0e4415482ab1821005e10b891312fa005c61981ff0ab201a2033c2e908e22f2403386390cd6025a13ec13700cd09de174890c84bf11c42368bb484672f2431f8bcd180a185c1e4422783ee2a120f9c2d1180107be5ed8494839b061c4e441bd88ea11c45a041b393ce10ba0bac1bb0382032414f823f0b25057609b865281db04541568174812b03b416a8095005e21320abc1b5091e1922070c23301c103560ab80d48193309c06440638652018a095c1f5037a04ba088c13717b903a6013868c81bf2ba4013c0270256001406f811102ba07345298a41036603a41138a4d033a08b452841cd800a073406f815d03160d4c2b5843f04bd07360058005142d037e00280df1491070e1d582911059057609588a902ba07cc013415d8b3a0912080c2d3110d03fe2ce8b2881bf078c06f80ff0256009c00580050012014c50b818b05a603a40808a4d149e057c6118913025e07d4050813504fa0e340bb8bfc804f009c0be40df8016002406f859d00a62d145488b4905a604045a8815f122602840b7838d169e2ffc1438b52820311c41478bd101420e2410b876081e72f244918bcd17c608c206fc0df02562c8c23a802703de2d9a06fc0050256037c0138a2b08ea07bc51e40df804e0b4c06f86430386066c0d385bf092628d206fc2d3004e014c050838d01be2ff45ff8331146209dc074c46d0531025e25782cf0529009e09580270012025c07f8297042e308c2a980e9000a0402074c12b004e002404b80ff052e25f410b8c23026a0014528819d01d2073452240e9833a0cdc07940278012025c07f82171846057409584df036e25f409a8093179200142d485d7148229340748027004901a6034853e852f025c14b80fe82bb244c0ae82171846155c0a0801703522fc20e6c1cd01f10a5e0b688a885230164622427f826e03ce16980f281ff014c0028a4701fe28ba0e1c137042a0b4c06f81c3071216ac133c87b0155070e2f385df04cd040652c810114b5025e095809703c610e40e1427d94722f74528425f9472293c528810188e204020e1c00503b2293a04bc097112d04060ce8100837b04d45ee41b788e211b45cc40e5980a165c14840c581ca23a406f40978256031402980a1012e10e40fb838d036e06f45e08b6a837b06f45e08ba0836f11d41db81f717822fac5cc8ba30202155c0db40978256031402980a1001210e404b41458a922c8a04bc0970386078c46a838d033a10440de862503ea2f8c0a241c396460e340e18471180e2cc20e1c1c3167d025e1c684df04be025c13e89d513ae2dac5b4847110522f2c5fa8bd10c560b9c17283c318560d8c193427d82de2e64112c2d3051d025e1908015012e089419881f517f1097e26f8b23071a2cbc238816f17ea0cc413942258aae025c27a820d0a5e05020fccbdd16fd04ae0298224818b10e412f80c481bf11d41a386190c3e2f8c2cb8230818b014c05080c50256037c2ce81f8825704ac0058a928257167413e40c580a6028413f80c501bf037c1c6812b000a070c51f412b871a0a1c0958b4e850f0054140c331052d031614e859d018a0e3459881c385a62ffa062c5af0386031426f838d02de2cb4139855709a60cc4140849484ff09fc143429d8b3a2c8a14bc2d317f90a1e0028a3a84ff1674593427d80162a32080c63f0202245207fc13708ea18fc039859701fe1372080cc05020203da13dc5e10c5a0a9c1528323064a0f7c1de8365060e09f213bca33002a28d2139cb31002a2cb2044cb4f0c8a2c7200bc557042e244c044853f0a66155c00b426d834e16bc2ab809a84d7268c00a4219883a0862134c01516fd099e23a823084bf04dc002814b149d09560008a2e82a70bcc2a78bd88283050414f8153135109465728051150d014e0298684849f0cc400a85ba841f0cdc2d8420189a20be20bec0051495014e107824f001205f421f8c2302be0bcc292820100a604bc0a38183098505f60be88da849f083c0be851d049e10e40028a4b022203d45f18923149a11bc517424f965e2e642378296841f083c127800904aa078a127c20f02fa093c00481e311b62f6417982cf02060cc419b801516622e4c09b836d14a105f60f1820f04a2167412f817d08760014132ca4d084e292a0bec005149a22a4529813d05b2047423581b30dde29441f1817d0c9d098623583e284bf083c128800904ab00142ce8a3901ba294400a825386860cc40f380c3020509460028055145d093e21c88da848b001451741e3800a2902004c00903c5083e0ea889683f3002c54541df82be04ba096cac5014302840ef8208814304b455b8aa7041e2ac45598471014228620f0c19d0a95075e0ce8c18825b07e410481d701d6084c0cb819b154e07e455b845f180a2aac0848be50259075e0fc8ab703ae11c423a81e083af07e40eb820989e22aaa0f0caa908822aba0ebc1f904122b0c55b81dd154e078424f8445155a2ae43228abd046a2a0c0eb8ab2846b08840cd854a83f3078455b8aa70b3a07e2118c1370ca108be0a483da83fb05240b2c22102ca0f6a0eecab703be2acc0fe81dc845b0d0400a420f83c2) (q (ReplayFast.packedGroup 6 0x28e200ec2cb07b214f2009c441003a2ca400e8ae9002601cc5c4401d8882004c05b800f00ca007401a8b31087a2cac2218b33164628bc044c337045100d6007801d006a15ec0794035806a022407984730555022654e807388e603ca01ac43d006a2f8c602892308e62e842b28b6a80cb004c05b800f00e62cbc03281e9164d0196597844316662cb4606866517c611ac21e8b2b0a2e0224545865907120b2c16682cf05e2121c2a38064811308840cd8099145d01ce00980b7020a03ca01ac2210336192c0b280f902aa143409a8433139a00d429c82cc80d718fc602864b044207d40cd80f7021a029a021c46f04650076221843d04d9004e220844300862d2c00e804315d2004c0078b89165201ac2a0854a80d72e245bb8471009f2f245e685570a0601cc0f281f5021a0524412810a803b010c009800f165200745bb40438882010c03584eb009e2d4c041c1011689013e0358043163a13ac0278013001e2d14221801506622d544b9892d03722a44167843d09de058c016829a80d7010c0098b48809f010c007801301122d22021c441001e004c02180a1009e0e34041811f00d62cbc238809f1662301c591409f965e11c41c6826a80d70e3423a81f7086e03342e2861d0c5a027411182c3064e0c941e3836303ee027c23a822b17ce04a44f685f100d6074208fc38d15de2b6423880cd15e2301c57240cd871a0054198826f064a0b3c31484830a45013e0078013008602840418ae7164e2df40fb847317c22dfc0dc8b6280871104221800f0106004c0a28043023e2cbc5998471009e2cc40ce8be1122a07d40d781b5019a2a2a08fc00f0106004c0a2804308ea013c08f843d08ea18fc60281ab066e2e4c0ae8a50823f2dbc5b6819d17c224540fa81af036a2a54066c11f0ec1013e21e804f002a0cc42ab8bf5125a0e2416784790a46086424a404f802a0cc45b7897317ea19cc54a8389069203342008c1b0f960a6c01f8203037e05ea021caef15b211c42218ae515e6010c5788921180e0d2432a83890f96033402780ac80872bbc5728015087a0cc45758c170bc2010a0a2cb2716fa11cc4ee89e101262d8c21b827b06620cdc13440838026020c00780a1027205dc0a2838d03ee13040bf413995ce2c9c1db8b7a810711042218013001e020c0e3817702722cbc5968b31181a06745f1851d01f104e600780130106071c0bb8071087a2f9c0bf85e5027219145c781d71735071e5738b7b16fe04745b140838026020c0e38b2f03d310f45958b2d0a3a17f20e3c00f0026020c0bb8071087a05fc3228b8f01da293209ccb9d17462e5409c81f282ff19145b4417785422b62041c09315ce2c9c5be89e113ba2dec09c8c0d182e2f8c3328b6304f603e4198819b090a020a08fc3a5045d004e0098b4b00262ca408f800f02ee11045c4854b15d105de07a8540823f004c5748b29170e04e45b28a4905b20db421e8b8481eb00541a1834503fe0e8c1474013888202dc21e8013163a2d445a68473055e28e2009c43d088602dc220800f02fe004c23b80f516562ccc5178115055a05cc598825304e503d607a847317462e445278115055a04dc0b9847f02ee2e8207ac63f023e301407a815d022f293c0f08a5081eb2e440f08b92802711040098b2d16560adc14c40138882041431f8923180a2f3c28e8013149a102c525401381ea194c5c78013022d05fe5918b6b16ce092c602815d1481047e00a833106860d145fa8389051d041615b8506816f11040078aef15ca2b642398a1f087a2bac60b82ad04e217841988337022e0a5a05ac15909f604bc0fa81350a2900e6592803916e902962358514807304e4319400f801e2bd400d8b3508822e9411a82be801f110400780b115ea140459a811b174a1424281400f801e16cc15f400f971a003c01c81b30a1d00e6007844116a2003c01c8b1d15c228e4039811500f710f45a6403988e62c82007c11f007206cc221803902b20d6c21e84fb001e05fc09789e7056a07d41058135053e2bd45ee807b0a2a11c45c1408f82b20acc4ed8315055101ee0ac804d016a0e6c061808f070e0cc41a18a9f08f62e9a026c1f103d2042a01cc03915ea10f424f82b9056100e62218039093e01ec11c87cb02121a2c2db8309075d00e624f84430a0201ec1c480cd007208bc0d781c7016e086c052804d020a131205bc0cd016e1c4a10ec4b9150d006e0ac821104b610f427d812f13ce08142078181053e06ec00d810a823f11045d240b182b204cc4f3843d043a0a0c142811f01610ac62808a8b1536285c157c11500e50aae0018a4e846704e4119418d831a2d02154c037081a012c34e810a854b0ecc01cc41d05e200e2151c47115a10a863228aec853b1ba450f429795da02ce00a8af080cf0534059806715d902ee1c68159025e04d427d81f5087a2bac05485fd01762bb40bb8430842f085c345429587b610cc06a41b3819a02a20bfc159001e06ca054c2b313b60c54054400f89f6082c0ac812f052605fc007810a823313ec0ac812f13ce0ea408c821c84b7118c0ac81c5025e0f6c1ea819484730fcc1d7842306a901de2d7856b00ee0f4a03dc0cd0ec2311411c821b04b6013403d4063865a27ac1974059865a0cbc02c833f00c50a46148832c834b06940ca422f819a0dec3e54075863601d414d40a7845e) (ReplayFast.packedGroup 6 0x8b453c405180a229c202fca73087a11d43228a79088200541988a7b04962fd42cb8389183607d4601812717ae052409a81af0216148c0e6856c80bb1104006803914f6078453e4051884a165c036404f888215ea01cc017001a00e422081370af6110c21b863f0b5618742cb84c916fa013c04a8b98802f00340288a61002e04dc239824b0b5a165c28181f503ee297c1d6844b059e099a028c00d00ba1104577814d180607d40fb8aa7075a0efc02880ac80bb00342208059800209f45274039801a110401c4051983a0b5a01cc001022d00d61d6844b049202aa006c00d0b1a29ba006c00d0539005e2208a7a801b003412a8a6c801b00d40068051088210f400b8a7514e629ec53b80dd084e29f402f8a78802f00e400b80cb00b2017402fc529002a0cc41a18345020600cc18984ee80bb00041328a4e802f0374065400d806a110c220843d00a2005c006405194e20004520400d806a03ec169805114ea26844ce8a7b14ee11c404b892d123a003419a833305ce0b942be405185a6000413b8a4e802f0af4169800714ea29fc02880d3014229f4489815b002d01660008a50806b00d40ea8a730073000452340358886110421e803514e22dbc5b58b6708e211641c4859b065a06c45b64035834611c453d8001149d0076221801380260074220843d02b204bc09a803515c22d445a68a3908e221da01ac013006a007415e8159025e04d409981f5087a110401c80b500ca017c02e4039943e2bbc575809715c9007600e8a390026007458e847500b201ea00ec441001e004c00e8b2f08e200e200ec013006a007415e800f00d2077423a808280d301c40074059855e2b8201ac0350162003c01a81b309f60164051808e806b110400981bd001e00d401cc1a3164500d600981bd087a00d431f85970072046c28140398026003c0498321172e27e44fa806916e100d601a80b10366087201ac441002600765778ad9143e2b9421e82d315d60f044f74013802600745a48013003a00d401c808702b204cc02f812f03ea04d40fc40878882003c009801d006a00e404481dd010e2c9c23981f7045a04445d94089801e01c401a4087964e020e0fb80e680e30eac0e180588073004c00e8ae6806b004c5c1801d801e07545ab800f003a00e401a8071075211045d585010c7e17d433f8a8f044e2f82038c00f00c3074c1ca839f03b607fa01ccb57003a00e4007401d803a003a01ccbab0752110401c8061168611cc5de40619662074c1ca839f03fe2b2437a81db154900e61d4844103a60e541cf81ff08560cf4195834900c20d3c27b819b0a0218fc0ab85f5031e089c5474035801e075457a401d875202c2009c44100260074573803516b62d7c5ae8c0d0b6a10f45ac8521098e021c2284035806a18fc03884fb02b204aa01ac19d180a00d401c8bb10a962cda01cc19d05c100d60ac898901f1007600781d516ae003c08c8af5088200d400e8441006a0ea40b38be0803b06744ca401380262dfc00781d51751004e01c8083002600745a440838882004c00e805d0026007400780b502720136126812c8073004c573801d83aa003a009c441003a2e0c21e800f023200d40e9839500260cc419e80c304ea0b2201ac2890319007657a8b73001e04641d483a70071004e0a781510a621052008cc4b13dd003e009801115d2003c0ac8c15003a017c5a58159025e04d427d81f517ba2e2a00ec01302b2003c60a801115d204bc27d820d1226279c4dd89db0076103c1208b4b02b204bc09a84fb03ea11045ee8515006a00745db846b177100d612f8baf08d62eb200ec159025e04d427d820d088610f4177801d0a720e64061809f01b6042c0d784b701350046008801302b200d40078c15025e04d427d81f50886017c5aa8af317ba2e9a008c013006a003c00881591226028460a812f026a13ec0fa844100be01340328b5116922d4c238808280cb2f740328514809b2bbc572822515cd00460098159001e305401a80f5122613ec1068141087a00445708b4d168a28e40448b5280230ad40ac804d025e04d427d81f5088200445ee851517262db45288ba1055a176425184a1015209044764011856a2bac5538ae504a2287c578852101160ab43a7801102e501965bf84711741017e0ac84fb041a050402681a904c501760db84bb16f900d60098159001e279c27d8c15025e110401a813503ea10f402e8099028e05e42d181af00be021c5a78b4512ae2d2202fc515032206dc2f88b7d10522dea02ec013006a003c0ac891309f6083409789e71376103c4ed80d1007611041848241076214f412180a115ce02ec577403580260564007812f13ce30544dd803b05de110421e89db0482244c27d820d081e04d40fa805d003a0e241cc80c300ca0264007801302b2244c60a844107120194097813509f607d44f3808d028e02e40bc81ad0b46017c0d78331064a189401a862e80cb2bb45788aef15ca11ac603405d80260564007812f13ce30544dd803b05de276c120891309f60834207813503ea110c21e8441003a0e6429c80c300ca026404f80db0216026c0cd805d01f213cc2ee851f0be2063c51c84551689027e0df8531021607ac27a4099969a2e3c0528b9080cb004c0ac812f026a10f42208aed15d62bbc50f8ae5098e11ac15680fc806b2f8c2fa86530322)))) (q (q (ReplayFast.packedGroup 6 0x1b42ce8b0280db0114036402b808a001c000802a808b001c5678007160e01cc003804f05a601140ef813506da10e4586407380022c24003c01b088201cc2208001000d01ce2388475165d00ae1518ad48053020c58440078af62c9a000c0010056001c01483210882013c00280728003001c0278001150100ae01580070a0100ae003801b00ea2c5a003c0070056014c044807c8057001c029859d0056022600d8006810f0c84007400783aa003c0438473001e014c0038b10810f014c57d408388ea2bea03fc23f0936125c22089c880fb054c03c4075800a013a00ac18b0029013e52a804f010601d4029804f00ea28742ce802502a601f203ac04f00ea01fc03680830b3a0094568406d88e2020c56a859d00d9020e221859d002501fe03a80270ac101d6018804f088201d41098c2300fb01fc507407588822874510804f00ea1104512846d144e001c22081df026a308c0fa8bdd045a28a203ac039144501b60138024809f013c0368053004e2b9c027806d004e11d456c406d871e013e027806d001e075428d806c809f01b4027847108ea1612027c06d009e2c9a036cafb0ac601b40398321000d01b657d84731621006e00e801b007101160008a66800f001c018c005143e0086013838e800f020c02284390882127c583800704122c5c01883ad0ac60082018c441162e2c1c26f8031161211d43228b0f00e2155c12b8331096209d424a4031877e12f429e825702d10086586806d159d001e04180931196110421f8b07008a137c58b8075161200841c4852514ce00c4587807104ae2f5425e8573058e072c0778007070201f2010c44100422c3c018c46f017e165c56784250c45008622084df087210fc03a8b09162e01c419880f514ce00840fb826d1601008619286290b8602742188bcd17fa00c4010812280eb11d41c6816f17ea01d458740839196011426f8441093e2c1c57d807f14ce057c0198b0901060e340b78b0f050201c2041cafb0412244c58b407f8882036202fc59d162d00ce0af8c2300660bcc29280e3082d011602288cb088201145838b13159e0cdc220843f162a10e45868229144501160f188d5008a225c02f843f004e2eac19b80270226295202fc337087e0a1c5794045887205f2019cbd905e614940af81df0a76130c01d8491090100ae5678025804a110c00bcb01002b017c5848017162e009421d8b0703aa2c2c06e8b13002a01140f3803300560b22019c0330a4613bc09f8312802f302c012843b161a2c3c5838017144501b60768a2280bf2c44583802500be11c4169806d161624b403bc331066e01c2036c47100d9017e02f8b0680db13640cd819d162615ac1a0851109ed017e587843b084e2c32012c013160201b40098b09002600942388b10804b01b4012801316122c1c0d18b0a804b004c5888013086e18742f0863f0b5a01b403b8b09161e2c1c32382d1023a0ccc1a3891d027a00941c582e500be1bba03bc01300da2c2458384d9033a0b4c4968075866201c65898015162d01b60098b0100262c44036801300e201d403b407b83aa2c5a03acb0f160e047458984d903362c1c13082d9027a0cc424286ee80e3004c038807380ea2c5a038c01300e601c403cc0d914cd01b60098b0100da01de039801300e9001e0038a8880eb0754585406d802601b2039c013162d01b66058b1700da01c607a8b0701ba2c4a036cb0701ba2c4c00a8045088a0cc40f381030066100427783a3040101ae342863f026e0392034c5e70bbe08c202ec341034e0f4c03b809109ed00a602e852517b2038c1e78029054901761798bd90a4a017410b40678bc2187416987d903910196220845280bf160c070405d885601d202cc00f15a5007600e80388027004c01c400f801e00e2028c51d029500e614e800d807201440068a7114e611040ec8a7a80a3003454081d500710036220805100b2003402f81bd000e017454e806b165d017e0068211000e0144006803900f22a8c0e284330332035410280db0529017655181c5033207d40b88b3480b3003401c8059000e2e0c1d4805d0a02017c55181c50332043c0fa821f04ba1184086825880bf017459a4059801a00e400381d516fa2a5c0e2864b01d607d402c8b2680bb017c5514039888200e202cc47300b2092a01cc05d007229d202fc21100bd01760068039000e01945c48a99038a0172032c00d007203fc5c64039888200e202fc1c500bd00e6221800d007229ec540859d00e629b201cc00d00a2001c01c8aa117460714032805d80ba0662032cb3304220194561403980a2003400380390242140413e806b15390166033812880730144006800700722a8c0e282210332068402c8b3480cf30140fe405984220714231805901b6042a01cc051000e00e40068aa3038a019421e819503362b1410885011662083c5954065838a024c59a805f88c604c40ca8059025e0f54085405d83ea05c202cc1c501aa07b403f403980ba110453d8a81007229b4239805880bb2dc4220805080b303cc006405180b200342ce825480731674006c039001a2a02026c13d05b2008a01cc00d0002295200bc115055a10dc31f89230bc230142da8278801b003400b8ae0801b005c0068a6f04fa166200bc44100722984006801715ce019c5774039802e003401c805d00be29d4539804d00a2) (ReplayFast.packedGroup 5 0x8c009c013005a009c0468058805b004c0138b0680472b3c009c4430026309c21e844100d200b4039810d08fa041c1ea81870336069c0cc8499092e0b3c037832d066201c403b802315c901de3ee8af315e22f7c575407180e21f7450f402d83aa00b40c0849911a20d62039c0150026309c01c806902aa0f6c2074071800a2914572854b145901a62208013184e03240ba810f033e0a7a02fc00115b101760e18b168017002c0c5801c80af05540b0829e8017002c21480568017002c02bc057152e0754551405980f62c2202bc08d1529014e0028afa809b001404b8b1c808b0ddc06b401b800a2b3c57d80c5160d001600c8005011a078a002c01b000a291a00dc01900a62954002c0050033006c00c402585c6020a00ccb07008a137c0128b0905a62b3c511802b0b4e2f8c5e789fd054e0cc40388019161d01160128b09008a2c2c5898095160d01165838025011a2c22012c02500362c2c00d807a804b021c02f802480670b64587402586422b3c012803300f1010602e800e8033013400c8c08805f003c567402392d200aa00fcbdb003e0cb200ac023002a00bc1d5802701d20a44060402f80460054029802703c6037c573802b179e0b4c1538331066e02ca00ac045002a2c02011c0450039005600a8ace802f0b8c011806d008200bc0a48056802b2c1c00a8b0b03aa20b42a98b0906622bec13f819d045a2c4a00acb07002e2c2403b8014802f011402c8afb002e151403c4059960e0164038833101210166583819d066e09fa02bc03b14cd01160b68057099601140008027049e2b6c0488ad6808b132c0078643033605b402c8acd15f20114255405980b2132c007805705a62c2202cc4cb001e195c589816d00ae2c24321819b00b2003c5668af9095604dc2ef85db0b5618745e68023010a079402082e3005e052401d8a6480b3003c0b680571612190c0cd821500e60e242a180990a8e02bc045805901162bf409b86d700d1022e19b8681114d01ce00780730c322f8c04d84ab001e01640458acc81372bf40458af881330854055409780022c0204ac3370121024e1d080cf015901ae09b8092800300040354069800201a2049c001178d00460008010812300040d5408f80020392046c0010345022e000816a8113000414c408380022f2a03ec001179101d6000848880e70004160406d80020492027c0010c7d01165f1802b8002248a014c001086d005600080f080071654000c0150052013c0018001151611cc2208a9c8053006c00ac01500ea000454440158006013a003c24515f500060278005000e00540008028802b01d40038b17000e0004022802b002a)) (q (ReplayFast.packedGroup 4 0x2e5c2248b9e803f00440068b7b08922de200ec0670cd203140068aed05a6031409d860115d500460068005165a2c8c16c8b2b002228ba009c18b003a0034002802b0cca004c5868b11161e2c1c57d84c7006604ec03a400d801a004e000805e801b00b40068023009e06540cb8013000a070410f823704760a34032400d805a10f4016800d051a08f403f400d805a013c0208023009e110c0098005003e00346108039039e050c0aa828503060f6c0228495007a02041fd400d801a0af42208013003e27344e9849b09aa234416f4023809e004c002806100460a4c14581bb034a050c2208195003e114a011c04f001a0af401c8023051a138408781fb047a08fc02d8389004a042401d849d0095008e02780390b660184221829f00ae008c0cb8063007e00dc1fd81810742110402482f480c70ddc4e180628047013c01c8069087a16cc221819300b6024c1cb8441004600ec0c0818906b21262011c01302c60bd4011831103de0caa034c5b3088606642d181850b1e00ec4e183fa80c3081c612400d801a004c5c1400d801a0a7400680610972004c551400d802600340348061154501a600982b8809f0074002804f15f6017e0028244809f004c57a8013003a2c5c09b808f009d00b60098b168047107412340138026008c002805e8047) (q (ReplayFast.packedGroup 3 0x5401a4001800200240088079000300140008ad9000a00045918001000a0034003843901122caa000c001001500360068aed0016009c009400b80220034587800b003a004400d80588017002c1f2801e8017007c005801103ee01740088aaa803f0044029401d809a00462208007802210f40028007003a236c588401d801a007403d804700aa2bb200ec01d001a2c3c584813b05aa00a4015807d0c3a19945e680c700d90076006800500a1004e0068b9e80230044009800d003a2d3c5a28b5108922d3200ec011001a00745cc804315dd0076008800d003a2d9c5b48b7103aa02f45b1401d8022003400e801f03aa) (ReplayFast.packedGroup 2 0x8007001e00c40048afb026e2c1c00182d30c7201f42d48bcd002d000e0008031001e2c2400581f50012001c57d81370006066c0028197012d0016000800b03ea003c003803115f607dc0028b1680170004007800700622bec0358009800200ba003c01900421a1400c40059556))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19584 : (runProg 6 (evenMask 217) (s19584,get4 s19584 0) p19584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h6 h9 h35 h50 h51 h57 h61 h66 h70 h74 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have good : Claims4 f s19584 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5188,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1501,Z6664,Z1501,Z1501⟩,(R u112 Z2435 112),Z3616⟩,⟨⟨(R Z563 u67 67),Z5330,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1642 32),(R (R (R Z7144 u35 35) u61 61) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2749,Z3848⟩,⟨⟨(R u3 Z944 3),Z5574,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u48 Z2035 48),(R (R Z7579 u35 35) u99 99),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3006,Z4864⟩,⟨⟨(R u96 Z1241 96),Z5858,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2281 112),(R (R Z7774 u35 35) u99 99),(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u48 (R u32 Z3274 32) 48),Z5072⟩⟩,⟨⟨⟨(R u6 Z267 6),Z5224,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u32 Z1520 32),(R Z6807 u68 68),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2476 112),Z3680⟩,⟨⟨Z654,Z5376,Z654,Z654⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z7368 u35 35) u99 99),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,Z2789,Z3877⟩,⟨⟨Z1042,Z5671,Z1042,Z1042⟩,⟨Z2083,(R Z7642 u61 61),Z2083,Z2083⟩,Z3054,Z4917⟩,⟨⟨Z1337,(R (R Z6135 u35 35) u99 99),Z1337,Z1337⟩,⟨Z2334,(R (R Z7791 u35 35) u99 99),Z2334,Z2334⟩,Z3339,Z5109⟩⟩,⟨⟨⟨Z353,Z5260,Z353,Z353⟩,⟨(R u96 Z1559 96),(R (R (R (R Z6839 u35 35) u68 68) u98 98) u99 99),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u115 (R u113 Z2614 113) 115),Z3735⟩,⟨⟨Z737,Z5405,Z737,Z737⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7458 u35 35) u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2833,Z4751⟩,⟨⟨Z1130,Z5743,Z1130,Z1130⟩,⟨(R u74 Z2172 74),(R Z7684 u61 61),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3155 u117 117),Z5000⟩,⟨⟨Z1397,(R (R (R Z6368 u35 35) u82 82) u99 99),Z1397,Z1397⟩,(R u48 Z2352 48),Z3439,Z5142⟩⟩,⟨⟨⟨Z512,Z5292,Z512,Z512⟩,⟨(R u96 Z1602 96),(R (R (R Z7086 u35 35) u82 82) u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2671,Z3794⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5537,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R (R Z7513 u35 35) u82 82) u99 99),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z2958,Z4793⟩,⟨⟨Z1191,Z5785,Z1191,Z1191⟩,⟨Z2242,(R Z7726 u61 61),Z2242,Z2242⟩,Z3211,Z5053⟩,⟨⟨(R u32 Z1431 32),(R (R Z6571 u35 35) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2403 48),Z3496,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5196,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1505,(R Z6710 u61 61),Z1505,Z1505⟩,(R u48 Z2457 48),Z3620⟩,⟨⟨(R Z591 u10 10),Z5337,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1647 96),(R (R Z7323 u35 35) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2757 u50 50),Z3858⟩,⟨⟨(R u115 Z980 115),Z5582,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u48 Z2045 48),(R (R Z7597 u35 35) u99 99),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3025 u51 51) u57 57),Z4881⟩,⟨⟨(R u96 Z1247 96),Z5870,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2295,(R (R Z7778 u35 35) u99 99),Z2295,Z2295⟩,(R u112 (R u96 Z3300 96) 112),Z5080⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5231,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1530 32),(R Z6815 u68 68),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2480 112),Z3701⟩,⟨⟨(R Z668 u69 69),Z5389,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1830,Z7411,Z1830,Z1830⟩,Z2797,Z3881⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5689,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z2110,(R (R Z7653 u35 35) u99 99),Z2110,Z2110⟩,Z3080,Z4929⟩,⟨⟨(R u74 Z1349 74),(R (R Z6260 u35 35) u99 99),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2339,(R (R (R Z7795 u35 35) u61 61) u99 99),Z2339,Z2339⟩,Z3375,Z5122⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5265,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1574 32),(R (R (R Z6849 u35 35) u68 68) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2645,Z3760⟩,⟨⟨Z747,Z5414,Z747,Z747⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7487 u61 61),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,Z2864,Z4761⟩,⟨⟨Z1148,Z5761,Z1148,Z1148⟩,⟨Z2189,(R (R Z7697 u35 35) u99 99),Z2189,Z2189⟩,Z3175,Z5014⟩,⟨⟨Z1406,(R (R Z6416 u35 35) u99 99),Z1406,Z1406⟩,(R u48 Z2362 48),Z3452,Z5146⟩⟩,⟨⟨⟨Z522,Z5298,Z522,Z522⟩,⟨(R u96 Z1606 96),Z7103,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R Z2680 u114 114),Z3816⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5548,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1993,(R (R (R Z7532 u35 35) u82 82) u99 99),Z1993,Z1993⟩,(R (R Z2971 u50 50) u57 57),Z4820⟩,⟨⟨(R u32 Z1206 32),Z5816,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2249 48),(R (R (R Z7736 u35 35) u98 98) u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3235 u61 61),Z5059⟩,⟨⟨(R u96 Z1446 96),(R (R Z6584 u35 35) u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2407 48),Z3525,Z5172⟩⟩⟩,⟨⟨⟨⟨(R u3 Z149 3),Z5201,(R u3 Z149 3),(R u3 Z149 3)⟩,⟨Z1509,(R Z6737 u68 68),Z1509,Z1509⟩,(R u48 Z2462 48),Z3639⟩,⟨⟨(R Z616 u68 68),Z5356,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1651 96),(R (R Z7344 u35 35) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2776,Z3863⟩,⟨⟨Z993,Z5616,Z993,Z993⟩,⟨(R u112 Z2058 112),(R (R Z7601 u35 35) u99 99),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u115 Z3033 115),Z4900⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z5994 u35 35) u68 68) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2318 u61 61),(R (R Z7783 u35 35) u99 99),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3318,Z5086⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5247,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1534 32),(R Z6823 u68 68),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2484 112),Z3707⟩,⟨⟨(R u6 Z679 6),Z5394,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z7435 u35 35) u99 99),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,(R u115 Z2818 115),Z3885⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5703,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z2136,(R (R Z7657 u35 35) u99 99),Z2136,Z2136⟩,Z3094,Z4936⟩,⟨⟨Z1374,Z6278,Z1374,Z1374⟩,⟨Z2343,Z7808,Z2343,Z2343⟩,Z3393,Z5133⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z5270,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u32 Z1578 32),(R (R (R Z6853 u35 35) u68 68) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2649 u50 50) u51 51),Z3764⟩,⟨⟨Z768,Z5480,Z768,Z768⟩,⟨Z1930,(R Z7493 u82 82),Z1930,Z1930⟩,Z2878,Z4768⟩,⟨⟨Z1175,Z5768,Z1175,Z1175⟩,⟨Z2228,(R (R Z7701 u35 35) u99 99),Z2228,Z2228⟩,(R Z3181 u61 61),Z5019⟩,⟨⟨Z1410,(R (R Z6498 u35 35) u99 99),Z1410,Z1410⟩,(R u112 Z2377 112),Z3463,Z5151⟩⟩,⟨⟨⟨(R u3 Z532 3),Z5303,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u32 Z1629 32),(R (R (R Z7128 u35 35) u98 98) u99 99),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u49 Z2693 49),Z3827⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5562,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z2018,(R (R (R Z7536 u35 35) u82 82) u99 99),Z2018,Z2018⟩,Z2991,Z4839⟩,⟨⟨(R u32 Z1218 32),Z5834,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2259 48),(R (R (R (R Z7740 u35 35) u61 61) u98 98) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3250,Z5064⟩,⟨⟨(R u96 Z1457 96),(R (R Z6594 u35 35) u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2411 48),Z3559,Z5178⟩⟩⟩,⟨⟨⟨⟨Z160,Z5206,Z160,Z160⟩,⟨Z1513,(R (R (R Z6784 u35 35) u68 68) u99 99),Z1513,Z1513⟩,(R u112 Z2472 112),Z3661⟩,⟨⟨Z628,Z5361,Z628,Z628⟩,⟨(R u96 Z1655 96),(R (R Z7363 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2783 u114 114) u117 117),Z3873⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5658,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u112 Z2070 112),Z7610,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u115 Z3043 115),Z4910⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R Z6020 u68 68),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2329,(R (R Z7787 u35 35) u99 99),Z2329,Z2329⟩,Z3331,Z5100⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5253,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1548 96),(R (R (R Z6830 u35 35) u68 68) u99 99),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u115 (R u113 Z2602 113) 115),Z3713⟩,⟨⟨(R Z721 u70 70),Z5399,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z7454 u35 35) u99 99),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,Z2822,Z4743⟩,⟨⟨Z1102,Z5712,Z1102,Z1102⟩,⟨(R Z2159 u10 10),Z7663,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3141,Z4950⟩,⟨⟨Z1385,(R (R Z6314 u35 35) u99 99),Z1385,Z1385⟩,⟨Z2347,Z7827,Z2347,Z2347⟩,Z3399,Z5138⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5275,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u32 Z1582 32),(R Z6865 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u115 Z2661 115),Z3771⟩,⟨⟨Z774,Z5522,Z774,Z774⟩,⟨(R u6 Z1943 6),(R (R (R Z7503 u35 35) u82 82) u99 99),(R u6 Z1943 6),(R u6 Z1943 6)⟩,Z2890,Z4779⟩,⟨⟨Z1186,Z5775,Z1186,Z1186⟩,⟨Z2238,Z7706,Z2238,Z2238⟩,Z3191,Z5038⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z6536 u35 35) u98 98) u99 99),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2388 112),Z3489,Z5156⟩⟩,⟨⟨⟨Z557,Z5308,Z557,Z557⟩,⟨(R u32 Z1636 32),(R (R Z7140 u35 35) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2742,Z3831⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5568,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z2028 u99 99),(R Z7568 u98 98),(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R (R Z2997 u114 114) u121 121),Z4860⟩,⟨⟨(R u96 Z1232 96),Z5842,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2274 112),(R (R Z7770 u35 35) u99 99),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3260,Z5068⟩,⟨⟨Z1497,(R (R (R Z6599 u35 35) u61 61) u99 99),Z1497,Z1497⟩,(R u112 Z2431 112),Z3575,Z5183⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5189,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1502,(R Z6670 u61 61),Z1502,Z1502⟩,(R u112 Z2436 112),Z3617⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5333,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7298 u35 35) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2750,Z3852⟩,⟨⟨Z967,Z5575,Z967,Z967⟩,⟨(R u48 Z2038 48),Z7580,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3009,Z4866⟩,⟨⟨(R u96 Z1242 96),Z5859,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2285 112),(R (R (R Z7775 u35 35) u61 61) u99 99),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5076⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z5225,(R u6 (R (R Z270 u2 2) u5 5) 6),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨(R u32 Z1521 32),(R (R (R Z6809 u35 35) u68 68) u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2477 112),Z3684⟩,⟨⟨Z660,Z5378,Z660,Z660⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z7369 u35 35) u61 61) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2791,Z3878⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5679,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z7643 u35 35) u98 98) u99 99),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3075,Z4921⟩,⟨⟨(R u74 Z1339 74),(R (R Z6136 u35 35) u99 99),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2335,(R (R Z7792 u35 35) u99 99),Z2335,Z2335⟩,Z3340,Z5110⟩⟩,⟨⟨⟨(R u6 Z365 6),Z5262,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨(R u96 Z1560 96),(R (R Z6842 u68 68) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u115 (R u113 Z2616 113) 115),Z3756⟩,⟨⟨Z738,Z5406,Z738,Z738⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7459 u35 35) u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R Z2837 u117 117),Z4752⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5744,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u74 Z2178 74),(R Z7686 u61 61),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R (R Z3156 u117 117) u121 121),Z5001⟩,⟨⟨Z1398,(R Z6380 u82 82),Z1398,Z1398⟩,(R u48 Z2359 48),Z3445,Z5143⟩⟩,⟨⟨⟨(R u3 Z517 3),Z5293,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u96 Z1603 96),(R Z7091 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2672,Z3799⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5543,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1977,(R Z7516 u82 82),Z1977,Z1977⟩,Z2959,Z4795⟩,⟨⟨Z1198,Z5787,Z1198,Z1198⟩,⟨(R u48 Z2243 48),(R (R (R Z7733 u35 35) u98 98) u99 99),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3228,Z5055⟩,⟨⟨(R u32 Z1432 32),(R (R Z6572 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2404 48),Z3515,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5197,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1506,(R Z6732 u68 68),Z1506,Z1506⟩,(R u48 Z2458 48),Z3632⟩,⟨⟨(R u74 Z594 74),Z5338,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1648 96),(R (R Z7334 u35 35) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R Z2759 u50 50),Z3859⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5585,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u48 Z2047 48),(R (R Z7598 u35 35) u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u115 Z3030 115),Z4885⟩,⟨⟨Z1254,Z5871,Z1254,Z1254⟩,⟨Z2306,(R (R Z7779 u35 35) u99 99),Z2306,Z2306⟩,(R u112 (R u96 Z3306 96) 112),Z5081⟩⟩,⟨⟨⟨Z308,Z5233,Z308,Z308⟩,⟨(R u32 Z1531 32),(R Z6818 u68 68),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2481 112),Z3703⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5390,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1832,(R (R Z7414 u35 35) u99 99),Z1832,Z1832⟩,Z2802,Z3882⟩,⟨⟨Z1070,Z5691,Z1070,Z1070⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7654 u35 35) u99 99),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,Z3081,Z4930⟩,⟨⟨(R u74 Z1352 74),Z6270,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2340,(R (R (R Z7796 u35 35) u61 61) u99 99),Z2340,Z2340⟩,Z3378,Z5127⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5266,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1575 32),(R (R (R Z6850 u35 35) u68 68) u99 99),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2646,Z3761⟩,⟨⟨Z749,Z5416,Z749,Z749⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7490 u82 82),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,Z2865,Z4763⟩,⟨⟨Z1161,Z5764,Z1161,Z1161⟩,⟨Z2205,(R (R Z7698 u35 35) u99 99),Z2205,Z2205⟩,Z3176,Z5015⟩,⟨⟨Z1407,(R (R Z6458 u35 35) u99 99),Z1407,Z1407⟩,(R u48 Z2364 48),Z3454,Z5147⟩⟩,⟨⟨⟨(R u3 Z529 3),Z5299,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1607 96),Z7105,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u49 Z2682 49),Z3821⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5549,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2001,(R (R (R Z7533 u35 35) u82 82) u99 99),Z2001,Z2001⟩,Z2984,Z4822⟩,⟨⟨(R u32 Z1209 32),Z5819,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z7737 u35 35) u98 98) u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3236,Z5061⟩,⟨⟨(R u96 Z1450 96),(R (R Z6588 u35 35) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2408 48),Z3553,Z5173⟩⟩⟩,⟨⟨⟨⟨(R u3 Z151 3),Z5202,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨Z1510,(R (R (R Z6739 u35 35) u68 68) u99 99),Z1510,Z1510⟩,(R u48 Z2468 48),Z3641⟩,⟨⟨Z618,Z5357,Z618,Z618⟩,⟨(R u96 Z1652 96),Z7345,(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2780,Z3864⟩,⟨⟨Z999,Z5624,Z999,Z999⟩,⟨(R u112 Z2064 112),(R (R Z7602 u35 35) u99 99),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u115 Z3034 115),Z4902⟩,⟨⟨Z1281,(R (R (R Z5996 u35 35) u68 68) u99 99),Z1281,Z1281⟩,⟨(R Z2319 u61 61),(R (R Z7784 u35 35) u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3322,Z5087⟩⟩,⟨⟨⟨Z320,Z5248,Z320,Z320⟩,⟨(R u32 Z1535 32),(R Z6824 u68 68),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2485 112),Z3708⟩,⟨⟨(R u6 Z680 6),Z5395,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z7444 u35 35) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,(R u115 Z2819 115),Z3886⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5704,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z2138,(R (R Z7658 u35 35) u99 99),Z2138,Z2138⟩,Z3101,Z4940⟩,⟨⟨Z1375,Z6282,Z1375,Z1375⟩,⟨Z2344,Z7812,Z2344,Z2344⟩,Z3394,Z5134⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z5271,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u32 Z1579 32),(R (R (R Z6854 u35 35) u68 68) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2651 u50 50) u51 51),Z3765⟩,⟨⟨Z770,Z5488,Z770,Z770⟩,⟨(R u6 Z1931 6),(R Z7494 u82 82),(R u6 Z1931 6),(R u6 Z1931 6)⟩,Z2879,Z4773⟩,⟨⟨Z1177,Z5770,Z1177,Z1177⟩,⟨Z2231,(R (R Z7702 u35 35) u99 99),Z2231,Z2231⟩,(R Z3182 u61 61),Z5029⟩,⟨⟨Z1411,(R (R Z6500 u35 35) u99 99),Z1411,Z1411⟩,(R u112 Z2378 112),Z3465,Z5152⟩⟩,⟨⟨⟨Z544,Z5304,Z544,Z544⟩,⟨(R u32 Z1630 32),(R (R Z7137 u35 35) u99 99),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u49 Z2694 49),Z3828⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5563,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z2019,(R (R (R Z7537 u35 35) u82 82) u99 99),Z2019,Z2019⟩,(R (R Z2993 u114 114) u121 121),Z4847⟩,⟨⟨(R u32 Z1219 32),Z5836,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2260 48),(R (R Z7747 u61 61) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3251,Z5065⟩,⟨⟨(R u96 Z1458 96),(R (R Z6596 u35 35) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2428 112),Z3560,Z5179⟩⟩⟩,⟨⟨⟨⟨Z161,Z5211,Z161,Z161⟩,⟨Z1514,(R Z6787 u68 68),Z1514,Z1514⟩,(R u112 Z2473 112),Z3665⟩,⟨⟨Z634,Z5362,Z634,Z634⟩,⟨(R u96 Z1656 96),(R (R Z7364 u35 35) u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2785 u114 114) u117 117),Z3874⟩,⟨⟨(R Z1037 u82 82),Z5668,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u112 Z2071 112),Z7628,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3044,Z4914⟩,⟨⟨Z1307,(R (R Z6026 u61 61) u68 68),Z1307,Z1307⟩,⟨Z2330,(R (R Z7788 u35 35) u99 99),Z2330,Z2330⟩,Z3333,Z5104⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5256,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1549 96),(R Z6831 u68 68),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u115 (R u113 Z2603 113) 115),Z3715⟩,⟨⟨Z724,Z5401,Z724,Z724⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z7455 u35 35) u99 99),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,Z2823,Z4744⟩,⟨⟨(R u6 Z1105 6),Z5720,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R Z2162 u10 10),Z7678,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3147,Z4992⟩,⟨⟨Z1388,Z6340,Z1388,Z1388⟩,⟨(R u48 Z2349 48),(R Z7845 u61 61),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3433,Z5139⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5280,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1599 96),(R Z6866 u68 68),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u115 Z2662 115),Z3773⟩,⟨⟨Z775,Z5526,Z775,Z775⟩,⟨Z1953,(R Z7504 u82 82),Z1953,Z1953⟩,Z2891,Z4782⟩,⟨⟨Z1187,Z5776,Z1187,Z1187⟩,⟨(R Z2239 u99 99),Z7707,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3207,Z5040⟩,⟨⟨(R u32 Z1425 32),(R Z6548 u98 98),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2389 112),Z3491,Z5160⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5309,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1638 32),(R (R Z7141 u35 35) u99 99),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2743,Z3832⟩,⟨⟨Z936,Z5570,Z936,Z936⟩,⟨(R Z2029 u99 99),(R (R Z7569 u35 35) u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R Z2998 u114 114),Z4861⟩,⟨⟨(R u96 Z1235 96),Z5848,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2275 112),(R (R Z7771 u35 35) u99 99),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3261,Z5069⟩,⟨⟨Z1498,(R (R (R Z6600 u35 35) u61 61) u99 99),Z1498,Z1498⟩,(R u112 Z2432 112),Z3613,Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5192,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1503,(R Z6686 u61 61),Z1503,Z1503⟩,(R u112 Z2437 112),Z3618⟩,⟨⟨(R Z588 u10 10),Z5334,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1645 96),(R Z7306 u61 61),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2754,Z3854⟩,⟨⟨(R u115 Z969 115),Z5576,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u48 Z2039 48),Z7582,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3018,Z4875⟩,⟨⟨(R u96 Z1244 96),Z5862,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2287 112),(R (R Z7776 u35 35) u99 99),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5077⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z5229,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u32 Z1522 32),(R Z6810 u68 68),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2478 112),Z3697⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5380,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7396 u61 61),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2795,Z3879⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5685,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7651 u61 61) u98 98),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3077,Z4926⟩,⟨⟨Z1340,Z6146,Z1340,Z1340⟩,⟨Z2337,(R (R (R Z7793 u35 35) u61 61) u99 99),Z2337,Z2337⟩,Z3341,Z5113⟩⟩,⟨⟨⟨Z378,Z5263,Z378,Z378⟩,⟨Z1572,(R (R Z6844 u68 68) u98 98),Z1572,Z1572⟩,(R u115 (R Z2626 u99 99) 115),Z3758⟩,⟨⟨Z739,Z5407,Z739,Z739⟩,⟨Z1899,(R (R (R Z7460 u35 35) u61 61) u99 99),Z1899,Z1899⟩,Z2840,Z4757⟩,⟨⟨(R Z1145 u70 70),Z5745,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u74 Z2181 74),(R (R (R Z7688 u35 35) u98 98) u99 99),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R (R Z3157 u117 117) u121 121),Z5007⟩,⟨⟨Z1400,(R Z6384 u82 82),Z1400,Z1400⟩,(R u48 Z2360 48),Z3447,Z5144⟩⟩,⟨⟨⟨Z518,Z5294,Z518,Z518⟩,⟨(R u96 Z1604 96),(R Z7097 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2673,Z3810⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5544,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1980,(R (R (R (R Z7522 u35 35) u82 82) u98 98) u99 99),Z1980,Z1980⟩,Z2965,Z4797⟩,⟨⟨Z1199,Z5813,Z1199,Z1199⟩,⟨(R u48 Z2247 48),(R (R (R Z7734 u35 35) u98 98) u99 99),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3233 u61 61),Z5057⟩,⟨⟨(R u96 Z1440 96),(R (R Z6576 u35 35) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2405 48),Z3521,Z5168⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z5198,(R (R u3 Z113 3) u35 35),(R (R u3 Z113 3) u35 35)⟩,⟨Z1507,(R Z6733 u68 68),Z1507,Z1507⟩,(R u48 Z2460 48),Z3635⟩,⟨⟨(R u74 Z595 74),Z5339,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1649 96),Z7335,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2774,Z3860⟩,⟨⟨Z989,Z5597,Z989,Z989⟩,⟨(R u48 Z2048 48),(R (R Z7599 u35 35) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3031,Z4887⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5943,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2313,(R (R (R Z7781 u35 35) u61 61) u99 99),Z2313,Z2313⟩,(R u112 (R u96 Z3309 96) 112),Z5082⟩⟩,⟨⟨⟨Z309,Z5234,Z309,Z309⟩,⟨(R u32 Z1532 32),(R (R Z6819 u68 68) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2482 112),Z3704⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5391,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1834,(R (R Z7425 u35 35) u99 99),Z1834,Z1834⟩,Z2807,Z3883⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5692,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7655 u35 35) u99 99),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,Z3092,Z4932⟩,⟨⟨(R Z1355 u82 82),Z6272,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2341,Z7798,Z2341,Z2341⟩,Z3380,Z5131⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5267,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1576 32),(R (R (R Z6851 u35 35) u68 68) u99 99),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2647,Z3762⟩,⟨⟨Z761,Z5417,Z761,Z761⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z7491 u82 82) u98 98),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,Z2866,Z4764⟩,⟨⟨Z1164,Z5765,Z1164,Z1164⟩,⟨(R Z2214 u35 35),(R (R Z7699 u35 35) u99 99),(R Z2214 u35 35),(R Z2214 u35 35)⟩,(R Z3179 u61 61),Z5017⟩,⟨⟨Z1408,(R (R Z6460 u35 35) u99 99),Z1408,Z1408⟩,(R u112 Z2375 112),Z3456,Z5149⟩⟩,⟨⟨⟨(R u3 Z530 3),Z5301,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1608 96),(R (R Z7109 u35 35) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u49 Z2687 49),Z3823⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5550,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z2002 u35 35),(R (R (R Z7534 u35 35) u82 82) u99 99),(R Z2002 u35 35),(R Z2002 u35 35)⟩,Z2985,Z4824⟩,⟨⟨(R u32 Z1210 32),Z5832,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2254 48),(R (R (R Z7738 u35 35) u98 98) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3248,Z5062⟩,⟨⟨(R u96 Z1451 96),(R (R Z6591 u35 35) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2409 48),Z3555,Z5174⟩⟩⟩,⟨⟨⟨⟨Z158,Z5203,Z158,Z158⟩,⟨Z1511,(R Z6741 u68 68),Z1511,Z1511⟩,(R u48 Z2469 48),Z3658⟩,⟨⟨Z621,Z5359,Z621,Z621⟩,⟨(R u96 Z1653 96),(R (R (R Z7353 u35 35) u98 98) u99 99),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2781 u114 114) u117 117),Z3866⟩,⟨⟨Z1005,Z5649,Z1005,Z1005⟩,⟨(R u112 Z2065 112),(R (R Z7603 u35 35) u99 99),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3035,Z4904⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z6008 u68 68),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2326,(R (R Z7785 u35 35) u99 99),Z2326,Z2326⟩,Z3326,Z5091⟩⟩,⟨⟨⟨Z346,Z5250,Z346,Z346⟩,⟨(R u96 Z1546 96),(R Z6826 u68 68),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2487 112),Z3710⟩,⟨⟨(R Z694 u10 10),Z5396,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R Z7452 u61 61) u98 98),(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,(R u115 Z2820 115),Z4733⟩,⟨⟨Z1095,Z5706,Z1095,Z1095⟩,⟨Z2141,(R (R (R Z7659 u35 35) u61 61) u99 99),Z2141,Z2141⟩,Z3103,Z4946⟩,⟨⟨Z1376,(R Z6290 u61 61),Z1376,Z1376⟩,⟨Z2345,Z7823,Z2345,Z2345⟩,Z3395,Z5136⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5272,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1580 32),(R (R (R (R Z6855 u35 35) u61 61) u68 68) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2652 u50 50) u51 51),Z3767⟩,⟨⟨Z771,Z5505,Z771,Z771⟩,⟨(R u6 Z1934 6),(R Z7497 u82 82),(R u6 Z1934 6),(R u6 Z1934 6)⟩,Z2882,Z4774⟩,⟨⟨Z1180,Z5772,Z1180,Z1180⟩,⟨(R Z2236 u99 99),(R (R Z7703 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3184,Z5032⟩,⟨⟨Z1412,(R (R (R Z6533 u35 35) u98 98) u99 99),Z1412,Z1412⟩,(R u112 Z2385 112),Z3467,Z5153⟩⟩,⟨⟨⟨Z545,Z5305,Z545,Z545⟩,⟨(R u32 Z1633 32),(R (R Z7138 u35 35) u99 99),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u49 Z2700 49),Z3829⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5564,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z2024 u99 99),(R (R (R (R Z7538 u35 35) u61 61) u82 82) u99 99),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R (R Z2994 u114 114) u121 121),Z4848⟩,⟨⟨(R u32 Z1221 32),Z5839,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2261 48),(R (R Z7762 u61 61) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3252,Z5066⟩,⟨⟨Z1466,(R (R (R Z6597 u35 35) u61 61) u99 99),Z1466,Z1466⟩,(R u112 Z2429 112),Z3561,Z5181⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z5217,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1515,(R (R Z6793 u68 68) u82 82),Z1515,Z1515⟩,(R u112 Z2474 112),Z3668⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5368,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1657 96),(R (R Z7366 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2786 u114 114),Z3875⟩,⟨⟨(R Z1040 u68 68),Z5669,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u112 Z2073 112),(R (R Z7634 u35 35) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u115 Z3045 115),Z4915⟩,⟨⟨Z1316,(R (R Z6133 u35 35) u99 99),Z1316,Z1316⟩,⟨Z2331,(R (R Z7789 u35 35) u99 99),Z2331,Z2331⟩,Z3335,Z5107⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5258,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1556 96),(R Z6833 u68 68),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u115 (R u113 Z2605 113) 115),Z3719⟩,⟨⟨Z735,Z5402,Z735,Z735⟩,⟨Z1871,(R (R Z7456 u35 35) u99 99),Z1871,Z1871⟩,(R u115 Z2830 115),Z4745⟩,⟨⟨(R u6 Z1114 6),Z5727,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z2165,(R Z7681 u61 61),Z2165,Z2165⟩,(R (R Z3152 u117 117) u121 121),Z4994⟩,⟨⟨Z1389,(R Z6348 u61 61),Z1389,Z1389⟩,⟨(R u48 Z2350 48),(R Z7850 u61 61),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3434,Z5140⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5286,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1600 96),(R (R Z7059 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u115 Z2663 115),Z3774⟩,⟨⟨Z777,Z5529,Z777,Z777⟩,⟨Z1958,(R Z7505 u82 82),Z1958,Z1958⟩,Z2892,Z4789⟩,⟨⟨Z1188,Z5777,Z1188,Z1188⟩,⟨(R Z2240 u99 99),Z7708,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3208,Z5043⟩,⟨⟨(R u32 Z1426 32),(R (R Z6569 u35 35) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2401,Z3493,Z5164⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5312,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1639 32),(R (R Z7142 u35 35) u99 99),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2744,Z3842⟩,⟨⟨Z941,Z5571,Z941,Z941⟩,⟨Z2030,Z7571,Z2030,Z2030⟩,Z2999,Z4862⟩,⟨⟨(R u96 Z1236 96),Z5849,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2279 112),(R (R Z7772 u35 35) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3262,Z5070⟩,⟨⟨Z1499,Z6632,Z1499,Z1499⟩,(R u112 Z2433 112),Z3614,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5194,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1504,(R Z6698 u61 61),Z1504,Z1504⟩,(R u48 Z2456 48),Z3619⟩,⟨⟨Z590,Z5336,Z590,Z590⟩,⟨(R u96 Z1646 96),(R (R (R Z7311 u35 35) u82 82) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2755 u50 50),Z3856⟩,⟨⟨(R u115 Z971 115),Z5581,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u48 Z2041 48),(R (R (R Z7588 u35 35) u98 98) u99 99),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3023 u51 51) u57 57),Z4877⟩,⟨⟨(R u96 Z1245 96),Z5865,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2292,(R (R Z7777 u35 35) u99 99),Z2292,Z2292⟩,(R u48 (R u32 Z3284 32) 48),Z5078⟩⟩,⟨⟨⟨Z300,Z5230,Z300,Z300⟩,⟨(R u32 Z1523 32),(R Z6813 u68 68),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2479 112),Z3699⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5381,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z7402 u35 35) u82 82) u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2796,Z3880⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5687,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7652 u35 35) u99 99),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3078,Z4927⟩,⟨⟨(R u74 Z1343 74),(R (R Z6258 u35 35) u99 99),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2338,(R (R Z7794 u35 35) u99 99),Z2338,Z2338⟩,Z3372,Z5116⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5264,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1573 32),(R (R (R Z6848 u35 35) u68 68) u99 99),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2628,Z3759⟩,⟨⟨Z740,Z5413,Z740,Z740⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7482 u61 61),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2841,Z4758⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5746,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R Z2183 u98 98),(R (R Z7696 u61 61) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3158,Z5013⟩,⟨⟨Z1403,(R (R Z6414 u35 35) u99 99),Z1403,Z1403⟩,(R u48 Z2361 48),Z3451,Z5145⟩⟩,⟨⟨⟨Z519,Z5296,Z519,Z519⟩,⟨(R u96 Z1605 96),(R (R Z7098 u35 35) u99 99),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2674,Z3813⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5547,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1991,(R (R (R Z7531 u35 35) u82 82) u99 99),Z1991,Z1991⟩,(R (R Z2970 u50 50) u57 57),Z4816⟩,⟨⟨Z1201,Z5815,Z1201,Z1201⟩,⟨(R u48 Z2248 48),(R (R (R Z7735 u35 35) u98 98) u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3234 u61 61),Z5058⟩,⟨⟨(R u96 Z1444 96),(R (R Z6580 u35 35) u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2406 48),Z3524,Z5170⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5200,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨Z1508,(R Z6735 u68 68),Z1508,Z1508⟩,(R u48 Z2461 48),Z3637⟩,⟨⟨(R u74 Z607 74),Z5353,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1650 96),(R Z7342 u61 61),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2775,Z3861⟩,⟨⟨Z992,Z5603,Z992,Z992⟩,⟨(R u48 Z2050 48),(R (R Z7600 u35 35) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3032,Z4899⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5951 u61 61),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2317,(R (R Z7782 u35 35) u99 99),Z2317,Z2317⟩,(R u112 (R u96 Z3310 96) 112),Z5083⟩⟩,⟨⟨⟨Z310,Z5242,Z310,Z310⟩,⟨(R u32 Z1533 32),(R (R (R Z6820 u35 35) u68 68) u99 99),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2483 112),Z3706⟩,⟨⟨Z671,Z5393,Z671,Z671⟩,⟨(R Z1843 u35 35),Z7430,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R Z2810 u51 51),Z3884⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5702,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z7656 u35 35) u99 99),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z3093,Z4935⟩,⟨⟨Z1360,Z6274,Z1360,Z1360⟩,⟨Z2342,Z7799,Z2342,Z2342⟩,Z3392,Z5132⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5269,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1577 32),(R (R (R Z6852 u35 35) u68 68) u99 99),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2648,Z3763⟩,⟨⟨Z765,Z5459,Z765,Z765⟩,⟨Z1924,(R (R (R Z7492 u35 35) u82 82) u99 99),Z1924,Z1924⟩,Z2870,Z4766⟩,⟨⟨Z1167,Z5766,Z1167,Z1167⟩,⟨Z2219,(R (R Z7700 u35 35) u99 99),Z2219,Z2219⟩,(R Z3180 u61 61),Z5018⟩,⟨⟨Z1409,Z6476,Z1409,Z1409⟩,(R u112 Z2376 112),Z3460,Z5150⟩⟩,⟨⟨⟨Z531,Z5302,Z531,Z531⟩,⟨(R u32 Z1628 32),(R (R Z7119 u35 35) u99 99),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u49 Z2688 49),Z3826⟩,⟨⟨Z894,Z5560,Z894,Z894⟩,⟨Z2007,(R (R (R Z7535 u35 35) u82 82) u99 99),Z2007,Z2007⟩,Z2988,Z4825⟩,⟨⟨(R u32 Z1215 32),Z5833,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2255 48),(R (R (R Z7739 u35 35) u98 98) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3249,Z5063⟩,⟨⟨(R u96 Z1452 96),(R (R Z6592 u35 35) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2410 48),Z3557,Z5177⟩⟩⟩,⟨⟨⟨⟨Z159,Z5204,Z159,Z159⟩,⟨Z1512,(R (R (R Z6770 u35 35) u68 68) u99 99),Z1512,Z1512⟩,(R u48 Z2471 48),Z3660⟩,⟨⟨Z622,Z5360,Z622,Z622⟩,⟨(R u96 Z1654 96),(R (R Z7362 u35 35) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2782 u114 114) u117 117),Z3868⟩,⟨⟨Z1014,Z5651,Z1014,Z1014⟩,⟨(R u112 Z2067 112),(R (R (R Z7604 u35 35) u61 61) u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u115 Z3042 115),Z4909⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R Z6018 u68 68),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2328,(R (R (R Z7786 u35 35) u61 61) u99 99),Z2328,Z2328⟩,Z3328,Z5097⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5252,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R (R Z6829 u68 68) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3712⟩,⟨⟨(R u74 Z703 74),Z5397,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R Z7453 u35 35) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,Z2821,Z4741⟩,⟨⟨(R u6 Z1101 6),Z5707,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨Z2144,Z7662,Z2144,Z2144⟩,Z3104,Z4948⟩,⟨⟨Z1381,Z6308,Z1381,Z1381⟩,⟨Z2346,Z7824,Z2346,Z2346⟩,Z3397,Z5137⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5273,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u32 Z1581 32),(R Z6863 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u115 Z2659 115),Z3769⟩,⟨⟨Z773,Z5508,Z773,Z773⟩,⟨(R u6 Z1937 6),(R (R Z7502 u82 82) u98 98),(R u6 Z1937 6),(R u6 Z1937 6)⟩,Z2887,Z4778⟩,⟨⟨Z1185,Z5773,Z1185,Z1185⟩,⟨(R Z2237 u99 99),(R (R (R Z7704 u35 35) u61 61) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3189,Z5036⟩,⟨⟨(R u32 Z1418 32),(R (R (R Z6535 u35 35) u98 98) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2386 112),Z3488,Z5155⟩⟩,⟨⟨⟨Z548,Z5306,Z548,Z548⟩,⟨(R u32 Z1635 32),(R (R Z7139 u35 35) u99 99),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2734,Z3830⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5566,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z2026 u99 99),(R Z7554 u82 82),(R Z2026 u99 99),(R Z2026 u99 99)⟩,(R (R Z2996 u114 114) u121 121),Z4854⟩,⟨⟨(R u96 Z1229 96),Z5841,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2269 112),(R (R Z7769 u35 35) u99 99),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3253,Z5067⟩,⟨⟨Z1483,(R (R (R Z6598 u35 35) u61 61) u99 99),Z1483,Z1483⟩,(R u112 Z2430 112),Z3572,Z5182⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z5223,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1516,(R (R (R (R Z6797 u35 35) u68 68) u82 82) u99 99),Z1516,Z1516⟩,(R u112 Z2475 112),Z3670⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5374,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1658 96),(R (R Z7367 u35 35) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2787,Z3876⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5670,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u112 Z2076 112),Z7639,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3052,Z4916⟩,⟨⟨(R u74 Z1336 74),(R (R Z6134 u35 35) u99 99),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2332,(R (R (R Z7790 u35 35) u61 61) u99 99),Z2332,Z2332⟩,Z3337,Z5108⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5259,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1558 96),(R Z6836 u68 68),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u115 (R u113 Z2612 113) 115),Z3733⟩,⟨⟨Z736,Z5404,Z736,Z736⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7457 u35 35) u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u115 Z2831 115),Z4749⟩,⟨⟨Z1125,Z5733,Z1125,Z1125⟩,⟨(R u74 Z2166 74),Z7682,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3153 u117 117) u121 121),Z4996⟩,⟨⟨Z1394,(R (R (R Z6366 u35 35) u82 82) u99 99),Z1394,Z1394⟩,(R u48 Z2351 48),Z3437,Z5141⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5290,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1601 96),(R (R Z7073 u35 35) u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u115 Z2664 115),Z3793⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5530,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1972 u70 70) u98 98),(R Z7509 u82 82),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,Z2946,Z4791⟩,⟨⟨Z1190,Z5784,Z1190,Z1190⟩,⟨(R Z2241 u99 99),Z7710,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3210,Z5052⟩,⟨⟨(R u32 Z1430 32),(R (R Z6570 u35 35) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2402 48),Z3495,Z5165⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5328,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1640 32),(R (R Z7143 u35 35) u99 99),(R u32 Z1640 32),(R u32 Z1640 32)⟩,Z2748,Z3847⟩,⟨⟨(R u3 Z942 3),Z5573,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u48 Z2032 48),Z7576,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3005,Z4863⟩,⟨⟨(R u96 Z1238 96),Z5857,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2280 112),(R (R Z7773 u35 35) u99 99),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3264,Z5071⟩,⟨⟨Z1500,Z6656,Z1500,Z1500⟩,(R u112 Z2434 112),Z3615,Z5186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19584 ok19584)
