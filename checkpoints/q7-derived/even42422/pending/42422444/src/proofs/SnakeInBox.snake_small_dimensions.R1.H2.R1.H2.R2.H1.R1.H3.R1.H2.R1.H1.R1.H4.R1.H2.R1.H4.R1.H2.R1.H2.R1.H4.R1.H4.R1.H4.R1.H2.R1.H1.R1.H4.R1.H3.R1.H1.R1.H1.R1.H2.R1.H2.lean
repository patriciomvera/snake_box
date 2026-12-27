import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s14221 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 130849266237490) (lf 2113540) (lf 2113540)) (lf 11437260579666835947542) (lf 138554573168812) (lf 119858847760436)) (node (lf 46732801155093) (lf 9371806279240076607646) (lf 139654890217658) (lf 1062938032141598732)) (node (lf 86441664369572614550765582) (lf 43435743043599) (lf 3473693) (lf 1044909887320522760)) (node (lf 1523884) (lf 6241820749) (lf 3244399) (lf 91269397528596))) (node (node (node (lf 9740205152083657170948) (lf 606276) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12416622745) (lf 1974385) (lf 138552290541646)) (node (lf 100066162573463) (lf 11953868503918762827780) (lf 17114816751) (lf 747686059164614682)) (node (lf 1319069) (lf 16174948559) (lf 3506485) (lf 9224038646573628030988)) (node (lf 1433647) (lf 6376087583) (lf 3539327) (lf 738672806824542230))) (node (node (node (lf 112160656195725) (lf 16778215498) (lf 112160656195725) (lf 112160656195725)) (lf 1126004373065261210) (lf 16980582581) (lf 7600815246673852039192)) (node (lf 1269787) (lf 57729796874309) (lf 3219847) (lf 1056836)) (node (lf 161631833489447) (lf 14564384919) (lf 3424585) (lf 9395847180)) (node (lf 1450033) (lf 1827037) (lf 109961632350236) (lf 10335338522))) (node (node (lf 927837191354318991) (lf 16980091037) (lf 2040025) (lf 8043699252721969889338)) (node (lf 15944730714125) (lf 44535388921925) (lf 3211535) (lf 666607516339306504)) (node (lf 128105521160359) (lf 16711884953) (lf 3440993) (lf 78070292037646)) (node (lf 1378133375436881971) (lf 136905372803273) (lf 119858042454056) (lf 129753378816036)))) (node (node (node (node (lf 4630585349) (lf 130849266253874) (lf 4630585349) (lf 4630585349)) (lf 12819292311) (lf 69826438094895) (lf 112162668904506)) (node (lf 116558702772373) (lf 1564849) (lf 14020102025499227422780) (lf 9529729038)) (node (lf 105014031999119) (lf 131406606491791) (lf 3522847) (lf 1125974681821200392)) (node (lf 11879686309) (lf 14832853205) (lf 3457393) (lf 9932668948))) (node (node (node (lf 109962438246537) (lf 15972810820) (lf 109962438246537) (lf 109962438246537)) (lf 16711622809) (lf 132507192107185) (lf 7526974222785304559632)) (node (lf 1253401) (lf 47834058006599) (lf 17114718431) (lf 10805788698)) (node (lf 29140078370853) (lf 16174948553) (lf 3506497) (lf 76970377756684)) (node (lf 16040468655) (lf 8523603999) (lf 109960827043856) (lf 82468338696214))) (node (node (node (lf 1171471) (lf 130857453863016) (lf 1171471) (lf 1171471)) (lf 4094009373) (lf 16644735156) (lf 7527109335172172431384)) (node (lf 50031738740763) (lf 128107132035209) (lf 3293443) (lf 1318986)) (node (lf 12215238823) (lf 5973401673) (lf 3293515) (lf 137448349712396)) (node (lf 11879702697) (lf 1826977) (lf 138548935098396) (lf 130852219371546))) (node (node (lf 26939175854093) (lf 8523341871) (lf 16712016057) (lf 725164211529007112)) (node (lf 103914386186389) (lf 59928551710733) (lf 3457297) (lf 738665110377365512)) (node (lf 101716168319113) (lf 67626072629275) (lf 3539297) (lf 9530015758)) (node (lf 11363464596172608782356) (lf 131957033337000) (lf 112161729380396) (lf 11140628518)))) (node (node (node (node (lf 2483200005) (lf 130849266286642) (lf 2483200005) (lf 2483200005)) (lf 3825655833) (lf 1648386740299874350) (lf 117661166649416)) (node (lf 1237015) (lf 1548465) (lf 16980598973) (lf 725164212334313492)) (node (lf 8191210140627843104918) (lf 130856783569038) (lf 3309861) (lf 137448081276936)) (node (lf 11611185293) (lf 16980353237) (lf 3219847) (lf 9932685332))) (node (node (node (lf 24740957921293) (lf 15570108486) (lf 24740957921293) (lf 24740957921293)) (lf 11585104751533025091610) (lf 132507057856689) (lf 7527109330774125920272)) (node (lf 101715094462601) (lf 179226167328839) (lf 1056895) (lf 11006148641)) (node (lf 1315079681179164676) (lf 51132995510293) (lf 3227973) (lf 1062926485121548300)) (node (lf 16040452263) (lf 14967070879) (lf 92369177608216) (lf 1062931982679883798))) (node (node (node (lf 1216014782356914191) (lf 137454926381166) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12685107373) (lf 16711868599) (lf 7526983236581629083676)) (node (lf 102815008792731) (lf 127557309112456) (lf 3482023) (lf 15972966510)) (node (lf 57727112241189) (lf 14564384981) (lf 3424597) (lf 81373390077966)) (node (lf 11879686289) (lf 1810593) (lf 112160789856286) (lf 91270471270436))) (node (node (lf 97316511015049) (lf 12819325087) (lf 8389615707) (lf 725160913262510092)) (node (lf 103914386137229) (lf 130306960629901) (lf 3293463) (lf 747672309632122888)) (node (lf 128105521160329) (lf 122060556427418) (lf 3309929) (lf 129751902421006)) (node (lf 103915996881045) (lf 68727060930637) (lf 139649520484396) (lf 129753513033766)))) (node (node (node (node (lf 22541666230281) (lf 16778215474) (lf 22541666230281) (lf 22541666230281)) (lf 12416639145) (lf 139654084813006) (lf 119860458373196)) (node (lf 1252030385236410391) (lf 1515681) (lf 2089087) (lf 10805739540)) (node (lf 270365) (lf 5436448785) (lf 3227943) (lf 666609715630997516)) (node (lf 15906218125) (lf 16980353181) (lf 3506557) (lf 127553281785876))) (node (node (node (lf 9887797121271134789636) (lf 1126029657402867782) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819325083) (lf 9445818464106941382832) (lf 7379400274593406222360)) (node (lf 6789122479188201341064) (lf 57729259987013) (lf 2105597) (lf 2105394)) (node (lf 12081004709) (lf 14832803989) (lf 3211591) (lf 9395798028)) (node (lf 105015105872015) (lf 17114587343) (lf 86871887822876) (lf 90170288537626))) (node (node (lf 113811198828687) (lf 12685058205) (lf 16644751542) (lf 9298140884738121613342)) (node (lf 981886983952629915) (lf 181424653697099) (lf 3211529) (lf 76974940848136)) (node (lf 92919941079177) (lf 14564368585) (lf 3539287) (lf 90169483231246)) (node (lf 16174686353) (lf 9445732885817342951584) (lf 100066832859176) (lf 11006427172))) (node (node (lf 7674638256168252850312) (lf 17114325175) (lf 8255135803) (lf 88520081686540)) (node (lf 8117414157133615890572) (lf 129757137707148) (lf 3244315) (lf 9127215112)) (node (lf 8560118009301034123400) (lf 6241869909) (lf 3244397) (lf 6051207677487115059220)) (node (lf 846777897163456660) (lf 1639378441399271468) (lf 109963242962996) (lf 4966613042))))) (node (node (node (node (node (lf 872488965) (lf 4966629426) (lf 872488965) (lf 872488965)) (lf 12416639143) (lf 131957301805228) (lf 139650057355316)) (node (lf 46732801187861) (lf 96718788214909369626001440) (lf 138555311210682) (lf 725160913396727822)) (node (lf 87421577519247) (lf 61028197556239) (lf 3490077) (lf 9127378952)) (node (lf 1523886) (lf 8389369941) (lf 3285391) (lf 81368424267796))) (node (node (node (lf 92919001391241) (lf 137447141359684) (lf 92919001391241) (lf 92919001391241)) (lf 16711622837) (lf 62129856946281) (lf 131956025983066)) (node (lf 117658348617879) (lf 1459208065542299652) (lf 17114816735) (lf 88521021210650)) (node (lf 1319065) (lf 14027432137) (lf 3522871) (lf 82472767504396)) (node (lf 61026049777679) (lf 6376054863) (lf 83572547584016) (lf 90170020102166))) (node (node (node (lf 112161729937549) (lf 1071984262045827146) (lf 112161729937549) (lf 112161729937549)) (lf 4094124061) (lf 16711852213) (lf 7822176175558769311768)) (node (lf 32437673631771) (lf 57730333745221) (lf 3227907) (lf 573473)) (node (lf 161631833538599) (lf 14967038103) (lf 3162443) (lf 127552744914956)) (node (lf 3288702993) (lf 1827033) (lf 112160655638556) (lf 10335371290))) (node (node (lf 113261375897743) (lf 4228341791) (lf 2039993) (lf 9298077849736501100602)) (node (lf 85837127663781805736280084) (lf 51132458688581) (lf 3244303) (lf 81372987424776)) (node (lf 128104447402121) (lf 1794139) (lf 3473761) (lf 9529868302)) (node (lf 1482805) (lf 136904835670185) (lf 138549740404776) (lf 130852890460196)))) (node (node (node (node (lf 1409392645) (lf 606258) (lf 1409392645) (lf 1409392645)) (lf 12282290327) (lf 1648386740367253582) (lf 119859250413626)) (node (lf 116560313385109) (lf 1564833) (lf 14020102025498287898684) (lf 10805690382)) (node (lf 122606218043535) (lf 130856783577295) (lf 3178789) (lf 127552476479496)) (node (lf 11879686285) (lf 14832853197) (lf 3252619) (lf 1062930883168206868))) (node (node (node (lf 109962438312073) (lf 16778215492) (lf 109962438312073) (lf 109962438312073)) (lf 9150418326558640242840) (lf 132507192074449) (lf 7526983229984559317008)) (node (lf 84628054252200188107194376) (lf 1468220762757857351) (lf 17114718399) (lf 17248239642)) (node (lf 29139809902597) (lf 14027399313) (lf 3522881) (lf 76970780409868)) (node (lf 131403519221927) (lf 14967070935) (lf 112159850332176) (lf 10066886678))) (node (node (node (lf 43432789811215) (lf 137454523727976) (lf 43432789811215) (lf 43432789811215)) (lf 8389107757) (lf 16913170612) (lf 7822320290746845429784)) (node (lf 1270046982769180699) (lf 128107668906121) (lf 3318163) (lf 15570108449)) (node (lf 1384489) (lf 5973401625) (lf 3342667) (lf 6051198666989325418510)) (node (lf 11879702673) (lf 1810649) (lf 92369580261406) (lf 137449289236506))) (node (node (lf 44531361898509) (lf 8523341855) (lf 16711884985) (lf 10805641224)) (node (lf 121506572230805) (lf 59928551661581) (lf 3178773) (lf 90169080578056)) (node (lf 128105521160357) (lf 138003542139035) (lf 3178857) (lf 9530032142)) (node (lf 101716973625493) (lf 136355079848104) (lf 116559775957036) (lf 11140644902)))) (node (node (node (node (lf 4630683653) (lf 15570108466) (lf 4630683653) (lf 4630683653)) (lf 3825639465) (lf 140203907735759) (lf 138551887888456)) (node (lf 30238650343447) (lf 1548449) (lf 16980484317) (lf 81368558346260)) (node (lf 8191210140627843104910) (lf 5436465229) (lf 3326245) (lf 9224443968341068857352)) (node (lf 15906218149) (lf 14832803997) (lf 3391869) (lf 1062930883168223252))) (node (node (node (lf 42333143965709) (lf 15838576710) (lf 42333143965709) (lf 42333143965709)) (lf 12685107355) (lf 9445818464107210014928) (lf 7896125277042280857616)) (node (lf 119307280507017) (lf 1646665) (lf 1056893) (lf 11007172644)) (node (lf 1315079681447600132) (lf 1531274456747122708) (lf 3293509) (lf 1071933684510507020)) (node (lf 12819226767) (lf 14967038159) (lf 109961363914776) (lf 127553416003606))) (node (node (lf 1216014783430656015) (lf 12685107357) (lf 17114521783) (lf 7822320292945868685340)) (node (lf 120409073901723) (lf 127557845983368) (lf 3514795) (lf 16778535034)) (node (lf 57727112241161) (lf 14564384969) (lf 3490133) (lf 82472901722126)) (node (lf 16174686381) (lf 1777873) (lf 119857371365406) (lf 11006263332))) (node (node (lf 97316510998665) (lf 17114325179) (lf 8389615675) (lf 725164211797442572)) (node (lf 8117288054694580748428) (lf 129757137731789) (lf 3326231) (lf 91268592222216)) (node (lf 8560118009301034123428) (lf 137453719216282) (lf 3342697) (lf 130851414065166)) (node (lf 12685058213) (lf 62129722466349) (lf 109962840309806) (lf 130853024677926)))) (node (node (node (node (lf 40133852274697) (lf 1071984262045827122) (lf 40133852274697) (lf 40133852274697)) (lf 12416639129) (lf 139654084812974) (lf 131955086458956)) (node (lf 1252047979033116695) (lf 1450145) (lf 14093889002893577404510) (lf 10805755926)) (node (lf 270361) (lf 5436416017) (lf 3309863) (lf 81373255860236)) (node (lf 130304007577741) (lf 1826911) (lf 3359103) (lf 129752305074196))) (node (node (node (lf 95118293082253) (lf 15570108490) (lf 95118293082253) (lf 95118293082253)) (lf 16845889723) (lf 9445818463007429755056) (lf 7526974227183351070744)) (node (lf 7969822190145161576596) (lf 40136939708425) (lf 2105585) (lf 4698177569)) (node (lf 1368103) (lf 120960776315028) (lf 3227975) (lf 1062926485121695756)) (node (lf 131404458746023) (lf 14966972575) (lf 92369446043676) (lf 91269800181786))) (node (node (lf 95668115996815) (lf 16980091061) (lf 17047404726) (lf 7895981175048344272936)) (node (lf 119859250954395) (lf 181425459003467) (lf 3178765) (lf 78074452492296)) (node (lf 97318121824393) (lf 16711885013) (lf 3318163) (lf 91268994875406)) (node (lf 32439284441139) (lf 1908841) (lf 109962437656616) (lf 1044925280483328036))) (node (node (lf 1220629) (lf 12819226783) (lf 139105067032763) (lf 88520081883148)) (node (lf 1302559) (lf 1695823) (lf 3277083) (lf 74771488866312)) (node (lf 8560118009301034107016) (lf 6241869901) (lf 3309933) (lf 675621312529612820)) (node (lf 1499191) (lf 139104396091597) (lf 112162266251316) (lf 557106))))) (node (node (node (node (node (lf 1409359877) (lf 573490) (lf 1409359877) (lf 1409359877)) (lf 12416639127) (lf 138554371571884) (lf 112162400469046)) (node (lf 10182981059645553156100) (lf 1564861) (lf 139654822838458) (lf 725164211931660302)) (node (lf 105014032031887) (lf 61028197523471) (lf 3359007) (lf 1071931485487415304)) (node (lf 1417261) (lf 6241820701) (lf 3309935) (lf 9932521492))) (node (node (node (lf 92369178460297) (lf 15570108484) (lf 92369178460297) (lf 92369178460297)) (lf 12416524441) (lf 111225898279994892218925104) (lf 138553095848026)) (node (lf 117659959230615) (lf 1459212463588810756) (lf 17114816703) (lf 88521021358106)) (node (lf 1319057) (lf 16174948557) (lf 3359035) (lf 90169349013516)) (node (lf 11879702695) (lf 8523604055) (lf 86871082516496) (lf 91269531746326))) (node (node (node (lf 112161730035853) (lf 1126029657402867786) (lf 112161730035853) (lf 112161730035853)) (lf 4094074925) (lf 16913465556) (lf 7895963151853741735960)) (node (lf 50029859676187) (lf 57729259970569) (lf 3252619) (lf 1318982)) (node (lf 11678318759) (lf 122060287959190) (lf 3195211) (lf 129751768203276)) (node (lf 7583703057) (lf 1827025) (lf 116558702215196) (lf 127553684439066))) (node (node (lf 1187857) (lf 4228309039) (lf 16712016057) (lf 9298140910026889052236)) (node (lf 85837127663781805736230924) (lf 59928551710789) (lf 3293455) (lf 675614715594063880)) (node (lf 97318121808009) (lf 51133398212635) (lf 3490145) (lf 1062927584633176078)) (node (lf 33538661834789) (lf 136355549880520) (lf 139649252048936) (lf 137449960325156)))) (node (node (node (node (lf 2483134469) (lf 127550328750130) (lf 2483134469) (lf 2483134469)) (lf 855785096552431766) (lf 1648379043718479918) (lf 112163608428616)) (node (lf 116560313417877) (lf 2105535) (lf 16980599021) (lf 9530515470)) (node (lf 7010483411371519295630) (lf 122059751022734) (lf 3195173) (lf 129751499767816)) (node (lf 15906250925) (lf 14832853149) (lf 3449251) (lf 1125981278890917908))) (node (node (node (lf 900812294652559497) (lf 1126030756914511940) (lf 900812294652559497) (lf 900812294652559497)) (lf 1531963) (lf 132507192074417) (lf 7895963147455695224848)) (node (lf 84122774184073) (lf 179225630408775) (lf 17114587327) (lf 1062938033081122842)) (node (lf 1315079681447624741) (lf 16174948497) (lf 3178821) (lf 9395650572)) (node (lf 12819226791) (lf 14967070927) (lf 116557896908816) (lf 10066903062))) (node (node (node (lf 43433863553039) (lf 130857722298476) (lf 43433863553039) (lf 43433863553039)) (lf 8389107741) (lf 17114800343) (lf 8043699234030272217112)) (node (lf 1270064574955225115) (lf 127557846040777) (lf 3326211) (lf 15570575464)) (node (lf 31338833174565) (lf 5973385289) (lf 3391821) (lf 666610814739972110)) (node (lf 16174686383) (lf 1810641) (lf 98966650126366) (lf 747687702660694052))) (node (node (lf 82209907429036952849055752) (lf 12819325111) (lf 2056315) (lf 1062938031873163272)) (node (lf 103914386186381) (lf 100344827939109294114897932) (lf 3326229) (lf 8560027915313891016712)) (node (lf 128104447385737) (lf 138003676356763) (lf 3211625) (lf 9530064910)) (node (lf 12416622757) (lf 1117024664621220008) (lf 119858310889516) (lf 11140677670)))) (node (node (node (node (lf 4630814725) (lf 15838576690) (lf 4630814725) (lf 4630814725)) (lf 3825639449) (lf 140203907735727) (lf 139651399532616)) (node (lf 47830836387863) (lf 2105533) (lf 16980484285) (lf 81372518072340)) (node (lf 8191210140627843072142) (lf 5436465169) (lf 3162407) (lf 666609714020384780)) (node (lf 12684992653) (lf 16980353229) (lf 3416479) (lf 9932718100))) (node (node (node (lf 42334217707533) (lf 15972810822) (lf 42334217707533) (lf 42334217707533)) (lf 16845873339) (lf 9445818464107210014896) (lf 8043699229632225706000)) (node (lf 101715094446217) (lf 44535120453701) (lf 1056881) (lf 11141390374)) (node (lf 11544101029) (lf 12544200349672429617172) (lf 3342661) (lf 76970512121868)) (node (lf 16040583343) (lf 17114587351) (lf 112160387203096) (lf 130851950936086))) (node (node (lf 1216014783430770703) (lf 16980091067) (lf 17047683286) (lf 7527091324072197799966)) (node (lf 102265185861787) (lf 1486237360290627659) (lf 3547567) (lf 17249026170)) (node (lf 97318121824421) (lf 16711885015) (lf 3424599) (lf 84671925010446)) (node (lf 11879653521) (lf 1777825) (lf 94569274638376) (lf 11006410788))) (node (node (lf 114908697043081) (lf 12819292335) (lf 68727731871803) (lf 738678858970333196)) (node (lf 8117414157133615939732) (lf 120960239378572) (lf 3408153) (lf 74771488718856)) (node (lf 8560081976655523119240) (lf 137453853434010) (lf 3178861) (lf 137448483930126)) (node (lf 12685058197) (lf 1639378441600868428) (lf 113261375242286) (lf 137450094542886)))) (node (node (node (node (lf 40134926016521) (lf 573508) (lf 40134926016521) (lf 40134926016521)) (lf 16711622839) (lf 131957436039342) (lf 139651667968076)) (node (lf 100615985504407) (lf 9445588753034933305504) (lf 14093889002893577273406) (lf 10067386390)) (node (lf 270353) (lf 7583965201) (lf 3326247) (lf 8559955859918876213260)) (node (lf 130304812884109) (lf 6376087639) (lf 3383707) (lf 130851816718356))) (node (node (node (lf 112710479126669) (lf 15838576714) (lf 112710479126669) (lf 112710479126669)) (lf 138001528610971) (lf 1007667) (lf 7526983234382605828120)) (node (lf 7969822190145161576584) (lf 57729796874311) (lf 3162371) (lf 557089)) (node (lf 30239724216359) (lf 1761367) (lf 3293511) (lf 1125976880844406796)) (node (lf 131404458745999) (lf 17114587295) (lf 94568469331996) (lf 10335174682))) (node (node (lf 113260302041231) (lf 12684992669) (lf 2039929) (lf 7896017203845363302440)) (node (lf 119859250970779) (lf 181425459019851) (lf 3244301) (lf 6051198663690790535176)) (node (lf 128104984289447) (lf 16711885001) (lf 3375457) (lf 78069889384462)) (node (lf 3691421747) (lf 1621357445551554600) (lf 112161460944936) (lf 11006459940))) (node (node (lf 29139004497941) (lf 17114325167) (lf 140204578660539) (lf 10805673996)) (node (lf 17044242358287) (lf 44535523139599) (lf 3293467) (lf 74771757301768)) (node (lf 12550791341) (lf 8389369947) (lf 3342701) (lf 738671707312914452)) (node (lf 34638307680295) (lf 139104396091565) (lf 113261777895476) (lf 127550328700978))))) (node (node (node (node (node (lf 2483101701) (lf 129749620408370) (lf 2483101701) (lf 2483101701)) (lf 12819292327) (lf 1957999) (lf 119858981978166)) (node (lf 98966516727957) (lf 1564857) (lf 2072701) (lf 88520216100878)) (node (lf 122606218076303) (lf 131405666967695) (lf 3440927) (lf 9127411720)) (node (lf 59926403915789) (lf 8389369885) (lf 3342703) (lf 81368558632980))) (node (node (node (lf 109961364504713) (lf 15838576708) (lf 109961364504713) (lf 109961364504713)) (lf 16711622825) (lf 132507192107241) (lf 139652607492186)) (node (lf 117659959279767) (lf 1459212463857246212) (lf 140204578824383) (lf 88521021407258)) (node (lf 1351717) (lf 14027432081) (lf 3350935) (lf 91268860657676)) (node (lf 11879702671) (lf 6376054815) (lf 92368640737296) (lf 10066739222))) (node (node (node (lf 918828892453732493) (lf 129757942218856) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094074909) (lf 16913465524) (lf 9371702677753190219800)) (node (lf 50031738724379) (lf 99135754527527676485861384) (lf 3260675) (lf 1056838)) (node (lf 12215189671) (lf 5973401685) (lf 3244363) (lf 130851279847436)) (node (lf 11879702701) (lf 2105567) (lf 119857237147676) (lf 129752707727386))) (node (node (lf 9346855575561) (lf 4228243487) (lf 16711884985) (lf 725156514947497992)) (node (lf 86322065875085) (lf 42336231399437) (lf 3440913) (lf 738665110243147784)) (node (lf 128104984289445) (lf 52232909840411) (lf 3514795) (lf 1071934784022134798)) (node (lf 29140480991253) (lf 136355549880488) (lf 109962706092076) (lf 11140481062)))) (node (node (node (node (lf 4630618117) (lf 129749620441138) (lf 4630618117) (lf 4630618117)) (lf 3825655861) (lf 13503584177088541343790) (lf 116561655005256)) (node (lf 954862087519273109) (lf 1548473) (lf 16980599005) (lf 1062938032275816462)) (node (lf 8191075032088930599054) (lf 130855844044942) (lf 3227941) (lf 130851011411976)) (node (lf 12684992677) (lf 14832804045) (lf 3187075) (lf 81368827084820))) (node (node (node (lf 1155085) (lf 606278) (lf 1155085) (lf 1155085)) (lf 67623924949019) (lf 132507057856721) (lf 7527091316375616405520)) (node (lf 101715094462613) (lf 179226167279687) (lf 9445881521099197104318) (lf 1125988427864424474)) (node (lf 1315075283132653572) (lf 1744981) (lf 3195205) (lf 1044912086343630860)) (node (lf 11745419407) (lf 17114587355) (lf 138548129792016) (lf 1044917583901966358))) (node (node (node (lf 43433863667727) (lf 137454792163436) (lf 43433863667727) (lf 43433863667727)) (lf 12685107381) (lf 17114800311) (lf 9298077831044803428376)) (node (lf 1270064576834289691) (lf 118761216090248) (lf 3350935) (lf 15972810785)) (node (lf 22542605918217) (lf 5973385241) (lf 3391829) (lf 666610814874189838)) (node (lf 11879686313) (lf 2105565) (lf 102265185058846) (lf 747687702794911780))) (node (node (lf 79724190736521) (lf 12819325103) (lf 69827377979451) (lf 725157614727577612)) (node (lf 121506572230797) (lf 130306155323533) (lf 3277079) (lf 747672309497905160)) (node (lf 128104984289417) (lf 137453853442267) (lf 3228009) (lf 127552879132686)) (node (lf 12416622741) (lf 1941613) (lf 138550008840236) (lf 127554489745446)))) (node (node (node (node (lf 1122313) (lf 15972810802) (lf 1122313) (lf 1122313)) (lf 12416639157) (lf 132507191861423) (lf 116561923440716)) (node (lf 47832447000599) (lf 1515697) (lf 9445872513899808129212) (lf 88520618754068)) (node (lf 270367) (lf 5436448841) (lf 3211559) (lf 666609715362562060)) (node (lf 15906349229) (lf 14832738461) (lf 3441021) (lf 1044916484390338580))) (node (node (node (lf 9887797121270329483268) (lf 16778215494) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 138001394393243) (lf 9445818464107209818288) (lf 9372080975723843518480)) (node (lf 119309428007049) (lf 48933166964805) (lf 2105599) (lf 1318962)) (node (lf 12080971941) (lf 14564368533) (lf 3162439) (lf 76970780557324)) (node (lf 16040452239) (lf 14967038111) (lf 116558433779736) (lf 137449020801046))) (node (node (lf 96217938927759) (lf 12685058221) (lf 17047683254) (lf 9297996769550045495326)) (node (lf 119857371906203) (lf 1486237360290627659) (lf 3178761) (lf 5460866824533992112136)) (node (lf 101716168335525) (lf 14564384921) (lf 3490135) (lf 738668408778031118)) (node (lf 16174686377) (lf 1712289) (lf 98967321215016) (lf 1044925280483311652))) (node (node (lf 7674638256168252850316) (lf 12819292319) (lf 69827243499579) (lf 747686058225090572)) (node (lf 8117414157133615939724) (lf 129756332400780) (lf 3424537) (lf 74771757154312)) (node (lf 8560118005452542083208) (lf 1810525) (lf 3195245) (lf 9224434964440348983310)) (node (lf 12148056213) (lf 1639371844329504812) (lf 119858445107246) (lf 4698177586)))) (node (node (node (node (lf 40134926082057) (lf 129749620408388) (lf 40134926082057) (lf 40134926082057)) (lf 12416622761) (lf 139654017433774) (lf 119860592590926)) (node (lf 118208171548823) (lf 46734412161093) (lf 14093889002892771967038) (lf 738678859909857306)) (node (lf 1319071) (lf 14027448521) (lf 3309875) (lf 8707529812508821061644)) (node (lf 8707709976289488437388) (lf 6376087631) (lf 3506559) (lf 137448886583316))) (node (node (node (lf 94568470151309) (lf 15972810826) (lf 94568470151309) (lf 94568470151309)) (lf 16845856923) (lf 16980582613) (lf 7527028270378879615000)) (node (lf 7969822190145161560200) (lf 57729259986953) (lf 3195139) (lf 1318980)) (node (lf 161631296618535) (lf 1540282755513507862) (lf 3342663) (lf 9395814412)) (node (lf 8781505959783715618958) (lf 106390194915959185433296928) (lf 102265050841116) (lf 10335322138))) (node (node (lf 113261375783055) (lf 16980091053) (lf 2040041) (lf 7527172394363048755240)) (node (lf 1286173) (lf 1679437) (lf 3293453) (lf 666607516205088776)) (node (lf 101716168335497) (lf 14564270233) (lf 3408225) (lf 78070023602190)) (node (lf 3959857203) (lf 1621361843598065704) (lf 116559507521576) (lf 127554355527716))) (node (node (lf 46731190542357) (lf 17114325151) (lf 139654890217690) (lf 17248124940)) (node (lf 86441664369572614550798358) (lf 61028197556295) (lf 3375389) (lf 9127362568)) (node (lf 1425580) (lf 6241869853) (lf 3211631) (lf 90169885884436)) (node (lf 30239992635415) (lf 132507057627309) (lf 116560312827956) (lf 129749620391986))))))
set_option maxRecDepth 524288 in
private def p14221 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1152488c2710762034c0884523802a148a46ec1ff11b9243e1b08229017d24361a9835f014903c607880869217045410581be921306c4470490782fe09bc0c04905884e1072481c42708051aae0b08203028d0a3614686aa8b130a342c44595851a165211ec28d0479155e146855691370a3444d43d9851a0f6214ec28d0539240621c8433039a15760c6817e8a67005429982a484d70ea4135855c91ff01bc0134501847e0602268c4d10a0123f617f84c091f7052c09f485d8ad6001c42e45758aea150a47cc015054523de073808c91eb157c1fb44e78036139a479c3010981158e2b1849a8b07160c25e449d8aca09a42cf849c91e3054409f48ef82b204d2476c19905e923ae11f86d491d303f402a48e78296219a472c1510281238e0d1813e91c306640bf48df847e060a46ec4c90281236e28588ae91b3082c0a448d782b2051244ec0150572227246ac2b90546234e21282ac81e703cc07b8259011523460e68436919f09ec08948cd8a720ab2465c2b307d1232617f82d8918f038401c88c589ba130a27dc3210875033626384fb01991aae12b81c7053919fe33f867d05391aa635586a90539230e17482e50e5123060e98436917f02b404548bd83b2017a3bec16b03db07b409b43f385b20fcc2064005917a0024002877c917b1b9c00986dc85fb0bf425e48bb865e22e62c782a6912b142c2b5486583de1122430c58f0545166621183dc82bb06ac0ae81448b2b035c09080ef07b115ae0a7856a8b2702b4015459190c20b622c7c52d00011636180886505b1162e00284ba847b08dc11e4589890a120c2538491053908f611e829c87330d8404541f183e204e2130c39904c203e22c1c593091115e61728009054515b615d82ae8ad7001c0974569891e120a2b3c0670006130c26e80368ac715942cf43f5890e10841fa456189722154157455b81ce036a245c2e905b10efe2c483be823304642454249870209222abc21f1129038e08c80e2893b12c424e449b8962126a036c11d00d902ae08d80aa891312cc24445278ace155a25dc527097513ce29384f289db149c27644fd8ab613f2278c55b09e1137e2ad84de8aab16342aa45418b1a15022a6c5950a9913ee2c184fa8abf162c2bc44dd8b161372294c5910ad913662c884d8899b163c2b543bf8ac60efa25fc561077d12f62af83be850714a41414001897a000225dc4cd000112e625f800081ff045c07f4101822e040204fc3b7013d12de0928598838b12d40e24079824a01e207ac12101e901de092807681e7048407940f7824203da08ac11f0229044608f8110887312ec21c4437897610da21ac4bb086910ce25d8432817f048c05f40bb824602ea087c11f021d044e08f8112895f12dc25744978972125a169c12505a514ae14183bf0ad214aa45bc10300b90c460378042861f0c441e2830e916b06bc03146d583320602263c4c7000104b60a8812c8b2f165c15646b9802a0a92146c6b9051a1b5425c84b709010a3635c828d047e1b52451c1fb067a228a272c55b09c922ce00a82a69107220c0a145818b16160235cc43d0d7122c60a184c98002132428d48af801a04ba456c58b0b021042455c103014d22a608180dc914f0cf4452c2b10a73000429c8591097d15fe2c8857e914721fc0a1487d867a0ac2436c2b905451676005803689c703f402a800110da138a2ccc1d100ed154e20682d90a921612176c0b501150b4e19681d900f10b4616883d305a5027e091809f022903e609080f884930a7c18b82ec81cb0464124803101c9147628e81408aa306bc0c1452390fa0a92245c387049a122c07185098b32140e2b3850289ab135428444f7832204d2273c11b015601b427b858d09cd134e269855289d3135429144d189a213a2282c59d0a090a5614a8550914302b405245338a6604c244fc1af02892276151887d8a6604ba2c4c4d10b11165e15284258a5a14da0e2c1c5063a10922c9c5950b2514ce28883c78ab614ca14ac58d0b2d0a3614a828d078e090226bc58f09ad147628e887d055d166e18f82ce8abb0efc24e859b0ab9226e090825304da0a7221dc4bb08752266211840c8ad313542b4454f8b2a153a2b2c4d30aca0efa44bc3c30619166e2ce859a89f3162c27c489584ae073c14e40b9824602e2086c11f0219224e18082ac817b048c05e454586022072270c4e10b221512448c055111a14ea447c519111b162c27144c1855a14e4260854505b1222e250845a8a4b1674292488988be1162262c4e3098a146409f449f8962127a443c191007d15d62c78574910b07dc09c44ef8b0613ba441c879055914f62ad853c90df21bc16e44c389860002440c50b0a29132e00084c989961322431c2dd10c60ab2267c4cf0a3921fe28e82b110fb133c29f487b8b22138243cc53d0ab6146a2a3c58b0a8d0f1e25c84b7078e11fa43bc0150265144e267851290b70614275c00110b604ca1e7c58f09d50f1e1e783c706e121d60d1814290e70ae4156408581c2002c042450b8b1e142a26dc58f09b521c616d886f8002151c436c58b098521ae037805e90d3145c09f4867802a04ba2a4c55b0a912196158886390aa1512430c5430a5b163c296485f82622176000885b8a16163c25e48598022061c17480e10071215e17282a690ab164429c45178b22145a429c2ff0561) (ReplayFast.packedGroup 6 0x1bb60e9843a8d3f0acc34f46df85d621b2028c87b00a11abe44882ac8d5b00443c144e3860a068c271463b887a21422c0c2bb0c75121e24385808d4f0ae443046a583ce13aa351c7d30d4310f43f2469f80ca00a2348c7fb0d0b10f44154669902610f44254665860a2292331c12f082623c2330c1ff11c9193e03780248c9b01bc01f46498406052231dc8d3125518de15c86ec8c6b06bc46c44f3855a13cc2cc46338302051c11681fb03c118c63b1862f887a1dd2314c2bb05590afe15f88cc817302e401245d189760aec4bc453191ea14c22e7c2b911a603122e3c2bb0e150256206809511e1163e00a858f116514e600380110dbd0aae29c82aa86bf06c40a440b9817202ec1af80288b730d4419d439787820f2c1a240f5807e010c1cb80f48b6b062c0c042f185e20f622c4c121024a00fa27bc25904ae13dc148825904ae01e401f458182660fe42af850e8aab0ae4466452585762182282c27d08ad13fe0d6814889ef0114193803e89eb09b414e44b3853a080c25944d1894211fa259c15f028d11e613d811488ef048c0908086833b09f4257419b833a066c14e44758942115a239c1cd037d0b5617282d488e302d4015445385720aba209c18512710efe22e89128773222c1ba894112250e8616f88b286ff0aec0a7853286eb06544904373831606a40bf407f869e01fa036c4b500d909ae13a890a822f045c1354335802a257218ec26f09ed098e0238588823312cc08c4177870e257a0bac177052e05d2121c1b1083d08c61dc8412838b09fc4044157828e05240ab81550ec1036612f8391092d032621383e6818b0ae447c40c385120a5c10640ab86ea0f041b940958b02146203fc07f01560cd42a784f4808f02540628046812b04842e3811f008e182c06185d280db0c741df81c4808f011c4b7806c8127109c20d406d823e048406c80c90d5d01862508484809b1344036404b82da04d2023c047030a0602023c5cf023e048406c85550d5a1a9c0238061024a11c434f88870ce6024c2dc86af0906121c1fc85770af6145c26f854905b60b6402586290c6216741bf82630ba1012e17d811f0096013434288b50d41024e2aa811f0242036409288870ce6173c02381230126025423985b4812b002c462859c8127155408f812101b204942e7804700c20a4c1e8847908e618a4318863506fe090c0718263074213fc282852501260254118862f0c6611b423b847508a6125c31b44798b9e047c09080d90aaa011c03081230c92193431d826306fe11e42e8c24301c608c429284fe88f30a4c1e8812308da11d424b864e88e7052c0928123003200943344471823e048406c8555008e174424186af0b9e11e423984710cc1196622f83e48caf117c1f344798ba2120c2aa811f0242036435785cf008e198c23c86648ba3173c08f812101b2155435686a7008e0494091848707f215ec2be83c70a261a9400a88570546219c099832f0566052c0f1802d011e19a4348801d12ee18a22e7c3d707a20bca2dcc121023e03642aa80c9887a1a8a063c151113901860638061023e048406c855507ae0324023c12502420b7c4bd8047110e25f2064c9450ba1031e2418061823e048406c85550d5e018408f812101b2155435783d10526125c32c84790cad01360d08125023e0bec02640618b9e047c23a85d2809b01840268684818b031406480c7023e16e22aac0c5023e155406480c70b7304842dc40c5823e03142e745bf897a153c19940c58242155406285be8aab182c2aa80c3023e174a2aac1210b8d12fe25f8555067d25f6092812105260a6c020819e92f71a9c33982e90d5925e629f82ac92ef004c04182a692eb0e2c2b4497387560d124b8c1b7030525be246848292570024495496d865e02324b5c1b3034e0a7248fc26d0272247c09b4881826622040a143e387c60b324b4c125024201024b3c4a108311a8609f86a092cb0acc0134963910204ba4b0c45f088d141607180ff0a0a13fa4afc24d09112576296850b054a0204098495b88be0faa4acc21f042e051a454c103115203e606a838d01f1255e012802b065612da4aac3011149254e015802506a60cac1ec4873860a21ca4a8c1c9039a0f9a209c41306420c2a4a7c4450892096c10f829c929b0f2c1e682cc929707cc223825f0271252618f830c928f0f141e182cc928b0e5424682f290130ef408a44ed89da14d23afc75f10120c0c1828802901320441808808928709fc1de81128ecf125c2254761835a0a723afc7670ebe0bfc3b0493f832224fa4a0c21d053924fe0bf8181120e13da49ec419083e24ee0e6843a926b108c1fb492f85ce0a8a467c3b7119d13de0c884f7125e24d409c4939834205fa49ac24f126924de1738591054d24d60e4829c926704e410f8134926305a409b492f832213dc10f813885f3056409a8257026d0bde17c83cd05ed24b61dc84ae92570aec151492989e60f7a493c18304a205fa492c16302890b7618182dc9247065c490c2350301247e10c8918923b060c48c817e89c30b74270805492370eec1de841e9233073c128829c922f0494091815900492456092811f035e016a44ac14f027e225428a453d847e035220bc417064210e4185830f03b20eec02d44178642105c0e6843889e714f42b8410f876e043a158c09b056213cc29f49138942)) (q (ReplayFast.packedGroup 6 0x1f436b40a387760ecc05143e587d20f940e48227023d16fe12885998476047a2c4c39d097d15be11483610179139e1de8110842b020418d821509cd05e60ba8179039e22122abc24f04de047a1fbc4230b320fdc2af856e8833109c20c40598212040c02c8183124e0902262c305034613122a8c1510dde0ae437845098dd218dc37340e38a12038a281c01510ad036e12880da85070a0c28180e289f30e741a385be89eb040c05144b38aa22524482449f84661cea0afc0ad0145056e0ad815f023d0e4e147821f072511fe43f813e88ef0c7c1948966805b00b449f43d9805a11fa1a8c02d06a10f5e016899487ab00b44d043d1805a264a1e4c02d09e9074601681d085df00b417743b9805a12ca18ec02d0771066e016819a82af00b40ab429d805a253a14dc02d12a50a66016896a852700b448f428d805a2472145c02d123108f6016831c826300b41464125805a08f2091c02d0aad048601683d8823f00b414e40e18572218a066c1850d49032e18082d8805b00b41e883d70b120bd2023c2fb114d00b635f869b07aa0a6408f828b005a0054007800912d219ec33886750cce19e448b8677041a07fc442819307921a0433782e50caa03f44768672805b1adc016829905260a6c14586a9023e048429e402d824219f426184f9079200b402382e701961a0c07085c281970b9c34d811f024203f432880e10d31011e34d86970d0e038407e80cb008e0332047c185119500b635b867d0d920f2401782e7005a061423b83c90d6619fc473866a805b0b9c24f85110242048c465888511722184197808f03c61acc159869b024a047c09184eb0262061c0a5868f005a03f4336863d003618aa33ec5890cf91b4e1b48870819b03f406646b78da61ada345c1b102fd16264b4868b0b11192e03e864a8d370f5434d49ad832604d21e4c3c9024a047c1eb805d00b606dc18546c5802a04c2262c4c500a51ad60a7813e87ab0f54335811f0246028405181fb04160cf435a86c5024a048c012802702960acc28e46cd867a15821eac11f0246028405181fb04160cf422886b50d8a005c1ea83d7059e1afc15d851d0296054c1f586cc91db0f2408f812107a2035c06a823f06dd19fe14c829305360a2c33f48e7802a0494091886100020acc28588e70059076e0ed81428d170f5c1e888ed05e519fe34585670cfd19c6009800f0ce111de0fb8476808f0d8c11680469357089c0e781789353051c0e4814886a30d441c883d8896f20bc41b83690f810f36246844681ef113c240403b84ba00ec25b83cd01ed12de01d84b6934f0ebc1b7432d828a083203bc32d00ed05960c481650269074612e829d039e074401249a5802a155227ac21709e90e26246896f09020ebc1c4837092af02b44ab49a38416051a1c9c08701160e4c07b49a187120ebc1ec47758eaa1db41b4877488ff06d423f499f8f7e267641583691041266e3fa87bb06d21fb239dc73b01a9265e0e8803b033d05560aa89969013016c404805e93330cb421c407783b201da4cbc18902690cd600984d7029e0cd4010499584ea073414e499387120d441d583d887330e64224499185ce0b6a4c7c217043a111a4c5c0d50762036a2b5c1c71315104e0a7856b082604fa4c6c1f7026d13b600584ec8dbf003c36f407f870a01fa036c11d00d9045e25881169317037413d81be922b039c06a46498362051223fc1a9053906e6246847e835f06bc48a8649037126260c9888491830ca4460489f82c6051a0dcc89f035e06e448e498788be244a43ac8750559232e24684048aa3109c1f242ad90aa145c15688cb027d058648a81af0aa2227c0bf823b02c224624c2c48d03321012115c1710455260e1a884588373081c0dc8148930319641f581d7086d25fe22f844492fb132c26ac5110a3613524bdc4cf09a925e60cb897784660602434c8690971258e0a5895a92bf109c1f448cb8296232a43ac42108191326264887492bb12342254887887a2102369c43d0da5033e07e80ce8cc710f438845a189760c0c44344ef830a06843c544d582a2198a263c45f11de111c1c8833a813703f404d84c6890f078c243449f801e132a04dc4ef013507c60c781f082b3245c0ac4101893e040426a85a091df117c22441918322221239ec00f0e79149e293852091af117c09c848f8892036606c844685f31124223848f0675056617c88d702b223bc0a38137038e09d44ac829c928b117c22a493f92b20a32458c93f0322162231dc63b102d148e0ff88b086230c440c2852291eb054447a4633829606143194941801e1c9249cc009058a2182178c2b3065e0a92177c2ef05e124ae48582d889db0b9c276485992b207e226fc18710b2137c099490b860620d247ac4c911c512ce0d284b2881f126420744b3835a12ca2a9c3030aa52396037804091a707fc43a48c5830e159a04ac423012922660bf841b083e13ee0e984fa893b108c29f8587055a226420582bd093922d611d8182913b1d64375872510d606dc3f1489189760c04443c54b05b121f62a588c889db021427682a689bf137c28846a7801e1a9a42dc85b0a011ede21e87b690130eec08847e585f621f23c5c15112c623c239ec2eb11711cee12e81808e3f1c7c007800b0f151c7e39d80130e3d1c86390800f00161e32390c73d00261c823b0c2eb10c1) (q (ReplayFast.packedGroup 6 0xa7e1ac83d4852b060c1ba82988527117c32b83eb06520b3a134c1ef05d906361a3818c84c30e2400e424d866e0e62028c0090a49000e001805082f3089c0bc424986e60c7211ec00f126d027613b809c846f07dc149407d843201f2118c45f088a096c477422388b20ed422b421d834a157210ac3c507a1048622d8457072e0f141db83550241072e0e58907037d084e13d82750141083e1d983b5083d080e190841e83b308241e24077891a01da0ebc2750a09034602e830901a107360f7811e8037124400d418d86f216220bbc27708b5049618088cc8233117c0b940e3849a05dc1c380e281ef0d6422440d386da0482068c307024101de13e826f0901018e24183af090100764ae848d088a088c00e806304ae047c252823b0901018e0c6801c807b0de427c403187960f4c17a401d891a11144658401064a00f406983bd003a25d41d2401d807a232c069827f077a1234200823100ee1114192806312ba088c1f7846d049e047c21881d7039a076410e805f0052118422781130242029406080d106ee243c03d801d0b8a16f42e485c1069a092c14a401d8232184c31085ef0bc616bc18a801d0061034e246848103720e2c1d880d306e101de01e848d00ee120448881b880ef00f42468401088a2574111823101ca071403b8125039a22f203bc03d091a11144658401064a25d41de83a4807b123422288cb08020c94031895d044601dc01e80f7049e09b41eb804d065901de192848d014e113c24083c90862084a031c355041e0e2c1d58120807b257424684450446232c200803d042a01da01ec325091a08dc01e848100c60eb4101830b08520492031c06300ba072c2ab403d864a0e2c17a8231075e11f402e8371007a035211bc1b912de08c4127827300c601740e5811e842b0d544b9820f889a06e203bc48d041e25fc465848d08020c94222895d044601dc0eb823708720cac0a48415090101de246844511961004192821d026a01dc10a4237891a100431b82c4843b0d741664077805200ac03b836105dd0856465848d08020c94222895d04460b4c10a838b05ea0dc427b807f03f10856465848d08020c94222895d044606e44b7824f04e6047c109c4291201083e251845a84070e2c1d6837083a70e0c14a41c192fe0fd432c41bb840e080c08f411d85760bfc46641178daa08f447040df80de202205fc1d30cad020e22f894508b21294106407f81ce00fa01ac4db0a5a00e415380df12d900ce15a82c11061007e0a48172803708dc240401988c214ac12a821d0882177c09c82cd037610fc24983c1022e125c08e80290086020c05f808b04c200cc00c8035028e007c2eb85a70bb216c42dd820f003601fa01ac493078214ac12a811708c6110421f811d059a177c24b81bb005202fc045821d008609840198019069a020c1f78139089e11441eb826d028a09240e08429082e007c2eb85dd0baa0aa42d380350c59007e10a801f0aa21c0200fc01d003e168a05fc229017d020e01483c104aa125c21f8463010602fe2b780bf068602341dd80d1014e226c1eb855c8107010c01481390116098401980190b5a16dc14f8509003a16aa00cc08b005204e42fc85e70bb616a404180190b6504760ec8999092614ac23184a9049209b4137845b0766107a08bc493073610fc0dd82cd0a56087422085df027211b4251847b091a24ec21d8433127a051448d81c103b2101c1d980290bd2045c1fd860e822f00a40a284bd022e179c30685db0be616a430a8611048a084c08e8319068e09a208bc34d0936045c18b831b0b5512f61c083790c31126e2f284bd0be1045e258849b022e167c2d2811d0ac917a62fc85ff0bf6180c2e6834d062e0e0408b44938242177c249893b02fd14ae2ef818084cf0db4242421d872a099a0ddc5df0882089c0eb852b049210e40dd821d0291177e0e983fd087516de2d685b7025217fc14f85fa8b6f17ac14f85e88b5b177c14f85dc8a9b269c1d5845a843b087422081d7087609241fe82070a550fee2f584bd0bbd00ce01585c50c1e16dc30b85ff0bbe16b400f803284cf0fec179404f84ce013a25ec12904290e962308120858b075c0b942498876125408f4215842a142416282bb0fb5085637387d702a61f32041c1290dba020c32980810c71020e041864a806b00d41c08317042a0924323854d09620e9425e462d8cb6191432e86710c590aa608d86410c8618fc322829f05521aea295c227027205ca134c4b104d20e942954671806a08521e2c3c507a60d12337c1f7110a26344d58448865726a40a489590aad070e07380868063070c018431f863e0cac02e466d820619ae05680a08ccf0024375448984da09dc06a440385ca1302193c2d300f20c9c201406787a6225a028c06700a212e214ac489052a0cca1e4c24f07910a360e4829705120a3232ac45f11de0e44223435b86b6260a235c46b066e2192328c30305ce0b6231ec193135a18de0c0817f027224cc0e485568c570f6446f45c392660f640bf44ef8a0213bc46f4545815a139e015802506560b32204c23f12e10fa617288f281e721b415182c50e0502260798088875315143b440e584fe139a04ec09d022901360eb8219023d00c6072803100990406250841a809f0ea4027840902010eee120826f02fd0a2e1a9812080fb09b414540338066) (ReplayFast.packedGroup 6 0x6840c28039006e22cc09f814309d6091c1c28069029a07f4141430389de1e5c46f8501038e061426584eb0a22078c457814b0f1e195c4ad896107fa0ca41e7843680c301b40b0830300c10b762ad82dd12290c0e008800d002a1d743fc87290f061fdc180823f11be156c48a81a106c603ec27042dd86da11e2030c06d02c213bc409806d02c2018418182dd11be14040d08185065a0d743b283790eb90d761808326865b1404403818506f21fda195c2e50b190c9e25082b485bb0184036816102760c9c1b182dc860701b40b0806706050c9e11f88df0ad61402181c13b11be14040e3807780ee06fa145c44300390186401806d02c208fc46f85010342061418188950dee1284030848106d6097c315845f128a05c41e4828b12b50c0e46f8501038e068409d81bf0ebe09f415a42e3919a1a7c02942dd8ebe21ba156c30305b1080e25082030201063615986cc80db01b400a876900da001c00a86ff031a01b4008800d002a208439c878906ea20741d482ad104a054416e882909420b8c0d088e111310b8e0a888f108fe146c19e84e50492222c47482090f550b7619684c50f560194056896506550ab640e882107520ab42508945056a068420d841f041e0fea15ac45f128a228c22b42ad90420ea440e813b10520c3c0d1832d0f5602b419585f50566084c23983e4831b01b400a87fa814f0c9c021408587b222d408f406d810a01b43b68763097612e429a857d014e1dcc1f481510ede1da403382c50ee1029e25c8517097614fc344868d05fe06a442988cd10de0d24159831706ce0d9425f866111ba258c3b7406d810a029c25c89550a2e0cf40c6806d0942222c48981fb02860684080841f0642006418683ad09a101b60928955069212e443d84bb0b0e152c18082ad12fa212403681a309920fcc0ee84ea80db21240d182dd081a014c1b3836500d90ab640b88f5102506360538955067a261c18083db024a0acc4aa833d0976161c2be8535055a0b8c0c682b5099220a416ac2c510990ad60fd81ff08b61ed424c835c831b0494159830105c6255419e84bb0a6a152c048888903f6132436886cf1052213415a82d5031a215a171c0c107790ab60928955069212e443d84bb0b0e152c18087fb102e068c0d482dd081a014c17182e506ce01b2053c2ad1076054425c84cb014e0fa41f042ad89720ab441f83cf12c60fa2207c18b023d0f8626a8842814f12e443d83050346138c47a84c9114a015405387ae879f0acc466856105f60cf44b383e112250ab6265858509720c140d184c9114a0ab40fd833d0842103c22d40a783f60cf407d80a6810b021420b882f106612ec29a857d058a2072042c3cf0109105e4be8830879f12ec29a8985003a0b7c19788b310390ed609d814f07690216042881c858f105c0004085810a12ec2a582c70e7e0bf64c8882e858f12ec2a5807b0e7e1dac41782e706ce0d9445c8861069a0cbc36186c7003a0ccc419854f05fa122a042c001079e20143c881e709d61cfc0428187065e007441940ff81fe0b1c2a085068853248c08f82990ab90cae18281a311061abc0fd832a877f0efc1ef4425802a14e220cc56d084a0f4220bc4eb03c600d20e5c1cb02fd01c60388299116906e60db817e81c306e41b180e0866b0aec31483350a6d0f5617381a882b706b40ad4235884e10020dac235062905860da87c30f7e1ee400a81610f8a1f0415c8125035e1d520b0c3d5002a1f0c0b087550f8210443e3841385ca2242208c923043a1aac08f81bb09fd101617f85ce828b0b240a243fb88560c320dac1b50f750fa628b88550942050409f81fb0342222c3f2841e87070bfc27941b587d20f520d4c4bb10f9019e49184a1084e106404981b7036a06a403383e50706166a1fac17100490fa61f487bf0f721f143de815107df00541a1c4cb10be146c1a143ed85fe26921f5c00f11a90fa63e1845f0f7e1ee400a87c107d21f1c1bc818502fe06844a883ed0a2e04fc0a1814b03f6195c1f584570652128421b43ed8a5e15dc16243e9802a117c00e848d077a0cbc4b082b303c6165c29982ff029603243e44379802a0b9445d837887bb15fc43a43d7830a21da1eac7cb087a1ef21e9c2e70d4d023e16f808e872b028446780a485eb0e5417a43d185761ae21e4c2c908560fb21e0c1eb126105160a288d10cad0ef6246845f0cb209844b083eb08620f24127821f08ae129408f43bb85720fa21dbc33d08ba24a4229428b87560a2a083c10700b90da61b487bc876b1bcc38581510dd50ec619182cc875f071409043a5802a2502151c53105450e86007876087370054333439982a60f721c4c14f0d890e0e1c183d9070f11940b880c88707024c25484ab129212cc08f822712bd0de6477848712fd0dde17283f886e3124422341a7834e06cc0988557030101c608f829900e220221b0c55d023d0d760d18410856303f4158435784f211521a1c1dd02810cb60d188d3111e23a2195c0fb0cd502f600084b90a16145c20940798a22146c20940238046089403c83d301790c960ca8180863b1ddc41c830110890c6e1a983448633112c202832f07410c560ad814486170d5c47f42ef90320da440542ed8a2625ea0abc1bb02ad0b4e1dd8180858b0b9442b82a303830cbc15981c085830cbc00e42a98346154a153c42d07cd)))) (q (q (ReplayFast.packedGroup 6 0x2e60238813001a25f2045c0b307610226044806f015a009c012828d00d2086410f890d011502260568089051a02e2044c0ad0a8a164c1e5835306b213d404440cd84a2067a045c0ad0a8a23fc045814b05660ec41978310817305cc1c982190cd9020e03f80b880ef12ec2c3853f05fe06a4429886f119a0c5c1ce8365069212fc25a84b10815015e288851b0a3e03e40f04047806e011c03b80570a02061446f81a1019a04bc01b804700ee237c2808057030a068444a870680af237c0d9823f12e2140402b84290105015e0b880b50246009416582c900ae035406e80eb01a5048e0b88470819b237c0d9848d085207bc4b040838366117c098817102460dc414c407780ee020c02380370a02061446f81a1047e25c4066813f025f04bc44a86fe825f22541bc870c819b237c0d9823f11d625e4246801d12de10a4454898f042a11a422c40778106011c01b823f11be14040c281a112e204bc09f80cd00ee00440f3814d10520bfc09983dd0a1905360f38011034221dc28685110a1e0f1c2af82d505fe0f7203bc0770f110336066881c827f14040c288df03421e5441081e710ee143428b813f029604c64ad88c10cad04be11f848d003a25bc098848105920a7a041c047010614040c288df0342225437c40838ff600dc0238083101608fc4b8812f102e0054280818505fe165c15980bd0263237c0d9842902e2256a097c0470a020614197801d0179020e0238501030a237c0d08083112a1bd2041c0470a02061401b823f10061fdc09780830b720dac2b440838a02061446f813b0262020c1bc845f100e1164246898e8263040c27a849f01620a62097c01d06f2201a07fc185019b0de441940bd86f2205204ec0e711c9023e0818593031a057a03cc38f0675011e01b8047000e004400680150e721e2404e86fe808f033402388210ff6117c1a1814b12b60acc2b088cd067a0bfc4898828808f00dc0668047017a132c25d857b00f214d404782c50e1902f601b80cd008e00dc04780bd01fe12ec29a84cb0af611b416a81b702fe249c0c284eb03ca079c09782e50a060ddc43082b703a504be3cd80bf013a067a07fc2ff0686018446640bd8976152c40a82e505b206a417d8817036e05fc493841d10d60256216819e811f025400e81e3065e023c2754047808e02f43834047901603fc22f812f107e06dc2508913008e107a097c4070686052c4ad865705922304468817e81eb027407a40ff897614d407f408f811e22e2066c0cd017a1c0a066c81d105e201401b80cd0e7e04bc0988832825f05840978036819b01bc1ba809d0f22033407a4131830e0de2097c261012a007411d81e305160cbc214821703de0d6c22c82230f220d14276806d0e7d03fe00e82f107790276036809c81f308b40c08183030a06840ed8132812b12341308447047611a4214406d812a01b205fc16f017d02761ba806f00e202d41fa4095815a01bc012828d02e201a2036c37500de03d40c5806901620fd2034c3750b320a5201bc03700d200543b44069813a00dc008800d002a01b40b080690e7208fc46f88eb034220844128789104e0c040a88095122a11fc414827b067a092204ec069006e01b404e8160813f003400a8738813b0044006801502761ce411f88df0b6a068441087890602245413d8327037d01a601b80070022003400a806d02c21cd43c386fb047e237c1ba89150b6a01ac056827b039a070a030c14b00d1014e2468960806f00dc029806d02c2237c28081a1030a1e2c3b74055844e115a029c055006e1da4030806d02c2014c28088eb030a0de43b84053813a237c28081a1030a225436d852300a61d4a04ec501030a1a943a8406b847e0b7446f40558eda00de0368161006e018402a8821047e14040c2806b0d4a1e22035c55b06c60ea4437405580da058401b806108da0154035850111d613bc0c2884705ca132c2758861117215ec0f381e5069a074c1bb406b89de20ea02ac05500da05842808185006e23ac46f823f00c212ec275885d0a6a078c0f3806b00ef0de43cd406b91ee070c2ad8915065e0db413d809d10ae11e404f88a10e1901a6159895a80ab01b40b0803700c201540f388df0a0223ac0d0818510ee143428b8143027e07ec0a5895b0cae117c23a88c080ab00dc0368161047e237c1ba85b50f2a156c48a836d04f611e408f80af03de070a01cc85b02c100de030803700da05840f3885a806f00dc030806d02c200e427787430a02061446f81a1112a148c39186d900a702b44ab821302e207440988086807300dc030806d02c211b407c803911be14042778069030a071c02980e31049014e0d084cb0a3612e443d813b01c601dc1808955024a050c291805300aa0d240fe806b074e03fa03bc81f00ce01da071c2e7058d00e600084db097615f4174818707f2038c01c40f98996144446f850109de01a40d0812f01f220ea097c6fd10d2148c0a589570f5103e60c2886710ee052c0f1852301f223bc19b829281f306144ab82c705d6258424687b0806f00dc03681610a0213bc0c2871d0996217427585110dae078c097814b12b623bc32a82cb067501a6280818510b900de0368161060601840368161097221ec01b8301047e237c0d0805501f6127c07c80dc806f000426d84cb0a3612ec29a87870d261a5446f850105ce) (q (ReplayFast.packedGroup 6 0x6600c80030ff62054209880a8033001c001843d0976152c01c8019024a032c15982b905ca057c4234019897614fc4208019028a20fc439883a807312ec2a5843d104e1af4360882107521a144aa8125019621bc00c814506920dec1ce8829093a2092003c00700c600e43b14063800600e403186f9060217443fd407b865e165a031c039101501260748070807b05740dd401983621284080824306420c341d6820f09a2251400c8454807310f401c8003007a00143b9403d8eda1b6c02487688073000c01c803d10820c0400287130ba220b201ec12d080e12ec29f81a30e120aec41140398006018c01c800500f612ec29a883f0e1e1b3c368882906020aec02883d105560b8401e886e80c7000c09684bb0a96018c15d87071122194416f82e50db226143864063825a0acc332833d060a132c28f86ff057e2094016895b08be251432c81e308b20dc4252804c80731094002803900061e543ce86e300921e2201cc1e70996147c016c4eb0c66217a001c0031009003624a8318800b06c4324835f0d1601f40c14003887a20dc40287d9103a000c417879103ce00b400680050ed61cfc26184eb0a8e06140bd868b125500b60068005005a20bc0f3800500720b9c0f384ed065e00743b58703118a20ca016c78f0e9e1b8417388c511720b043c9400d801a1e4439f837510b2018c41781e70059018e0d880d3030500b618785fd12161daa006c81d001a058446f8501047e06c40d281850772127c248848300c60d8c13581470296219c288854905f90036417800d0f22079c276832f003a137c4194003800600b2078c1f501e100b6016881d0ed61cfc00387030976152c417817b055a24e441a8831121203fc345417b85be0b944c28832805b00b440e40719246087408f402d8e7e1dac1ba882f002a130c00085470a5a00b4419885705ca0cbc16c82ad04d20bec41a8243094e01c2016c3b911c1000e417802d00062072074c4630365000e00682e70006058428080c1830a0b1a001c2e70ed603f425d854b0ca220d4250824305f6000c16b870306c6034c242402d8ed6207417380c102c2237c280823f036206b40c2856702f60ee4016849f01d2262c04380ad08f105ee3728705134619440a588db0a85030606087ad11b2082c4d181ad034a0e5411280ad023e05ec490825f04ae2582003c015000d06ce0f783cc800f001c37f41ab926a15d44644041871601020d1c85110561c4417f8628831b20140bbc43d106d05be40987fb102a1b7c396414582c605144ad41438f6e1e9a09fc06d0fb104de1c6836e815f0b9c260409185ce23f2036c7e300da1a8c3ee830f0eb20c1404887d1008e068c15a845f094a17d44a881be81231d643ee87d500921bac182816f074a01de1ba83b9030608ec18a406d8faa1f4c35187dd05fe01b404881af0fa207fc02380770342060c46f823b027e037c1d283d50e4901de0a182b5026e1462036c7d50d461f7435887a30c6a1f44023806d0206237c280849f0532081405780a1044a04c2036c04702c201dc1d2806d073502be491823f11be040c4758299014202bc4544171831605fa059c0b3068213d2067c22f019d05be2aa88cd0fbe0acc0afc16312b505361678980827f01243754137893222b2097c3d906c104b618288cc82471f844708724813b109c04e8902823b10f43a441118532060a07dc43d0fe9011e02380370fbd03e61c5838d11c903ae007892e81c7108c15440d3847606c40da40c5801e002c3c140b9928605dc086409d85ea100204cc013001e1c62047c08f002a004c3bc408f8f4200443bd4005884a0012044c0890eae00443a64089802a004c3a5407f83d604da038c11f03560c52011c1d50045015e12e8996806f049c01b4035801e00d2024c0090239011e01b87d90faa0ae402383a500921f8c47e82df05ca26143f04049806e1f5402380130efe0e6c004800f074a1f6415c837500921d6418083bb11261f8429d88e111d622340d083d902c223a435780b50f46081407d80a08093101c02481b7113a238417d84030fc1011e01b87d90faa0ae400088610a5a0b9415282c10fc100de01b8057008e0054412403780ae00544108057000e00440068015017200dc038878900fe1eac39c810301ce14f203fc81d03fe198428d851509e2152428586ff0e72027403782df00fe23240c28829025a078c0e188f7049a02a419c80d101f60262038c15100ae001c008800d002a011c01b8789103a01c437f87ab0e7202b40378027004a0acc1468069040a089c4868457076212844c288290706209a038c0910dfe1ce41ba806f00e20a1c05a846b004e251c1668111063d015e4be8047107603ac02b803701a625f405c804711be0684434852302960ed404787b280af058425c80eb01a625f4023803702761b2c02b809100ee209442480890189015e02380b912fa034c0758161006e015c3d9852311ba06841da8129030608ec41280df01c61d0a075c0d312fa02e402380370f32079c02b81610a0208fc46f818512e20684424888105fe07ec0ff87b3020622ac24f80a1067a0a6423f80b10769015e36584cb0a22015c03b8849036e05fc1eb882480af07fc02b40d392fa011c41840c5876a0fa205cc8051016011c409803701721cb43fd801507da0bb440b8535036e031447082e51029) (ReplayFast.packedGroup 6 0x1fa43f7801d002a0ae403d404985fe1fa400a801d065e08f42cb8727056623ac1de40398fd60bfc3f887e905ca00542d084050b021d6c3f786f306f206140c389210a021c9c03780f48067241404a841c8063094c326400b837a09c402d40018072045c000800b007200c402f80328073000400587951162002c000879b001600043c8800b00720ba400580330096000402480510dc6019c032805f887a1e7a025c0010e360ba4000871b00921a9c3cc404980021e2201cc0010e3500ce00580010f09002e458800a805b01bc18481068017002c4178001005a00c40168033001600e40328067000201e441987030b160122019c00b105e00e4016846d0002002c03c803105ee1cfc173883310621b1c36189390e060364031876b01c60e8439e84bb106a0b0c01983310a9612844c882d90c3a0e7c2b1403980162072016c02d001605da016c805001700040058099009600b4018805f0e8200e441e40658efa03cc22f894b0109017e005804b005a00040188099097614d43a0883b0dbe20f201cc2eb0071012e0058820807312ec45c88610afa0702016c07100170004005802d006200e4000843d0e421a4408e82e70352214201cc001006200e4342811d05ce1a9c334402d801600043fd802d0062064c39682e70c760bfc074858100961be2016c7fb000202e40058031005900e60c98427120602741918658805b00b43964031832600c400e402d85ce064c0dc876310320c0446a86d3102603fc3de400b805a0004005871f0e8a12ec2a5882705ce1a9c423843d0196213c08487708017043c00582e9097606a42a585350afa00e424582fb00be1a9c16286690ede0384062405f8016130c26e88290ed206e40db81850b3a019402f410f8e72004c17284bb10c214d42be82b9058a1d0a07fc77d00ee011a016c8150e5a03fc00080b90976152c46182db007214d41b4802d0ec62064084c77d00c503fe00080b9118606a440b8001017212ec2a580390a6a00b43b1877d0372063c023406380c603ce0c4828d026903860b280d900c7018c0c780e080c7018c09c40d982d207b2069c00b118d026604c800b0e6d031625d853501e621842e388308173031438a80130e5101e603c871700261cd203cc00f00161e1a033c16d0262012a018c0311195012629a857d058900d633186f8806300c403c4001806a000434840358322262401a83c101a607c400081f7110a263446b848f029619a4029845d0c76063403382b90c620f7c02485710ae6050c1e384cf028207fc0164035827600044c4803480ef063c4bb40558502037406a84ad026d014e1ec84ab00ee13ec20d4049815a021c0e88209009100d60fb898d110a235c337817901b100b60b78804800300b40008804805b00d40fb88850002014c02a88b1131200b417b8833106a0b9404f85fb02fa077c30440559162262417b840700a600d4442898d039e00040168435106620c417284230c35014e000881c806b20bc000c8b1005a07c40008989110a26340c28189029600d402a80ff00a60f4c05c873280a7014c40d40ff81d21cbc39882b9070503a617f82e707d6204a02ac80d101e1cac02982b905d60fdc40840358ffa1fe43ff88c303562004250808504320152000c1f1005a2624442898d03ee06140c4814b01d200d407f80010e8602e43a3400185ce000207fc83b017220fa01ac98d029622140c280ff05fe00d43a1874505720b941fb4035931a052c09d800f05ce08f446e83eb065e00d43d940ff907a20ec3a082eb05720fda074c2f7104a1ce4410882705d206ac41485fb010a077410c860480a702e4409402d83ee014c01640e18b7e044201ac1f7117e19ba000c00f006a0002069c1f102ca0f0408f406780ce21ca05cc2b9094202e40fd888b076e115a05cc1410a3a145419e84cd077d027e08082030dd900b64c6816702da07dc01688ef08be027c19b891306e2128408f8457041208dc4b98262813f23bc22f833706e2047c252894508ae07640a6407f85f6108420e407787b2107a038c8871015019e43c88e280c7069c0bf4049821219aa023c3d90b86060c0c48239023d00f600d87d0805b05ac03f401b835e000a003c759000e1f6200cc10f0171001e00187d10d4601b43ee80470faa128400389450fc20cf4195400d84660c92003c06d0fba00160338046800700143e98003000a1d62001c00700060014036800d0fba1284180845f0032251422b8161067a07ec10582b10f450066250845f003600f422b400d8006001403687d50fbe12843ee800d06020382006c7df0fba0eec3f040078d42001600280150ff6001400a8685000e001403b809e800b0014024802d001a001c001876d0032018a024c00d0ec60014006862f005a003400380030ee61db417f806304c2123411d85550ede012444f40638ee61dc41728405028a1dba024c98f00e100b63b4800d800a003200cc979003100360068003000e1d7c25c887b0ff600b40b1892503420b8a016c8cd0572204a00cc21d01d1003600280490032001c25d85350996147c10e802d01d2078c0cb800c8093034c00c80070d0a0124142820700c503a60dd806281a7000c00c830f087a1a1441086bd0d821e242468411060221bc4aa812503ce188441284eb073a0d2415e824b06fa160a031c14702b6052201cc3010915))) (q (ReplayFast.packedGroup 6 0x1fac3f480030c7a008c00680510de500363f480230fce1fac3f680d9001a22443ad800b00c60bdc4cd80ab0c31003606c800d00ee012c0238066801b018c07d40038fce007c009800300161c9a001c00d0032000c07d4019881203ea009c01f007a1fac3f687bb0032002c39382e7002622443ad80c10371007e3f587ed0de6006402882df05ce007c3938373033206e4053401d85ce1644075400d803a0032001c00301321fb400180990eb61fac00780248033006c00c402b823a1cb2013c155004e04e40f9815502ad00a600080650319009e0c78156804b0b9c44840238fda0b9c00f81170e4d004e3c080d30fd21fb43c080130fd622443ad8185037206a43f9401f818a1fb2008c35708b1002e458800b013a004407d87e68023002c04e8011000e007c01c837506e6021200fc0230022001c0058049040a007c23a40238022001c1ba800b013a008c01c8373010a08a4110802a8047002c04e8011000e0dd40118025010a00e2012c073051a0092011c00b013a1e94008875b000e0a1c011802702c2012407e8249067a007c250845703f6086410b809b0b9604ac2e6402780220a1c011829711d6140411f806b01aa015c0778025004e024c113829c804704340e28115047e099a008c02300520042015c0b7016a0be2014c023016200a2011c02302e201a2014c00b013a193c47f828d00d20814486802b003300e4006c06d0f9d002e00c800d0062002c037802d00460814058801f0052067422b402d80de21ac02c805a8017003400c806f006200b40dc8971032a002a016c0b3005900c601b80050fb900ae32788ff094211dc1f184568053042c051805c8033003404e8019050a0a1c1448209005207e4450866b068209fc22b845f02e61512014c0290056006414382850132001c48380530d2201c40c6866907da18ea015c0190332241a014c00d00320824142809908be2584477865500fa11641118351085e125a00cc00d003200a4018802b0076249c08f402b806200a404c800d0056047c12b825904b60104022803f00ea010c118402b8032003410280b1014a0cf40bf821f00560acc0c281ef03c602640038055009e04cc43b86ac80ab078c04c8007009e21dc342404f8a1a2154157818c80770814058803a80870e3c2dc833b05e625141e18235095d010605680f08077007c1154031803205fc014800d032a047c10280b1003e116411180a10682044c01884e6805302640068291052e01cc01d819b017e073c0128029015a25340fc80930ecd00ee0bf80198076027400c81c90232010200cc0990c6201c40c68301000e1a4400a803b001a006422f897d0cd1006604e8019008201cc0e380250052022c0214041823e0c9412a824f088d00660d083e7056a254400c403b801a027414b82050162007c0df845708b201e420a834100620f9c2734031852e087c14e81c3088e0e442dc4019882a06fa006c00d003e0a5c143803108b2088c1cb8345016e0d6c00c4031801a007c10b821b043200ac07b800d04360864015802500ea0b34008821701320a3c26381c3010e00ec169401f844e08a4233846509cd006614e829a8023004405c845904460d1418d830a8023089c114864e801b027400680110032001c037886b00b60414106812111be0274106806f0062007a00cc011001a027401b801900de21ac02d8105041a00c4090801f81b624b41b9811e803300dc008809d003e030c106848904f209b413b80ef01ce03741b783c3075602ec22a81190031007e01b8011001a0ebc00f804f02e2047a018c03101de0102027c0ed01aa035c1288045071600c62a6836e803f0ebc01b8011001a08e402a401988be139a008c00d0032001c04c8010803301bc06f805b013e03940904011801a00440b08019015603440c18927048209cc22b845b06aa0cf41a283b3003e267425b8015114a1dd41808070803f17dc2e986070c4e187c0ff804e802302ac0b082ef0bee03440c1892702fe181c120818b027a09cc2f0845708be007a006c09d00460264008800d07b200c40c081cb012a020a018c1c702fa047c13a827b04fa0382011c299032a00c40c04011815605840d080070022071c0cc817d032a047c1ec827504fa0c3c22d83c5072e10dc24b82f30046182c312861f0c46189c30c846f07e20c72011c08d05dd00460c082d30522094c1278255008a00fc16f80070156058401180cb0a3613f42658011002a023c044878d133e033c3c140cb800e02ac0b080e305de032c4b0817281c702ac04688fb019502364ce80150a46050a011c087011a008c19780cb0b1e2672070c1d708b603741aa897281b703b406d864c81a3060c493817f04da103a065c6010bc204a42f640c585ca1fc205cc21b0432193a04fc27504ee016a04ec159003502660008037000d025613781c9037d002e005824081270d6419d407d88be23bc4b0865904461164164835080f7024c1398387025d01e61028394805b01bc08188b7005a034418380f90b29001603c8005006e0004036800712e208ec0db892703721284080809f083e10b4184819f010a09242328457040a01f418d895a800b00dc000800500d901e60008065806e1f6202fc03702a210f41f7882a80971fb43f587f10fd21fbc1dd875a8093049c00d80398fce00763f687f301f600e43f582ff0092) (q (ReplayFast.packedGroup 4 0x3e005872c80130c04001803705ce08f400e83eb0b1a0cbc159866908be0cf4118865912b600440268458800f004c00180010576003c003806d0fba06dc0dc801905f6107400482e705ca048a004c421030a002400b800102760a8c3f0890507fe1f7c168817502a6197a00cc0030002003c003806d03721f7415d86290a6e14b42bc87e1033202bc392400f80320aec0048003029e006c19a86290b0214dc29f838109ae142c26780210712219c0a0834f042209140ee800e8037006c00484b880370aec0018019003623e41c08313029e002442a84d90a2e0abc0108141067a0d1c1d180a90236025c0fd84bf014a1a7200dc14f05760024297853510aa136428b8513055e00840a0838910ce0d1c1d18081012e08440ee8245067e149c0f4401985760024001801908320dfc0a783d10b2e14bc1d184d90a2e008435a81410696025c108826503ba0cfc10084e90ab1006615d800900060004003806d0fba06dc0dc818500321c9447087e105ca0a8c03f85808033000c000800700da06e44b88251036e1f7415d8009005e0b9c15084c10a5e0bec294841d006610841cc87de802700a4001400f83d20ccc2698520801b000c000813e800700340138002801b006c001c003001e0034393400f801e1fa2006c8b1000600f400a87e88007) (ReplayFast.packedGroup 3 0x50006000401b86908003000c00087d5000b001c00180050012003401b8035000a004c0068015102e202c1ea800e8013001c0028003000204fc0018037006a002c00a8003006e001408e863b00e20b9c0098405012219a40308342800b004400280170032005400180370002047421e805f1096004c22f8009068618c40a581b912e2032415380cc8033000c0088005006e002c01a40178022005c002c003000a00043ee40058006000400286a08023000c00087d3000600dc0098011037225c40db818504a200d4038800b00560b9c063881300f602f2008c011002f000c01b80708023004c37c87630012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14221 : (runProg 6 (evenMask 217) (s14221,get4 s14221 0) p14221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h41 h50 h57 h66 h85 h89 h97 h105 h114 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u33 := (R u97 Z1659 97)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have u81 := (R u113 (R u97 Z2520 97) 113)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have good : Claims4 f s14221 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R Z7693 u89 89) u98 98),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,(R Z1383 u59 59),(R (R Z2782 u114 114) u117 117),(R u97 Z4452 97)⟩,⟨Z475,Z1624,(R (R Z3153 u117 117) u121 121),Z6082⟩,⟨Z749,Z1990,Z3455,(R Z6842 u98 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R u48 Z2359 48),Z3821,(R (R Z7220 u41 41) u105 105)⟩⟩,⟨⟨⟨(R Z165 u3 3),(R (R (R (R Z7741 u41 41) u98 98) u101 101) u105 105),(R Z165 u3 3),(R Z165 u3 3)⟩,(R u96 Z1451 96),Z2840,(R u97 Z4644 97)⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1734 u33 33),(R u123 Z3248 123),Z6298⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2064 112),Z3569,Z6916⟩,⟨Z1148,(R u48 Z2405 48),Z3886,(R Z7310 u98 98)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z7802 u41 41) u101 101) u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1515 u89 89),(R u122 Z2985 122),Z4944⟩,⟨Z618,Z1830,Z3320,(R (R (R Z6543 u41 41) u98 98) u105 105)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u123 Z2225 123),Z3654,(R (R (R Z7009 u41 41) u101 101) u105 105)⟩,⟨Z1201,(R u112 Z2472 112),(R u97 Z4152 97),(R (R (R Z7454 u41 41) u99 99) u105 105)⟩⟩,⟨⟨(R Z350 u69 69),(R u96 Z1561 96),(R u123 (R u122 Z3081 122) 123),Z5720⟩,⟨Z676,Z1925,Z3384,(R Z6755 u99 99)⟩,⟨Z1024,(R u112 Z2287 112),Z3760,(R (R Z7120 u89 89) u101 101)⟩,⟨(R (R Z1275 u9 9) u17 17),Z2671,(R u97 Z4296 97),(R (R Z7547 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z7701 u89 89) u99 99),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u123 Z1405 123),Z2807,(R u97 Z4520 97)⟩,⟨(R (R Z507 u66 66) u73 73),(R u96 Z1645 96),(R Z3181 u58 58),(R (R Z6141 u41 41) u105 105)⟩,⟨Z767,Z2023,Z3467,(R Z6862 u101 101)⟩,⟨(R u85 Z1122 85),(R u112 Z2375 112),Z3829,(R (R (R Z7250 u41 41) u98 98) u105 105)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R (R Z7750 u41 41) u98 98) u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u96 Z1458 96),Z2870,Z4759⟩,⟨Z565,Z1770,(R u123 Z3254 123),(R (R Z6322 u41 41) u105 105)⟩,⟨Z894,(R u112 Z2073 112),Z3618,(R (R Z6982 u89 89) u98 98)⟩,⟨(R u85 Z1178 85),(R u48 Z2411 48),(R u97 Z4012 97),(R (R Z7354 u98 98) u101 101)⟩⟩,⟨⟨⟨Z300,(R (R Z7819 u41 41) u105 105),Z300,Z300⟩,(R u32 Z1533 32),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5003⟩,⟨Z634,Z1863,Z3325,(R (R (R Z6602 u41 41) u101 101) u105 105)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R u48 Z2247 48),Z3668,(R (R Z7021 u41 41) u105 105)⟩,⟨(R u96 Z1232 96),(R u112 Z2476 112),(R u97 Z4184 97),(R (R Z7470 u41 41) u105 105)⟩⟩,⟨⟨Z356,(R u32 Z1581 32),(R u122 Z3093 122),Z5970⟩,⟨Z703,Z1934,Z3395,(R Z6797 u99 99)⟩,⟨Z1029,Z2315,Z3764,(R (R (R Z7130 u41 41) u98 98) u105 105)⟩,⟨(R Z1330 u58 58),(R (R Z2677 u114 114) u115 115),(R u97 Z4336 97),(R (R (R Z7590 u41 41) u98 98) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z7708 u89 89) u101 101),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1419 32),(R (R Z2813 u51 51) u53 53),(R u97 Z4568 97)⟩,⟨Z512,(R u96 Z1649 96),(R u122 Z3191 122),Z6174⟩,⟨Z773,(R (R Z2029 u99 99) u101 101),Z3495,(R (R Z6868 u41 41) u105 105)⟩,⟨(R u85 Z1127 85),(R u112 Z2386 112),Z3868,(R (R (R Z7258 u41 41) u99 99) u105 105)⟩⟩,⟨⟨⟨Z261,(R (R (R Z7776 u41 41) u99 99) u105 105),Z261,Z261⟩,(R Z1490 u21 21),Z2879,Z4850⟩,⟨Z599,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u48 (R u32 Z3274 32) 48),(R (R Z6373 u41 41) u105 105)⟩,⟨(R (R Z907 u17 17) u50 50),Z2154,Z3635,(R Z6987 u89 89)⟩,⟨(R u85 Z1187 85),(R u112 Z2431 112),(R u97 Z4060 97),(R Z7372 u101 101)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z7829 u41 41) u105 105),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1547 96),(R u123 Z3035 123),Z5064⟩,⟨Z647,(R (R Z1867 u98 98) u99 99),Z3335,(R (R Z6639 u41 41) u105 105)⟩,⟨Z993,(R u112 Z2269 112),Z3710,(R (R Z7046 u41 41) u105 105)⟩,⟨(R u96 Z1241 96),(R u112 Z2480 112),(R u97 Z4220 97),(R (R Z7494 u41 41) u105 105)⟩⟩,⟨⟨Z385,(R u96 Z1601 96),(R u57 Z3111 57),Z6034⟩,⟨Z714,Z1970,Z3428,(R Z6809 u99 99)⟩,⟨Z1035,(R (R Z2343 u101 101) u105 105),Z3799,(R (R Z7153 u41 41) u105 105)⟩,⟨Z1350,Z2748,(R u97 Z4368 97),(R (R Z7613 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z7717 u41 41) u89 89) u105 105),Z158,Z158⟩,(R u96 Z1444 96),(R (R Z2834 u115 115) u117 117),(R u97 Z4604 97)⟩,⟨(R (R Z533 u3 3) u9 9),(R u96 Z1653 96),Z3211,(R (R Z6206 u41 41) u105 105)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2045 48),Z3501,(R Z6909 u101 101)⟩,⟨(R u85 Z1131 85),(R u112 Z2390 112),Z3878,(R (R Z7272 u41 41) u105 105)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z7790 u99 99),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1506 85),Z2891,Z4911⟩,⟨Z612,Z1821,(R u112 (R u96 Z3306 96) 112),(R (R (R Z6508 u41 41) u89 89) u105 105)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u122 Z2181 122),Z3644,(R (R (R Z6994 u41 41) u98 98) u105 105)⟩,⟨Z1191,(R u112 Z2435 112),(R u97 Z4124 97),(R (R Z7404 u41 41) u105 105)⟩⟩,⟨⟨Z346,(R u96 Z1557 96),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5305⟩,⟨(R Z668 u69 69),(R (R (R Z1894 u5 5) u33 33) u53 53),Z3352,(R (R Z6724 u41 41) u105 105)⟩,⟨Z1018,(R u112 Z2279 112),Z3724,(R (R Z7088 u41 41) u105 105)⟩,⟨(R u96 Z1247 96),(R u112 Z2487 112),(R u97 Z4268 97),(R (R (R Z7532 u41 41) u99 99) u105 105)⟩⟩,⟨⟨Z404,(R u96 Z1605 96),(R u57 Z3124 57),(R Z6058 u89 89)⟩,⟨Z723,(R (R Z1975 u98 98) u101 101),Z3445,(R (R (R Z6832 u41 41) u89 89) u105 105)⟩,⟨Z1040,(R u48 Z2349 48),Z3813,Z7174⟩,⟨(R Z1354 u89 89),(R (R Z2759 u50 50) u53 53),(R u97 Z4432 97),(R (R (R Z7689 u89 89) u98 98) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z7697 u89 89) u99 99) u101 101),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u123 Z1395 123),(R (R Z2783 u114 114) u117 117),(R u97 Z4468 97)⟩,⟨Z478,(R u32 Z1642 32),(R (R Z3156 u117 117) u121 121),Z6102⟩,⟨Z761,Z1993,Z3456,(R (R (R Z6849 u41 41) u99 99) u105 105)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R u48 Z2360 48),Z3823,(R (R Z7238 u89 89) u98 98)⟩⟩,⟨⟨⟨Z184,(R (R Z7747 u98 98) u101 101),Z184,Z184⟩,(R u96 Z1452 96),Z2841,(R u97 Z4696 97)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1735 u33 33) u50 50),(R u123 Z3249 123),(R Z6306 u89 89)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2067 112),Z3579,(R (R Z6925 u41 41) u105 105)⟩,⟨Z1167,(R u48 Z2406 48),(R u97 Z3976 97),(R (R Z7313 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7804 u101 101),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1522 32),(R u122 Z2988 122),Z4945⟩,⟨Z621,Z1832,Z3321,(R (R (R Z6573 u41 41) u99 99) u105 105)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u123 Z2234 123),Z3661,(R (R Z7016 u41 41) u105 105)⟩,⟨(R u32 Z1215 32),(R u112 Z2473 112),(R u97 Z4156 97),(R (R (R Z7461 u41 41) u101 101) u105 105)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R u32 Z1575 32),(R u123 (R u122 Z3082 122) 123),Z5723⟩,⟨Z694,Z1929,Z3385,(R (R Z6757 u41 41) u105 105)⟩,⟨Z1025,Z2295,Z3761,(R (R (R Z7121 u41 41) u89 89) u105 105)⟩,⟨Z1307,Z2674,(R u97 Z4308 97),(R (R Z7548 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z7705 u41 41) u89 89) u101 101) u105 105),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u123 Z1406 123),(R (R Z2808 u51 51) u53 53),(R u97 Z4536 97)⟩,⟨(R (R Z509 u66 66) u73 73),(R u96 Z1646 96),(R Z3184 u58 58),(R (R Z6142 u41 41) u105 105)⟩,⟨Z768,(R (R Z2024 u99 99) u101 101),Z3488,(R (R Z6863 u41 41) u105 105)⟩,⟨(R u85 Z1124 85),(R u112 Z2376 112),Z3854,(R Z7252 u98 98)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z7753 u41 41) u98 98) u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1463,Z2872,Z4775⟩,⟨Z591,(R (R Z1786 u33 33) u51 51),(R u123 Z3255 123),(R (R Z6324 u41 41) u105 105)⟩,⟨Z897,(R u112 Z2074 112),Z3619,(R (R Z6984 u89 89) u101 101)⟩,⟨Z1181,(R u112 Z2428 112),(R u97 Z4016 97),(R (R (R Z7355 u41 41) u98 98) u105 105)⟩⟩,⟨⟨⟨Z309,(R (R Z7822 u41 41) u105 105),Z309,Z309⟩,(R u32 Z1534 32),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5014⟩,⟨(R (R Z639 u5 5) u9 9),Z1864,Z3326,(R (R Z6629 u41 41) u105 105)⟩,⟨Z989,(R u48 Z2249 48),Z3670,Z7039⟩,⟨(R u96 Z1235 96),(R u112 Z2477 112),(R u97 Z4192 97),(R (R Z7473 u41 41) u105 105)⟩⟩,⟨⟨Z357,(R u32 Z1582 32),(R u122 Z3094 122),(R (R Z6002 u41 41) u105 105)⟩,⟨Z704,Z1943,Z3412,(R (R Z6799 u41 41) u105 105)⟩,⟨Z1030,Z2331,Z3793,(R (R (R Z7138 u41 41) u99 99) u105 105)⟩,⟨Z1347,(R (R Z2678 u114 114) u115 115),(R u97 Z4344 97),(R (R (R Z7598 u41 41) u99 99) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z7712 u41 41) u89 89) u105 105),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z1424 32),Z2821,(R u97 Z4584 97)⟩,⟨Z518,(R u96 Z1650 96),(R u122 Z3201 122),(R Z6197 u99 99)⟩,⟨Z774,(R u48 Z2032 48),Z3496,Z6880⟩,⟨(R u85 Z1128 85),(R u112 Z2387 112),Z3874,(R Z7260 u99 99)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7777 u41 41) u99 99) u105 105),Z262,Z262⟩,(R u85 Z1500 85),Z2887,Z4870⟩,⟨Z600,Z1818,(R u48 (R u32 Z3280 32) 48),(R (R Z6374 u41 41) u105 105)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z2159 u41 41) u58 58),Z3639,(R Z6988 u89 89)⟩,⟨(R u85 Z1188 85),(R u112 Z2432 112),(R u97 Z4084 97),(R (R Z7377 u41 41) u105 105)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R u96 Z1548 96),(R u123 Z3044 123),Z5150⟩,⟨Z660,(R (R Z1868 u98 98) u99 99),Z3337,(R (R Z6650 u41 41) u105 105)⟩,⟨Z999,(R u112 Z2273 112),Z3713,(R (R Z7061 u41 41) u105 105)⟩,⟨(R u96 Z1242 96),(R u112 Z2481 112),(R u97 Z4236 97),(R (R (R Z7515 u41 41) u89 89) u105 105)⟩⟩,⟨⟨Z391,(R u96 Z1602 96),(R u57 Z3112 57),Z6042⟩,⟨Z719,(R (R Z1971 u98 98) u101 101),Z3430,(R (R Z6811 u41 41) u105 105)⟩,⟨Z1037,(R (R Z2346 u101 101) u105 105),Z3800,(R (R Z7154 u41 41) u105 105)⟩,⟨(R u122 Z1351 122),Z2750,(R u97 Z4384 97),(R (R Z7614 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7719 u89 89),Z159,Z159⟩,(R u96 Z1445 96),(R (R Z2835 u115 115) u117 117),(R u97 Z4608 97)⟩,⟨(R (R Z538 u3 3) u9 9),(R u96 Z1655 96),(R Z3232 u59 59),(R (R Z6266 u41 41) u105 105)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2048 48),Z3505,(R (R Z6910 u41 41) u105 105)⟩,⟨Z1137,Z2401,Z3880,(R (R Z7273 u41 41) u105 105)⟩⟩,⟨⟨⟨Z287,(R (R (R Z7797 u41 41) u101 101) u105 105),Z287,Z287⟩,(R u85 Z1507 85),Z2892,Z4912⟩,⟨Z614,Z1822,(R u112 (R u96 Z3310 96) 112),(R (R Z6533 u98 98) u99 99)⟩,⟨Z936,(R (R Z2184 u98 98) u105 105),Z3645,(R Z6996 u98 98)⟩,⟨Z1192,(R u112 Z2436 112),(R u97 Z4128 97),(R (R Z7416 u41 41) u105 105)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R u96 Z1558 96),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5321⟩,⟨(R (R Z669 u69 69) u73 73),(R (R (R Z1896 u5 5) u33 33) u53 53),Z3372,(R (R Z6741 u41 41) u105 105)⟩,⟨Z1021,(R u112 Z2280 112),Z3756,(R (R Z7100 u41 41) u105 105)⟩,⟨Z1255,Z2628,(R u97 Z4276 97),(R Z7533 u99 99)⟩⟩,⟨⟨Z459,(R u96 Z1606 96),Z3141,(R Z6070 u101 101)⟩,⟨Z724,Z1977,Z3446,(R (R Z6839 u98 98) u99 99)⟩,⟨Z1041,(R u48 Z2350 48),Z3816,(R Z7178 u98 98)⟩,⟨Z1360,Z2774,(R u97 Z4436 97),(R (R (R (R Z7690 u41 41) u89 89) u98 98) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z7698 u41 41) u89 89) u99 99) u105 105),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u123 Z1396 123),(R (R Z2785 u114 114) u117 117),(R u97 Z4480 97)⟩,⟨(R Z484 u9 9),(R u96 Z1643 96),(R (R Z3157 u117 117) u121 121),Z6110⟩,⟨Z764,Z1996,Z3460,(R Z6852 u99 99)⟩,⟨Z1095,(R u48 Z2361 48),Z3824,(R (R (R Z7241 u41 41) u89 89) u105 105)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z7748 u41 41) u98 98) u105 105),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u96 Z1456 96),Z2866,(R u97 Z4704 97)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1736 u33 33) u50 50),(R u123 Z3250 123),(R Z6310 u98 98)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2070 112),Z3589,(R (R Z6952 u41 41) u105 105)⟩,⟨(R u85 Z1175 85),(R u48 Z2407 48),(R u97 Z3984 97),(R (R Z7325 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7811 u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1530 32),(R u122 (R (R Z2993 u114 114) u121 121) 122),Z4946⟩,⟨Z622,Z1834,Z3322,(R (R (R Z6574 u41 41) u99 99) u105 105)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z2237 u99 99) u105 105),Z3663,(R (R Z7017 u41 41) u105 105)⟩,⟨(R u32 Z1221 32),(R u112 Z2474 112),(R u97 Z4164 97),(R (R Z7468 u41 41) u105 105)⟩⟩,⟨⟨Z353,(R u32 Z1577 32),(R u123 Z3087 123),Z5809⟩,⟨Z697,Z1930,Z3388,(R Z6770 u99 99)⟩,⟨Z1027,Z2304,Z3762,(R Z7123 u89 89)⟩,⟨Z1312,(R (R Z2675 u114 114) u115 115),(R u97 Z4312 97),(R (R Z7551 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z7706 u89 89) u101 101),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1407 u89 89),(R (R Z2810 u51 51) u53 53),(R u97 Z4556 97)⟩,⟨(R (R Z510 u66 66) u73 73),(R u96 Z1647 96),(R u122 Z3189 122),(R (R Z6143 u41 41) u105 105)⟩,⟨Z771,(R (R Z2025 u99 99) u101 101),Z3489,(R (R Z6864 u41 41) u105 105)⟩,⟨(R u85 Z1125 85),(R u112 Z2378 112),Z3861,(R Z7256 u98 98)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z7765 u98 98),(R Z193 u66 66),(R Z193 u66 66)⟩,Z1466,Z2873,Z4793⟩,⟨Z593,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u123 Z3256 123),Z6330⟩,⟨(R (R Z905 u17 17) u50 50),(R u112 Z2076 112),Z3632,(R (R (R Z6985 u41 41) u89 89) u105 105)⟩,⟨(R u85 Z1185 85),(R u112 Z2429 112),(R u97 Z4024 97),(R (R (R Z7363 u41 41) u99 99) u105 105)⟩⟩,⟨⟨⟨Z310,(R (R Z7823 u41 41) u105 105),Z310,Z310⟩,(R u32 Z1535 32),(R u123 Z3031 123),Z5024⟩,⟨(R (R Z640 u5 5) u9 9),(R (R Z1865 u98 98) u99 99),Z3327,(R (R Z6630 u41 41) u105 105)⟩,⟨Z991,(R u48 Z2253 48),Z3672,(R Z7043 u98 98)⟩,⟨(R u96 Z1236 96),(R u112 Z2478 112),(R u97 Z4204 97),(R Z7491 u98 98)⟩⟩,⟨⟨Z379,(R u96 Z1599 96),Z3105,Z6010⟩,⟨Z705,Z1950,Z3420,Z6800⟩,⟨Z1031,Z2337,Z3794,(R (R (R Z7145 u41 41) u101 101) u105 105)⟩,⟨(R u122 Z1348 122),(R Z2680 u114 114),(R u97 Z4352 97),(R (R (R Z7605 u41 41) u101 101) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z7713 u41 41) u89 89) u105 105),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1425 32),Z2822,(R u97 Z4588 97)⟩,⟨Z519,(R u96 Z1651 96),(R u122 Z3202 122),(R Z6199 u99 99)⟩,⟨Z775,(R u48 Z2039 48),Z3498,(R Z6906 u89 89)⟩,⟨(R u85 Z1129 85),(R u112 Z2388 112),Z3875,(R (R (R Z7265 u41 41) u101 101) u105 105)⟩⟩,⟨⟨⟨Z263,(R (R (R Z7778 u41 41) u99 99) u105 105),Z263,Z263⟩,(R u85 Z1501 85),Z2888,Z4871⟩,⟨Z605,Z1819,(R u48 (R u32 Z3284 32) 48),(R (R Z6422 u41 41) u105 105)⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z2162 u58 58),Z3641,(R (R Z6992 u98 98) u99 99)⟩,⟨(R u85 Z1189 85),(R u112 Z2433 112),(R u97 Z4088 97),(R (R Z7379 u41 41) u105 105)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u96 Z1549 96),(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5249⟩,⟨(R (R Z665 u69 69) u73 73),(R (R Z1892 u33 33) u53 53),Z3339,(R (R Z6652 u41 41) u105 105)⟩,⟨Z1016,(R u112 Z2274 112),Z3719,(R (R Z7075 u41 41) u105 105)⟩,⟨(R u96 Z1244 96),(R u112 Z2483 112),(R u97 Z4256 97),(R (R (R Z7524 u41 41) u98 98) u105 105)⟩⟩,⟨⟨Z392,(R u96 Z1603 96),Z3115,Z6046⟩,⟨Z720,(R (R Z1972 u98 98) u101 101),Z3433,(R (R Z6830 u89 89) u99 99)⟩,⟨Z1038,(R (R Z2347 u101 101) u105 105),Z3810,(R (R Z7157 u41 41) u105 105)⟩,⟨(R u122 Z1352 122),(R (R Z2755 u50 50) u53 53),(R u97 Z4392 97),(R (R Z7617 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R (R Z7734 u41 41) u98 98) u99 99) u105 105),Z160,Z160⟩,(R u96 Z1446 96),(R (R Z2836 u115 115) u117 117),(R u97 Z4620 97)⟩,⟨Z544,(R u96 Z1658 96),(R Z3234 u59 59),(R (R Z6267 u41 41) u105 105)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2050 48),Z3506,Z6911⟩,⟨Z1141,(R u48 Z2402 48),Z3881,(R (R Z7274 u41 41) u105 105)⟩⟩,⟨⟨⟨Z288,(R (R (R Z7798 u41 41) u101 101) u105 105),Z288,Z288⟩,Z1508,(R u57 (R u49 Z2911 49) 57),Z4928⟩,⟨Z616,Z1824,Z3317,(R (R (R Z6541 u41 41) u98 98) u105 105)⟩,⟨Z941,Z2189,Z3649,(R Z7000 u98 98)⟩,⟨Z1194,(R u112 Z2437 112),(R u97 Z4132 97),(R (R (R Z7437 u41 41) u89 89) u105 105)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u96 Z1559 96),Z3052,Z5346⟩,⟨(R (R Z670 u69 69) u73 73),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3375,Z6750⟩,⟨Z1022,(R u112 Z2285 112),Z3758,(R (R Z7118 u89 89) u98 98)⟩,⟨(R u57 Z1258 57),(R (R Z2651 u50 50) u51 51),(R u97 Z4280 97),(R (R (R Z7539 u41 41) u101 101) u105 105)⟩⟩,⟨⟨Z471,(R u96 Z1607 96),Z3147,(R (R Z6074 u41 41) u105 105)⟩,⟨Z735,Z1981,Z3447,(R (R Z6840 u98 98) u101 101)⟩,⟨(R u85 Z1070 85),(R u48 Z2351 48),Z3817,(R Z7205 u98 98)⟩,⟨Z1371,Z2775,(R u97 Z4440 97),(R (R Z7691 u89 89) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z7700 u89 89) u99 99),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u123 Z1404 123),Z2787,(R u97 Z4496 97)⟩,⟨(R (R Z506 u66 66) u73 73),(R u96 Z1644 96),Z3158,(R Z6138 u101 101)⟩,⟨Z765,Z2013,Z3463,(R (R (R Z6856 u41 41) u101 101) u105 105)⟩,⟨Z1114,(R u48 Z2364 48),Z3825,(R (R Z7248 u98 98) u99 99)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R (R Z7749 u41 41) u98 98) u105 105),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u96 Z1457 96),Z2867,(R u97 Z4708 97)⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1737 u33 33) u50 50),Z3252,(R Z6318 u101 101)⟩,⟨Z883,(R u112 Z2071 112),Z3613,(R (R Z6964 u41 41) u105 105)⟩,⟨(R u85 Z1177 85),(R u48 Z2408 48),(R u97 Z3988 97),(R (R (R Z7346 u41 41) u89 89) u105 105)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7818 u41 41) u105 105),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u32 Z1531 32),(R u122 (R (R Z2994 u114 114) u121 121) 122),Z4951⟩,⟨Z628,Z1844,Z3323,(R (R (R Z6575 u41 41) u99 99) u105 105)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R u48 Z2243 48),Z3665,(R (R Z7018 u41 41) u105 105)⟩,⟨(R u96 Z1229 96),(R u112 Z2475 112),(R u97 Z4172 97),(R (R Z7469 u41 41) u105 105)⟩⟩,⟨⟨Z354,(R u32 Z1580 32),(R u123 Z3088 123),Z5954⟩,⟨Z702,Z1931,Z3394,(R Z6796 u98 98)⟩,⟨Z1028,Z2310,Z3763,(R Z7124 u89 89)⟩,⟨Z1315,(R (R Z2676 u114 114) u115 115),(R u97 Z4332 97),(R (R (R Z7581 u41 41) u89 89) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7707 u89 89) u101 101),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u32 Z1414 32),(R Z2812 u51 51),(R u97 Z4564 97)⟩,⟨(R Z511 u66 66),(R u96 Z1648 96),(R u122 Z3190 122),Z6150⟩,⟨Z772,(R (R Z2026 u99 99) u101 101),Z3491,(R (R Z6865 u41 41) u105 105)⟩,⟨(R u85 Z1126 85),(R u112 Z2385 112),Z3866,(R (R Z7257 u99 99) u101 101)⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z7769 u41 41) u99 99) u101 101) u105 105),Z247,Z247⟩,Z1485,Z2878,Z4840⟩,⟨Z594,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3261,Z6346⟩,⟨(R (R Z906 u17 17) u50 50),Z2136,Z3633,(R Z6986 u89 89)⟩,⟨(R u85 Z1186 85),(R u112 Z2430 112),(R u97 Z4044 97),(R Z7371 u101 101)⟩⟩,⟨⟨⟨Z320,(R (R Z7826 u41 41) u105 105),Z320,Z320⟩,(R u96 Z1546 96),(R u123 Z3032 123),Z5027⟩,⟨(R (R Z644 u5 5) u9 9),(R (R Z1866 u98 98) u99 99),Z3328,(R (R Z6637 u41 41) u105 105)⟩,⟨Z992,(R u48 Z2255 48),Z3708,(R Z7044 u99 99)⟩,⟨(R u96 Z1238 96),(R u112 Z2479 112),(R u97 Z4212 97),(R Z7492 u99 99)⟩⟩,⟨⟨Z380,(R u96 Z1600 96),Z3109,Z6030⟩,⟨Z706,Z1966,Z3427,(R Z6808 u98 98)⟩,⟨Z1034,(R (R Z2342 u101 101) u105 105),Z3795,(R (R Z7152 u41 41) u105 105)⟩,⟨(R u122 Z1349 122),Z2734,(R u97 Z4364 97),(R (R Z7612 u41 41) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z7714 u41 41) u89 89) u105 105),Z141,Z141⟩,(R u96 Z1440 96),Z2823,(R u97 Z4596 97)⟩,⟨Z522,(R u96 Z1652 96),Z3208,(R Z6202 u101 101)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2041 48),Z3500,(R Z6908 u99 99)⟩,⟨(R u85 Z1130 85),(R u112 Z2389 112),Z3876,(R Z7266 u101 101)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R (R Z7781 u41 41) u99 99) u105 105),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1502,Z2890,Z4903⟩,⟨Z611,Z1820,(R u112 (R u96 Z3300 96) 112),(R (R (R Z6506 u41 41) u89 89) u105 105)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u122 Z2178 122),Z3642,(R (R Z6993 u98 98) u101 101)⟩,⟨(R u85 Z1190 85),(R u112 Z2434 112),(R u97 Z4096 97),(R (R Z7382 u41 41) u105 105)⟩⟩,⟨⟨Z334,(R u96 Z1556 96),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5266⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1893 u5 5) u33 33),Z3351,Z6714⟩,⟨Z1017,(R u112 Z2275 112),Z3722,(R Z7085 u98 98)⟩,⟨(R u96 Z1245 96),(R u112 Z2485 112),(R u97 Z4264 97),(R Z7525 u98 98)⟩⟩,⟨⟨Z403,(R u96 Z1604 96),Z3121,Z6050⟩,⟨Z721,(R (R Z1973 u98 98) u101 101),Z3434,(R (R Z6831 u89 89) u101 101)⟩,⟨Z1039,Z2348,Z3811,Z7166⟩,⟨(R u122 Z1353 122),(R (R Z2757 u50 50) u53 53),(R u97 Z4404 97),(R (R (R Z7688 u89 89) u98 98) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7736 u98 98) u99 99),Z161,Z161⟩,(R u96 Z1450 96),(R (R Z2839 u115 115) u117 117),(R u97 Z4632 97)⟩,⟨Z545,Z1723,(R Z3236 u59 59),Z6294⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2061 112),Z3560,Z6912⟩,⟨Z1147,(R u48 Z2403 48),Z3885,(R (R Z7277 u41 41) u105 105)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R (R Z7799 u41 41) u101 101) u105 105),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u85 Z1512 85),(R u122 Z2984 122),Z4943⟩,⟨Z617,Z1828,Z3319,(R (R (R Z6542 u41 41) u98 98) u105 105)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z2212 u41 41) u59 59),Z3651,(R (R (R Z7002 u41 41) u99 99) u105 105)⟩,⟨Z1199,(R u48 Z2471 48),(R u97 Z4148 97),(R (R (R Z7446 u41 41) u98 98) u105 105)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u96 Z1560 96),(R u123 (R u122 Z3080 122) 123),Z5373⟩,⟨Z671,Z1924,Z3378,(R Z6754 u98 98)⟩,⟨Z1023,(R u112 Z2286 112),Z3759,(R (R Z7119 u89 89) u99 99)⟩,⟨(R u57 Z1261 57),(R (R Z2652 u50 50) u51 51),(R u97 Z4288 97),(R (R Z7546 u41 41) u105 105)⟩⟩,⟨⟨Z472,(R u96 Z1608 96),(R (R Z3152 u117 117) u121 121),(R (R Z6076 u41 41) u105 105)⟩,⟨Z747,Z1989,Z3451,(R (R (R Z6841 u41 41) u98 98) u105 105)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R u48 Z2352 48),Z3820,(R (R Z7208 u41 41) u105 105)⟩,⟨Z1374,Z2776,(R u97 Z4444 97),(R (R Z7692 u89 89) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14221 ok14221)
