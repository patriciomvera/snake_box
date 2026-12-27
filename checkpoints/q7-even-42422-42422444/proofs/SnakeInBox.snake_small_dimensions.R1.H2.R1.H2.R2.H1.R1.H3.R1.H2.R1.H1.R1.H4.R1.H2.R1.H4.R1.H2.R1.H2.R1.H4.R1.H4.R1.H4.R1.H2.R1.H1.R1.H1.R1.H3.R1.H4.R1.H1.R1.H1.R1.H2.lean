import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s31782 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3490121) (lf 130855440597066) (lf 1597579)) (node (lf 855780697969049742) (lf 9371864816135868874792) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 1071967772794011722) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 9224470996535902896148) (lf 8255266891) (lf 8255266891))) (node (node (lf 927837191354310794) (lf 3309947) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 2023607) (lf 9372026953419035902006) (lf 2023607) (lf 2023607)) (node (lf 119311307530437) (lf 1044912086343565324) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 9076545771971115532324) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 837756402579759242) (lf 7526983229984559317008) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228309039) (lf 9372063002007264231514) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978075) (lf 7748371179367729233934) (lf 67626206978075) (lf 67626206978075)) (node (lf 9298289549712696230074) (lf 7453376409769309945894) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3154452519) (lf 7600896313666168111132) (lf 3154452519) (lf 3154452519)) (node (lf 117661167575234) (lf 1157552658589745188) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587343) (lf 9076491719979493965844) (lf 17114587343) (lf 17114587343)) (node (lf 3424537) (lf 1108016358136594474) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624254603) (lf 3342675) (lf 9224444009022999085138) (lf 13624254603)) (node (lf 11879702673) (lf 9150503889449974857772) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 1157560360137310318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090799) (lf 91269800181786) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 927848735286345744) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 9298140900131284402234) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406036) (lf 8781541968785162420236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1684415537923154006) (lf 8781532974780047196196) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 103914386186381) (lf 9372026932528314974224) (lf 103914386186381) (lf 103914386186381)) (node (lf 9371806279240076607646) (lf 891801246301208588) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356819) (lf 1071934784022069262) (lf 138003676356819) (lf 138003676356819)) (node (lf 69826975227999) (lf 9002956955159259398182) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101716168335525) (lf 9150566931048665137180) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 11141128230) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 7453232284685629177876) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 8781560013969997512772) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293049483) (lf 3260771) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325524299797) (lf 9371783754641110941742) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448525) (lf 7305577262904345001996) (lf 14027448525) (lf 14027448525)) (node (lf 111225898279995991730552880) (lf 9002893898167406329882) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116560313417877) (lf 954870335063883822) (lf 116560313417877) (lf 116560313417877)) (node (lf 16845873339) (lf 9372062992111659581512) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 9224317869750525509644) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 9002920925262728740900) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 86441664369572614550798350) (lf 6641539521041959993372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 891801246435426318) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 9224263827654508593166) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 1071964470836232234) (lf 1056893) (lf 1056893))) (node (node (lf 1342130966160048171) (lf 7527109338470707314718) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410282221707) (lf 141300800765994) (lf 120410282221707) (lf 120410282221707)) (node (lf 1990851) (lf 7748515297854340235284) (lf 1990851) (lf 1990851)) (node (lf 3522857) (lf 9224480030123436720196) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5301854223) (lf 3178869) (lf 5301854223) (lf 5301854223)) (node (lf 103915996881045) (lf 9372062977818008420398) (lf 103915996881045) (lf 103915996881045)) (node (lf 120410953392339) (lf 7305649320498383061004) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056435) (lf 8781695098869074690074) (lf 2056435) (lf 2056435))) (node (node (lf 14564139161) (lf 1144027568137027662) (lf 14564139161) (lf 14564139161)) (node (lf 8389107757) (lf 9372062995410194464846) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 9002677718788222386190) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 891803990382428198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1319065) (lf 7600833263271384809500) (lf 1319065) (lf 1319065)) (node (lf 117111747322053) (lf 909815645347594260) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376087639) (lf 134149948997646) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 1098989367538040874) (lf 3383707) (lf 3383707))) (node (node (lf 846773498580074636) (lf 9150566932148176764958) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249052440094493458444) (lf 1157552660871446598) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136904835899593) (lf 111060607123476) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440961) (lf 9224416980828165046342) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 581671) (lf 3244363) (lf 9003083075740035301450) (lf 581671)) (node (lf 8781505959783715618958) (lf 9371900844932887904296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929432590) (lf 17248698450) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 7453223280784909303834) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389081661512728588) (lf 3416479) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1515577) (lf 9298059835337991585850) (lf 1515577) (lf 1515577)) (node (lf 121510330785941) (lf 1125976880844193804) (lf 121510330785941) (lf 121510330785941)) (node (lf 134705544077493) (lf 909817289648717860) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 981886983952621706) (lf 7600833256674315042832) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8523341871) (lf 9372081028500401651824) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 9076536752677232869390) (lf 52232909840411) (lf 52232909840411)) (node (lf 14020102025499227619388) (lf 8781541983078813581350) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 100067236446375) (lf 8855274910680699322396) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729796874311) (lf 1107975676944629796) (lf 57729796874311) (lf 57729796874311)) (node (lf 778321) (lf 7231862348601457147924) (lf 778321) (lf 778321)) (node (lf 3162395) (lf 1126035154961088554) (lf 3162395) (lf 3162395)))) (node (node (node (lf 909811796654784651) (lf 3391835) (lf 137454523727976) (lf 909811796654784651)) (node (lf 16174686381) (lf 9371873825534146887724) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 6051171644292049518604) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485263) (lf 882790193923702810) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 954870333587488792) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416524441) (lf 9372062984415078187066) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 7748542315054057996300) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 7453376408669798318116) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 6936696433977169445004) (lf 6862891440528599253016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 466993) (lf 17248124940) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 7453367389375915655182) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889967) (lf 9076843010646034153510) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 128104984289447) (lf 9372080982320913285148) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012101) (lf 1071947979437228070) (lf 15638012101) (lf 15638012101)) (node (lf 1777873) (lf 882786895388819476) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 8560235113882099269700) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112711552868493) (lf 3211625) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593222676) (lf 9298077843139431333934) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432137) (lf 81373255860236) (lf 14027432137) (lf 14027432137)) (node (lf 132506789224625) (lf 7748524308352129875994) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429905055) (lf 900827140340645946) (lf 14429905055) (lf 14429905055)) (node (lf 138001528610971) (lf 9150666036628746534988) (lf 138001528610971) (lf 138001528610971)) (node (lf 14967038151) (lf 137448349712396) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445950812216) (lf 8781596025174830497828) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218076303) (lf 7600770212876601507868) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 10805690382) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 9002920913168100835342) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 909835981346619434) (lf 2105597) (lf 2105597))) (node (node (lf 26941055131685) (lf 8043618172535514284062) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768011) (lf 141303216980010) (lf 129207314768011) (lf 129207314768011)) (node (lf 15638241445) (lf 9076680871163843870740) (lf 15638241445) (lf 15638241445)) (node (lf 3260715) (lf 8781560015069509140550) (lf 3260715) (lf 3260715)))) (node (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 9371783757939645825076) (lf 1499191) (lf 1499191)) (node (lf 1089990970954113218) (lf 8781388846397831544844) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867061) (lf 137449289236506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 1135039060579942512) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 9150666041026793046100) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 693632410759413774) (lf 16711885015) (lf 16711885015)) (node (lf 13946297033705294348346) (lf 11140415526) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 160531650773029) (lf 6862972507520915324956) (lf 160531650773029) (lf 160531650773029)) (node (lf 954875284611965122) (lf 17248190484) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604055) (lf 9076897040647423164430) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 14093533226) (lf 3211535) (lf 3211535))) (node (node (lf 25841409253391) (lf 9372080983420424912926) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1098987171535028294) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 9224281845351552991252) (lf 132506789159081) (lf 132506789159081)) (node (lf 3547567) (lf 137452242026566) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 13490266265) (lf 3457357) (lf 9224480033421971603530) (lf 13490266265)) (node (lf 3288719377) (lf 9372062974519473537064) (lf 3288719377) (lf 3288719377)) (node (lf 131405666967695) (lf 1157559260223012968) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574827) (lf 9076536759274302636058) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 3825639449) (lf 8043708259921224646714) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 107761535320076) (lf 134704738771141) (lf 134704738771141)) (node (lf 9150688575524852891828) (lf 1071946878649974820) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 51129237069845) (lf 8043564121643404345360) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819325087) (lf 141302814277665) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 7748380186566983991310) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 111061815083046) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1384489) (lf 8043681221830785957916) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593321028) (lf 891803996489564198) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1056857) (lf 90169885884436) (lf 1056857) (lf 1056857)) (node (lf 3326235) (lf 108864805060676) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42334217707533) (lf 3440993) (lf 9224480053213180903534) (lf 42334217707533)) (node (lf 12550856885) (lf 9372062976718496792620) (lf 12550856885) (lf 12550856885)) (node (lf 7583965263) (lf 7453124193896525578252) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374734) (lf 1071941381091835930) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 99516339658901) (lf 878304192522305566) (lf 99516339658901) (lf 99516339658901)) (node (lf 33539064422427) (lf 9371873840927309676616) (lf 33539064422427) (lf 33539064422427)) (node (lf 12618104422856315822150) (lf 9002920912068589207564) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204310192311) (lf 8781541981979301953572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117414157133615890572) (lf 9371765728147973521432) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564849) (lf 725164211931660302) (lf 1564849) (lf 1564849)) (node (lf 8191345281055680184474) (lf 8781532962685419290638) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204310388927) (lf 137450094542886) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879653541) (lf 8043555122140730982430) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1107976778603741222) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 1044916484390076436) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 9224317900536851087428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 918828892453707914) (lf 3285391) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12685058213) (lf 9371873826633658515502) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 7231817308207136849932) (lf 14027399313) (lf 14027399313)) (node (lf 16577896691) (lf 9002902905366661087258) (lf 16577896691) (lf 16577896691))) (node (node (lf 117659959279768) (lf 1080973874818842696) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094124085) (lf 9372062994310682837068) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 6051198666989325418510) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 130852890460196) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191210140627843104910) (lf 8855148809891132719132) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1663171) (lf 1098966829294845966) (lf 1663171) (lf 1663171)) (node (lf 14832853197) (lf 115458251046926) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 1071965570347876394) (lf 3219847) (lf 3219847))) (node (node (lf 11068316686594672459788) (lf 9371783745845017919518) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634058124478159274122) (lf 13154656324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1099005867796758692) (lf 8560181044298291658772) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3506477) (lf 8560235114981610897478) (lf 3506477) (lf 3506477)))) (node (node (node (lf 96217938911371) (lf 3449251) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515703) (lf 8043618185729653817398) (lf 1515703) (lf 1515703)) (node (lf 64327672045651) (lf 747674506776330252) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675407239156768820) (lf 9224470999834437779482) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1270064576834289691) (lf 5829873768000938803216) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091061) (lf 9150666042126304673878) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 9002704740385986658318) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 7305793449980110340134) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125905692598437) (lf 8043564128240474112028) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 1157516374034399258) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 6125012668180596998164) (lf 8523603999) (lf 8523603999)) (node (lf 3490065) (lf 1126015363751493674) (lf 3490065) (lf 3490065))) (node (node (lf 91277957943850287122137102) (lf 9371756729744811786280) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 990906280989769868) (lf 1126008769299300422) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080992018976014504) (lf 9076743921558627172372) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260741) (lf 8560235117180634153034) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 13423149208) (lf 3195219) (lf 134154512400466) (lf 13423149208)) (node (lf 7583703081) (lf 9371729710346070769708) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 16510099574) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 7305658335394219212826) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11879456909) (lf 3473791) (lf 11879456909) (lf 11879456909)) (node (lf 8120639513) (lf 9371900854828492554298) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206549) (lf 7453376395475658784780) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511255) (lf 7305793448880598712356) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663781805736230924) (lf 8043618164838932889616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 137449759055994) (lf 17114325175) (lf 17114325175)) (node (lf 138003542139091) (lf 909805195020812302) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 9224281855247157641254) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10920724719606218145828) (lf 8043708243428550230044) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14027399367) (lf 945847192018108454) (lf 14027399367) (lf 14027399367)) (node (lf 1827033) (lf 9224110708565712601108) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 9224263857341322543172) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006484530167821) (lf 3539297) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16241836212) (lf 7600896323561772761134) (lf 16241836212) (lf 16241836212)) (node (lf 5436448785) (lf 9224011624975863758860) (lf 5436448785) (lf 5436448785)) (node (lf 1144045712696787118) (lf 7305793443383040573466) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 98966516727957) (lf 981891931754414110) (lf 98966516727957) (lf 98966516727957)) (node (lf 67624193450027) (lf 9298122893429356281928) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384967) (lf 115458116829196) (lf 14564384967) (lf 14564384967)) (node (lf 1144050661371592886) (lf 7748542328248197529636) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 52231030431771) (lf 9372080980121890029592) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548465) (lf 1157516373229092878) (lf 1548465) (lf 1548465)) (node (lf 9224371956382669815962) (lf 7453376396575170412558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099197104318) (lf 909834881834975274) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15637749925) (lf 8043591150937750011934) (lf 15637749925) (lf 15637749925)) (node (lf 1486246157188972619) (lf 141300398063658) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1990885) (lf 1107966880112787476) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 135253084520516) (lf 3326247) (lf 3326247)))) (node (node (node (lf 25840603766799) (lf 3457393) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443154597) (lf 9371927869829187059758) (lf 16443154597) (lf 16443154597)) (node (lf 1522266157846528083) (lf 9076491715581447454732) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846348531) (lf 9076707896060143026202) (lf 16846348531) (lf 16846348531))) (node (node (lf 1261056277933719577) (lf 954876383787122766) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 4094074925) (lf 9150548944137946316878) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 7453151216593801478158) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 9224443983734231646244) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 270361) (lf 6862945485923151052828) (lf 270361) (lf 270361)) (node (lf 1459212463857270853) (lf 882786895388745748) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353237) (lf 127552879132686) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 945866977925742634) (lf 3449251) (lf 3449251))) (node (node (lf 103365905588388) (lf 8043708244528061857822) (lf 103365905588388) (lf 103365905588388)) (node (lf 42336231399437) (lf 909835987185123398) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 9076689878363098628116) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 9076743949046417866822) (lf 3359031) (lf 3359031)))) (node (node (node (lf 783713206245908618) (lf 3187075) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564855) (lf 9371873831031705026614) (lf 1564855) (lf 1564855)) (node (lf 48933972254741) (lf 9076545758776975998988) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7305658340891777351716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120407060603019) (lf 8043483056850111528976) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341815) (lf 9372081014206750490710) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 738668407033200654) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134042) (lf 107763280150566) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 125355869667493) (lf 6863008536317934354460) (lf 125355869667493) (lf 125355869667493)) (node (lf 1468220762757857351) (lf 1157552657918656538) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070879) (lf 7748326146669990330388) (lf 14967070879) (lf 14967070879)) (node (lf 3277077) (lf 16375513130) (lf 3277077) (lf 3277077))) (node (node (lf 105015105872015) (lf 7822320299542938452008) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806795) (lf 1044946175029739594) (lf 61028331806795) (lf 61028331806795)) (node (lf 1925227) (lf 135249863294996) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 9224317903835385970762) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 1589386) (lf 3539273) (lf 134153975529546) (lf 1589386)) (node (lf 1071961176731410598) (lf 8855364989270316662824) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556239) (lf 1071967770646528074) (lf 61028197556239) (lf 61028197556239)) (node (lf 8255266859) (lf 6125057707475405668378) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187857) (lf 3342715) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9372062982216054931510) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530389) (lf 9395585036) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461525) (lf 9224119724561060380708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 981871590655615114) (lf 7600770206279531741200) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228309023) (lf 9372081016405773746266) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195859) (lf 90169483231246) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372076526007534436538) (lf 7748524314949199642662) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3691372583) (lf 7822257242551085383708) (lf 3691372583) (lf 3691372583)) (node (lf 117661570228418) (lf 11006910500) (lf 117661570228418) (lf 117661570228418)) (node (lf 14966972575) (lf 9224065672569438814228) (lf 14966972575) (lf 14966972575)) (node (lf 3473689) (lf 1126030756914511914) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403045515) (lf 3391829) (lf 9224471030620763357266) (lf 10403045515)) (node (lf 16174686383) (lf 9298077842039919706156) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 1157562559563251828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735759) (lf 9002758790178584969242) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 954870333050617872) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 9371927876426256826426) (lf 12416622761) (lf 12416622761)) (node (lf 9002984002601856041108) (lf 9002902897670079692812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684415537923153974) (lf 9002893903664964468772) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 121506572230797) (lf 9372062961325334003728) (lf 121506572230797) (lf 121506572230797)) (node (lf 516153) (lf 945844441829752844) (lf 516153) (lf 516153)) (node (lf 122610245066907) (lf 1098956382188945422) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711704186634616894) (lf 9076743931454231822374) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11342766245) (lf 9298140883638609985564) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 17248337958) (lf 14027399365) (lf 14027399365)) (node (lf 1810641) (lf 7748380189865518874644) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 9002920942854914785348) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112710479093899) (lf 3309923) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987297813) (lf 7600959373956556062766) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 7453151215494289850380) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161131920359472) (lf 9076680874462378754074) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12282224793) (lf 981891932828155950) (lf 12282224793) (lf 12282224793)) (node (lf 138001394393243) (lf 9372081006510169096264) (lf 138001394393243) (lf 138001394393243)) (node (lf 14430134471) (lf 127552744914956) (lf 14430134471) (lf 14430134471)) (node (lf 66528306077753) (lf 9076707901557701165092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613844549646) (lf 6862900449926877265948) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 909815644944941070) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 7748542316153569624078) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 1098986069003108394) (lf 1056889) (lf 1056889))) (node (node (lf 1342130966965354539) (lf 7600896314765679738910) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 129206375243915) (lf 141302814277674) (lf 129206375243915) (lf 129206375243915)) (node (lf 133056612303042) (lf 8560172037099036901396) (lf 133056612303042) (lf 133056612303042)) (node (lf 3162411) (lf 7748542346939895201862) (lf 3162411) (lf 3162411)))) (node (node (node (lf 43433863667727) (lf 3277173) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 9372080992216517935150) (lf 134702859460773) (lf 134702859460773)) (node (lf 981902380739748034) (lf 7453223273088327909388) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1990867) (lf 130852219371546) (lf 1990867) (lf 1990867))) (node (node (lf 1269787) (lf 981901280086278228) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 9372081009808703979598) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 9076464695083194810382) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 909818389160345638) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1319057) (lf 8043555121041219354652) (lf 1319057) (lf 1319057)) (node (lf 125907840344261) (lf 1157540562887917588) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087631) (lf 135249460641806) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 1107996566926999594) (lf 3244301) (lf 3244301))) (node (node (lf 1433647) (lf 9298140884738121613342) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493409292) (lf 13288874054) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 128108474212521) (lf 8781559987581718446100) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473729) (lf 130855172161606) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 11342651537) (lf 3260747) (lf 9224444004624952574026) (lf 11342651537)) (node (lf 1071961176664227982) (lf 9371927866530652176424) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858300615) (lf 1098993766457311314) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250187) (lf 7748371185964799000602) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907429036952849072140) (lf 3441021) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655833) (lf 9371846811632964010042) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 7305793435686459179020) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 945846087204552740) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1286173) (lf 9371720687753653223440) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 9372081032898448162936) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 9224110705267177717774) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 9076689888258703278118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11678318759) (lf 9150422815860589019164) (lf 11678318759) (lf 11678318759)) (node (lf 57729796874309) (lf 91270269976614) (lf 57729796874309) (lf 57729796874309)) (node (lf 761945) (lf 7305649324896429572116) (lf 761945) (lf 761945)) (node (lf 3244315) (lf 7453376426261984362564) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1155085) (lf 3318163) (lf 9224444021117626990696) (lf 1155085)) (node (lf 11879653521) (lf 9298140892434703007788) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 639588115719241740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485231) (lf 891797393312661530) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1243039678521868309) (lf 878288799225069596) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 16711622825) (lf 9371864833728054919240) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254355) (lf 8560199054298754662412) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672183) (lf 7748524313849688014884) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8117288054694580748428) (lf 8043483061248158040088) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788214909369626001440) (lf 1157559254048997388) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 7748515294555805351950) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578889919) (lf 130853024677926) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12416524455) (lf 6862945487022662680606) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1157555957258895398) (lf 15638077641) (lf 15638077641)) (node (lf 2105561) (lf 891794094777778196) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 115461874925636) (lf 3260709) (lf 3260709)))) (node (node (node (lf 774704907479523466) (lf 3309929) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416622757) (lf 8043708253324154880046) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 9002677717688710758412) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731607728) (lf 8560181047596826542106) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12215107736) (lf 954870335869190202) (lf 12215107736) (lf 12215107736)) (node (lf 16845856923) (lf 9298239989218691383372) (lf 16845856923) (lf 16845856923)) (node (lf 16577716439) (lf 9076870017950147264524) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955258445145505848) (lf 9076743930354720194596) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12819095695) (lf 7822131141761518780444) (lf 12819095695) (lf 12819095695)) (node (lf 9445588753034933305504) (lf 17248141326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 9076707889463073259534) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 945864778902454314) (lf 2105593) (lf 2105593))) (node (node (lf 26941055131661) (lf 8855274911780210950174) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456770) (lf 141303619682346) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443547845) (lf 9224254823753788719124) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 9002920943954426413126) (lf 3309867) (lf 3309867)))) (node (node (node (lf 113809185431691) (lf 3277175) (lf 113809185431691) (lf 113809185431691)) (node (lf 1396149973103861798) (lf 9371864822732938641460) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1744981) (lf 9002749775282748817420) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 9003083049351756234778) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 1144046259834699888) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 9372026969911710318676) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 7231817309306648477710) (lf 14564384921) (lf 14564384921)) (node (lf 13946306040904549089338) (lf 1071947978161602598) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 160532187643941) (lf 7527055294175667142684) (lf 160532187643941) (lf 160532187643941)) (node (lf 1026932878649893058) (lf 1157559254585868308) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6376054815) (lf 9224470993237368012814) (lf 6376054815) (lf 6376054815)) (node (lf 3408145) (lf 1071972167417741354) (lf 3408145) (lf 3408145))) (node (node (lf 61026049810471) (lf 9371720700947792756776) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989769924) (lf 1107994370789785670) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136904835670185) (lf 8560235087493820203028) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178821) (lf 9003083073541012045894) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 11275534480) (lf 3490125) (lf 127557442535506) (lf 11275534480)) (node (lf 3288702993) (lf 9372080988917983051816) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 1157560359734657128) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574799) (lf 9224110711864247484442) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 8855364999165921312826) (lf 8120639541) (lf 8120639541)) (node (lf 119311307415701) (lf 8781532961585907662860) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 1098968476816850980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 33537051025421) (lf 9297942718657935556624) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 2105377) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 91268994875406) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606779068) (lf 8781559997477323096102) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727112241189) (lf 8043699236229295472668) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614661) (lf 891803994342080550) (lf 114912455614661) (lf 114912455614661)) (node (lf 729121) (lf 8781388850795878055956) (lf 729121) (lf 729121)) (node (lf 3375389) (lf 8781541999571487998020) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 9224480056511715786868) (lf 42334217805837)) (node (lf 16308986039) (lf 9372080991117006307372) (lf 16308986039) (lf 16308986039)) (node (lf 5436465169) (lf 7748272099076415275020) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788374702) (lf 1098962979258712090) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525703317) (lf 900827138461597726) (lf 117108525703317) (lf 117108525703317)) (node (lf 67624059232299) (lf 8855392028460266979400) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311441748167) (lf 9076707888363561631756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371822294) (lf 9002902910864219226148) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1302559) (lf 8043618169236979400728) (lf 1302559) (lf 1302559)) (node (lf 1564833) (lf 1157509776159227918) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029675162) (lf 9002893891570336563214) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099734106334) (lf 9076870032243798425638) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 128104984289445) (lf 6862972508620426952734) (lf 128104984289445) (lf 128104984289445)) (node (lf 50033081294923) (lf 1107976776456257574) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 9932455956) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 127556503011396) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828892453732493) (lf 3309935) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058197) (lf 9150539919346505515054) (lf 12685058197) (lf 12685058197)) (node (lf 16174948497) (lf 7305604284502109274124) (lf 16174948497) (lf 16174948497)) (node (lf 16846332147) (lf 9076689881661633511450) (lf 16846332147) (lf 16846332147))) (node (node (lf 14362787998) (lf 1144024269602144328) (lf 14362787998) (lf 14362787998)) (node (lf 4094124077) (lf 9372081008709192351820) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 666610812995141646) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 134151425392676) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1318945) (lf 9150296715071022415900) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1157559254183215118) (lf 1728707) (lf 1728707)) (node (lf 16980353243) (lf 8781596013080202592270) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 1098987168514752554) (lf 3252619) (lf 3252619))) (node (node (lf 97318390243469) (lf 8043681222930297585694) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 17248583748) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 108861583835156) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 115462009143366) (lf 3359023) (lf 3359023)))) (node (node (node (lf 113810124955787) (lf 3473785) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577405111) (lf 9371783759039157452854) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158341) (lf 7231871351402665394188) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675405039931916340) (lf 9224480007033692536858) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 87421711769739) (lf 6420169578360718196752) (lf 87421711769739) (lf 87421711769739)) (node (lf 12684992669) (lf 9298239994716249522262) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 9076491716680959082510) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 7453367402570055188518) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 125906229469349) (lf 9371729701549977747484) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302198343) (lf 1157533966220705818) (lf 5302198343) (lf 5302198343)) (node (lf 14967070935) (lf 693635709294297108) (lf 14967070935) (lf 14967070935)) (node (lf 3522833) (lf 15570108458) (lf 3522833) (lf 3522833))) (node (node (lf 97318524477583) (lf 9371765736944066543656) (lf 97318524477583) (lf 97318524477583)) (node (lf 990904631520952460) (lf 1126008767151816774) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117020815994978472) (lf 9224317874148572020756) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293509) (lf 115462277578826) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 109962438312080) (lf 3227987) (lf 135254024044626) (lf 109962438312080)) (node (lf 7583703057) (lf 9371765739143089799212) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 17248993398) (lf 122609439662223) (lf 122609439662223)) (node (lf 13503584177088541573166) (lf 7453232287984164061210) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14026940557) (lf 3506559) (lf 14026940557) (lf 14026940557)) (node (lf 12416639157) (lf 8043744288718243676218) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 7748524300655548481548) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827109511223) (lf 7453367401470543560740) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86322065875085) (lf 7600977371862391160848) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819226783) (lf 1157503178955145228) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439131) (lf 945833992576647182) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243728991) (lf 8560235097389424853030) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10920940896786848227366) (lf 8043735265026314502172) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107668906183) (lf 1157552658723962918) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827025) (lf 747678904822841364) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 7748542345840383574084) (lf 3359007) (lf 3359007)))) (node (node (node (lf 86321394720907) (lf 3162467) (lf 86321394720907) (lf 86321394720907)) (node (lf 16241868980) (lf 8043618181331607306286) (lf 16241868980) (lf 16241868980)) (node (lf 7583965257) (lf 6124985642184786214924) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 7453367395972985421850) (lf 1974385) (lf 1974385))) (node (node (lf 116558702772373) (lf 954870334661230632) (lf 116558702772373) (lf 116558702772373)) (node (lf 67624193450011) (lf 9371909869724328706120) (lf 67624193450011) (lf 67624193450011)) (node (lf 122609976631495) (lf 8781596011980690964492) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050111280234678) (lf 8560199067492894195748) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10551816850933027127310) (lf 6198817663272125448220) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548449) (lf 88520215838734) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 7748524301755060109326) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 945863679390810154) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15637815465) (lf 6863008537417445982238) (lf 15637815465) (lf 15637815465)) (node (lf 120410416455883) (lf 108862456250410) (lf 120410416455883) (lf 120410416455883)) (node (lf 1876163) (lf 1125981278890704916) (lf 1876163) (lf 1876163)) (node (lf 3424553) (lf 137452107808836) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154581) (lf 9150666020136072118318) (lf 16443154581) (lf 16443154581)) (node (lf 185823237144659) (lf 9224065668171392303116) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880275) (lf 115459056353306) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028833030774804) (lf 963883583041880142) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094074909) (lf 9150666037728258162766) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 7748299121773691174926) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 9076897052742051069988) (lf 2056315) (lf 2056315))) (node (node (lf 270353) (lf 8043537106642709839900) (lf 270353) (lf 270353)) (node (lf 178125984563269) (lf 882786899482673172) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832803997) (lf 9076842997451894620174) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1044946171204288554) (lf 3482023) (lf 3482023))) (node (node (lf 96768634421388) (lf 8043735266125826129950) (lf 96768634421388) (lf 96768634421388)) (node (lf 51132458688525) (lf 909835985037639750) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500509225) (lf 9224263830953043476500) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 9224317901636362715206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 927828394321764490) (lf 3219847) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16577454263) (lf 9371900852629469298742) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 891789696731267084) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 7453232293481722200100) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008776331) (lf 9371648630159615164432) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228341807) (lf 9298239996915272777818) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978131) (lf 7231862345302922264590) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372081034555501134010) (lf 8781532975879558823974) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 125356406538405) (lf 9371765730346996776988) (lf 125356406538405) (lf 125356406538405)) (node (lf 118211393167559) (lf 10805788698) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967038159) (lf 84672327663636) (lf 14967038159) (lf 14967038159)) (node (lf 3326229) (lf 16509747242) (lf 3326229) (lf 3326229))) (node (node (lf 131404458746023) (lf 9371846801737359360040) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139599) (lf 1157552661139882058) (lf 44535523139599) (lf 44535523139599)) (node (lf 8255299691) (lf 9003083046053221351444) (lf 8255299691) (lf 8255299691)) (node (lf 3375433) (lf 127556905664586) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 319503) (lf 3162443) (lf 135253487173706) (lf 319503)) (node (lf 1071953480082833550) (lf 9150512894450206359592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 52232104501263) (lf 1157560357721391178) (lf 52232104501263) (lf 52232104501263)) (node (lf 7181262891) (lf 7231862351899992031258) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175854093) (lf 3375485) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454263) (lf 9372080996614564446262) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 1098955282677317644) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461493) (lf 882795691481841700) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981886983952629915) (lf 8043492064049366286352) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341879) (lf 9298276037806919712880) (lf 8523341879) (lf 8523341879)) (node (lf 52232909905947) (lf 8781388847497343172622) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 8560181054193896308774) (lf 2072701) (lf 2072701))) (node (node (lf 1324087980348211239) (lf 7896044218846057807900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 17248321572) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 6125057704176870785044) (lf 17114587295) (lf 17114587295)) (node (lf 3490073) (lf 1108019656671526954) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624270987) (lf 3424597) (lf 130857453863016) (lf 13624270987)) (node (lf 11879686313) (lf 9371864818334892130348) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 1126035157578367094) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203907735727) (lf 9076545766473557393434) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46731190542357) (lf 981891930814890000) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 9298239979323086733370) (lf 12416622745) (lf 12416622745)) (node (lf 9003002017000365523092) (lf 9076689873965052117004) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684412239320891446) (lf 9076680879959936892964) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 103914386137229) (lf 9372080975723843518480) (lf 103914386137229) (lf 103914386137229)) (node (lf 516145) (lf 1157552656979132428) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 1107963581577904142) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186097745982) (lf 9224317884044176670758) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 128104447402149) (lf 9371927859933582409756) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 1071947978161569825) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 91269397528596) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 9076707919149887209540) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552835723) (lf 3342691) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950966136868) (lf 8855337970971087274030) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948559) (lf 7748299120674179547148) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074417) (lf 9224254827052323602458) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14429708441) (lf 927848737836482614) (lf 14429708441) (lf 14429708441)) (node (lf 12819325083) (lf 9371900864724097204300) (lf 12819325083) (lf 12819325083)) (node (lf 16577650899) (lf 130851279847436) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445950943320) (lf 9224281854147646013476) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10671579279) (lf 7379409283991684235292) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 945844441963970574) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 111060204470286) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 1107993268392067114) (lf 1056881) (lf 1056881))) (node (node (lf 1342130966965370923) (lf 7822257243650597011486) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 129207314800843) (lf 1318954) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443580645) (lf 107762072190996) (lf 16443580645) (lf 16443580645)) (node (lf 3195179) (lf 8560199086184591867974) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9961593105864873607183) (lf 3309941) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 134702322458773) (lf 9371765743541136310324) (lf 134702322458773) (lf 134702322458773)) (node (lf 1089988771796639938) (lf 7748371178268217606156) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 2007157) (lf 134150754304026) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 1080980471888609364) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 9298140914424935563348) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 9224038647673139658766) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 945847186716180518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1351717) (lf 9297933718055750565916) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1157552657516003348) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604059) (lf 137448483930126) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 1126010965704917034) (lf 3293453) (lf 3293453))) (node (node (lf 26941189349415) (lf 9371927861033094037534) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 17248600134) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 9002920916466635718676) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 134153707094086) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13490135185) (lf 3293515) (lf 9076897073632771997770) (lf 13490135185)) (node (lf 3288719405) (lf 9150666016837537234984) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 17248878696) (lf 131405666967755) (lf 131405666967755)) (node (lf 137454927306954) (lf 90170288537626) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 10035389090458612408334) (lf 3473789) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639543) (lf 8043699252721969889338) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 7453367388276404027404) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513076) (lf 1044925280483098660) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944730714125) (lf 7527055287578597376016) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 88520216551438) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 7231871352502177021966) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227422780) (lf 7748542329347709157414) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12215189671) (lf 9297996768450533867548) (lf 12215189671) (lf 12215189671)) (node (lf 57730333745221) (lf 141298384584742) (lf 57730333745221) (lf 57730333745221)) (node (lf 761937) (lf 7453223277486374420500) (lf 761937) (lf 761937)) (node (lf 3277083) (lf 7748524331441874059332) (lf 3277083) (lf 3277083)))) (node (node (node (lf 24740957921293) (lf 3375457) (lf 137454926381166) (lf 24740957921293)) (node (lf 16174686377) (lf 9371927868729675431980) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 7231763265011608305676) (lf 1712209) (lf 1712209)) (node (lf 131407411798191) (lf 1044919782924959770) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1243039680132481045) (lf 878304192388087836) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622809) (lf 8855365006862502707272) (lf 16711622809) (lf 16711622809)) (node (lf 65427317907539) (lf 111060070252556) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775308983) (lf 8560181053094384680996) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117414157133615939732) (lf 6862900447727854010392) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564861) (lf 1125988426924900364) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 8560172033800502018062) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578824415) (lf 134151559610406) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 128105521160359) (lf 8043537107742221467678) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638143177) (lf 1157559255793827878) (lf 15638143177) (lf 15638143177)) (node (lf 1777825) (lf 909808493555695636) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 8781596042767016542276) (lf 3309861) (lf 3309861)))) (node (node (node (lf 918820095555379338) (lf 3211631) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416622741) (lf 9150512897748741242926) (lf 12416622741) (lf 12416622741)) (node (lf 14027432081) (lf 9224038646573628030988) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 108861986488346) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14362591384) (lf 981891933633462330) (lf 14362591384) (lf 14362591384)) (node (lf 1126004373065261210) (lf 9372026965513663807564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577650887) (lf 9224470992137856385036) (lf 16577650887) (lf 16577650887)) (node (lf 113643749955257345633878072) (lf 9224317882944665042980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14966579343) (lf 7895918118056491204636) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 1071945231530573838) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 9224281842053018107918) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 1044943972181000234) (lf 2105585) (lf 2105585))) (node (node (lf 24741897609229) (lf 9150422816960100646942) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 1157540566109143108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443547813) (lf 7453376399873705295892) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 9076707920249398837318) (lf 3326251) (lf 3326251)))) (node (node (node (lf 113810124972175) (lf 3408249) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570728486) (lf 9372026952319524274228) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327403610195) (lf 9076536751577721241612) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727329169461) (lf 9076870025646728658970) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270046982769180699) (lf 1135043458626453624) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058221) (lf 9372062998708729348180) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 7305604285601620901902) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140459) (lf 1107976775717437478) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 160532187676709) (lf 7600842270470639566876) (lf 160532187676709) (lf 160532187676709)) (node (lf 1026937276696404162) (lf 1157560354097512468) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8523604047) (lf 9224480000436622770190) (lf 8523604047) (lf 8523604047)) (node (lf 3440913) (lf 1098993765584617514) (lf 3440913) (lf 3440913))) (node (node (lf 61026049810447) (lf 8855220874082240544808) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 1157560357452955718) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621449416) (lf 115458653700116) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3195205) (lf 9224444002425929318470) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 13423018128) (lf 3539279) (lf 9003056058540317540434) (lf 13423018128)) (node (lf 7583703085) (lf 7527055302971760164908) (lf 7583703085) (lf 7583703085)) (node (lf 131405532717255) (lf 17248927854) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574767) (lf 747682203357724698) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456911) (lf 3383707) (lf 11879456911) (lf 11879456911)) (node (lf 3825541145) (lf 9371873833230728282170) (lf 3825541145) (lf 3825541145)) (node (lf 134705007206597) (lf 9002893890470824935436) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040562678857908) (lf 1107975676205809700) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85837127663781805736280084) (lf 9371729694952907980816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 141303619682337) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 882783596853936142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 9002920926362240368678) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 57727649128485) (lf 9150503880653881835548) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 909818394999078950) (lf 128106595147973) (lf 128106595147973)) (node (lf 106390194915959185433296928) (lf 9002749779680795328532) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391773) (lf 9002902928456405270596) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1206988891270283277) (lf 3490145) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12483739828) (lf 7600869301964008489006) (lf 12483739828) (lf 12483739828)) (node (lf 5436448841) (lf 8559928838321111941132) (lf 5436448841) (lf 5436448841)) (node (lf 1080995317913600174) (lf 1107970178647670810) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 117110136316053) (lf 927848736225869854) (lf 117110136316053) (lf 117110136316053)) (node (lf 67624059232283) (lf 9150539933640156676168) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384979) (lf 9224281840953506480140) (lf 14564384979) (lf 14564384979)) (node (lf 1144050661371822262) (lf 9076689887159191650340) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 34636696870927) (lf 9371864807339775852568) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105535) (lf 738678859104550926) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029609626) (lf 9076680867865308987406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099734106302) (lf 9224443984833743274022) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416524453) (lf 8043564129339985739806) (lf 12416524453) (lf 12416524453)) (node (lf 1486246156383649867) (lf 1157560355305472038) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 2900074) (lf 1071938082556952596) (lf 2900074) (lf 2900074)) (node (lf 3227943) (lf 130855037943876) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 16443220149) (lf 9371900848231422787630) (lf 16443220149) (lf 16443220149)) (node (lf 1728595) (lf 7748326142271943819276) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 9224263834251578359834) (lf 16443662547) (lf 16443662547))) (node (node (lf 1253401) (lf 927853686511222860) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9150539936938691559502) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 7231790287708884205582) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 137449960325156) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270367) (lf 9297870667660967264284) (lf 270367) (lf 270367)) (node (lf 1613893) (lf 1107974028549603342) (lf 1613893) (lf 1613893)) (node (lf 14832853149) (lf 9076743918260092289038) (lf 14832853149) (lf 14832853149)) (node (lf 3350935) (lf 1107994367903711274) (lf 3350935) (lf 3350935))) (node (node (lf 103915460010125) (lf 7600977379558972555294) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 1157560357318737988) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 8781541973183208931348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 8781596043866528170054) (lf 3391797) (lf 3391797)))) (node (node (node (lf 113811198697611) (lf 3506553) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416639143) (lf 9371846809433940754486) (lf 12416639143) (lf 12416639143)) (node (lf 46734814781461) (lf 7305658327697637818380) (lf 46734814781461) (lf 46734814781461)) (node (lf 1675407238955171892) (lf 747687700915863588) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 102815008792731) (lf 6862891436130552741904) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 9372026971011221946454) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 9224065669270903930894) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 7748515307749944885286) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 125906229502117) (lf 6862999529118679597084) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839069255) (lf 1157536165243994138) (lf 5839069255) (lf 5839069255)) (node (lf 14967070927) (lf 7231817312605183361044) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 1126027458379579434) (lf 3178773) (lf 3178773))) (node (node (lf 131403519221927) (lf 8043618178033072422952) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989720716) (lf 945866983227408458) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117024664621220008) (lf 130851816718356) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3342661) (lf 8781596046065551425610) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 9597722763) (lf 3277139) (lf 137453047332946) (lf 9597722763)) (node (lf 11879702701) (lf 8043618180232095678508) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 16778535034) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503521126143666798638) (lf 7748380193164053757978) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14027202705) (lf 3539327) (lf 14027202705) (lf 14027202705)) (node (lf 12416639145) (lf 8855419042361449857082) (lf 12416639145) (lf 12416639145)) (node (lf 9003002018649834406084) (lf 8560181039900245147660) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528440148023) (lf 7748515306650433257508) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 103914386186389) (lf 9371864802941729341456) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325167) (lf 747686058225090572) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139083) (lf 1044913185855193102) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243663455) (lf 115459861659686) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10920940896786848227364) (lf 9150539909450900865052) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14564270279) (lf 11140382753) (lf 14564270279) (lf 14564270279)) (node (lf 2105567) (lf 7231871355800711905300) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 8560199085085080240196) (lf 3408159) (lf 3408159)))) (node (node (node (lf 95117487743115) (lf 3195235) (lf 95117487743115) (lf 95117487743115)) (node (lf 16241868982) (lf 8855274920576303972398) (lf 16241868982) (lf 16241868982)) (node (lf 5436416017) (lf 666609713483513868) (lf 5436416017) (lf 5436416017)) (node (lf 13577380161132323209264) (lf 7748515301152875118618) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 954862087519273109) (lf 954870334929666092) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 67623924883483) (lf 9372026963314640552008) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804653068499) (lf 9002956940865608237068) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 111061680865316) (lf 2039929) (lf 2039929))) (node (node (lf 10551960966121102983182) (lf 6346391615862070296604) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105533) (lf 141296773971982) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 108861181181966) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 1044942872669356074) (lf 2105473) (lf 2105473))) (node (node (lf 8560118009301034123428) (lf 8043600158137004769310) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 129206509478091) (lf 141300532297770) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990891) (lf 7305793440084505690132) (lf 1990891) (lf 1990891)) (node (lf 3457321) (lf 9224444001326417690692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863553039) (lf 3506545) (lf 43433863553039) (lf 43433863553039)) (node (lf 101716973625493) (lf 9298239972726016966702) (lf 101716973625493) (lf 101716973625493)) (node (lf 185823505580115) (lf 6125057699778824273932) (lf 185823505580115) (lf 185823505580115)) (node (lf 2023667) (lf 9002956948562189631514) (lf 2023667) (lf 2023667))) (node (node (lf 1253525) (lf 981897981551394894) (lf 1253525) (lf 1253525)) (node (lf 8389107765) (lf 9298239990318203011150) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 81373390077966) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979499) (lf 9224480012531250675748) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319071) (lf 6862963500321660567580) (lf 1319071) (lf 1319071)) (node (lf 178126521434181) (lf 1157532866306408468) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353229) (lf 9224416950041839468558) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 13556596778) (lf 3514795) (lf 3514795))) (node (node (lf 103365905588364) (lf 8043744273325080887326) (lf 103365905588364) (lf 103365905588364)) (node (lf 44535388872717) (lf 1157536168196784198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361844068098120) (lf 7748542319452104507412) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3375425) (lf 127556637229126) (lf 3375425) (lf 3375425)))) (node (node (node (lf 927837190414786698) (lf 3244411) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1499303) (lf 9371927874227233570870) (lf 1499303) (lf 1499303)) (node (lf 102762974726248130400632852) (lf 909804095509184524) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 7748380198661611896868) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820747) (lf 6346391609265000529936) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228341791) (lf 9372026973210245202010) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278171) (lf 7305649321597894688782) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501002938) (lf 9002893904764476096550) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 125356406571173) (lf 7379535384781250838556) (lf 125356406571173) (lf 125356406571173)) (node (lf 963883583378350274) (lf 17248239642) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 17114587351) (lf 8781343814799604269076) (lf 17114587351) (lf 17114587351)) (node (lf 3375385) (lf 16778215466) (lf 3375385) (lf 3375385))) (node (node (lf 131403384938639) (lf 8855355982071061905448) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534087) (lf 13557309514) (lf 52232104534087) (lf 52232104534087)) (node (lf 7449960523) (lf 9076870022348193775636) (lf 7449960523) (lf 7449960523)) (node (lf 3424585) (lf 8781695125257353756746) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 581647) (lf 3195211) (lf 137452510462026) (lf 581647)) (node (lf 1071961176731410574) (lf 9150539916047970631720) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 61028197523471) (lf 1157552661676752978) (lf 61028197523471) (lf 61028197523471)) (node (lf 16846282987) (lf 7305649328194964455450) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898509) (lf 3391869) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 8043681238323460374586) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206611) (lf 1107962482066276364) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664330421) (lf 891802890870800420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983818403978) (lf 6420241635954756255760) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228243487) (lf 9372063014101892137072) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195851) (lf 9002749776382260445198) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727732084797) (lf 108862791794726) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100617059377319) (lf 8043618171436002656284) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 1157559255659610148) (lf 57729259987013) (lf 57729259987013)) (node (lf 778329) (lf 738671705568083988) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 1126034055449444394) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624369291) (lf 3359063) (lf 134155988795496) (lf 13624369291)) (node (lf 11879686289) (lf 8855364991469339918380) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 1157562559697469558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 9224119719063502241818) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 46732801155093) (lf 927848735823216664) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622837) (lf 9372026955618059157562) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834291348) (lf 9224263826554996965388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684415537855774774) (lf 9224254832549881741348) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 121506572181645) (lf 5829873772398985314328) (lf 121506572181645) (lf 121506572181645)) (node (lf 1056831) (lf 10805673996) (lf 1056831) (lf 1056831)) (node (lf 138003407855819) (lf 1125977980355821582) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711701987074490430) (lf 127554489745446) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879653543) (lf 9372026939125384740892) (lf 11879653543) (lf 11879653543)) (node (lf 14564270277) (lf 1071947981584711718) (lf 14564270277) (lf 14564270277)) (node (lf 1810593) (lf 9002758786880050085908) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 9224281871739832057924) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112710479126669) (lf 3178857) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136852) (lf 9371846805035894243374) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 8559955859918876213260) (lf 14027448465) (lf 14027448465)) (node (lf 132507191877809) (lf 7453376403172240179226) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429905049) (lf 1144021519950659638) (lf 14429905049) (lf 14429905049)) (node (lf 16845889723) (lf 9371927886321861476428) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068487) (lf 134149814779916) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950943288) (lf 115459727441956) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12819095707) (lf 7526983236581629083676) (lf 12819095707) (lf 12819095707)) (node (lf 2105521) (lf 1157552657113350158) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 8781559984283183562766) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 1126007667169984554) (lf 2105599) (lf 2105599))) (node (node (lf 1417261) (lf 7896044219945569435678) (lf 1417261) (lf 1417261)) (node (lf 120410416439435) (lf 2105386) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638241477) (lf 9002893894868871446548) (lf 15638241477) (lf 15638241477)) (node (lf 3244331) (lf 111063962566726) (lf 3244331) (lf 3244331)))) (node (node (node (lf 87420906365067) (lf 3211639) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 8043618184630142189620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089990970819895490) (lf 90169349013516) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 68727597867093) (lf 135250265948186) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 1117009268907638868) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 9371927890719907987540) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 6051225688587089690638) (lf 14564384969) (lf 14564384969)) (node (lf 13946306041455445885018) (lf 1044926379994726438) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 29140078370853) (lf 9371720694350722990108) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 10805739540) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087583) (lf 9224443971639603740686) (lf 6376087583) (lf 6376087583)) (node (lf 3326221) (lf 1044950569250865194) (lf 3326221) (lf 3326221))) (node (node (lf 34637770743847) (lf 9372026940224896368670) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 1071965573770756166) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 9076707892761608142868) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522881) (lf 135253218738246) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13490266257) (lf 3342667) (lf 9224471026222716846154) (lf 13490266257)) (node (lf 3288719401) (lf 9372026945722454507560) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 1157555961688080488) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 8781388854094412939290) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090458612408332) (lf 3506557) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 3825639465) (lf 9371864826031473524794) (lf 3825639465) (lf 3825639465)) (node (lf 134704470319253) (lf 7748515293456293724172) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298276040563618382004) (lf 11006197796) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 33537051025429) (lf 7600842263873569800208) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325103) (lf 88520619204628) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 7453232281387094294542) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025498824769596) (lf 8560199068592405823526) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 12215238823) (lf 9371783744745506291740) (lf 12215238823) (lf 12215238823)) (node (lf 12101532535098593321030) (lf 891803990382395425) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 729169) (lf 7748371182666264117268) (lf 729169) (lf 729169)) (node (lf 3293467) (lf 8560181070686570725444) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42333143965709) (lf 3408225) (lf 135256305746036) (lf 42333143965709)) (node (lf 16174686353) (lf 9372026947921477763116) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 7305550241306580729868) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 10335109146) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1243039680132513813) (lf 981891931620196380) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1531963) (lf 9150512912042392404040) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 8781559983183671934988) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310421719) (lf 108862657576996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 8043492068447412797464) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564857) (lf 725160913396727822) (lf 1564857) (lf 1564857)) (node (lf 9224371956933029675210) (lf 107761669537806) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578824383) (lf 135251071254566) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15637749927) (lf 6862963501421172195358) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 1107976775717404705) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105553) (lf 945837291111530516) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 9002956971651933814852) (lf 3326245) (lf 3326245)))) (node (node (node (lf 918828891648401546) (lf 3244399) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443187381) (lf 9298086850338686091310) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 6051225687487578062860) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011328954544) (lf 8781541976481743814682) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14362787992) (lf 927851487487967304) (lf 14362787992) (lf 14362787992)) (node (lf 1548349) (lf 9298276018015710412876) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571270) (lf 5682263785514463297550) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554793) (lf 127554355527716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14966841503) (lf 8043492070646436053020) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 1157555955648282638) (lf 1630403) (lf 1630403)) (node (lf 14832853205) (lf 8560235084195285319694) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 13288128554) (lf 3187075) (lf 3187075))) (node (node (lf 90671650296583557193433100) (lf 9297996769550045495326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8634058123378647646346) (lf 1157552660737228868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15369543845) (lf 7748524305053594992660) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 9224281872839343685702) (lf 3391789) (lf 3391789)))) (node (node (node (lf 113811198713999) (lf 3424633) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 9372080995515052818484) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369429) (lf 9224110704167666089996) (lf 48933972369429) (lf 48933972369429)) (node (lf 1675407239156768852) (lf 9076897047244492931098) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1270064576834273307) (lf 1144052856904466556) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12685058205) (lf 9372081013107238862932) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 84671925010446) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163835) (lf 1125991174495354918) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 99517413531813) (lf 7822203199355556839452) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026937276964839618) (lf 747686059164614682) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6375989279) (lf 6051225691885624573972) (lf 6375989279) (lf 6375989279)) (node (lf 3457297) (lf 1108000964973576234) (lf 3457297) (lf 3457297))) (node (node (lf 61026049777679) (lf 9150368779262130241576) (lf 61026049777679) (lf 61026049777679)) (node (lf 936861435992506508) (lf 1126008766681628705) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1117024664621449384) (lf 8781596016378737475604) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227973) (lf 9224471024023693590598) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13423149200) (lf 3162451) (lf 9224416987425234813010) (lf 13423149200)) (node (lf 3288670225) (lf 9297942734051098345516) (lf 3288670225) (lf 3288670225)) (node (lf 113813078204559) (lf 17248977012) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 7231871359099246788634) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14026940559) (lf 3408255) (lf 14026940559) (lf 14026940559)) (node (lf 8120639529) (lf 8043735281518988918842) (lf 8120639529) (lf 8120639529)) (node (lf 121510330671253) (lf 9224254819355742208012) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1125990074983727140) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280076) (lf 9371765723749927010320) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 141303753916449) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439179) (lf 891790796242894862) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 9076707902657212792870) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999397) (lf 9371864809538799108124) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512069) (lf 1157536166049300518) (lf 13490512069) (lf 13490512069)) (node (lf 1827037) (lf 9076536755975767752724) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 9076689904751377694788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1207006483456327693) (lf 3514795) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 133053390700724) (lf 9371765740242601426990) (lf 133053390700724) (lf 133053390700724)) (node (lf 7583965261) (lf 78074720927756) (lf 7583965261) (lf 7583965261)) (node (lf 1144046262788145326) (lf 1125984577425588250) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117110136348821) (lf 954870333990141982) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638576050203) (lf 8043744296414825070664) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415303) (lf 8560235083095773691916) (lf 135804250415303) (lf 135804250415303)) (node (lf 1117028513516011702) (lf 9224263839749136498724) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52228882915343) (lf 9372026936926361485336) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548473) (lf 747686058359308302) (lf 1548473) (lf 1548473)) (node (lf 9224362949183415074970) (lf 9224254820455253835790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881521099733975230) (lf 891820483057057834) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128105521160357) (lf 6862999530218191224862) (lf 128105521160357) (lf 128105521160357)) (node (lf 1486246157188956235) (lf 1125991177113255974) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925349) (lf 1098959680723828756) (lf 1925349) (lf 1925349)) (node (lf 3309863) (lf 134153572876356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 3154255887) (lf 3441009) (lf 3154255887) (lf 3154255887)) (node (lf 12148056213) (lf 9298140893534214635566) (lf 12148056213) (lf 12148056213)) (node (lf 50033618231379) (lf 84671790792716) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007283) (lf 111061009776666) (lf 2007283) (lf 2007283))) (node (node (lf 10330573028833030774804) (lf 1144026468625399884) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107771) (lf 8855401038958056620110) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 7305577264003856629774) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 9003083054849314373668) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 270365) (lf 9371657643955939688476) (lf 270365) (lf 270365)) (node (lf 46734412161093) (lf 1157562552718147598) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9224317870850037137422) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 1126008766681628714) (lf 3416479) (lf 3416479))) (node (node (lf 846773498580074636) (lf 8043699237328807100446) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132458688581) (lf 909835981346619425) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642281) (lf 9002902902068126203924) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 9002956972751445442630) (lf 3424565) (lf 3424565)))) (node (node (node (lf 113811198828687) (lf 3539321) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292327) (lf 9371864823832450269238) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158293) (lf 91268860657676) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 7231871364596804927524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 102814874558603) (lf 7600761199080276983824) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564735) (lf 9372062999808240975958) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 6125057700878335901710) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 8560172046994641551398) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 98967590600869) (lf 8043591149838238384156) (lf 98967590600869) (lf 98967590600869)) (node (lf 5839118407) (lf 1157540563290570778) (lf 5839118407) (lf 5839118407)) (node (lf 17114587355) (lf 7305604288900155785236) (lf 17114587355) (lf 17114587355)) (node (lf 3227925) (lf 15972810794) (lf 3227925) (lf 3227925))) (node (node (lf 131403519221903) (lf 7600959370658021179432) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 1157540566511796298) (lf 1695823) (lf 1695823)) (node (lf 9150666052578913616040) (lf 134150351650836) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3211591) (lf 9002956974950468698186) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 10403029131) (lf 3293523) (lf 9003083080138081812562) (lf 10403029131)) (node (lf 11879702697) (lf 8855355984270085161004) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 17249026170) (lf 131406606491791) (lf 131406606491791)) (node (lf 13503584176538449985582) (lf 8560036932408750424090) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7674638256168252850316) (lf 900827137522073616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9150566947541339553850) (lf 12416639129) (lf 12416639129)) (node (lf 8117540287063797563540) (lf 108861046964236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826975031351) (lf 107763145932836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 121506572230805) (lf 8043708236831480463376) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325151) (lf 1157516373094875148) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 9529802766) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243663423) (lf 8781596026274342125606) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 97318121824421) (lf 8855419025868775440412) (lf 97318121824421) (lf 97318121824421)) (node (lf 15638012103) (lf 11141390374) (lf 15638012103) (lf 15638012103)) (node (lf 1826977) (lf 7305658332095684329492) (lf 1826977) (lf 1826977)) (node (lf 3473695) (lf 111063828348996) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112709673787531) (lf 3228003) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 9297996778346138517550) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 7231790286609372577804) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323012656) (lf 107762474844186) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 116560313385109) (lf 927848737299611694) (lf 116560313385109) (lf 116560313385109)) (node (lf 12685107355) (lf 9298276015816687157320) (lf 12685107355) (lf 12685107355)) (node (lf 14967038163) (lf 9076743917160580661260) (lf 14967038163) (lf 14967038163)) (node (lf 66528440393833) (lf 8781559996377811468324) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613844549658) (lf 6420178592157042720796) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 882794047180668942) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 9002902898769591320590) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 13153894442) (lf 1056895) (lf 1056895))) (node (node (lf 32438747504683) (lf 7379535385880762466334) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455051) (lf 111061479538730) (lf 113813212455051) (lf 113813212455051)) (node (lf 1925315) (lf 7453367392674450538516) (lf 1925315) (lf 1925315)) (node (lf 3506473) (lf 9224471022924181962820) (lf 3506473) (lf 3506473)))) (node (node (node (lf 3154370575) (lf 3539313) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 9372026949020989390894) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505596499) (lf 738667307521572876) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846315731) (lf 127553684439066) (lf 16846315731) (lf 16846315731))) (node (node (lf 1777817) (lf 1117005970372755534) (lf 1777817) (lf 1777817)) (node (lf 4094009373) (lf 9372026966613175435342) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 8781316789903305113614) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 882796790993469478) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319069) (lf 7527046286976412385308) (lf 1319069) (lf 1319069)) (node (lf 178126521466949) (lf 1157533965818052628) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832738461) (lf 130851414065166) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1071967769371164714) (lf 3547567) (lf 3547567))) (node (node (lf 103365704188044) (lf 8855419026968287068190) (lf 103365704188044) (lf 103365704188044)) (node (lf 51132458639373) (lf 1044943976006484038) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621361843598065704) (lf 8560199058696801173524) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408193) (lf 8781695123058330501190) (lf 3408193) (lf 3408193)))) (node (node (node (lf 927837191354318991) (lf 3277179) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577388711) (lf 9298239977124063477814) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400518164) (lf 945832893065019404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205941) (lf 91270471270436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073901723) (lf 6862900443329807499280) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9298276025712291807322) (lf 8523341883) (lf 8523341883)) (node (lf 51133398212635) (lf 7453223274187839537166) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372081034554964132026) (lf 9076680881059448520742) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 7527109337371195686940) (lf 1368103) (lf 1368103)) (node (lf 113263121064130) (lf 1157559254988521498) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038111) (lf 9002704743684521541652) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 1099009158747635754) (lf 3408153) (lf 3408153))) (node (node (lf 131404458745999) (lf 9298077839840896450600) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556295) (lf 17248632906) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960491) (lf 9224443974938138624020) (lf 7449960491) (lf 7449960491)) (node (lf 3457353) (lf 9224416983027188301898) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p31782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0406c463d8e8e1d2c541874d15021d24542873d181a0e7c1d491530c7a215c3ac886f22aa29e453d866709b61b3253cc7470e962a0c8aa8c0d073e0ea43a68a8122a618f442b87590f762f9453c84e3126200444f980090335455614b829913e600444984a79981a0e7c1d487470e9a2a048a9863d10ae1d64437878116261d2c5418749150a1cf42d585a50d9a199433484a714ca036405a89308c7b1d1c3a68a810e7a16bc2d2859d0c8618f421b8431087e183c53b8a79122e0fd40488428a2a7086410d89f3001e245a8a8c21b087e023a5fbc51317ed453e0ac80daa29b086c21f8642a2972224443514988fa43f44365147a2860d7a8a2c74b0e9a17ba3a7c5b50e9e20ea8a1c7f50f5e05b28a0c7ad0fe720ac3f9488b8bda30423ebc7d710e2222a07cc7490e8e2a143a58a8314f6199c3a68a810baa29d42eb89f3002243a405f80f8a27f1d7c3c3513d82de06f25b6cb6d0d7e2d9289dc7950eae1dfc06d513986b61fae2da87eb162b21e441d4a7da2260b3251bcbc7165207345c240f98e8e0cf42d28349026225ec5958b6b021a03e45bf411581ba032a07cc747118e16941a4833d01f204c44bd800316561d1c2d78349068e0cf451b8023013e063448b81a3005a075c50d40f981c61d1c3a48a85162a1cf405080f912f61534171811514e71e643ae888f0e1d03e63a48747150a231c1a38335000603dc51b802301f229cc53e818f0dc6081c61186070dfd28de5d68747068e0cd40118bcb16a608040f48a36a26f1984165823ca26b16e411e5133978e30540f58ba2a0f7173432b907aa263008c084512f85960402896c145020541a61ec9068a2572e8c894c00917c9449e261911ea24b008c0015123848605b24b2c55501f204ba07dc31101f605424aec95d05ae0b4c4b2495d92ba0b844c651218e86135c2b08594a23f0d3c1c151078b3a1d1c883511d866a16740a840f781ee000a88dc01f009d44662ca8723112620b2888c15f0aaa444288bc15f05d20c341a551158b9205ea889c01f000544462ba85b28c9f1d34227864ea21f1d34327510d8fbe0caa823c5b5208e0702885c34d06d943ee87d832aa2130d3c0015107884610a43048632a20b17040015103803e012a880c75f107143fe3ac886ea1fb222441148358eba20d42ca47d185c215240e883e30fa2204e41b8812a1f71f74449c895112543e6766850f1d8943de44487d4a1eb13cc36b50f381e2206c3c5c8690f1543c62e3836ca1df0b1c13b90ed8cc208f2875c5eb0db143a611282ed02de075a873c60b07d5439632c85c2a1c70bb4112834aa1c3173c1f54b8d97162e341a550df84ba06840bd50c9869a432286ec6051b65436e12b80b8a0e741cc0e150d98aae129a86bc809103543563c7888190562202869c7290d75434630385c286fb0d3c1be47278e7e1c9a867c7410a9a0cac08c87df11121e52866c7450c82432e195885910b61f8a864c48d08cd431e4448854a18b206c861c86910f943062e685c2904f225441350bf84ca05f241ec83d0b6942f63a687490e8e2b8c30a8adc967b07ac0f78b3ca1770d1c19a860904051fe641587f8a17307a40e250b787ee41e25eec13301e11d563aa87cc8ea300243a886070e921d1c33086fb055e1be427c817f0e9a0d1c19a86310c660fdc0f18201083210745ee8bbd216b1814859c3b920e607123dcc7550f711da643d8768a1630e141c3836b17a942be303903f8e9a1d1c318480990d220223a8c7490e8e1d4481f86610df11f1e3e381690ea61ea2856c473213142ae0b587af8eaa1eba846c5ff209d40fe2d2859d211a14c41a88751207e42a633085c2a07f1d443a487470b7240fa3a7c74f0f4a05b23e1d0850f85429e23990a588ba428e1af90a1a0ce205a3c4c10d01de02bc3c4909f90f21dd284ec10d01dd426e254845e903f20ac40f4841908216d284cc5b508ba2106420881d90a2207284bc3950bd942560f581c08f6706142da87b310f620f2849c3c1000542460c9816aa11f00145a5508d8ea21d243a3865f207f40fc37d508b98420ffc5f65089821a02ba843c8410b69421643c87a4a10741144045081a092070a83fc60520fb0f4c837507b8e961d2412c868ca0f321341dc50778b6a0ffc4219075a0e20ee281fc2af207e3052834c3b720d20d6a839c7cb20e320ac406506f909a0eda81fd03d207e2f1a82dc5ff207d28363a787eb06b927be3a6874b0e8e2844506861513dd213682588088ea31d243a385bd0c16416c37e8bff0b4a167429884f90bf216fc2de85b70e9a1d2c5e38c1503d641bc1dc8805100e1d3c3a887eb0f66213430e823d04d20614004819117ca17bc2618c0d08ca0e042ec846b072e0d745e9506f87ee0ffc5f284c3070541b61db906b86be41a6402906790f21faa832c74b0e8e13043595063803a024403e506186c20faa82fc5af0b3a130c1c180d3084e01cc001505d898a1aca82dc2af178e30542fc903ea0b3043401c50578b7e415600e8002a0a720f43fbc87b0fed41463e381c2a09f16d482381c4a09b21a43e3504b8ea620fe41f85b4946b1d2c3a48a35149a19a4527503fa07e41262da90478f8e4116434883ea08721ec3d9504183d617fc0e2503f83d6071281ec5ff178d40ee21d82190bb2190281cc3470686061c0de50378b5e16ac81ac37b075d) (ReplayFast.packedGroup 6 0x16745bf8b5301ce04d457e85350db61d443858bad110a09f43b080450fb20a341354b338e8e1d341a4911d13ce1d2458488eb0e962c1c2d585a50b3a1994333866915d629b425086631666034c234827d046214d4553875101ca2dc2599c7470e9a0d2488e89e70b5e167423084c315fa108c0738adf16662dd42008b7281671d243a3874d16121d2c58385a506920cf400f8043025a091c0598aeb0cce305a1e0c74d0e8e16bc2d28349068e0cf41f683c1004a009c1df8afd013e04bc88e8adf1242269c4f3805b01ce2cca8a2c8370f0945060128002a2570a1c35a411985c604624fdc2930d9907463a6874703a217544fd41d18e9a1d1c0e88abca18f414c41650bf8b4a0d2419e915d01751d6e3ad876ea0a722543cd40fd81fa000a555c7490e8e1d2c5858aef09b610dc58980a10e7a16bc2d58bd306ae2b0c1d785d31556178c5098219052e190c42b87590f02036c828c0dd12712b4626184649503036c540811890cf21ec4334ac58346235a4f8c5af06920d1c1bf8015007601ac04f49eb8e961d1c5624247848e1f5e32b825b05b309f411c42478cca02840ba874b0e921d1c39e8347068641ec12d8a0114ca17140de8c0d17462e140c98a11142627c44f5854905b20a4c38787d7048d2b3600f911c958b13343594aab926a44aa541c0dd019d0dd61ba835c94eb2f9460484af183528063a587490cae096c34649fb8bb6283a46bc5cd02f507462eb89fa82eb05d45c2891d005607443a388d70e961d245418c170b8a195c346868b047e11ac5008191144a2f4c535c3a906d528961af914102d528060e88175123a00ac5418c170b8a451249ac74d0e9606bc2f7491d82ea1d1c1a3833d03c228dc51242e18ebe1dca0e8c17514ca05d43a3874b15a21d345668a25181a17542eb8aab1402003c51b874d0e8e2b3448e843f0e922b4c5128b1305c208540ba873d0056013c541808f0042007c3b58a750eae221c38441758e8e1d2c568874d159a074450085d702ea05e42e48c0c91170de482985b482eb1d2c3a38ad10e9a2b340e88a010bae05d460647538ea641420bac74b111605d43a681d10bdd222e3a5874715a21d3456681d11402175c3a48ad314d605ec33485cd0b9230420e8cac5005605943a388d70e962b443a48ad30e9a2b3439e89351556137c21d85d503a228940b7817114d60dac33482dd05261b3443687570faa0924050888b132f1d2c3a485ab0b4a1a3407c8655093d074610a82e103a2190c86387ce926b2b1401581650e8e1d24569874d159a003c48e815b043610fc047876b0eae1f3c49a8a6b02de289417081d0926b1d1c0088935001e24743a58ad10e922b4c3348747158a235c2d28349067a42fc05080a3132e43de889812ca17f1d2c3a38ad109c60a4c3a48ad305ba056c0b290f6958b05943a5874715a21d24569874d159a16941a4833d22aa17542eb8aab1402003c48e8ac502b642fc0b78a6b05ba458409889970526004449a84e3014643de06d824921ee1dfa8b0c74b0e8e2b44149874915a60b743a68acd0bae28042ea8aab014209243ea87570efe004449a915f89c6036a85fcac50e8e1d2c568874d159a45542ea8aab0bae2804007891d0b4a0d2419e8a251652305c01685cd132e42fc0984ac58e8e1d2c568874d159a45542ea8aab0bae2804007891d0e922b4c2d28349067a19a43338a6b158a05bc5128a1b132e02dc098515990e61b328abc5c90e9a1d2c0d285eea2ab1d2c60685c90e9a06e42f751538fd60d7a41dc83b0b69420e26b86cc970f16d484183b4958f0d6c547d14102d12a0e3a5874715a21d245698343067a1994334866714d62b1413380a1016e02d44cb893502ae1534171811909c60a6489d4a818f2a22243bf4a7b8eb6216253bc03d000529d636d87470e922b4c2d2859d067a0cd41668535151e1b8c5634a65868e0cf40ec4a1b8216071c016897b80a62ca2498c74d0e9617bc00885ec922f1d343a58c11170e1a560dc85f48d1f1b341c888730bef216c3ff40f98d2a16e434740458e9a1d2c3a3873d0b5616945408a8301f229d421d84df0baa29ec48b80451262056414c85f71436085432188570eb21e043fe80db14ee0e422fbc7470e9a2a043a58a8301f229d42ea8749150a0d1c19e897b0cd2299460681d90e9a1d2c0ba816f0bed29de1aa88c78142129a022c917182e29dc48b8a7b01f21d1c3a58a830e922a1446385ab0b4a0d1c1a1833d0cd2299405a84a704ce173c001836b008a077253bc91714f61d1c3a68a810e962a0c07c8a750baa1d2454285ab0b4a0d0c19e8c0d182e19a453280b5094e099c2e381b902f1245e3a6874b01f2245c53b4a7b8e921d1c542874b150629ec333897b81f229dc4bd8c1694ef1d1c3a68a8101f229d43a58a8313e71754606497b8e9a1d2c48bc5c50bd918f6010800281f31d1c3a68a810e962a0c31e85d713e6454c8aa8011001e24c448b815909c610fc07c8a7722ae1d1c1a3833d165200c40ee8a1a81f31d1c3a68a810e962a0c31e85d713e6003c48b8011126245548a988c70b5e16941a4833d22b20fd41f8836106c62ca407c8a1b005a25ec8aec12f22b7009c00140f98e8e1d34540874b1506175c4f98749068e0cf40f080f902de1a528acc7470e9a2a0421f874b1506138c0ac9157805629e6047876d0eb2)) (q (ReplayFast.packedGroup 6 0x199c26d847f014a24dc00881dd02f1035e0ba80b3165202cc3a68747068e0cf401980fc810b01143ab88870e921d1c3a68b0905c615343a58b070e7a021457586670e1d021e2e7836c810b059402287570faa1d243a3874d16120b8c3a58b07010a035c0438a6d0cd20a4c12240fd83ba28ba06bc0b30e9a1d1c475874b160e16bc1a4834703a217d4592810d002e2de4892809e810f02140508165008a1d5c44387cf0e921d1c3a68b0905c6153439e817302de068c51780d7010e199438740878e9a1d1c47585ab0b4a129c1b580870005035e3a487470e9a2c2417180b30b5e0d241a3809f124200b41098b1f039e1d8458d4087816616bc2d2802507e102160b280450eae1f543a487470e9a2c24171874b160e021453680870cca035c0dc82570e961d1c2d585a509421e5426282810d71035e3a6874b003207442fa80b516c9021e3a487470e9a2c2417180450eae221c2a6873d0e1d02163348293049101163a3874d02ae1d2c583877f008a24dc038c4e305320362022c86d01661d1c3a5874d160e1cf406b8af509ae0114490854501ba002c0068a0f0bea0a5c5928b650d96043404340458e8e1d2c3a68b0701ae2bd40428a6d04d6011414b80fd141d01163a3874d010a29b406b8af50fbe055c3a487470e9a2c24171873d04d60cac41780fd01061d1c3a688eb002e000c3a3874b0e9a2c1c26b8749161215340ab80b30e7a16bc2ce804513ce15ac183859514be10e4219891d15be0f0403a83bf072e108a022c74d0e8e16741a480c3008a0be41808aa714be01c407d40fd86921d1c3a5874d160e135c417876b0e922c242a6815711d61cf40088abd087a1654890808d0ad62bf402a89e701fa447206bc7470e9a1f7c3a48b0905c6055c3a58b070e7a031406389e7008a0a34181832b01ba1d1c3a6808514da1e740ab80b30e962c1c2d78349068e035c13589210016027c2a285f500aa2d94592810d027509ae059874d0e8e085c1098a0f21d228ba06bc74d0e8e00340088921042e283a042c79d0efe1d1c3a6815701661d2c58385af06920d1c06b8937010a161c26b8af5018a031c4f380450606050c02a809f12421d1c3a6874b160e021426f8abd09ae2bd43bf80d7126e0a4c3ef874916120b8c0ab873d018a031c4f3804506060cac10b8011141d02163a3874d0e962c1c3bf80d7126e0a4c3a48b090cd208fc436876b02ae02cc475873d0d9a09ac0548aeb000602142a289210f262cac34e808e8f2702cc3a68747087210f448e8abd06c20f0234ec0b30e9a1d1c1a3833d066a085c1098211141e28bc52f8011157a075c21e8ac5011201541004545801600340e8408586921d1c3a6874b160e1dfc06b893704d60a4c3a48b090cd21cf443686c90fbe1e741718157016616bc1a3810d010e2bd406280c713ce0114181813b065601540428544810f20bc3ce87490e8e1d34584854d02ae02cc3a58b070e7a16bc1a483470d3a011406189e70ad6165409e8055010e151604f892084d71d1c3a5874d160e1dfc06b893701ba2da206bc29302ae138c05180d681671d243a3874d16121d2c583802b016624dc0ac84e3053209ac5368acd0b4a0d2419e85450f2604b22a2c7470e9a23ac2a280028f271d1c3a688eb222515163a487470e9a2c243a58b0704d629b43348043048e305a135c7470e9a0cf42a285a5069223ac3c98b330006007c09689a70042199441289e7005609ac13e8044966715143a3874d11d62ccc00187470e9a16941a4833d003a007c010812d16e2269a599c5450e8e1d3447585a506920cf40019055003e00840968b33134d1e565b68b6a8eb31d2c3a3827f0cba1ad22a2c7470e961d3458380b3126e0a64271815900561d2458488eb0142151400180db0efe1e043ab87590f2a1db408c89a7008200ec0218a2f124205d41098439011d44ee3c187bd90b61ef2540c159150115163a487470e9a2c242a68545134e02dc5754b7f8e961d2424586550d152dce19580d90fc22d5e4388780959b269c2a680a322760462412c7470e9a1e5c47580028f331f8419547978692007456647938e9a1d1c47580030f262f1c3b08ba28f271d243a3874d161216942ce833d066a007400f802116721d44166853516ae2a9c3718afc8ec31d343a38347066a01540f4820114bd1d760ac80db011e1bde3c088710ed9045e57580b714d902ce015874d0e8e1d2458488eb0e962c1c2d785a50692000c08b801d003e008405980a1223a269c4f381570a9a04643cb8759104a1bdc1358b71008a091c06383eb15ea0d5424d84d708fe2baa37bc7490e8e1d34584874b160e199c3348aeb016a29b208bc02b0e9a1d1c47585a50b3a0d241a38343067a0cd4001801d003e0084059911d134e279c599826b008a031c57a856b022e039c0728afd154e14d43a886f704fa080459c8b8d14be18cc0f68baa822f1d243a3874d16120b8c2a681570e7a0cf419a81170f261e643b0875d0f36223c09f870b05fa1b6c1668aa684d71d243a3874d16120b8c2a681570e7a16942ce830304d6045c3c987990ec21d743cd888f027e1c2c2b386db0a6a2bf2135c3030e8e1d2c3a68b07051a1d2458482e30a9a1cf42d2859d01ce2bf429a86db0ea21c2c13588850fb322543ec4b718e921d1c3a68b0905c615341a4911d13ce1d2c583873d0b4a) (ReplayFast.packedGroup 6 0xd1c1a4809f0e9a1d243a3859d066a0084211820114c618dc89946c581421ae62538aee895b10a410484ac8d1f082453144ad8e921d1c571804514c6185c3a4874715c61d34531863700ba2d3a1e1c85d048f20dc3b84167843610fc045413f827e174c0b382470cca1d243a3874b16161d3439e83490b4a0cf41e186b9026226a436289390532138c366886f10e21db43478157008a1d243a38347067a2494009821b087e06e425646c5827e059c49846b9827e059c3a487470d7224c449c46b9805604fc2e986650e921d1c3a58b0b008a1cf40ac829909c61b3443788710eda1ae48a889248d731d2c09f83c302ce1d34347c00f0bdd0a363a5828c895b023c01681e1146510e63a38749127223bc1a485ab0b4a0cf4889812d13520294577849f0986000c3cb80cc87871d2c09f8167051b1d342f6413f867a091c2d28349027e04c4096801f0ec104fe09f87470e9226a40ab874b161601142d785ab051a0a6427183c30baa175c5618a13075e003c06b89250056086c21f8a7887871d243a3874b16160a3427182990f2626a2146c13f0e921d1c4d48157048e19943a58b0b008a1cf42d785ab12720f0c1d7800d0022035c4928a130056086c21f85d7052e023c1468771098620dc57c887521050f0e12387470e9204fc21c89a902ce19943a58b0b008a1cf4561843b0baa137c14686550d1611ac1e18a1304320a5c366886f10e2215c32143c396ca1d1c3a4893914de23bc0058003124a0f0c5bc836d00421e5c00e80ad17f62f0c4f48b470eea1814073805b10f220141dc43c38e921d1c00f8b2521d200b4519428d8e921d1c2d585a5093e0f0c577413f8e8e1d244d48157048e19943a58b0b008a1cf41aa869d0d722b0c21d85d509be2d94603868f07220c8c194828d052e0a643fd88010ffa2a145098939112a20dc438800b0f3621d43b68925018e030c362808f15f227a408684ad027d1e762878b028d731d1c3a489a90e921d1c3a58b0b0d721b1e14b82991426004449c46b9872e1a7412386650e921d1c3a58b0b008a1cf4363893909c61e742eb8a13001e249410d843f0f461b243e78ad306c22bbc0528b630d722d7a3e7c157005e29e23d1c045087e086c3a487470e962c2c271815710de21d443888370eda1e1404780db005e0294569836115dd1e763a487470e962c2c363893909c61e4e0ab86650e7a1b3443a88370f0a0362363c3970d3a055c0b386650e921d1c3a58b0b008a1cf40068011124a284c10d843f0bae301c5f086b918261b1c328886f0d1621c41b0876d15a600bc04746b98e921d1c2d5859d0d2e12bc2678af888731d243a389a902ce091c332874b1616011439e823f0526265c1aa843912721a3c35c8ac28d1f10ec2ea84df0d1d1ae60b38247132e1d243a580f90e8e26a41b0800d00222b4c49288d7005e29944bd4439848e028c5b441678e921d1c2e6816714ca28ca0b3c7470e9210e412388ef0692169419e90f7087217342e281c70b9616bc2d286b907d6008402587490e8e26a43c9868914de091c3a58b0b008a1e7456185d517022d940b380a31426002c49c479d8b9a17143a487470e962c2c022800f0f26284c34485d714de059c5c046b9838e1d243a3874b161601140298c0d0baa175c561800f142510e62e582470e921d1c1a485a5067a10e435c813114662b4c594803313511e4e3a4874b0b8a172c3a38b0b008a16bc2d587930b721e743a4874711de2b423cec5c50b96091c3a487470e962c2c02285af0b56169424f8aef078617542eb8ac314260ebc008800f1272249410d8045087e1d243a3874b16160a6426d824711de0d242d2833d01ae00ac3ae80a521ee26a21e1cb65179e11d460342478e921d1c47785af0b4a091c50085b70b72172c1e1863d07d51e4e1d789f315851dfe328876b8b8a170a3b0c7490e8e23bc001475f80b627a208cc15705c61534539811881af035c88447578986033223fc34f08fd1ae62d785a507e91a762e58b7e8a8b0e5c00c43c38b5e16941e185c289af172c2e14249849226944c780eb12ad092612489d101ce2a8a23fc39706d510e61a3833d0b9a07821e1c5cb07e90f061a785c286db2c945bc810d16c909161b083f482771d7c3d140d78276169419e834901ae04bc012834f0b5e16941f88175039e01ac5ff8b2906fe0f641cb8bd28277169419e834901ae04bc2d78347013e091409d81cf077e0f0c81f8347066a081c2d78349013e1d1c5e38b29169630540f6891512e600b450c413b8b5e0d1c1a4809f0b4a0cf4097874707e205d4123836d165204ec47d436d96fa2ca40868b688603175c14b90cb0c8509ae1cb8016849303a407289e4848b0d1c19e81dc822f0af40e140d78b5e16941a48347067a009c011809f01ae04c408b81cf82ea1d1c1a3833d1652077409d88fb0066242a09dc02f0062259a08bc5a5004e16bc1f840fd869e0e5c1b640d78b5e16941f8824681670e5c00a4045867a02cc2d283490e8e1d3402289a70262035c123812f11d616bc001802707e1035e60b833d016616941a487470e9a01144d381310e922c243a58b070cce19a408b4085867a0cd430582cc808b1d1c3a680b3067a0d1c02281e1146e28ba022c085008a1d5c41187490e8e1d34584854d01661d2c58385af0b4a0d1c19e80d707ea0d541b085cf15d6))) (q (q (ReplayFast.packedGroup 6 0x27ec53742098e961d3403885ed0b8e1d243a388ef070204fc2d585a50986127406e80bb13e2000a054c0a9014205943a487470e962c2c0228429080a0824007800d142624e42eb8297033a0564271913b01b508262148071072e011c20280a9014204fc3a487470e962c2c022873d068e0cd4492815b0872175c5098011034624e41048bad0532138c06d8b530f0a20dc42e854b0c7d08263a3874908521d2c58580450872175c50980111272068c492815b00e20e5c02384050152028439e8347066a1b0c36080db0f0a1e0441b887110ba1db4046863f0c1e082453181ef174510e63a38749124a056c2148071072e011c20280a9014205943a58b0b008a1cf421c860f0c82216442f885b0fd21e0c3e0819d1426004449c829922bd067614b819c887301c4214839f015210e40d180dd002510e66078b470e921d1c1a38335095a2e6a214c07106e21d243a3874b1616011439e8347066a2b0c21d85d509be0e3c400883710ba10e45a38429124a005c10d81a30c822e6c2a5c60f095b07bc347442988721d243a38ac311de0d242d78347013e152c25684288a9701c43a4874711de152c1c04429808a1d243a3874b1616175409f85ab0b4a2f3c24e842915dd152e261807088531d243a388ef06ae10a456944398e9a1d2c34a40a982ca01c409f87490e8e1d2c58588ef008a1d341a485af068e02a4492809f08722b0c2ea8917095a1a542a544ad8b9e10a41b54439827e1d243a3874b161601141cb839f001e152c50985d7182102a6038813f0e921d1c3a58b0b008a0d242d585a5067a10e409889a9095a0e5c1cf84a70a962bbc6088b6b165602a42eb802d14de284c0b78a32895b1d243a38045087e01c41b8874b16161cf456185d509be0e3c400883710ba453221cc045087e086c0ad807106e21d243a3874b161600ac04787730fd2200c21c8ac30baa137c1c7443980e204fc3a487470e962c2c02285ab0b4a0e5c1cf84a715de12b42a58c110bae284c00884388a971d243a3874b161604fc2d585a5094e2bbc25684770d722f345e786bf05262f52256cb6b16ba1e542398b630527196c83240718e921d1c3a58b0b008a01c42ea85d71586284c2028011001e24e449281590532138c21f8a790e8e1d24022874b161601c42ea8ac30bae284c0078925002224e420283490b4a0cf40158293034612b4307854b014204c44d4802d014628cc0b78a6e8a97011421f87490e8e1d2c585893909c60a640ac873d01b61e1441b885d0c7d0a4e01580450e8e1d243a58b0b00e2175456185d71426003c492843f002224e4271829902b216bc2d585d3075e101447783490b4a16741a38343067a06f414980db0f0221c43b6808d05be152c00180bb217e04bc21180f30ebe2b8a2a5c02b0e921d1c1a3833d06c2163216fc13f0e921d1c3a58b0b0eb21e52149c13f0e921d1c1a485a506860cf4050813104ce26a40518a6e80e31d243a3874b16160a4c3638293080a01c41d480470e8e1d2416f892502b6152c41b8771011e1b1442f87e90f82216442d88730f0a1d2c585873d0b1e284c00881b91272138c06d86cd014215aa362c0450e7a190a2c7c02b0e921d1c2d785a5068e0cf40ce816507ea16360f08ad3006228ca2a5c7470e920b7c492829300e20ea402384050e962c2c022873d0f7e2174320860f095a05fc0d78a13052e066a16fc29300e20ea43a487470e962c2c1a485af068e027c007800d142624e414b858d05be1d1c3a48ad3027e011460b8bd315561ae45b442df8e8e1d242c68ad30e962c2c271802b027e23bc2d585a5094e0284001803b007a26a4519854b05be2a022c6c7490e8e23bc214c03f0005011e09f87490e8e1d2c5858045069216bc2d585a5068e163c2c6843f086e2494569809f001e003402480470056284c49c8a3313520a5c16f8a81014a1b12038c293080a01143a487470e7a0d242d785ab0b3a0d1c5a383af17c210a40388641087e10c421b892515c62b4c04f83e9084501c6149813f182210143a487470e962c2c1a1833d10b2217c42d87e90f8201c449c801114260a5c0ce816501ba1dd65b28267048629ba038c78316221d243a3874b00e22c2a202c0450e921d1c10c821b1426003c4924293827e1d243a3874b1616011439e8ac30876137c202893901ba0a4c6088b4717c22d9435c8391100220dc42e84290c8240ec10d8a1300162492214c7490e8e16bc2ce860f080e10a457146b9827e1d243a385ab0b4a0d5423d86b885271d1c3a48405127203743a58b0b1586137c022843b027e1d3439e8343067a17d40d781b90016099c4928a6f04360a4c256860f0c8217b442c85c710b615ac8ac44ad8b5e16741a38335095910163a487470e9623bc3a680d5080a17d40d780150eea000a2b5c13f0e921d1c3a58b0b0b5616941a1833d04ce129c537866b15dd10163a487470e962c2c39e82991586137c0ac80d90f0a20dc43a86cb0d2e011421d87870fd2200c1c7883911de0d242d7859d066a2d1c3cb85950ad610144f48ae302a2456c211456b968e1d243a385af0b5616742b7856b0ace04dc5718af916062de42118529099d1e5e02287490e8e2b0c21d874b1616137c0ac829901b21e1c3f488030722035447783490b5e0d1c00a8003013e00fc0108ad307ae2fea3c9cc17170a090c5b447758b5e) (ReplayFast.packedGroup 6 0x211a2dac8430b69165641c8594906320cc2ca482f90621652416c82f0b291f96416859486571f9419547e38fc60caa519c34d20a904f60aa813c828305540a0408d82b602320a1c155028527de2fd89f68d831d1c3604a2f8e9643d22c7c1630b1d152e1a9854a82cf056c0b3496582be259207dc15d01f528ae1a690f0943b1dcc85e412d82be04b21b5c34d06d5027e0b1809e8257057c095412982be04a2097c15f025d0f361a883cc8c9b1d34326464b8e9a192a1b4c34d06d10dbe1a6836e88cb0d4c232446386a6118a50dc605076d0d9e1a6836687030d3c1c0437f869e0dfa233c35308cd11a61a9846887970d441e543d186a20f421e7c351079d1c563a487148db31d2c36c473b8e8e1cea36bc74b0dad1b563a586d48da71d2c36946d18e961b420a8c15d02a11ce63a387388e6f1d1c39b47358e8e1cd2399c7470e651c4e3a487128e231d243884405869a10123f0c19b06561f843ddc8710f75286638287008fcf0cac2ca91010fcd284e2af83ea8fbb1f7419547e986561fa43f34a0f828a01ea505c01d0122013a502c4f913c90e0e1a7841d0705280e0e0818102d1280630086031eb927ee048807893ef17fc7be47cf80461f3a4f9c4af0a1a0ee4427d0d708bd10ae2da9045109d10960f781ed1dc1082e215859b084908161028331041522562fe8bfe8fab17ec3ea47d3912a1f4a4f8c4a9104527a63d2816893cf001c5a5488189f241e2406c74b0e8e011457085d515611bae37588811019269e3a58747134d27960a2913093a317ec60a49a9868e0d0c0b981bc934f197414086b4932f2ef45e183871771263e35f86a48ff71d343fd898f0bb6175c556498f8e9a1d2c56d85d9155d25ee34684a692e714a41e849678e921d1c29386f890d72144435487f90a221fa4abc52d0ea11fee3a6874b0ff524e629686f8926f17f483b47a58b6a2c543d2493192622fdc5bb49318a2214345ba49258e961d1c0228b010bae282a490cc270d7e308a48ec5111545246e3a68749008a2bec3708a9c922f13e422f46c38e9a1d1c36149158e921d1c55d8ab70dbe2ae2488c869109d24362fd871910f9242e38c86ea9203180428983b891f713e443ec6eb209621f2477c511104523ae5708a4d0c2a2b6a443c1cd038522163a58747008a2bdc2ea8aba910709f4069486f83c6413a436c3f70fbf078c31b41d18e961d1c02281d10fbe176456048598dd6431422f4857828a034a429c615209d21163b9874d0e8e2a4c30a8a948f9b1f3437587db1105209625788239082117a401ca3d0dc22972400c6050e921d1c5288a4f0fff1b8436f90b28ff7280c50285d513ed1f7e3a5874703a228423eac7190c3d1f3e0a280808f8321142da47a38dca1b8c023479d982a0ffc5f24797857a413a3cac605170d1e1e30287868f031d1c0238a590dc629021a4c1e9208d073e1d885a5067a0d2409781cf0b5e0fc42ce8335059a14d43cb87950f022df43cdc513183d1e5e1d885a50b3a14d43a48b7d183e144c3ba479596fa0af460f478787a62e1a3c2c38706b51e064c38a1b12311dd650e86e114551dce30c861700891dc6486891b00c624023b7c761120a018c488476180b601744da475f84ae0302363c5130d8b180483746c394862ac430a8aac81b7055c052829501b519de33b86830b8518762fe861d076a41c442946c18aee1cea35cc57d099d186e30d85d70d451a5613c823d0622032a347c4490aa216ca320c7450c81163e228809e8b1b1d24153867d0da904c60af81308ad7089c0ee41d78696092c0eb454b8cba11a2256c2e30e1910a68298884880b171c535436d8b2e166c1f842df89ce15ec22185b2852f0d5c21a83e2851b05542178063041316548638142815319541a9848f08cd011e0548047003a1d82054c5a50b5e02a410483ed008e00943b04209808e1d243a388ef069216941a3833d15a607745198b29006626a4892812e839f16bc2d283f1039d02a605483a90152171c14640a98ec2011c02a87490e8e1d2c58580450692169419e801d004604bc4d48157015217542eb8ac31426003c2028011124a24e421f829909c602343b7885b0f06036c0528aef06c2073a054c7490e8e1694023801d067a0d24011812f13520d1c5928bc306da082424680c104ae2e040eb80a88413011c0128bfb00462de43a487470b4a167460385310f3904fe1f88368815307345194071951e0d72023c07104120e7c10480a900e204fc3a487470e962c2c02285ab0b4a0d1c1a1833d008e099c14b8a6f0bae284c0de839700220b7c2538939014e2bba023c2090e921d1c3a58b0b008a10a42eb8a13008a02a41a3834300e20e5c3a38749001e24940508405008e1d2c58580111272138c14c873d02b6036c3c2883710ba18fc30781bd066a10e613e8207031d10a605082090e921d1c82887490e8e1d2c58584e300e20e5c02387490e8e1d2c58582991622011439e80db080a1e1441b885d0c850826054807106e21d243a3874b16160114561843b0baa137c1c787ff10b61e0c1048b11052e028421489390532036a214c7470e9202a4022874b16162b0c2ea820901ba0a5e09f8c1117021d243a38343067a1dd2104c0450e921d1c561843b0e962c2c26f807106e217541c78801106e21d4054813f0e9a1cf41a1833d0bda171c10482670ad6)) (q (ReplayFast.packedGroup 6 0x2fec1da47d588561f52545c601170d2a263d187490e8e2a2c36f8a88a3cb473c34551e38e9a1d1c1a383350406080420c863092cf197c4b351e1898611a28efc351000547762ff81c0a287450c1ad51db8e9a1d1c20a8630a3b306440e381688f9b1f340e251d790fe1f22308ca430c2147562398b24a3a711cc22c4ab187b22ac28e0c3d9170d1dce8268809038a1dcc1dc47c78f8e070a3d4c1690f5a47043d448038e9a1d2440151d1a29620b28e7c46b239b1fac1ae5075a3861a9a514d0750f9523ae514874d0e961d1c4754a4d94521d2c2d7859d084e2ce452651cb8a1a117a8e4c50d104529763098a5ca38f1afc38c91c58d46470e4359086a38341c482683b9237f1e8c0e14a3d8d7e1a8a51cca3d147146f6266911e947b1d343a38a3d148146ee2668380967b003c1bf4b39868e0d0c19e8335167a2ce45c64a3d8c2628f2308c6110b6946e68a280d8a36f20f442185dea36b032403f4b3983da07ac59c51b383d6411a8d8c4f9055e1bf2523c6df20f12916370904e94531dcc3a6874b0e8e296c3098a60944f1dcc3a68747144e185451446c38e9a1d1c3618773148a184c52351af839a27a226dc387227110de2a4873d0dbe141c022843707c620d426f84db06b946b615086d6a3570884889809e8653056c418882f0eb62d5c0468329229d46a604f822b0031469e095812f05de02fa8d2c55b05d204ba8d1c54f0a694686330918aa33f0bcc0ee519d8446192a8cdc205040e087c0c65199863605428cbc65f0a56119a57bc1e315ed46561ff83b4a32716042105191870a0e028c7c70b229644328c6c46b09f2119a8c5c257047546262549076a30f14ac83b518586a6444a8c1c35322494606176821d069545fe0048fd6a1eb1c0c37d855321e945f635f85dea2f713e450d51798ca61a1c3805177837217240bc46718d7e19c2225c44b221d369e2398da6962b19841288b14a2eb08a432549fb828a27ea8b9c2cb13c945c606e80bea2df11141bf41a5834a062a87dd0fb0e4945b6254837ca2d7096411c51698a1e20fc2da8809103e298a8b3c4a9223d459612e817a84bf097c46b4039821600e28b1c46b09f211728b0c6ef0d25457e2e481b9073e17c28aec45b22b30e142548380a2ab0f4c1b74bfb97f6203a8a8cab90771448626191270702110c890514d8fe60d7a89dc4c308c944c60f181c4a2430e0483b839b2179447632f846708ca12cc85e51018e021bec18c86c0a1ef1c0c37c82eb0e2943d61788714a1e30a8436a50eb800e3aaa3a9c7530f5143a61cb837f07ee0ed41e98368a1c7002474c50cf876e13e4233846b06bd432e0038cf6a18f0fdc89350c58912119a31dc6bf0c75297e1c28a5ea183028c8a750bf80123e3285ec5190a4216ca841cef503d234aa83bc65f08d14196303876a835b06b413a818ca0bf0484080505187fe2e1a825c4450c9541161dc903ba1ae1172613c1af0315245e48b86fc835307d40d4818a9827040c0af81230b65304623b845a8ed7194c3b54aeb8a1e2baa607d0d70771301e1d48a2a97f71d540e04bf785321f9a5f0c39306fd1bfe1ca837e8dfb1bfc2de86fc97ab07b40e04bcf903a116a5e6c3d308092f0e1e9847e977b0ffc1bc4bb9873e0dfa3d0c7a106552e6e3308b6c97030e7c1c04b7f872a0e025bcc46b16492dde1e9846b06dd2dd62f885ed05562dc627486d496db0d342e385c296d7037400c4b65872e0e025b1c091002d2d7e40f90710a1e286c22e83d308d629aa5aec39706fd2d1e892842696671afc3394b2b82c205740664b25948616d258fc1a303192c6e0a28078962b0b0411d42c9834605e2161c2c305912c462e7817c85930b241a54b09855e070a0cfc1f5033e062a583c1a303152c0e12d8a5895f3111457c4b018e2e18e252fca5f06fd2be6116910e95ef09a40c74af5832205a2531c849077212a45314aef8a1e0dfc1c083f709522bae1dc90d710912b8e287884921ae286a56fc1c315b705b4569c2af10a12b4640f87ac959b1d943e54ac383fa062a55ec41d06fd2aee0c7818d03c6064455b4ab987ee0dfa55bc7c703812ac623a8888955f09f40c74aad8cc209f411e4aab84fa44da553c16903822a560c881e303152a4e00f8a8f869a000a26bc34d0ca6135a542c6bf107a219c3524a8185ce0772146c307051929e606e80ba94e720d444d4a6f870a0dfa536c25914b118ee35085dd0e2e18ec3184a6b8b9e0dba531c3f7223d297e1fb83b494b31984165823a9487207c22d497390822122444d0a308b521ee32990c090f3007c08d810690e30d3c8894869847e1d3a431c661047521861fb885b8a1e0ee2428c23f04752126287845e86030d4c82f421984320c020ebc2ed03ad04fe1a6813e906f055c8674543804e25ca06dc4dd01b50a5e2a18296895b1d04256482b8546438a3edc74b21d51b363a186cc8d971d0c36547238e7e1c8a392c73f0e4902260ad80888d931d0c36447098e821c22047c15b011d022e0ad808a8c871d1432140d982b20362385c7410e151c3e3a0870e8e1b1d04386463f8e8a18fa3d0c8370f411e463ed87908ef71f6c3bd47678fb61d9a3c7c82b0f1d1d9641587649023216c40847fd90e21ff2414c8891051211e42888628f1b21443c6477990a21de23b1c8690ec5210e43d8848907321e4430483390f2) (q (ReplayFast.packedGroup 6 0x16e419e833504760b34442c02723bd220600183c708cd1e4e2db89670b7616bc2d2833d066a1e4c13e9135059a14a4889802707ea0f3a3c9c5bb0b6e1d342d791e32282441a2a1c5b712ce16ec2dc85af0b3a0d1c19e83350a86449c0a882cd047644d43c9827d018e203444080030042027c00985e3002922064d485ab0b5e0ebc00c480d8b7616e41a1833d0b9e172c133848d0006119c05d802112c91e4e2dc85ab0b4a0d0c19e8465019a1a2405a84a70b9e099a345ca27208d194641f906f209a1e8c0e245df8ca22ffc10a85d30b5e16ac5e38c170c0a1a2c5e983af0bbe1e4c8f58c088f271d2c3a386630f26417460d47938cc60d4c5e3860517ca1d2c3a487470d7e2b0455f883d0b860a5c3fb8c1f06f2181c3ce45df8b5616bc2e9868b075e194460b8bff178e181410a874b0e921d1c2ce84a90d3a0d4c33186b318361afc5608abf107a170c14b8843183e177c303879d032210843fd468b8ca22ffc10a8c17178e18143a587470d1612a434e86630d66306c35f8465091a20f4843846b1086211c2ef8673032208fc0bd87928d3b269c53a468b978e18145f2874d0e8e20f43fb800700120de45a58ba307ee1e740fe86368ca32ffc3a58749178e1814328869d0cae1a2c2358c09134e16d453a8a428ca32ffc5e38605042a174c3a587490b5e16ac5e983af0ca219548f2465197a61d2c3a491e50b5616942ce86510ca6133c53a8c1f0a5e24523f5c4af164910ee34c888a8713078c30e8bc6842b16bc10a859d087619843f583530b86181c21083890b4a0d1c19a8be5182a23ac5d6820720ae0fc23f5c43b042a0e241c2874d0e9616bc2d5859d134e133c2838607084229d4578888515b2184c60a45078cc21d243a385a50b3a479a10ac2150a0e307a3efc34f21a1141e1c28bff06fe0fdc5e3850703c6187630287490e8e1f042da875520e207148d883b88a0f2ffc283838506fe2f1c30283f70702063c13484a90e961d243a387590cc2306c44086fd04621a345428c168a0f0e245d18751069e0d1c19a8507040630548928a4c8a0f1d343a386070c3a18c226fc74d0e960d1c19a82032266296a1c4c215070a0e2426f87df183e141c4f587eb0ea22ed483d86bf18451fae1a785af0b3a0dfc30e8b468fbf0e241c2837f042a175426f85d3068e0d0c0de85db0e9a307c1c483350c3a080c89989ec8c3b1d343a38347066a107430382010c65137e26f838507120d3c1bf82150e9a1d1c2d7859d0c3a00543ef8091084e18cc3038c1e8fbf0d1c2d7809f00d6000a30ec4df070a0e241a7837f042a16bc2ce801500de109c31685c30eb21f7a26fc38507120d3c1bf82150c3a063c3ac800309be170c3efc6610cae248230ec3850712031c1c044df8b5e16743168075084d0e263a58747071210ec32c86b50fbe1aca21dc215183d0e2610a8c1f0a0e1d2421d84f90e8e1be45f285d5008a16fc30383890d321afc2d7859d084217e42e9874d0b56137c4cb8bc117922f2c1ff869d099e2b5a26fc5af0b3a10843a4843b09f21d1c37e82af0f8216d43aa9071175a16bc2d283d307e22ffc00383b5038a0ffc0f19063169d0e262d7859d08421754022843b0aca137c10a874d0e921cf458b8c0517da3084845838921622b741e9853f0c3a20d4184889b0e451f7e1c285af0b4a2f945d683f1000e2d2c04880c7002910ee5ff8385178e181421d85b520e24542283c6530cb2305c35f8c1a88772f945e3907f1759085610a86db0e9a1d245ff8601087623a42838afb0a1a1e8c3e085b518122a943aa90710fbe306c149865b17ca170c5e38bad0c1a0f4c38d47df8e921d2c3a68b05008a1afc34d8c1714fe1954118868c8a0f1d243a5874d042a10ec58280450db616942ce852f0a0e306c35f8699182e2bcc32a87eb0d15141e2d2859d0a5e0e143a587470526196c5f286b3070e1fac8858bd288772ffc10a8045178e0a5e36f86e10c021d343a38a470f8220fc1fb87550ee607143ef8c14842b2ffc1c28297178e2c4c300843b0e7a16d48388b0b07a615244068c1510da085431f885d175a2f941b58bd3071a20d42839150975b0e141c391f0901b180436d85af0b3a183c3068bad0f3a1084523880c975b18041a78ab9077214342e18b538cc63022585c6010b6a41c43e08755170e1c6c57fc3f706fe1e72350c7190d4123b65d6800516a51c6e300874d0e8e0ed450d83f70f4644c431b42978e961d242ea88ed17fe0e1457f91f3052e306c149865b17ca170c82b89e6852f0e142ea8bff23e600ac57f91bf042a1d2c3a487471616180421d85af0b4a1c6c38c90870c7e211c42e8297159e0fac885869d08d619bc60b429790262c4c39e82970cde305c34e8bd3071a0f5c41a51f38e961d242d785a507e22ca456783d923e30dac5e951bf8e961d24476874716162bfc8f88c1b0e3246fc60a51f18db6196c2e191bf0c192bfe36d874b0e9216942ce8c090a5e143457f51bf978e21b630087c1107e1d5440491bf0e9a1d1c0e0886d077147be41c883aa3db05bc0ec4c23975a1d4461150b38c0a1d243a390b28f3f1d6c3cf50b38df21bec27c82af21652ad6121816a956741c450d49f98e9a1d2c55a89f90bae2aca3f5c5a50b3a118429743598fd60d628f5c47323992fee3028bfaa3d309f40c651e78df61be4165853097f7) (ReplayFast.packedGroup 6 0x1be437d82af09f2184460a40d78b7227ac19a833d03a201bc2f18343068e0e5c2e881d9037a1dcc06b8437941610e206bc0d707ab305460f871918350a4e13e80ca80df150c0378bfe837f41c43d6406f8bba17242a1892503a206445c2895703a2177457f8c150b8a171c2a185af0b3a0d1c19a8bc700de06fc2108a1d123606bc10141bf808e2f4c60b85430e9216ac2d2859d0d12307c38c8c1b05261274604852f08e61434572406f8a86249460a8bc703a206442ee85c90b5e16942e383eb0b8a305c5e986c309be1e745c286510056174c2dd874b0e8e0cf419a806f0f3628c40df8aa90d1229f20e4d08502d501be2a18925182a2f1c3ce83d5162607440c885b90b6e42cc60f87a90392190c42e8247102601bc334816b0f5a1fcc8388437077101be3a58747068e0cd45308ae1040e0154037816712451e762dc85b70c2a184c3ff879c89bf07440c88543124a17742e48b850b8a305c3cd81af09bd1e6e33486a28ca31d343a5874902ea1944565879b159119462dc85b70c2a184c328879da166307a3cdc6690cce2892361cb850e961d2451b8b2902d20f643d68a2314421fcc333835e8bbb150c49281d10e9a16bc2d28347068617742e585cd07d606f45328bc7182a2e145e986c3146e2ca455d83d9207205d450a8615143d1b0e6068c150b5e16741a3833514161e6c21382070d851a8e3d2816a8bbb303460a8c1703a21a8c2d785430b4a43840b885cf124a06445e985dd070e1e6c5f28b29157247022eec5b90e961d1c8db86bf18361acc25485b50ff22ef45f282930bb91e6e2d7859d070e2f941bf8a0b084d1a8e5c28c1503a206442a18925107642144b38c17156a28dc2e885bb0056444c2a189250b6a41c45be880106fe1e741dc86a30f3520062a189250b5e16741fb84210772200487449678a86249441d908515ea0742498c50f08b9249644a8c1490031d1c3a485b90b6e13e437c85430b762da45948c1f091a444c49847738a8616bc2d2836307d51a8e3a387490b7216dc37c84f90a86225483c46898e8e1d242db85b90df60abc37c84f90a86184644a8773107d141e87f882e83a3150c60a88950b7216dc2d7859d068e0cd45ff81d108421e745e383592166307c40082030faa1d6460d435983c6062c89941d1982a074460f8543112a265c41f41d1982a0d642838c1b03a2150c5ff85b90e8e16ac2d2859d0db61c6402386110d461a242978925181a171c2e2849d182e199c57346898a0e306c2a18bff0b721a8c48682af112a20ec833874d0e960d0c19e846508d608f411d82690d12305c13391c7091a30345e985f5070a0d72351c4f90a1a11a46044611982a150c5ff86a30a1a1842351c543112a421c254881d08be18462618c088a0f150c5ff88950b721d2c3a386b3052612a460485072392307a2ecc47306b9141e2a185b70a0d07462a18bff182a22542dc85b70e961d243a385d90b8e3034843883f103a07443088c1b0d660a4c2548c0908be13e428686f9183d18464cb896683a30e5c0e845d986b22e142a18c15112a1d2c3a386110b8a30342ec8c1b210e20fc4358997183e1c643518a1104d2064c0c68ba2932f150c5ff88950b7216dc3a487470df21bec27c82af0ee62f1a3fdd0c707711a868e186a08bb317142a188950b721d2c3a386b3052612a46048b79181a2f4c3a5874901f2176423a825b16d117663a6874b0e8e2ba45768a070c26176456a903713f118461ac8bd3182a16e43a6874b0e8e16ac2d285d1182e17d43088c1b0d660a4c1bd849d181211cc5748ad50c262bb2308c3850a862ffc44a85bb0b720cd441d908720ce21ac1ae835b08d611cc1ec8c0916521194254837b0d4a000c4758269003a466a1acc5430b72173c2e685c917a6305c3fd835908d611cc89d8c0886b330542a1889506b2184441d49678e32307a308c5cf141a2f4a1acc5cf0b9a30542e48c0d0a861fec1ac86110b7616bc2ce83850bb20dfc4f78427106701d40014611982e2f4c2dc874b0e8e16ac2d285d70d7e306c35982930952127460484730c2228221acc5cd182e150c2e785c90ff630546068bd3112a16e43a5874706b21afc60d86b3052612a42eed1d518110d662e78bd30a862ffc60a88950b5e169487085cd182e1724606835907b22ca43fd859d107620cc2ee838506fe2d8c21347fb981a2ffc2d785ab0b3a10841d7879d0ff50d663a6874b12ce2b244fe86670bb60d624b3c74d0e961d2456589ff0bae2b3a4b2c01f023601424abc1c713d1150e2a185b712ae476c60a495797ca150c60a87470b6e1d34318841913cd246e023874d0e9229745274853823603022a1c5b90b6e1d2c3a4874710a6307c37c8957174644ac2a18853183e246c3a387490b7216dc37c903d12c90f8640883e092cb302460f8957174613e42ce8335210e207422f84a914ea447c20b8151110524e68a584ac90a7150c604893916fa214c5e34939804e24862dd8002923716e42db87490e8e24e248ac71910b1214e2ff80e30e8e16942ce833d066a1b6c28882bd0a660b345518853123523a6833835e91170af45be4845908a28e23c9c5bb2281150e2dd87932282150a440c02107d20f323c9c7930b7616e4234880d878e000a3c9c5bb0b720d0c19e888b0f26173c2e5880d04ce02d4440479389861e4a445c5b712ce))))) (q (q (q (ReplayFast.packedGroup 6 0x149c1e7468f8cc208e2345c01d0122282c02682f3025919e635690f08ca313a436b45938b1616442c986e105fe463a310c2ab0fb5187e2be83190d621cda2d9c5e30b8516be310864a8b57443c32585a58e26181c2cec76b0e2914ce09280b881f715fc07d44df89ee1b62218c67905e2170c3038712885715442ab8466801f003c8c043d5801e44821a5c00f18250d1e007911c867b003c85e42c3801e0b0a19ac00f0d1d0b7e00782de83af003c0eb4219801e444206bc00f105502de0079116810b003c2d94047801e0d2a022c4af06f1003e06b80450c160d4400790a8808b035c02285bd008e40fc20c91db09bd011e0228657183e274402285bd01ae0cf419a8c15008e0abc16682330cba009c60d8085121a1f5427c83f707a102160f1818f2265011e60b8c1f182a02dc215845513a2011406b8347066a2f1c15e8b7d0cba009c60d8085008e080c10c8c0d0d7e1f5435083f70952447c34e4219801e1d343a585ef22ae06440c38b85046a08fc3514047983e0f540238c15085611544e880450b7a035c007874d0e961d1c2d585a514c2199c35f87d514aa30341fb849d0bda0d841e640b7982e1d2c3a383d51552011c2158455183e274406b85ab0b4a199c3348219153229a401384a1016e23ec08343d5808a19741ea442b96a601121acc17313c50ae6073898c808b035c1a8800f008a0ace30485c284332df460f87470b4a1674604853312390116022808583c62abc899404586b2305460f8bc70c062c4c3a3873d068e0cd404282af05720acc11e826904fa080c5d188eb008a19443708a51086208643d9408586b210ac00780d706a2170c13e823d22b60212215c00f01ae0d442e18c15068e0cd41018ba3108a02143e7908e877b28fc52086df14750d661fb8c1f178e180c36183bd06b244cc8234359a0f6305c60a8bc70c061d2c3a391570eb2303460d87190d7e28c48e387d504d20d640b78238877b1b0c83d8c1707ee305460f8bc70c061a2c1de842b22ae1d646068c1b238e2bdc3ea442b982a307c5e38603226616bc215861e8b5f307c3018a44877b2ca406b800f06a2170c1de8c150e9216bc1a380470e32306c3ac90bb174644cc0048a4917ca00c420b809f12251b0e06b800f06a2170c1e28c15183e1d241a3833d03b21b0c023871918361d6485d913314ae285c3d187508d87035c00783510b860cf41a381d9078a307c361871b0ea242ec89982af0dc21e023a8c0d7001e0d442e18c1f178e180c824871b174642e45a5841722511c6e51b83f7182a2f1c301875918361f540f6905716951b0e60f8bc70c061c6c82486c28e371d1c3d186e114591b0e0e18bc68d17035c344c3510c79194650e891a808b200c0224643882e0f4230ec0910095184623b9098887315c4185911887130c2c39243019326275c0728a8c852f24f44d880e9135d08562308530839f024400a40d781ae307c0e78c09052e2e8c10a8750852f003c06b8c1f0872073c604865f0fbe10e413e8300842b1d243a3852b05961bf20e7c0d7183e2ffc0e78215124a16d440f884916fa1d243a382cb122d085606b8c1f17fe1d343a390af0c0e0fdc10a41cf887212a488f83f701ae307c5ff874d0e8e073c3038215871218ca0e7c4390952447c06b8c1f069e16bc2ce8427039e2e8c8928750839f2f1c5ff80d7183e10e4254911f07ee18740bac1e3155d035e3a5874d001e035c2f6839f0871035e5e38c0d052e003c10a86db0872035c0ba8611072e2a220bac5af0b4a0fc421c800f08fd035e14b8bff0c021d343a485af0b4a0fac0e780d702ea1b7c565883f170e413440486130e3630520e7c29717fe144c28681ce8c2310e41a7833d066a29f214bcbff0c021b6c21c85a50b3a0a5c297883f10121fea14bcbff0c0241bc5ff8601052e30245ff8439107e16d440485df903e0ee41fb909b223d0a5e36d8bff0bbe035c32191850c222ffc44582968c231d1c4458aa28bbf177c3084643867a0cd48c282cc8c231b145ff45df8872003c5e142978c0220fc14b90c30dd1177625490b7223d150e15e81c4887344a421c800f0bbe303221cc4391745137e4f38be48873003c49a44378046283a0b9caa101ca268a007c54317fe2f1c2db87470e9a003c31883f70b7218cc0f190b3183e1d1c2db874d001e18c41fb863303c62f1c0e8817316fa0d0e2dd911283a3144c15e90b4839f2df48c28c0882e716dc3a68747001e18cc0f1863107ee16e40b990b3178d05ce0b98c1f178e28dc436800e82e7173c06b8c1f0e8e16dc3a6800f0c620fdc54540d797a60f64594400f81ae07442d781a30a8616741a38343067a0cd40b98427001e01bc3a88b9717561a245c6406f8b764492007c54300de074406b817102e616ec0078437178e000c2d7859d084e008c0e78bfe82e7035c0e885ab00de178c2d785cf03460d1c19a8203001e0ebc0b985b9223e10e48da82388873074406b854302e6068c2e68347066a080c60a8b4b16722ffc2018a3511d910de06b81d10b5601bc2f185af0b9e004400783af02e605c42e687730a8616942ce833d1416014c88d8427025a02fc893849c81af01bc0e885e30ee60d1c1a1833d066a06f40ec80d7086e28da06bc5af01ae150c2ce8421067a0d1c0ec8c15112a1a2c5e340d78a862ffc5e385430e8e1d242dc85b701ae) (ReplayFast.packedGroup 6 0x5740af82b5064e03ac07486e312a90c9e36d859f06661cdc34b873902c6057c36e83270a02134c07388f5087e10cc4c486231301140619484e30532169c19d86db0e260ae43a0850b0a02058c0a9815f0b620d141ac88350ba621d488786c90e0e1f9c34c80e711ea086c4c4469982c6057447f821b13950c9e36d83290b3e0ccc39c860f0e6e1a5c34c83268dbb05740af89cd01ce262a15cc15d02be0ae234cc16302be134c073830711ea25a421f86251311134e0b1815d11fe10fc21989cb0c46270a194c15d02be058449480e712590c9e19283270a1614040ae815302be16c41a284e306b220d42e9885d221e18fc4e580e713110ad636d859f0666022439c860f0b4e0cec389816302ba054c2d8834502c20ca488786dd056a272448c8aa112662a7c54e874105c60a64271821b087e134c170913f0fd204d415dc167021a453a15ac16302ba054c15a82bb077a03944f089e3120a1a644ef46dd82c6054c0af8161130e268c4d088f91256267c15a82bb0d331d0414c821b087e1fa4269c85f0c7d0ca636d859f0666022439b86970e72169c19d87130ba6134c19445e78c1e058c0af88f913fe10cc4cf86231331134e15e8bc4887703942a689e2877b05740af8161125e039449543598e860a6427185070d950ca6307816302ba054c0af816113922464550898712662a7c3a0854d0532138c365887310ea29ec4ff8a9d0c462a442b78433106902262d3833b0db61c4c0b1815d02a6057c2d8834502c2092439f83590dbe272448c8aa1130e24cc2b8854d0f4210ec109821b042e08443ba8a9d13ea0ef48ba910f0bce17a43138a9f150e2a44271843d00b620c4194875b021a022221dc15f130e169c19d86db0e262a842a682e302ba27242b8830b02c224cc0b189190e7e054c2d8834509a60cac3f4889d0e4e1a5c5518a9d221e10ec54f85e5150e10f427087e68877057c4c385a706761b6c3898aa10a9a1b740ae89c90ae20584499816312321cfc0a9869909c62a6c41a843d08662a1c21d8a9106f62f8a551c1530fd2217c0b0893302c624642d68341087e27fc3f385d309c61b5c54f44d382ba27242b8830b02c224cc0b189190e7e16b41a08153052a0a2c14c829113ea29c454f8a6715322a7421f8aa30dae125434b86ad152e1c9c54d84d314e52a8e2e985eb0c822a1c42e84e110692a662d883450bce443a3d0c5a706761b6c389815d02be09241ac86df130e2a8417189c90ae20c2c0b189190e7e16c41a2860f0c962a7430a821b087e0ef40b0893302c624640ae89c902a60d141998203040e01543d08a71030e27d414a87e3811a1d6c3f147a185161e840a1435982ba057c37286e106b11b7e0ae815f0dbe0ae615c89ce951b12bc6084a8b8aaa04b2544ca891b2a11d47514a8988e611dc6c4415b839a05a201ac15702b600d253fc555025d29f639b90650e75125615386810db112462488495010929d61c08443223d29a61e7844107a1299642187a694c3173c246836e94bb11cc5994a5b8bfe16d252bc23b053608f247dc60b21ed0f161e283bb078e23ea3c0c30d02fa1e0446b473d8882197c215865f20ee1cf42334a51890228aa527c47508b9021e1a68086949b0734844816d14931de43d54a47872a171c2f84a458b62169c1f58a409487080c03c4a4182c6057c0264a3f8e5218c251cc25911ad26a623989a923a528de25480cc922b17ec48a4a358b62169c5b683f49463058c0ae807a945b058c0b08012944f058c0ae841700f51d5e0ae81610ead289650d860520e5288e8a78b570f312886171870a943f195c11c4a1d84d2032a379c6f30e71285e0048b2094230a8c14d818c9413095c88a42158a9e15cc10a41df8a22117a098c023028a279408085550261076e0ed833903bd0cde19f8337053607740bb4a078bfa465203ec0010456087c03e49ff843610fc32046f78532138c06c86f7011927f61a9834f06a215ec21185a9099d27e61a6834f0b6216b41d749ef89ce133a4f6c059060e050a4f5c2990d91032633180c9047a0c440a884bf13d503263318317019205444f5c57908d127a6288845c93cf16f40c7818d047208f4187821f0546095402349d789da13941c049d183a6075402349b188e626be22d89a9a1420d724d3c3190afa1ac439d484b8fe6212a4cbc025082e0f324c9d11f0c6a18dc303861e92cf193c8b7910e85070a0c0c749578ef61fd20d2c1a30b9206940bd82c9031a0c5414d800e926b1c4438a85970aa61cec3814585863e16140a849258aa61c4a491c29f031924762cb83f492371bf438186530e29245e31889138c72088c88748fb8b9e29ac1e7836b09da15d42a78443010923b61bf911f0f3715cc3cd48eb87b20d6a44ac57f2331222e286904490db474438548458a1a1172415c1b502f1204e0da817a8c9b113c326480383461fea400c1fd031d1ffe2ab80848a67098429947fb82f20bb40bd47df899a033a1f9c2e502f90fbe1f985a307dd1f6e35a86bb09d21b623e7c2a901951ea60d581888f4b0e1c1ae47a3895e2baa3cec52720ed1e6e27383348f030a743b9c22505ce011a3acc47b06b91d4622e877b10411d361bd84228e97058c0b0874a852705740b082928e97068c009474982be058486d47478cc6119239ec4e50e3715ec04246c38c6618e457c818a8d3b)) (q (ReplayFast.packedGroup 6 0x443c089817305c6153430781611266036c54f84e3053207840b189190112054c09c82490ae21c9444d889d106a1fa421982111522189c51d41398b620d143258163123205744e481530b5e188c51d8a91042215bc21987e6826f15c41c441138676169c2d2410f82c2039449980db153e138c14c81e102be261c0b1891902ba27240a9821b087e04e409b810f02261d7209cc1611266058c48c815d139204d437b4137826e10fc10d87e7065604448a2914e826f086c09c81370656091c8a282ba81b7078407288cd02c224cc0af898702c624640ae89c9011216b41a081530676169c16d80db052a0a2c14889f514e2299c54c856d153a092421f857104261c5436a862102e61a5c543854d09c210e2109c1611266057c4c3815d1392054c33286810cfa2a5c0b9854709ba21b20f0c0e5119a05744e4808902be0cec2d885a7068a1d1439f874116322a7412481730dda167488740db81ca0c0416d81e102c224cc0af898702ba272404481530676169c195910d228a452c16a89f501b62a5c109871502e6153425642d581ca0c0416d81e101120b52180c8cd02ba27240af830b060609242b68a7085b7057c072898702ba272419d85a705b60b8c53385e702e50b560b0893302be261c0b1891902ba27242d68153065644348a2914b05a62a1c3108213152e137405242d3a28a091c27085488427199433d81730a9a1c2a0f0c1631232085c10d89f515322a72072c08902c605740a9815f077a084c07282d5117224140f085870b22162c26e84d909c2138c4ed89dd13a6278416982f904920c0419187e9042e086c4d6854b13bd0c8e2d6815d052a0a444d689b90d021882180c5ad0682057444e88910e461a5c36a86650cf6184a17cc5ad0b3e0d0419986a90dae29f436a42d382ba22e40af82f905fe26f42b6824883c3057410980e502c6241445c82d5077a02241a0815302be0cec16989ad042e0a5419182490812277c3a2843f06020be44de856d13c2175c0f0875d011e0284051876d137243fc3dd86cd033a19940b2826683c30a5410b815d02be0cec1a2802b005a043414b914f03c21e0c0b287bd03390c0614a821706560c0412385008813058c0ae890502a616c41a2864b0c4616bc4ec807f136a10cc3b082fb161a1f8a191c3bd052a058c0ae80e5120a085c16a81530b620d1439f82ff06021fa4195810d113a091c0478589087e1c944ef860f0c950b4e0ae821301ca058c48288b9077a02240a9815f0676169c169840906460a2c14c8291137a27844dc8a9913be10fc2b682490b1a1a5c35689dd0ad21c8c44d88350876179e33e87148b1b05740af80e5117215b41248163120a10fc16a85ad0682054c2c686d721e210ec4f186fd0ba61994612870b111a223c53d88350e4227fa2b6c5ad0b3e0d0419986ab0dae29f48784409842603940ae88b90112057c2b682fb05f20bfc4da89bd0492061c20485e70c5618942cf83330e6e198438046258e5230722f3c3450666080a204c18706820cec2d383450e261c5437682b5081116be2d883450c4a192a2b6c21301ca0b4c0b1815d120a02240a9815f067616c42d383450bce084410d89b513be16bc325854b0c1e189c31289d313b2092448d843d0ada1c4c392843b14e5184e38589e28bcf084c072815d0c2626e41de815305a60b543cc8b570fd2224419d85a70bce1c5434380a513b5184e0a9821301ca0b4c16a879916ae43041de40a5814a453a2f3c21301ca02240ae843b095a278a2a5c5b1068a17a48874549887a142e8a78501821a023a169c15d0e8a1d0c4ef8a9913c1084e1de816302ba054c0af833b0b4e05844a788f905fa084c4d1871505a619f433d8977017a266c1688291014e1374587830112b62a644cf821b14450c0610b8a2285a7169c19d815f0426268c38987150ca605744a782fd115e0ef42d8834513420a6427182d3221e267c18086ed0a020b444bb86850b8514060af816311f210fc10d84e305321d0c332859f02a60ccc3f4887710be27ac34b873b0c1e18fa204c87b03790c060af816311f20d142d8821313460ef44d0829909c60b4c887899f04361d0c2d3833b0e261c54329815d129e0bf404481530e0609242fc860b0ae22f1415887e9113a1c94309907917f90b4e0af89a10e86169c19d87130e2a19940ae894f05fa058c47c88af02a616c41a285d320ca1714366864b10ee267c10d87e905a60b444b1897723da17ba15ac59f06661bb43bf8a7c842705740af894f05fa058c47c83bd0b621c1416b82b51342140437e83010ba6102410982110436258c4b8899f0c4a45d2204c7050dfa138c14c874102be058c47c815d129e167c0a983330fd21f7443b881510be1f4c36586970e76183c2f390cd133e188c312899912e215bc02d8409001207c2180c7050532138c28086fd0e82057c0b188f90b3e054c2d883450666443c4cf821b087e1fa443b83010d96433434b860f0e750c06448815f068a16c4887899f0e0a02240ae85a70baa2644384870d0d7e199c2a48c1913360c0432c836121ce1c02280c0891839134e32e823d0d62152a15ac70501120ad4193c6fd18390ad638285ad0b3e0d0419982b50e761cdc36a86070ca61c0215ac15d02c20c9a044c59f02ba0ccc0b086db01121cdc15a83278d561aa406842b58112169c19d86db0e26) (ReplayFast.packedGroup 6 0x4d430f8bf1031e00245db40a581b6028c07480eb02ba057c2d883450c9602942b285630492188c4a440a581b6028c07580e901a202940ae815f115616c41a2864b221e044c4aa82d70a7e1d042e9816302c202240a988350b2a20bc44787bf227e1ff438580e5128a0e441aa80e712a62a6400d40e78cca05740b0815f124e16b42d382990cce453c463894a81cb1994068815d02be22ac2d883450c96443c08989550ba6058c4788161124e0d0419d80e50a96254c49d82990cd2085c0ce8941229e0594050826681a305740b0815f124e1384271894501ca254a052c0a302ba036c07580e902be22ac2d883450c96443c089895505ae1d04307816311e20584493808902a61624219843d12922514073862701ca092449f895305fe084414c90fa8147036c044816302ba054c0af833b0b62169c1a2832901a222c44a188ff02e6029436e82990146162421f84331396270c32580e70c4e16ac307824913660ae4184821105c643ea051c0db0652029436e84e3053205cc0ae815f01a2250c2a0816311fe02240a985b1068a028c1248565106a165444d81370c96183c3928325027104de06d8329014a1b74271815302ba057c06889430a8205cc05182490aca0a52051c0db0652029436e84e3053205cc0ae815f01a2250c2a0816311fe054c2d883450146165409b864b03c104de0b980db0652029436e84e302ba057c06889430a82054c0518595227e0b8441a88750532058c47f88b10b620d1410989c3056a443c2d785d3022626cc36682b90422017433385490116271409b89be856b0574068817301b60ca405286dd09c6057c4a1854102a6028c14ac5950532058c0f088fe842705cc06d8329014a1b74271815d02be03444a1854102a6028c2ca829902c623fc07381e18d3204e689f82e10a15028e06d80a50dba05740af80d11286150445883290112158428485050ac6271c4e180e7139604e4051862903c2307409ac729026907860ae837b082a26fc2ea8bf8826b16b42cf833b0b4e133c32f8701026a119a051c4e302ba057c4a188b10b3e0cec2d383330e761ce434b86af0336182c38085c30e2a1a143328683136e27ac4e280a32291066e2cf85b1084213045fa413981a2057406d85631386039c34c8561138e0ca405286dd09c60a640b188ff02be250c458859f067616c42d383330ba604e439d87390d2e1abc365887505a626fc1bd91930c161dfc38a87008273174c068815d1396036c0af89430a82058c47f88b10112183c08989ff057224e442a40e78b620d14311864a814b05cc0ae80d11162036c0af80e7027202942b08565138e0be4124417382ba0344458808902be0cec2d885a7068a1d1439f87411632272c12489cf221e0ad438a413982ba03440af89431162036c19485ad0682137426c84e1138a271c4df82f90492039434c813702721b5c36c84950d5a19ec4db89bb05720b740518291060a20da09cc0e50d3205744e580e702c623fc1a283330ba617ac4d58295011e1db412387bb10ba066c320817f0c1e185410189b2826f05740b188ff02be250c2d885a7005600bc12289c081cb16c41a280e481cf05740b188ff0b620d1421f843d139626fc072c5e5221d029606d815d02be03444a1854102a620d42ca888f227e036c0ae815f01a2250c2a0832901120cec2d380a50cca1c5425682b8814b05740af89430676169c51089cf0e2a19ec33e89c5136e0a4405240d181b60ca40b1815d02a6057c19d85a702c2039c2b388f501a2092439f80e5131210fc09c87130e2a246c332860b026e1b7433d867d130625d405e853b09ba029c4168b6121fa143c23e41378b4e0cec09c871301a2246c30585b70e2a19940b1815f01b6039c47a80e5131210fc0ae82490e7e159c19485b10532138c0f082130baa25f40b9815f01b6039c07289890ace057406882490e7e058c47a843f0b4e0cec09c871312360ca42718bc50bf202240a9883511361f0409b87550c2a0712109c15317f21b3427f850683c31af40b1815f11ea262421f81530b62169c2e985ed0d9a21d441a81738a7a14ec4bf9061130504e60688089064d043e19d85a70c0e246a072c15f01a2036c07388ad011216c41a2864b221e044c19340d182c6057c06d80e711ea05742d8834501a2262432585af0c4625a403f8059169103460af80db01ce22b40ae816101ca043c06886dc821f058c0af80e711ea25a421f87450ace0ca40a984e3021e1f9482989ec821f057c19d85a70a7e263409c871281cb039406d80e70b3e057c199810f0e761ce434b81730dba078429f898d02731bb409c41e181b60ca4271829902c6057c07388f5087e086c3a280e50ace054c19d85a7068a0d643f388350bae21d44ac86c90cca1c5415c895d05ba47b44ba417382be039c456815d02c203462b682f901a1043e0b1815f01ce23d421f8745115a159c19481530c5618bc4c0805b0272043c36e82f9130a1364104410f89c6043a09cc15f115a0cec2d3853f0a7626344c181358cee1c52087c16302be23d421f821b0e8a054c2ca82e1011903960b1815f01b6039c47a88ad06520574192830b026a0c1c181824912d225e42d7856d13121b7421f86f681b705740af80e51392043c54e80db06160c1c12485af1475036e0af80e5130e05744e488cd0b620d140878a9d0c96))) (q (q (ReplayFast.packedGroup 6 0x3a342e78f3c8d0b11dc844468388e61e9233ec5cb1cc919ee2398db68a5b14b41e84675943219d233ccfb70b8a3eca33bcf3f0bfe3ed2334c27f163d199e2e685c9204d192e0d18ac284bb06d412e81768c8327dc81686031eed18fe0c880128c5f0054009838503222b1a143c2870319189612184770c4918ae5688ab48c4b02b45248ab48c471f043d78ab48c4311ec80c461f8b2e168c210461592ae0d7a309c47b22a517b611080468bcf37544868dd88bcb16dc3948913053117860e38a0a8bb7143c30845d7926a44022eac477164916be025804f0abe04b22d5c5752345169606e8a83112a032a2cec3d322a5161e3d684398fe641c452f835a84472ee40d7818b031a08dc11143cd8f5a0e263f9881f065345741ae419d833a0ca41aa85d109862e02194c32907120f320cec439033a161c490459389d6139c05d803b0029164615386d88b1b2844023458b8c0620ea2c4c10b01dd129e27284a68b0f16e413e80fb04790c2e287830a8adb06440b5419d8b7206722b3c1930d45159614091368ac717fc3e0454da10e41e440e837708bd152e18e86b48a930c3429c45478b7212cc4eb84648a8315046a385ff1a3115062fe86051a4114fe1e88a690e3514ee13a87cf031914e6187818e8a6f165c2cc84a68a171ca437c450983560632283c04d05e6013a27fc46509fe11a2244c1af0319049e2448127018114060b0815f0171088e1bd822306f617d422286270c9513fe2a784a689c30b9c0294223844617d226fc4a91701137630285b489b34214833883902d60d742ed8672896b143c1db44ad84fe08e2252c6052131128e2f086b6892b002466b43298652354221cc4391a2511f615e9040887b0abc109443b86560e021cdc39b09720e0221cc0091a7910c62a78557079d0f361e684a906aa2e042e844098c0a0ee21e6cd51164a0ef66a286051a3d0e4620a911e871300844904359896a1192192c5b50fe60cac192434b91da0f4214ac527052a1cf41e843378a9e0212195c4a916490ca62398d60864f0fdc8de4325a3220d72191c4a50b42128a185d03b076d0c1e1c391cc860b35943008d44860714343009098860310548de42ff882a0dfc88f83cd0f360f4217ccd1f0c063592170c3cd07a20f4c27c90a485b713e41e983ce817b056405e42d78bf61a82089c15902250b5630187cc85a7007c1a542bb8b9a1e020cdc44103350ae614e8336856b181c87242b18cc611a214cc607147d0a5e1d28a50852b182c34e42918cb2434a136c6632315092630283b4826b0c4c09a4247804a289a0d2c74b0349091615684de846f13a433c42178cc608f2109c66304750846223809e833b09f40ce81e1942208e20cec27d047208f417282668337168c2d4844306d60da42e584a082e714e42cb853682cf07d40c740fb81ba2a0c07d80ca82a7197414082388273195c3484137843a080206cc0d904da1f643be41358dea15dc39c411389c60a645b9410f8a9a1c3a082c021079d03ae0e6874e81cf17fc8d940db8bf61f52068c16302ba276448f8059149502f62718bf6811305740af810501122dea053c5c50d9e17b2052c84f076d028e286906e811f100c0f68bfa811316b41a0816302ba054c0af833b0b4e058404480db014603ac074892711e202944a88745043610fc06880a70c1e023c124810f05fe1c4c3928955112e2264449853f05ae452c53d87e50e16190427186650ba61b644a9408f814e183c068815f01b6028c075816302ba03a447880a512a210fc3a288ab02a60cec2d380bd011e27fc42e88350a7e14ec4aa894b0e261c543768676811f036c05180eb01d2029c068815f02ba02944a880890c4a174c05e815f02c60574478843f04361d140b089270b5a0d0436b8953053217544a2815f02c605744788161124e054c2d885a701b21e0c5ab875b105e023c29e853b0056251c122894a81cb2d040048b36814f022419d85a7014e1c54193815f01b6028c075815d01d2169c19d871512aa0b5c29f80d102c623c40528951087e1d140448153017a20b48a5870c817b057c0ae88ab02c2249c26c84e3129a0be44a940a781a2057c06d80a301d6058c0ae80e911e202944a8843f04361d144558161124e02240a98665014e255429f82d70e16223c41a84dd09b2138c4a5894d12a61a0417c894104920a442c940a781a2057c06d80a301d6058c0ae80e911e202944a8843f04361d144558161124e054c19d85a70e26194c053867d0d0e1a144a9894b0b860a64271853b0dda20d412482ff06560ac45e240a78b4e0cec38980d102be036c05180eb02c6057407488f1014a254410d874502c2249c04481530b620d14199894105a20a44053824912360bfc305832b0fd2091c44e87250c2a24fc103805502ce00ac1f881dd128e00c414b40a782be05744a085a706761c4c4558161124e1bb433b894b017a029c5b340d181b6028c075815f02ba03a4455859f0676169c19985610aca14242828563129a09244a480d10e761ce435886af0336182c2e187010e2a1a1411b40d182be036c05180e901d60574455833b0b4e034416b82d112aa250438a86850861034605180db01d603a40ae815f0aca09242b189490c5e24fc17d86290c1e058449388ab0ac2253417c89530532058c47880a512a210fc10d808902a643342ea894506f6) (ReplayFast.packedGroup 6 0x6860d0818c947f264c0c7831b008d04e612c85cd0271089e2e781b1044e006a51dc3d920d9289e13f89928e231c4438a85190ab210c2328c6d70ca213bc2324993831a087c0c7473b83ea062c11689928d831cec360857d0561288e27584f108c916462748590895b19742564a2189ce40d250cc4e50ab20212504c6072095280600f80210a6927de18a830f065e0cb41338657047927d618b80ce85830b04431494f93da391c4a78fc293db20a47ed85131c9120a6287850d1ca9145641688290a2903ce079815093d7274c09445ed862a17b245bc8b70005114e1a9800281ef03dc8d2422f88a608ba15dc65704b20aea4f1c225233d089e113817893c3089c115817693bf03744e949b781ba02e2243c487136d1d4623b8751211109ce139824d047127760fd828293b7170411c823b053a02da4ecc46b017d274e05c80bf0ab604ba4e7c657047527362e383a10be1027604e81bb0756006a4e5c9cb139a143c2888fa6939b3ec42898f9a9397391471e850d1c7522ae4558e131c16143470448aba1f2144c2888eb8894f129c218453f8a7e3c9470e85131e1914fe29f85110a1a386a29fc8ab1c4d10c63318466878b10c429f43bb87760f148d18a6a8c4f1114313919c877715441dd85349393197426689c785021aea4e2c4c50502034a4e1c9c31dea3bf423b8d9c9387270c6d38da2938711ec23a8f2093830a9406547dd85a21f724dfc663047126f632e823c9377156c09647dd851e1f724dcc27d031108be117809e85770aec11d49b78caa119a4dac4f30da114fe272853e8a17181c285479b8f36442a1dbc3d9076d1b9e28686010dcd26ce2fe90508f370dbc3cd84668fff442c1b584e50ffd26b67a081ef1dbd26ae0f481ed1e3d1f3623987cc91af06e4504456f84ca235a146c56f0519029e2e280a68b2713942c947e38f021f8a2c6c3510b190a56305829482331d0408c41178c06045a2a1c6030a85268e32d84ac8a5b009c29649a1823604024cfd1d914151c26376870893370d3c82a499980420bfa4c8c6051f8d26361ec8ca69317113c8ba49899d1209946d64987837205ea053cbb9073e029a4c2c3512281260e7418981800a342a123c025048d25fe2fe83ff0b6a2c943fc8bbd06ae2e1a4bec473179d03ae2ff80ea92f3002477449778c0a3af24bac0091ce925c62fe871a90430e1c2b6c4af135d0b6e41087f508e60b6a296c60b0a59056611f856c82af055c0ac496988ea0dd20acc1590155258e23a830292bb00146a0495b9ace17f46a649598a2242b24abc6031e9d0dd641d8b2520ce0dd24aac9551f9e18147ab49558c0618047a449538a22143c7e74951895e0ffc575494f8a223f3a4a6cec50bf63afa4a5c57d0e65251e2878821101e298a4a2c71905a9250e4208a4e928318043e0493f83d2354a49dc5fd0c0a3daa49cc00519f124d630085dc9267206422d490b8bf6242a496c0051a3d0f4623a8417132e0f441e984f9125924be0028d628fc71f8c7ae492da146293a495c3d918ed24a64938f710bf63daa493c6030bfe4082490c91f1eb218047b8491f8c0618147fc491b8c0617fc816491991f228047be491391fe241630085fd205923fe80385fb200123e63018605200d177e83885de904f0f640e68a24865311cc19444b1904e12c22eec50d0bba472247ac00519b523b60028d50918f001467248b1800a3592457c00519b922b6300850d215922ae2878f18913b11cc4f4489b8a22226615e890c912f105c88f4893800a35aa053c6cf014e17cc116904a91230e148b642c98e960b22447c5110c2122360028cfe90ef198486848758a260eda401c0051a85163630590a88593200c58381a3059206340bd821d062a1632439c41d177121b6508800e90bf0c4c39d426384c605f217fc60905fd21760028cd690ab0014676484f899a0e0a41bc1eb156d044e3a18112906b16e426686b6905f18148b4481589820e0213ac2750a111ff625481de8fd3001467347e38bfe40023f0c3d919711f66121847b0c2b0f6430a47d588f642223e7c5fd0f811f3623d8dae8f7b35642e28d608f773f742e28fe48837106c20780848f4b10e42da4479871a11e41ae47a187b20d7a3ccc3d30e451e0e2fe840320f11e062fe86051eed1dfe28783b921ae293a3bec51121310bd617a86fa8eeb0244026422384462e023b6c383083a07f44008ac3167a46d23b0c39f15dd1c9e879845c869700146704247848e0d2a21dc47508761c9a16dc35f05b6117221dc38508750d2e4cb841706951d7622183ae8eb716842d483eb0d1519f633e8e3e8db311dc22e464f85421b62323c3d3141517967cf85cf1d790a6614c85e50c8e193a3a2c0071a0519e633c85cb0b8e409a39ec3f701011ce675e85cd20051c9e23a91cc8e4b1f4c0f8472398ae282c677472186e60d6a38dc50f0b6a41e440f871386ee2122384ce8f0b9a3de2333c6670e111c3e79385c51e591c2e7b985c51ef11c2676985c51d9d1c1e7fd85c91d791bd67fd85c520051bb623989308c2b185484446e3801239ea358c6b11c191b7e74f85cb1da51b760038d008db7002473e44d988f61362366c7290e051b2e10787e08d93064c0ad46b18b9e38fa357c4e700311aae0e68aba8d53090c52646a18456084233dc4750cf51a7623a84731bed1a660038cd08d23)) (q (ReplayFast.packedGroup 6 0x167c044402d8b5a167c0b1815d068a0ccc0b0802d019a0a4c018807f00f2080c3e2808988a6133a03fc02f0112018c01680d1052605740b080cb046608c401886bd019a01fc2d6859f0682058c2d38345000229c40098501037a0e7c1d485b30bd6178c26786ef12f610c2068c15d02be040a016c02d00fe0d040b1834502c229c400983a9052606f2016c06300fe00b459a8b3b1686034459f402d82c2057403180cd068a0ccc14982010b4e16c401583ed00ae167c016842306f629c2068c3d9039a18ba03fc74b01ca018c02b802f011216b40b1815d02be16c42d38345066605840658a71002606e40668269070a28844fc8191075e12a4001874904621d5c0be90e100a601fc02a802904020b2c068802d17fa2cb42868b2280ff2c9c0b1815d02de01fc0f18b9f030a1edc3f98bfd11d62f420b7cb43165e2cfc5588b4481cb018c02b85cf02fa00bc044815d02c208c40654063805e0224199833b23be009c166860b01ca0f2c0ae8161019a0a4c0318a7106f618b2072c02f01120ccc19d91df004e0b340ae81610196008411980cd006216b42cf85b101ca29c40b784cf075e0d84218416f82c616c42d3816101660fd2072c60b1469018e0b1815d068a0ccc012807900f610641498202805f058c0ae834506660a4c031802f004a01e4539807a805f0a4c017875700ba002401782930eae05bc02ec903168100be0ae8161146e05740b08a1d0062018c1a8863d068a0cec0ee834506660a4c100806306a200bc59b8b1d101a0d44849802c805f03941a2833305260804031835109f2000c1e483c7000a2d1459d845f1032410c43386a70e2e00bc0f58639169900be0b181610c7e0612016c16302ba057c017877100ba2854016896a80bb016402e89d481cb0a4c5d8800516a9018e149859f02ba057c2d380630a6214bc897802301c904e60028b3a81cb2e7c0028b4880c70a4c3ab894900c60ccc1a0833b05260d145c6875714c5018e1a9800302e205743ab837902c203940658269019a1184302866306a60a4c27c859f02c6169c1a28333004614d409c807f03c6080c30385ad02c616c40b08a71002616cc0c883af00c606141b787b707a62aca09cc75702ba27145f58161019609a406684a90cc60d4c14985ad0b3e0d040b185b1068a0fdc21083b90c0e201c4338a71002616cc36b8bdf037a263c09c8be886f300240b8c15d05261d5c5c8816101ca033423086050cc60d4c27c85ad0b3e058c2d885a7068a0ccc0b88203106628c401185350c0e29c400985b3075e018c1b783d3109a286a0b8c16102ba0334254860509f2058c03f83f70772201c3fb8379070a29c2072c2930eae03943ab829302e123c60e6908080c716b41a085b1068a0ebc2e78a7a806305740b0896c805f058c0ae88f7005e00c401988fd00c6241a018c16302ba057c479806311e100be0ae815f0062016c017893c91ef23dc017890e91ef058c0af8909006623da081c023020515060f680da83b318140e0405783b21d2c02b416f800e2cda02bc05703b215040b08163002605bc2d6859f02ba05840668153099d25b614080ca811f0f4c512405782ba05840658057011e28044b68b2a9403167c19d85a7068a181c0ee8a0114d525b60b183450666080c2cf85b10a8210848da862d81ca05c600280071721023e33181d900ae00042e181711459015e2a085ad0b3e058c0ae8161011e015c03c8a310c5a032c0668281099e0d4c3318a4492932f640048b9480af150402b8bd9000e2d0a02bca5f0a82167c2d88423066604dc07280570802240e0028b9080af071c481894900ae2fea4a4c90f07a6290450b490f82ba057c4b680591291240e0b1815d121e017c4814a5f8a82297a531c0091775297e5338bba942f00bc50b8b1c811f0cec1a281dd02c6057c02683d30b3e16c42a084211462071c0478a69177d023e0478be71802297c5a6408f9486023c5318b4094872a445ca454182c6057419d8345066607742a0801d0f8a290a2a0ca870d7a15040ec8a2d02e22a5c53e8b4c952f0d3c43b4a91800a2d0a35ec59f0676169c19986bc950f0cec1a28a9103ba071c2d6859f02c605740af85b1003e266c02682d302022cec5438b429523071c2d6859f02c605740af833b0b620d140028b951716077400f804d05a60404543c3d309f20abc5124a7d800a2e9a3e2c16302ba107403d454186760d148848541003a077235ec2cd0a6a02222a0c1c714fa07643a4860f0b3e05742d88161084e2cec2a08b37165e07ac0e087c50f961d5c8de80cd0196219c40f8b4516aa12a4134845b0d4a11ac23b86bd02722d42522c1d906760d142e181dd0b9e291253ec59f0b62183c02a8427068a0ccc101875714fa2a1c54880d1152e0b2c0028b95173214345db4a97800a2e545cc850f16dd2a462cf85a70a620b2c2974a878b3e169c04488630a5d29f60ec816302c205bc009476f8bfe2f52068c16302ba1dbc0684a299452070253dc1bd1459142e32c850a94e710641014a7182c6058400a4a6b811216b42cf815d067616c419982d30599076619d834503b129a65348be71682023c5dd4a6994c6299e0038b3a94c7297c5a68b3703d60ffc5fd4a5f8802023c5fd81e9174d18be0b181610c5d294624984970109261e2e489869497197411c4a498cae45aa250c5570941) (q (ReplayFast.packedGroup 6 0x11c16981b102ed16c61ec8721170d061e10f8315030e080a08dc11b220515a606e801487ab172c1ea406d869e0d44036842289ef0a1414842ad89ee0ab436b43098e7e0c242b487e68b5b16c42d68f6c8de31bc449249d18cc609f44e849e78fde2024503459b810a16642cd81710cbe279a4fcc3e5010927d61c3875893df0e1c01849eba342095c47e868e93cf12fc23449d588162f824e8c239137b085c4a4c2e50a92264c4a449ab8b8e0bca4ccc253058108b619f8b710b6e18bc11685f2852b009414a498f88d2119c25dc4bb12f71214042496da3de2cca4b5c5cf04ae23f411c49499422011a230c6550de2118233ac5b90b6e2964165823f0ce91ade2dc86b70cfe08e2487c381002206323cdc65f05e517ae2dc846487db18041f644ad95060374256879b0bd627bc8854539a1be09f412b853889072d94241837e92130bbc1604907870a11cc50649038c0210041f6482184b6054a2adc55b09391e7e12d8a1e83bb1fec0ee428388e620820fcc1f905051b0e12b82d883f707ec3618319031d1d2e02382d3036605e2379c65f06a643420d0c26f0341190e125800e8c5306bc3a5416f804a190a049c01d028a024c023816f20bd024e00e81f7012601e21dfc369077e0dfa256c65d04e612b413f8a27047a19ec0c7454f88d2119488f8a750aea153c4eb8084828316f488f86bb0b020c4c31486f28117022c3cf814089e713cc36a44538b8e2e04603847f177213942ab857b08a6021240ac395102923f6186817d02f60a7414944298b9e0b220a1c0091e9d043e0a18429021d23de30584d68337066c5f044138992104c1be40ad8486116c40b909f210a02b455a80d5032215123a5c18b069a0ea42028017089a000c034803f0e9523ce0f9818890db206c4049150909b0cb419c8200900f2dfc37f8395090715ec403435989060d62419c6bf236d20660e681d8901b07ac8ee43cf804e0f3a403c36b221611041a2414d86c203740598227089a00fc04f83450992037424c8015029a025c1a247ff81ba114600c801308a20eba3fbc02307791f363008f86867b16e4294833d08d11f168f786728f6f13142618fcc8177469c05d433d8b7216dc2948027067a119a3cdc0dd0b7218f416c47738a4e119a064c0ff019227123b8c23b14ae003a3b4c7290c0e18ca3abc2c70e060c6411e4753865a0ce4103474b8442027a39bc31d0e6d1b3624286cd06dd1d260048e4c8ddf0cc439b46cd890a16e423342ab8b8e425c52382ab16e22dfa1e1c4c9068d02364ff83c3011919360008a0e805b00b452442e38caa123c232410f85c6043a2f4c22d0bd219321d2c3a514550bf6302915282830bf40a046bd8aae112404244e185d2138221fc4f7055a1b52046c43f01191a9e7578f4f039a327a25ec65b097a11a2351cd1113563b9233dc2e5061e011a29cc17d02f608d429c82928c7f10748da83828c7b284413e8253066e032a317c5b716e918b6221808488c3118434945ed8afe133a2f5c57f0195178e220804e82a327d40a845b38c0a42b22d8c7cd1e7611dc6d445ad8cf63d0a2d5c7cb0f1e03ba2d3cdc50d3a37b22cfc1cd18ed164e0a281008af338342a3cc57039a38ba046c21b01190bce24683ba807b00f4009404181ba02e402082f313d514c600090d081ff2714262810301fe0ac228dc1cd02d90e6e89391e1098608cc1cd8575083229d428d80848a0315e42bf82b085ab1c6415e81eb05a9126606e80cc86cb0af416a41ab834e06ac023434186ca0d041c044918cb2181c366445388820e841b5441b8af60dac2208346883311942d5846887ab195424583ba86f7316c00e8cf4842b0d3c8bb81b914ee020e1cf801680cb441411e403b810604cc1fb858300da111c2c2815123320cc418b8311013e2a0c06e84a907aa00ec0108593017202ec10a8423010a08fc235834506821264261837b031e1bf400c819121b624640328e571232396c73483ed8a1a41e2032c3ed00ca1a8c763406595d6116c40c88170ed242140b58cff1cf607a403243ed9ed22bac7b091d51e710f56884844723be108a1e4c009000a345a1e3c60b048d0eee1dd8464878b147404242bb847a08e42a482e5008d04e62dc91e1098604e2016c02d05750eee016879a877300b44364379805a17b21a3c02d0ffd0d160168a50868300b450c433d805a0f1219dc02d07750cde0168a3e866b00b420d4295805a0a52199c02d13310bfe01682fe85bf00b424842d3805a2742161c02d13cd0a4e0168772801f00b40074233805a0f520ebc02d068d05c6016833c82df00b41614163805a0cd20b0c02d05bd057e01681d681af00b406b4085805a0212023c02d008d05760038cf8827300b488f857514ea11942a38336814b180428680a482070a044de40e587fe2402068c25b13a502260c8815a80c707343a9815a80bb0abc11f89ce80af421455a403188ea26ba017c5fd10b500b60318293006200b400e8a4302c6057c0318057005a014c1e98031003a16c42cf802f0b5a05741698161019a12a4149805d17162dbc59b800717221d5c5718b9880bb058c0af806300ae00b402983d3006200742d8859f005e16b40ae82d302c20334254829301121d5c004805c811304e40028b3115c62d12016c02d164d00c6884803080ff11d4592403182c2057406680310b5a) (ReplayFast.packedGroup 6 0xc47b440f986c60d4430486530b860ccc47b891d06c20e6420a837f20ca21ec1c884e709520e1417f8db319ba36444ff8ded000a36944d7846b0c420dfc14c838507a611241fa855d228609d411f8a2f01f10d8619984150ee60d8439f426f8c1210541bf839109ce2a1c19983510c120d8c32985c3027221ec17f826f147e073400281e11cfd09be1a8860906c6194c2e18333082a0dfc1c2839906b61fd43d787ef0ec6199426e813910f6419429690591c1a450c56386c9047e0644710818d03f61cec1374399882a0dfc1a8836320ca182432985c3066621ec0ed88f70cca0e44273891d0a5a0bfc1cc8917078a161428e83cb0abe04e436c867d1e7e371469781cd021a24f4030896086c710545dc8362878b02141fa857307950d8e20a837f0722139c304858d0c7627541b1891707961cb41e2463b882a0dfc1c884e7123a18ec3b990d90e7d18ee20a837f0b1a0a641c884a9070a24743048a990b4e18ec1ad87ed0fe2406c4be902e8c77169c7d58fb71f663ee431d89328fdb0d6c3f688892032404c31dc867108618ea54cc41506fe0e442738609150f0f4c310ca870795169e2d386211f5611dc7db462188ea1882543c5250a3a2a1a48ec415123a18241bf83cb0a3a14941c884e7150f0e6404247118e2231721dcc3b9026d247620a833306fe0e442738449072e0d8448e808514ef157c53c436186fe0d8453b4a7d800a34aa53bc37f0892155c1fa4a318c1228c41c849d78ac626f60e687af0eaa2a9a161c27d0585269e1af91470fde08fc8268b09042523ce12d89ce91df05b48a387ad08d641c48bd84308943442c250836a906b001461946b5818601e2275ca7709d513be27787468b23164435a47df8fbe2daa3ffc0051859156e06e855a8fbf0dfc884856900d61a82122c281048915b6239856c8f7b16e42db82c10df11c2e0c8870a8f770fdc3ca47418012328a388c00518511bf63908a5a81e703742b480190456019c0de832f054603cc05c455b817e02e44eb855a8d7b17fc64142458fbe091441a458f84b645c209cc58f0272163c64f81e118ee16ec2db8cb9000a30dc1239125195a315c8b4860519050a862dc84670b8a08ec35e82a08b1f07844de4221849e09ba09cc139193d01a600c801300d208842c742f18cc208f438086fd0c0e269a160c71105e20b02387c4af11dd069e0d388f28e1b10044f9470b86b21ffa339c7210b6903de2dd85b904ae02fc11d80f7017119be239837485bb19cc33782dd0e191ab63a087430cdd137626e8a7d0f79199e1c28b6a89bb1374387870b150e1bd433386790b76415435683d915221eec54c87f320e20d6c1b9824895331eb43e5815b152b2a5440c4a9187b218142c3843903221f2c0c581e31031137654386f50cf216ec00487bb20aa1ab41ec870b0c0a10e454384dd0de9161e30283d90b0e056a543ca7d0f261ef253ec00503c21c3a356ccc70b8a330a0f0c27d03c1194623a850f214904ae0958555090d0a863318465137e03e415086ad0ca10a2e2dd85b902a60a041454a45948a08e253dc2a30cf529de14e82a3137d29d60d5818a94e716e414f82a50471268600f89a0811f012c02681c7011d29c620181ed21690aee35f91c483c3264c2dc81e105751cee20a873a8787120c1e1428b8e520a4415a828b0d6909be160868f04de011a535c999008e0934138868e8b43002474044eb8376011a056cb65095202b209fc5a109d6073c09f4a69800a353a056c4770159248e1548922884f15ec0cd842694c713345b24a198c0618147d346df94c63a6a36cca190dbd18ae31586d894cf11dc7d14a638b9a3e8a52fc3bd22d1294660786d89497143c36c4311862201e2524c3d3061528662e68fb6935b26b450c8d0c935b26b40f481ed1df51a4e28b80848d1b1a3434984ef2359291e26691bd093203742c18150948b252411e4a438c8a17ba3a6c57b0e99290610e82210b5d19fe11d88fd14950f0e5b2839703360f0a145c67f0b21036614580d881471804051488b8c02222a510c2252279120e1cb8482938f19744e347578cc21d5a19dc575067527ce30089f280db160c03647f7804e1fda3b9c65f0ee5201e2e388068de3110c51046bd85d61bc2276c4ed0d791dbe2b187550edd1b0e13e80ce8a7314e42dc86c2804326141a88003002a00848d44a3f9a3e28de68181cd186d28d62bd857d0c7128c62bd857d0c6128b6222863894571ca43ed4a298012375a513c1cd01cd12de2bd8085096e108250cca191a61289600580ca943b13ac0654a1983d6345250bc4eb09ce005250ac605145104b606e812c882301ec20f8410942311d43f54a0f8636080a506c3a306d528066a28d2f07b230da4ffcd91039a31224dec00918ed1f960048fe682e305c483b44b189621f92208c4110109268e18e830f0df5217e2be885e931f0c3c0074541880e1502492c48d0cc60eea343c98f0a4602120a0c3a7010e13c400a41358502040c2628135028114ee4d1827f1379050633186ba823b0d3c140865d020605042e1406584fa008c0a2853b023a0194162804711e607cc1158078823b047415f8100849f093c12a804689a714ac8cb8a59059644dc34391790dfa0c6430384d30d811f9e12d848f017d1cfe305852707950bfe01282fe8e431fcc40f83288b57045c15e85aa8daf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c32b82c30b85245e0f0841a920f16d41f6881f1822360a47ec47712d908b61168a0887670ecc47bc27f014d136e2fe88fc8767123c47b8e3f1cae029c43783b31ce6395c28686010b6a41e440f837723950ece36c84af0b6a1fac8ea881f08ea472c6c187d71ce101161c384db0766011247ec3ff12fe0dd422b907891ef3934313c48f1cae21bc36c85dd1cd1088e20183ec835f06bc6138223073e2ee42e286270be123be023889584a608d2437c51d014d21b64f38784891f123c72d451d8cc209f428e48598a324312247c9d1014d0a8612d848f054120de437818e902f158c3f4d04f0f5e1d26157816b0e7708fc11a443d87b2073482481c3087a23ba375c27d09111ade30086eb08111336239850d0c02211440b890710d9029e0538e2086fb1f043aa837d0385029e053874889470ffc1f6449b8b96126c12d916111e50d6e5928b8707a611ac1b440a7814e298c1ad440b8aee102a108c6b704210c9e3f48cf4814f0d6c25180a71cae39a43a4832707d9128e72d835b0cb61cea08ec65d050213348dd84a302391fa682a8c5a8e5b421484840a7814e38fa2bcc193106d029e3a480a71c1a395c72f81930e5a20ec84281690af200144cd8cee8d6f133414086b70239153e11f8152814f153c3a4835b1cae1cb405380051cca11cc8a98cef07b2266c62b473f933e2d8a2a7c54f1cb516460a982810b22271a2a7c54f0e910a4626282908a9f0d6c32c854e814f0d3c83280a686df41f41b7435b86b63882199c33306dd03ce11580f28aff11ac60340f3822a2a0c2bf80f28d67172c20d454787fe27ca1adce670a8e38341ad8e570d661cb47328e5f0f82064c3d78833156a0e140c98e2f1af600148d780dd19de073c62b46b38b961d2420dcb65072e106c1bf454786b6114c3a444638f8642521b3c36703ad0d6e1ad8e3e80cf08fc033435b8a8e395c231835b1c4a1cfc739850d0c0238942da9071076e31644cd86b286b7151c2318e5706b6389c30087230bba38623ccc3ed07ee459c8e5435b8a8e118c1ad8e570f323934391c60110b10d6e3f4854708c6395c44a8e690c02143441d90870b6a4214833881d20e20edc72f819302d2071c47b838506b60f4c002872291ef22241c0443987b210e244ace571cd21804843881d09bd222625491ca89bf137c8e547e98a8e118c22a8e571c06384c45586010fd2381c42cc4af23911fa670986010b6a41c41db8c4f13361fa2425c3d922a5130e1ec878488c7395c2a38e211cb61b6471787490b6a41c489384c307ee0e04204838509f2473423584628f33002472a46d98c02181471b469389f21b622a3ce3f0d26383472b8e5f1c421cb43e085b50f5e064c0048169000a071c2a3802b1c9a1e6421c47f187b241bc8c691528fdb33b482a8c52887b08fc21e473b8a9e1d22349c6930e7638fa3f3c00519d51cee39d8e668e7f0024729473b9cae1cec39f87491c32388c70a87c5895e18148ea473f9cca1cb4339473b9cae3884717872d000a1d242da834f20ca10e473183d307b2039c0e387228d27388434987488e6f11ac27c8430866b0cd41c0472d8c0a38ba377c38516c51b6625482b08d9b197c2a746b3800a33ca349c2331cb51a1e0658895019d19f62e682c8844343bc110427f8cba09fc522465388e61faa30dc191031606340f182690c35131e0a5807886fb0abc0814347847e274a021c5cb069a0374001849b06de29e405f82ef0085066e1cb819a848b037c250419b8702066c263834684231334122811c829b173c23f80fd069a053400140cd8b520fc2039c5cf072e03f423f84a109720504278837d007e089c06680730421193e12b8041162118ee1cb84c8845f00fc2b44215813206ec009408383722ee410a915f010601ac117422b8ad208ac5b544c98ad22dac264822b845618b614e81bc899344245418115099203ca310c5d9109645f201dc115007615a22f5c27d163d139e12b855e85230ac43a381350502271414884e68b1345f4532816a813b037404e4585962a011a19ac33506fd1606331854f8986153a29bc5372345157e4df88fd04250f062e283c087eb13348de8a4700e612621d3c4af15090e460c8883283570e9c1c84189941a0fd2034ca33034e06ac001804703120a94034412f83da4232021c55f008604ba259c65f08c9118e26184628293052403d433589660cd22aec5810e6514b60028d268a3f33cc2008e5882a30544066451d85b225248764517a1ae2112280c4730f89139e28091a288171acc32786ba80432d741cb8b650816031c01044bb897612340b08368897712342f5836e83df12ec0f781ed1dc512ee68781eb1a31106628b86cc82e3121425d81710d0e10641be44e59aa6355c38c8d54889f04342d544159fb60af472443f589ca25ea1e5ccb9039a3b1a1c9c225150104fe27384e5027d0d9e1c9836708822f821e2c58901810e6682c8dce87230e8c042436186c2121439f862d06d50d8e3e5876520b10d861f389f886670f4c051430181ba1f9a137c2bd0665019e11c85c1046a0374001811501f6019c00a40318c121054018837f0602447c264826f089e2ee44b386ef122d0cce301851110b10bfe1338238853308f4172823884df00c420a86090c6a18c4518873681f3147c349403186c20e6420a837f072212a41c280f904de) (ReplayFast.packedGroup 6 0x75c27c87650072041a0ecc0910596008c5b183ad075605144f2864d043244ba098c2cb14b2008c0a2813105de44ba0b8d13714b20a6c13c809280ff002403f412b848a422203fc12b045a18f403f80a7033a197c0b885c70de608cc1a68c0720aa0f5423582a10556076465086a91fd50aae20283d3069a41540b881eb0556327c19ac1cd06c62062155c5c70cbe0bcc0b88355144e1712150cc0708d60f542e386f30cbe0bcc0b8835512fe31ec42c8f530bfa043412180af048b1de484342338b8e0d547a4881508c108b6004863d014e067403f812b0b8e0d34229840520aa3d2c1e98c9b039a415464d88771faa20343e5876505c60e620ebc7cb0f5a23ea095c00900fe0674095823310e62ee41cf8b811f56103c32f83350982075c28c84870ab20914116862e848b1be442f870084673e44095c2ab025608cc5dc83f7033a266c439807f127609141e581db101e1f8412442459276470463f41db8f5e1d54501412b8c7a067403f82ab12f604ac1a99055048a327a095c35320aa029c63d82a107b204343ec82e31ea604ac35381db07de257a4bdc07f1fa5242602589090b5d0916122873710090a8617182a092e718143f842ab80fe18f44bd863d033a25cc31e807f033a0aac07381cd0f871f0c7e342ab9fea197c155497b9eb208cc7a4497390e63f1a43cc6450ed11d8625789728b8b36f45198c4080ff067403f82e38cc2037434a8a6b03760254009407f80120b8c03f85c50c0a18f4053857f0c0a1d847c842e380fe18f405385c5033a0024171897d102b3e2c1a685c71466101443b8c9907a63f240e69059159a2032252c475094901fe31e80a70b8a01fc004850f0c0a250c30287611ba5201630283b7100a203c842875506b501fe004863d033a01fc3b587c3933632b23b5c63d1f8d01fe0e68fc717722e0420e84a90fc601fc366c0e71bc5171631e80a7033a1b342e2876a8d430f6485345c58b8a002435088071e7d1a8679b834d0b8e1f0a2e2c0090a1e171440a8f7908e6429c1ec821502721a8240ac50f1ea6429c1ec821518f517162e28f4f152e1e048b4476b8ed63ce4403852a8ed714ac1a788150bf21f8c3b58383157a3d842548385136120561a785b50e423d8482a86d88d9b36cc2b3863d014e067436688150b8e3cfa40ac63d014e002440a8a970fc61d8240ac63d033a029c3668f37069a1f0e43b8f510bfa15fe2bf8bcd06151b362878475214a0f6400486cd1e9e1e864cd81388d9b3d3c350ca970fc642622b3c63d1eb914ae0048f4889bb44247a444619f861e6c6e641d99faa26ac6ea4181839a18143e091af0eaa06040ec445b8fe6207c1af835d08b6118422e44d390a6458c43c448ba2123732230c5610a7a135421a8514873715a43508b6a854336ac6d7865f073506760ce863d0542029c52c823f000a0ef42b38d58878311d43d042f58c0e196439482f50df50bc68358248833b002417880050c7a0a8405382c11aa218f41de86610c0e2db42e98d3d1a5e2a5c1e084dd033a11cc500915285e300240028d1f0c7a0a840538d5f14b208fc2318c3710e234f2160d1870a56134c16582c105e100be1ff802e85c737342298dbe8543002424540a981520b8c15088f304b61182245c00512f61b3469e43958d1e08f411f82af02d61f0c0e243678c0a0712155c39b1f9105c632f8b6d0b8e20541ca860706ce122c24082ab02e2192482586fe933f181c3948a2d0ed121666d584531b51135e32f88588937198424d84d6845f10141d4822e8e2b111421145918f3e164237dc7290cb2181c24885538df6154c38a497f9ea2114c7a0497d88a63e7a4bdc00912f503ce079800292f725ec47642158cc2037434a821514d525ee31e80051a8a25ec69e448388fe120c07e497b8c7a297a4b0ca971ff924f687a823a8f9f42ac3e7448388d629220cdc4830335248e0028d448ea3090c3a8490788ea11cc6f240d19332034247dc60506b50e760738fe282c70e740b148f7800a33ea477ccfd00623412437ce8700623a42400c28b0569115e239896c878b11ac22b83c48e4b198413d82c704791c36293865f219115f62be88fa8c7b002431e4589847e162225cc4b901be054231ec6890e1a18f41e38031000a28dc0738d5e8e1b18f41e3892c8db3266412d89de8c7b26142474627870a45f22d2c54f08c515e62ff85788a3f001469d44638bfe0734231816c891f001469e436f88d60dba1d9c7250fb90dee23a884a86b707340e1816d06670abc11f88628587078c0acc2d902b226e2122c605039a0f644d34011802209120fec6d521e20a9c11c40b5872e2d941bf84a907ee0d6a053c8f710de029c72b8627091e0b0c05a8e111c6a394c7398e6f0a1a128c7368e5704fa27740c7818d132620040f181910a3e1a1c31590b51246360415788ee816b395c1d980a7127a1b6413e818f031a06444b080b5066612bc0fe85b5120e207c1ff8401151a35f44008cce866720a46bb862b1ca102d613e818d0322063c0f181e1151e169482791af055e001c11a837b0c7a02d419941fd9ce21c342a38cf103fa39aa2d2c27d031a06440c781e3102e393c40085a492cf09f452249619c5638dc386854719d207f4718493d9cae029c7038e130e1a151c6738e0f126709f4400491d832247a22e1c96d1c950b0e1d9834d014e)) (q (ReplayFast.packedGroup 6 0x422464f403580123f0a007c00901da003c2c08f4f006a061c1a9819d0073415464f403580fe3f72007c0ed01e608cc0078035033a01c401c87a1152d00e64cd8cba801f00d40ce863d001e029c011824502e200e47c6400f806a01fc7e88193033a18f400780ad1936415433080dd01221a540098a6b00fa08941fb87871415003e0718fd1032618140bf80ad1936007451980911212071c3e382af10c643b414d82791442003c5b1875b0eba418a079c0ed0bfa03cc0c9827305420cce2c08f4e854303cc0c980ed0bfa08cc139c66103d60e5413481850f621ed4842904d02d60ccc8204233806a3da2079c07f01e616047ee40f380fe00d480940ed81da16043b540ed806a18f47f9408197ba0202068c50f019f0dbc84c4095814e024e0119108806b002401a40718c0a03b201ac035012601c403f82110c7a067403f80950c0a19641a6807f033a28cc081828110020abc0678193072a1f1c0f581cd1941033e03f8c9d0b4a3f7a04ac211069a28cc4008c990b4a3f22038c09300fe084431e807f012601c401a834d1e9a054c4008193047e1f3c7a84093806a024c04a80d101e6067431e80cf046618f40ce80a10542029c06781870ea20d5433c8a9700fe40940f58bc3066903ce0ce863d019e03cc0c38233833a28cc302906f02722f0a0c3c193015903ce0ce8a3300fe05fc0c0863b188d03b641f883b209a42141ad40d180fe06745198fdd0326327c056c605235d025604a8f4f0c7a067405082a1014e45a41cb8abd0f01025604a817f00fe18ec6d94095869a01fc0ce817f1b563d547a6899920aa126c0c991251ea603cc06e83850b12274a049c035033a159c04980a1146604c40ce876b1466024c31e807f014e025465681cd0d9215e43d6876520b20f4c1cb847f157a172c0569008812b28cc6558a271ffa0e5c55e4093812602540ce8a330c7a01fc0bf863b1885025603f819d0c7a07340bf83970c762af43664093869a01fc0ce863d02fe37347e68fc520aa126c0c98c991f961b243d388430c4e03ca01ac0350c7a3cfc0688f9e80e308447a440358126067431e8095030e00d406784a4806b02540ce8035133618f465640358c7a01fc050819d00560734073839f039a11d402a810d149a08fc121868f10c609a4157823303261b2403887a70f5a0e141c5838d20861d943c78abd030a00d482c909d01da300c0f383df0a0a0822119c6f50731061e04a819d0ed6181423a863d2132033e27c850f22e6029a04ac19d1e9e159c04a899b1905025623a80a1033a18f401583d9214a143c1cf4093868e024c04a807f019e0844302807f033a18f47c781930aca040c05382af0a1e1f1c0e683ef1915033e1088f36812b024c1a3807f033a025406780d18c0a06747c8834f224a103a067c07f033a05fc79b8f3d1e8a064c79e899b069e266406e84c9224a03444e983850b123d0a04acda91b8618140c991af030d024e049834706c6033c03f82110aca01fc0ce863d014e143c0c086050cb209cc4cc8725008e0a040a9879f047e02540c99091072a42b43d681e3194641c44309062812b327404a80dd1506007400181cf00261bc403e40cf80fe067431e82110cb209cc4cc8725008e1a5c11980dd050202540538015019e1e7c2878385095226a47a9436380fe0d8c03f819d0c7a08442b280a70a1e06041f78c4086c708446d54093868e024c1b14219832646ba049c07f033a024c1d5802314b20b2c11f825b075a181410c9109193a329422b8ca2875b008c884821918f50eae04983ab0c0a0eb4207c63d07eb45a405343ad8c0a18f4053850f033a42b41d683ef8c0a41bc3e083cb87a617840ed43ad8db2328a1d5c09300fe06740bf8f4f1336321c64084c90db2064c1c286211909024e0ce83ab004600e404943ab87b218f4053850f214e18f4053850f100a00ac36c8f7886c70d1c1b1819d1ba6266c6244363833a18f40158363073f04c4053436387b2143c86e906e868f01fc0ce863d068e3e747c58f391b7e064c4cd8c8d02b607343d3857910863e8454b8abd109e0e147d2917d1f4601bc36c434780fe067431e8347073e159405383ab06c60eb432c8fc50796064c14085ff03d60e521d5c0e307560eb41e5c6591f920a0439485908757038c1d583ad87ea44221d5c5a51e910e7e1088dcc868f01fc0ce863d068e029c011839f09160b2c10c910919310e7e011802b026213740e68a59047e096c0b687ab108e44247e68fc514ba3f2a1a3c19d0c7a37841a387c286c7137400e8c7c868f038c1a38363005601fc36c85d086c700ac03f863d02fe19844cc836307321b243d687ab0fe6211c1cf8a971f9a037436c89d31f9608fc52e439f9f92132436c83850bb240221ccc9611f890d8e26e85311ebd0d1e015807f0c7a0d8c3f9834686c718f406e802b13320d8c4e98001047e118c26e4363933200ac03f863d02fe037436c80f313a60e1411f85d908c63d821a3c7ad14b63d6c4cc909101ba0d1a171c0091f150aae0e683d9228d0a865198130848b008c5474233a26e0a047aa422d8e4232c210cc14513410766239914682e3326c0b88fd483af08fc52c4093a2123d3a01cc1cd05960f6401c407f833a0b8c0ce809300fd061e6de899b187d024e89b8a590536008c0a282790262024c889809103b2061c03c4039900a) (ReplayFast.packedGroup 6 0x29c088824f023a0af42568e810d320d02127cd991d4e11d418583d9133631ba088c3b11156029c76a8a63057a093c16a8b890222365a127cd851d0228cc485824f18b9084637e83bf0e6e08444c28e8884231b6c38e832a823b0474108432b8e3e0cac39284ad1ade250c702432b9b323b14753847506551c7e74186990efa380a38ec6db14c61c7438f8725130a029c16a8ec28e4b1444706471f9d02226c701471d930a3b12195c32b112d0efe36283bf07621cdc36d83f50dfb024c36d43bf877e1b1613e8aaf233615244fb8234877f1b6c1df846f84fe05547628e891d86029c455871907f305d41b243bf82aa3a2412286fd03a3195c4b34155848e16f44b341118a1a07ac15e847d06ca074453887cb0e3e1c741fc878f103e03bc07889e9022211bc0aa43418d8a27a2010c9d5130a0e5c30583c307020dfc2dc857b22120efc0108341031e268c8cd4585803a161237ece9b0dfa3b02371c02522111b7684e90d512151b6e0178eae8d8b206c861890a8d6f001466846999b0a11d473b468f927239d2034c3870bfa01a22d0c513126d159e8898c64862714343628b77213100be768802f1d1d09be1a99140805f00bc3a24069926e13e4189402f805e09bc034835320aa0ffc2b38c6689271c6428986b6805f00bc74f4313a39e119a137c74d0dc62744034424fa1aa4272110c2e9059901a60348ed082bb33dc82a8c5c80d301a476340fb8bfa1faa034c02f00d2136c74f4069805e01a474d8e890dc617fc13e84891d76296c3f9868312d23b043cf8d8c80d301a4003898519f101a61b8806904fe1d0a034c02f00d21cf41a88885130a09f40ae8003150603ec2548007155a09ba103c24f143d05762ff89690d3101a6003898519f500be768802f02ba3a2c00480691ce905763a6802f1d1217f41ff815d014e1e8c74a827f12e90576017824502b900be39e802f00d30f54331834d05b209f40f08299124a099c197833f0f5201a4103402f8d1e1d3401786db07fe088413f8ecb09260dc410483130db9124e330876a8627363c0538a3318ca043413e827f1d960d3416c823d053201a409490ef06263b3445581730e322692104c27d04fe0822110c2450db900be1108493014e00bc287880b0f1a1684004828102060abc53880f119ee04cc51981150eb631722d0c5ff07fe1e8c2d04493869a44943ae422187fe17fc1b88775014e00bc3d1880b0f1a09fc13e80071a1228cc0d38c6d04421d94104c209022a2a0c24985ec8443143c528909d1db608843924775869a000c011827f1556001c68485471a151dae0538ecd11561c6435bc2bd0d6d1d9613f83ff1b2e151c3d18d991556029a347c74d0dc63ae42ff834d0c5209fc13e8ebb1d8612bc3b28ec10b6a1afc40f82d7000e30447628cff1b1a266434790ef00d11d9675c827f1d8612bc13e834d0cae287c14c823d055e001c67f912500d243bc76288ab12291d7600490ca8eb742746c24043a24a010a3a8c34d228109be6738d0b098a09ba245c48b04791d364c287448e873abc39ec0091cfd1cde39b8ed90bfe3a5a39bc6030bf63a421e7d087103a11d4527915313d213e41e983cf1c0d03261a8914101911c9676e82bd1c211c4682685428e0307ac3cb46f98502215a37ac0091d5d131668587191a1104d633184c5026a11a2379c81f0f311b66239884a8d9b053464b428d851a03c2364c34f0006008c491439b87360dfa22bc0dd1b5902d630280b4884f0e5c2c08b65084e0dfa132c26508ad1aa60028c348d2f444c05343c18fe60f0233fc005001e340a1e0c7110782334233cc3d90c0a16d43ca87f307ee29bc475465d87b2028a326c403111518ee28683d920d24564052462f869e444c65c414d8f8246bc3aa8a9480e7053403946279ec2180c807461ba3aa3c5203ac39707020dfc547807500d6063c06380b28bc300742a885550ee917460f485428b8b18042fe902080c3421c83c878d00c203c22d4c791128d16961cc8cbc8b2318147b445898a260af484e4585a09e41e40f1873c8acf0f643ca455d8bfe180c50c80311f79156647c8031123514de1ec91530e6e41ba21ec60508790eae1d5894c8a63252c2ae911e8a331814301901087df0fbc7ad44dd875a3a2226cc7cd1ec113260d881788983181447f408183c60fdc04044b987b21b1a256c2bd20b5068682790870f1a017c078419f8342067a156c2ad136a1b4c0da8018894b13cc2f7449b800a34a2245c2390532099c19782cc890f0ac429b874688c7181479f446187ee074201fc34f072e11fc0598003089a00fc8d44457818210660bd89e302f9103e30286011e8d0fbe3008f7487cf0abc82d43df8c023e221d6c6011da90e7e1d8839e875717f43008ed8873f18044ad419f833e16120fac04703ea29d21ccc3d90f490bf61ec82fc872b20fc48886bf0e320b5c30d84a9232245f21c5c5cf08350dbe1ec827281070d3c041800286c312041b040bd8e8602f21b1c59909710d6e12184d8868f0ce452042918cba19fa09fc5a9027d03fe07f8290866b0f9c20c42a188861d32139c60110e908ce10f8a7a80db111c036400f82ca003a104c27d095905560aa8208833b144c44c4171a2263332079c0f3069e18f40b88187a24a029a0b8c82f015903ce00480ed801e3aba056c00f1d8d01fe330893c80e3))) (q (q (ReplayFast.packedGroup 6 0x64403190ad1ec1018e15e854300c608b43e54155837a05d2099c0cf0eda26141d58065014e45a403280cf0eda26141a040cf926609fc032898500ea057406789130422029c28881df02aa09ac489813283bf244c13f870f03be09ac48983fe842301d40ae8065019e261448980a70422253c85687d71fdd0846108826b122609fc1114365897231ea0aacf551ea2243485682af11e63d4a067c737005e381c75b8511215a09f43cf8eb280eb019413f80cf13361db40aa80a712260d9403a89cb077e45a479c8fa51f42323415e837e877f244c7d386cd1e8d0d9603280cf02aa0d943b6891307e90d9606781550eda01941a0c46f1d7d033e0328985077e029c499827f1226033c1a083651f163cdc7c9819d1f2d0d9613f81a706ca41541ff436586ca3ce21a0cf991f4e3ef44a88fc0819f244c13f8a3307f214440998341019e3d221a0c70f03bf3d8c2518f808267144413f82bd07fe0d0409988f1194904ce099819d194104ce15e8511110e1f2c3c7881f01e2077c09984a911050ffe13f83ff05aa1c3c2518cca87ff0af438788f119650fe648983f9044608421fccfcf12a6033e0f080ce84470fe4287876104450fe665a83c1923a46ba1dfc065130a09fc45583bf1266029c13f802f1d623a1c75a819d1d510efe7628edd1d6e0eb4412437f910e475c48543659e82151c7a242d5857a221c16a87ca80cb01940ae432b930a2482185c603039a1f043d7875515bd093e2e28ff90bf63fd20fccf6b121a3dba0f9c02f1d5505d64898f65196a275c80540a587b202920aec15d0eda05d413f81550a6207cc6f98daf1bde37c46ee8093014e05cc0c541f382ba1db40ba8929049e3a2c557827d03f207cc0c682070322188c7b6424f82ba1db40aa817512520c2c8108093049e029a185c15d0eda05d4494830b0041062e28982bd0e32124c4a283f70c2e078c1bf8afd0bd2062a12ac14d198105d60ae876d02aa09540538175065606f46d6432b84fe13048b48de71bc637a438c851107f105d60ae815504aa029c3b68175065606f447f8f650a2218440e88f608657029c3b684c122d20cac15e851104fe2abc13e81f903c607cc0c682070a8606443e4862b10fe4034485900886570c2c8054255812605720dec90522d105d60ae876d00421cdc7488ed902aa3afc04980a7128e1d540ba854282bb09fc4c2815d04aa3f6c7a58fd9037a029c4a782bd121a24cc7ea4255930a05744aa832b1e9206f4053817312663d5c2868f551b563d4438c89630c223cdc7a98a330cae31ec08686dd055e273c11e825504ee04a439a89a4865724cc4c2815d1d5e0cac0de80a7129e0af42f382bd01d20d0415e896306ca24346508a331f250d966528a331f2d0d067e4890d1f990cae4c2815d12aa3abc7f68fcf1bb606f44a786111fde195c13e82d9047a0a6411f82af059a03ac0a58585194d057613f815c85ab41c440f8713120108467b289711f0505760de898502ba029c1088f591ee216844998f6a842326140de815d014e24840b9821105aa24cc19582bd0a260d041b282ff1be203a465f43659bde03a465d4341a0aa007404888cd011e1524110432ba0420c2e13e818f031a078c0c8881685ff0ffc24942d59ff2093e15e827d106d05760de898502ba029c499824f120a1d847c084a31f11093e7b18f6511fe1c3a0aec933130a06f410884c102ba029c2878761049e128c6fe80e9199609ae0d39054849f143c111c9372061057672b815d2022379c288861103a240320aec70f201637a413e81e1091205745198563196a1fac3b381cd08d6455482c4211926600ba0ded125034f17044b3415d9ffe40447d38de9095e27ba088c5510a5d03ce048801281d3073422740db894a17c2057c1a7008d01ae4dd8430804300842c0860f0db50086763806b0042183c06d86db069e02bc07485fd01e6361c0888c5f20aa24e2088c37b1d0903ce079860f0db6036c010806b015e03a42fe817f069e04440028cd108ea296c84c83c10a1e1a5a088c0f300d623dc05740f38c1e1b6c06d806b015e008407980e99d123a6c4468d8d08ea07ac2ff8661069e41546318131014e421c8468779055e214484440af8c1e1b6c06d802100d602bc07485fd069e044473b86991b0a33dc201877f1096029c8898c5c81d302bc02a85fd069e147473b869910960572057c51d1cf500fe01f84f1094101ae30786db0042109c30786db0222036c3308a8f08a60e5c5b2841b06fe172c035826b01660aa40de80c706720bfa010c60f01b6198436d88850c7a0f1c010811119ee39d473e8e031b0a1a640f685ff0ac64264827877b01d20abc42880ae8223183c28e80da8043183c06d863d1cfe183c36d802101b73b1c1df81110d1e08441df81110e6e088c4c186db05aa036a111c24f0db60efc088821104460b5600281eb19ce14441b2871713921312127c6db077e0444108898104473a0c7018cf7057a14440f68945049d084608883bf04220b5474b822319f10b5616a830b0d6e2604002896319f50c2e74186990c9a33da16ac0b50db5093e5318e8081b71a6473b8cf703da047474080db164a47341fb889084230efc0888211110a2232108c8851cf504461df87370db61bf410883b1014e22ac0888d871d2e093c4b18e84849f361c3088e930b96120a088c3b11156) (ReplayFast.packedGroup 6 0xe7a06ac00704fe05340b881a101aa14741118fe703521bcc13e8aaf031a078c0b541a984fa2abc1e1818d03c61c840b5c19102d503560d08171029a088c28e827f05b63d5413e89dd02ce081c26680d4834305c40a6808903421474170834f04fe0efc808827d148a2aec32b81cd035232cc4ac8696835309fc80641a182e2022413f8f6282e3001c0a6808904461474108817112aa068413e8a45157617040e684272226329a0d0c1a9014e09f44ee8167031a063c103819103c605ac40f86ed034106a62138fce82e307440a680890a3a08440d4825502e211cc13e8aaf031a078c0c8836682e32a440b84367871205ae3d687cb02d60f7c1b34171869e109c0b842558c0a0fd20d4c211029a0224111851d079a074412a87210f5a1f2c13e8aaf031a078c0c88ab502d606a411f8603078106a613e818d03220d3c6f481a922260e6c7ff43cd84220534044851d014e0f340e88254879b1c843d687cb04fa2abc0c681e30d0e06442a18ab501ba37a212ac427201d08460a680890446147412a89551e923d5c13e89dd02ce1434522818d031e081c2e081911ea611cc51d8c7b222608440534255829a0224111851d079a103405381d108ae1334390825510ca09f44ee827503ea297415f873a88af0d3c1358f870c76444c642440d88ae07442064457899a3df2206c26b22d10f360a68089044614747b2827d13ba059c557818d040e06447b08473081a115c6d683cd1569115e13e89dd02ce081c7b0818d03220d3c0d491131eb60e6e31083850735103605386870a2218ac22b42e184fe3f32044c0891aa2001c111808900623f4a161c5ff0586158a044c14d0446147404482e1081a116c231847308de180c183827d04fe12246ad446f84fe35b2231c27d04fe27740b382071ad1116e257845b0ada0e1c231860323a9118e3758d5c88b7109c227c1d11ad51036206827f1a4910361fc856d070e09f42448d1c87f309f44ee8167040e348a1e1c27d04fe27740b3820720650b86003808885b709fc7c442558dd63dd206ac27f1f09022628e82230c1200c40a680891a82345c301827d13ba059c1038d3f12b233b401382db006226f43448c2e81131474111814d05c2182401880d504aa11cc044860304fa063c0c68abb03c606440e683c3004e1fa416d43df847e0fe21e1c68918a502261d88bef17e6116c13e86890f5a06340448ca684ab00c412a860304fa27740b38abb040e07343448ca284ab07447f740d58062095423980e301aa0af428889e90e4e206c02f871081ab09f40c7818d0d0e064406a80dd0c4a376a12ac0310342195c0f08254834306847f742e18a3a088c0a6827d13ba059c0c6818f040e06440188f5308e63d5c3048351042238ac01382db05c21ebc2068169156a46ac0e38dab02361a9a108c0e30a221a1c315821085870b0c827439f87860632161c7af058506b63018672829b0534231851d1a6e09f40c7818d089e34520d4c27d13ba06b40d4414d829a0e7c0038d5087830fe40e2439f873e05321dfc51907bd0e7e13f839f000e0ef428e87c10f5e0f041df439f800e0e7c23743bf814e2a4c1df43c18e36352c3878d4c835306a41e0804687bf0f7c7b1446f85f21f043d78689077f28fc1df4463800e0532213c60304fa06340c783c38322078c1e1414d829a3f4c13f814d044614742138f9904fa063c0c68f37089f078c0c886030785109e314827d03c227740b3818f031a081c0f18191084e25541e189551eae3d547a48f4d1ea6028c41983d3070a0daa213c27d0d121a9c7a78abb07ff255c7f4414d844600c40a6851d1242245c7d88f9b1e7625043d78aaf04fa078c0c6904f03221d221fcc2af04690f0615f8894829b053449a83c0878720ec82790850e910f060a6822300620d3c28e89171e72157441f904d155e09f40f186ab0a861a5c64641a18c060af428881a0829b088c018834f0a3a0f0448b8f47081e05348b48697192d0f0601889171f4d0efe48e8168875707841e14223955e09f4284875304461b121cfc1e10b190e564bb8e8e86ff0eb426e86031d890d8635e8cc486830e7c4ad85fb1a8d0cde19b8d210c06359a19bc5ff0bf6349a195c5911fe50bfe2318f9e85e71214293879d0afa0d82159c1f31a3d09ae1d8860509b109561a882b2849f16dc2de82f2845b144c84e4223866e0452108c0dd1b5507e61ec8f9083e717fc6af41df87b2319a0dec0211b25062e28980e882eb135c2cd80970ad1057614a80638a3a018a0aac605200904ce6d985ff1be9033e73185ff1c5d01d60108ea080cb191c50d406382ba0194031807513361db44c280cf049e029c13f81331ee23dac7ac8c7f1ede144c0aa8f6d11e60abc0fc41558d8e421c41e83d910d6210c79d8395100e3d9a099c27f0a62093c0b98155057a04cc0a68cbb031632fa099c24f0265055612782551ff1033e0328063130a029c0b980750eda3b347648eb904fe14c4765818b1d1501d603a806500c626140538933019e05547a58f6b0b423d620aac0cf065609ac15e827f02aa3f5464d894f06fe3f620aac2bd04fe04cc0ba8155110d05d665d82ff197d05563aa8940826723c465440cf86563dc413583c1198101d6031893303e5018e032815d00ea033c4cd876d130a029c099891302aa45a44cd8511155e09f40f1818d0f3e)) (q (ReplayFast.packedGroup 6 0xbd409c85c9073616d43f988eb20260e1c33c8fd28737028c01485b50fe600241af867908e63fba1b6cff302ca16d43f9881f0e7200a4803816508e617644f48707070e395c3648fc686d300ec0148223045624641388fab005200ec7dd850d0b7216dc01d83ed07ee095c11d82af209e416c43e81e316023ed2138c1650bc908ae79f8f691eba0bd40518f7c831b14342d9411f93ca008c0a28593023e06342974029805208ac14a824e845708ac014825704da0b1c4cc89bf04e21b5a170d0551a7108ae014858104560976004822e845700a42738581007616d43f9907100123f1c7c882f50cbe433a0fbc5811f2107ce1a9800520aa34f20c7c5811f8d05d63978174807b16040a140298052095c016818f05c100a61b6866104ae26648d089eb0472296415782c7007a0da4014899b130a03dc3f180c7070500a60148031000a07ca01ed1a1058e095c52c866104722664496899b130a0ae402389e104561f8c0fb863e8053095c88480290dae097453981b500790db60048f4f0cc2095c4f591a1058e0abc4cc836913221e4c247436984721f043aa81c3038e05dc14e81b1008d063e01d818e86cf3e6c0188fac86b721c472b4335869234aa17ac3d9027107fe16981788357196451541758aa61c0a09fc1ff098d03b639486590c0e43d417a817c815b17bc4c585f2810f197c864852109ae1234259870d035604fc0ba403b8076003c043879b0b9e160437a40878076003c043863d029a0d340769125014e0e5419a916901590cd631e800f1d7903b6043800901da00ea043c087007509ae00282b2845f26447a740bb83d624fa043c66104fd00ee1a6803b20aa09aa01dc03b045e12340438a61089202ec246835a845f00ec2c0817f0e8600ec246843101761d1c2b9826b230614d42aa80c1047e24942e389190b0208ba135c03b049f160418940bb807602ec19a824f06cd02ee01d8885066a123421886630176288c13580f8845f0024117436787d212ec440435b94ee0fc2135c3a307ca0da2117c83b0e5a3f72021c0090a3d006e2f9843f003500ee13580430076019e4c283128087010c01d81428087019c48c8043069a08bc8098193235e001465c82d5a0aa3542117c0431232019c1a6822f1ff608640028cad20aa3512117c919008600ec033834d045e08640028009007300e469e422f869a40a47ee83ed0802000c6ac802320aa397c16a8cc280cf08bc1d48405180e0db424b8067089a15a2117c34d045e000a1a2c0071e9d08ae7ae91691c5d00ee01d83970fbd00ee403817f069a444c1cb822b00762d721a0c6370c190c4e004848e85c300247e9427f84ae09fa16dc50d1435010e0a6834d22823b541bf814d069a44944558043069a053489280a717063b1c7478ebd1da60af441f83030d8e0fb4827878b08e211b4146427f92d608ea13ac0091fb509ae2e7834d04ae000c0be8041003e088a12ac7fd0705010e1a680428447095c20c89b6842300247e7420980123f2a103c5cf062507d60048fee83a343746f041a984d6189a064c0c901fd066e2c0819a834f018c73e41a18eda0042044c1650111018e0318010831f16042ad418d8ae612620a6c14d1a0505c623b830282cf180c0b5414d800a004473f407f859601fa06ac6a701cd019e1a283a50109004603389d10021019e044806701aa274468040d580ce022400381e113a23aac1118031155e2a5c0f18ecd06fe3a2c06a87971c1503560188e8b1d723a741a786790acd019e13f808900ce33ec06a8ce70112147413e8d0b19f2291430189590cae341a06ac08900ce088c67c8cfb1a122aac4ee827d1326342c10386031a0e11cc3f5808900ce33ec11189dd04fa264c1038d071556342c3078cfd11de133467f40678112088c03380071d6a00c4761814d13ba147413e83ad1326081c06a414d9d6a3a940188ec31556277413e8edd1326081c2668eda80cf001c22a80670446022428e816706fe277413e8275029a264c0fa84a9040e0afc11a825315122c920b3c08908aa019c28e837f044622ac4f8808906fe05364ee827d0d86264c541890f040e05c2033c0070a3a088c01886090022183c0448eb71d3221bc301827d13ba059c0c68489040e06447568eb310661afc1e783850a02019c6c5401180220224681401181120eac87583ab04460224008814d15560dfc13e89dd02ce0824103800702e33adc7548d8b1d6605ae2868610829b2214008c3ab044609f40f089dd02ce08240c6818f040e004434340d59d4a3b7470889591db502264e880d51aa2001c06a80890a3a3fcc0a68fdb04fa1804522818f1e96170455d81cd1936444c0f1816a829b074404480d50a3a3fcc80e817101aa0224490814d03422a4431741a1869e0e648898c7e82e32abc0f180d501122484053879704fa2abc34380d5011224840a68f6d035e3d9c06e883b06b636ba0b5c797014d046e08d8dce81ab05ac28e80d5029a05c40d0846f04fe1434300827d12c642b4671879f1ad106863918d270f8a113a0b8c16b01aa022428e8d4d04fa09fc6a58d19060a1aac3878c31014e069c889416b81aa14740b58d41084e345a0b5c14d0112035428e816b034218140b841a181aa14740d08d27029a02240b584cd07f1068604480d50a3a0d040a6816b02e31774339844e82d70c145578d1904fa) (q (ReplayFast.packedGroup 6 0x144472b85030cde34e409e8145004622da0eac03f006a0b8c07fc02901fe075451488ad0012376a0eac1f703ea07543a041f78c0a19bc0f2c475060626348a940ff805203fc0048dbc81ff03fc0b5c0091f2903fe23b830306d900d601a80ff006e247c014816b1be620fc82681e510e235e20f2c5d11336336a0b5c03f006a03fc0b580371336200a0b5c16b006e247c041834f006e444c2da87c103ca1e3c3f990710eaa408c60590151cba09cc48085430a260af423c83d70519079623d8037210e47348a9884707ae1ab4809838d0f821d542da90710f1e407472d8513057a2404146854281ff00d401b891f007e03fc7fb80370b4a3eba07fc03f006e00d448f80ff1f363fe401480371bba11ec1a791cd070a200c8928abd1cae12b47fa40ff806e00fc01a891f005200dc1a780ff03ca31146f983d90d8e35e489288f483cb11ec1a78037239a454c1c283d9000a33046199125157a31542568cba81ff0d3c01b8029191e37047d8883f0f16162471e8005224a34aa01ac03f006a00dc01480ff03c906de125881281ff00dc8bf8037123e03fc23d81b70372473400286ef1aa106de01b82750b16419c80989f51fa500d601b8035005200dc0db81e58012373a0dbc037007e45fc01b891f02d61f84309416b806e3eaa07fc037217d01ce2e4824b036e05ea01fc02d007e01cc004838b1e9101ce2e7841b00e600fc004802912aa03fa095c6111ea503fe6d58f5702d63d4a039c03f0012173c01b841b1e9500fe016803f00120d3401b802901fe000c03989551b9a3f2c3088005129e091469c40ff807e002401b834d000601cc30285cf005203fc00280d119ae44946bb40ff806e0d3400180730c0a03fc7f78611000a20a41228d4081ff1814103403f805a0d3401f9055006e002407f851e807f00dc004834d007e3f0c07fc073000500fe0048037123e0d3401b8029000600fc0398e49082a373c7ed822d193500fe2e780370052091428f8397007e03f2038c5db18b100de01b9183049d00de004802d0b023f9401b85cf00e20bcc004855f0496094411f866307761204242846b005a16040958e2b1cae18141d180ff0b36011c72981fd12da392c1d08649036617d2095c0090b0200a46e981f70b02002401b83bf0b9e01c4179822f0abe08fc33183bb08d603fc09581e483ef0efc01e803680e300242c08e4d001200dc2e7855f047e198c1dd846b077e16040148f4f078601c20f2cc9d12da3292038cdd31076427c038418f8a260af43c441839c5a25b471a406b83ca0f3c08b403d8b9e0e6a01bc03d0b0200dc004806b1cae261442a406b8b0238e40168e51005235dc23d83bf05fa314a01bc009006e00b42c08fe4806f00a42c0800903062c540358dd3006e1604002818f052a34f201bc1f708f600a401686630c0a08ac08683d90c2a28ec002835f05e208fc27c87ef0fea26fc15883ab0ec61dec11b842b20b200dc0558995039610cc37b422b8c0a11ec1df8581045632740648ca512da454c11f82f50abd08ae1df858106a645dc1e681c701ce32820c1c00903ee00a41df8581030631046ed84b91b9a261442e4183801207dc1df858104560d0c19e80050306180c183895483070014016858100520ae42c084871f8a3f3c3db84a9057a413c0c18a84867b261c8bb823f038e1f543bb904d000a045c19e422b88f60efc2c083b10c0a0f4430a823f0456157a1e8c3bf0b02327a1e7c7d10dd10f362e488768787180c7f443c1861e0e921dfc35320aa093a1d1c2c707450eb62e4855f04961d2a035ca8b00d50eae25382b0875335b44b68d5c874b011c16984c8874709e410b439f858a08f20eec1b903ba45da16fc41305bd09ae012826a82c7182c20b816f132e13e4292816322da117a116c83f0f1608b21cdc1b922ee0ea43fd856b002d0d0e64c8005130a30ba19ecfcf060f26146a042f387aa197c179877285d344946bf42db88f60c92136c47b060d009601283d083ab0f6423a851705b506c630186051bd105de30185ff1bfd049e2c5847b11d101067008de507b20b6a014c04104da095c4df830d04d2139c2e485b700520d4c01d817f036241541a18127059a0ce429981d5024a21340bb875f0322002c235868909c224641e983eb0896110431a9153135a1eca0d8c0410b0200ec0d880091f2106c6004804104da095c4df830d09ce160401481b1059a0ba43af846b07fe001411582b9930a34f20d8c0090082095c4df82b904da0c3427382af0b0200a419e82bf1232011c3e081b10eaa05dc0e381c31e9d08ae7e385b505ea4532111c1790ff615ac00941d3881e286479c40f78802100c7c940538b3215cc205404180a6009e12b80270d12037407b817c804f0d4400180270081014e01680290076088c0e985b904ae08e411d830d06860b340ea81250a6605dc3af84f1093a002c2ab805283a7088c014822b1232095c0be81c702f61f043aa81c3055e074a115c22b073e3da4014891907363d721cfc0291ef90e6e28690ad1ef10da613081d502f908ae115836904460e6c01d8fab007600a420785b5103e20fc826800507da0fdc12b817d038e070c8238117055e078c269906319d50e6e01d80291f750db60048f9886d300ec79f41d3846a074c0ea829d04f2011a115c03b1f3d088e014803b04462464115836906da) (ReplayFast.packedGroup 6 0x2f61f381028157159401a4071806a0a2c01fc0350cc200fc0db817d02f601c403582d280e30e4c11d4041858e010201fc03504a2092c01f83a500d70b1c13c90ec8083181c0ba403f819a08fc01b802900821f8c01f812700d61f043bd8071015636b463e86851ec102ae2da881f01a216b44984071815635ca035c127007e01043f180cd005204742958f790b6a207c71780d114961bb46d4403f80821f8c066823f006e00a4093806b00e2395c3e0877b200a37840b5803f017a42244838a66817b32c447e8caa80e301ac09380410fc6033411f8037005201c405e803f0b4e16d440f89311cca25b472f40bd8fc600a409585b5103e00246bb80bd0dda375a095c0090b6a207c7f284771496170a038c0290fca00fc6fc902f08ee01c4308884b0a1e390a035c0410496094401a806b008e13240e3811d00120e72093c0410fc6033411f80350aca00dc014812b024e00246e9412b869e00fc892892f000a35640a08d60824f055c3f24041819a092c128823f006a2a5c0208127026214ac014812b03a235cc38d8daa8257097400480ab0a1e04aa098c127006a2a5c01481310791049e01a82510496010454b80cd047e00a4093813d02e200246e6417184ba05ae72b87c100121dec64c86851f9504f60148605027a16d440f8d7b017a059e34e8930827b00a409e860502af00247ee88fd1fc904f6302813d1b021c6c6ec413d8c0a16d440f902f1496399a093c035152e00a40988312819b092c01a8251019a0e940358037065608fc01b8029024e002409e841b202640640a0c5a712d904f601b8fd2824f00dc80d406b8cc209ec03540cd8052033401b832b047e37b43e0877b1972396c84480090b4e00fc7e940e7806e002408e8fd2819b00d489b824b04a203341d2831900fe16fc88940cd806a00dc01480050262354205ec5b5103e03444248dbd095e3722055ce3308ee060a035c72b0fb5010637d8231035500fe1cb847f01fa12842ab80cc806b00fc01a8985125900fe01f8689006900fe0168035005201ac0188885007e05dc4c288c7005220fc002904d19be11f4667403f805200dc01a806b00820c8c4428083006200fc4c2812702fe08140028d371ace0cdc6b58c3919ea11d485681eb210e043428284fd023a0d8c1d4904f01ce454c8e6877901561b4412082b7039610d405e8a52824f00d401f806b130a221401480370082180c0188005107e413421d8d3108fa33aa052c00910b901ae014806b006a00144c2849480d700fc01a806b130a027e004895c80d7180c0048005110a261469f888f19d900fe0168035006e00fc00289851aad00fe01b8035007e2214018802900d637bc2568d7880d700dc01a803f006222140358927005220fc82680a50b6a1fcc1aa8323000a027a052d01f08fa397204fc03102fe11ec3ac8385023a261420984e5040a02ec3998a5480d700d43448035076200dc014803f110a010471e8367095a3ec2020c5cf13aa0e5c4c280fd094205042788227013d00fe01a8037130a010a01ac0351eba00b4020806b006a00a401b803f0b5a0c0c0048f57133614b2020c03f006e00d4014806b0b5a01040528f8719121a842878009000a38dc7ab80ff8126349a052c6010a1a211440d8809076e42b4642406b806a00dc7b44041806a00fc7a3802d006e3cec01485ad06063ce201ac02d014a03fc0208035133601ac0148907123242640028d4d0a220d6a052c06b008203fc01a803f03a63e8c01480371b7e184443889ca80d7010407f8035005201ac4cd80a5069602944cd8029031a231a052c99b0c0a11d405283031125029623a802b069e42b418180050a1e21c4193406b808203fc01a803f014a00a46e5850d0c0a00ac1a7802902ca20fc05183ed209a430c21791131aea0af40358542814b0294002899b1a6502961a78171000a415469b40418082049c80781a9006a00a4052890701fe0d3c0028d492132449409dc5111cad049e01a8041014a03fc0d69006814b00d4020803f005236fc7d181d301fe0d3c01b80050c2234a489289ca808303fc01a80290c0a049c09d813d18963804020880f0eaa0d3c01480a5000a12a4670838305d211f46fd413d88e6212c1818c4c8277258c30282db08ea212c666412781fe00d401f8127005218141a7800519aa44948b48d74824f049c64a8fbf0c0a0d3c0028d33224a39042d48588824f181401b834f02ce184400289cb224a34da07fc035007e00a407f813b027a241c0938dcd1bca06c42da87f3239a1a0c1c28ddf037200145b18cd8824f00d401f80ff027600a409e890702ae25547e58bd717b63f3c01591d5215a049c8e6856109aa13ec21a83e11061055e09e8035123225a209ec037007e00d407f813b0052074c7c58dbf1f4611dc30887eb164a272c7d284a90df2126a09dc029027604f40048dd7031a376a09ec00912c63fa209dc029027636f40148b5b16b2372c6e3802b027a11b423880a307da10bc1fe883110220f8a09ec3031b9504ee0b5847702760c0c7cc413b88ee00dc30281710fd642645928fc1139612a4002828110ae34da07fc035007e00a407f81d5027637346f281b10cdd04ee01f803501fe082401a8029007e03fc0ea8907006e0c8c10886030c26162c84c8b25239a427c41c850309f6001421a84d502ae1ab42ca813b2132))))) (q (q (q (ReplayFast.packedGroup 6 0x27e2c08219106901d62c08abd10e60e5c64782191f5100860218075004102564c2814c80eb006c371814c8043006c0a68043069e027c0529055016a006c03a802111e60abc82d8094804300840de8c6906f63afa05ac01b1d7a006c03a80b501b603a40f5801b0b6a1f0482d87f30f720abc8768269030a06441cc8c6b0cce1762074d05b055e006c0a6858122d2047c05340db98d21b6476b40b586aa00845448c6910963afa04ac01b1da101d603a801b0076025474d40758036008403a80b51d7d033601d8020814b006c0a68043014a266c00d8ebd0036053455e838503be44e2052c043013e006c0a68abd014a0e5c74d40c1a2d2061a052c01b012b05348b48094813f010c2c0801b1d8d023e3e08081839a076a021c0430d12036c0664043811e03340048081001e3f3c0218657013e3f0c002830b1a723264060846b08ea37343cf825b11e60c3405240c18f821ebc8a991cd07a60e1439f409f801e0d4c085800505c23262040c08f0012033404080f100861f0422a800f03b6071c04f879f04b623cc18680a508d6454c84c83d312ca27b2052c85301d2030204fc00f014a027c6ed8a0b08ea1672052c9630146191c05240f18086003c0f28181194e310418180dd04b62762040c08f0012033404080430cca03f40028d3b0122003c7ed87c103b603c40e38e49141610dc1e987ba81fb010c332800f00360d4c0029185014e03c482a809e81e320fc86187c10eaa16d43c782bd0a26150c077887d01e21ba40f38571021d020604780cd0012060407e8c9a8087045c08687c1000a076c0e380431f963f0c69c84730b3a282a021c7c103b6071c002800f00863f5c7f78d3f0c8e028a021c7c103b6071c3aa85b520e21e3c0078043215a11cc28691530c8e027a021cfdb0086024400e8a0b01020f4c72486130235045e0868116824b073455b4117801e1f040ed81cd1946326c65388ad1931042e33187f1021504360f98663001e03f464c810b86163f3a07ec43d193d03a609282cc819f1f2c3d681cd15b6221a05ecde90616310a047c0bd06250196047810b01de16ac3c681c71016019205ec0bd019e03a44c280091f1a3e2c07e800f1f3225041e580a281fb00240078f991f1a3e2c64581f9014503b60b985e1003e14ba074c01b21c6033e05e80cd14662614007803b00aa033c1228009129e03a46e68c411aee08642bf8dd081d3003c00d80ed043203f405380e90afe3f3a07ecfc51fc2062c72540ed869a32643f686111946172c06840e78a1a04ea067c00f007609140048fc31b9e326c7ed818b1c91020628982bd120202042a14097810a025c20840bd930a198c1a980cf017a41540078c9106163eea067c353003605fc1229055019e003c3a140cf8076033c06dc01b0f82002435381da819f006c053801b0b6a1e3c06780091d6e31842c48ea8819f1f043aa8d9913fe045a066c01b0de902f600d90e2815701042e682d304c60e92041c9d501fa0e5c16f407f862a152a038c43700f60d1c507406785a61324101401f803e024420f8148808306d412f403f8a1a1a8201bc559078500d617780248053444c67a4025803a187200dc0350036182c1a8887b005200946d980350036182c020802500e200a401b85ad00fe00fc033826b0ced019e84c84f902de24b2012c03f006a006c3058885006e00a40bf80710646010403f8067019e19dc0998475004a2c543448205056604a41b081e9021a25ba033c01b0052019c4c288ae80cf01fc020803f00e2019c01a801b0c16421c002881d02c634bc5278b1509f2357c3ab905b055e01ba03fc037003626144764071803600d42e7858c80cf0474020c067003500fe00d803100cd006e01f801b0106050a00dc03f00e200fc2e48035008206dc00d8035007e01048bb81c70fc60df2037c6610bae43b2020c5c900820a44039806f22ed01c612c8986803745dc0dc85c900e2036c0ee91751316026c00d40718b9206cc0bc822901b501063308073162a01c4020804680e317240d98a430c8a13cc2f8406f8b9203b4163898f05a621e40af403f805a01bc7ae803f0b9e00a401b806f0b5a01c41918035162a16ec0b280ab1ed201fc0e88f731ef23dec35f800500060ef43fb81271c5d01fe2da881f0e1202f46b98db71b6201fc6dc40bda10e211c2da881f149e039c7bc84f90ce902ae2d68f3b0d220bfc7a28f43015601fe0eb896c80df00dc014807f1fe601bc3f180bd120e03346f040bd80fe09c401f406f80fe00a46f08029006e00d401f85cf00e201fc7f980bd120e0c8c58a816500de395c06687390e0e055435f8923024f16ec82a812902720434156899c819b2c948e6896909520e141c08fc680df00fc03f806f124502f62e7802902ca0bfc36f8dbf09363e942ea84770fd612a41c18f8a80ff181401f8029017a01fc06685b5103e039c0b38d7a81cf16d440f847512d224c473287211c99033630285bb0052444c17a869d22a501fe01f8071017a18142e7803502ca20f4002886700fe18140048f9122d21ac203fc5b7226e01fc03782690e2e34d46998a3d1a5902f601f85cf006e00a47d585a70c0a16ec002915305aa0bd2038c071023a050a055cf431b52176c714407180e2002408e8fc680e300a40388009023a374a038c07101ce02ac3f18009017a047472785db1fd5) (ReplayFast.packedGroup 6 0x1a2a038c35302ba0004048807120c50296105820500fa22fc003808f884a3c22046c1ef1e2501f603e8f0108063c2203ec40708023c4a032c205069e0d441058d13069a3bcc4d680f7117d013e1a9834d13860c8c471402586a60d3c000807b01a615ec267401d869a0d3c3578450802f005c01b834f00c9005e00b835302ba344c1a9815d069e029200bc01d002e00040278025046201f407980b701ba0d1a03ec33f06620244000808f043e0a4c03e80dd00f2282c2c181cf09da02fa012c0b1003a013c19c83310122005c1a685c1000208e404680d7011e01f40dd802515061bc40e7408d806e08fc19f83390662024402a8351014e0d4c0ae834d069e16ec00080f316c6009427a81c7131e08a48318079059a03741fb85830886099c21083af0c1e1da42e98a430d02023434c816302da06fc42d40b186a6057478e40258122009405885ae816f024400086b4809f17040278239016e0a7c14e80f2816f0c3405b804705ce0092027c09100020b94027867b0622011a027c2a5054603ca00ec351002e029c1a9815d0b8208f411d829b01da036c6898091012e007402382ed006900761a9815d01b6344c1a88f0d1dca007479280910b8208f4000804f068e023c0618078809f00dc1a9815d02063c8c1a6834f11e6037410a8f2101e6013c1c88f1a81b70d4c0ae834f01b5025e000809681db0d4400b80a701da03d41a9815d069e3c1a07ac0370e35030e06180f281db00dc1a8835302ba0d341a78ef31e02040c78b8163095e23cc30d4097862a0c5c03c401786a6057404b834f1e0e005c1a9815d012e02ea070c353069e0d4410586a3117d025e01b8043002e0d3c1e44017802e00044fd404f9dea3c0c1c38f1a803f00dc03240178b820d4c0ae800106a2057c00b833f14ae080410182cb01da44b42e0815f06a6057419f82010406007c52b8001024603d404b80e101e608cc4ed40178b82057c1a9815d002e080402382bf02421dc40124017869a00041a8821f0132087400b804f220611245094163806e36847798f1714223c0207dcd9b1dc63b8476f8eeb01f63bb20afc315073d05762dd82c900c5046e0f0811a82af09dc11e4155806e20f20a9c133126103ee23a80fa829342140a1c037107505061c4813a827b00dc4348152827700dc2da4133806e2102098cb7109de1b52092c1251a26004458f812504fa344a092c009024904ae01b874e825300dc1578213042e08fc13486710dc20aea093c03704d9047e08f81270022344a093c5eb023e344a092c5811a79031e51180c709fd047e00d867e8237068c0bd4117930a0042087c0bd1dc1042e15282a902f503f614d89c081e305940ae808880df03742188a79017e0bbc53f403780de006c01b863d001e0e52046c8e5011a228a01bc037123101be085806f006f19044c2803105f20d14003803680df17e4078810f002201bc0d280fc80df03c408785f90022068c3348a3921de2c5403781e102f608c458f410f930a042e078810b021b2744031410b8bf21f8c48c810b045e192c00383bc821706bc0d080fd83f6067a078cee90c0a3c44078803101f33c1c4c280ba81e33ba42ff8f2a8183018c73a40758b0203a2010c01b006201d41bf80211d2d01d64588abd00620e5c03a80c101e101d60e980751e8d03a649080431ee1030601888b110e60304074900681833dd4060804281e3001401880f11a4e0c1402140f18062266c6448cb50c0a010a074c1930b0e3df206dc0071e0502d600d8ea51e8a003c05a8fc081830fbc30283ef0c063ffa05ec01b1d0e003c7ab40bb800e344a05ac603008502ce68980a5800e3c1a04fc0f90979023e19c82250b5d020e2da87f30b6102062e5808280cb050c021c021008601940478005013e1a24040409f800a0d3c00d80812226029c8b48d4481031f040408c36811f019402180050b023542032c0431336023a00ec091003a144c15e8064811f010c0108075069e023c8a087c1010216d440f87f3001e027c32b832919621e64666409f8b6a207c3f98325065211ac23a800f069e006c0608cb10b1e02f2047c0210f8202040218581197101d60108043069e01d4047809f2226029434487e7000a45a469440a58086266c047c0750042010c04780a5001e16d440f80b3039a289c10c83491a6234b469b803109be34a2059c0a50ffd023e021802100ea023c052800f069e325c3e087550166324c23e912518a102ce2da881f00620e0c4448c8c814b023c052845300361f043d786a90326001451b8168814b26141a79125072e2af4229800f014a073410c8a272102398415e902a814b006c3e08755014e45a4657847d196901d60218021069e02948898075001e160404f8fb11f5a1c0471e409f801e027a052c0750b0202947d68a27191d029603a858108a6029453480bb0326049441a40a58b0200ec229800f069e006c4c29125014e02d405980a5202e37ac0c58ff0816b16040e68139198232ec654819b033a32fa059c193001e15e43e382bd204101d603a8031001e16041a7801b02fe444c053899b0166027c7d88f9b1f52420c2308bb8813f114c04f40b380ea266c00785810ba629f404fc34f2226006c0bf803b0d662d9420d85b90916031c0598545013218b203ac0750b02027c05281cd066a16042299012814b16046478453196d)) (q (ReplayFast.packedGroup 6 0x4014410180363c42071c0f71e5900660208018817f02fc76f405780ae050a064c1c9028502fe1ea8f2c817310a403140a980f6029a04fc01b014d02763c18d128133143c05f408f8a1e0362045c47500cd021614b865b16da173c12883bb008e12140d981790452190c4e68085013e12f42bb85210a460cec1a0406f827641c43fc8937140e13e41e9836b070a46245de406b9e2200dc7a44019847e04aa009c01300323bb2009c0131dca03d40038f11130a344a009c0130cc20d541b880a909ae3cb40458ee706b201ac535809d0b35006600c80c91dc9006641080151e59004e77780131dda04ec40f882101923cb444e8ee480273bbc071808f1dca0d541b8866306023cb40458ee701ba1a540098213044202e2009c66301ba1a54126825309d6011c00c8013070a0264058846b00dd03ee5028d1281bf001c092408b9dc204ec3f985d31dbe27d414183871b363b94385808a80db3c441ec80df00da028c02d84751dde143c6cd8b031c2903de23980d281bf3cb406bc47300d9033e0aa88670276207c35280df0cd61b9422c404381ae033a01bc0370085033e01b80ce810700dc04140f3806e1532076c0372101034601b80d081c300dc32940df806e41d206dc037110d036601b882481af00dc21c40d3806e212a065c0370a6d018601b8060818b00dc1cc40c3806e15fa022c037008902de01b8968816300dc8e640ab806e1fc2052c037074d026e01b896c812f00dc8d74091806e0aea047c0370e1d023601b83b6811700dc419407f806e177a03ec03706e901ee01b916880f300dc8564077806e41b2038c037096901b601b915280cf00dc84c4065806e41e202fc0371649016e01b906e80b300dc8434053806e20fa028c0370769013e01b86e8809b00dc0e1404b806e0702024c037038901062cf8ee8806b1dbc68940258002444a00bc0370f81005601b866e801b04cc608400ba0aa00062dd834d06a6057400b8165003600041978289036a042c8b2882b0082204c079832313860a9c1dc88c1115222ec473820f09c606648dc87be800316ec00b801b06a605741a68001002a003405581ff05a60e9403f8035037205f41678261109a0bbc36983231386012c46088cb117a239c00582fb041a044c454400d802a16fc00b801b06a605741a6834f06a20bdc0128d13001a051c0a7831b062e0c7c0248a83009a18e403e80e1117e238446288db01f61a7c0f68f328093344c1a9834f0b7e0d444fe80c50bda18e426884e900fa237c47088c5114e1a6c06c400d802a0d4c1a7807700a2013c00b801b06a6057400a80251a2616ec2df834d069e0d4402980d3144a032c08a8a1d02f2003426780490b2e127c02c80db0c72019403e88cf11aa0d5c46c40598b8208f2029c3511a260cb41a785bf06f218e402f4051802a00944fe827901a5013e00b801b06a6057400a80251a2617041a780010b7e0d4402780d3062a0c641868053041618cc22284230aea014446188b900b22292029c34f0b7e0d4431c8052809f005450b89fd002e006c1a9815d1a2617041a780010b7e0d4435c84cf0ae6013c02880db146a014e03e88bf1142016445a40518e06042429f404f91ba22e402d88a4804b02440a5809701a62874012401580020054048804f027e00d600b85bb05a60e9401a817c809f005404880170b760004028805300f202c40a5804e80a70d441a7801500a2187c1fb809100aa005c00d835302ba0d3401581e300da014c04b831d061e034c08a84b702c210b4220844516c61a2c50581b901c627940e384f900ce01c403d83871de6285476f407b9e02285477040719e1e2854773406791a2227c46988c91166086c2b8808a80a716ec00b835302ba019a028c0910b76005c000906300f601c418d804f86d20e9200ac01700360d4c0ae834f06a2344c05280150416081403e80e1117e023404789031dde07b479a4015814a005c1a985c10b7600041a8804f013602ac0ff82d3074a01fc0dc817d05de0054029811100a1026e2e0834f0b7e0d4414287310d7618e43198a350e2901fe00b85bb05a60fcc1d24015809e029400b801b06a605742dd800106a2005405582d3074a05f413082ef016d00562e085bf050a1cc435d83210c72051c00a404f814a005c00d835302ba344c2dd85bf0b8200041a8884d01b60e94198831d063601fc14286bb022a132c0618109002a14fc31888dd1172013c02d86cf114a026c88740c386a600041a881730a5e048c08040a58b8216fc052872901ae036c061870281af02943948017069e16ec2df835101ae267c31c84910a16108c1758a3509ee0e92052c01706a6057405240db8b76005c1a9815d109a0f02061c5bb002e0d4c0ae80c3014a035c426831b074902961a8801b1a260d3c05240c386a20d4c0ae80170036344c1a780c301ae082c02fc07d116a017c45f40d7869e16fc1a88729133e18e42ba8422818713e41a9815d0b76005c00d85c1040a213439483a5050a1aec2548f1d017f00dc41140b7809e041c29f4077863201dc06980df0d7101de18f8319019501361a7800106a2108c0a885a3088e11040264015869e00041a884cb0542108c2d1844708820054026c04d0a0e04b2036c34f00020d4418d806d00ee160c09b85e3084502c61a783510416024430f800100f2160c21084411636) (ReplayFast.packedGroup 6 0xf640174033802200cc6d480491dbd00ce01080131b660044012803300c601b46384033804a095c52c825700660f6408d8c70806700b4017c0a301ae3e1a010c0111ed1004e008801300660084017802b1e763d647728f6b00363a2c029800f101203a4480836f01ca100c63f8f4b1336346a015c02f006600840158f1102023a246d68f39001e014c09d8f650f16207c073845f08ba01e47b0825b11e60abc1e2402b80660084009802b01ea01ec7a8402b807200cc010802f00f60084287804701ea043c25c802b18f5011e49b8f36807300cc010850f005e004c7758edf126e3b840368c7113360272017c02f0067004403180330a7236ba019c0130066015c6b98db50a1e24dc01c40138022004c02380630b9e00cc02b8daf01a235ca02bc011009314e40314033802200cc0314047802600be010802f1e2200ec6d6402f805e03d4023807b1dc1011e01d803980f636aa017c0111b5e00ec7724021813e3852009c011004200bc0098ee51e2203d470a4013802200bc0108013018200cc29c8d7301ea36ba017c0110042004c060802f1e2200ce29c8dac805f00440108013018200cc0178f3e806700446d785391dc900be0178dab1dc238ac3eb850f00f23d4a017c011018201ec70a85391ae5004e008816500c6029c7728d9b1e223b7c2878013027601fc77040218036029c0198009003605fc0108e8702923a240628c5e804305fc0078021021e3d241b28f36804304ec40f8053101200e40178255004100e60088f3b1eb231fc1b780748067004400d80a7001200ac4cd8f69005f001403d8d18805700140058d168023004412789d10206274405d8011802227440a34011806e002c4e880111cfe010401583b100663cc4160806b005e01bc7964033805600444e88e7f00163ba4019813f1df100ce01583b113a2002c0088e7f00823ba4547802301fa029a015c9d1023d004600589d100220d4c8c189851e2201ac796802b047e3ba463b8e21005e198c13f85cf007a0eec6d28f2708d6026c0c7812d1e5d00ae8c1800b005600be4e885811e0e31dc77c80331c4100ae2e7855e802300bc10b89bf129200ac0048f2b1dd200bc10b82af025e344c774802f042e0abc008800b010500be02b89d11dd200ac4e88049008e00bc01c86630d120c2c63b404980720ec44e8802b021a037a01cc9d100ae3c44023802b009200bc77480391a26052c77c4057801200aa024c02b001200ac023802f07aa274479680110b8e24941a98da5022201a402040478022172402483d500e6157c1288279008e02140d98131015a05e2024c0110b9201242af825104f20eb2024c02d0022172427386630372031c1114039800e00ae4e885811e9e16047f1858106a601240158103000a00e2024c1030036160406a401193a2012401b801102050126199801193a201240048ef90022173c00480570cc6157c1dd823f08d63c9c04d81351e5d004600480bb005e0044005804080230024008804900ae02ec0178ef90cc6002c63b830b1e6201be08880871b49015e02480091e5a0f5477c4011802200bc02b80070b9e0d4c7bb8d1f224a26147178f5d0b4201bc7be405780923cfa008c0491e7e01247b98057017e02c47bb81650a760044065829521de1b043318f5d126e26cc27c83d308ce11a43de84bf0311032e0a188391ef63df435f812905ae1a4c48640bf9ef202c61ea8f3e80af015c00480be80af3cfc77481930076015c6d940af801602260448d12809302bc1a98049003602c4065806918ed032e1a98007024a415409c84e71892049c33e8cc6816302bc1a98cc300d3415406f4049815e01240348689198501a601780b1002201a408440b180121a2463b4069870e01a407886890cc6315c6418cc9057a0b0a034c529086211ac05840498cc601247bb8f7300d23d72024c02f015e032c00881170092002c66140498092042208bc00b195904260058cc480930e1c331827d042e0abc08487ad0f9605640f1804882131fe43f981091779032e01b8f111e563c9c436810b01bd02be01980cb022e0044331826f015d045e2f580cb801200cc08b80cb05823cc2065cf2b1dd204d479785410196049408fc26f1e21045e71780371c41020e0ab80ec80672744019808300123cc432f811712e63c4208bc29502a1020e0198f7d000e047c14a80831eb900ce25c80331eba0024774827d163e045a019c13b057a1e3c3f9815d070e1e141ae846b086213e4077803301d9057601589d1006e3c9c07e8157838e01048bb8e7e81fb0af407640af814e055c16c827d028a03f414c80ae82af0b140ab414f827605347888e770052053a0aac245014d0546003811e821b3c4414a8f3081570734025406b805a0f54086806b1df20f54086806b0012160479b80371de101ae08686550b02054403580371e0d01ae2c0806b1dc202ac1df8c7a82a300240a8810d0caa3c4400380ab024a054e0058c7082a3043401b8f1101be00dc0a58e7e829f002c62e414b801604fa0a4ce77006e3a120a3c58112f23d3a09fc037087a31da084c4a902120d7209bc47502a504ce073804e825b0ad479841238a1e01e2090c025125504564b18da48227034470c41118292448a085c00b125504262358464820f002c63c41038b023c1a028c473016100a61ec87f320e223ac1b980508003))) (q (q (ReplayFast.packedGroup 6 0x4c2f5801300363ba2009c011004200141aa8001018205344c2809313363a2404f8c5f07b21944009401d828200f2006c14100fa00f2002c011000a0004745801b0bd63b92002cf3f0022000400e85cf0b9603040a680051d2600ec7488d87001a12a41c1801e803b106c01e801d0036008c01780ba804700bc00e801b130a091478880d11c290076008841b007a0004007c009018100160088001019a0302000c01102ca018c00b80051a3e008c01e86e3001e0004010400f9e7e003c229801c801f0044007802102ca018c00b80051a3a26141228f5b014e002403d803c801f003c008816500c6005c0c9854f0191003e008816500c6005c01d8db30022059403180170326003c064823f00a6430c0108243004a3e247c280050b96195c50f89cf0d1a34941578705048a26140994025802205940318017032603241218023007a00940408f78804b00440b28063002e008c01e81930192090c11f805321860094015823b055e1acc008802102ca018c00b800f1efe3e1c7b0850d121500ae2dc841a804b00440b28063002e007c008816500c6005c00780310042016440e8f7d0f323d72011c01102ca018c0048016800300440b28063002e0004012802b000a34640119109003d009623a8141003b00440b28063003e005a000c01106aa05940318017001e004c23a80d312c6322400281370016000200cc0ef0232013a00bc033004a3c4402080171e620064774401780660094788801d007a01041f68143002e01648428755103a00d401c80a1016e0ddc024403980663be40128f11003a00f4020865d115a1c8c61d805718f100d600e803d008200947888903015d00ce00e803d017600940b28155004a3c4400e803d01ea0102012c6891dd231dc012801d00a900960e6813c803b007463b86891e220074020816518ee0094054401d9dd200d478881cd00820074795876f0ac603b40758755055e08fc025886300721434798401d823a183c01a8f110082013400e804300661bfc77c4043806a3c4437f80431df100767978ba1173a07340208f27002e00743aa805b009501367978b9d006a3c440e6804107ee1074689805d009a41c420482490a1a0f647988ef90c0e2e6c00e8f2680bb01043308068807300d4788806500722e945d4805b839a050c0768097210a0bec10783b30a3500e61fb80351e220734020861900b203b4075881d10fe0abc11f89cf10c63cb4798911f0dce12a43368458806b00c40e68f2b006a091c1e385bd00b9006677c806d003200f41d881651b4a00e402d80a702463cb447982af104e31dc4cd80611a25016e090805a803305941d880f5014e009400c406d8762059423a806d007a001c04480030aca029c287810b00ed01b623a83b102ca022c28780a714b208fc155887118ed01a61f68f3080bb0c2c798405790423cb2026c7ad0f9605b4569804c80ab00f40038003011101060088f1c807b004401e8040808f00b4796404180d23c1a01ec0371e9d007600b87af00a6413404b80db0156146c0ca8197055e08fc1688863046a273c79882691e5a0fb405180cf01220fec1ed84ab0611000e0088055130a007c02e803d0082018c78880031e163b845c78b931cf2002c63a8053039a025c826812b01da0654055823f055e0bec4318235139e1f7479882691e5a1f4c1f680910c3207c2001c011007a01040318985003e3c4402e8003020e04ec07a87f3014e130c1228efe800700440318f11095e000c1228099014d000e00884af00c63c4400585d301ea014c09d8017014e413440f87af0046011c63981451dbe39dc02480dd0932025c00181910039011e09d87f9008a03ca020c03d00ba007c4c2806b1e2201040168f2d02761fcc0238eed00ae09145af8e2480af1a0c02b4047805a3cb409d881f095e02941418a8d109209a40238e171b3a449412b85c10471011e54782450c9e35c2020c985003e01ac788805d001601b412285cf022500f603580410016017400f89851e22011c122803d0b9e034470f4047930a007c788804100160174036806f020e011c77f406f895e00b479680e11dee235c0068d9c80db31d47788047805a038a020c0110016017400f898500c63c440208ee118ea39e478281cd00da3bc41ec804700b600e46cf406d848a030c05340418022261400f80631e2201740368245014e143c06c801100c63ca47768e8117662ebc083840507a60104838807080db00444c2801f00c63c440368eed1d022ecc5d781071dfe00a4020406d8022018c00f89851e22017407a80a70022018c00f898500da0044031814e80db01744c2801f1e22002c00c87231e61006600c8a5880bb007c02e406b802201a62f5806280bb004402e801100c63c7202ec5eb1e39011e0958111008e03b202bc0b51dfd01266ce8c731dbe304428d80db008f017479640418f961eb40ad851b01b602ac14782d105f61b2a01fc5cd04c900e6788850f0a1a029c798802516062964796823f008204840ec40338cc2195c798803f1e5900be00880b8802700cc00d8021002600bc6c3800f1b76014c2868809011a009461e402f805e00cc0098b030072002400280ff017900e60198013004a0084286805310120234004800518f6024c615402f8066008400980251e7e006c017801b01ee317c00788ad191100be7498c85001e) (ReplayFast.packedGroup 4 0x36005800d001e0404009801b002a0064016801b1e5a050c41c86ad00ce017c2b0805101ae135421a853d173a145200ac01b0026007c2e68f2d08e6005400e401f8022006c798801313d600b479689c301ae006c009806709f23cc430583d3020a008402f813b0fe6007c26a85d880430f7463b401f8026019c28284fd00be005400d8b9d028620e435688310bee04ec3f9801f071e176200fc6ad105a12c48a586bf05b9003e005800d0026006c798800f059629b4796801f007a21c449580d6803f01e400380fa801f006c02381231c41003600580130016003c0808027001900662398046801b0034005847500363692007c01b001e0454009c0110025003e008800f0027006c78e400f8142006c051805302760f643c590c3103e003c71080010a1a0af43768018801f028c00d81208017004400280631cfd001601b80018022004c01e8001001e006c0058013007a001400f8f110276001c01481531a25007e005801b002603e2005c1a5003e002c344813b00460084009803d095e207c3fc8005000e117c68e80451a31007e009803d0042001400a800700fa02dc2358025003e334a012c0050042004c01e8007016e00543258f79034615bc5628013007a0084002800119a636d44c284db1311008e0d182871ef5007e01f8d608027)) (q (ReplayFast.packedGroup 2 0x2c2e780010336002c00d800d005e003c0594001800200dc00180090129003e3a8800c80070044004800d005e000c01e814d034e3c4412280a88013000c01e838b0019000e006800900360dc40178003017500260048011029a00344c28245014e00bc0d38e81011e3c42006c00b0bd60034005801b1df1) (q (ReplayFast.packedGroup 1 0x173c000819b007a002c006802f0036001c68982450012002c006802f0006040407a800b001a00bc00d8e2080130044005801b001a00bc78e4003801a) (ReplayFast.packedGroup 0 0xa01ac00b800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31782 : (runProg 6 (evenMask 217) (s31782,get4 s31782 0) p31782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s31782 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3658,(R (R Z7808 u54 54) u118 118),(R u65 Z30 65)⟩,⟨(R Z1195 u85 85),Z5389,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1990,Z6614,Z1990,Z1990⟩,⟨(R u49 Z2698 49),Z7291,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z352 u67 67),Z3871,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5704,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2164,(R Z6976 u85 85),Z2164,Z2164⟩,⟨Z2988,Z7499,Z2988,Z2988⟩⟩,⟨⟨(R Z665 u73 73),Z4775,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1577 32),Z5867,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2305,Z7088,Z2305,Z2305⟩,⟨Z3156,Z7597,Z3156,Z3156⟩⟩,⟨⟨(R u3 Z942 3),Z5140,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R Z1815 u67 67) u115 115),Z6380,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2435 112),Z7200,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3434,(R Z7683 u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3706,Z7829,(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z5478,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,Z6696,Z2024,Z2024⟩,⟨Z2817,(R (R Z7418 u54 54) u118 118),Z2817,Z2817⟩⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,⟨(R u96 Z1446 96),Z5745,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2185,Z7005,Z2185,Z2185⟩,⟨(R (R Z3020 u51 51) u57 57),Z7527,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z4900,Z705,Z705⟩,⟨Z1624,Z6066,Z1624,Z1624⟩,⟨Z2333,(R Z7114 u85 85),Z2333,Z2333⟩,⟨Z3228,Z7615,Z3228,Z3228⟩⟩,⟨⟨Z1017,Z5184,Z1017,Z1017⟩,⟨Z1856,(R (R Z6431 u54 54) u118 118),Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z7219,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7744,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z281,Z3771,Z281,Z281⟩,⟨Z1326,Z5541,Z1326,Z1326⟩,⟨(R u112 Z2058 112),Z6908,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2865,Z7450,Z2865,Z2865⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4396,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u89 Z1499 89),Z5787,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2229,Z7021,Z2229,Z2229⟩,⟨Z3066,Z7543,Z3066,Z3066⟩⟩,⟨⟨Z748,Z5060,Z748,Z748⟩,⟨(R u96 Z1653 96),Z6134,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z7144,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7648 u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5259,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1906,(R Z6464 u85 85),Z1906,Z1906⟩,⟨(R u113 Z2518 113),Z7250,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3515,Z7768,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3842,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1350,Z5585,Z1350,Z1350⟩,⟨Z2110,Z6950,Z2110,Z2110⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7475,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u68 Z611 68),Z4648,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u32 Z1534 32),Z5836,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z7050,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,(R Z7569 u85 85),Z3109,Z3109⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5094,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z6202,Z1749,Z1749⟩,⟨(R u48 Z2402 48),(R (R Z7164 u54 54) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3341,(R Z7664 u85 85),Z3341,Z3341⟩⟩,⟨⟨(R Z1147 u118 118),Z5304,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1948 u54 54),Z6580,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2668,(R (R Z7267 u54 54) u118 118),Z2668,Z2668⟩,⟨Z3616,Z7786,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3665,Z7812,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1199,Z5402,Z1199,Z1199⟩,⟨Z2002,(R (R Z6636 u54 54) u118 118),Z2002,Z2002⟩,⟨(R u113 Z2719 113),Z7403,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z375 u4 4),Z3875,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1413,Z5715,Z1413,Z1413⟩,⟨Z2169,(R Z6981 u85 85),Z2169,Z2169⟩,⟨Z2992,(R Z7504 u85 85),Z2992,Z2992⟩⟩,⟨⟨(R Z670 u73 73),Z4805,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1581 32),Z5871,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,Z7093,Z2310,Z2310⟩,⟨(R Z3180 u54 54),Z7601,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5144,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1824,Z6395,Z1824,Z1824⟩,⟨(R u48 Z2458 48),Z7205,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3441,(R Z7687 u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3735,(R (R Z7836 u54 54) u118 118),(R Z244 u85 85)⟩,⟨(R u96 Z1242 96),Z5487,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z6887,Z2028,Z2028⟩,⟨Z2827,(R Z7424 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z478,Z4096,Z478,Z478⟩,⟨(R u96 Z1456 96),Z5751,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z7009,Z2189,Z2189⟩,⟨Z3031,Z7531,Z3031,Z3031⟩⟩,⟨⟨Z718,Z4910,Z718,Z718⟩,⟨(R u32 Z1636 32),(R (R Z6084 u54 54) u118 118),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,Z7129,Z2339,Z2339⟩,⟨Z3248,Z7621,Z3248,Z3248⟩⟩,⟨⟨Z1022,Z5192,Z1022,Z1022⟩,⟨(R u68 Z1860 68),Z6435,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2481 112),(R Z7228 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z7748,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z289,Z3794,Z289,Z289⟩,⟨Z1333,Z5557,Z1333,Z1333⟩,⟨(R u112 Z2067 112),(R (R Z6912 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2885,Z7454,Z2885,Z2885⟩⟩,⟨⟨(R u75 Z557 75),Z4516,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1508,Z5811,Z1508,Z1508⟩,⟨(R u75 Z2233 75),(R (R Z7030 u54 54) u118 118),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3075,Z7548,Z3075,Z3075⟩⟩,⟨⟨Z765,Z5065,Z765,Z765⟩,⟨(R u96 Z1657 96),(R (R Z6150 u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z7149,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7652 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1096,Z5263,Z1096,Z1096⟩,⟨Z1917,(R Z6480 u85 85),Z1917,Z1917⟩,⟨(R u113 Z2552 113),Z7255,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3522,Z7772,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z329,Z3854,Z329,Z329⟩,⟨Z1360,Z5607,Z1360,Z1360⟩,⟨(R Z2135 u73 73),Z6955,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2959,(R (R Z7482 u54 54) u118 118),Z2959,Z2959⟩⟩,⟨⟨Z628,Z4716,Z628,Z628⟩,⟨(R u96 Z1548 96),Z5847,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),(R Z7070 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3130 u57 57),(R (R (R Z7573 u54 54) u85 85) u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5104,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1760 u66 66),(R (R Z6216 u54 54) u118 118),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2407 48),Z7170,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3384,(R (R (R Z7668 u54 54) u85 85) u118 118),Z3384,Z3384⟩⟩,⟨⟨Z1160,Z5312,Z1160,Z1160⟩,⟨Z1957,Z6590,Z1957,Z1957⟩,⟨Z2673,Z7271,Z2673,Z2673⟩,⟨Z3620,(R (R Z7790 u54 54) u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3675,Z7817,(R u68 Z187 68)⟩,⟨(R u32 Z1209 32),Z5416,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2013,Z6664,Z2013,Z2013⟩,⟨Z2789,Z7409,Z2789,Z2789⟩⟩,⟨⟨(R u68 Z380 68),Z3879,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u32 Z1425 32),Z5727,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,(R (R Z6996 u54 54) u118 118),Z2176,Z2176⟩,⟨Z2996,(R Z7508 u85 85),Z2996,Z2996⟩⟩,⟨⟨Z678,Z4821,Z678,Z678⟩,⟨(R u96 Z1601 96),Z5930,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z7100,Z2314,Z2314⟩,⟨(R Z3206 u118 118),(R (R Z7607 u54 54) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z989,Z5152,Z989,Z989⟩,⟨(R Z1844 u4 4),Z6414,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2466 48),(R (R Z7210 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3449,(R (R Z7736 u54 54) u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z263,Z3760,Z7851,Z263⟩,⟨(R u89 Z1281 89),Z5507,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2038 48),Z6893,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2834 u115 115),(R Z7430 u85 85),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z497,Z4212,Z497,Z497⟩,⟨Z1474,Z5767,Z1474,Z1474⟩,⟨(R Z2214 u11 11),Z7013,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3044,Z7535,Z3044,Z3044⟩⟩,⟨⟨Z723,Z5001,Z723,Z723⟩,⟨(R u96 Z1645 96),Z6110,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2343,Z7133,Z2343,Z2343⟩,⟨Z3255,(R (R Z7626 u54 54) u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u68 Z1027 68),Z5217,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,⟨(R u112 Z2485 112),(R Z7232 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,Z7753,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3823,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u89 Z1338 89),Z5565,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2074 112),Z6936,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2921 113),Z7458,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4576,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1520 32),Z5815,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z7039,Z2242,Z2242⟩,⟨Z3099,(R (R Z7557 u54 54) u118 118),Z3099,Z3099⟩⟩,⟨⟨Z774,Z5069,Z774,Z774⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6158,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2376 112),(R (R Z7153 u54 54) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,(R Z7656 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R Z1121 u54 54),Z5267,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1923,(R (R Z6550 u54 54) u118 118),Z1923,Z1923⟩,⟨(R Z2574 u118 118),Z7259,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3533,Z7776,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z340,Z3861,Z340,Z340⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5658,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2142,(R Z6959 u85 85),Z2142,Z2142⟩,⟨(R (R Z2968 u50 50) u57 57),Z7487,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4751,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1558 96),Z5857,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z7079,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,Z7588,Z3141,Z3141⟩⟩,⟨⟨Z922,Z5110,Z922,Z922⟩,⟨Z1765,Z6300,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z7189,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3397,(R Z7672 u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1173,Z5351,Z1173,Z1173⟩,⟨(R Z1974 u118 118),Z6598,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2677 u115 115),Z7276,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3637,Z7797,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3699,(R (R Z7824 u54 54) u118 118),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u32 Z1219 32),Z5430,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,(R (R Z6682 u54 54) u118 118),Z2019,Z2019⟩,⟨Z2807,Z7414,Z2807,Z2807⟩⟩,⟨⟨(R u68 Z391 68),Z3884,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1432 32),Z5737,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2181,Z7001,Z2181,Z2181⟩,⟨Z3005,Z7522,Z3005,Z3005⟩⟩,⟨⟨Z697,Z4854,Z697,Z697⟩,⟨(R u96 Z1605 96),Z5951,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2327,(R Z7110 u85 85),Z2327,Z2327⟩,⟨Z3222,Z7611,Z3222,Z3222⟩⟩,⟨⟨(R Z1010 u4 4),Z5167,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u68 Z1851 68),Z6422,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u112 Z2473 112),Z7214,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,Z7740,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3764,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5534,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2045 48),Z6900,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2839 u115 115),Z7444,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4236,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1481,Z5777,Z1481,Z1481⟩,⟨(R u75 Z2224 75),(R (R Z7017 u54 54) u118 118),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3050 u115 115),Z7539,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z740,Z5056,Z740,Z740⟩,⟨(R u96 Z1649 96),Z6120,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2347,Z7137,Z2347,Z2347⟩,⟨Z3261,(R Z7644 u85 85),Z3261,Z3261⟩⟩,⟨⟨(R u68 Z1031 68),Z5242,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6456 u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2508 113),(R Z7236 u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R (R Z7761 u54 54) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z308,Z3829,Z308,Z308⟩,⟨(R u89 Z1342 89),Z5580,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6944,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2930 113),Z7466,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4624,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1530 32),Z5825,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z7045,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,Z7563,Z3104,Z3104⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5077,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6193,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2386 112),(R (R Z7158 u54 54) u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,(R Z7660 u85 85),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5287,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1931,Z6570,Z1931,Z1931⟩,⟨Z2647,Z7263,Z2647,Z2647⟩,⟨Z3572,Z7780,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z347 u67 67),Z3866,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5686,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2151,Z6969,Z2151,Z2151⟩,⟨Z2979,Z7492,Z2979,Z2979⟩⟩,⟨⟨Z653,Z4763,Z653,Z653⟩,⟨(R u32 Z1573 32),Z5862,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R Z7083 u85 85),Z2295,Z2295⟩,⟨Z3152,(R (R Z7592 u54 54) u118 118),Z3152,Z3152⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5127,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6328,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z7195,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3417,(R (R (R Z7679 u54 54) u85 85) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z1191,Z5375,Z1191,Z1191⟩,⟨Z1980,Z6606,Z1980,Z1980⟩,⟨Z2681,(R (R Z7285 u54 54) u118 118),Z2681,Z2681⟩,⟨Z3649,Z7802,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3660,(R (R Z7809 u54 54) u118 118),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R Z1196 u85 85),Z5393,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1993,Z6615,Z1993,Z1993⟩,⟨(R u49 Z2699 49),Z7398,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z353,Z3872,Z353,Z353⟩,⟨(R u75 Z1403 75),Z5706,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2166,(R (R (R Z6977 u54 54) u85 85) u118 118),Z2166,Z2166⟩,⟨Z2989,Z7500,Z2989,Z2989⟩⟩,⟨⟨(R Z666 u73 73),Z4776,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1578 32),Z5868,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2307,(R (R Z7090 u54 54) u118 118),Z2307,Z2307⟩,⟨Z3157,Z7598,Z3157,Z3157⟩⟩,⟨⟨(R u3 Z953 3),Z5141,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6383 u54 54) u118 118),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2436 112),Z7201,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3436,(R Z7684 u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3708,Z7831,(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),Z5479,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z6708,Z2025,Z2025⟩,⟨Z2821,Z7420,Z2821,Z2821⟩⟩,⟨⟨Z471,Z4024,Z471,Z471⟩,⟨(R u96 Z1450 96),Z5746,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2186,Z7006,Z2186,Z2186⟩,⟨(R (R Z3021 u51 51) u57 57),Z7528,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z706,Z4902,Z706,Z706⟩,⟨(R u32 Z1628 32),Z6074,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2334,(R Z7115 u85 85),Z2334,Z2334⟩,⟨Z3234,Z7616,Z3234,Z3234⟩⟩,⟨⟨(R u68 Z1018 68),Z5185,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1857 68),(R (R Z6432 u54 54) u118 118),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2478 112),Z7220,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,Z7745,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z282,Z3773,Z282,Z282⟩,⟨Z1327,Z5543,Z1327,Z1327⟩,⟨(R u112 Z2061 112),Z6909,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2866 u54 54),Z7451,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z544 75),Z4404,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1502,Z5788,Z1502,Z1502⟩,⟨(R u75 Z2230 75),(R (R Z7022 u54 54) u118 118),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3067,Z7544,Z3067,Z3067⟩⟩,⟨⟨(R Z749 u11 11),Z5062,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),Z6138,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z7145,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7649 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5260,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1907,(R Z6472 u85 85),Z1907,Z1907⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7251,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩,⟨Z3517,Z7769,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z320,Z3847,Z320,Z320⟩,⟨Z1351,Z5586,Z1351,Z1351⟩,⟨(R Z2131 u73 73),Z6951,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R (R Z7479 u54 54) u118 118),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z618,Z4656,Z618,Z618⟩,⟨(R u32 Z1535 32),Z5837,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z7051,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R Z7570 u85 85),Z3115,Z3115⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5097,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,Z6208,Z1750,Z1750⟩,⟨(R u48 Z2403 48),(R (R Z7165 u54 54) u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3375,(R Z7665 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z1148,Z5305,Z1148,Z1148⟩,⟨(R Z1950 u54 54),(R (R Z6582 u54 54) u118 118),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2670,Z7268,Z2670,Z2670⟩,⟨Z3617,(R (R Z7787 u54 54) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3666,Z7814,(R u68 Z184 68)⟩,⟨(R Z1200 u85 85),Z5411,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2004,Z6643,Z2004,Z2004⟩,⟨(R u113 Z2724 113),Z7404,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z377,Z3876,Z377,Z377⟩,⟨(R u32 Z1419 32),Z5716,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z6992,Z2170,Z2170⟩,⟨Z2993,(R Z7505 u85 85),Z2993,Z2993⟩⟩,⟨⟨Z671,Z4812,Z671,Z671⟩,⟨(R u32 Z1582 32),Z5872,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,Z7094,Z2311,Z2311⟩,⟨Z3181,Z7603,Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5145,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1830,(R Z6402 u85 85),Z1830,Z1830⟩,⟨(R u48 Z2461 48),Z7206,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3445,Z7733,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z7839,Z247⟩,⟨(R u96 Z1244 96),Z5501,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2029,(R Z6889 u85 85),Z2029,Z2029⟩,⟨Z2828,(R Z7425 u85 85),Z2828,Z2828⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4124,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5760,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2192,Z7010,Z2192,Z2192⟩,⟨Z3032,Z7532,Z3032,Z3032⟩⟩,⟨⟨Z719,Z4916,Z719,Z719⟩,⟨(R u32 Z1642 32),Z6092,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z7130,Z2340,Z2340⟩,⟨Z3250,(R (R Z7623 u54 54) u118 118),Z3250,Z3250⟩⟩,⟨⟨(R u68 Z1023 68),Z5197,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u68 Z1863 68),Z6436,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2482 112),(R Z7229 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,(R (R Z7749 u54 54) u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3799,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1335 89),Z5561,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2070 112),Z6914,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2890 u118 118),Z7455,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4528,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u89 Z1511 89),Z5812,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u75 Z2234 75),Z7032,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3077,Z7550,Z3077,Z3077⟩⟩,⟨⟨(R u75 Z767 75),Z5066,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1658 96),(R (R Z6152 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z7150,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7653 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1098,Z5264,Z1098,Z1098⟩,⟨Z1918,(R Z6484 u85 85),Z1918,Z1918⟩,⟨(R u113 Z2556 113),Z7256,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3524,Z7773,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z330,Z3855,Z330,Z330⟩,⟨(R (R Z1381 u11 11) u25 25),Z5624,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2136,Z6956,Z2136,Z2136⟩,⟨Z2962,Z7483,Z2962,Z2962⟩⟩,⟨⟨Z634,Z4720,Z634,Z634⟩,⟨(R u96 Z1549 96),Z5849,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z7072,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3131 u57 57),(R Z7574 u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5106,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1761 u66 66),Z6224,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2408 48),Z7171,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3393,(R Z7669 u85 85),Z3393,Z3393⟩⟩,⟨⟨Z1161,Z5326,Z1161,Z1161⟩,⟨(R Z1971 u118 118),Z6594,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2674,Z7272,Z2674,Z2674⟩,⟨Z3632,Z7791,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3677,(R (R Z7818 u54 54) u118 118),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R u32 Z1215 32),Z5417,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z6668,Z2014,Z2014⟩,⟨Z2795,Z7410,Z2795,Z2795⟩⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨(R u32 Z1426 32),Z5728,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2177,Z6997,Z2177,Z2177⟩,⟨Z2997,(R Z7509 u85 85),Z2997,Z2997⟩⟩,⟨⟨Z679,Z4824,Z679,Z679⟩,⟨(R u96 Z1602 96),(R (R Z5934 u54 54) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,(R (R Z7102 u54 54) u118 118),Z2315,Z2315⟩,⟨(R Z3208 u118 118),Z7608,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z993,Z5160,Z993,Z993⟩,⟨Z1845,Z6415,Z1845,Z1845⟩,⟨(R u48 Z2467 48),Z7211,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3451,Z7737,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z267,Z3761,Z7852,Z267⟩,⟨(R u89 Z1293 89),Z5508,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u48 Z2039 48),Z6894,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2835 u115 115),(R Z7431 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z498,Z4216,Z498,Z498⟩,⟨Z1475,Z5770,Z1475,Z1475⟩,⟨Z2217,Z7014,Z2217,Z2217⟩,⟨(R Z3046 u115 115),Z7536,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z724,Z5007,Z724,Z724⟩,⟨(R u96 Z1646 96),Z6112,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2344,Z7134,Z2344,Z2344⟩,⟨Z3258,Z7628,Z3258,Z3258⟩⟩,⟨⟨Z1028,Z5224,Z1028,Z1028⟩,⟨Z1873,Z6443,Z1873,Z1873⟩,⟨(R u112 Z2487 112),(R (R (R Z7233 u54 54) u85 85) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,(R (R Z7754 u54 54) u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3824,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u89 Z1339 89),Z5569,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2076 112),Z6937,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2924 113),Z7459,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4588,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1521 32),Z5816,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),(R Z7041 u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3100,(R (R Z7558 u54 54) u118 118),Z3100,Z3100⟩⟩,⟨⟨Z777,Z5070,Z777,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6160,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2377 112),Z7154,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7657 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z1133,Z5272,Z1133,Z1133⟩,⟨Z1924,(R (R Z6552 u54 54) u118 118),Z1924,Z1924⟩,⟨Z2628,(R (R Z7260 u54 54) u118 118),Z2628,Z2628⟩,⟨Z3536,(R (R Z7777 u54 54) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z341,Z3862,Z341,Z341⟩,⟨(R u89 Z1390 89),Z5662,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2144,Z6961,Z2144,Z2144⟩,⟨(R (R Z2970 u50 50) u57 57),Z7488,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z646,Z4754,Z646,Z646⟩,⟨(R u96 Z1559 96),Z5858,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z7080,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,Z7589,Z3146,Z3146⟩⟩,⟨⟨Z924,Z5114,Z924,Z924⟩,⟨(R u3 Z1772 3),Z6316,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2428 112),(R Z7190 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3399,(R (R (R Z7673 u54 54) u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z1180,Z5362,Z1180,Z1180⟩,⟨(R Z1975 u118 118),Z6599,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2678 u115 115),Z7277,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3639,(R (R Z7798 u54 54) u118 118),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3701,(R (R Z7825 u54 54) u118 118),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1221 32),Z5453,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,(R (R Z6684 u54 54) u118 118),Z2021,Z2021⟩,⟨(R Z2809 u51 51),Z7415,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u68 Z392 68),Z3885,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u96 Z1440 96),Z5738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2182,Z7002,Z2182,Z2182⟩,⟨Z3006,Z7523,Z3006,Z3006⟩⟩,⟨⟨Z702,Z4868,Z702,Z702⟩,⟨(R u96 Z1606 96),Z6032,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2328,(R Z7111 u85 85),Z2328,Z2328⟩,⟨Z3223,Z7612,Z3223,Z3223⟩⟩,⟨⟨(R Z1014 u4 4),Z5173,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1852,Z6428,Z1852,Z1852⟩,⟨(R u112 Z2474 112),(R Z7215 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,Z7741,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z275,Z3765,Z275,Z275⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5537,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),Z6904,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2840,Z7445,Z2840,Z2840⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4288,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1482,Z5778,Z1482,Z1482⟩,⟨Z2226,Z7018,Z2226,Z2226⟩,⟨(R Z3051 u115 115),Z7540,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z745 u11 11),Z5057,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1650 96),(R Z6122 u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z7138,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,(R Z7645 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R u68 Z1034 68),Z5247,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1899,(R Z6458 u85 85),Z1899,Z1899⟩,⟨(R u113 Z2509 113),(R Z7237 u85 85),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3510,(R (R Z7762 u54 54) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R u89 Z1343 89),Z5581,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6945,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R (R Z7469 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z591 u4 4),Z4628,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u32 Z1531 32),Z5832,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z7046,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z7564,Z3105,Z3105⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5083,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6195,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2387 112),Z7161,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3335,(R Z7661 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5293,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1933,Z6571,Z1933,Z1933⟩,⟨Z2648,Z7264,Z2648,Z2648⟩,⟨Z3613,Z7781,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z348 u67 67),Z3868,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1399 89),Z5692,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2156,(R Z6973 u85 85),Z2156,Z2156⟩,⟨Z2984,Z7493,Z2984,Z2984⟩⟩,⟨⟨Z658,Z4767,Z658,Z658⟩,⟨(R u32 Z1574 32),Z5864,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2301,Z7085,Z2301,Z2301⟩,⟨Z3153,Z7593,Z3153,Z3153⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5137,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1796,(R (R Z6330 u54 54) u118 118),Z1796,Z1796⟩,⟨(R u112 Z2432 112),(R (R Z7197 u54 54) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3420,(R (R (R Z7680 u54 54) u85 85) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z1192,Z5381,Z1192,Z1192⟩,⟨Z1981,Z6608,Z1981,Z1981⟩,⟨(R u49 Z2692 49),Z7287,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3652,(R (R Z7803 u54 54) u118 118),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3661,(R (R Z7810 u54 54) u118 118),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1197 u85 85),Z5394,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1995,Z6624,Z1995,Z1995⟩,⟨(R u49 Z2700 49),Z7401,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z356,Z3873,Z356,Z356⟩,⟨(R u75 Z1405 75),Z5707,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2167,(R Z6979 u85 85),Z2167,Z2167⟩,⟨Z2990,(R Z7502 u85 85),Z2990,Z2990⟩⟩,⟨⟨(R Z667 u73 73),Z4779,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1579 32),Z5869,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2308,Z7091,Z2308,Z2308⟩,⟨Z3158,Z7599,Z3158,Z3158⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5142,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,(R (R Z6384 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u112 Z2437 112),Z7202,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3437,(R Z7685 u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3710,(R (R Z7833 u54 54) u118 118),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),Z5480,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,Z6710,Z2026,Z2026⟩,⟨Z2822,Z7421,Z2822,Z2822⟩⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,⟨(R u96 Z1451 96),Z5748,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2187,Z7007,Z2187,Z2187⟩,⟨(R (R Z3023 u51 51) u57 57),Z7529,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z714,Z4903,Z714,Z714⟩,⟨(R u32 Z1629 32),Z6080,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,(R Z7116 u85 85),Z2335,Z2335⟩,⟨Z3235,Z7617,Z3235,Z3235⟩⟩,⟨⟨Z1019,Z5186,Z1019,Z1019⟩,⟨Z1858,Z6433,Z1858,Z1858⟩,⟨(R u112 Z2479 112),(R (R Z7222 u54 54) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,Z7746,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z283,Z3774,Z283,Z283⟩,⟨(R Z1329 u25 25),Z5547,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2064 112),Z6910,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2873,Z7452,Z2873,Z2873⟩⟩,⟨⟨(R u75 Z545 75),Z4484,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u89 Z1504 89),Z5801,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u75 Z2231 75),(R (R Z7027 u54 54) u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3073,Z7545,Z3073,Z3073⟩⟩,⟨⟨(R u75 Z761 75),Z5063,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z6142,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),(R (R Z7147 u54 54) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7650 u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5261,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1911,(R (R (R Z6474 u54 54) u85 85) u118 118),Z1911,Z1911⟩,⟨(R u113 Z2550 113),(R (R Z7252 u54 54) u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3519,Z7770,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z324 u5 5),Z3848,(R Z324 u5 5),(R Z324 u5 5)⟩,⟨Z1353,Z5597,Z1353,Z1353⟩,⟨(R Z2133 u73 73),Z6952,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2946,(R (R Z7480 u54 54) u118 118),Z2946,Z2946⟩⟩,⟨⟨Z621,Z4660,Z621,Z621⟩,⟨(R u96 Z1546 96),Z5845,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z7052,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z7571 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z883,Z5100,Z883,Z883⟩,⟨Z1752,Z6212,Z1752,Z1752⟩,⟨(R u48 Z2404 48),(R (R Z7166 u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,(R Z7666 u85 85),Z3378,Z3378⟩⟩,⟨⟨Z1149,Z5306,Z1149,Z1149⟩,⟨Z1951,(R (R Z6584 u54 54) u118 118),Z1951,Z1951⟩,⟨Z2671,Z7269,Z2671,Z2671⟩,⟨Z3618,(R (R Z7788 u54 54) u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3668,Z7815,(R u68 Z185 68)⟩,⟨(R u32 Z1203 32),Z5412,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2006,(R (R Z6656 u54 54) u118 118),Z2006,Z2006⟩,⟨(R (R Z2731 u85 85) u118 118),(R (R Z7406 u54 54) u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R Z378 u4 4),Z3877,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1420 32),Z5720,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,Z6993,Z2171,Z2171⟩,⟨Z2994,(R Z7506 u85 85),Z2994,Z2994⟩⟩,⟨⟨Z676,Z4817,Z676,Z676⟩,⟨(R u96 Z1599 96),Z5883,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,Z7097,Z2312,Z2312⟩,⟨(R Z3182 u54 54),Z7605,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5146,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1832,(R Z6404 u85 85),Z1832,Z1832⟩,⟨(R u48 Z2462 48),Z7207,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3446,Z7734,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z261,Z3758,(R (R Z7845 u54 54) u118 118),Z261⟩,⟨(R u96 Z1245 96),Z5502,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6891,Z2030,Z2030⟩,⟨Z2829,(R Z7428 u85 85),Z2829,Z2829⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4148,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5764,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2201,(R (R Z7011 u54 54) u118 118),Z2201,Z2201⟩,⟨Z3035,Z7533,Z3035,Z3035⟩⟩,⟨⟨Z720,Z4926,Z720,Z720⟩,⟨(R u96 Z1643 96),Z6098,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,Z7131,Z2341,Z2341⟩,⟨Z3251,(R (R Z7624 u54 54) u118 118),Z3251,Z3251⟩⟩,⟨⟨Z1024,Z5203,Z1024,Z1024⟩,⟨(R u68 Z1864 68),Z6440,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2483 112),(R Z7230 u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,Z7750,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3820,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1336 89),Z5563,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2071 112),Z6916,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R (R Z7456 u54 54) u118 118),Z2891,Z2891⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4536,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R Z1516 u85 85),Z5813,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u75 Z2235 75),Z7035,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3078,Z7551,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z768 75),Z5067,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6154,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2364 48),Z7151,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7654 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1101,Z5265,Z1101,Z1101⟩,⟨Z1920,Z6544,Z1920,Z1920⟩,⟨(R u113 Z2557 113),Z7257,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3525,Z7774,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z335,Z3859,Z335,Z335⟩,⟨(R Z1385 u11 11),Z5649,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2139,Z6957,Z2139,Z2139⟩,⟨Z2965,Z7484,Z2965,Z2965⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4724,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),Z5851,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z7073,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3133,(R Z7576 u85 85),Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5107,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1762 u66 66),Z6228,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2409 48),Z7172,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3394,(R Z7670 u85 85),Z3394,Z3394⟩⟩,⟨⟨Z1164,Z5336,Z1164,Z1164⟩,⟨Z1972,Z6596,Z1972,Z1972⟩,⟨(R Z2675 u115 115),(R (R Z7273 u54 54) u118 118),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3633,Z7793,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3688,Z7820,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R u32 Z1216 32),Z5422,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2015,(R (R Z6676 u54 54) u118 118),Z2015,Z2015⟩,⟨Z2796,(R Z7411 u85 85),Z2796,Z2796⟩⟩,⟨⟨(R u68 Z385 68),Z3881,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u32 Z1430 32),Z5731,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2179,Z6998,Z2179,Z2179⟩,⟨Z2998,(R Z7510 u85 85),Z2998,Z2998⟩⟩,⟨⟨Z694,Z4825,Z694,Z694⟩,⟨(R u96 Z1603 96),Z5942,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,(R Z7108 u85 85),Z2319,Z2319⟩,⟨(R Z3210 u118 118),Z7609,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1002,Z5162,Z1002,Z1002⟩,⟨Z1847,Z6418,Z1847,Z1847⟩,⟨(R u48 Z2471 48),Z7212,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3452,Z7738,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3762,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5513,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2041 48),Z6895,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2836 u115 115),(R Z7432 u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z501,Z4224,Z501,Z501⟩,⟨Z1476,Z5771,Z1476,Z1476⟩,⟨(R u75 Z2219 75),Z7015,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3047 u115 115),Z7537,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z738,Z5028,Z738,Z738⟩,⟨(R u96 Z1647 96),Z6114,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2345,Z7135,Z2345,Z2345⟩,⟨Z3259,Z7629,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z1029 68),Z5230,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6444,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7234 u85 85),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3501,(R (R Z7759 u54 54) u118 118),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u89 Z1340 89),Z5571,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2083,Z6939,Z2083,Z2083⟩,⟨(R u113 Z2927 113),Z7460,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z565,Z4592,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5820,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z7043,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R (R Z7560 u54 54) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5071,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨(R u112 Z2378 112),Z7156,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3328,(R Z7658 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z1138,Z5277,Z1138,Z1138⟩,⟨Z1925,Z6564,Z1925,Z1925⟩,⟨Z2645,Z7261,Z2645,Z2645⟩,⟨Z3564,Z7778,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z342,Z3863,Z342,Z342⟩,⟨(R u75 Z1394 75),Z5671,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2145,Z6962,Z2145,Z2145⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7489 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z647,Z4757,Z647,Z647⟩,⟨(R u96 Z1560 96),Z5859,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z7081,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,Z7590,Z3147,Z3147⟩⟩,⟨⟨Z927,Z5116,Z927,Z927⟩,⟨(R u3 Z1774 3),Z6320,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2429 112),Z7192,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3412,(R Z7677 u85 85),Z3412,Z3412⟩⟩,⟨⟨Z1181,Z5368,Z1181,Z1181⟩,⟨(R Z1976 u118 118),Z6602,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2679 u115 115),(R (R Z7283 u54 54) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3641,Z7799,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z3703,(R (R Z7826 u54 54) u118 118),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z5459,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2022,(R (R Z6686 u54 54) u118 118),Z2022,Z2022⟩,⟨(R Z2810 u51 51),Z7416,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R u68 Z398 68),Z3886,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨(R u96 Z1444 96),Z5743,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2183,Z7003,Z2183,Z2183⟩,⟨Z3009,Z7524,Z3009,Z3009⟩⟩,⟨⟨Z703,Z4875,Z703,Z703⟩,⟨(R u96 Z1607 96),Z6050,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2329,(R Z7112 u85 85),Z2329,Z2329⟩,⟨Z3225,(R (R Z7613 u54 54) u118 118),Z3225,Z3225⟩⟩,⟨⟨(R Z1015 u4 4),Z5175,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1853 68),(R (R Z6429 u54 54) u118 118),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2475 112),Z7217,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,Z7742,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z276,Z3767,Z276,Z276⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5538,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2048 48),(R Z6905 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2862 u54 54),Z7446,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R Z508 u73 73),Z4344,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1486,Z5785,Z1486,Z1486⟩,⟨Z2227,Z7019,Z2227,Z2227⟩,⟨Z3052,(R (R Z7541 u54 54) u118 118),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u11 11),Z5058,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1651 96),(R Z6124 u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R (R Z7140 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R Z7646 u85 85),Z3264,Z3264⟩⟩,⟨⟨Z1037,Z5253,Z1037,Z1037⟩,⟨Z1900,(R Z6460 u85 85),Z1900,Z1900⟩,⟨(R u113 Z2515 113),Z7248,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3512,Z7765,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z310,Z3831,Z310,Z310⟩,⟨Z1347,Z5582,Z1347,Z1347⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6946,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7471,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4632,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u32 Z1532 32),Z5833,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),(R (R Z7048 u54 54) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3107,Z7566,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5091,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6196,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z7162,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3337,(R (R (R Z7662 u54 54) u85 85) u118 118),Z3337,Z3337⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5298,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1937,Z6572,Z1937,Z1937⟩,⟨(R (R Z2649 u50 50) u51 51),Z7265,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3614,(R (R Z7782 u54 54) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z349 u67 67),Z3869,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5701,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2159,(R Z6974 u85 85),Z2159,Z2159⟩,⟨Z2985,Z7494,Z2985,Z2985⟩⟩,⟨⟨Z659,Z4769,Z659,Z659⟩,⟨(R u32 Z1575 32),Z5865,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2302,Z7086,Z2302,Z2302⟩,⟨Z3154,Z7594,Z3154,Z3154⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5138,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1812 u115 115),(R (R Z6332 u54 54) u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2433 112),Z7198,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3432,(R (R (R Z7681 u54 54) u85 85) u118 118),Z3432,Z3432⟩⟩,⟨⟨Z1193,Z5386,Z1193,Z1193⟩,⟨Z1988,(R (R Z6610 u54 54) u118 118),Z1988,Z1988⟩,⟨(R u49 Z2693 49),Z7288,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3654,Z7804,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3663,(R (R Z7811 u54 54) u118 118),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1198 u85 85),Z5400,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1996,Z6632,Z1996,Z1996⟩,⟨(R u113 Z2718 113),Z7402,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z357,Z3874,Z357,Z357⟩,⟨(R u75 Z1406 75),Z5712,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2168,(R Z6980 u85 85),Z2168,Z2168⟩,⟨Z2991,(R Z7503 u85 85),Z2991,Z2991⟩⟩,⟨⟨(R Z669 u73 73),Z4799,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1580 32),Z5870,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2309,Z7092,Z2309,Z2309⟩,⟨Z3165,(R (R Z7600 u54 54) u118 118),Z3165,Z3165⟩⟩,⟨⟨Z967,Z5143,Z967,Z967⟩,⟨Z1821,Z6392,Z1821,Z1821⟩,⟨(R u48 Z2457 48),(R Z7203 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,(R Z7686 u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3716,(R (R Z7834 u54 54) u118 118),(R u65 Z238 65)⟩,⟨(R u96 Z1241 96),Z5484,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z6712,Z2027,Z2027⟩,⟨Z2823,Z7422,Z2823,Z2823⟩⟩,⟨⟨Z475,Z4092,Z475,Z475⟩,⟨(R u96 Z1452 96),Z5749,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2188,Z7008,Z2188,Z2188⟩,⟨(R (R Z3025 u51 51) u57 57),Z7530,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z715,Z4904,Z715,Z715⟩,⟨(R u32 Z1631 32),(R (R Z6082 u54 54) u118 118),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2338,(R Z7117 u85 85),Z2338,Z2338⟩,⟨Z3236,(R (R Z7618 u54 54) u118 118),Z3236,Z3236⟩⟩,⟨⟨(R u68 Z1021 68),Z5189,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1859 68),Z6434,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2480 112),Z7224,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,Z7747,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z288,Z3793,Z288,Z288⟩,⟨(R Z1330 u25 25),Z5550,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2065 112),Z6911,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2876,Z7453,Z2876,Z2876⟩⟩,⟨⟨(R u75 Z548 75),Z4512,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1505 89),Z5810,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2232,(R (R Z7028 u54 54) u118 118),Z2232,Z2232⟩,⟨Z3074,(R (R Z7547 u54 54) u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u75 Z762 75),Z5064,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1656 96),Z6148,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z7148,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7651 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z1912,(R (R (R Z6476 u54 54) u85 85) u118 118),Z1912,Z1912⟩,⟨(R u113 Z2551 113),Z7254,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3521,(R (R Z7771 u54 54) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z328,Z3852,Z328,Z328⟩,⟨Z1359,Z5603,Z1359,Z1359⟩,⟨(R Z2134 u73 73),(R (R Z6954 u54 54) u118 118),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2958,(R (R Z7481 u54 54) u118 118),Z2958,Z2958⟩⟩,⟨⟨Z622,Z4664,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5846,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),Z7068,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3126 u57 57),(R Z7572 u85 85),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z894,Z5101,Z894,Z894⟩,⟨Z1759,(R (R Z6214 u54 54) u118 118),Z1759,Z1759⟩,⟨(R u48 Z2405 48),Z7169,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3380,(R Z7667 u85 85),Z3380,Z3380⟩⟩,⟨⟨Z1159,Z5309,Z1159,Z1159⟩,⟨Z1955,Z6586,Z1955,Z1955⟩,⟨Z2672,Z7270,Z2672,Z2672⟩,⟨Z3619,(R (R Z7789 u54 54) u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3670,Z7816,(R u68 Z186 68)⟩,⟨(R u32 Z1206 32),Z5414,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z6660,Z2010,Z2010⟩,⟨Z2787,Z7407,Z2787,Z2787⟩⟩,⟨⟨(R Z379 u4 4),Z3878,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1424 32),Z5724,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2172,Z6994,Z2172,Z2172⟩,⟨Z2995,(R (R (R Z7507 u54 54) u85 85) u118 118),Z2995,Z2995⟩⟩,⟨⟨Z677,Z4818,Z677,Z677⟩,⟨(R u96 Z1600 96),Z5887,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z7099,Z2313,Z2313⟩,⟨(R Z3184 u54 54),Z7606,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5147,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1843 u4 4),Z6413,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2465 48),Z7208,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3447,Z7735,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z262,Z3759,(R (R Z7846 u54 54) u118 118),Z262⟩,⟨(R u96 Z1247 96),Z5505,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6892,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,(R (R (R Z7429 u54 54) u85 85) u118 118),Z2833,Z2833⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4172,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5765,Z1466,Z1466⟩,⟨Z2203,Z7012,Z2203,Z2203⟩,⟨Z3037,(R (R Z7534 u54 54) u118 118),Z3037,Z3037⟩⟩,⟨⟨Z721,Z4932,Z721,Z721⟩,⟨(R u96 Z1644 96),Z6102,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2342,(R (R Z7132 u54 54) u118 118),Z2342,Z2342⟩,⟨Z3252,(R (R Z7625 u54 54) u118 118),Z3252,Z3252⟩⟩,⟨⟨(R u68 Z1025 68),Z5211,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1865,Z6441,Z1865,Z1865⟩,⟨(R u112 Z2484 112),(R Z7231 u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,Z7751,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3821,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1337 89),Z5564,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2073 112),Z6932,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2892 u118 118),Z7457,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4560,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1519,Z5814,Z1519,Z1519⟩,⟨Z2236,Z7038,Z2236,Z2236⟩,⟨Z3080,(R (R Z7552 u54 54) u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u75 Z769 75),Z5068,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6156,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2375 112),Z7152,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R (R (R Z7655 u54 54) u85 85) u118 118),Z3318,Z3318⟩⟩,⟨⟨Z1116,Z5266,Z1116,Z1116⟩,⟨Z1922,Z6548,Z1922,Z1922⟩,⟨(R u113 Z2558 113),Z7258,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,Z7775,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z336,Z3860,Z336,Z336⟩,⟨(R u89 Z1388 89),Z5652,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2140,Z6958,Z2140,Z2140⟩,⟨(R (R Z2967 u50 50) u57 57),Z7486,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4732,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),Z5852,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),(R (R Z7077 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3140,(R Z7577 u85 85),Z3140,Z3140⟩⟩,⟨⟨Z920,Z5108,Z920,Z920⟩,⟨(R Z1763 u66 66),Z6298,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2410 48),Z7188,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3395,(R Z7671 u85 85),Z3395,Z3395⟩⟩,⟨⟨Z1167,Z5337,Z1167,Z1167⟩,⟨(R Z1973 u118 118),Z6597,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2676 u115 115),Z7274,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3635,Z7795,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3697,Z7822,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u32 Z1218 32),Z5429,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2016,(R (R Z6680 u54 54) u118 118),Z2016,Z2016⟩,⟨Z2797,Z7413,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z386 68),Z3882,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨(R u32 Z1431 32),Z5733,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2180,Z7000,Z2180,Z2180⟩,⟨Z2999,(R Z7511 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z695,Z4848,Z695,Z695⟩,⟨(R u96 Z1604 96),Z5946,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2326,(R Z7109 u85 85),Z2326,Z2326⟩,⟨Z3211,Z7610,Z3211,Z3211⟩⟩,⟨⟨Z1004,Z5164,Z1004,Z1004⟩,⟨(R u68 Z1848 68),Z6420,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u112 Z2472 112),Z7213,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3454,Z7739,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3763,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5531,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2044 48),(R (R Z6896 u54 54) u118 118),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2838 u115 115),(R Z7433 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z504,Z4228,Z504,Z504⟩,⟨Z1480,Z5774,Z1480,Z1480⟩,⟨Z2223,Z7016,Z2223,Z2223⟩,⟨(R Z3049 u115 115),Z7538,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z739,Z5053,Z739,Z739⟩,⟨(R u96 Z1648 96),Z6118,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2346,Z7136,Z2346,Z2346⟩,⟨Z3260,(R Z7643 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z1030,Z5236,Z1030,Z1030⟩,⟨(R (R Z1896 u5 5) u33 33),Z6446,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2507 113),(R Z7235 u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3505,(R (R Z7760 u54 54) u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3828,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u89 Z1341 89),Z5579,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2084,(R (R Z6941 u54 54) u118 118),Z2084,Z2084⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7463 u54 54) u118 118),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z588 u11 11),Z4620,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1523 32),Z5824,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z7044,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,Z7561,Z3103,Z3103⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5072,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z6168,Z1723,Z1723⟩,⟨(R u112 Z2385 112),Z7157,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,(R Z7659 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z1142 u85 85),Z5280,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1929,Z6569,Z1929,Z1929⟩,⟨Z2646,Z7262,Z2646,Z2646⟩,⟨Z3566,Z7779,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z346,Z3864,Z346,Z346⟩,⟨(R u89 Z1397 89),Z5679,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2146,(R (R Z6966 u54 54) u118 118),Z2146,Z2146⟩,⟨Z2978,Z7491,Z2978,Z2978⟩⟩,⟨⟨Z652,Z4760,Z652,Z652⟩,⟨Z1572,Z5861,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z7082,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,Z7591,Z3151,Z3151⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5122,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u3 Z1783 3),Z6324,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2430 112),Z7193,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3415,(R (R (R Z7678 u54 54) u85 85) u118 118),Z3415,Z3415⟩⟩,⟨⟨Z1184,Z5374,Z1184,Z1184⟩,⟨Z1977,Z6604,Z1977,Z1977⟩,⟨Z2680,(R (R Z7284 u54 54) u118 118),Z2680,Z2680⟩,⟨Z3644,Z7800,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3704,Z7827,(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),Z5477,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2023,(R (R Z6688 u54 54) u118 118),Z2023,Z2023⟩,⟨(R Z2813 u51 51),Z7417,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z403,Z4012,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5744,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2184,(R (R Z7004 u54 54) u118 118),Z2184,Z2184⟩,⟨Z3018,(R (R Z7526 u54 54) u118 118),Z3018,Z3018⟩⟩,⟨⟨Z704,Z4878,Z704,Z704⟩,⟨(R u96 Z1608 96),Z6052,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,(R (R (R Z7113 u54 54) u85 85) u118 118),Z2332,Z2332⟩,⟨Z3226,Z7614,Z3226,Z3226⟩⟩,⟨⟨Z1016,Z5183,Z1016,Z1016⟩,⟨(R u68 Z1854 68),(R (R Z6430 u54 54) u118 118),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2476 112),Z7218,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3464,(R (R Z7743 u54 54) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z277,Z3769,Z277,Z277⟩,⟨Z1307,Z5540,Z1307,Z1307⟩,⟨(R u48 Z2050 48),Z6907,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2864 u54 54),(R (R Z7448 u54 54) u118 118),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4392,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u89 Z1498 89),Z5786,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2228 75),Z7020,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3054,Z7542,Z3054,Z3054⟩⟩,⟨⟨(R Z747 u11 11),Z5059,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z6130,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z7142,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7647 u54 54) u85 85) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1044,Z5258,Z1044,Z1044⟩,⟨Z1901,(R Z6462 u85 85),Z1901,Z1901⟩,⟨(R u113 Z2516 113),Z7249,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3514,Z7767,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3832,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨Z1348,Z5583,Z1348,Z1348⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6947 u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R (R Z7474 u54 54) u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4640,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u32 Z1533 32),Z5834,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z7049,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R Z7568 u85 85),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5093,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6200,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2389 112),(R (R Z7163 u54 54) u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3339,(R Z7663 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5303,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1942,Z6578,Z1942,Z1942⟩,⟨(R (R Z2652 u50 50) u51 51),Z7266,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3615,Z7783,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3870,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1401 89),Z5703,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2162,(R Z6975 u85 85),Z2162,Z2162⟩,⟨Z2987,(R (R Z7496 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨Z660,Z4773,Z660,Z660⟩,⟨(R u32 Z1576 32),Z5866,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2304,Z7087,Z2304,Z2304⟩,⟨Z3155,Z7595,Z3155,Z3155⟩⟩,⟨⟨Z936,Z5139,Z936,Z936⟩,⟨(R (R Z1814 u67 67) u115 115),Z6340,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),Z7199,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3433,(R Z7682 u85 85),Z3433,Z3433⟩⟩,⟨⟨Z1194,Z5388,Z1194,Z1194⟩,⟨Z1989,(R (R Z6612 u54 54) u118 118),Z1989,Z1989⟩,⟨(R u49 Z2694 49),Z7289,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3656,Z7807,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31782 ok31782)
