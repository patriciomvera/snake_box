import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s17119 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 141300532297778) (lf 1597587) (lf 1597587)) (lf 94905178124558541550665754) (lf 14967070935) (lf 3227973)) (node (node (lf 810733705035423890) (lf 1125977980356149262) (lf 810733705035423890) (lf 810733705035423890)) (lf 9445588753034933305504) (lf 16040943819) (lf 878288798419763216)) (node (node (lf 1319065) (lf 111056177938482) (lf 1319065) (lf 1319065)) (lf 121509793849541) (lf 16913465524) (lf 7895918118056491204636)) (node (lf 11879702671) (lf 1777879) (lf 1056881) (lf 8043735266125826129950))) (node (node (node (lf 92369178460297) (lf 1126030759531855982) (lf 92369178460297) (lf 92369178460297)) (lf 4094009373) (lf 1056849) (lf 3424597)) (node (node (lf 12416393353) (lf 84667898675226) (lf 12416393353) (lf 12416393353)) (lf 1468220762757857351) (lf 132507057627309) (lf 927848736225869854)) (node (node (lf 126456052383911) (lf 1126029657402867794) (lf 126456052383911) (lf 126456052383911)) (lf 61028197556295) (lf 1693423836756377656) (lf 6863008536317934354460)) (node (lf 11879702701) (lf 14564270233) (lf 3457297) (lf 9298077849736501100602))) (node (node (node (lf 1171471) (lf 1125974681821265928) (lf 1171471) (lf 1171471)) (lf 4228309023) (lf 1925315) (lf 3162479)) (node (node (lf 981886983952621714) (lf 891802890870865956) (lf 981886983952621714) (lf 981886983952621714)) (lf 128107132035269) (lf 140203907735759) (lf 1135024766928781398)) (node (lf 128104447385737) (lf 8781587041621250719886) (lf 8389615675) (lf 8043744272225569259548)) (node (lf 12416622757) (lf 138003407790235) (lf 3391773) (lf 725157614727577612))) (node (node (node (lf 44531361882121) (lf 882783596854001678) (lf 44531361882121) (lf 44531361882121)) (lf 499769) (lf 132506789404873) (lf 3539321)) (node (node (lf 8117414157133615890572) (lf 909818389697478694) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 181425459019851) (lf 111225898279994892218925104) (lf 5829873772398985314328)) (node (lf 11068532865974057410572) (lf 50033618231379) (lf 14020102025499227422780) (lf 8043600158137004769310)) (node (lf 8120639529) (lf 14832853197) (lf 3522861) (lf 891801247240732698)))) (node (node (node (node (lf 581641) (lf 909834887673495620) (lf 581641) (lf 581641)) (lf 138001394393243) (lf 14967038159) (lf 3211591)) (node (node (lf 954862087519273109) (lf 891794094777843732) (lf 954862087519273109) (lf 954862087519273109)) (lf 1613893) (lf 1925323) (lf 981891931351760920)) (node (node (lf 160531650773029) (lf 127550328815666) (lf 160531650773029) (lf 160531650773029)) (lf 121509793849485) (lf 17114800343) (lf 9297870667660967264284)) (node (lf 11745419407) (lf 5973401625) (lf 2105585) (lf 9298140884738121613342))) (node (node (node (lf 900812294652559497) (lf 738665109035188232) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685107373) (lf 1827025) (lf 3408225)) (node (node (lf 1269787) (lf 1125984577425653786) (lf 1269787) (lf 1269787)) (lf 1035945575462789314) (lf 1080994218401956012) (lf 981891932425502760)) (node (lf 57727112224777) (lf 61028197523471) (lf 2040025) (lf 7600896313666168111132)) (node (lf 11879686313) (lf 67626206978075) (lf 3277077) (lf 9150566947541339553850))) (node (node (node (lf 43433863553039) (lf 693631313932140556) (lf 43433863553039) (lf 43433863553039)) (lf 8523341855) (lf 15638257863) (lf 3408241)) (node (node (lf 51129237069845) (lf 891802891676336164) (lf 51129237069845) (lf 51129237069845)) (lf 128107132035209) (lf 140203773485231) (lf 8043483056850111528976)) (node (lf 8560081976655523119240) (lf 5436465169) (lf 8255135803) (lf 9371927859933582409756)) (node (lf 1499191) (lf 1126021967331803290) (lf 3490079) (lf 882794047046451212))) (node (node (node (lf 79724190736521) (lf 1044913185855258638) (lf 79724190736521) (lf 79724190736521)) (lf 1056817) (lf 136905372803241) (lf 3391869)) (node (node (lf 86441664369572614550798350) (lf 1071947978161930278) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1053962173263995074) (lf 9445818464107210014928) (lf 8043492068447412797464)) (node (lf 15906250925) (lf 46734814781461) (lf 16980599005) (lf 7822257243650597011486)) (node (lf 16711622839) (lf 14832803997) (lf 3359035) (lf 1044923634571608090)))) (node (node (node (node (lf 1122313) (lf 141300532396102) (lf 1122313) (lf 1122313)) (lf 1126004373065261210) (lf 14966972575) (lf 3260747)) (node (node (lf 117659959230610) (lf 891794095583313940) (lf 117659959230610) (lf 117659959230610)) (lf 117111747322053) (lf 1639371844329504812) (lf 900827138327379996)) (node (node (lf 11544101029) (lf 891820483862380612) (lf 11544101029) (lf 11544101029)) (lf 130306960629957) (lf 17114652887) (lf 6862963500321660567580)) (node (lf 16040452239) (lf 8120901657) (lf 3449251) (lf 8043618178033072422952))) (node (node (node (lf 42334217707533) (lf 891787497708077064) (lf 42334217707533) (lf 42334217707533)) (lf 12685058205) (lf 2105565) (lf 3514795)) (node (node (lf 50031738740763) (lf 1044919782925287450) (lf 50031738740763) (lf 50031738740763)) (lf 57729259970569) (lf 1648386740367253550) (lf 1135014320024813612)) (node (lf 92919941079177) (lf 114912858267791) (lf 16712016089) (lf 9150422815860589019164)) (node (lf 16174686353) (lf 67626072694859) (lf 3408153) (lf 88520082333708))) (node (node (node (lf 113811198828687) (lf 76971317280780) (lf 113811198828687) (lf 113811198828687)) (lf 17114325179) (lf 16040911015) (lf 3539313)) (node (node (lf 85837127663781805736230924) (lf 909818389160411174) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8560226109437932765320) (lf 140203773255855) (lf 8855148803294062952464)) (node (lf 12550791341) (lf 14027448525) (lf 1144052860663447770) (lf 8043555122140730982430)) (node (lf 12416639143) (lf 8389369947) (lf 3260709) (lf 88520215904270))) (node (node (node (lf 10403094675) (lf 882783597793673230) (lf 10403094675) (lf 10403094675)) (lf 1564849) (lf 1117024664621465768) (lf 3506557)) (node (node (lf 8191210140627843104910) (lf 1044942872669356082) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 42336231399437) (lf 1007699) (lf 6420178592157042720796)) (node (lf 12684992653) (lf 119311307415701) (lf 14093889002893577404478) (lf 9150422816960100646942)) (node (lf 12416524441) (lf 6376087631) (lf 3408193) (lf 91270270042150)))) (node (node (node (node (lf 40134926016521) (lf 1044946175029739594) (lf 40134926016521) (lf 40134926016521)) (lf 8389107771) (lf 761945) (lf 3490125)) (node (node (lf 10330573028833030774804) (lf 747682206042079258) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 116561924366530) (lf 139104127639757) (lf 1135014318951071772)) (node (node (lf 1324087980348211239) (lf 1062958370959016006) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 8117504253868195217548) (lf 139654621610166) (lf 6862972507520915324956)) (node (lf 3288719377) (lf 14564368585) (lf 3178765) (lf 8043618184630142189620))) (node (node (node (lf 94568470151309) (lf 7305793433487435923464) (lf 94568470151309) (lf 94568470151309)) (lf 4228341815) (lf 1712289) (lf 3178861)) (node (node (lf 120409073901723) (lf 747687701452734500) (lf 120409073901723) (lf 120409073901723)) (lf 110514274869385) (lf 132507192090799) (lf 981894683016511560)) (node (lf 128105521160359) (lf 122609439662223) (lf 8523849851) (lf 8043699236229295472668)) (node (lf 1482805) (lf 138003542139083) (lf 3522841) (lf 137449759055994))) (node (node (node (lf 927837191354318991) (lf 738668407570071566) (lf 927837191354318991) (lf 927837191354318991)) (lf 17114325151) (lf 1908841) (lf 3424633)) (node (node (lf 103914386137229) (lf 1071947978161668134) (lf 103914386137229) (lf 103914386137229)) (lf 50033081294923) (lf 1974385) (lf 8043618164838932889616)) (node (lf 15704998062) (lf 14027432137) (lf 1144052309766652090) (lf 9297942726354516951070)) (node (lf 1499303) (lf 8389369933) (lf 3457321) (lf 1125988427461771284))) (node (node (node (lf 46731190542357) (lf 8707773007988211138574) (lf 46731190542357) (lf 46731190542357)) (lf 1548449) (lf 16846266603) (lf 3408255)) (node (node (lf 270361) (lf 1044943972181000242) (lf 270361) (lf 270361)) (lf 100344827939109294114897932) (lf 16980582581) (lf 7379409283991684235292)) (node (lf 130303739076749) (lf 14832803989) (lf 9445881521099197104318) (lf 8043699237328807100446)) (node (lf 33539064487963) (lf 6376054815) (lf 3522881) (lf 1125991177113255974))))) (node (node (node (node (node (lf 1589394) (lf 111061479538738) (lf 1589394) (lf 1589394)) (lf 11585104751533025091610) (lf 14967070927) (lf 3260741)) (node (node (lf 954848893111279762) (lf 693635709831168020) (lf 954848893111279762) (lf 954848893111279762)) (lf 1614019) (lf 1958123) (lf 918841536031588368)) (node (node (lf 1319057) (lf 1062960569982206002) (lf 1319057) (lf 1319057)) (lf 130305886871749) (lf 16644735156) (lf 8043492070646436053020)) (node (lf 16040468655) (lf 14967038151) (lf 2105599) (lf 8043744273325080887326))) (node (node (node (lf 109961364504713) (lf 639585917232857096) (lf 109961364504713) (lf 109961364504713)) (lf 8389107757) (lf 106390194915959185433296928) (lf 3539285)) (node (node (lf 14563877001) (lf 1044919782925025306) (lf 14563877001) (lf 14563877001)) (lf 118211393167559) (lf 139104127393965) (lf 981891931754414110)) (node (lf 126456052433063) (lf 43435743043599) (lf 13872528070709319761976) (lf 8043600157037493141532)) (node (lf 11879702697) (lf 16711884953) (lf 3490065) (lf 8043708259921224646714))) (node (node (node (lf 2080514063) (lf 639588116256112652) (lf 2080514063) (lf 2080514063)) (lf 8523341879) (lf 15705358530) (lf 3211631)) (node (node (lf 1286173) (lf 90165456814116) (lf 1286173) (lf 1286173)) (lf 114912455598217) (lf 140203907735727) (lf 1135026965952036954)) (node (lf 128105521160329) (lf 8781650092566125297806) (lf 68727731871803) (lf 8855419025868775440412)) (node (lf 12416622741) (lf 999920078253801626) (lf 3473693) (lf 725160913262510092))) (node (node (node (lf 82209907429036952849072140) (lf 891790796242960398) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 499761) (lf 132506789404841) (lf 3187075)) (node (node (lf 34636696870927) (lf 9224281855247157641254) (lf 34636696870927) (lf 34636696870927)) (lf 120410416455883) (lf 132507192107185) (lf 6862891440528599253016)) (node (lf 90673421238059478307602444) (lf 6107619411) (lf 114852675792889672121417788) (lf 7379535385880762466334)) (node (lf 8120639513) (lf 14832853149) (lf 3277107) (lf 909815645750247450)))) (node (node (node (node (lf 319503) (lf 107762944720964) (lf 319503) (lf 319503)) (lf 12819325083) (lf 17114587351) (lf 3162443)) (node (node (lf 14429708435) (lf 81369363791892) (lf 14429708435) (lf 14429708435)) (lf 178125984563269) (lf 1941613) (lf 878288799225069596)) (node (node (lf 160532187643941) (lf 129749620506674) (lf 160532187643941) (lf 160532187643941)) (lf 130305886871693) (lf 17114800311) (lf 9371657643955939688476)) (node (lf 16040452263) (lf 5973385289) (lf 3187075) (lf 9371927861033094037534))) (node (node (node (lf 1155085) (lf 738665111182671880) (lf 1155085) (lf 1155085)) (lf 12685107357) (lf 2105567) (lf 3440993)) (node (node (lf 32437673631771) (lf 882790194863439898) (lf 32437673631771) (lf 32437673631771)) (lf 1035945575865442498) (lf 1135037413930401964) (lf 1135014319756378152)) (node (lf 89464347826477860678565896) (lf 61029271330831) (lf 2039993) (lf 7822257242551085383708)) (node (lf 16174686381) (lf 52232909905947) (lf 3293461) (lf 9298140900131284402234))) (node (node (node (lf 43433863667727) (lf 747674507313201164) (lf 43433863667727) (lf 43433863667727)) (lf 12819325111) (lf 15638257831) (lf 3457393)) (node (node (lf 33537051025421) (lf 1125990074984054820) (lf 33537051025421) (lf 33537051025421)) (lf 128107668906121) (lf 140203773452495) (lf 6862900443329807499280)) (node (lf 8560118005452542083208) (lf 5436448785) (lf 140204713140459) (lf 6862945487022662680606)) (node (lf 34638307680295) (lf 1810525) (lf 3178789) (lf 1157532865769537548))) (node (node (node (lf 97316510998665) (lf 1062927584633176078) (lf 97316510998665) (lf 97316510998665)) (lf 96718788214909369626001440) (lf 132506789159081) (lf 3416479)) (node (node (lf 10551960982613844549646) (lf 1125991174495682598) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1053962173398212802) (lf 9445818464107209818288) (lf 8043618169236979400728)) (node (lf 12684992677) (lf 12544200349672429731860) (lf 16980598973) (lf 7896044219945569435678)) (node (lf 12416622761) (lf 16980353229) (lf 3506491) (lf 1062938033081122842)))) (node (node (node (node (lf 1677860873) (lf 1126008769299300422) (lf 1677860873) (lf 1677860873)) (lf 4094124085) (lf 17114587295) (lf 3293515)) (node (node (lf 117659959279768) (lf 738675006787321882) (lf 117659959279768) (lf 117659959279768)) (lf 954875284611965122) (lf 1639378441399271468) (lf 954870333855924252)) (node (node (lf 12080971941) (lf 1126007667170099268) (lf 12080971941) (lf 12080971941)) (lf 121509793800333) (lf 17114652855) (lf 8043555121041219354652)) (node (lf 131404458746023) (lf 14564384981) (lf 3482023) (lf 8855337967672552390696))) (node (node (node (lf 1207006484530069517) (lf 74772294025224) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 16980091061) (lf 1810593) (lf 3539297)) (node (node (lf 1270046982769180699) (lf 1062934181703204890) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 114912455614661) (lf 1648379043718479918) (lf 927848737702264884)) (node (lf 97318121824393) (lf 113813078204559) (lf 16712016057) (lf 9297996768450533867548)) (node (lf 3959857203) (lf 50033349713947) (lf 3424537) (lf 88520216551438))) (node (node (node (lf 95668115996815) (lf 891789697536802828) (lf 95668115996815) (lf 95668115996815)) (lf 12819292335) (lf 1892551) (lf 3252619)) (node (node (lf 86322065875085) (lf 91264968441894) (lf 86322065875085) (lf 86322065875085)) (lf 8560262138234951729288) (lf 9372026984762366017742) (lf 9297870661063897497616)) (node (lf 12483674284) (lf 14027448521) (lf 1144052860663447738) (lf 6862972508620426952734)) (node (lf 1515703) (lf 6241869853) (lf 3309861) (lf 1125988427059118094))) (node (node (node (lf 1269907) (lf 8707745986390446866446) (lf 1269907) (lf 1269907)) (lf 1564833) (lf 1080992019110232232) (lf 3539325)) (node (node (lf 1318945) (lf 1126007667169984562) (lf 1318945) (lf 1318945)) (lf 59928551710733) (lf 1007667) (lf 6641539521041959993372)) (node (lf 15906349229) (lf 14564368533) (lf 14093889002893577273406) (lf 9297996769550045495326)) (node (lf 16711622825) (lf 8523604059) (lf 3440961) (lf 141298384650278)))) (node (node (node (node (lf 92919001391241) (lf 137449758998610) (lf 92919001391241) (lf 92919001391241)) (lf 4094074925) (lf 761937) (lf 3457359)) (node (node (lf 10330573028833030774792) (lf 9224119719063502241818) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1630279) (lf 139104127639725) (lf 878297595452440606)) (node (node (lf 100617059377319) (lf 1071965570347974726) (lf 100617059377319) (lf 100617059377319)) (lf 8707854109071898132620) (lf 139654621479094) (lf 8043564128240474112028)) (node (lf 3288702993) (lf 16711885013) (lf 3293453) (lf 8043618185729653817398))) (node (node (node (lf 112160656195725) (lf 891787498513547272) (lf 112160656195725) (lf 112160656195725)) (lf 4228341807) (lf 9445732885817342951584) (lf 3195245)) (node (node (lf 837756402579759250) (lf 7305658340891777351716) (lf 837756402579759250) (lf 837756402579759250)) (lf 128107132035271) (lf 140203907735783) (lf 1135017070347386952)) (node (lf 128104447402121) (lf 131405532684431) (lf 69827377979483) (lf 9298077833243826683932)) (node (lf 29140480991253) (lf 138003542139035) (lf 3277083) (lf 88519813251080))) (node (node (node (lf 113261375897743) (lf 738668409717555214) (lf 113261375897743) (lf 113261375897743)) (lf 516157) (lf 66528037642313) (lf 3449251)) (node (node (lf 8117288054694580748428) (lf 1125991174495420454) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1486237360290627659) (lf 62129856946281) (lf 7600977371862391160848)) (node (lf 1417261) (lf 16174948557) (lf 2072701) (lf 6862999530218191224862)) (node (lf 3825655833) (lf 6241755165) (lf 3391789) (lf 738678859909857306))) (node (node (node (lf 46732801155093) (lf 1044913185855520782) (lf 46732801155093) (lf 46732801155093)) (lf 1515697) (lf 15906726091) (lf 3441023)) (node (node (lf 270353) (lf 1062958370958917682) (lf 270353) (lf 270353)) (lf 114912724082885) (lf 16711852213) (lf 7526983236581629083676)) (node (lf 8707709976289488437388) (lf 14295802005) (lf 1056895) (lf 8043708244528061857822)) (node (lf 67624059232283) (lf 8523604047) (lf 3547567) (lf 1157562554328760358))))) (node (node (node (node (node (lf 122889) (lf 10805198898) (lf 122889) (lf 122889)) (lf 12685107355) (lf 17114587355) (lf 3293509)) (node (node (lf 954862087250813074) (lf 747678905359712276) (lf 954862087250813074) (lf 954862087250813074)) (lf 1630403) (lf 16846250187) (lf 963877532305375248)) (node (node (lf 1351717) (lf 1071967769371164722) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 16913170612) (lf 8855148809891132719132)) (node (lf 131403519221927) (lf 1827031) (lf 2105597) (lf 8855419026968287068190))) (node (node (node (lf 109962438246537) (lf 639585919380340744) (lf 109962438246537) (lf 109962438246537)) (lf 8389107741) (lf 1827037) (lf 3318163)) (node (node (lf 101715094446217) (lf 1062934181702942746) (lf 101715094446217) (lf 101715094446217)) (lf 127007486189767) (lf 1135039063399416012) (lf 1080971123556745246)) (node (lf 1384489) (lf 52232104534031) (lf 13872528070709319761976) (lf 7379535384781250838556)) (node (lf 11879702673) (lf 1794139) (lf 3522833) (lf 8043735281518988918842))) (node (node (node (lf 25840603766799) (lf 8707502790911056789516) (lf 25840603766799) (lf 25840603766799)) (lf 4228243487) (lf 16040927463) (lf 3285391)) (node (node (lf 15944730714125) (lf 1125990074983792676) (lf 15944730714125) (lf 15944730714125)) (lf 119310502109321) (lf 132507191861423) (lf 5829873768000938803216)) (node (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 8523833403) (lf 9150566931048665137180)) (node (lf 12685058213) (lf 1126021967399051418) (lf 3490077) (lf 725164211797442572))) (node (node (node (lf 82209907429036952849072136) (lf 909805195020877838) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 466993) (lf 128108608430249) (lf 3219847)) (node (node (lf 52228882915343) (lf 1044926379995054118) (lf 52228882915343) (lf 52228882915343)) (lf 8634058124478226456770) (lf 132507057856689) (lf 8043483061248158040088)) (node (lf 11879686309) (lf 1522266157846528083) (lf 14020102025498287898684) (lf 7527109338470707314718)) (node (lf 12416639157) (lf 14832804045) (lf 3424565) (lf 88521021472794)))) (node (node (node (node (lf 581647) (lf 1126007669787672644) (lf 581647) (lf 581647)) (lf 16845889723) (lf 14967038111) (lf 3195211)) (node (node (lf 100066162573458) (lf 1062930883168059412) (lf 100066162573458) (lf 100066162573458)) (lf 178126521434181) (lf 1639378441600868428) (lf 878296495806578716)) (node (node (lf 160532187676709) (lf 130849266352178) (lf 160532187676709) (lf 160532187676709)) (lf 130306155323589) (lf 16711999671) (lf 6862945485923151052828)) (node (lf 12819226767) (lf 5973385241) (lf 3350935) (lf 9298239963929923944478))) (node (node (node (lf 24740957921293) (lf 747672308289945608) (lf 24740957921293) (lf 24740957921293)) (lf 16980091067) (lf 1826977) (lf 3473761)) (node (node (lf 50029859676187) (lf 891797394118197274) (lf 50029859676187) (lf 50029859676187)) (lf 1646665) (lf 1957999) (lf 963877534184423468)) (node (lf 97318121824421) (lf 100948774286038799349235726) (lf 16712016057) (lf 8043618171436002656284)) (node (lf 11879653521) (lf 52232909840411) (lf 3326229) (lf 9371927876426256826426))) (node (node (node (lf 96217938927759) (lf 747674509460684812) (lf 96217938927759) (lf 96217938927759)) (lf 12819325103) (lf 1958119) (lf 3482023)) (node (node (lf 51129237069837) (lf 882796790993535014) (lf 51129237069837) (lf 51129237069837)) (lf 8560262142083443769540) (lf 140203773452463) (lf 7526983229984559317008)) (node (lf 8560118009301034123400) (lf 5436416017) (lf 139105067032763) (lf 8043537107742221467678)) (node (lf 1396149973103861810) (lf 6241869909) (lf 3195173) (lf 1125988426924900364))) (node (node (node (lf 7674638256168252850312) (lf 1071934784022134798) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1564861) (lf 136904835670185) (lf 3441021)) (node (node (lf 10671579279) (lf 891820483057057842) (lf 10671579279) (lf 10671579279)) (lf 1679437) (lf 9445818464106941382832) (lf 6198817663272125448220)) (node (lf 11611185293) (lf 12544200349672429617172) (lf 9445872513899808129212) (lf 8043618172535514284062)) (node (lf 12416622745) (lf 14832738461) (lf 3350935) (lf 1071945232335880218)))) (node (node (node (node (lf 22541666230281) (lf 1157562556476244038) (lf 22541666230281) (lf 22541666230281)) (lf 4094124077) (lf 778333) (lf 3342667)) (node (node (lf 117659959279762) (lf 747682203894595610) (lf 117659959279762) (lf 117659959279762)) (lf 112163609419970) (lf 132507057873101) (lf 963877533110681628)) (node (node (lf 12081004709) (lf 909835981883523142) (lf 12081004709) (lf 12081004709)) (lf 130305886822541) (lf 17114521783) (lf 9297933718055750565916)) (node (lf 131403384938639) (lf 14564384969) (lf 3514795) (lf 8043618180232095678508))) (node (node (node (lf 1207006484530167821) (lf 1044909887320375304) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12684992669) (lf 1777873) (lf 3211625)) (node (node (lf 1270064576834273307) (lf 1071941381092163610) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 119310502125765) (lf 1648386740299874350) (lf 981891933230809140)) (node (lf 128104984289447) (lf 122609439694991) (lf 16711884985) (lf 9371783744745506291740)) (node (lf 3959873587) (lf 67626072694811) (lf 3473689) (lf 88520619204628))) (node (node (node (lf 113260302041231) (lf 693632411296284686) (lf 113260302041231) (lf 113260302041231)) (lf 12819226783) (lf 1892519) (lf 3375481)) (node (node (lf 103914386186389) (lf 1044926379994791974) (lf 103914386186389) (lf 103914386186389)) (lf 8560262142083443753096) (lf 9372026984762366017710) (lf 7527055287578597376016)) (node (lf 15704899756) (lf 16174948559) (lf 1144052860663316666) (lf 8043564129339985739806)) (node (lf 12819292327) (lf 8389369941) (lf 3326245) (lf 88520618557460))) (node (node (node (lf 1220629) (lf 891790797048430606) (lf 1220629) (lf 1220629)) (lf 1548473) (lf 1117020816129196200) (lf 3359103)) (node (node (lf 270367) (lf 909835981346619442) (lf 270367) (lf 270367)) (lf 59928551661581) (lf 679987) (lf 6715326497336932417564)) (node (lf 15906218125) (lf 14832804037) (lf 115457138711704186097745982) (lf 9371783745845017919518)) (node (lf 16711622809) (lf 6376087583) (lf 3473729) (lf 91270270304294)))) (node (node (node (node (lf 110512261177481) (lf 1126027460996972648) (lf 110512261177481) (lf 110512261177481)) (lf 4094074909) (lf 1056857) (lf 3277139)) (node (node (lf 84628054252200188107194376) (lf 891797393312727066) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5302198343) (lf 139104396091597) (lf 878304192522305566)) (node (node (lf 127005338443943) (lf 1126008766681727046) (lf 127005338443943) (lf 127005338443943)) (lf 8707854109071898083468) (lf 136354878636214) (lf 6862999529118679597084)) (node (lf 3288670225) (lf 14564368537) (lf 3326221) (lf 8043681238323460374586))) (node (node (node (lf 112161729937549) (lf 8781541966586139164680) (lf 112161729937549) (lf 112161729937549)) (lf 4228341791) (lf 1925351) (lf 3244397)) (node (node (lf 981871590655615122) (lf 747687703600218148) (lf 981871590655615122) (lf 981871590655615122)) (lf 119310502125705) (lf 132507192058063) (lf 1135020368882270286)) (node (lf 97318121808009) (lf 8781650092566125297862) (lf 69827377979451) (lf 8043708243428550230044)) (node (lf 11363464596172608667668) (lf 138003676356811) (lf 3293467) (lf 88519813513224))) (node (node (node (lf 26939175854089) (lf 747675606824828942) (lf 26939175854089) (lf 26939175854089)) (lf 516153) (lf 66528037642281) (lf 3473785)) (node (node (lf 8117414157133615939732) (lf 882796791933206566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 181424653697099) (lf 111225898279995991998988336) (lf 8043699229632225706000)) (node (lf 59926403915789) (lf 16174948553) (lf 14020102025499227553884) (lf 8043591150937750011934)) (node (lf 3825639449) (lf 8389369885) (lf 3457325) (lf 747686059164614682))) (node (node (node (lf 1243022086335823893) (lf 1062927584633438222) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 1515681) (lf 1941739) (lf 3506559)) (node (node (lf 1319071) (lf 1071965570347876402) (lf 1319071) (lf 1319071)) (lf 130306155323595) (lf 16980287669) (lf 7600770212876601507868)) (node (lf 1433647) (lf 990910679573102740) (lf 1056893) (lf 8855364983772758523934)) (node (lf 67624193450011) (lf 6375989279) (lf 3178821) (lf 107762944606258))))) (node (node (node (node (node (lf 319497) (lf 127554154201138) (lf 319497) (lf 319497)) (lf 16845873339) (lf 14967070879) (lf 3342661)) (node (node (lf 954862087519248530) (lf 747678907507195924) (lf 954862087519248530) (lf 954862087519248530)) (lf 1663171) (lf 2056427) (lf 1135014318145765392)) (node (node (lf 29140078370853) (lf 1126010965704917042) (lf 29140078370853) (lf 29140078370853)) (lf 130306960629963) (lf 17114800359) (lf 9150296715071022415900)) (node (lf 12819226791) (lf 1761479) (lf 2105593) (lf 9150566932148176764958))) (node (node (node (lf 109962438312073) (lf 693629114908885000) (lf 109962438312073) (lf 109962438312073)) (lf 12685107381) (lf 1827033) (lf 3375457)) (node (node (lf 7969822190145161560200) (lf 1071941381091901466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1035941177416278210) (lf 1135039063399415980) (lf 954870334661230632)) (node (lf 57727112241189) (lf 61028197556239) (lf 2040041) (lf 7527109337371195686940)) (node (lf 16174686383) (lf 51133398212635) (lf 3227925) (lf 8855419042361449857082))) (node (node (node (lf 43432789811215) (lf 7453178237092054122508) (lf 43432789811215) (lf 43432789811215)) (lf 8523341871) (lf 1908967) (lf 3309935)) (node (node (lf 33537051025429) (lf 882795692421578788) (lf 33537051025429) (lf 33537051025429)) (lf 128106595131529) (lf 140203773485263) (lf 6862891436130552741904)) (node (lf 8560118009301034123428) (lf 8781650092016033906830) (lf 69827243499579) (lf 9298140883638609985564)) (node (lf 846777897163456660) (lf 1126020867820175514) (lf 3359007) (lf 88520081686540))) (node (node (node (lf 82209907429036952849055752) (lf 78070828908558) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1056825) (lf 136905372803273) (lf 3375485)) (node (node (lf 52231030431771) (lf 1062940778772971558) (lf 52231030431771) (lf 52231030431771)) (lf 1053955576194228418) (lf 132507057660081) (lf 6862900447727854010392)) (node (lf 11879686285) (lf 1744981) (lf 16980599021) (lf 7600896314765679738910)) (node (lf 12416639145) (lf 16980353237) (lf 3359031) (lf 141297579606042)))) (node (node (node (node (lf 581671) (lf 108862456348742) (lf 581671) (lf 581671)) (lf 16845856923) (lf 17114587343) (lf 3244363)) (node (node (lf 117658348617874) (lf 1125981278890770452) (lf 117658348617874) (lf 117658348617874)) (lf 178126521466949) (lf 1639378441600868396) (lf 878304192388087836)) (node (node (lf 99517413531813) (lf 1126029657402867762) (lf 99517413531813) (lf 99517413531813)) (lf 130306155323533) (lf 16711868599) (lf 8043537106642709839900)) (node (lf 16040583343) (lf 5973286937) (lf 3416479) (lf 9372080983420424912926))) (node (node (node (lf 42333143965709) (lf 747672310437429256) (lf 42333143965709) (lf 42333143965709)) (lf 12685058221) (lf 1810649) (lf 3490145)) (node (node (lf 50031738724379) (lf 909811792627712026) (lf 50031738724379) (lf 50031738724379)) (lf 57729259987013) (lf 1648386740367253582) (lf 981891932693938220)) (node (lf 101716168335525) (lf 114912858300559) (lf 16711884985) (lf 8855274910680699322396)) (node (lf 16174686377) (lf 67626341195803) (lf 3375385) (lf 9298140910026889052236))) (node (node (node (lf 113811198713999) (lf 891789696731332620) (lf 113811198713999) (lf 113811198713999)) (lf 12819325087) (lf 16040911047) (lf 3506545)) (node (node (lf 85837127663781805736280084) (lf 891803990382493734) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7969930299079227113608) (lf 131407143362735) (lf 8043492064049366286352)) (node (lf 8560118009301034107016) (lf 7583965201) (lf 140204578660539) (lf 6862963501421172195358)) (node (lf 12416639143) (lf 6241869901) (lf 3227941) (lf 725164211931660302))) (node (node (node (lf 1220755) (lf 1125977980355887118) (lf 1220755) (lf 1220755)) (lf 1564857) (lf 1117024664621465800) (lf 3473789)) (node (node (lf 14966579343) (lf 107757643006002) (lf 14966579343) (lf 14966579343)) (lf 59928551710789) (lf 9445818463007429755056) (lf 6346391615862070296604)) (node (lf 15906218149) (lf 14564368581) (lf 2089087) (lf 8855274911780210950174)) (node (lf 16711622837) (lf 6376087639) (lf 3375425) (lf 1125988427864424474)))) (node (node (node (node (lf 40133852274697) (lf 111061479604298) (lf 40133852274697) (lf 40133852274697)) (lf 4094124061) (lf 778321) (lf 3457357)) (node (node (lf 1253401) (lf 7453232287984164061210) (lf 1253401) (lf 1253401)) (lf 116561655931074) (lf 132507057873069) (lf 981891931620196380)) (node (node (lf 1368103) (lf 1044943972181098566) (lf 1368103) (lf 1368103)) (lf 8707854109071898132676) (lf 139654621610198) (lf 6715398554930970476572)) (node (lf 8781505959783715618958) (lf 16711885015) (lf 3547567) (lf 8043618181331607306286))) (node (node (node (lf 112711552966797) (lf 1125974681821003784) (lf 112711552966797) (lf 112711552966797)) (lf 16980091053) (lf 1777825) (lf 3309929)) (node (node (lf 102815008792731) (lf 1125984577425915930) (lf 102815008792731) (lf 102815008792731)) (lf 128106595147973) (lf 140203907735787) (lf 981891933633462330)) (node (lf 101716168335497) (lf 131405532717199) (lf 2056315) (lf 8043681221830785957916)) (node (lf 1378133375436881971) (lf 67626072629275) (lf 3490073) (lf 88521021857818))) (node (node (node (lf 113261375783055) (lf 693632413443768334) (lf 113261375783055) (lf 113261375783055)) (lf 17114325167) (lf 15503777959) (lf 3408249)) (node (node (lf 121506572230805) (lf 1062940778772709414) (lf 121506572230805) (lf 121506572230805)) (lf 1663051) (lf 9372022478413690945710) (lf 7527109330774125920272)) (node (lf 15704998060) (lf 14027448465) (lf 1135045110511911098) (lf 8855220868584682405918)) (node (lf 12819292327) (lf 6241820701) (lf 3211559) (lf 909815645347594260))) (node (node (node (lf 29139004497941) (lf 909805195557945358) (lf 29139004497941) (lf 29139004497941)) (lf 1548465) (lf 16040960235) (lf 3383707)) (node (node (lf 270365) (lf 108857154650162) (lf 270365) (lf 270365)) (lf 100344827939109294114947084) (lf 16980582613) (lf 6862900449926877265948)) (node (lf 130304007577741) (lf 121510330671253) (lf 17114816751) (lf 8043681222930297585694)) (node (lf 1531963) (lf 8523604055) (lf 3506497) (lf 141298384912422)))) (node (node (node (node (lf 110512261243017) (lf 1126029660020228204) (lf 110512261243017) (lf 110512261243017)) (lf 8389107765) (lf 729121) (lf 3391829)) (node (node (lf 10268876937) (lf 909811792090644506) (lf 10268876937) (lf 10268876937)) (lf 5839118407) (lf 139104396091565) (lf 918841536971112478)) (node (node (lf 126455515512999) (lf 1126010965704982602) (lf 126455515512999) (lf 126455515512999)) (lf 1695823) (lf 2039929) (lf 8043591149838238384156)) (node (lf 7583703057) (lf 16711885001) (lf 3440913) (lf 8043699252721969889338))) (node (node (node (lf 918828892453732493) (lf 909801897023062024) (lf 918828892453732493) (lf 918828892453732493)) (lf 8523341883) (lf 1892547) (lf 3309933)) (node (node (lf 981886983952629915) (lf 882795691481907236) (lf 981886983952629915) (lf 981886983952629915)) (lf 128106595147913) (lf 132507192058031) (lf 981901280086278228)) (node (lf 101716168319113) (lf 8191291231262545068174) (lf 8389615707) (lf 8043735265026314502172)) (node (lf 101716973625493) (lf 138003676356763) (lf 3326235) (lf 1125988426656464904))) (node (node (node (lf 26939175837705) (lf 747675608972312590) (lf 26939175837705) (lf 26939175837705)) (lf 516145) (lf 1621357445551554600) (lf 3506553)) (node (node (lf 8117414157133615939724) (lf 891803991187963942) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 181425459003467) (lf 111225898279995991730552880) (lf 9298077826646756917264)) (node (lf 59927477723149) (lf 14027399313) (lf 14020102025499227553852) (lf 6863008537417445982238)) (node (lf 3825541145) (lf 14832853205) (lf 3506477) (lf 88521021210650))) (node (node (node (lf 1243039680132513813) (lf 1071934784022396942) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1450145) (lf 16846282987) (lf 3539327)) (node (node (lf 1319069) (lf 1126008766681628722) (lf 1319069) (lf 1319069)) (lf 114912724082829) (lf 16913465556) (lf 7822131141761518780444)) (node (lf 11879702695) (lf 14564384967) (lf 1056889) (lf 9298086841542593069086)) (node (lf 67623924949019) (lf 8523603999) (lf 3195205) (lf 108862456250418))))))
set_option maxRecDepth 524288 in
private def p17119 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f963f387e5050126960038830934706ac27549a186aa0a9a4b3c9670abd267e2c682de933b0704089499b858e0a5a4ccc1c30a05073e2258139039e04824cbc47f0cad265626d845e8b3b1674303499385560aa418f82ad132324cc16e498b83c617a2159c2b3054d261e22482b7054d25f6224897c85430c8415045c98b9209aa2f5c5c90bd525f615b82a892eb0bb41b3829892db027c013496992560b724afc125022125664c38131038a047c09082530501252e0e08958902b25ec2b0481185de0da41474801825204223e5c5690aad1996300862b0925195e14184428ca706e40ad81148c9b11fc14289548c8b165433e463d8ab6136424646358572008a319c1b9021918c626e862d8c961882312c37b0531171611f87ca8b1f15f42c740f781ee17122fdc57d0cad17b607b894a819f03dc06745758afa262a2b9c1eb12bd148e2bf85228ae315ec2b9455f8af615d2290c57b0ae113862bf852081f715f42af406781f6019a031c0fb00c503e62c084e0813b03e404e409981f2026204dc0f9013515862be85608acb15f42b2455d8afa15722b1c57d0ac513762c084dc8bc317ec2f045c98c6217222dfc5ed0b7d16b62f685ac8b3b17b42ce45bd8c4a16f22d5c6250b55166e312859a8c37193430d46178c9a185a2eec64d0bb916ee32285ba8b5319142d4462b8ca618f2314c6650c69108e31984228c4318b421145f98c56108a2fbc629084509ae2fb826a8beb17d413540f58506000a074c0f501d1019607d806481d703d4075458981f618822c2c58112f90b3e1cc82ce8b0707ac4b6431986b20c62036c10300d9037607f80dc852b0a0c14a40db81fe036a06fc0ff01bd0b9e14382e689db162427644eb8b1213aa274c58909d10a4e141829285530a1415442a7850a0a9a172c28705c90bae14382ea814f040405342e9850e0ba2078c0fd01e115e62c185788adb16142b645ef850625d22f4c26b084625a42fc420184d608042f485ee8fe709ac2fd85f8889f113c19d82aa8db701a401e458780e6264a1a3c06900a50d061a38429068110ae36d842b0b0e160c28c81d90fe51fee23e817502ad1fde0c481228e6b0a1c39a46db801e204427a88008857114c22a843d0b0a160c36d8553041e10ac3f9c7f309ea1fda36dc7fb0db620523fdc00f13221fea4c9c0ed0181264627987f28db713cc40046438cca190a36ac43f052914e629c87aa8d9b0abc145404b8daa1b6c02586cc931f11540cb4647808e01243aa44358c26191a169c0a501090b46168843505a526361ac83e10875137e2c084de81c303fc070498b844a158a3d6c5c70b5d034607b8221005a0342335c18902b10786335828c8257078409545a38c62168a310c19f069e018a2e2c3dd0c4217142b24749850a0ae414a40cf87ba08942b280cf0b8b19c431885c48e6b122422146698cd21d2439a80b10e1519a63348775015a1eb218ec2910639198e33184e08cd302bc055878a8b1f08941ee85610b1e19a232dc4470885176632685d88b8303e42e045f384d6026c2f985b38cb616ca4c4c5f304d525ce07c809d00ce19de2d9865b0b3d179e33b85e68b6f18c42db4621844a03422d0c4230b66196c31545938b2616822e3c6770b8d172e4b9862085330a0c14c45c1813a1704068458b8b16172c08449878262044a28bc5870b06114c1c38516930b00ec0bd452588461494317862a930719ac1474975858e0a5232cc28f0b4b25d408545978b2e16922c8c26b0be6164432c852093030a2c335c975021117062e0866b0b61192e2c9864a92ff01cc001497d833e0d3c2704657844a0f7429285650cae25ee335866892f30a3c4bbc607086204324bac5d30c0b189430249738cb619b22dcc5970b71134e22684d292e3160c207843a92db06a408781448e2b25b410c82150e2925b638882230e650aae14282aa859f0d6416747cb8af60f342a38627884615cc33a8626859f0a4416742e385060d4c201897112da10ec171839905311f263e487cb05010c6614883e506311196232844289df1624277497187be0f8414c407180e202022f8c5f104d512ce26d84b292db0d4c4b6843a852f0a0c14b496f8ae6259e4b3826a92db0ad419f496b850a000a4b4c5970c6518be2c886588bb719ac2ed461f8cd6187a2cac5950c5e108a30cc6310c31259e2f786758cee19d22c7c58f0cae14824b2c4570885258e23c84aa92c3115422145e58cb617924afc22f03520a024aec4790885256e20383c292b304bc089495788fe25424aac44f0885254e2418951889a110a4a7c28709120baa2f4c6770bd1253623f8442929715f41ee826b01a217c44a4c66b0b8125062c084df0cc709ac325864d0be918e60b680388c1f198c31c45d58b1618e4246458d8ca6183a215c5850b06121c2158550886316342ea442b890e10c421583c3050e25042214945850e0c1414c49419282114c00788009283250427a8944928f031405a494588a6003c408461d8c8a18724a1c06f00052506218842b078624fe143893d890e110a49dc0c500fd24e633185ca8b33198c2cc45e38c8a178a49bc06900ad24d617782df126724ac14546138c4a184a498c2ef05bd24be177892d85be0a3c495c60b0bfb198c2fe492985220c5a493c15d05e62496062803492470bbc14746098cca18222ebc6650bad) (ReplayFast.packedGroup 6 0x14e423680208a73040c0808022805300a400a87be875f11fc2ab43a981fa04041d441cd81fa040429c81cd0753142c2848092839b14e421982790a6e15b407e80ff039a0ea405880af0a861c221d4c537085a09cc2bc810301fe19741d48591015a1b1c1a783490e5e130439443a983f60e440f1843304f214dc2b685e70afa0ebc1d4871781e62752371c10301fa1b2c0cf876e8cbb03f407f8771015a1cc22f3c0fd01fe278a2c8c10301fa1b2c1a783490ede13043b341fb81fa03fc08086e3015a1b9a0e6c537086609e42b6810301fa03cc21c827f0202073427785e703f61db436c87ab0dd61ea43d3857d09bf08940f18391033e137c2cb85b90fe6038c2c4c589018a02620fdc10301fa03cc0fd81fd0dd202ac3c387890d9e16443c245e7820603cc07f81010e5a1d1c3a286c90dca1d0c0fd81fd0b2315f40f1839109c3067c2c844df8cc213820e6c537085a09cc29c8579086609e42b680fd01fe116453e81ff03f607f454181cd07f31d140558786839b1ba408180f301fe15fc0f183910a46195432e86610bce192c3f98a8514fe137c05583fd07f21b2439e8741039a066426885150e2d137e256810301fa1b3c26f81990f0a130c3aa4a85895a040c07e8a8501561b3c26f83490f0a13043bd4a85895a040c07f86c909be0d243a184c10e792a0e21982790a6e15b407e80ff15021a5c241865a950302ac1ee87888dd303f407f81010dd202ac3724a7f8afe14960f183910a4929f6256810301fa03cc07f81010eda1b643d5872d0dd61ea42be83dd03c60e44291865d0cbe192c26f87a709821e8c1fe83490b2929ee21c827f08d213ba29cc0fd01fe14e43344a7980ca164c2fa4539886609e429b856d14ea29cc29c4a7783b617262e480ea94eb03f407f85470a7a2792539c0fd01fe14ec4f1c9e30ee5261608180ff04f209fc4c24a718fc61f1417987ea931f095c266898e94df06840bd4a6d87c21f2a4f8c3e313e129ae0c4811e94d312241734a6786de0dd421d4a6586060ba2531c48303220562530c2e906a20baa400c4790ace155a22fc2b10252200422f86290b99297e25e835509d9297615c82a8810f0d9c0434a5b831a0604140448189020baa2d4c5a90ba129661d1840305d117ae2238656840706340348281014a0082074c23d040617ac074447388920adc2394a5788da0b3252ac0fd0202294e1c3808e89a715dc2694a51820603f402a4a4f820603f41998054949b149c2804a4b8b662622524c2250ac129162238a448b3f148c317859e948f076404645a580f201dc2d24a458a4e11d2521c1eb03ca0482520c3df08020f0a070c0ed0b0e01cc05d83e301c128fe15f82a693d7068c0d389ea89bf067c1a784de947b0a1414384c106aa0cf251dc4ff0a0608cc0f582808cef078c1c8809b0cee019251cc045048a03aa1f5c283050e0fac2b383168237079c0d1811b029928de0f184e08dab0c1436a4a3586660b9a519c481066e0b9a517c1d5024524162d68606865328bc191c323064e0ca447a4323920a0c8c47e4a31830e0a02517c86d10c60c84432461582da1852516c447127918560aa81570fce1852515c44d088e27a2514c0731129289e15382ab131b10044c64a2189b612424e6c2f10515103620689ac8c2b05b44e6861514420452511c15702aa044408a8a1f044e288a510c22714412896241815492d30bc44b4828e94470934510c1a30501287e08a81eb0221287609f81108c2b05b44e681eb022916fe2df861494370d742764a1987ca10ea118c16b0c7208c408a4a17845600e250ac4570245284e236814e94230abc1464a05940a19aa507c159045205524c6c395131928360b98a0b840e055a504c1750079281e22b8159140b047c0aa824b03ce27fa501c15913fe0552500c48902ad27fe0d48229050104c60818101026200824fec10301fa0624029475188a61d424fdc103020200824fcc43d0956129c1ad84ec93ef062c2288122862710f415c8749052e0aa4153831306a20e4c204843a93eb0bbc16e49f380d21b6c01d89f1846a03724d3c48505d1111623f8444883f106420e841f0a7a08fc4d349b58bb605821d1c3031369029e1d181f5014d25361ca83a1012112e624b84b909d5118627784eb0ada11844a649ef83b2065a4f6c233088611fc2b649eb887e11c23f3c155049a055a215c42b0fcd25662158958931b10ac4c642e388560b8a2b9c42b0ae510ee215843a850310ac14049e989da13a40d389e782d205524f2c9db0f11278e05687328b4b1694146495f88be257c24849e183b204823a8c38705551d3e39c877901561e7a377c6ef0ea202bc3a749df80d2008a4eec487041e055a2e1c5930b8526f624389bc93b71eac055874693b3183c30549d78c5e17e24eac5950cbe13824e9c62b0921274629d8774939f0c1417349cd82da04424e5c8150bed272633a8570938f0e1c15449c5826204424e1c20f0ff5170603b85c092ef25dc14549c188fa110a4dfc47d02ea055228bc97b0bed10ae28b842a937b083c0ac49bb8262047a4dcc1d9024526de23d830b05cd26d623d82e6936719c42b240db81b6037c1188084936301444d649af834e13aa4d6c25501e1007e00f81f1014d26ae003883a93530c8416e49a78ac225ec2f84445888a110a4afc15b12bd1f9e11781a10501)) (q (ReplayFast.packedGroup 6 0x1b1c014872f069e03f408e86690af6038c1fa81fb039a03cc13c8433095a157c33e82450ada179c1e88595072204ac32e424588fe1562095c67912f619f407980ff07a215842ca821f071a1c7427d872a805303f407f811d0cd2038c08180e7015a1b1c34783f503f6073421c827f020213ac27784ad08b2137c2af85550cf618bc095865d14f6119c014870c8257078c1c88522823b040c07f80e7015a1b1c34781cd01fa10e413f811d0e5e13ac27784b909821c6402c8045088a1f4a08ec0e7015a03fc08e871902061b1c1fa81fb075219741c88a370caa171c51c411d81c6039c1fa80ad03f610b407f827f04e604ac2bc83a90cba0e4412083d10e66152c08e8a37131e195402085c701d5090607381fb0722078c08180ff015a1b1c1a7858107ea1c5a095c0ad0992133408ec0ff0d1e110a071c10301fe039c05686c703f603f412f824901c6091412086690e321c8425c850b0e5e19741a780130ced039e07e80ff023a1db407387a702560924122866909721e5a095c0ff023a1cb407e876d0d6e10e413f80e70f4e13ac27784df13b608941ee84ad02021bac09587a90722078c25d81030db2073407985830cd20ffc2af867d0cfe16543f9834903321e8c26287968b0710e413f84eb02061b6407e876d01e612e426087970f4606641fe83490bd1137e13c8433088a15b2073c101023a1bac09587a90722078c25d86b701fe1cb408186d901fa1db413e80f304f210cc13f819f069e137c4ed856d01ce026410e8221018e032c3cc879512e6004400a8791021e160c0a7844b1279039e35b81010dd6040c36c80fd0eda03fc12480e3048a090433486770f2e1e6c2c88011002a046c3c8409981ce0d3c0cf85e904d603242db809881cf067c07380e504d6168c2db8588825712ec08e81010dd603fc08186d901fa1db40e685b50256077c0ed81dd0f221e6c3cc8a7b0a161e9c334834f07fe040437580ff0e5a03f43b680f309f613e43d289db07ae0e344e544bb823a1adc07e876d039a03fc21c827f0b0215ec2be87b90f4e19a44ed841d8a9613ac25d8442825704742ec85b50256073420e45d981fa1db407f8249048219a4285879a8b6b03fc08e872d01fa1db410e82250f3213e44ed441d82021bac07f872d01fa1db4079826b0be216dc4bd841d0f4a0e3403c80988b3f16dc2d1838f0e8d107627b89db07ba1582095c1030db206740cf879114f61e9a08ec1cd020603f407986e9023a02ac10b86cf0256107420c838d071e0e443c087770f0e05ec1fd858f0fe606740cf874d0f6a1e122c7c0fd03ba13ec3ae43fb81fa19cc27b880682f703f407f8239047e1d842858668825703f408e80ab02061b3c10b86e9039a03cc07f83fb0e9a00540ce81df0b1e19a42f287850b020d3c0fc82390ec2142c3c3845d0256167c033412b83be067400a80fd01fe09e413f802b005a0314377809d02f616d408285d9025507e60ef819d002a09ac0fc85a30e81179608180fd0d9e03cc21c827f09d6130425c877b00b21d541a4864704761ecc53c458f8dd2077c08180fd01561b3c0ce8015042e03cc21c827f0af608fc0fc87f304d6031433f85a300ce105c1a7855f0f0a12b427543fb81fa047405581030d9e1ba40e680f301fe17941fd825d03b6078c0ee87610f0e1d7453d8785069e142c334850f0f060fdc2b8867d0b2a13e454043fb823a02ac07e86a3039a03fc1fd8239047e1d8433489e30f1203f4285858f0f0d191621682730c89278e13c84330ada152c28984428c8b15e4270c4870aad12e621c827f098613aa1fdc11d0156179408180fd0d9e073407980ff04f210e4219827f09c2066c0cc819f0dde1d543c284b909d61ed425684c509861ddc3bd86690ab20d341fd856d0abe2a0432244e1823a02ac07e84e10eba1ba408186cf01e6179410b89890b661fcc33989e309fa284c3c044e181e6047405585e5042e26242d986e900ee138404e4a1380f2004c04e49e3823a085c05581cd01fa2a04403c5610f111ed621c827f08d613ba3a3c017069a1d1604e8741818a019a2f2c0fd0b0215fc3c28a7b0f0d138608e80fd01561ba408180130d9d06f62428442823b1ba413e810301fa03cc07f827f02021c0c364823d09c21d1c08e84f909ee1c7c044873f0426077403d838d0f6a07e43878a7b0e86067c4c485b30bca02740de8011002e0414509873683f300540ce8a4b01390476219827901fe13843a3856d01fa1c0c11e86970dd210e413f87450e8213bc3a189e30a9629f410a821303f21c4c38f8443023a1c3c22e8806823b09f413f810f028e04740ac4a7d81fe040c364819f0722078c2bf80f30fe6198451b49e381fe13843a3843304f21cc42b6474181fe10cc13c856d0d2e1644398c4870ab116462a5865a89c303f407f8703047a1ba410c85910e8a078c1c884e08a430e4451b44e18afa03fc08186c9039a03f4079843909c2116429186550cc219d43f9819b0332067c389871b0e86268c26184ad0a4219a2270c57d01fe040c36480f3087209fc27784e10e85164610c857d0ab603f407f8703047a040c36486e9039a03cc21c827f07521554334881f0b2213bc40e874309b6067c29086790cfe25ec3f9856103ba0f5438f872989f61cfa2c8c1cd01fe040c36485390f7e005c00a873708da1c3a29cc1030202) (ReplayFast.packedGroup 6 0x16427784eb023a1db434e853b00ee1dd208ec0fd0a8614f4351878b00ef12dc32d40598ede1e142a1878c809301dc07e80ff017e00a40248059023a12e43be84d10256156c270411d80b2012407e81bd08fe04740e686a504821df20e6c0fd087209fc27784c10d42137c3bf41bd80b2012403b802901fa03fc05f842d020610e413f84eb0efa04ac2ad8557090a014c1a1412b8fd61fb407e8103087209fc27586d10ade03fc25786410c1e123424782ed005e056c01f87c480b3012401480fd01fe02fc2ac8555090a156c3f187eb020603fc02c80e385da00ec538405985ba1754305404980ee00a407e80ff017e038c398831f020603f421c827f025613ac27784b900b21f3c0de86d300921d620dec10301fa06f4024868109bd06f634d844482570c7c08180fd0da21e342a5812b0eae039e02c80e6825703f408186d10d4a1e142b787eb02fa04ac3f681b3899a110a095c31f020603fc25886410c1e123424782ed005e0b640ad82e5007e211a071c31f005203f407f80bf0ab604743f68557090a038c3f1411d8ab60eba03bc02901fa03fc05f8103087209fc37b87030d161b1403b870509d613bc26f87090a861fbc2aa84b90982047203bc0fd01fe1c0c37b80bf005201dc384854309c21fba071c32714a21f3a03bc0fd01fe02fc01487eb00ee1fb426d87e902061b141a7819f0d16040437087030dee1edc0798279086615b42c885370e1608fc1f980e30de613e427e87070dfe0e442e240e3842607740d9820080ef03fc08180fd0d8a00a405f8279086601dc384856d048a038c26684cb023b1bc402c86fd01cf01243e740e3886609e42b6847f01fe03f4345844280ef03f407f87030dee02fc014855b0a860ebc3f7402981fa03fc13c8433039a039c01480b1015e038c08e84ad00ee19a4122823f0ada157c384867907a2086440a407781ce00a405880af0256047407180ff020603f436280770e0a0d3c2c081cd01e609e421985770ada1c241e882191395047607e8101023a06f42888513012506f608e843d01fe039c01480b101fa02bc03b8705039a156440f882109b6207422584490ff2003c409412b81fe03f408086e107120e4438085090e0d047607180ff01ce00a4058810301fa02bc36280770e0a0d3c0cf858102021b840e680f3023a1c241e882190ac219c42ca838d07120e4437f87010e0e13ec28486f30cd2077420f411d886609e42b680e7005202c4057873101fe03f421982790ada1a2c2a5844281c7039c01480b101fe03f4057868b085a09cc1f783f3075a0eac3808669025603fc0738029015e02c407e83f10dfa0fcc334868b0866132c071821904261c244f686f281c700a407380b1015e03f407f83f30cd20fc437e84d10de208ec26584ad02021b841f787010a121c1c0f181030d8a01dc382834f033e0734079894108b61be415185770a2a204c091800f0ff101de0738029015e02c407e80ff087209fc275807707e60fc433484c10df901de0738029016202bc071807701fa03fc345843904fe13ac27784df0e1208641e8857d039a03cc4e540e381fa040407f86e1071e0e4437c811d0e0d01de01480fd01ce02c405780ff0d1610e413f84eb09de137c38482190afa12b408186c502021b840e680f3082e0d241a686fd0df2038c262811d0cd21bc4383823f0332078c4b3402981ce073408180fd01e603fc13c8439086609fc0fd80290d3a1bdc365821f00ee19740f181bd082e0d3c1a4834d0ede1d9c3b184eb01c6131423084ad0cd21d4c2f38247033208944b341bd81fa00a407381fb01fe1bdc03b865d0722087c1e980f3037a19a41f983a98b2a197c51b41bd81ce07ec03b865d0722078c10f80fd01fe00a437b83d301e606f44ea43a78b72165c3a241bd81ce03f4014869d07de0eb41d583f10ed61d9c0de831d898e09062658442837b03f434e842d04e604ae2bc8511037a205a071c43904fe13042754077843e03f401480e701fe04ac03b80e307de0fcc3b585090cd1087e07e80290d3a073407f843904fe16042bd857d0f721dbc334841d0ee501de07e802901fe1bdc07381fb071a0e241c787690ed61d8c2848669023a1b8c12084fb0a1e13dc3ad875f0bce087c03b81dd048617b2120c0fd02061b2c07f86f7087210cc015802f063a1d9208ec43904fe0472095c0fd02061b2c21c827f069e0d343b78763023b119c27740e381ce03f407f80290dee0f4c0798595084619c42dc80e701fa03fc01486f707a607ec0e680fd02061b2c07f86f714921dcc27b84f90ed21d6c0ee8a128053039c0fd810301fa03cc07f82790866040405683f50d8e0474334857b00521cbc1a780e30ada1564242812b0cba13dc27c872b0e3a02241e6838d00f617dc3eb861f07660daa095c43304f2038c2b6811d0ab2121421e810301fe039c05686c700521cbc1a780fd0cd215ec1fa81fb0872078c1c883a9074e116c392812b01fe039c056802904821cba1d3c0f31032148c1d389d68753147c08180ff0d8e1cbc1a780f3087210cc22c846f0a46197c2ca812b879e0f3439389290e55038e071810301fe039c05686c700521cbc1a780fd023a19a42bd83f503f6073407985e70aaa0f4440f882109b6207409585250cb904ae08180ff0d8e14e43df8017002a1c94236870c81c7040c07f80e7015a))) (q (q (ReplayFast.packedGroup 6 0xeba0b1c059013202ac07e874d0eee040c36782170052122c21c827f082a088426e831708d613b40b182470ac6047426084c30c8e1dea0b1c10301fa016404c80ab0d9e085c3748029091603fc24f849d0dde1de4016816301a2169417c4221808203f402c809901561a8c014842d01fe10e413984ad06561dec1a282a3054a1e0c1fb8669019b25742bc40cb81e6026410b85f1018e1fcc33985f50c96164c08180fd00b202ac3678029091610b407f8273019a018c20a802d005e1bbc3a784a30942091c18b8563037a14dc08e84ad0af1031e08180fd00b2026405586cf042e00a424580ff06960d3c3a7831709421bbc01689b481330164014810301fa03cc07f843904fe040435b876d0dd61b6406380cb044209142bf839110020cdc334824901321e9c133845909da11dc1fc87a3082f297c22143f981e6016407e876d02061b6408086eb044209142bf83910196031c07f80290d6e200419b8669049202643d383ff09160d2402380cd03361e5424f824707ba16544d940cd8bea17a42c980cd00c5099e2bf848b0bf6148c3d58661093e1fcc0cd8794844301642ec80cb018e040c36c81010dd603f43b686b70052122c07980ff10020cdc334857b04421e9c0cf80990fe610641c686730f4a159427b87aa844300a435b82e48197031c08186d902021bac07e876d00b200a424580f301fe099c0ed81e303ba080412287990a1619a41ff84f909f6091c3d283dd071a01e42b280f70ce200b401785950f2a1d3c1a784a10f4d031e02c802904c2098c11080cb043a031c11287950f321eac24f87a707f2040c36c834f02021bac4b9838d07221e9427d824487f31e54014849b0f32040c36c81010dd61adc13e827f0022005400b87910f3a0fc60878465029d0fae2b2834b0a2d0ebe0cf834f0cc50eae07f81030d921cb402c80290336067c389849f062d0cde216827302bf057c2bc431d893a29ca16cc34f0c5a1612030c0fd01fe01640148801063a01ec056869d05b219a41f9857b02061b2c1e981fb01e6040427b84f901121da43ad838d00f20774030407b80b20c740fd80291002122c08180fd01e603fc080868f0d8e1bdc16c83f50cd215ec19b84f709f20224395871d079a0e340ee807b00c31f641db83b50fae0dac23d80770c46187c3e185b90bee018404e433781fa03fc37b824907ea179c53983d1066e157218ec0291002016424580fd01fe02bc058868b05b219a42a383f3047e0c74384821901f703ec19bc9c90ccd0c7607e810101fe1b8427b84f901121bfc379831b80f61f6218bc0fd01fe1d0c055878485cb10e413f852702be13b216cc42d04e615e428384770885091602c82450f51091e02c80fd01fe2792122c0fd01fe0fe2100c05901fa03fc3cd875f015a1c8202cc029100201620e6c337090106f60cf84dc82bf11dc4a8412b833e0d3c31840e98722262a071c47b00ef0c2c174405984f203f407f80bf0fde09f403b404b8b86019a024c10301fe00e2019c141022100a601981bd01fa03fc05f802900b2038c08182790866056c01f87c5009200b439c8727009614dc2a1856d0e75012e07e80ff017e00a40ad87ef090e055a024c0fd01fe02fc01487eb037a040c0ad803f0f8a057c02c80e3009210b421c86d70dba0fd409587ef01d2012c020833f0c9a0d0a095c10304f210cc29b85430ada1b7a025c04901fa03fc05f802900b2038c0de81030dba0fd434186d70fd6056c01f87c502be09fc3f780e9090e15640208201009500ce07e80ff017e00a43f580590fc6038c0248103039a1f6c31c87c502561fbc270855b092618fc2cd861305ba00cc18f810301fa011c02a87ce8403263c22141cd81fa03fc05f802900b2038c0e684e10fde06f410085410a7e1e7a120c52708dd087e293847084030734270802901fa03fc05f87ef037a016407187a10a921eba0e6c105037a09e4219856d090e26140ab41bd81fa03fc05f80290fd601640718103087210cc18d8317050600e40ad812b0fde121c2ac893d09c205642b784cd0ab616440be87ed09261fa431d84db0c8612c2095c02901fa03fc05f827d04f201de13f827309e21f9202cc0fd01fe02fc014894f00b212240ac8287085a10e403b87dd031225941a2407784fe12240ac8273022e065c527800f0fc101662448159129e0a1c2678442809300a407e80ff017e012402c8077037a04ac14385770fd61fb426d85910fd104ae0de807700b2012407e80ff017e00a43f5843901c604ac3f684db0fd207342c840e3820603fc071412b825601620e6c3eb0d3d06f62708058825715dc03bc73100b300a407e80ff017e10b413987ef00ee01642bc811d823a150c29e878a823b27443b6405981fa03fc05f80290fde01dc02c812b0eda1a743a9853b023a1dd2095c0fd0a8614f435187550f16047626684c90885016607e80ff017e00a43f78077020604742a1853d0d461b3c3c58059063a1dea08ec0fd01fe02fc01487ef00ee040c3b6869d0d9614ec02c8775063a1d9a073c4c7088501de07e80ff017e00a43f7843304f215b43c485490ee501660be810301fa0c7c0734049805203f407f80bf020609e421c843304fe01242b687ef00b213ac03b87890ee61b4c2a3878f097213040e680e70eb101de13f843901fa10cc13c80490ada00a407f80bf0fde) (ReplayFast.packedGroup 6 0x3fc37b80590052200434783370cd2092401781030d8e07ec00a857f01e60f441e783cd00c2179c393872b0e5e128c27e819f0e221c7410d80c680c303fc1e883cf0bce12743934047808e108c2cb806480bf040c07f86c7091603cc20d834b0e4e128424e87150bce1fcc339856280bb11742c24045802e0d3401fc3a70845005600a802f00b200fc05680fd015e1dc434e83d30052122c07f843904fe200419b80610cd2179c1f98a73044a15943338675008a097c371855f08d212b42764045807e016401780af015a03f43b880610bce08941e9802909161594333867501fe200434e83370cd229cc1f9804504ba15c2022c03f00b200bc05780ad01fa1dc403085e7044a0f4c014848b0aca19cc07f88010d3a0cdc334857b01e61fcc02282430401011607e869d0a1a270200ac02f00b200fc05680fd015e1dc434e81010dce040c365802901fe1d2c00a8801066e01843348a7313f61efa01fc02f00b201ec07e80ff0cba02c4383402f80b200a408180ff005e1a5c39686c9007e067c18b804505ca0912022c029005e00fc02c80ff0e5a040c364819f062e011413281010dca0e4404d802f007e0eac12380ff02061b240cd871300520164396819f062e128439c83d90696098c13480fd0e06122c07985b10b6625ec2fc856307fa026439e404781ca168404d404581fe040c364819d0e1e066438d819b0e260404372827d087209fc008801700be017439b846b029e05342768179032a1f0201fc0ff005e040437281030d921cb434b802904fa09fc031806704c2085410987130e3e126c27c8245072200fc04d8011002a005c38783f10e6d00fe01480ff005e1a5c01f804101fa1c0c08186c9008a1c6c023873d01561cb402c86690112039411e89c90b5d031e1c881e30be502ae216827f04e613444c780cc80cf019c044c0ff005e03f402c872d0d2e0224014403f81fe00bc396805901fa1a5c014803f011314dc19b85450cd100fe07f802f02021b9408186c9002600fa033c10101fe00bc372806300ce09140f1857f0e5a03f4381823d01e62624317810101fe00bc37280670a420912033c10101fe00bc3728029100213e427b871f0e7e022418d403f81fe040c01786c9007e01942d181010dca019c33b824480cf018c07f802f0e5a03f4381823d01e602ac063826b0426019a063c0ff005e1a5c02c802901fa15ec3dc866908f2141c22140ab820203fc01786e503ba019e27c871e80c703fc01780fd0e060164031866900ce02ac20a872d048e086411e8029091603ea031c0ff01fa00bc38181030d92018c39e80c7008a1c6c2688644818f00bc07f824700ce03f420a872d043215f4381823d02021b940798a770e46142c12281e30b91018e07f802f048e019c1ea873f01fa01641ec874f082a1cb410c857d007e1c0c11e81010dca040c36480f3008e29dc391850b048a078c2fa85930c3601940318011002e00ac39b8319059e0b5c14d832c8157091c07e80ff005e1cb434b8059005210b413985370a7a057c334406781fe00bc3968247043215f401f80fd0e0608f408086e502061b2402c80f300ce14f433480990e7a011c1fe8a7701d21c8c2858244813314dc216827301fa03fc02c8247005e1cb429e86690af2113434b80e680cf03fc017872d043215f401f80fd0e0608f408086e500b200a424580f30ac619c433987f303b6078c0ee8723048a1c7c285866907fe16541c68728807f03fc017872d01fa1c0c11e81010dca040c364869700b200a424580f304fe108420d834b069e0d243a783170e7a128424a849d048e1c5401f85630ce61fcc0ef81e30e1e09142348416807f016421680fd01fe09cc29b853d0cd213042bc402f80b200a424580fd01321ba405580c9007e031c12e81fd02f609141c8802f048e2a042ba866d0b66026c02c8099015603f408186cf0dd2032401f80c704ba00a424581fd005e2a0412385750ce2167c3bb866f0c9608ec3aa82390ec2004400a874d023611642358585062d00be02c80990dd202ac064803f018e05ec122839101fa03fc11f866904761d5411c876102061b3c10b8029091610b40798439023a0c5c1a780670dde128c3bc802f07b6058c32785a30c32165403182f7064a010416b877b09a20d0a0b1c10301fa1b3c1a786a3085a09cc0de80f9895a15e4289893c80cf0d3c01681610bbe176c2d1864900ce03e4008801508b2046c3a6411d81fa1a8c216843904fe09cc26184ed145a15e201fc10301fa016404c80ab0d9e00a407f85810afa0c5c3c4849d093e1de401f802f0f61032608180fd00b2026405586cf005210b407f8273033606640cf86ef0eaa0c5c24b849f0192032e26185570af1032608180fd00b2026405586cf033e0c5c01480ff03361bbc2508779005e127c1238555023a1fec3e640c781fa016404c80ab042e1ba407980ff018e10641c4838d07221e0c3c082450a12163c33487f307f613dc53a40c781fa016404c80ab0dd200a424580ff018e076c0f181dd0ec209143ae850b0cd213e41238a8114ea15d433386750ae20fdc2878782818f040c07e8059013202ac36782170dd200a4245843701e603fc21c85f50fe617c413585dd0c2e192c33989490b6e167c3bb80c703f2032c0b185e915020f6c06483d70e9e02743c0849d00220a4418b82d508b2)) (q (ReplayFast.packedGroup 6 0xcec0c8844f0116016a00fc121003e024a12dc2f104b50b6e4fa892b12450b6652181c684930574493824902190aae1c1833905550b56193891a859f0f0417440fb82fe03ea15fc15d054903ee0c380fa854b0bd40628243051d05e60bc828e854713c447f429f80d200ea13eca350666293c51382ea84d70ecc49842698c02180c2c6861d06d20ecc1b2829f05c10856037821484cf01cc44f426580e6228a131c20d02b10986037888684bf285c06e425d85ea096e49d8905051d094e08680350493166c2e94247801a216a122c06f1115090e2ce8034848301cc450423f80e6229211ac23502ad08f632185cc84770f0417542398376042a112c00f0443002441741498ab6052210fc8c3043713cc465421980d2008210bc06900710856039888284270744091420180e6229a0fec009106d07ee00788d683f3049c4ca41e380de22120efca050fed06f6037888c83670624014419f89ea218a0cec021055a04944c0412f825e12420ccc4f31101065627884f510dd064e27a885882c701a4174816313e505ee0ad845e82f3274c3004129824e04a4417416387c600ea0b0c1750db5057e1d9881105de267c300414f801e21d20a6c39306f9037601c803d07da03720a5c16702ad05260868493025f18ac2e740d981b205c401c412b83ae064c091411d84ae146208dc24b0501031e17f80c6821f04ec09040fb850203e60e88137024103de0d2806c81e715bc28c40e98aee1462073c37f055103961ef83e505d1033e17782da819b029401340cb857e0aa2064c171007d031e184843a81630f1400a40af82ce060c0aa40ad84a627ba055ca071429027611280f680630d44018409986062962044c43d145501ee2be80ce80f3111c1204077888e087a033c47b14c901960a5827b0291018e23f84d280c3121c506405f89120ba202ec40f147901662248a3e803f0e8400f40478242048c097812d1461011611b83e70ad900fe2438a0a80630d4c14a402f879210941e3402988aa26e200bc43d05f60a541a982e6802b03f407f8059008a19a40178017016202bc0148031002a0fbc38085110d16257419b403181fa03fc05780b10d1614dc19b401581fa03fc02c80450cd200540178017015e040405886e10722040c362857f0052122c21680f304e6011c12d823904761bd4378805d00621c242b186710b2a0d2c1a786fb0e0a12540654031805200542bf8059005e005c05780b101fa040407f86e10722011c12d80450cd208e437a823b0de2017401f85e104be040c362868b091610b4079827300be1bec01886ef093e1c1407c812a806300c40b0405f8932128c0ab405d81fa03fc34583d1079e1c2437d8499036610b413985790a262572023c0fd01fe01640228669002a00bc00b80af020202c437081e30722040c362868b0afe00a42458437085a03cc21c8273008e194402e86ef042a066c01f841b07a20f3c1e687090df61bfc24e8705075e137422c845b095a1be42bc829112ba114c166403f8ce6122c07e80f301fe108c2b1803f0e11017607f810301fa1b14079805d08460d2c1a786fb09421c1202ec0fd01fe0172023c01500b200bc00b80af01fa040407f80b10dc2078c08186c50afe00a4079805f0dde011c02ec3d1079e1c2425186fa808f016407f80fd005e005c05880f3002a15fc05781030d8a040437081e300be1bbc1c8868b0052122c13e827f008e1c2401f86210c96126c24f8705033e0b6402e85e908b21bb410986f3021e110c22a814680bf08540cd87f2808f005402c802f002e02bc07e810101fe02c437081e30722040c362857f0052122c07982190ac61fcc338819f0336165438286ef0696128437d4045802a01640178017015e03f408080ff01621b840f1839102061b142bf8029091603cc2a383f3047e011438483d10432158c33886730b2a1fcc1a5834f03361bec38284a10ddd011600b823f005e0fcc2a3801500b202bc07e810101fe02c437081e302061b142bf802901e601141e786fb093a128c38286ef033e08544b74045805201640178017015e02c401f823f07e6151c00a80fd020203fc37083910afe03cc313403f81fe040c07e86c506960d3c37d849d0e09005e00a857f005e0164014848b020603f407980ff03f60e440f18801008e02b41e986cb0d3a0cdc33483f300be005c1a68045007e1654131819b0ce21594377849f0bcd017e01780fd01fe01640148801008e02b434e83370cd20fcc08186cb07a600540fd83910afe03cc02f834b0751017e0178059008e02b407e876301fe00a4400869d066e19a41f983d3002a07ec0f183910afe122c21b843904fe1d9402f8061051200fc24a849d0bce17ec22c82cd12aa13b201fc0fd02061b2c079876f0dc60d3c01f406181fa03fc02c8029100200bc02380ad0d3a0cdc33481030d960f4c00a81fb03c60e4413e827904fe09cc0308769052220341db8a731012126425180770dde00b43e4406180f202741b6861f0b61017e07e810300261b2a023c059005e07ec08180ff0d8e004c07e80ff00b200a4400868f066e19a401786f707ea040c363801503f6078c1c8857f091603cc03080630e5e011c131819b0e22128424f872707d6179a023c0ff01e607ec08186c701fa1bdc1fa80630e5e0924023834b00be0c743934063833e0d3c023406181fa) (ReplayFast.packedGroup 6 0x4041958a470fe10d96193833286c710b408180fd08722944029819106790cae049832a865b1fc4195ca55001e1ffa170c00d0ffd0a8652782a085bf00143dd42db86060a52152c2a506fd00560a88014816310b40584093820603f408084f505c21ef416f82db01260764195880f0c6a0df440542db89ea13cc40d82df00020dfc27a82da8657003c3fa42e189e613d440d82e100020024192880e85c313d416fc0fd0202023404781d905b70e1c3fa800f101d0afe2268519096e11ba15dc28508f206b2152c0fd0202000452342a1800a1f4213fc37106ee10ea13cc58d0b4d09a621e84a4827b059409e811083cb082c0ac411b83ca046a133c56708f220042a9840507be0f0a06fc081010a0fa406f418f87be101421d4183831e060a132c26511d622641db88e084cb09941da83b1112d0996196889a84bb0d5426289ae847f12240aa4235846a02ea096c12d02ca044210ac2f105bd07a60f281e90a01084614b829507262862100c2bb134211ba0fdc3050529077e2248442835b114c22140fb88aa03ea04ec57d0139026623d809881971124065418988a6271a0c1c183050102ae4fe80aa82f3159c2a8416f88aa06244fe81de82c70d744d1410f8896043a09cc487089604e2044c2870005015602a84f5042a0da40d683cd0112099c152800102c60994157828d0bfe1804304858d02de255c100416f86420a841b182e082c7015427a821506d206b41e6808904ce0a9400089570cb6080423c832105b608fa0afc56712c502260d6805509ea0f341528485000225840078a2880ab0a94243815f09ea000402a836907a901560af8055011213d400082f912c207ea0afc055011213d40d683d302be23d202ac26906d20a9404484f5035a058c02a825d090a00044b083d1001e212a02ac2a5000212144b08269035a0a9427a808906d2058c000895702de015400788d880ab09a40d682a509ea02241b48163055e0a3400685ff0c5212144ca81250152003c00488b90fe2217441682bf10960154051821882df12140b74163890a084400084850cb6255c1bf88c1119e23f447c84db00ea12140548007001620c443182bf109e03240b1806905da03740ad817884d30a9424281ad09ea0f5c1e94211820a09741b2416f801e0f22044c08902dd07ee00788d082df0a94243800112c205bc27a81fb0655042e2438567021507ee1b482a5090e13d400788d1079209a4508416f854a121c27a81ad11ea0f4c47d83b306d224b417682f10ace213c085c1750955022604482a5090a06b427a810b000205bc4b081fa82df12140b7834f079e08440aa811104fe12fc2b3846313f1042e47d87ff069d022608582a5090a00044b082a509ea0f640fd836900ea13d404481c7801e22e2044c2a5090a0004221828912ae196c0e38607051e0bb41738567094a0d5404441c780c210c42b381c704f10f6624283d780020f564b0832b801e078a085c2a500020dfc0d684f507a60da4152848500020a2432d8075090a230447d88cf11f20cac13c81270216213a1e9c06f11110f4624382f684f3121413c43cf82de159c253413993fa06243358a6b02aa083409c89fe838f06e40e3810d04f6056c4fc42cf890a0b3a11dc48504750dfe22a893c86cb1ffc1b242a5854a0dfa1e6c07311390f26000865b11a90d3623a81af09d507f622a813103f90a9600083c909ea25841a682a487930f2427884f5001e236a1a6c3c909e2000421e847d09120d34487826910210f2627881ad09ea23fa02ac06f00d2058c063833501de01521e3c52709fd0d964278615118106f61b382f8821706e449d85a9021505ce23e8173040a055a0d6c37d08a606f41b481ad09e20684000844306ca1d444e3831f055a0ccc495828c86cb0d9423c847b120d0d96487848512050cce1d982e0837b06840de82a508a60cca0d6c4f103420d942298333047d01b60d6806c878b01bc3ea43af887a05540c089f887570bc401a42798ace09e2195c1750ff6038c185854d095509e6282850101ca0caa139c5670a0908460398001069e05bc1398279140224f4108434f88fa0d3a1d4c4f310810df622981a1000213d4279844306fa11f4490439b88a60df6000893c869f05bc511433380022572058c273086609e410880b0803f114c0378073003d0cb61d988e28343114c0d0432b87360df20d0c73508a60682097c12f021106860d0832d065624020d0c453066613c4196834f05f20da40d0432d88a613d4000832b06590cce1998241066613c4000832506c90cce229800109e613d449e8332874f149c1b6850107ce0df20a4c1b902910e8624282ea8343000449e82a4826304c40d0439189ea23421c4c4db12bd0dfe27a84f106cb01cc45442a589ea13c41b2425d84ba194c152436d8a4e140a1b2c06f111d0d3e000834d927a241a1a5c48702b10d161db82de865b13cc1964343800e20ca022c503008a140219dc5030a0215a41be4339948610aa17bc61502da0122055c1890155007e00f802905ee1d4420889ac866f0ab44ca433380e622da0d0c94b138a26ec0d0895886570bbc195432d927a247a195c38713250c96229893c863b01bc448431b89ea227218cc15b13050c5e27a891485f30ecc49742f78ea2007c028802885cb0e1c22741e18db6056c0f0401f83b20e1c00f89c68117)))) (q (q (q (ReplayFast.packedGroup 6 0x1c42482e1104d047645b84f311410406142895c811b02342068090804b149c22a897d004a08040e78383026a04741b88100804b261c4be8409056e115c147847308ea069c12e84c506aa00941b883110525047622a81d10206047450a41458506250a078c4470506149c32d814508ea09bc0f381eb01e2146415f8a4d07e215e2171c8af09ea227a162c4550261047e08f89af00ed043e0ec810e85570ef41dc829702670b14155406b80d604cc01042df89ea21d2169c00b10ad0b36004882c834301540d0837d12150b0e52083df12b6025215cc387012908be197822e80a7014c208833c856b0d6416642ab8586077a153c4a5097a110a150c30d05860a5214ec4f111b50a2e18382fd03bd090e0628243051509ce27a882881330c0c04c829882930db40a483c684e30e7404842678ad614020d4c1a9079d033e1778933019d06060c0818d05be0f140ab425992460bbc3324097812e0232126c29d05b908b6126822c82a705c40a94237846e128c5374257826e047a119ca6105d20c1c0ef40e581ca0e64117c33503bd039e15a80e6844710d4259421389ea24420d8c24f00a503660d8806901b1011e0e8804684230bbc491828b06ce0ab40eb418f8732063a104c34b01920cb2101ca5d0572080c10882a6840700c415941ef83860b4a0edc267003106c60c08202835f111c1c041a5803e25aa047c073011d02c622880b082571144095416988a60aaa057c483015d040629384ff04660db2078c51d08161462036c17f062500761af801d00d902e6224810080f30a54223838500f2149c214834c816327dc0c580b10906047c10982e302b102de0d287e7032d029e2b5820880f721e443982f1108901761df81de80af0d4413882a102f100b60d584ec8033159c13984ff03de00b400c404b801e22b2016c22f08f205a4081820d0aa60d2c12b82de804b076c27640198ace13fc23c815f094e0d6c1f9828707ea02e4209801914da0ce200cc3f502be0fcc14380b904b2104c23c8567094e017427f835b050a0e5c000828304e607bc2458537044e153c08184e5035e069c0d8839f00ae0094294850b01e2077c04880a9016e0f2c0538075005a006434b86930d1a1a6434883610716088c1b5401980f61aec35e86b10d561a1c1a48019009500b635686c10d0a00b434a40b988f2159c2a9817907c2101c05c83c287eb159c27f815f08f2129c1ad83f3072e0004139835b08f2159c04a850b0aa6046c27284e313d10e5e1cb83f507c210040ef43f58a1205e21cfc39f05990fce2b383c707e5027627a885c805b00b404e43f382be11e42b384a706b6255c4f441d7878e18f403c41d183ae074408143f18a96195a1f7c01706e20a62154c28506fa000a147c457023d040615b82a8810f159c14a815f0202129201ac5990bfa00d414780c3010d08261048552874723fc1a9c4f111ed0ce629481de852318042c689a883f712144e781fb128a0d4c148419b88a60ce20a2c527087a01e423a81af028905e623c8178813302641b8832f0745012e0cd804a807b00ec4f8803c870b0a5c03c835b06e10e06293851d07020e140ef42c1865e0b9a154c2a9054e0b04108435781da027c04641898572062207bc35701ed0e4e41284f5104508c611880dc86d715842e5836a862711f44f3411b844e046a138c40306a2077a0d1c1a304f609c424383128423102410840598196266c3a4805907260f9420482c103bd0a46242837105220ef417443ed862a17ba1ecc44d07b10fae0d0896a87cf14d41b9899881ef013c07b43e3864e0bc416e408181aa020212ac2f11321075651781d504aa02321edc09f004f009c010835f05990ac61078a6281b70bd40ae897681a30abc158883a8107036c041404b81a200b402543d98aee11fc26a43b1890a0ec21ebc0c901f50b8e12582e2845b08b408143d589e213d445443cf83e6040a114c2290793083408141db8a62077a04dc1db01350f16113824d02050ed60ae82f305b7136c09742778746019c15282da84db12241e0820f0aad054e13b826d02ae054c241819684ff09fc14b43b187720ba21bbc4f51171023e076808e846b081411a4137826604dc08142c186a20b0414a435d84ea07ac06f4339890a09f2031c35306ba018a009c0130671060e00981828423004c108427f802609fa0c7c013031d046e009811a869f004c1a740fb802603ea063c013018d0dc60098a66808f004c0234363802628ea196c01314b5080e00982028657004c4c643138026280a171c01313fd0b86009831285bf004c21542a580260b8a150c01312e10a06009857283bf004c21d410380260a02080c1ab143503fe141896081fb121c32b40b183162892049c285064901262438043850a077a00ac4531381004e04980150f76004c00487fe8027024c00a87bb0542004a00ac09301fa040402187fd002a02340ec809300861ff400a832c8087004c0498103020218d43ff808900e602c400782a50fe1005604980551009004e04980130fa20b8407e810114a6024c40280130fa2040c08080550ffa18d416f40138126004c3e3842d020603f4219805306c62954039804907860052009c093100610b408180fd01fe10cc080832b00e60f143ef8805078603141d980550d921c0c37287fd0026010c3dd87d10c6a0d8a195c09301fa) (ReplayFast.packedGroup 6 0xe941d984e1041e012a024c831109e027c07680d30386277c047832b017900f601e80011459010e039804a807b0344024803d009a058c0078487008613d44d5404d937a06341078a6313ba013413480e0809b050c05280cd00420b2c164804d0176030406b805c819b050c066416380920344243804302c6003c4d2416393ba26f41078a63031e03860c6852700ee050c1408267065900f611d803d0092034401689dd02b6121c0218163041e270c0b980e082c7058c00784f5040224420b1c00f062d01de522816300ed063e10784870ace0064400829f0aa60b240c7403d8476003c01e4291937a083c243858705220eec0a6429f937a0634134814314890a3e05080ca807b00f402489dd02b603441078487005a25ac47a88ed051e0a7c0a683bb0f950a7e24389bd052303b4047823501420cb2147c019029223ea100c1491231070e069829e833f25ac47b419d92d62452024c0f5001e01220a7c2ed05e2058442840cb80d206744ef40498092032c0a789aa819725ac065814f1221032e24380430196053c068819f10a6070c1008918838700b402581c301a108060ae81488387076c1008019041a06e41b382690386224412d819f10a5032e065802d029e0a3a065c14f005a032c48a428f800e20fa0a7c4f5029d08062b381db0a0208342998268833f0a44100403d92d6269201dc96b11120da449682ed00d2000c4f9803d00760fa435f4079858e01e20a7c02d00960a3c07a814f0092003c476414f801e03d424383b300860a4c47d819f029d0a4e00c8367125a0bb4178810b109d0a4604f80690042068c0a1827c83df027c03481ef0042068c13e428f945a0a1400788f48403032403480dd02ce09f4050820084fb03241e4820884e311e432d426d850625fa068c00f01a2002c136827110ea0df4438800703122092138c4f504db000449e845310c5098e1908332839b0734438423b850628b2119c18304c6040a078c47f01e1034600780d083af059c081419f85de0be449a819b8c160d9c156860f03ad032e1c380ca829f23b413588fa81a325ac005819f10e902fe27a885280a324ec0ae836706d2006448c402d846600b40288067801e2322028c02d0466002c0cd885a805b00b401b8050805b01440168233090a003c06888ac806f0f04167823b006e08da028c051005a08cc033800b10ae0b3c1828871029e0df40444051846e00b411982d2806f083c4de89dd00a200dc05f423384e2003c1368233090a034418d426d89ea09b4138c28712fd09b6119826c846f08dc167426d8016215211bc9bd13ba08dc136426980c2040c1968312846713d40078233005a121406888c084bf114c49f4233805a002c42c40c7890a08cc17382eb077a031a119c335045e031c1d841e9890a0c0c043402d801e00b20e6c4f510c10346229827c805b24fc2298287090a110c01680d109ea113447e415f924a25d403f40d182be00b40e680d109ea111c476884f11f223ec093804f05da017c1d883bd134a04cc14a40d1839a034401684f5013223b20e6c02d02ef015404440d181a200b20afc1770059005e00b815e82ef1214068801709ea0a1c47680550005057e36a8305139e0a9417440e58016218a00bc6d5128a273c00b80e481a3002c0cf402d927e114c01640678016219a027c15d05b500b647b893f00ce0ef40e6804f10a600b41f78910805b07342238917090a0a1c17381e905ea24642b3815f04d20a9c01684e714bd013e49f81cd00ce0ee424282e7088e245c0bb89190112049c0fd8911090a0b9c054804f02121734314806f001621d451989f3123603440fc41778ace057c134817714bd073603383bd050e0bb40e68853088e245c0f4891105f60dc400382ab107507a6093825f128622420e6c067088e113448b812703f60c2c48c83bd018e0bb41dc8485123614a426d812f02b603240058a0102aa21d42a7854d065a13fc0f483e7029a146a033c067134d038e005887480cf038c42982ed090a019c223828f122e073448c817900320bac0058875066a08cc288851304e107360ae81cc80cf0bb4033891902ba111c0e68916851f038c42982ed1222111c48b8127063a097e0dd82390cb2174c1b3859b003224940ae891881c70bb424280e306120bac48c8447122e013c0e6c1270212173c3158a211236002c0e68874809f1214054815b0192002c500815510ea0cb4027822f07ce097a12ec1911449012e025828f05220a4c27a825c8527003c1474291801e115444c428f80960a3c27a845311390a3e02584531159097622a889484b30dec00c4211862a021a08ec187026d007e01481d9003e1d4415c84111361012e02583d50239012e108811d0096121c0b784f5001a2152108c11d0096069418d41cf85da042a09ac20704ad04760258135115a003442b816f090e047209ac1a50095047e14886cc82030b2408f40fd93d60c4a025c04b112a13d444c40f185062542025c04b020203f41ea404b809604041718893026a0472025c04b020201640e7404b8202012c02cc059056e03c2080c10107aa084200ac2850029084608e81018202073c142893c8403050c01041cf89ea003c44e41019156012c08083eb1165069e2ff863b04210526177814906ce09644bc855b0372293209ac04b050625744cb8657116222d44598127076a)) (q (ReplayFast.packedGroup 6 0x20c401a889d137a062c19183d7137a062c47e818702fa277442783e30136115407d860d06ce004c0b9864306da23ec25988f8806b23d41d98035109e0324001843f00b623f41b2860b00b217f44448369102224b40e788fa806b0ecc178892d06ce0da400c888911f60574135860b127218cc01a407180e20206000837e80e301c401280b680e300940598071011a02240548081017e0324001843f05b2016c18b81bb09ea02b202dc18b00b60d2a056c3410d660b5443a40a98112084c24380a9009626f44ee820f031605fc0ad845501f615ac2ab83a5015a048409281090ba6184c10a831681530c5c04081bb04b60d9c1b4801904922462040c4f5112101c6059807112d6023427a808080c3018403681028103214c0648003087e016604f80f900b101c6038896b0101023608b82de8103022418b4071804a115416f82d700e200a40ec8187011a012c4ee8013000a20e404080fa811b02a4002808d013e20e2038c2d70232012c4de89dd0316061c0ad8005024e03ec00980d5013e01c2093c83d00920f8c092858b0c150466054802903b2023404f8117800a13d441d410185de047a077ca2113b226a2075c485050e2582020c01906e60de4052804081cf007c46140e1801220ca06bc0d311ee13cc48e40d389ea0a8a066c13b02022912060c0c1010603340698829000e22e2069c025018103360d280c180ba230405bc4f5119102ae17f82c080bb0174123805d015501f62448175061626fc05b8a0880bb01f4060848702de0172061c2f50485030610f807d89ea01f4243816f038d02f60b381548177002c45e40b582762912055c4f5001a2162052c22f077a0e8204cc09904ed010623d822f05160b9a012c4f5003f00540208015117a007c42d80ab090e086a00fc083002a00144154015803e02940128014814b00542248285014a13cc05a82a910e204e404740a5800a029205ac93d11d5029600a8083050a13cc5168840802b005400fc0070106045c0524015834a0054172885f010600144174015834a2394041882f08a623a427988eb002a121c4738657003e136c46e817b13b902ce24380fe808313cc02088ca814b13cc41780211081007e14284f3003e0c94475406b80aa01aa01dc4f10075020604f808081370c9c4b4409789ea0102047c4f309ea244a045c32d0695021e27988ea81070624041406b80d622fa01dc03b1189020e043808300aa25aa041c083010e0a1414d8453138206840cf408781060a1447784f1064a23ca042c223066501ae010806a810713d4154828509e60c94489407d89e22312035c4f111e5017602088bc80b708340c5813480b30754035810280af05b4034823080a7040c0c2825680a307c41ae4025804a0162026c45301cd012622a89e080430414010404388f2021a01dc03b0042003c4604041808200ee01d896a80830084033403d86620aca01dc03b007a13d4010800f11920df40c488c6807b00ec010803d00aa22fc0078189118100f601088c280770084003827310550086010803b007a003c48b896b001e0e6c48b4021800e003c0688043008200ec01e8117090e008414281ac8043224441d80f500422442021c043008200ec016800f0339010e02481270472174c2d585cd0bae06ec020803b01a200b4021804b01da083c4de80bb02fa030c08c807d0392025a021c1270472174c2d5859b0376001c007896b015201d441d80f51222010c42980c500a20eaa021c0c900d203740ad817502ce246413e82ef051d010601d8041001e0e6c18e4041807600b4020839b001e2452020c02d0086012400781bb000e049c11c85d10bc6174c2de85ab0b9a175c01d80d10082013402980c5127601f41c6805703ee0d2c0be81b50231015e0db80b50166072c1d680eb0f5a026a029c39b10a5013603a80490152003c0038127047200ec0688053009a01a40b3817504fa028410c89df03d607cc15680570c6a0af419d40578b9a18a4000891903f2255c48d405380760344026806901920372026c39b10750126007803b007a03440168049009a23dc1228075048202a4003883300a62144064806901ba059c0ba827d0342028431a88ee80a7242412080071066022c48680a9024e00041da890b00a623bc02b820280a7053c49e856700320ebc1b38318809b00ec0cf4049807600b448040318062014a01dc4f5001e00ec024839b0799012601d839b0076015401680d1007a0124042808300ea000449e80a9009a049c02e84ad134a015c47d83b509b6213c064806901ba056c084812f0b9a0bb431483370529015e24382a10032076c2b3808706e20dbc1ba83af01de015c0a8805a810b0e6c476408387360f4a026c05511e2003c026405d8002255c47e404d800e23e40c48834809313d4007803b005a0e6c47a402388f20842010c04900d2027c0118021034609f40f381eb129a0132024c09f00ba068c024405d813e0f6c4b6842f072a0e640478082809b027c1ed89df010a049415682b506ce078201dc4f5007501260a3835d03ce0d5a01dc00f01ea25ac068803d005a23b447c812700ba269442788ed090e0044001803b041e26f402482090296063444482910a560da41b186a6807723d402583b3009a00ec47d81bd03dd017647a82f1009a23ec0ae83b5025e23f426c819107b1013647a82930ace) (ReplayFast.packedGroup 6 0x17445d407980f200ea03fc44104ea01a45074079812e01e2031c21913be0a0c142843f0aee018c52b851880fb11045078159049e040a03cc2850119009e141828503e607d4297852d004d01d60f981f5043101a6220832d02e2029c0ab40658882056450781550496075a030c6b50d52041c357404582ea011202fc069044e017c1e281b10205017e0f681eb0431013e00688de8097003401b404391ba237c15788e4808310fc0988058807f08742e04037813a217a018c1ed03e2044a016c04d005900a627a803a804b026c46f4017802e06cc0304017804a005c46980930539005e01288cf059a0064141802511b2233c00b88d1006200a442588d304da22541d982630c22000c2dd81e3128e07dc0ed829c806300641418025002e234446c88cf11ae234c018884b016a13c446a8a2d11b500c601280170032235c03c88d5119e00c4006885c806303d451488d311b2233c4688321010a05f40184019804a233c1668025119a236400b88d1119e234c01f88d7006e235446c88cd11a600fc46b83210082212c4b484f106ce006446d404188fa196c29380fd0ff605d44df87e7032e085c11581030286291410c80d9059602c201fc32109e20bbc46d811f11aa05240ad89dd112a0ecc13182f90336033a01bc11f05da0bc4006884b02c2217200bc025119e0b3401b8025119e236446980170132235a00bc489050e041439a865b002e2354425815d00820bb41808a210c7e13c42cd88db046e2254006892510ba00fc442404194d2017c20183ee806f0094466817711a5009601181050049008e0728023008600dc075828704e2012c02080ee809703ac01b828704e207a2020c0eb006e01f40828237009613d446e884d113200641578367001a0a3442f8607008216b403f8886809713d44724037804600dc021c4f511c100de077828701d6121c32d80eb020a00dc27a88e711ca07ec11b884d11320574021888701c6031408685d30b3616ac0af404383f6213431282ed0602013c006812910be00fe052808e806f0414075848709ea239c46e88e5055e00fc44381bb01b621340648043006e026a021c8dd11ca0abc47380db109a136c082800d10be02ac06384e900860b4403281290f25010e21789f300d2028c17680dd02b6032a01fc075050e0984001402381ca03ac01f80ef090e03cc2f5832105ae041427a801904b2008c1b38887109a06ec136804300960bb449d827905b903ce19080f309ea237447282af023e0954176810b109903ce19084870cb613d446e85670032149c526836701fa25a442687fb0216046c1f2830f035d01fe06281bb00fd00fe01f80ef89ea237a01fc487007e17ac27a88e711ca02d442680c904da051416b80b5109a0c8444381bb001220bc006885f00d200c406e817d02b612cc11e810c816b057405a403f807e13d447388dd0202239201fc321090e111c27a88e711ba110c293814902b6069c01f815702aa190c106817d13d6040c25a81d301e503ae27a808681cb13d447440e38376221a04dc00d10bd01f64df830b136e282403e806901ed00ee01d80e30042026a01dc04d0076230a071c00f01aa00841d140d5809a2302058c1ed074d01c60108070814f08ac10b4067809a019a04dc083013501360268083014e024c00380b6814f0134041828508a6110c243809a806301a40188936811b003c046800f07450136053804d001e13d4003883b017e033405840a7814e0136007835311fe001c418813d017e013407240cd809a05940d18110811704f405f804d890e01340b5808a809b013408a40bf827e267205dc13d047e280450e83c5022902d617980ee81670ab41c440a789e613d4053405b816e016a028c1bf00a2044a03dc32d02b201ec0aa40b1801e038a045c2290115029621380a4815b060c26b404d8302055201ec16908a6013401e81de814f003c48e409b800e016a047c30105f604cc13f407b82ca082c081402987da00a2038c08f00e10056082801480db016445e4061820a004a02cc1b30025002e005885b0326002e00580130175002e009800b06ed014e29581d30a3101261028152806b121c1194029854202fa009c09b0092219c0ca809b009200a4056801301aa02cc01a805908a211fc09580f900a615dc0534059853621b4044886506520164087886880b30abc08f825505de210c4e1886a809302c404d80590052035404d80ad002603ac27a887700da0332014c0d5013602cc05680130092219c01a8029032a02242bb8061055a0abc05a886880c3219c42a8865076624d443581d900320b0c0bc402990ce065442a8867006a21b414d808910ca0ca422a810f005203e4434817d030e03ec08f808500c2032403d40498162026c02c80d5013602b400980eb09ea21dc06681db041a081c09b8048819b21fc43e82ef023e033443d40d5813602cc0e6406d82e601b422a81d10242047409140cd88960332059c0b30136219c141837f032902fe18a80be8167026c05940bf82ea11f44f484a880b7016c41940b789ea0ea200bc43d002d02ce07f848700b102b6009809b00120e4a054c3b7128d026e0068013802606941d18013034a023627980d3123901c647984f111dd016e278883680b313d40cc40138102004a01ac86700aa2182009c07112d602cc47b88c111da218c04488f5000a))) (q (q (ReplayFast.packedGroup 5 0x13400d80190076000200cc001000a0df400c8016803701c44634019801e000200bc04d01ae00844644001802a00140248001008223741be801712a6018a00bc0050092005446e801700820df4021807311320984037834f11ce006400d884d00ae009200dc2f5018600bc0ad80bb002100660248005002a010446e837d0071005e0248005002a010446e837d11be08940248015008200040a0803301d609c44ab8076802b0054002801700da0124469801901d50056007801b005a005406b401b802a001400b80670092001400b806d0022012400a800511be003401b822500e62264469826100de0d3c02b88e7109a0bcc00c88eb03fe0d142df80a880330124002801511be0894006808b006d005e0028049002e234c0438049020a005400d4017802a00840464015800a005c026818901ce00541a14017800a0124469839b01d50016014804909ea0074041882d000a00dc00c88b905ca005a00cc029003a012427a80190022097c14e401989ea00a4024805511ae007401380b911aa01cc44a8083105a1d4418f8333000a184c01b82e5007a23641ba801880ab00a400e804909ea13c415d88da804f13d4013804d00d5009e02484f5008100760008055003a13d402a8049117201540248027053a00340048037011620b202ac00f004f012427a802680930694024808101ad01260408059009207f4024805509e2038202ac2c500b10126040805908aa04c400480b6808b05ac023404191a60154466403f81de233a015c8d3110e06ec015802311be0314006803704ba056c1294039844a237a017c8df001a00dc0ad828904ba23a400489a9105e182c2fe86cd11ca00cc042402b820a007e00f88d2804f00ec467401d92a6005a00dc0f100c5006631f863705320a5c17680b28017000c22082f7001500461c888e0801701e4020828500c601e4020800b006e0a1400d807900820064008401b801a13d4467401181d6234a005c00b04f6006412e8a6300be01d4022400b80f201041428063015e0a140208079004e018c00c828704ca00bc220802b002201240b88a0f00fe055c116800b0456089c36180390d2e1ad403083dd003a006c35c8689071e077401f4063802e0172024c103088210fc0c1815900ca01f412880ad09aa0d541a38001050a0a1c19f84090129009e2208027009202bc0c181e50205012603c804105060a140424027808201fc024401980f20104141828500c6002c0138019019202bc01a402780c6002c03c8017087e074c01380e880c701a4050806280d3110403480bd04f9018e03c804100020a0c142821913be068c13e81d3129a018c042c01900bb) (ReplayFast.packedGroup 3 0xf640d5805300690046278800b803a006c46e800b0442234c05f801b0536009406680ea8017234c005801b0536007c008801301d5004615880ea801700e4036801b053600b40088899004e120c005884d05e200a4015800d0ba600dc0c8825d141e056c08681b9013e00ba01cc2210037006c01f400180020142019c001012100be00080de8047000411a40038002000a00fc02300b9004e00980d1006e007c027402d80020222014c2f10c0a184c12689cc804f0164031400b8002002a00ec00101e9006e000896a803303ac46d401589ea20b2002c12d000a04540e2812d08aa011a002c4550089000600280150002)) (q (ReplayFast.packedGroup 2 0x14000400380b2000600d800d006e004c00480bf0002006c0068003006e110403d80ed00450026005801b00120052000c01b001a00dc00f801100320f4400e80cd04de09d40008031143e07044ce81a903ce14042818569029a00ca00fc01b0096004e008801900360a6c013844d14c6064412e82070aee) (q (ReplayFast.packedGroup 1 0x40028001009a0302002c00500020084041805a800b003c0038001000a00840694005800a0354000400791ee001600084f5002d000e00380018006) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17119 : (runProg 6 (evenMask 217) (s17119,get4 s17119 0) p17119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h66 h69 h75 h85 h89 h105 h114 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s17119 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z6500 u89 89),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1489,(R u112 Z2428 112),Z3635⟩,⟨⟨(R Z506 u66 66),(R Z7157 u105 105),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u96 Z1658 96),(R u113 Z2719 113),Z3984⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7705 u89 89) u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1955,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5067⟩,⟨(R u85 Z1177 85),(R u123 (R u75 Z2225 75) 123),(R u48 (R u32 Z3284 32) 48),Z5293⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6698,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1533 32),(R u48 Z2468 48),Z3710⟩,⟨⟨(R u75 Z599 75),(R (R Z7437 u89 89) u105 105),(R u75 Z599 75),(R u75 Z599 75)⟩,(R (R Z1786 u33 33) u51 51),Z2776,Z4224⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7826 u105 105),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z1989,(R (R Z3075 u58 58) u59 59),Z5127⟩,⟨(R u96 Z1229 96),(R u112 Z2286 112),Z3395,Z5723⟩⟩,⟨⟨⟨Z300,(R Z6868 u105 105),Z300,Z300⟩,(R u32 Z1578 32),(R u113 Z2516 113),Z3818⟩,⟨⟨(R Z670 u69 69),(R Z7513 u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1856,Z2821,Z4688⟩,⟨Z1031,Z2026,(R u57 Z3112 57),Z5178⟩,⟨(R u122 Z1348 122),Z2341,Z3452,Z6030⟩⟩,⟨⟨⟨Z366,(R Z7118 u89 89),Z366,Z366⟩,(R u32 Z1632 32),Z2660,Z3864⟩,⟨⟨Z723,(R Z7605 u105 105),Z723,Z723⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z2866,Z4904⟩,⟨(R Z1119 u21 21),Z2084,(R Z3181 u58 58),Z5253⟩,⟨(R u32 Z1431 32),(R u112 Z2376 112),Z3534,Z6314⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z6538,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1502,(R u112 Z2432 112),Z3644⟩,⟨⟨(R Z511 u66 66),(R Z7239 u89 89),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1712,(R u113 (R u85 Z2726 85) 113),Z4104⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7712 u89 89) u105 105),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1959,(R u123 Z3031 123),Z5071⟩,⟨(R u85 Z1186 85),(R u48 Z2249 48),(R u112 (R u96 Z3310 96) 112),Z5305⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6795 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1547 96),(R u112 Z2474 112),Z3759⟩,⟨⟨Z618,(R Z7443 u89 89),Z618,Z618⟩,(R Z1815 u67 67),(R Z2783 u114 114),Z4296⟩,⟨Z1005,Z1996,(R u123 (R u122 Z3081 122) 123),Z5140⟩,⟨(R u96 Z1238 96),Z2305,Z3417,Z5744⟩⟩,⟨⟨⟨Z310,(R Z6939 u105 105),Z310,Z310⟩,(R u32 Z1582 32),(R u113 Z2604 113),Z3827⟩,⟨⟨Z678,(R Z7532 u105 105),Z678,Z678⟩,Z1863,Z2828,Z4763⟩,⟨Z1038,(R u48 Z2039 48),(R u57 Z3124 57),Z5186⟩,⟨Z1360,(R Z2347 u105 105),Z3465,Z6062⟩⟩,⟨⟨⟨Z380,(R Z7122 u89 89),Z380,Z380⟩,(R u32 Z1640 32),Z2672,Z3874⟩,⟨⟨Z748,(R Z7614 u105 105),Z748,Z748⟩,(R Z1922 u69 69),Z2887,Z4932⟩,⟨(R u85 Z1125 85),Z2145,(R u122 Z3190 122),Z5261⟩,⟨(R u96 Z1446 96),(R u112 Z2387 112),Z3589,Z6326⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6576 u105 105),Z141,Z141⟩,(R Z1515 u89 89),(R u112 Z2436 112),Z3666⟩,⟨⟨(R u75 (R Z562 u67 67) 75),(R Z7258 u105 105),(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,Z1749,(R (R Z2757 u50 50) u53 53),Z4152⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z7734 u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1967,(R u123 Z3042 123),Z5091⟩,⟨(R u85 Z1190 85),(R u48 Z2261 48),Z3333,Z5368⟩⟩,⟨⟨⟨Z263,(R Z6830 u89 89),Z263,Z263⟩,(R u96 Z1557 96),(R u112 Z2479 112),Z3763⟩,⟨⟨Z634,(R Z7468 u105 105),Z634,Z634⟩,Z1834,(R (R Z2809 u51 51) u53 53),Z4364⟩,⟨Z1018,Z2010,(R u122 Z3092 122),Z5145⟩,⟨(R u96 Z1247 96),Z2312,Z3433,Z5879⟩⟩,⟨⟨⟨Z346,(R (R Z6985 u89 89) u105 105),Z346,Z346⟩,(R u96 Z1602 96),(R u113 Z2614 113),Z3832⟩,⟨⟨Z697,(R Z7580 u89 89),Z697,Z697⟩,Z1867,Z2833,Z4780⟩,⟨(R u85 Z1070 85),(R u112 Z2058 112),(R Z3152 u121 121),Z5217⟩,⟨(R u123 Z1395 123),(R u48 Z2351 48),Z3493,(R Z6126 u89 89)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7130 u105 105),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1645 96),(R Z2676 u114 114),Z3878⟩,⟨⟨Z774,(R Z7691 u89 89),Z774,Z774⟩,Z1931,(R u57 (R u49 Z2910 49) 57),Z5059⟩,⟨(R u85 Z1129 85),Z2177,(R Z3233 u59 59),Z5265⟩,⟨(R u96 Z1456 96),(R u48 Z2403 48),Z3615,(R Z6406 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,Z6606,Z160,Z160⟩,(R u32 Z1523 32),(R u48 Z2461 48),Z3677⟩,⟨⟨(R Z588 u11 11),(R Z7416 u105 105),(R Z588 u11 11),(R Z588 u11 11)⟩,(R (R Z1763 u66 66) u114 114),Z2768,Z4184⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7777 u105 105),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z1972,(R u123 (R Z3047 u121 121) 123),Z5104⟩,⟨(R u32 Z1209 32),(R u112 Z2279 112),Z3372,Z5603⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z6839,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1573 32),(R u112 Z2485 112),Z3810⟩,⟨⟨Z660,(R Z7490 u89 89),Z660,Z660⟩,Z1848,Z2817,Z4572⟩,⟨Z1024,Z2021,(R u57 Z3106 57),Z5160⟩,⟨Z1307,Z2329,Z3439,Z5951⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z7084 u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1608 96),Z2628,Z3860⟩,⟨⟨Z714,(R Z7584 u89 89),Z714,Z714⟩,Z1873,Z2840,Z4854⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u112 Z2067 112),(R Z3157 u121 121),Z5233⟩,⟨(R u123 (R u75 Z1406 75) 123),(R u48 Z2362 48),Z3512,Z6230⟩⟩,⟨⟨⟨Z472,Z7147,Z472,Z472⟩,(R u96 Z1650 96),(R u113 Z2712 113),Z3882⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1950,(R u122 Z2985 122),Z5063⟩,⟨Z1140,(R u122 Z2181 122),Z3261,Z5280⟩,⟨Z1472,(R u48 Z2408 48),Z3619,Z6446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R Z6502 u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,(R Z1490 u21 21),(R u112 Z2429 112),Z3637⟩,⟨⟨(R Z507 u66 66),(R Z7191 u89 89),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 (R u85 Z2720 85) 113),Z4016⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7707 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1956,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5068⟩,⟨(R u85 Z1178 85),(R u123 Z2232 123),(R u112 (R u96 Z3300 96) 112),Z5298⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z6737 u89 89),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1534 32),(R u48 Z2471 48),Z3715⟩,⟨⟨(R u75 Z600 75),(R Z7438 u89 89),(R u75 Z600 75),(R u75 Z600 75)⟩,Z1796,Z2780,Z4236⟩,⟨(R (R Z988 u67 67) u81 81),Z1990,(R Z3077 u59 59),Z5133⟩,⟨(R u96 Z1232 96),(R u112 Z2287 112),Z3397,Z5727⟩⟩,⟨⟨⟨(R u3 Z305 3),(R Z6890 u89 89),(R u3 Z305 3),(R u3 Z305 3)⟩,(R u32 Z1579 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z3820⟩,⟨⟨Z671,(R (R Z7515 u89 89) u105 105),Z671,Z671⟩,Z1857,Z2822,Z4704⟩,⟨Z1035,Z2027,Z3115,Z5183⟩,⟨(R u122 Z1349 122),(R Z2343 u105 105),Z3455,Z6034⟩⟩,⟨⟨⟨Z377,(R Z7119 u89 89),Z377,Z377⟩,(R u32 Z1633 32),Z2661,Z3866⟩,⟨⟨Z738,Z7611,Z738,Z738⟩,Z1899,Z2870,Z4910⟩,⟨Z1121,(R u57 Z2095 57),Z3182,Z5258⟩,⟨(R u32 Z1432 32),(R u112 Z2378 112),Z3559,Z6318⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6542 u105 105),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,(R u85 Z1506 85),(R u112 Z2433 112),Z3661⟩,⟨⟨(R u75 Z551 75),(R (R Z7241 u89 89) u105 105),(R u75 Z551 75),(R u75 Z551 75)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2734,Z4124⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7713 u89 89) u105 105),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1960,(R u123 Z3032 123),Z5072⟩,⟨(R u85 Z1187 85),(R u48 Z2253 48),Z3318,Z5306⟩⟩,⟨⟨⟨Z247,(R Z6799 u105 105),Z247,Z247⟩,(R u96 Z1548 96),(R u112 Z2475 112),Z3760⟩,⟨⟨Z621,(R Z7446 u105 105),Z621,Z621⟩,(R Z1817 u67 67),(R Z2785 u114 114),Z4308⟩,⟨Z1015,Z1997,(R u123 (R u122 Z3082 122) 123),Z5141⟩,⟨(R u96 Z1242 96),Z2308,Z3418,Z5745⟩⟩,⟨⟨⟨Z320,(R Z6960 u89 89),Z320,Z320⟩,(R u96 Z1599 96),(R u113 Z2605 113),Z3829⟩,⟨⟨Z679,(R Z7551 u105 105),Z679,Z679⟩,Z1864,Z2830,Z4773⟩,⟨Z1039,(R u48 Z2045 48),Z3133,Z5197⟩,⟨Z1371,Z2348,Z3488,Z6064⟩⟩,⟨⟨⟨Z391,(R Z7123 u89 89),Z391,Z391⟩,(R u32 Z1642 32),Z2673,Z3875⟩,⟨⟨(R Z749 u11 11),(R Z7617 u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,(R Z1923 u69 69),Z2890,Z5007⟩,⟨(R u85 Z1126 85),(R Z2159 u58 58),(R u122 Z3191 122),Z5262⟩,⟨(R u96 Z1450 96),(R u112 Z2388 112),Z3595,Z6330⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z6598,(R u3 Z146 3),(R u3 Z146 3)⟩,(R u32 Z1520 32),(R u112 Z2437 112),Z3668⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z7404 u105 105),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,(R Z1759 u114 114),(R (R Z2759 u50 50) u53 53),Z4164⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z7753 u105 105),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,Z1968,(R u123 Z3043 123),Z5097⟩,⟨Z1192,(R u112 Z2269 112),Z3335,Z5378⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6832 u89 89) u105 105),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u96 Z1558 96),(R u112 Z2480 112),Z3764⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7469 u105 105),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,Z1845,(R (R Z2810 u51 51) u53 53),Z4440⟩,⟨Z1021,Z2016,(R u122 Z3093 122),Z5146⟩,⟨(R u57 Z1261 57),Z2313,Z3434,Z5883⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7002 u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1603 96),(R u123 (R u113 Z2615 113) 123),Z3854⟩,⟨⟨Z702,(R (R Z7581 u89 89) u105 105),Z702,Z702⟩,Z1868,Z2834,Z4782⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u112 Z2061 112),(R Z3153 u121 121),Z5224⟩,⟨(R u123 (R u75 Z1396 75) 123),(R u48 Z2352 48),Z3495,Z6166⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z7132,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u96 Z1646 96),(R Z2677 u114 114),Z3879⟩,⟨⟨Z777,(R Z7696 u89 89),Z777,Z777⟩,Z1934,(R u57 (R u49 Z2911 49) 57),Z5060⟩,⟨(R u85 Z1130 85),(R u122 Z2178 122),(R Z3234 u59 59),Z5266⟩,⟨(R u96 Z1457 96),(R u48 Z2404 48),Z3616,(R Z6408 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6650 u105 105),Z184,Z184⟩,(R u32 Z1530 32),(R u48 Z2462 48),Z3684⟩,⟨⟨(R Z590 u11 11),Z7422,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1765,Z2769,Z4200⟩,⟨⟨Z967,(R Z7778 u105 105),Z967,Z967⟩,Z1974,(R u123 (R Z3048 u121 121) 123),Z5110⟩,⟨(R u32 Z1215 32),(R u112 Z2280 112),Z3378,Z5658⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6849 u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1574 32),(R u112 Z2487 112),Z3811⟩,⟨⟨(R Z665 u69 69),Z7492,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1850,Z2818,Z4584⟩,⟨Z1025,Z2022,Z3108,Z5163⟩,⟨Z1315,Z2331,Z3446,(R Z5986 u89 89)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7088 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1627 32),Z2645,Z3861⟩,⟨⟨Z719,(R Z7587 u89 89),Z719,Z719⟩,(R (R Z1892 u33 33) u53 53),Z2841,Z4868⟩,⟨Z1095,(R u112 Z2070 112),Z3158,Z5236⟩,⟨(R u32 Z1419 32),(R u48 Z2363 48),Z3528,Z6294⟩⟩,⟨⟨⟨Z475,(R Z7152 u105 105),Z475,Z475⟩,(R u96 Z1652 96),(R u113 Z2713 113),Z3883⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7700 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1951,(R u122 Z2988 122),Z5064⟩,⟨Z1147,(R u122 Z2182 122),(R u48 (R u32 Z3274 32) 48),Z5287⟩,⟨Z1476,(R u48 Z2409 48),Z3620,Z6448⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R (R Z6506 u89 89) u105 105),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,(R u85 Z1500 85),(R u112 Z2430 112),Z3639⟩,⟨⟨(R Z509 u66 66),(R Z7216 u89 89),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2724 113),Z4028⟩,⟨⟨Z883,(R Z7708 u89 89),Z883,Z883⟩,Z1957,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5069⟩,⟨Z1181,(R u123 (R u75 Z2234 75) 123),(R u112 (R u96 Z3306 96) 112),Z5303⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z6741 u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1535 32),(R u112 Z2472 112),Z3756⟩,⟨⟨Z605,(R Z7439 u89 89),Z605,Z605⟩,Z1797,(R Z2781 u114 114),Z4240⟩,⟨Z989,Z1992,(R Z3078 u58 58),Z5138⟩,⟨(R u96 Z1235 96),Z2295,Z3399,Z5733⟩⟩,⟨⟨⟨Z308,Z6896,Z308,Z308⟩,(R u32 Z1580 32),(R u113 Z2602 113),Z3823⟩,⟨⟨Z676,(R Z7521 u89 89),Z676,Z676⟩,Z1859,Z2823,Z4751⟩,⟨Z1036,Z2028,(R u57 Z3118 57),Z5184⟩,⟨(R u122 Z1351 122),(R Z2344 u105 105),Z3456,Z6042⟩⟩,⟨⟨⟨Z378,(R Z7120 u89 89),Z378,Z378⟩,(R u32 Z1636 32),Z2664,Z3868⟩,⟨⟨Z739,(R Z7612 u105 105),Z739,Z739⟩,Z1918,Z2879,Z4916⟩,⟨(R u85 Z1122 85),(R (R Z2105 u9 9) u33 33),(R Z3184 u58 58),Z5259⟩,⟨(R u96 Z1440 96),(R u112 Z2385 112),Z3566,(R Z6322 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z6566,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,(R u85 Z1507 85),(R u112 Z2434 112),Z3663⟩,⟨⟨(R u75 (R Z559 u67 67) 75),(R Z7243 u89 89),(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z2755 u50 50) u53 53),Z4132⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7714 u89 89) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1962,(R u123 Z3034 123),Z5077⟩,⟨(R u85 Z1188 85),(R u48 Z2255 48),Z3328,Z5308⟩⟩,⟨⟨⟨Z261,(R Z6807 u89 89),Z261,Z261⟩,(R u96 Z1549 96),(R u112 Z2476 112),Z3761⟩,⟨⟨Z622,(R Z7454 u105 105),Z622,Z622⟩,Z1818,Z2787,Z4348⟩,⟨Z1016,Z1999,(R u123 Z3087 123),Z5143⟩,⟨(R u96 Z1244 96),Z2310,Z3420,Z5746⟩⟩,⟨⟨⟨Z334,(R Z6964 u105 105),Z334,Z334⟩,(R u96 Z1600 96),(R u123 (R u113 Z2612 113) 123),Z3830⟩,⟨⟨Z680,(R Z7578 u89 89),Z680,Z680⟩,Z1865,Z2831,Z4775⟩,⟨Z1040,(R u48 Z2048 48),Z3141,Z5203⟩,⟨(R (R Z1383 u11 11) u59 59),(R u48 Z2349 48),Z3489,Z6098⟩⟩,⟨⟨⟨Z404,(R Z7124 u89 89),Z404,Z404⟩,(R u96 Z1643 96),Z2674,Z3876⟩,⟨⟨(R u75 Z761 75),(R Z7688 u89 89),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1924,Z2891,Z5057⟩,⟨(R u85 Z1127 85),(R Z2162 u58 58),Z3208,Z5263⟩,⟨(R u96 Z1451 96),(R u112 Z2389 112),Z3613,Z6334⟩⟩⟩,⟨⟨⟨⟨Z158,Z6600,Z158,Z158⟩,(R u32 Z1521 32),(R u48 Z2456 48),Z3670⟩,⟨⟨(R u75 (R Z564 u67 67) 75),(R Z7412 u89 89),(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,(R (R Z1761 u66 66) u114 114),Z2763,Z4168⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z7769 u105 105),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,Z1969,(R u123 Z3044 123),Z5100⟩,⟨Z1193,(R u112 Z2273 112),Z3337,Z5459⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6833 u89 89),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1559 96),(R u112 Z2481 112),Z3794⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7470 u105 105),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1846,(R (R Z2813 u51 51) u53 53),Z4452⟩,⟨Z1022,Z2018,(R u122 Z3094 122),Z5147⟩,⟨(R u57 Z1267 57),Z2314,Z3436,Z5887⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7071 u89 89),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1606 96),(R u123 (R u113 Z2616 113) 123),Z3858⟩,⟨⟨Z703,(R Z7582 u89 89),Z703,Z703⟩,Z1870,Z2835,Z4817⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u112 Z2064 112),(R Z3154 u121 121),Z5230⟩,⟨(R u75 Z1403 75),(R u48 Z2360 48),Z3496,(R Z6190 u89 89)⟩⟩,⟨⟨⟨Z459,(R Z7138 u105 105),Z459,Z459⟩,(R u96 Z1648 96),(R Z2678 u114 114),Z3880⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7697 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1943,(R u57 (R u49 Z2913 49) 57),Z5061⟩,⟨(R u85 Z1131 85),(R u122 Z2179 122),Z3235,Z5267⟩,⟨(R u96 Z1458 96),(R u48 Z2405 48),Z3617,(R Z6422 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z186,Z6670,Z186,Z186⟩,(R u32 Z1531 32),(R u48 Z2466 48),Z3703⟩,⟨⟨Z591,(R Z7435 u89 89),Z591,Z591⟩,(R u3 Z1772 3),Z2774,Z4212⟩,⟨⟨Z969,(R Z7781 u105 105),Z969,Z969⟩,Z1976,(R u123 (R Z3049 u121 121) 123),Z5116⟩,⟨(R u32 Z1218 32),(R u112 Z2281 112),Z3380,Z5712⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6852,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1575 32),(R u113 Z2511 113),Z3813⟩,⟨⟨(R Z666 u69 69),(R Z7494 u105 105),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1853,Z2819,Z4644⟩,⟨Z1027,Z2024,Z3109,Z5167⟩,⟨(R Z1333 u58 58),Z2335,Z3447,(R Z6002 u105 105)⟩⟩,⟨⟨⟨Z359,(R Z7096 u89 89),Z359,Z359⟩,(R u32 Z1628 32),Z2646,Z3862⟩,⟨⟨Z720,(R Z7590 u105 105),Z720,Z720⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2864,Z4871⟩,⟨Z1114,(R u112 Z2073 112),(R Z3179 u58 58),Z5242⟩,⟨(R u32 Z1425 32),(R u48 Z2364 48),Z3531,Z6298⟩⟩,⟨⟨⟨(R (R Z480 u2 2) u9 9),(R Z7153 u105 105),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u96 Z1653 96),(R u113 (R u85 Z2714 85) 113),Z3885⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7701 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1953,(R u122 Z2991 122),Z5065⟩,⟨Z1148,(R Z2184 u105 105),(R u48 (R u32 Z3280 32) 48),Z5288⟩,⟨Z1482,(R u48 Z2410 48),Z3632,(R Z6494 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),(R Z6510 u89 89),(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,(R u85 Z1501 85),(R u112 Z2431 112),Z3641⟩,⟨⟨(R Z510 u66 66),(R Z7220 u105 105),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 (R u85 Z2725 85) 113),Z4044⟩,⟨⟨Z894,(R Z7711 u89 89),Z894,Z894⟩,Z1958,(R u123 Z3030 123),Z5070⟩,⟨(R u85 Z1185 85),(R u123 (R u75 Z2235 75) 123),(R u112 (R u96 Z3309 96) 112),Z5304⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6786 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u96 Z1546 96),(R u112 Z2473 112),Z3758⟩,⟨⟨Z617,(R Z7440 u89 89),Z617,Z617⟩,(R Z1814 u67 67),(R Z2782 u114 114),Z4288⟩,⟨Z993,Z1993,(R u123 (R u122 Z3080 122) 123),Z5139⟩,⟨(R u96 Z1236 96),Z2304,Z3415,Z5743⟩⟩,⟨⟨⟨Z309,Z6938,Z309,Z309⟩,(R u32 Z1581 32),(R u123 (R u113 Z2603 113) 123),Z3824⟩,⟨⟨Z677,(R Z7524 u105 105),Z677,Z677⟩,Z1860,Z2827,Z4757⟩,⟨Z1037,Z2029,Z3121,Z5185⟩,⟨(R Z1354 u89 89),(R Z2346 u105 105),Z3460,(R Z6058 u89 89)⟩⟩,⟨⟨⟨Z379,(R (R Z7121 u89 89) u105 105),Z379,Z379⟩,(R u32 Z1638 32),Z2671,Z3873⟩,⟨⟨Z740,(R Z7613 u105 105),Z740,Z740⟩,(R Z1920 u69 69),Z2882,Z4926⟩,⟨(R u85 Z1124 85),Z2136,(R u122 Z3189 122),Z5260⟩,⟨(R u96 Z1444 96),(R u112 Z2386 112),Z3572,(R Z6324 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6574 u105 105),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,(R u85 Z1512 85),(R u112 Z2435 112),Z3665⟩,⟨⟨(R u75 (R Z560 u67 67) 75),(R Z7247 u89 89),(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z2756 u50 50) u53 53),Z4148⟩,⟨⟨Z920,(R Z7726 u89 89),Z920,Z920⟩,Z1966,(R u123 Z3035 123),Z5083⟩,⟨(R u85 Z1189 85),(R u48 Z2260 48),Z3331,Z5312⟩⟩,⟨⟨⟨Z262,(R Z6811 u105 105),Z262,Z262⟩,(R u96 Z1556 96),(R u112 Z2477 112),Z3762⟩,⟨⟨Z628,(R Z7461 u105 105),Z628,Z628⟩,Z1821,(R (R Z2808 u51 51) u53 53),Z4352⟩,⟨Z1017,Z2007,(R u123 Z3088 123),Z5144⟩,⟨(R u96 Z1245 96),Z2311,Z3432,Z5809⟩⟩,⟨⟨⟨Z336,(R Z6983 u89 89),Z336,Z336⟩,(R u96 Z1601 96),(R u113 Z2613 113),Z3831⟩,⟨⟨Z694,(R Z7579 u89 89),Z694,Z694⟩,Z1866,Z2832,Z4779⟩,⟨Z1041,(R u48 Z2050 48),Z3147,Z5211⟩,⟨(R u75 Z1394 75),(R u48 Z2350 48),Z3491,Z6110⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),(R Z7127 u89 89),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u96 Z1644 96),(R Z2675 u114 114),Z3877⟩,⟨⟨(R u75 Z768 75),(R (R Z7690 u89 89) u105 105),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1930,Z2892,Z5058⟩,⟨(R u85 Z1128 85),(R u122 Z2176 122),Z3211,Z5264⟩,⟨(R u96 Z1452 96),(R u48 Z2402 48),Z3614,Z6346⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6602 u105 105),Z159,Z159⟩,(R u32 Z1522 32),(R u48 Z2458 48),Z3675⟩,⟨⟨Z565,Z7415,Z565,Z565⟩,(R (R Z1762 u66 66) u114 114),Z2764,Z4172⟩,⟨⟨Z936,(R Z7776 u105 105),Z936,Z936⟩,Z1971,(R u123 (R Z3046 u121 121) 123),Z5103⟩,⟨Z1199,(R u112 Z2274 112),Z3339,Z5537⟩⟩,⟨⟨⟨Z293,(R Z6838 u89 89),Z293,Z293⟩,(R u96 Z1560 96),(R u112 Z2483 112),Z3799⟩,⟨⟨Z647,(R Z7473 u105 105),Z647,Z647⟩,Z1847,Z2815,Z4536⟩,⟨Z1023,Z2019,Z3105,Z5152⟩,⟨(R (R Z1275 u9 9) u17 17),Z2315,Z3437,Z5895⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7075 u105 105),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1607 96),(R u113 Z2617 113),Z3859⟩,⟨⟨Z704,(R Z7583 u89 89),Z704,Z704⟩,Z1871,Z2839,Z4850⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u112 Z2065 112),(R Z3156 u121 121),Z5231⟩,⟨(R u123 Z1404 123),(R u48 Z2361 48),Z3500,Z6202⟩⟩,⟨⟨⟨Z471,(R Z7145 u105 105),Z471,Z471⟩,(R u96 Z1649 96),(R u113 Z2708 113),Z3881⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7698 u89 89) u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1948,(R u122 Z2984 122),Z5062⟩,⟨Z1137,Z2180,(R u123 Z3248 123),Z5272⟩,⟨Z1466,(R u48 Z2407 48),Z3618,(R Z6424 u105 105)⟩⟩⟩,⟨⟨⟨⟨Z187,Z6686,Z187,Z187⟩,(R u32 Z1532 32),(R u48 Z2467 48),Z3708⟩,⟨⟨(R u75 Z593 75),(R Z7436 u89 89),(R u75 Z593 75),(R u75 Z593 75)⟩,(R u3 Z1783 3),Z2775,Z4220⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7802 u105 105),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z1977,Z3052,Z5122⟩,⟨(R u32 Z1221 32),(R u112 Z2285 112),Z3394,Z5720⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6856 u105 105),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u32 Z1576 32),(R u113 Z2513 113),Z3816⟩,⟨⟨(R Z668 u69 69),(R Z7512 u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1854,Z2820,Z4656⟩,⟨Z1029,Z2025,(R u57 Z3111 57),Z5173⟩,⟨Z1347,Z2337,Z3449,Z6026⟩⟩,⟨⟨⟨Z365,(R Z7100 u105 105),Z365,Z365⟩,(R u32 Z1629 32),(R (R Z2651 u50 50) u51 51),Z3863⟩,⟨⟨Z721,(R Z7598 u105 105),Z721,Z721⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2865,Z4874⟩,⟨Z1115,(R u112 Z2074 112),(R Z3180 u58 58),Z5247⟩,⟨(R u32 Z1430 32),(R u112 Z2375 112),Z3533,(R Z6306 u89 89)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),(R Z7154 u105 105),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1655 96),(R u113 Z2718 113),Z3886⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7704 u89 89),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1954,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5066⟩,⟨(R u85 Z1175 85),(R u75 Z2224 75),(R u48 (R u32 Z3283 32) 48),Z5290⟩,⟨Z1485,(R u48 Z2411 48),Z3633,(R Z6498 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17119 ok17119)
