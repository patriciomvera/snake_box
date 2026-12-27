import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38466 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3244315) (lf 1098955282677071880) (lf 548869)) (node (lf 61026049777679) (lf 7895891089861657165840) (lf 130853829984306) (lf 61026049777679)) (node (lf 112713566560397) (lf 8043744272225569259548) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108608430249) (lf 9372026953419035902006) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9346855575561) (lf 3490121) (lf 82472767504396) (lf 9346855575561)) (node (lf 1499191) (lf 9372026932528314974224) (lf 1499191) (lf 1499191)) (node (lf 133605361361107) (lf 9371846796239801221150) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 9298239993616737894484) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 3457393) (lf 107761669537806) (lf 981886983952629915)) (node (lf 1126004373065261234) (lf 7896017195049270280216) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564368585) (lf 7822320299542938452008) (lf 14564368585) (lf 14564368585)) (node (lf 66528305946681) (lf 1157522970298957838) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11544101029) (lf 819741998096760862) (lf 9224254827052323602458) (lf 11544101029)) (node (lf 1548473) (lf 6420223628153316507676) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 7822320302841473335342) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388959) (lf 1107976778603741222) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 1125984577425457160) (lf 40133852274697)) (node (lf 3288719377) (lf 6862900443329807499280) (lf 127556503011396) (lf 3288719377)) (node (lf 61029271330831) (lf 6862945487022662680606) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175161549) (lf 8043735281518988918842) (lf 16175161549) (lf 16175161549))) (node (node (lf 14295670941) (lf 3440975) (lf 9002749775282748817420) (lf 14295670941)) (node (lf 135801968418983) (lf 6420178589958019465240) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368595) (lf 8855419026968287068190) (lf 14564368595) (lf 14564368595)) (node (lf 1675407239156768820) (lf 141302814277665) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14832345229) (lf 3449251) (lf 9224470993237368012814) (lf 14832345229)) (node (lf 12685107381) (lf 8043618169236979400728) (lf 12685107381) (lf 12685107381)) (node (lf 104575551798932480008470554) (lf 9298113868637915480104) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727731871803) (lf 1157560354231730198) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127005875364007) (lf 837765192699297838) (lf 9076599815166644076580) (lf 127005875364007)) (node (lf 46734412128261) (lf 9297933718055750565916) (lf 46734412128261) (lf 46734412128261)) (node (lf 778321) (lf 9371900848231422787630) (lf 778321) (lf 778321)) (node (lf 3162371) (lf 13154394180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 42334217674757) (lf 3391789) (lf 1098976173398310920) (lf 42334217674757)) (node (lf 16174686353) (lf 7600833256674315042832) (lf 127557442535506) (lf 16174686353)) (node (lf 8781650092566125297806) (lf 7379481342685233922078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574767) (lf 8855392028460266979400) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171548823) (lf 3424599) (lf 7453367388276404027404) (lf 118208171548823)) (node (lf 3825639449) (lf 6641584554839210524696) (lf 3825639449) (lf 3825639449)) (node (lf 52232641470487) (lf 7895990182247599030312) (lf 52232641470487) (lf 52232641470487)) (node (lf 2023543) (lf 130852689133576) (lf 2023543) (lf 2023543))) (node (node (lf 122606218076311) (lf 3539325) (lf 107762206408726) (lf 122606218076311)) (node (lf 8523341879) (lf 9150512885654113337368) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 9371765739143089799212) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9372081034555501134042) (lf 1157552657918656538) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 828759099802173604) (lf 927843783054745658) (lf 9076743930354720194596) (lf 828759099802173604)) (node (lf 128107668906181) (lf 8855256896282189807644) (lf 128107668906181) (lf 128107668906181)) (node (lf 1810641) (lf 9371846808334429126708) (lf 1810641) (lf 1810641)) (node (lf 3547567) (lf 16510099574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 25840603766799) (lf 3359035) (lf 1107996566926999560) (lf 25840603766799)) (node (lf 11363464596172608782372) (lf 7896107262643771342864) (lf 9076743951245441122378) (lf 11363464596172608782372)) (node (lf 16174948559) (lf 7527109338470707314718) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762366017710) (lf 9372026965513663807564) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 972878685320454294) (lf 3260771) (lf 9076897039547911536652) (lf 972878685320454294)) (node (lf 8254890043) (lf 7895981166252251250712) (lf 8254890043) (lf 8254890043)) (node (lf 1108007568553951382) (lf 7896026211044618059816) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775308983) (lf 882794047046451212) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319071) (lf 963849490866397200) (lf 8781596017478249103382) (lf 1319071)) (node (lf 516153) (lf 6198817663272125448220) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 6863008546213539004462) (lf 14832853197) (lf 14832853197)) (node (lf 16980549853) (lf 1157552658589745188) (lf 16980549853) (lf 16980549853))) (node (node (lf 97318390243469) (lf 1144027563506122819) (lf 135251071254566) (lf 97318390243469)) (node (lf 1053962173398221003) (lf 8855337961075482624028) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15638257831) (lf 8855337975369133785142) (lf 15638257831) (lf 15638257831)) (node (lf 3440913) (lf 1157559260625666158) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 4630585349) (lf 3391773) (lf 9529573384) (lf 4630585349)) (node (lf 131404458746023) (lf 6420169578360718196752) (lf 7748542335944778924082) (lf 131404458746023)) (node (lf 14027432133) (lf 8855419025868775440412) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 7822320309438543102010) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907356971112272592904) (lf 3244363) (lf 6051225687487578062860) (lf 82209907356971112272592904)) (node (lf 30239992635415) (lf 6198808653873847435288) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055269994707) (lf 8043708244528061857822) (lf 133055269994707) (lf 133055269994707)) (node (lf 16577880275) (lf 9150666042126304673878) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537051025421) (lf 3178869) (lf 111060204470286) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 7600878297068635340824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14564270233) (lf 9150485872852442087464) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 909815644944941070) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 30239724216359) (lf 927828389891956766) (lf 130852219371546) (lf 30239724216359)) (node (lf 1515697) (lf 7379454319987958022172) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 9150485876150976970798) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 11946696754) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205143287027277828) (lf 3227943) (lf 11006148616) (lf 9740205143287027277828)) (node (lf 3288670225) (lf 7895918111459421437968) (lf 137452107808836) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 7822176178857304195102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772262573) (lf 9150566947541339553850) (lf 15772262573) (lf 15772262573))) (node (node (lf 14228553884) (lf 3195219) (lf 7231871351402665394188) (lf 14228553884)) (node (lf 7010591510958326464662) (lf 7379409281792660979736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295916741) (lf 9298239963929923944478) (lf 14295916741) (lf 14295916741)) (node (lf 136905641320629) (lf 88520081375240) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 34636696870935) (lf 3195259) (lf 9002704744784033169430) (lf 34636696870935)) (node (lf 12685058205) (lf 7896107267041817853976) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439131) (lf 9150548923247225389096) (lf 121510733439131) (lf 121510733439131)) (node (lf 1702428837122097210) (lf 747686059164614682) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 22542605918217) (lf 981880382318731310) (lf 9002893903664964468772) (lf 22542605918217)) (node (lf 117111747322053) (lf 7600842270470639566876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056861) (lf 9298140893534214635566) (lf 1056861) (lf 1056861)) (node (lf 3227907) (lf 1157555959272161348) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9887797121270329483268) (lf 3457327) (lf 1044942872669356040) (lf 9887797121270329483268)) (node (lf 168228903354419) (lf 7527055287578597376016) (lf 137453047332946) (lf 168228903354419)) (node (lf 5436465229) (lf 9371729702649489375262) (lf 5436465229) (lf 5436465229)) (node (lf 1648386740299874350) (lf 8855401035659521736776) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 12282224791) (lf 3539291) (lf 115458116829196) (lf 12282224791)) (node (lf 8120639513) (lf 7527028270378879615000) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822102) (lf 9371729708147047514152) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69826975031351) (lf 135250735710216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 122608365592727) (lf 3441023) (lf 111060741341206) (lf 122608365592727)) (node (lf 12819325111) (lf 8855392002071987912728) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 7822320301741961707564) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 1125988427864424474) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1044936280432255142) (lf 1116994970222878778) (lf 97867675353126) (lf 1044936280432255142)) (node (lf 127557845983428) (lf 7527109337371195686940) (lf 127557845983428) (lf 127557845983428)) (node (lf 2105561) (lf 9371909858729212428340) (lf 2105561) (lf 2105561)) (node (lf 3293449) (lf 1157540566511796298) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1215997190170869775) (lf 3440961) (lf 1098993765584617480) (lf 1215997190170869775)) (node (lf 12416622771) (lf 9298059812248247402512) (lf 9224471026222716846154) (lf 12416622771)) (node (lf 14027432081) (lf 8855274911780210950174) (lf 14027432081) (lf 14027432081)) (node (lf 9372022478413690945710) (lf 9298122896727891165262) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50031738724379) (lf 3211625) (lf 84671925010446) (lf 50031738724379)) (node (lf 3959840795) (lf 7379481339386699038744) (lf 3959840795) (lf 3959840795)) (node (lf 8120901719) (lf 9297978760649094119464) (lf 8120901719) (lf 8120901719)) (node (lf 140204310323415) (lf 945844441829752844) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351717) (lf 837753098071392280) (lf 9224470997635414523926) (lf 1351717)) (node (lf 499761) (lf 6715326497336932417564) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 7896026214343152943150) (lf 16980353237) (lf 16980353237)) (node (lf 69827243729007) (lf 801732003941990438) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12684992677) (lf 1117010363385823299) (lf 9076743931454231822374) (lf 12684992677)) (node (lf 1679437) (lf 7600977378459460927516) (lf 1679437) (lf 1679437)) (node (lf 1108016365787996326) (lf 9371864823832450269238) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3211543) (lf 1157562559563251828) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1237135) (lf 3522845) (lf 10066509832) (lf 1237135)) (node (lf 1071961176731410598) (lf 7822122127965194256400) (lf 9224281861844227407922) (lf 1071961176731410598)) (node (lf 121509793800333) (lf 9298239962830412316700) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117020816129196200) (lf 9150485882748046737466) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97316511015053) (lf 3375437) (lf 84671790792716) (lf 97316511015053)) (node (lf 65424633159703) (lf 7379400274593406222360) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327672045651) (lf 8043735266125826129950) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 9372026973210245202010) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020239958042) (lf 3228023) (lf 134149948997646) (lf 10478164998020239958042)) (node (lf 4094124061) (lf 9150404799263056248856) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278171) (lf 7822347321140702724136) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905641238745) (lf 1157559254183215118) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 161631833489447) (lf 1116979577060089886) (lf 8560235090792355086362) (lf 161631833489447)) (node (lf 2105521) (lf 8043537106642709839900) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 7896134300734210031662) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 1157552659529269298) (lf 1056895) (lf 1056895)))) (node (node (node (lf 15944059559941) (lf 3506473) (lf 11140382728) (lf 15944059559941)) (node (lf 11879702697) (lf 7379454313390888255504) (lf 9224317900536851087428) (lf 11879702697)) (node (lf 114912858300559) (lf 9150341752166807830558) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980222125) (lf 9298239979323086733370) (lf 16980222125) (lf 16980222125))) (node (node (lf 47830836387863) (lf 3342675) (lf 9224119711366920847372) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 7895918115857467949080) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443449557) (lf 7379472340983537303592) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028021) (lf 91270269943816) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 52231030431771) (lf 3309947) (lf 9076536757075279380502) (lf 52231030431771)) (node (lf 16980091037) (lf 9298059816646293913624) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 9372026945722454507560) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067229371) (lf 882794047985975322) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 89464347826477860678582280) (lf 837769590745808950) (lf 115459727441956) (lf 89464347826477860678582280)) (node (lf 14228750533) (lf 9297942725255005323292) (lf 14228750533) (lf 14228750533)) (node (lf 663585) (lf 9372062977818008420398) (lf 663585) (lf 663585)) (node (lf 3293443) (lf 17248632906) (lf 3293443) (lf 3293443)))) (node (node (node (lf 112711552868493) (lf 3277107) (lf 14093533192) (lf 112711552868493)) (node (lf 133602945179827) (lf 9371756716550672252944) (lf 137454523727976) (lf 133602945179827)) (node (lf 5436448841) (lf 7379517371482252951582) (lf 5436448841) (lf 5436448841)) (node (lf 140203907735759) (lf 9298239987019668127816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386419859607) (lf 3440993) (lf 135249326424076) (lf 963870386419859607)) (node (lf 16711622839) (lf 8043537104443686584344) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068499) (lf 7822230227550390878248) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204444672243) (lf 725164211797442572) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 8191210140627843104918) (lf 684626312694005776) (lf 134150485868566) (lf 8191210140627843104918)) (node (lf 12819292335) (lf 8855401009271242670104) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 7600977387255553949740) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227619420) (lf 882795697723179044) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 163831125229612) (lf 954873077803057219) (lf 8560172046994641551398) (lf 163831125229612)) (node (lf 50033081294923) (lf 8855274910680699322396) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 7379535399074901999670) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326221) (lf 1126010968322555978) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10671497359) (lf 3547567) (lf 1099005860212703240) (lf 10671497359)) (node (lf 16443154611) (lf 9371864802941729341456) (lf 9224444009022999085138) (lf 16443154611)) (node (lf 1728595) (lf 7527172388865490616350) (lf 1728595) (lf 1728595)) (node (lf 13577380161131920359472) (lf 9298239990318203011150) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1270064576834273307) (lf 3244399) (lf 7231871352502177021966) (lf 1270064576834273307)) (node (lf 94905178124558541550665754) (lf 7895990173451506008088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973385241) (lf 7822257249148155150376) (lf 5973385241) (lf 5973385241)) (node (lf 9372063017957968363734) (lf 1107974028415385612) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29140078338053) (lf 711654507528044572) (lf 9076536759274302636058) (lf 29140078338053)) (node (lf 401441) (lf 7600770212876601507868) (lf 401441) (lf 401441)) (node (lf 16980353181) (lf 7600896323561772761134) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186097745982) (lf 17248337958) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1433647) (lf 1117024657037197379) (lf 7453367409167124955186) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 7896134290838605381660) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 9371873831031705026614) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326231) (lf 675616911396012040) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 13745036271621) (lf 3522847) (lf 10334978056) (lf 13745036271621)) (node (lf 1071961176664227982) (lf 9297861653864642740240) (lf 9224317890641246437426) (lf 1071961176664227982)) (node (lf 1695823) (lf 6346436652957855711262) (lf 1695823) (lf 1695823)) (node (lf 1925323) (lf 9371864826031473524794) (lf 1925323) (lf 1925323))) (node (node (lf 936845490254913676) (lf 3490125) (lf 6567779557548658819084) (lf 936845490254913676)) (node (lf 105015642841255) (lf 8043483061248158040088) (lf 105015642841255) (lf 105015642841255)) (node (lf 12544308438262711230546) (lf 8043744273325080887326) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867061) (lf 9372081028500401651824) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12684861595) (lf 3342711) (lf 9002920913168100835342) (lf 12684861595)) (node (lf 8389107765) (lf 7527109335172172431384) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 9298086847040151207976) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 1157516373765963798) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127005338443943) (lf 1080956277062393896) (lf 8781397866791225835556) (lf 127005338443943)) (node (lf 614467) (lf 6420241642551826022428) (lf 614467) (lf 614467)) (node (lf 14966972575) (lf 9371873826633658515502) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 1125997774183022642) (lf 2105599) (lf 2105599)))) (node (node (node (lf 42333143965709) (lf 3244331) (lf 909824986230177800) (lf 42333143965709)) (node (lf 11879686289) (lf 9150341744470226436112) (lf 130855440597066) (lf 11879686289)) (node (lf 131406606491791) (lf 7379472335485979164702) (lf 131406606491791) (lf 131406606491791)) (node (lf 138554170245292) (lf 9150512912042392404040) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1252047977422454807) (lf 3473749) (lf 7748434228663000907788) (lf 1252047977422454807)) (node (lf 3825655849) (lf 9297870665461944008728) (lf 3825655849) (lf 3825655849)) (node (lf 16443416773) (lf 6862972514117985091624) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863540) (lf 111061479538696) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 86441664369572614550798350) (lf 3416479) (lf 7231925400095752077334) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 7822347312344609701912) (lf 4228341791) (lf 4228341791)) (node (lf 138003407855819) (lf 7600842279266732589100) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578857147) (lf 17248239642) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 128104984289447) (lf 1135007169977540662) (lf 135250937036836) (lf 128104984289447)) (node (lf 12101460473106039078920) (lf 7379517370382741323804) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827025) (lf 8043618184630142189620) (lf 1827025) (lf 1827025)) (node (lf 3416479) (lf 17248878696) (lf 3416479) (lf 3416479)))) (node (node (node (lf 112161729937549) (lf 3424565) (lf 16509747208) (lf 112161729937549)) (node (lf 133053390684339) (lf 9371765723749927010320) (lf 135256305746036) (lf 133053390684339)) (node (lf 5436416017) (lf 8043600158137004769310) (lf 5436416017) (lf 5436416017)) (node (lf 131407411798191) (lf 9372081006510169096264) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84628054252200188107210760) (lf 3539297) (lf 9224281840953506480140) (lf 84628054252200188107210760)) (node (lf 12416524441) (lf 9371702677753190219800) (lf 12416524441) (lf 12416524441)) (node (lf 999917878962176150) (lf 9371756729744811786280) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204444672215) (lf 1157515273583230988) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 819734301515366416) (lf 9002920917566147346454) (lf 270367)) (node (lf 17114325167) (lf 9298239960631389061144) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 9372062976718496792620) (lf 8389369933) (lf 8389369933)) (node (lf 14020102025498824769596) (lf 11006910500) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1417261) (lf 1144026463994478659) (lf 115459861659686) (lf 1417261)) (node (lf 120410416455883) (lf 7600959364060951412764) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 9371783759039157452854) (lf 1990891) (lf 1990891)) (node (lf 3293455) (lf 1126015366369067090) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13892837519) (lf 3342661) (lf 78074720927756) (lf 13892837519)) (node (lf 12685058213) (lf 8855391997673941401616) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157712302146) (lf 8043681222930297585694) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 16175145169) (lf 8855401042256591503444) (lf 16175145169) (lf 16175145169))) (node (node (lf 120409073885339) (lf 3342703) (lf 7231925395697705566222) (lf 120409073885339)) (node (lf 138001528610995) (lf 9371729699350954491928) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384981) (lf 9150422822457658785832) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957162926262) (lf 1157509776159227918) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1315079681447600132) (lf 1080949679992627228) (lf 7748434236359582302234) (lf 1315079681447600132)) (node (lf 1564857) (lf 8855148809891132719132) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 9297996778346138517550) (lf 8523604059) (lf 8523604059)) (node (lf 140204578889919) (lf 1157552658723962918) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3154436111) (lf 6420151563962208682000) (lf 9224254840246463135794) (lf 3154436111)) (node (lf 14027432139) (lf 7896161312436369653788) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803303) (lf 9371900852629469298742) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473689) (lf 9395339272) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 17314627588) (lf 3277083) (lf 1107962482066030600) (lf 17314627588)) (node (lf 91277957943850287122137102) (lf 9297843639466133225488) (lf 134152364916786) (lf 91277957943850287122137102)) (node (lf 14832738507) (lf 8855401011470265925660) (lf 14832738507) (lf 14832738507)) (node (lf 136905372803273) (lf 9298276005921082507318) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 26939175854089) (lf 3539273) (lf 7453160222693544607756) (lf 26939175854089)) (node (lf 31339772796951) (lf 9372062961325334003728) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361377491) (lf 7600977379558972555294) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 9372026969911710318676) (lf 16443662547) (lf 16443662547))) (node (node (lf 119859250954395) (lf 3482023) (lf 7748515294555805351950) (lf 119859250954395)) (node (lf 9224227824150620029082) (lf 6863008534118911098904) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885013) (lf 7896107275837910876200) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950943320) (lf 882794047180668942) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12080971941) (lf 837756396606275614) (lf 111061009776666) (lf 12080971941)) (node (lf 1548465) (lf 6641584557038233780252) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 7896107279136445759534) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388927) (lf 1157560355305472038) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 747687700647411720) (lf 40134926016521)) (node (lf 7583703087) (lf 7379409277394614468624) (lf 130855037943876) (lf 7583703087)) (node (lf 12322920488879407095882) (lf 7379454321087469649950) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16175161517) (lf 9371900854828492554298) (lf 16175161517) (lf 16175161517))) (node (node (lf 12080873624) (lf 3457359) (lf 9076536751577721241612) (lf 12080873624)) (node (lf 135801968418967) (lf 6641539518842936737816) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330785989) (lf 9150566932148176764958) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675405039931916340) (lf 141303619682337) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8117414157133615939724) (lf 3506553) (lf 9224480000436622770190) (lf 8117414157133615939724)) (node (lf 12685107373) (lf 7527172385566955733016) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 9371900844932887904296) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69827243499579) (lf 1125988427595989014) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1035927981531660455) (lf 900815587818102830) (lf 107763145932836) (lf 1035927981531660455)) (node (lf 11953832472922519257092) (lf 6862972507520915324956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 778273) (lf 9150548926545760272430) (lf 778273) (lf 778273)) (node (lf 3187075) (lf 17248583748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42334217805837) (lf 3440941) (lf 13153894408) (lf 42334217805837)) (node (lf 1466419) (lf 7895981161854204739600) (lf 130855977467986) (lf 1466419)) (node (lf 1071978771065200782) (lf 7600842271570151194654) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129856700463) (lf 9150539933640156676168) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282175639) (lf 3473751) (lf 9076680866765797359628) (lf 12282175639)) (node (lf 8120639541) (lf 6715371531134182948888) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 8855220874082240544808) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 141303216979976) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 105014032031887) (lf 3359103) (lf 7748515298953851863062) (lf 105014032031887)) (node (lf 4228243487) (lf 9298086838244058185752) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 7379535393577343860780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501134010) (lf 1157555956453589018) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8560118009301034123428) (lf 954865381221621818) (lf 9224317882944665042980) (lf 8560118009301034123428)) (node (lf 1044953874766045380) (lf 9297978754052024352796) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105565) (lf 9371864822732938641460) (lf 2105565) (lf 2105565)) (node (lf 3383707) (lf 17248993398) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43432789811215) (lf 3350935) (lf 1126010965704917000) (lf 43432789811215)) (node (lf 11363716799950966136882) (lf 8043681215233716191248) (lf 9224317903835385970762) (lf 11363716799950966136882)) (node (lf 14027448465) (lf 7600896314765679738910) (lf 14027448465) (lf 14027448465)) (node (lf 8855513644349823500462) (lf 9372062994310682837068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 3309923) (lf 9224470992137856385036) (lf 1269787)) (node (lf 67624059232283) (lf 6641611576436974796824) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 8043600163634562908200) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 1157532865769537548) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1319069) (lf 981863889644314640) (lf 9002956946363166375958) (lf 1319069)) (node (lf 516145) (lf 6346391615862070296604) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 7379517380278345973806) (lf 16980353243) (lf 16980353243)) (node (lf 16980549821) (lf 1098968479837356068) (lf 16980549821) (lf 16980549821))) (node (node (lf 11879686309) (lf 1080980466318344259) (lf 137450094542886) (lf 11879686309)) (node (lf 128656686547147) (lf 9150485866255372320796) (lf 128656686547147) (lf 128656686547147)) (node (lf 16577847527) (lf 9150485880549023481910) (lf 16577847527) (lf 16577847527)) (node (lf 3457297) (lf 1157560360137310318) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 2483134469) (lf 3440925) (lf 1044913185854963720) (lf 2483134469)) (node (lf 131403384938639) (lf 6862891436130552741904) (lf 8560199075189475590194) (lf 131403384938639)) (node (lf 114912724033677) (lf 9150566931048665137180) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621465800) (lf 7896107285733515526202) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 82209907429036952849072140) (lf 3260747) (lf 6125012663782550487052) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 6420169582758764707864) (lf 65424633258023) (lf 65424633258023)) (node (lf 133055538430163) (lf 9298086841542593069086) (lf 133055538430163) (lf 133055538430163)) (node (lf 16577880243) (lf 9298239994716249522262) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129237069837) (lf 3277173) (lf 115458251046926) (lf 51129237069837)) (node (lf 1548349) (lf 7822239225953552613400) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 9298059825442386935848) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955257345633878072) (lf 945844441963970574) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1324087980348211239) (lf 954849988058832926) (lf 134150754304026) (lf 1324087980348211239)) (node (lf 1515681) (lf 7600815248872875294748) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 9298059828740921819182) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 11946434610) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9740205152083120300036) (lf 3260711) (lf 945846087204503560) (lf 9740205152083120300036)) (node (lf 7583703081) (lf 8043492064049366286352) (lf 9224281871739832057924) (lf 7583703081)) (node (lf 12322920488879407095822) (lf 7895963155152276619294) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16980517069) (lf 9298140900131284402234) (lf 16980517069) (lf 16980517069))) (node (node (lf 116560313417880) (lf 3227987) (lf 91268860657676) (lf 116560313417880)) (node (lf 9076653869361651925158) (lf 7526983234382605828120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416787) (lf 9372026940224896368670) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576181) (lf 88520215609352) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 52228882915351) (lf 3219847) (lf 90170020102166) (lf 52228882915351)) (node (lf 16980091061) (lf 8043681219631762702360) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139035) (lf 9298122875837170237480) (lf 138003542139035) (lf 138003542139035)) (node (lf 1702429936633724986) (lf 1157516374034399258) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 57727112241189) (lf 1080959575597277230) (lf 9076680879959936892964) (lf 57727112241189)) (node (lf 116561924391109) (lf 7822203199355556839452) (lf 116561924391109) (lf 116561924391109)) (node (lf 729169) (lf 9371927869829187059758) (lf 729169) (lf 729169)) (node (lf 3252619) (lf 1157559257807093828) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9887797121271134789636) (lf 3162419) (lf 1107993268392067080) (lf 9887797121271134789636)) (node (lf 168229171789875) (lf 7600842263873569800208) (lf 130857453863016) (lf 168229171789875)) (node (lf 5436465225) (lf 7379508364282998194206) (lf 5436465225) (lf 5436465225)) (node (lf 140203907735783) (lf 9150548940839411433544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429708439) (lf 3318163) (lf 127552744914956) (lf 14429708439)) (node (lf 12416639157) (lf 7600815246673852039192) (lf 12416639157) (lf 12416639157)) (node (lf 12618104422856248672278) (lf 6715425583125804515368) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1684415537923153974) (lf 141303753916424) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 122608365592719) (lf 3473791) (lf 115458787917846) (lf 122608365592719)) (node (lf 12819325103) (lf 9298113859841822457880) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 7896107278036934131756) (lf 6241869909) (lf 6241869909)) (node (lf 9372076526007534436538) (lf 1157562553523453978) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1044936280432255140) (lf 1135009369000796218) (lf 107763280150566) (lf 1044936280432255140)) (node (lf 127557846040777) (lf 7600896313666168111132) (lf 127557846040777) (lf 127557846040777)) (node (lf 1777825) (lf 9371927873127721943092) (lf 1777825) (lf 1777825)) (node (lf 3178765) (lf 1157552661139882058) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1216014782356914191) (lf 3473729) (lf 1108000964973576200) (lf 1216014782356914191)) (node (lf 12685058227) (lf 9371846788543219826704) (lf 9224480033421971603530) (lf 12685058227)) (node (lf 16174948553) (lf 9150422816960100646942) (lf 16174948553) (lf 16174948553)) (node (lf 1974385) (lf 9371909873022863589454) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 3309929) (lf 7748326143371455447054) (lf 50031738740763)) (node (lf 8254873651) (lf 7527055291976643887128) (lf 8254873651) (lf 8254873651)) (node (lf 5973401625) (lf 9371765736944066543656) (lf 5973401625) (lf 5973401625)) (node (lf 140204310323383) (lf 1157540562351046668) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29140078370853) (lf 927825091357073432) (lf 9224480004834669281302) (lf 29140078370853)) (node (lf 1056829) (lf 6862900449926877265948) (lf 1056829) (lf 1056829)) (node (lf 14832803997) (lf 9150404811357684154414) (lf 14832803997) (lf 14832803997)) (node (lf 69827243728991) (lf 1157522971909570598) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11611185293) (lf 1144031961552699459) (lf 8781695105466144456742) (lf 11611185293)) (node (lf 42336231399437) (lf 8043699236229295472668) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 7822347328837284118582) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 1126035157578367094) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1368207) (lf 3359007) (lf 945838390622994440) (lf 1368207)) (node (lf 1071953480082833550) (lf 7895909104260166680592) (lf 8560235103986494619698) (lf 1071953480082833550)) (node (lf 13758931085) (lf 9372026939125384740892) (lf 13758931085) (lf 13758931085)) (node (lf 1117024664621220008) (lf 9298059835337991585850) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 114908697059469) (lf 3391821) (lf 7748326142271943819276) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 7600761203478323494936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135158341) (lf 8855392005370522796062) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 9372063002007264231514) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 3252619) (lf 135249460641806) (lf 85837127663781805736280076)) (node (lf 8389107771) (lf 9297978751853001097240) (lf 8389107771) (lf 8389107771)) (node (lf 67626206978075) (lf 7896134297435675148328) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854497302812360888) (lf 1157560353694859278) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 161631833538599) (lf 1144001175226966046) (lf 7231871364596804927524) (lf 161631833538599)) (node (lf 2105505) (lf 9150341751067296202780) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 8855364992568851546158) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 1157555958064201778) (lf 1056893) (lf 1056893)))) (node (node (node (lf 24740152582149) (lf 3522857) (lf 1071947978161569800) (lf 24740152582149)) (node (lf 11879702673) (lf 7600815242275805528080) (lf 9224480030123436720196) (lf 11879702673)) (node (lf 131406606491851) (lf 9297915704756752678942) (lf 131406606491851) (lf 131406606491851)) (node (lf 138554573144268) (lf 9372062984415078187066) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 47832447000599) (lf 3375445) (lf 7231925394598193938444) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8043492068447412797464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206597) (lf 7600833269868454576168) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641074869) (lf 107762944606216) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696838159) (lf 3342715) (lf 91269531746326) (lf 34636696838159)) (node (lf 1564735) (lf 9371846792941266337816) (lf 1564735) (lf 1564735)) (node (lf 138003676356811) (lf 9372062974519473537064) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067163835) (lf 882790198017556506) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 97318121824421) (lf 954863182198366262) (lf 127554355527716) (lf 97318121824421)) (node (lf 1646665) (lf 6862999529118679597084) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9372080992216517935150) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3318163) (lf 14094180434) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112711552966797) (lf 3309875) (lf 15570108424) (lf 112711552966797)) (node (lf 133603213615283) (lf 7379517363785671557136) (lf 134156391448686) (lf 133603213615283)) (node (lf 7583965261) (lf 7600878300367170224158) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735727) (lf 9372026963314640552008) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253401) (lf 3473761) (lf 137448349712396) (lf 1253401)) (node (lf 12416622761) (lf 8855193843688383250456) (lf 12416622761) (lf 12416622761)) (node (lf 122609976631447) (lf 7896017203845363302440) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775538391) (lf 693631317086257164) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8191210140627843104910) (lf 702640711203520528) (lf 135249997512726) (lf 8191210140627843104910)) (node (lf 12819292319) (lf 9150548914451132366872) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 8855364991469339918380) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025499227619388) (lf 1157532867380150308) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 19998818348) (lf 1080973869248479299) (lf 8781532975879558823974) (lf 19998818348)) (node (lf 1486230763086635074) (lf 9150422815860589019164) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 2900034) (lf 7600896327959819272246) (lf 2900034) (lf 2900034)) (node (lf 3211535) (lf 1157562556744679498) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11745239183) (lf 3178821) (lf 1108016358136594440) (lf 11745239183)) (node (lf 12416622757) (lf 7896134284241535614992) (lf 9224480037820018114642) (lf 12416622757)) (node (lf 50033618231379) (lf 7600959365160463040542) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194345) (lf 9372026966613175435342) (lf 16175194345) (lf 16175194345))) (node (node (lf 1270064576834289691) (lf 3260783) (lf 91268994875406) (lf 1270064576834289691)) (node (lf 103916399648923) (lf 8043564126041450856472) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901705) (lf 7896044225443127574568) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968363702) (lf 1157560353560641548) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1315079681447624741) (lf 837755297094647836) (lf 91269800181786) (lf 1315079681447624741)) (node (lf 1056817) (lf 7822131141761518780444) (lf 1056817) (lf 1056817)) (node (lf 1826911) (lf 8043618181331607306286) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 909818394999078950) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3288719399) (lf 1144050653250650179) (lf 7748515314347014651954) (lf 3288719399)) (node (lf 12249052440094493458444) (lf 8043708243428550230044) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 7896161326730020814902) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375385) (lf 738667307118723080) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 22541129293829) (lf 3178789) (lf 945840589646282760) (lf 22541129293829)) (node (lf 1450033) (lf 6198817656675055681552) (lf 9224471013028577312818) (lf 1450033)) (node (lf 44535523139599) (lf 6420223629252828135454) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846282987) (lf 8043708259921224646714) (lf 16846282987) (lf 16846282987))) (node (node (lf 12147990681) (lf 3539277) (lf 7231862344203410636812) (lf 12147990681)) (node (lf 105015642841239) (lf 8855139800492854706200) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262509879364) (lf 8855401012569777553438) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528305913909) (lf 9372081032898448162936) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14832345243) (lf 3375481) (lf 9224281842053018107918) (lf 14832345243)) (node (lf 4094009373) (lf 7600896311467144855576) (lf 4094009373) (lf 4094009373)) (node (lf 50033349713947) (lf 9371873823335123632168) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 1157522970835828758) (lf 2056315) (lf 2056315))) (node (node (lf 12282306727) (lf 1116985074618228776) (lf 7231925407792333471780) (lf 12282306727)) (node (lf 680003) (lf 6862963500321660567580) (lf 680003) (lf 680003)) (node (lf 17114587295) (lf 7896161322331974303790) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 1157562555134066738) (lf 2105597) (lf 2105597)))) (node (node (node (lf 42334217707533) (lf 3260715) (lf 945853783786012680) (lf 42334217707533)) (node (lf 16174686381) (lf 9297915697060171284496) (lf 134153975529546) (lf 16174686381)) (node (lf 1071978771065200842) (lf 8043555122140730982430) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 138554572898476) (lf 9298086864632337252424) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 1252047979033067543) (lf 3490133) (lf 9002812825677532119052) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9371657641756916432920) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406084) (lf 7379481348182792060968) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1117027414004367540) (lf 141300800765960) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 86441664369572614550765582) (lf 3441021) (lf 97866601611286) (lf 86441664369572614550765582)) (node (lf 8523341883) (lf 7896134288639582126104) (lf 8523341883) (lf 8523341883)) (node (lf 120410684874907) (lf 7895990184446622285868) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578660539) (lf 1157536165243994138) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 128105521160359) (lf 1144014369366499382) (lf 137449960325156) (lf 128105521160359)) (node (lf 12101532535098593320968) (lf 7822239228152575868956) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2105567) (lf 7822320306140008218676) (lf 2105567) (lf 2105567)) (node (lf 3449251) (lf 15973228654) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112161730035853) (lf 3359031) (lf 16778215432) (lf 112161730035853)) (node (lf 133053390700723) (lf 8043618164838932889616) (lf 137455329034356) (lf 133053390700723)) (node (lf 7583965201) (lf 9297978755151535980574) (lf 7583965201) (lf 7583965201)) (node (lf 140203773452495) (lf 9371873843126332932172) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573028833030774792) (lf 3162467) (lf 8781596011980690964492) (lf 10330573028833030774792)) (node (lf 16711622825) (lf 6420241640352802766872) (lf 16711622825) (lf 16711622825)) (node (lf 9076798002144061571222) (lf 7379517376979811090472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204444672183) (lf 747686058225090572) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 837748700024881168) (lf 9076707893861119770646) (lf 270365)) (node (lf 17114325151) (lf 9372026936926361485336) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 7379508373079091216430) (lf 6241755165) (lf 6241755165)) (node (lf 16980599029) (lf 17248321572) (lf 16980599029) (lf 16980599029))) (node (node (lf 4094009381) (lf 963883575726948419) (lf 127554489745446) (lf 4094009381)) (node (lf 129206509478091) (lf 7822320292945868685340) (lf 129206509478091) (lf 129206509478091)) (node (lf 16242262246) (lf 7822320307239519846454) (lf 16242262246) (lf 16242262246)) (node (lf 3326223) (lf 1157555961688080488) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13892968591) (lf 3408201) (lf 7453124193896525578252) (lf 13892968591)) (node (lf 16443220149) (lf 9298113855443775946768) (lf 16443220149) (lf 16443220149)) (node (lf 1522266157846519874) (lf 8855337962174994251806) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16175145137) (lf 9298122900026426048596) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073901723) (lf 3375473) (lf 97866064740366) (lf 120409073901723)) (node (lf 138001528610971) (lf 6715425574329711493144) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 9371783751342576058408) (lf 14564384969) (lf 14564384969)) (node (lf 9372058511608756486326) (lf 738678859104550926) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517413531813) (lf 1116978477548462108) (lf 107762474844186) (lf 99517413531813)) (node (lf 1564849) (lf 9150296715071022415900) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 9371783754641110941742) (lf 6376087583) (lf 6376087583)) (node (lf 140204578824415) (lf 1071947981584711718) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7449468967) (lf 7379382255796850196496) (lf 111062620389426) (lf 7449468967)) (node (lf 114912724082829) (lf 8043735265026314502172) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404841) (lf 9371927874227233570870) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490073) (lf 909804095508938760) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 872488965) (lf 3293467) (lf 1125976880843948040) (lf 872488965)) (node (lf 131403519221927) (lf 5829873768000938803216) (lf 135251876560946) (lf 131403519221927)) (node (lf 121509793849485) (lf 9298122869240100470812) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905372803241) (lf 9372062982216054931510) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 44531361898505) (lf 3162443) (lf 9002686724887965515788) (lf 44531361898505)) (node (lf 65424767508503) (lf 9372080975723843518480) (lf 65424767508503) (lf 65424767508503)) (node (lf 1089990970954121427) (lf 8043699237328807100446) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16443662515) (lf 9372062998708729348180) (lf 16443662515) (lf 16443662515))) (node (node (lf 119859250970779) (lf 3506545) (lf 8781532962685419290638) (lf 119859250970779)) (node (lf 1126004373065261210) (lf 7379517368183718068248) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 8043681228427855724584) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950943288) (lf 10805690382) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12081004709) (lf 900806791725080606) (lf 115459056353306) (lf 12081004709)) (node (lf 1548449) (lf 6715371533333206204444) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 8043681231726390607918) (lf 6375989279) (lf 6375989279)) (node (lf 140203773386943) (lf 1157562554328760358) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 801730896981164040) (lf 40134926082057)) (node (lf 3288702993) (lf 7526983229984559317008) (lf 134153572876356) (lf 3288702993)) (node (lf 12322848423588720623630) (lf 7527028273677414498334) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980467917) (lf 8855401027962940342330) (lf 16980467917) (lf 16980467917))) (node (node (lf 14228357272) (lf 3490127) (lf 9224110704167666089996) (lf 14228357272)) (node (lf 135802505322663) (lf 6715326495137909162008) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804051) (lf 9298140884738121613342) (lf 14832804051) (lf 14832804051)) (node (lf 1675407238955171892) (lf 134151224172660) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1302559) (lf 3539321) (lf 7231817313704694988822) (lf 1302559)) (node (lf 12685107357) (lf 7600959361861928157208) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 8043744278822639026216) (lf 121510733439179) (lf 121510733439179)) (node (lf 1702429936701104218) (lf 738678859909857306) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1384489) (lf 927837185984978990) (lf 7453367401470543560740) (lf 1384489)) (node (lf 11953868501719538221060) (lf 7379481341585722294300) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 761945) (lf 9298122879135705120814) (lf 761945) (lf 761945)) (node (lf 3195139) (lf 945863684692525124) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9887652997286160605188) (lf 3457325) (lf 909834881834975240) (lf 9887652997286160605188)) (node (lf 32439284441139) (lf 6715398548333900709904) (lf 134154512400466) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 8043564129339985739806) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438094895) (lf 9298113886230101524552) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14429659287) (lf 3539287) (lf 9224254819355742208012) (lf 14429659287)) (node (lf 3825541145) (lf 6862945483724127797272) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 9150368779262130241576) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827109511223) (lf 134151224066056) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 122606218076303) (lf 3383707) (lf 9002893895968383074326) (lf 122606218076303)) (node (lf 8523341871) (lf 9371873814539030609944) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 7527109346167288709164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501002938) (lf 1157559254988521498) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1044931881915957412) (lf 963872580610580538) (lf 9224480012531250675748) (lf 1044931881915957412)) (node (lf 118761216090308) (lf 9371765730346996776988) (lf 118761216090308) (lf 118761216090308)) (node (lf 1810593) (lf 9371873829932193398836) (lf 1810593) (lf 1810593)) (node (lf 3178761) (lf 16778535034) (lf 3178761) (lf 3178761)))) (node (node (node (lf 43433863553039) (lf 3375425) (lf 1044950569250865160) (lf 43433863553039)) (node (lf 11363716799950966136868) (lf 8855337954478412857360) (lf 9076843030437243453514) (lf 11363716799950966136868)) (node (lf 14027432137) (lf 7896044219945569435678) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762365821102) (lf 9372081008709192351820) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 3342691) (lf 9224479999337111142412) (lf 32437673631771)) (node (lf 4228341787) (lf 6715398552731947221016) (lf 4228341787) (lf 4228341787)) (node (lf 5973401685) (lf 8855256902879259574312) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 10805673996) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1319065) (lf 711652308504789016) (lf 9076743922658138800150) (lf 1319065)) (node (lf 516129) (lf 6420178592157042720796) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 7600878309163263246382) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 1157559255659610148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11879686285) (lf 1117009263874179139) (lf 9076707902657212792870) (lf 11879686285)) (node (lf 128657491853515) (lf 9298059818845317169180) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040911015) (lf 9298059833138968330294) (lf 16040911015) (lf 16040911015)) (node (lf 3490065) (lf 1157562559160598638) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 4630618117) (lf 3473693) (lf 1098956382188716040) (lf 4630618117)) (node (lf 131404458745999) (lf 7379400270195359711248) (lf 9002920932959310135346) (lf 131404458745999)) (node (lf 14027432077) (lf 9298140883638609985564) (lf 14027432077) (lf 14027432077)) (node (lf 1117024664621465768) (lf 8043681238323460374586) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 82209907429036952849072136) (lf 3293515) (lf 6567734521552385032204) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 6715317487938654404632) (lf 65424633258007) (lf 65424633258007)) (node (lf 133055538446547) (lf 9371873817837565493278) (lf 133055538446547) (lf 133055538446547)) (node (lf 16846315731) (lf 9372062999808240975958) (lf 16846315731) (lf 16846315731))) (node (node (lf 10478020867438799962124) (lf 3309941) (lf 127552879132686) (lf 10478020867438799962124)) (node (lf 4094124085) (lf 7896026202248525037592) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 9371846801737359360040) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 136905775554793) (lf 1157552657113350158) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1324087980348211239) (lf 963857187447791646) (lf 135250265948186) (lf 1324087980348211239)) (node (lf 2105529) (lf 7822176177757792567324) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 9371846805035894243374) (lf 17114587355) (lf 17114587355)) (node (lf 9445881518900173848766) (lf 17248436274) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152083657170948) (lf 3309863) (lf 1044925280483049480) (lf 9740205152083657170948)) (node (lf 7583703057) (lf 9297870661063897497616) (lf 8781596042767016542276) (lf 7583703057)) (node (lf 12322920488879339945998) (lf 8043537107742221467678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517037) (lf 9371927876426256826426) (lf 16980517037) (lf 16980517037))) (node (node (lf 1237015) (lf 3277139) (lf 7748380185467472363532) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7600770210677578252312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771141) (lf 9372062969021915398174) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 141296773742600) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 34636696870927) (lf 3244411) (lf 7453223278585886048278) (lf 34636696870927)) (node (lf 12684992669) (lf 8855337958876459368472) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066955) (lf 9371909852132142661672) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140467) (lf 801729254693158938) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 57727112241161) (lf 1116988373153112110) (lf 9224254832549881741348) (lf 57727112241161)) (node (lf 13691846853) (lf 7895990175650529263644) (lf 13691846853) (lf 13691846853)) (node (lf 1056857) (lf 9150666020136072118318) (lf 1056857) (lf 1056857)) (node (lf 3260675) (lf 1126007669787672644) (lf 3260675) (lf 3260675)))) (node (node (node (lf 95118293082253) (lf 3195187) (lf 1126007667169984520) (lf 95118293082253)) (node (lf 168229171806259) (lf 7895990169053459496976) (lf 134155988795496) (lf 168229171806259)) (node (lf 7583965263) (lf 8043591150937750011934) (lf 7583965263) (lf 7583965263)) (node (lf 132507192058063) (lf 9298122893429356281928) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118209782210711) (lf 3375457) (lf 130851279847436) (lf 118209782210711)) (node (lf 12416639145) (lf 7822176175558769311768) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 7379508369780556333096) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684412239320891446) (lf 137449758998536) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 7010483411371519295630) (lf 3506559) (lf 127553416003606) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 9371900836136794882072) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 9150485875051465343020) (lf 6241869901) (lf 6241869901)) (node (lf 2072701) (lf 747687708901818404) (lf 2072701) (lf 2072701))) (node (node (lf 3959808045) (lf 1144016568389754938) (lf 7453367402570055188518) (lf 3959808045)) (node (lf 1044953874766045380) (lf 7822257242551085383708) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105553) (lf 9372026952319524274228) (lf 2105553) (lf 2105553)) (node (lf 3244301) (lf 1157555959674814538) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1216014783430656015) (lf 3506497) (lf 1126015363751493640) (lf 1216014783430656015)) (node (lf 12148170917) (lf 7600977371862391160848) (lf 9224416987425234813010) (lf 12148170917)) (node (lf 14027399313) (lf 9297996769550045495326) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132323012656) (lf 9371927887421373104206) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1270046982769180699) (lf 3342697) (lf 90169483231246) (lf 1270046982769180699)) (node (lf 67623924949019) (lf 7600842268271616311320) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 7379535391378320605224) (lf 5973385289) (lf 5973385289)) (node (lf 140204310192311) (lf 1098966829160628236) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 24741763391493) (lf 1116976278525206552) (lf 7231862351899992031258) (lf 24741763391493)) (node (lf 466993) (lf 7379409283991684235292) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 9297978763947629002798) (lf 16980353229) (lf 16980353229)) (node (lf 69826975227999) (lf 882796797234806822) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12684992653) (lf 1117012562409111619) (lf 9076870032243798425638) (lf 12684992653)) (node (lf 51132458639373) (lf 9371864809538799108124) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642313) (lf 8855364996966898057270) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277079) (lf 1157562559697469558) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1368215) (lf 3440927) (lf 1044917583901540360) (lf 1368215)) (node (lf 1071961176731410574) (lf 8043483056850111528976) (lf 8781596032871411892274) (lf 1071961176731410574)) (node (lf 14832738445) (lf 9372062967922403770396) (lf 14832738445) (lf 14832738445)) (node (lf 1958123) (lf 9371846811632964010042) (lf 1958123) (lf 1958123))) (node (node (lf 7674638256168252850316) (lf 3440973) (lf 9076491715581447454732) (lf 7674638256168252850316)) (node (lf 93696104730989123407757334) (lf 7822122132363240767512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 9298113863140357341214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 9298276037806919712880) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958028) (lf 3277175) (lf 137448483930126) (lf 10478164998020239958028)) (node (lf 4094074925) (lf 9371765728147973521432) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195859) (lf 8855364989270316662824) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445854497302812229816) (lf 1157562552718147598) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100617059377319) (lf 837761894164414504) (lf 91270471270436) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 9297915703657241051164) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 9150512897748741242926) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 1157559256599134258) (lf 1056889) (lf 1056889)))) (node (node (node (lf 42332338626565) (lf 3162411) (lf 882803388063301640) (lf 42332338626565)) (node (lf 16174686383) (lf 7895963147455695224848) (lf 115462277578826) (lf 16174686383)) (node (lf 122609439694991) (lf 6420241643651337650206) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554573144236) (lf 7822347338732888768584) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 47832447049751) (lf 3391829) (lf 97865930522636) (lf 47832447049751)) (node (lf 1515577) (lf 8855148807692109463576) (lf 1515577) (lf 1515577)) (node (lf 14832804037) (lf 6641611585233067819048) (lf 14832804037) (lf 14832804037)) (node (lf 139104664330421) (lf 1318920) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52228882882575) (lf 3375485) (lf 7453232285785140805654) (lf 52228882882575)) (node (lf 4228341815) (lf 7600977376260437671960) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 9372080988917983051816) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105067032763) (lf 1157532866709061658) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335525) (lf 963870381587324982) (lf 130852890460196) (lf 101716168335525)) (node (lf 57729259970569) (lf 8043591149838238384156) (lf 57729259970569) (lf 57729259970569)) (node (lf 1827037) (lf 7379517383576880857140) (lf 1827037) (lf 1827037)) (node (lf 3326211) (lf 17248698450) (lf 3326211) (lf 3326211)))) (node (node (node (lf 94568470151309) (lf 3326259) (lf 15972810760) (lf 94568470151309)) (node (lf 102266796671155) (lf 7896026197850478526480) (lf 135255903092846) (lf 102266796671155)) (node (lf 5436448785) (lf 7822239229252087496734) (lf 5436448785) (lf 5436448785)) (node (lf 132507191861423) (lf 9298276015816687157320) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10330428900450345598984) (lf 3490145) (lf 9002920912068589207564) (lf 10330428900450345598984)) (node (lf 12416622745) (lf 9150341748868272947224) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 8043591156435308150824) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775538359) (lf 1157509776025010188) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 8191210140627843072142) (lf 711647910458277904) (lf 137449020801046) (lf 8191210140627843072142)) (node (lf 17114325175) (lf 9371909843336049639448) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 9371873825534146887724) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672658288700) (lf 11006148641) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 19998916652) (lf 1117002666804314179) (lf 9224254833649393369126) (lf 19998916652)) (node (lf 1486237360156401730) (lf 9297996768450533867548) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1925351) (lf 8043618185729653817398) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 1157552661676752978) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13892722831) (lf 3227973) (lf 6051171644292049518604) (lf 13892722831)) (node (lf 134702591025317) (lf 9298086833846011674640) (lf 134702591025317) (lf 134702591025317)) (node (lf 12470404365078758056002) (lf 7822320294045380313118) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16175194321) (lf 9372062995410194464846) (lf 16175194321) (lf 16175194321))) (node (node (lf 102815008792731) (lf 3285391) (lf 8781397854696597929998) (lf 102815008792731)) (node (lf 138001394393243) (lf 9150368770466037219352) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973286937) (lf 8043618178033072422952) (lf 5973286937) (lf 5973286937)) (node (lf 9372063017957968232630) (lf 1125988426924900364) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1315075283132653572) (lf 927827290380328988) (lf 7231925402294775332890) (lf 1315075283132653572)) (node (lf 96718788214909369626001440) (lf 7895918118056491204636) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 8855274920576303972398) (lf 6376087639) (lf 6376087639)) (node (lf 140204578889967) (lf 1157536166049300518) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3288719375) (lf 5756068777307456864272) (lf 8781532982476628590642) (lf 3288719375)) (node (lf 12249052440094493409292) (lf 8855364982673246896156) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1621357445551554600) (lf 8855392018564662329398) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3408153) (lf 747674506507681800) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 40133315338245) (lf 3227941) (lf 1044919782924828680) (lf 40133315338245)) (node (lf 3288719405) (lf 6346391609265000529936) (lf 111063828348996) (lf 3288719405)) (node (lf 52232104534031) (lf 6641584558137745408030) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040943819) (lf 8855364999165921312826) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295474329) (lf 3359055) (lf 90169349013516) (lf 14295474329)) (node (lf 135802505322675) (lf 6198817661073102192664) (lf 135802505322675) (lf 135802505322675)) (node (lf 12544308438262711230532) (lf 9298122870339612098590) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727329169461) (lf 88520082333708) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 121506572230797) (lf 3408249) (lf 8781596013080202592270) (lf 121506572230797)) (node (lf 8389107757) (lf 7822257240352062128152) (lf 8389107757) (lf 8389107757)) (node (lf 67626072694811) (lf 7896161319033439420456) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979483) (lf 10805755926) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 15503532199) (lf 900814488306475052) (lf 97867541135396) (lf 15503532199)) (node (lf 1613893) (lf 7379472334386467536924) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 8855392014166615818286) (lf 778333) (lf 778333)) (node (lf 2105593) (lf 13153894433) (lf 2105593) (lf 2105593)))) (node (node (node (lf 24740957888517) (lf 3309867) (lf 1044932977064558600) (lf 24740957888517)) (node (lf 11879653521) (lf 6420241635954756255760) (lf 135253487173706) (lf 11879653521)) (node (lf 999913480378728590) (lf 6715398556030482104350) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1957999) (lf 9371873840927309676616) (lf 1957999) (lf 1957999))) (node (node (lf 1252047979033116695) (lf 3539285) (lf 9076599801972504543244) (lf 1252047979033116695)) (node (lf 8120639543) (lf 6346436649659320827928) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 7600842277067709333544) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 115459526115336) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 87421577519247) (lf 3473789) (lf 7453286328980669349910) (lf 87421577519247)) (node (lf 4228309039) (lf 8043708241229526974488) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855771) (lf 8855220876281263800364) (lf 138003407855771) (lf 138003407855771)) (node (lf 138005018534075) (lf 945844442769276954) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 128104984289445) (lf 900822184887869498) (lf 9224281854147646013476) (lf 128104984289445)) (node (lf 99135754527527676485861384) (lf 7896026204447548293148) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1826977) (lf 7896107282434980642868) (lf 1826977) (lf 1826977)) (node (lf 3482023) (lf 17248927854) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828892453732493) (lf 3424567) (lf 945866977925742600) (lf 918828892453732493)) (node (lf 1482805) (lf 7600959357463881646096) (lf 137455463252086) (lf 1482805)) (node (lf 14027448525) (lf 9371765731446508404766) (lf 14027448525) (lf 14027448525)) (node (lf 140203773255855) (lf 9371900864724097204300) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393367) (lf 3195235) (lf 9002956940865608237068) (lf 12416393367)) (node (lf 16711622809) (lf 7379472332187444281368) (lf 16711622809) (lf 16711622809)) (node (lf 1108004270019068054) (lf 7600878305864728363048) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775440087) (lf 801729253753634828) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 270361) (lf 900799095143686160) (lf 9224281846451064619030) (lf 270361)) (node (lf 9371806279240076607646) (lf 9372062965723380514840) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369885) (lf 7600869301964008489006) (lf 8389369885) (lf 8389369885)) (node (lf 16980599005) (lf 909817295487451172) (lf 16980599005) (lf 16980599005))) (node (node (lf 3020201997) (lf 1080977167783411779) (lf 130853024677926) (lf 3020201997)) (node (lf 129207314784459) (lf 7896107269240841109532) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040927463) (lf 7896107283534492270646) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 1157559260223012968) (lf 3375377) (lf 3375377)))) (node (node (node (lf 927837191354318991) (lf 3424585) (lf 9002650696090946486284) (lf 927837191354318991)) (node (lf 16443154597) (lf 9371900831738748370960) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 9150485867354883948574) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464106941382832) (lf 9371909876321398472788) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102265185861787) (lf 3408241) (lf 7453286324582622838798) (lf 102265185861787)) (node (lf 138001260109979) (lf 7379508360984463310872) (lf 138001260109979) (lf 138001260109979)) (node (lf 16711885015) (lf 7527172394363048755240) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 747686058359308302) (lf 2039929) (lf 2039929))) (node (node (lf 98967590600869) (lf 1144000075715338268) (lf 8781532969282489057306) (lf 98967590600869)) (node (lf 1564833) (lf 9297870667660967264284) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 7527172397661583638574) (lf 6376054863) (lf 6376054863)) (node (lf 140204578824383) (lf 1157555957258895398) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 4228243471) (lf 7600743184681767469072) (lf 115460666966066) (lf 4228243471)) (node (lf 121509793849541) (lf 8855392004271011168284) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835915977) (lf 9150666024534118629430) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522841) (lf 945832893064773640) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 2483101701) (lf 3375389) (lf 882783596853706760) (lf 2483101701)) (node (lf 131403519221903) (lf 6198808649475800924176) (lf 137450899849266) (lf 131403519221903)) (node (lf 13758980237) (lf 9371909845535072895004) (lf 13758980237) (lf 13758980237)) (node (lf 132506789159081) (lf 9372080996614564446262) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175837705) (lf 3195211) (lf 9224047653772882788364) (lf 26939175837705)) (node (lf 34638307680279) (lf 5829873772398985314328) (lf 34638307680279) (lf 34638307680279)) (node (lf 119861130461395) (lf 7896134291938117009438) (lf 119861130461395) (lf 119861130461395)) (node (lf 16846348531) (lf 9372081013107238862932) (lf 16846348531) (lf 16846348531))) (node (node (lf 1286173) (lf 3539313) (lf 9224254820455253835790) (lf 1286173)) (node (lf 1126003273486450842) (lf 7527091320773662916632) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711885001) (lf 8855337967672552390696) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955258445950812216) (lf 17248141326) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1368103) (lf 918821190502998046) (lf 127553684439066) (lf 1368103)) (node (lf 2105533) (lf 6862945485923151052828) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 8855337970971087274030) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099734106334) (lf 882803394304573490) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740061028098951421956) (lf 3211559) (lf 882795691481792520) (lf 9740061028098951421956)) (node (lf 7583703085) (lf 7822131135164449013776) (lf 135253084520516) (lf 7583703085)) (node (lf 12322920481182758551566) (lf 7600815249972386922526) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16980467885) (lf 8855419042361449857082) (lf 16980467885) (lf 16980467885))) (node (node (lf 14228553880) (lf 3162451) (lf 6567788564747913576460) (lf 14228553880)) (node (lf 135801968320663) (lf 6862900447727854010392) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704470319301) (lf 9371927861033094037534) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 137449759055994) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 17044242358287) (lf 3187075) (lf 84672461881366) (lf 17044242358287)) (node (lf 12685058221) (lf 7822320290746845429784) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 8855401018067335692328) (lf 138003542139091) (lf 138003542139091)) (node (lf 1702429936701104186) (lf 1157515274522755098) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 31338833174565) (lf 963865983540813870) (lf 8560172045895129923620) (lf 31338833174565)) (node (lf 11953868503918561476612) (lf 7527055294175667142684) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 761937) (lf 9371909855430677545006) (lf 761937) (lf 761937)) (node (lf 3219847) (lf 1157552660737228868) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9887797112474236461060) (lf 3506477) (lf 945863679390810120) (lf 9887797112474236461060)) (node (lf 1378133375436881971) (lf 7379481334988652527632) (lf 135254024044626) (lf 1378133375436881971)) (node (lf 1712209) (lf 9297942726354516951070) (lf 1712209) (lf 1712209)) (node (lf 1648379043718479918) (lf 9371900862525073948744) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118209782161559) (lf 3359067) (lf 111060070252556) (lf 118209782161559)) (node (lf 8120639529) (lf 7379454317788934766616) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897046) (lf 9297942731852075089960) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 66528440148023) (lf 141303619682312) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 122608365592731) (lf 3408255) (lf 9224254824853300346902) (lf 122608365592731)) (node (lf 8523341855) (lf 7896161310237346398232) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 8043618180232095678508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034554964132026) (lf 1157560354500165658) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1044936279962468516) (lf 981886979388497978) (lf 7231925408891845099558) (lf 1044936279962468516)) (node (lf 127557309112516) (lf 7379535384781250838556) (lf 127557309112516) (lf 127557309112516)) (node (lf 1777873) (lf 9371900851529957670964) (lf 1777873) (lf 1777873)) (node (lf 3211529) (lf 17249026170) (lf 3211529) (lf 3211529)))) (node (node (node (lf 43433863667727) (lf 3408193) (lf 1071972167417741320) (lf 43433863667727)) (node (lf 101716973740197) (lf 9150485859658302554128) (lf 9224416983027188301898) (lf 101716973740197)) (node (lf 16174948557) (lf 8043618172535514284062) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762097385646) (lf 8855392031758801862734) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50029859676187) (lf 3178857) (lf 82472901722126) (lf 50029859676187)) (node (lf 67624193450011) (lf 6862972505321892069400) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973401673) (lf 9150404808059149271080) (lf 5973401673) (lf 5973401673)) (node (lf 135805995245751) (lf 17248124940) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319057) (lf 783709902542848024) (lf 9224317875248083648534) (lf 1319057)) (node (lf 499769) (lf 6641539521041959993372) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 7822239238048180518958) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 1125990077601628196) (lf 2089087) (lf 2089087))) (node (node (lf 103915460010125) (lf 1144030862041055299) (lf 9224281855247157641254) (lf 103915460010125)) (node (lf 128657491869899) (lf 9371846795140289593372) (lf 128657491869899) (lf 128657491869899)) (node (lf 16577781927) (lf 9371846809433940754486) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 1157560360539963508) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 4630814725) (lf 3490077) (lf 882787994900283400) (lf 4630814725)) (node (lf 855780697969049742) (lf 7600761199080276983824) (lf 9076707909254282559538) (lf 855780697969049742)) (node (lf 14832738501) (lf 9371927859933582409756) (lf 14832738501) (lf 14832738501)) (node (lf 1080992019110232232) (lf 8855337977568157040698) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 82209907429036952849055752) (lf 3342667) (lf 7231817308207136849932) (lf 82209907429036952849055752)) (node (lf 65425170161687) (lf 6862891440528599253016) (lf 65425170161687) (lf 65425170161687)) (node (lf 1744981) (lf 7896161313535881281566) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 9372081014206750490710) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164982626875817996) (lf 3211639) (lf 130851414065166) (lf 10478164982626875817996)) (node (lf 4094124077) (lf 8043600154838469885976) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 9371864816135868874792) (lf 1794139) (lf 1794139)) (node (lf 136905775554777) (lf 1157555955648282638) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 161631296618535) (lf 1080950779504255006) (lf 137449289236506) (lf 161631296618535)) (node (lf 1450145) (lf 7895963154052764991516) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 9371864819434403758126) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 1157540564901183538) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1155085) (lf 3326247) (lf 882796790993436680) (lf 1155085)) (node (lf 11879702701) (lf 6420223621556246741008) (lf 9076743947946906239044) (lf 11879702701)) (node (lf 131405666967755) (lf 8855193846986918133790) (lf 131405666967755) (lf 131405666967755)) (node (lf 16174915757) (lf 9150666026733141884986) (lf 16174915757) (lf 16174915757))) (node (node (lf 30238650343447) (lf 3293523) (lf 9076545758776975998988) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 7822131139562495524888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368581) (lf 9372080983420424912926) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028053) (lf 141297579147272) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 52228882915343) (lf 3277179) (lf 7748371183765775745046) (lf 52228882915343)) (node (lf 16980091053) (lf 9150485864056349065240) (lf 16980091053) (lf 16980091053)) (node (lf 138003676356819) (lf 9298239969427482083368) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140411) (lf 1157522971104264218) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 57727112224777) (lf 1144013269854871604) (lf 111061680865316) (lf 57727112224777)) (node (lf 14228717765) (lf 8043564128240474112028) (lf 14228717765) (lf 14228717765)) (node (lf 1056849) (lf 9298239972726016966702) (lf 1056849) (lf 1056849)) (node (lf 3285391) (lf 13557309514) (lf 3285391) (lf 3285391)))) (node (node (node (lf 112710479126669) (lf 3227955) (lf 13556596744) (lf 112710479126669)) (node (lf 102816619602099) (lf 9297942718657935556624) (lf 135255500439656) (lf 102816619602099)) (node (lf 5436465169) (lf 6863008537417445982238) (lf 5436465169) (lf 5436465169)) (node (lf 132507192058031) (lf 9150566955237920948296) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429905047) (lf 3408225) (lf 134149814779916) (lf 14429905047)) (node (lf 12416639129) (lf 7895963151853741735960) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748119) (lf 7600869298665473605672) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537855774774) (lf 725157614727577612) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191075032088930599054) (lf 3539327) (lf 130851950936086) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 8043744270026546003992) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 9371846803936382615596) (lf 8389369947) (lf 8389369947)) (node (lf 68727731888189) (lf 801730904430362660) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 163831125229612) (lf 927851479636181059) (lf 7748515307749944885286) (lf 163831125229612)) (node (lf 1663051) (lf 8043618171436002656284) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 9372062981116543303732) (lf 1712289) (lf 1712289)) (node (lf 3293453) (lf 1157560357721391178) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1216014783430770703) (lf 3522881) (lf 1071984262045827080) (lf 1216014783430770703)) (node (lf 134702322573477) (lf 7896125277042280857616) (lf 9003083080138081812562) (lf 134702322573477)) (node (lf 16174948497) (lf 9371783745845017919518) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991730552880) (lf 9150666037728258162766) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1270064574955225115) (lf 3211631) (lf 8781388847497343172622) (lf 1270064574955225115)) (node (lf 8254873627) (lf 7822203197156533583896) (lf 8254873627) (lf 8254873627)) (node (lf 8120901717) (lf 7600896320263237877800) (lf 8120901717) (lf 8120901717)) (node (lf 135805189939383) (lf 1157559254048997388) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 29139809902597) (lf 1143997876692082712) (lf 90170288537626) (lf 29139809902597)) (node (lf 1056825) (lf 7526983236581629083676) (lf 1056825) (lf 1056825)) (node (lf 14832738461) (lf 9371765740242601426990) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 11141390374) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 846773498580074636) (lf 1144034160575987779) (lf 107764085456946) (lf 846773498580074636)) (node (lf 12249052440094493458500) (lf 7822347314543632957468) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642281) (lf 9298086854736732602422) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293463) (lf 639588113840177160) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 11141300366) (lf 3490079) (lf 1098960780235292680) (lf 11141300366)) (node (lf 8781505959783715618958) (lf 8855139796094808195088) (lf 9002956961756329164850) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 9372080982320913285148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056427) (lf 8043699252721969889338) (lf 2056427) (lf 2056427))) (node (node (lf 936845490254913678) (lf 3457357) (lf 6125057699778824273932) (lf 936845490254913678)) (node (lf 135802102669479) (lf 7895909108658213191704) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544200349672429731908) (lf 9371900839435329765406) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727597867093) (lf 9372063014101892137072) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361549) (lf 3309943) (lf 7748542316153569624078) (lf 10537361549)) (node (lf 4094074909) (lf 7379535382582227583000) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 9150512894450206359592) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445854497302006923448) (lf 747686058896179222) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 11745435815) (lf 900812289283219496) (lf 7748380198661611896868) (lf 11745435815)) (node (lf 565315) (lf 9371702679952213475356) (lf 565315) (lf 565315)) (node (lf 17114587343) (lf 9298086850338686091310) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 1157560356110778418) (lf 1056881) (lf 1056881)))) (node (node (node (lf 24740957921293) (lf 3195179) (lf 11945787400) (lf 24740957921293)) (node (lf 11879686313) (lf 8855193839290336739344) (lf 127556905664586) (lf 11879686313)) (node (lf 131405532717199) (lf 6862963501421172195358) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957100478636) (lf 8855365006862502707272) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1252030385236410391) (lf 3424597) (lf 7453286323483111211020) (lf 1252030385236410391)) (node (lf 3825655861) (lf 9150296712871999160344) (lf 3825655861) (lf 3825655861)) (node (lf 16443482325) (lf 6715398561528040243240) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863572) (lf 2105352) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 7748380190965030502422) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 9371864807339775852568) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356763) (lf 7527055302971760164908) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578857179) (lf 10805788698) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 128104447402149) (lf 1116992771199623222) (lf 134151425392676) (lf 128104447402149)) (node (lf 12101532535098593321028) (lf 6863008536317934354460) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1827033) (lf 9371765743541136310324) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 15570575464) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112160656195725) (lf 3391797) (lf 16375513096) (lf 112160656195725)) (node (lf 133053122248883) (lf 9297978747454954586128) (lf 137454926381166) (lf 133053122248883)) (node (lf 7583965257) (lf 7896026205547059920926) (lf 7583965257) (lf 7583965257)) (node (lf 140203773485263) (lf 9372062992111659581512) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10330573028833030774806) (lf 3514795) (lf 9076707888363561631756) (lf 10330573028833030774806)) (node (lf 16711622837) (lf 9297915701458217795608) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 9150395800859894513704) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 140204444672231) (lf 738678858970333196) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1318945) (lf 783705504496336912) (lf 7748542320551616135190) (lf 1318945)) (node (lf 12819226783) (lf 9298140881439586730008) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 7896161321232462676012) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227422780) (lf 11007172644) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 19998916654) (lf 1144024264971190339) (lf 111061815083046) (lf 19998916654)) (node (lf 1486237360290619458) (lf 9371783744745506291740) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 1990887) (lf 8855274924974350483510) (lf 1990887) (lf 1990887)) (node (lf 3260687) (lf 1157560358258262098) (lf 3260687) (lf 3260687)))) (node (node (node (lf 113810124972175) (lf 3293509) (lf 7231763265011608305676) (lf 113810124972175)) (node (lf 16443187381) (lf 9371873810140984098832) (lf 16443187381) (lf 16443187381)) (node (lf 1522263958689046594) (lf 7896107270340352737310) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16175194289) (lf 9372081009808703979598) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407194837147) (lf 3309935) (lf 9076545759876487626766) (lf 120407194837147)) (node (lf 105015911276699) (lf 9297942723055982067736) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901657) (lf 8855274917277769089064) (lf 8120901657) (lf 8120901657)) (node (lf 9150697582724241866934) (lf 725164211931660302) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1315079681179164676) (lf 981870486714081308) (lf 97866870046746) (lf 1315079681179164676)) (node (lf 1564861) (lf 8043492070646436053020) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 9150422825756193669166) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889951) (lf 1044926383820439590) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 61026184060967) (lf 5829855753602429288464) (lf 9076680887656518287410) (lf 61026184060967)) (node (lf 114912724082885) (lf 9298086840443081441308) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598065704) (lf 9298113876334496874550) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424537) (lf 801717702841434120) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 22541666230281) (lf 3260709) (lf 1098962979258581000) (lf 22541666230281)) (node (lf 3288719401) (lf 6420178585559972954128) (lf 115461874925636) (lf 3288719401)) (node (lf 61028197556239) (lf 6715371534432717832222) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250187) (lf 9371873833230728282170) (lf 16846250187) (lf 16846250187))) (node (node (lf 14295670937) (lf 3408207) (lf 7748371178268217606156) (lf 14295670937)) (node (lf 100617327796375) (lf 6346391613663047041048) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 9371909846634584522782) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407239156768852) (lf 2105377) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 12684861581) (lf 3424633) (lf 9224317870850037137422) (lf 12684861581)) (node (lf 8389107741) (lf 7896044216647034552344) (lf 8389107741) (lf 8389107741)) (node (lf 67626072629275) (lf 8855392010868080934952) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827377979451) (lf 17248206870) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12282355879) (lf 927836086473351212) (lf 7453286336677250744356) (lf 12282355879)) (node (lf 46734412161093) (lf 8043555121041219354652) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 9298113871936450363438) (lf 778329) (lf 778329)) (node (lf 2105585) (lf 13154656324) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143932933) (lf 3326251) (lf 1071954575231434760) (lf 42333143932933)) (node (lf 16174686377) (lf 6862963493724590800912) (lf 137452510462026) (lf 16174686377)) (node (lf 1071971074416656526) (lf 6862972508620426952734) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69826572574799) (lf 7896161336625625464904) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 3359063) (lf 107761535320076) (lf 10671562903)) (node (lf 3825639465) (lf 6420223625954293252120) (lf 3825639465) (lf 3825639465)) (node (lf 48934106587159) (lf 7822203205952626606120) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982617780) (lf 141302814277640) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 105014032031895) (lf 3506557) (lf 7748434234160559046678) (lf 105014032031895)) (node (lf 4228309023) (lf 8855364980474223640600) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 9371729710346070769708) (lf 138003407790235) (lf 138003407790235)) (node (lf 138004481663163) (lf 1157540563290570778) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 128105521160357) (lf 918836583665786938) (lf 8781596025174830497828) (lf 128105521160357)) (node (lf 128107132035269) (lf 8043600157037493141532) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 8043681235024925491252) (lf 1810649) (lf 1810649)) (node (lf 3514795) (lf 17248977012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171471) (lf 3522871) (lf 1044946171204288520) (lf 1171471)) (node (lf 64324987412517) (lf 7822320286348798918672) (lf 9002956974950468698186) (lf 64324987412517)) (node (lf 14027448521) (lf 7379535385880762466334) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 9371927886321861476428) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14563877015) (lf 3228003) (lf 9224317869750525509644) (lf 14563877015)) (node (lf 1531963) (lf 7600833261072361553944) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101206) (lf 7822239234749645635624) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905775440055) (lf 1157522970164740108) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 270353) (lf 927820693310562320) (lf 8560235088593331830806) (lf 270353)) (node (lf 516157) (lf 9372080980121890029592) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 9371756733043346669614) (lf 14832853205) (lf 14832853205)) (node (lf 16980598973) (lf 1044925284308811812) (lf 16980598973) (lf 16980598973))) (node (node (lf 11068316686594672459788) (lf 1117005965339246659) (lf 134151559610406) (lf 11068316686594672459788)) (node (lf 129207314800843) (lf 8043681221830785957916) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577798375) (lf 8043681236124437119030) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 1157562558757945448) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1187857) (lf 3457353) (lf 7231799293808627335180) (lf 1187857)) (node (lf 9002857885867424759972) (lf 9298239956233342550032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605092925651) (lf 9298059819944828796958) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577896691) (lf 9371927890719907987540) (lf 16577896691) (lf 16577896691))) (node (node (lf 119857371906203) (lf 3441009) (lf 7748434229762512535566) (lf 119857371906203)) (node (lf 855787295844221082) (lf 7600869289869380583448) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384921) (lf 7600959370658021179432) (lf 14564384921) (lf 14564384921)) (node (lf 66528440393833) (lf 1157516373229092878) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98967590600869) (lf 783713201077731358) (lf 9076680874462378754074) (lf 98967590600869)) (node (lf 2105535) (lf 9371657643955939688476) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 7600959373956556062766) (lf 8523604055) (lf 8523604055)) (node (lf 140204578693311) (lf 1157559255793827878) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7449468943) (lf 7822104113566684741648) (lf 127555295051826) (lf 7449468943)) (node (lf 13758980293) (lf 9371900838335818137628) (lf 13758980293) (lf 13758980293)) (node (lf 136904835915945) (lf 9298239977124063477814) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195163) (lf 1044912086343319560) (lf 3195163) (lf 3195163)))))))
set_option maxRecDepth 524288 in
private def p38466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7a3e9cfd10fa60194074810725554d1e13680a2a55701fc02a805703b20fa400091e787a64aac0ea4fd18fa607c498e8107015a01fc004800726c61a3c02b8fd1237a10048d64fd18d1e479c2eb8fd104a24d528f3d1e7080247527e8cfd1080247547d693469fa3479c7e89347834609b40da80a3268e02a29b1c10700fe0024003805726c6104c20391a4a6cb17940d15363820e01fc02a81d901d2049c00c9343050202dc3f487a7106e07529b0c1650a1203829afc16501c14d761a58304a6b707640e747d381d2041c093801900fe0024003805500ae07640e788370f4e1f4c3f4806f017202dc14084bd0832143c9ae935b0a364d7c347869124914d7e246825704da46c29aec40107ce176430f825704da46b29add1af26861a2c347869124d6130c931535982c20d340a653578fa624ac44353558336060a9a9c5e7002d4d4697e8826a69f2224455534d87ae4cac44382df0f4e096c3f48281016d3bc63458ef1214609b405480a3030614149a5c2d901c14cde18f9336a693178c2ed53478a0a03829a2c9130fa913063c8857f0ee512fe26084bf0b654d0e1368256a6831dd42f186faa67f186c2ed533d9206203299dc7910b061dca99cc7910ee54cde3c9855d06ea0454433933592722022999c7970cde4cc61ba8901120621aa997c4a909154cb6344848ca657000407988030f5e222c1eb5329915624b6489892ca64f1a2c2ed48bf928a22fa992c8fb113b251444e532384aa096c345868f04da4712990d2ab25614c7e13e8184a63b006c0fc800126374bfc0c7531991ba174a2d4c85710b21ee43dd886710160dd42d4811499f320ac3f6c8f50fd933de3cf879d19f233b42f68cf6a5cb1a249725317a57e0f5a98ad30f03ad1ea63d480028f6f20bc23d87b711614c4e0fc81d6a6234b3c4124e898f3e1e74744530b8f6e20fa95ac7b710f126d64da861b0f361e6495a868f0e824c2c1cd92770a723ed2985c61b0f361e64347874305be1d04287930b25254c3e41e930d80061ece3d987b0a6171e7c3cc81f103f219947838419086e4ab47d8530987ae4c1695581d6a6031edc41752b5936a186c0c3879d0f361e6495a86870bc61d043a192e50de21bcc28782df097a0a047c692ef1f694bc649587d2a5c74b8c0c952b586fe26d430d879b0f320e1c97892b4a5bf0a2c96f92d2a5e33e3497885391f6a3f0c9848f38a5e30dfc4da861b0f361e642e185bb070e4bc42a14dfd8f3e1e742f885f31bf93a262f885f31d114bc634692f0a5fb24ac45452b585fe1d1a444c913111126d63cd8799070e0dfc30b89b50e8e1d0434782fe8f470e9c43987a30f431e84001528f801e05e27d4c39b09264be27c7c7b7104526d67d489b5251e143c30b818707220dfc7c782110bb61a3c7c9839b030e1e743cc838d06fe1a1c3478f970556174c0fd88e126021ebc45692b508f53e3e7c792fb8d1e176a7d4d28f1f523ed297ac79f0f364bf2979c40107613ea630b879b0f32175c3a192f30b8616ec94785430f3a4a6c7d44479873611e2943d2cf10693ea61cd850f250e3f8497c84931f514a1e1cd9286914f4a7c45352f38c2e1e6c3cc85d725e54a56001929502f137b632286411bd922be2eb879d0f360e6c457847b08f212f424786b725ea09349828850a5eb1e743cc828105161bd47f348af8bae1e743cd88af0f66214c125825d0d723efa7ebc39b0d321a5c12592ed08f13d1646588ae9c0723d445649b5a51e090c2dd81870b920e341bf92f50d021a1c1558e031e7e3f5c14584d7136a4bea701ce031e8a3f9c984c39b25f70ba49734e03a5f6061c121837f071a0aac701530783f6074a7d4c79f0f364bf47d44e038a1e380c982c7af11c24c0e1cd85d29c070e6c3ce879b10a222b41248e0308f14c061cd879d0f3207ec2e98d6f1ad6238436187af115a11ea97fc5d3104e24ac46e52fd87fe18ca97dc28b1f854be623c92f7915a1ebc96852f58486185c3cd879925e70e1c1bf92f185fe1d0a977c39b08f60934976c8af1196214a975c201032526d63ce8799073626dc4dd89b50d863f5a947c6170f361e643468539251e1d0a974c92b10994b9e14592c38ba64b0c12652e58f3a1e641c6837f0de21bcc26a82a89c071a6c34e8e02a5c7209c3d3884d04994b6e14492daa5c317342e483c50c254b7e0c992dda4f6213296dd2d7048d4b6612492d7909a1e9c4138190a5ab0a2479052d385160932968c8e10ba54b3e493881aa59b4b2c96185d2a597097c12547cb924e1f2a964c4a901514a9e1cc92a6a58f1e743cd84ab0d6d4b162e9824b25872384960c8f510a14afe00188892573244c3d4528f8a1e1e7c3cd928f257218ca95ed28503a94aee25483b0a5733f341cc83e9254d4ade2ef8fe2a56b1b1c959c6c91b614ac61cc83d4a55f1e743cd826f0d714ab694683d6a55720f4954c8cb11194a9e94683d4a54b20dc951c7a7104e063a946d28d11114a8612d828103254a7e4938872a53b0e642e9529b84e21ae294cc177252f000c94ac81b124e1e82949c5d32506075a948c91310714a3e93b928785be4a1a946c7ab2517237c2e94d5d8f3a1e6c6ae8d950d32365a944c1fb1f794a1e93c92858ba64a0e41c92819226237a93fc19324fb20dc93dc92b104d49e60fd81d6a4ef0e647d8527583f63f6a23ac39b08e9) (ReplayFast.packedGroup 6 0xa649c382e923414e1e36286c916a5470e8e1851b23794e0e0568c7e8b530c3415b824506ea16a4130531d9272215a8d4caf900ca2d12852cae500ca2c2263fc3cb18e306dc00b4a9395c6019457f4a8b951601945494c39815a017c0b2935f09c616dc2df85c90a0a142428584ff029e308c63b8c7518fa2db43ca809b18961a6c161847f098a154c2aa8c7118fe0cc41ca81230666014c61c83151ea709941ba85a990ae24e443344c58f2a127445a87b9119e24742d984c50e0d11fe11b823118721f4c18a826510ae1ee443381fd06e90f5609380e3015a006400d808302be017c002800707aa1c6c23f82b506f20e049bc8f53153a0b4c1668aa3154a16a4182936e9ea70e041bc82d9270e0c146104ed98a0e1c5a400c0f311561c0e489880088ff0064056847f024e007400380050012057c042801b07aa1c0c5548a9d1ea60dec1bb939d1db207040e585e10c120ddc76c871b020e02948528ab706ee1c6c07182ef154e0d241a7830704a62a9455d86f30d8a46aa852c37f06ee12d425c90a50eca0c7c55c4ed98e36038c13683071db13d4e00c847f020e028c7a983211db13d4e38d80e323513d467a98f51072946a61828ed985de2a9a381c71b020e02b49af84e30b7e172428285090a1613fc9c180a9184631dc63a8c7d06ee0dec2ab87951db2072c2f583af23521a5424e88b50f72233c48e85b3098a1c0a8d4c76523521a5c63f4ed98e36038c136830705de317a1eac12701c602b400e80190036020c0af805f0012001400383d51db20de49bc810727160e241c0810705aa0b646118c1d062e02a4858817d1832426c1d493a1184942c60c181eea14b0ea4555855b022a20343de889707e93b6600380050012057c04280830036006400e931d07aa02b423f8ed906f60ddc0838127271a2a74554939f0146429485853a58c2e18e2858c10701460294858909b097209fa858c501153e42c40db83c927470c6c1d48aab2743156c08a880d0f7a21140ef50b1a152072485883a90c0e4e6a852c26d214a0a6484b539f803202b423f81270036001c002800902be021400e83d5263a3b649c68a9d020e4e7c0bd909b214a425c052829909724e429cfc019015a11fc0938007000a00240af8085003600741ea938d273b041c051429985f20a649ccc68f04b54e3608380ad26be138c28285090a1613fc0548c2318ee31d463e85570f2a4e6461c831b27194e660bd933d875e426a76cc12700be3b6276fc6090e313b6608380ad27062a74554939901463b6476f50a7a67a211276fcedf064209e49cf8aa69dbf038c9b48edf214e4e741ca81b3273f0ba484c539d85d23b72853c2e9214d3b7e1748ede9db3028c052826d04d63b6476b909b214a0e541d4823f2737185c31b539981464e5e11b832702f64e5676c8ed707294e4e11b832702f607ba9c1c107015a4d7c9c184e30a0a142428584ff187231dc63a8c7d0636155c3ca938d822a202440587b90f76233c45b84bf092d16a618b85a8a6ff05949af85c9072946b634385da88ff038c02f8161271a05321eac3d5024e038c05680190036020c0af805f000a001c23f82b506f20e049bc82ff26de0c449c38a9d05a60b3455185a9154911fe9bf83d5263a041c09380e3015a007400c801b00fe017c004800708fe0ddc1be91ad271a2a7455480a501461ab4280939104fe0174232856707520f3425d81b70d1a47529c6c0e326e603a49bd51ad820e4d7c2db85050a12053c0548c23075e01540bd93910d0246b223fc10701c602b49bc938d153a2aa405280a30d5a14049c8805d0ace0ea423284bb079a1a24346847f0c120ab49198ab1156e1b1c552539182f64e3e193827ea71b041c9c18054a6ff0f54083812701c602b400c801b0106057c02f8005000e4dfc1bc838126f20bfc9b7938727172a749c4c2d301454e1e18882b505aa0b641678c1d183e16a612283350b5209829c2c5e10bb54dfe9bf83d5263a041c09380ad003a006400d807f0012001c02a80e300be4e141bb837b06fa4e1c05280a304fe12e48cd91ad23260ba430b9373153a176c2f081caa70f4d7c2db85050a12142c0a780a9184609fc0e581c10bc21adc31385daa70b4de49c180a501462a7419382370396070413f85e10972176c30b91aca70705949af85c90a0a14240548c2327030c9c11b8394a6ff041c03f937d83d601529bdc37d00be053c1ab85b70b1e16649af8af300ca2cf29bcc16102994dde1d483cca6eb185c2ed537386fa017c0a7834d06ae16dc2cc935f26e32c6c0328ae6a6d30bfc9b4814d154e4d8462f536f98420b64553536d901e0dd43df886ca6d71794104877d0cd14da60b08165154d4d9e56b93611a154d8e3be8660a5fb09cc8e2c1b503053f460518fd101511f4e620936115410f563e98107024e02b400c800700020f54345868f0d224d8c8e291c3098602e423d92fd0fd14d8e13680a301524d6e0c1935585b23f429a6c803268723d441d43d58fa6041c093801900024d0c1ea806526990f5600c807f00024d5414080b70fd21e9c41b888707aa07640e9535580fe000412d82df01e6200c3d7883b11164d541eac05d07d20f529aac2df26b54d0e9a1810700fe002400380572346001c20091aea6871f4c093801926860a0405b87e90f4e1ffc07982df255709b412c4fd18a0a)) (q (ReplayFast.packedGroup 6 0x2a943ca833501da1ffc3d387e9017213a49b78a87071a0e0415a83db023e1a5434d8699155e2ae42b587650e62095c17f4335866a16a21edc15f010a020c00d8019003a049c1ea80ef00be02b4071837926f2053454e82db156e0b4c5518aa9150e0e0415a8009062a0c3454f80ed07e21ffc55587a70fd202e427481bb155e1a6c2a984c483770e241bc805f0a020a3c5508065155a117c00b81bb07950a3e0cb820e829b0e0415a80e30012001c16a82d9059e0b745b08c1f183a30c404e8c290d3613bc08f8315061a306407683f10ffe30943d385530fd2131405c411f8f2a099442b87b910ce24741ba828f0e0d03be077811f06ee049c00c8007000a00240af80850106006c00e80e307aa30e40a68a8702c62a740508aaf26d22a7c1ed8aab108e0c749998ab90ae2048a999c07f07b6001c0048019003a057c04280830036038c09383d5187205345438a9d023e0ddc077936900b10f6e0938019000e00240af80850106006c00e80e307aa30e40a68a87153a047c1bb80ef26d22a7c0508aaf155202b402f939d26662ab400b819d032e1f4c0e68377150e038c0b1856f0246002455380ed069e1ffc55d87a70f221fa405c857f2756119421e844308020f6c1e386070cc14cce1bd83331552057c03287d306a20d640cb8aa5157607242f586070c122ad455b863f057a4cca9cec0070012057c04280830036006400e80e3024e0f5461c814d150e03bc08f837702c615bc0918a9d26d22a7c0508aaf155202b402f836b061e2a9c076834f06961ffc55d87d30f4e01943f48aad017215fc9ce93ab8b162acc2a593b8a73b1194203843ca6d30284071817b07e20ec48d143f182c615bc029812281df001c002800902be0214041801b00320074071812707aa30e40a68aa9015a047c55193af0fa60194556837f06f60ddc5438163153a03bc54f831507e22ad49d5939d024615ac2b78aaf2657211c55543f18c0e06140e540ef823e0ddc0938019000e0014004815f010a020c00d801d01c60f5461c814d150e058c9b48aaf01de048c2a485650ade15c45598aab15724cac3c9869d27621c843aa893b127a1eec3de88b7112e126c28d83f081df049c00c814d000e00240af80850106006c00e80e307aa30e49b48aaf155202b408f93af0fa60194556845f06fe2a1c0b1812100a62aac2a9932b27620b7c9d98abb06ba1e4414080b70fd21e9c3ff80ef0af24ee455884fb0b2217429dcc4e508e616cc24b93b7919e4ed649c88b4a767117c1bf833306aa165c55285d10b52141c3ca8ab6a7630ccc55380ed06920d3c3ff8aa515761e9c15b87910fd20dd405c886d09ca15fc46ac7bf11aa16ca9d7c34b275e2a9a995c553023e0ccc0a68007000a00240af80850106006c00c801d01c6049c1ea8c39015a0dac1868aa701da0d241a7834b0ffe2a9455d87d30f4e01943f480b909ca15fc36485b3119a233c3e187b91286224c3b783f10a3e4caa9b4c11f06fe049c00c80070012057c04280830036007407183d518720534543816315522a74056805f0ad614049b482df275e1f4c0328aad08be005c2e8819b0b2e0d729d7c33306a20d645528abb275b1e442d45369800e00240af80850106006c00c801d01c6049c1ea8c39029a2aa4280811f153a02b402f8aa701da0d241a7834b0ffe2a9455d87d30f4e01943f48aad0172117c00b84bd0d920f2c0ce8609036e1be48dc472f863a226208fc1270032001c002800902be0214041801b003a038c1ea8c39029a2a1c08f832902c62aa454e80ad00be0284557938b153e210c1ca82310fa60194556872f108e2aac2b781b90245211e2a988468373117c00b81b9078e0f2c20091c18b6e10f2397c019003a02b400d8a9d150e0ca40b1839504621f4c11f8ab5000e001400480a127162a7c55780e3061e0c7455380ed15721ffc2b887a70fd202e405b84bd26d209c413682530eca122430b87350e5e2acc55d84730c821b248df91c10bc61982421c79b0f3a2ae455b8555063a1a5c277849d03be22dc4908842a7170ca411b939702f6014c1d88f50823f049c00c8007000a00240af80850106006c00e80e307aa30e40a68aa315522a74543938b06160e0c1968331023e2a7c55c889915564eb41d48aaf030a1a740e590a10c121afa9d6c185213522662ac884783be0fd442388d711314e2e0af80830032049c1ea8007000a0024042801b003a038c61c814d15464e2c543816315522a740568395046e08fc1188a9f156a1f4c18a879700ca2ab49d5939d024615242b58571155e2ae434e81df0eb22114481893ca73b058c090939ca7571e5c18a85730b2e164455d8ab1068a19049d480b70fd21e9c3ff81cd01d94ea615b86c9274f0dd499c93a190ca4e7e4a28942a73b117c2e8938d8a02029a9c5c0070f1e1e643cd879d15762ae455b83190d320b0c13288570f72219c1ba833b068203b405b87ff270724ac3f4537b8f1e1e643cd879d15762ae455b834526e70c6416191a18d323d4a0a6c0070012057c04280830036006400e80e3024e0f5461c80ad00be05840a6814f06a60d5c1ad937326f60ccc1bb85b50b6e16e42c785950b322a2c09190a523521e442d48a932386468455f80651595470e574806516494686050872306f6006400393830382072c30086090df2121c1e292f32386) (q (ReplayFast.packedGroup 6 0x211c0878acd100e20243e187b9118e233c2d984bf09d2148c56a871b0e3a2e0c56b42f1829a02b400e80190036017c37c835306ae0bc45638abf00ca2b2c2cc845f08864d9400b42f185e21be41ad835706a60d341bf8377066605340b080ad003a0064041808502be017c0048005000e21842cc814f01ee33cc5998b1715d22c141ed8b2b0f221c8c2bc811b112217442718b23165e1b1415e8b570ede250c3e1886512360dd4383830f0d2a4e4456e4b238a0613f45938847165122462bc879108c211745968b230c8215343b889430f8622441fa4ddb82f6072a679c45f087a110c30e83e5002e0674330860707fe0f1a430c6f906b60d5c1a9814d01de02b400e801900be001c85291c3235221842db85b90b2a051c66893870dea2e4e63f917090c300640a686f906ae001c0af8083069a4dc41a990a506b646a43c88335152600748e1837b05e20dfc0b080ad00be0024002814f01ee218427d8507270e1bd408b90d090c346a4852805f10c22e4c6798d4d08ca1b146a44d4d8dea4d4c379868909b1352605081170762430a5c9c11b0ba121863048edf03921c5c35986a90bce1bec24584d885e31be41ad835706a60d341bf8333029a0584077801d0032006c041815f000a2e4c5638a8915b22b145618abf0f220c44032810d1596201c404859908be1f0c3dc886110ce0dd415e828315aa0bc428387230e3e1744568856315ad2e4e37c835b06a60d341bf8377066605340b080ef015a007400c808302be017c0028b931b7635242cc8d4d029d35261ad835706a60d341bf837b066635226ddca9116662c5c58287910622043440388090f861ee4430886706ea0af41418b2f05e21c6c391871f16562cc435885630ec935366dd8d4c9b7f130c1468b0c9b7714040524d4d88be1744081855f014935260af90a5238646a49b88a8b0f220c4408688090f72219c1ba82bd19e618240e5850704fa3b7a679cb4100ca2bd21edc3db1665336621e844319ab187433046f9829a0584056801d0032006c041808502be017c0048005000e4de40aa85b50b6e16e42dd858f0b2a16642cd8cd501ea336437c8ad915a22b3c3c8884701422b3237cc329072a02b402f823123861be46688d4904a233cc6a5d3530de11be6118937123520ca48528cd1270e2d5c08b8d4b0deb1bd42eb86f89a9742f48518289036642ba5abc25b26461a1434787230e3e1d945ab4cd982be33645608ad915962b143c88065066a2afc561819f05520ac4678c68b04b1336666c8cf09a87350c3b94cf182be33c41188a9326e20cd48528d431a93066c1544d4384b21a2c679c19b056133c608c839499ab02b402f816102aa166c2ca858f0b7616d42b9814d01de006400d808502be00240028b9319aa2a2456c8ad1159e1e442a88847021e2b3440388090f861ee446388cf0b6612fc274852315aa1c6c391871d0d662b1456b83210ec93356056805f02c205542cd85b90b6e053400e801919aa33663c88cb719a22cca66ac0050106006400e80ad01de05345c98cd500be4de40b081550b1e040a66bc15f23522a2c852810d06820a0c9b64cd580be05840aa859b0b3216542dd85b90b6e15cc0af8321072a08dc11891c323522a2c6688adf0636043440388090f861ee44a1886719aa429412782ad05520c042f386870de133561a0938726720dd40ff82bd15e92b7e56d806515bd334630483ca996f1e443ca8b5c996b1f0446c4b93829a028a5c1c6af0ec90f6e3c883da8ee7065415443db960a2bf419a8b16829b058409280ef015a007400d8083010a057c02f8009000a001c0a682b506f20e2416a82d9059e0b749bc81550ae616dc2dc858f0b2a16642cd877307b603d404e8b8317260cd46718ce1108e337a5c9ccf319ea211c6784b8399aa33444238cd287b7006c3b980ef003a0064041815f000a040c16f83db199a2e2418b8b9302191dce3c887951a650f6e16f80ef0032006c041808502be017c002800707b61dcc5c9810d172e2e3c5c18b8506824ea431e82149727001c404880b0f721eec433885906ea2e4c1308287016e093497487e8972733641a08cca8ee70d7c65a8b97171e2e145c986c509d2085431e83cb0ee617ac4a487090f76247a65ac31719aa335c669855109d22f8e0878b818b66202449c88ce87b7057c1ed8b81062e0434404880b0f721eec433885906ea09841438b9d99d60d1465b4b81971601945c043db996a0194667414d82c202b49af84e30b6e16fc2e485050a12142c27f814f02aa0ccc1a6835306ae0d6c1ed80f701362e745d2814d0f221e5472b414d97c6152c0a68dbd0b5237725f1cdbf0b52377a5d2ce431b76376c3ca85a8973b38443ca8e091c163834423c54b02990f6e19983db19da342466d8b8906221e5415e87ffa6da04321edc0a906f60f6c5d28bb917ba2f8c5e386c70ffe05ec0e68b9c8fff07040e585e1075e1be48d543db87b60434404880b101a1ee43dd87bd119e22dc42287ff02f6211c2ab849703be30966a58d4d0f2a12fa423cd491c1207346c047ff875e468a1edc37b06ee0d9c188831f063638247058e111c26350c2ab84c502f61a540e0827f05321d921eac5490aca15ac5598aaf029b15d49dc40ef82be0214041801b0032049c1ea80ef00be02b4071837926f2053454e82db156e001c1698aa3059a) (ReplayFast.packedGroup 6 0x360c6ad8d890d360b0c3ca84c5108e154c6c28d7d07b2043c08b83af082d043e25f8542821b02b49af84ff0a16027404d9361020e31dc63a8c39189631f434d811905861e5423f884726fe31e419980f918be0c347a940b7829a03bc00e80190036020c0af8005016e0ad4086810f158e308c5c482d505ba04cc6668aa11a11043e15a82d305b20b6c57e8aa915222b14597410d816e0e241bc82b5029a03bc05680190036020c0af805f00120014003810f021a2a7454480610266018c55f8acb18821ffc18b8ac105960b5c5618215016a197456784fb0b22353426f4c4188be0e341c487910f2a1e5c56c8ad515a61974143c6030cf904361c6838b056a057c03f805f0a120b5416782dd021a04cc031828708be310407f8ae50789310662081832111310602b8c41030645b2620c3a901512f8e1c0837905fe0c14591c68f04ad0a1e6678d1715422e2a086cb61183a30c460f83170f2a0434404880b0f721eec433885906ea0a1c1304ac582662a8618b87950ffd2a2e03280631541043e05b82d9271102de0a680ef015a007400c801b010a057c00280b7021e2b1c6118b8926be04d427185050a16340468485570f2a2f8a087c0b7029a03bc05680190036057c03f805f001200140039361153a0184099813500c62afc0878aca8e630d2c1ca46f98d02176a087c0ad26c22a2437c810f014a140422f8a9d015a03fc00b819f078a162c56184a9016a1364567410f9da23b54844908f1da6060c0c08ae504f209b41178ad1072a42342a8835906960d440878ad9158a2b0c4038723051a1f0c4a1876e8df302b49b08a8a85e30ea41e240b7829a007400c805f05e202dc37c8aa900c22ba411880fd06960a3a37cc7310df202dc178814d015a007400c8b229657162c2e84b23814a017c07e80ff06962c8c56ecadd07b52b9622f858b12362b942e883d9162f14041d847318df202dc178814d003a006403f805f0012001c0528b17165603f41188007000a4e5c004832118820ea4107821503324e54190826d0602186c2ed87310c712b7e1188adf032e0702595c0ad15ba0f6c07e80a5015a017c5954c419dc23b8c1ca4b838b7616f41ca4b578752159c20b4b2b81fe2c8e2c5832108be140421e83cb078a0f7c30084b918fe176c129827e962f015402b823702f60c9c1d48f5095bb019403187d29237157c2b083b08fd311942c58a9287b72ab40308aec850b219c1ba418b8ba64a0c0e940b785e20534077801d0032020c0af8005000e0a14199837706fe02dc554806115d20d641a583511b760f6a05bc6f904ba0a141bf837d05e203bc00c801b00fe00240028007014a140448d845f15164224847827d04da12d42548edf211a174484985970b2202dc37a8dbf212902de1408249109a1e9c3f48827017602dc2618061212a062c152908a9517117c052850115ba0f1248dc2f1014a1be4142837b029a03bc056801d0032020c02f8009000a001c48d9089211e05ec5458adf98e2065c0e44a8b82be2a2c56f93a300c22c5a48dc0a500fe2c8c1a583511656246c8b64b2b86f60dfc1bb84b509720ea402e817b272207040e5825b0532181c2ec87650c652c8e056807f15162b748b68f3302f609b456f917506362c8c1a4834f19ad2b761d480568df30bc40514523816a2c22142c2f1029a03bc00e80190106057c02f8005000e1be45548a9100c204cc09a806315d22c94051828515ba05ec7938522850b08c418d810d100e20243e187b91286219c1078215032a18f432e8b0516661e4499c828506e91be6178814d01de00640048005000e1be40514ae588be10f237cc0ad00fe029437c8ed11daa422413c826d072a423411881b321160aa414488c7954a018457246f98df2231c79346f98a461be402e4b2395be4dc40e687d3162f018c57648c79e6a05ec1d4805c8df3140423283a922da0f347988279037a0e52291c17b1e4a4e02178c14d01de02b400e807f00be0024002800726be16dc2e385050a12142c27f86f90a460bc446380ff01fa0bdc1a48b17075e1bd485990c3051a378c6ee86c31bcd2c5e02b8a9387b210f2463c891069603f225fc48709121a342a342f1897e02b403f82f08a4702b49af85090a0a17240b2814d01de006c03f8009000a148c054938100aa231c07e82df00120014003933d04ba002400281b304da0ebc85992db2151231e9af85050152231c9bf4523a6be142428285c902ca01fc29146f9815a01fc37c834f01fa4d7c2848505097e4d7c284850505e33f44178891b82f6015237cd35f0a0a17240b286f901524e0402a935f0a0a02a427f850b0b9216dc07f80fd0e760c843c4878b0d82178c48d86f7049e0c0248dcef10601231e19080fc9123224403280631881224663980611afd1be69af85090a0a17240b2852381524e0402a82f0897f0ebc8b642f1875e423a0a6c0ef015a006400d8083010a057c02f8009000a001c0b0814d05e20ad41bc937902aa15cc2c785950b32166c25f80f50a462b645688acf158a1e4419d87230df20b441658ad515821b0c18688618ede1c1e9d083748df32b643c88acf108e2b34561833501422b02291c38906f2017c16982cd05b632dc147815f1526429419a9370897f02b402f816106f205542cd85950b1e16d42b9838d0702057c9c48a8915b22b4456787910aa2)))) (q (q (ReplayFast.packedGroup 6 0x13ec2838acf15aa211c161869b15a213142a98a931591148e566845f07aa0a1c5688847159d04665638501023108163ca820515a90a1e22f81630b2217442d483c4840b117c3c8879715b22b4c32e8235050d0466563845f02c602b42b585d10b222b3c05a8ac306a204641ca822f02fa45bc08b909c82332b1c185832d066205f455e936711322b241d4811922d904360b180ad02be017c9af93610136027427185b70b7e171c2e4850b09fe308c6668d011a12340c03080630d361e5416180b5108e32ec67f84c519b634142aa855306a2342c67e833107b20e54220810f045e1974102811702fa0ac415490a10d0a352a05cc0b7029a02b400e80190036020c042805f0012001c08680b91552018457481b9832e005a05cc007000a002404280830036006400e814d016e043407780ad00be02e40dc852309f62b7c03080ad00be2bc405a87d3118d148e0318135026602b40af805f10c2148c3c7879b0f3a02842a4865916822d0c59c873189de2a422a4c9430f3a1e6437a8549161a2d549c38ac48a931e743cc85cd015a02d458a8b110d862ad45c9452384620ca40b180ad072a0d641a583510a9232dc2918659168a2c6c5848b410d8a028459c84ef10862cf42b285890ba2119459a85530b66233c3dc889307e9148e194816304620e541ac80ad06960d442a48cb70a46117c1ea80a10e622c345a98b55163e2d1c5a784ef270e210a398c0b51616211c58745498c123b7c35987310e2e1a5435886590d822d0c5a28b1b16721e4c2a44861826a0184056815f00be2b743f58af101422bbc27288610f1e1e6c3ce8af715ea2a4634b8555151316cc9db849c90c3117c1ea8af3108e1e4c3ca8af715ea1ac476f41b980be2b7c0dc48438f22152c39188418b6621043b7454986261c7c2aa854890834e7c46647318462182476f86a90e2e07240cc86fa8373057c03f805f15ba1cc42db85bf0b9213ec283850115622adc5578795108e2acc0dc87d3156e2ac455286c71082210a0dccaaf0652058c1ca9381153e06e407c8aa70fd20c3c99541b982c6048c0dc80589087058c37a835d01f22b948bf484188be21043f48d490f06110a420c45f0652058c091810f07b20164221817b0f0645c2398c45f0fd62ac43988ab70f2a0284557884715660f541bf884327162a7a3e9c19b002d1cc622f879d1dbe1acc1ea86b1155e2acc55c8793108d0f560b18aaa8173001c0028009010a020c00d8019003a053405b810d01de057c02f80b9026604d403183d50fa6138c2e484fb0a0e14045488523128608c40b18841161a2d4c5a382b70f2a1a6c19a811f163e0c2c3984841816a2c44585879505861a6c42384c5161e154c3f48b068a472cec4a185228fa708c40568aa10fa6117c42086591286058c4308b0d16a61e5419a8b1f064a0d2c1ca87990dea2d543628ac490c302d45888a8910c21e6458a86f50d862b167a38ab5822e3bca430c163072a0d641a58b1516061b0c4308b0f155715945954a8985861e54185833106ea2c4c43386990f72215c13247d38462058c4a18b09056e2aac3e98b410f2a0cd458d8325072a1e6c5448b4295570d641a58b45275a2c6a550c0ad15fe1964548cb01016a2bec4a1c3511541196622f859109b2137c1e584430d12177c32c85da9083117c66843d580c202b40af805f15ba2b8c1ea84e309f6141c2808af115ea2bbc3ca82c30d36211c2628af30aa61fa457543d588be018409a8133015a057c02f83d515ea1e5416187eb15e202d4463894310821e6c57b8a8986324682420c163108217424a1c5650ad62bcc4238aee90830b0c3ca858b0b2e2bcc57c86c310c22b9c548823715b60c541ba88670f7221040ef486185861e5443047eb88be164426f87ff079610f422185df0f321e7c66a43d588be018409a813302c6057c02f879d0c123b7c3ff8717079a1a5457886c1016a2b944638af30db62be43c8884715de1abc4a18af68173001c0028009010a020c00d8019003a053405b810d01de057c02f8aa307aa07c411893af15422a9405c87d3156d02e605b8163029a0064041815f000e1e54161833515122a9c03783250faa0e543d5879b0fd62ae405c83190d3213a408f4aa1846206541074a8985861e540b18335154e0c941ca87990f361e7c55d8ab9156a0d0436283190c7e1c1c99d47d382c61e74304839503960cb40c243d5815a057c02f8add07aa1f4a4a1c3190a9e1c742a4c76f0eaa250c4a2893487ab4e341ea447f87e22aaa1eac16315464dec23f8ab70f2a117c3ff8ab10a922a241ea85d095130b0c3ca85730b16165c5598abb0d860d145448a91154e2186186872310c12a460b1832506920e52544c34505861e5411b823f153e2ad418a8641274d1ffe22f81630b2217441e2856b0b5315bc1d845499546058c9bd847f156e1e54161845f015a2ac427485a9155e1a6c26288470a922cac55945a9956e2a9455886c708be058c2b585d10b2e1bd45c9811718fe428a23fc45f0a0e182476f83cd0972029a086c0ad02be4d7c9b0809b013a138c2db85bf0b8e142c27f810d00c204cc23f823115222a243ff85a9056e0b0c6f14a8986a2350a2d4c7ff151216a43ca8e4b016a378a548c32506964dfa2d4c5a9174a0c346f1869b1ea52a266e880b51c151ffe6da80b51b7911fe0af88911b02) (ReplayFast.packedGroup 6 0x6423d3c8cb10ed07de3cc879d1c0a1f4c3cf81a50f36199c31983e90c6a07644568e0713760e340fb8db7272205ec34885db04b60b7c3d386971bf212a43d78f611f4e05cc0078823256a0e9a3d7c79b0cce1e7c31a838d0bc204623d3cfdd0bc2177c7bf8fe7050e3fa40c8882710561e9c3d78929122a1cac367850f097a12320fbc7990f3a38146f384f30f3e380422b879b115a381c3c7839106fe1a641618fdd0e16182c2f085dd123e3dfc7f087bb11fe19c40fb82111add1f4e3cf879b0cce18cc31a87990f3a3814703838d070e0dfc46388730c02176c348868d272236dc34c88390fa521ce3cc86670f3e1e6c31988c7115a1e747028e071fba1a644398db6918f1e743cd85cd0b921a0c35b85db075218041e148ad8f321e7c700879d1c0a17b46f385eb113317342e483ca90e71e7c3cd8391071a376c31a4859924224ea3fec7c10ff9210e0bd81c28fff18642ea879f0f3a1e6c2e6860d0c1605ec5ab863a8ccf1e643ce8e050f36381c3c7866702d21ffc6db81850d320c64161862904ca37a442c85590f7624ec3ac47ff8cce1ffc42186170c3217543cc879d1c0a1e7c700879b1c0e17341c3837f04da0c046ec88390d2e37e44398b570c7605ec675860d0bde2112439c79906fe0e1c1808dd90f3a38143cf8e011bce182c2f688459f220bac7ef47ff8bb21f163ce879b0f5709f435c46678c2e17643cc879d1c0a1e6c703878f070e0dfc33387c51b6e1ae434c831905863fa43d586291bd215643ac893b0f762164131824305d61f4e1808dd88f571e643ce8e050f36381c33387c51b6e1a642ec86b90f3e38044dd863b0fa60fa42098fdd0bda1ffa333c6190bb21e7c3ce879b0b9a170c1c8838703de18ec20b866709721ada333c6670f551f1630b86190c2a17643ce879b0b920e341c3837f108a1adc333827f1fc2096c3e28305022e0294430c01126bd211630b86190f361e6470385c30b760e1c1bf809f01422c545e28845060a151c6ec8dfb01d21c847a546678c2e17643cc879d1c0a1e6c70385cd07260e441c6838706fe1a5c34c8df91b6e027c050827f04b62c545e2830502ba0b2427b855d063e038c08888090f721fd406d88450cce02640e58a59003e33aa422c7990f3a381427b82c902ba1e6c7038bc50aba0c7c071811110121ee43fa80db119e1e7c700878f0b9a0e4c1c888450c5237a402b8453012e16cc03a80711be2161462e48458f3e1e6c3cc85cd0b920e441c6863b0fa6104c1e681cb1bce009467548438c2e00bc3cc879d1c0a1e7c700879b1c0e0e1c1bf816903d635040c28227063a077c136884506021ef46ec880d10721a5c6fc809f01422c545e2815d0aba045241ccfe905d63e523e9c667005e17ac3cc879d1c0a1e6c70389bb0f3e1e3c6a086350c760c742ea85d907d2104c30583b30fa61ffc35b86b9013e028458a8bc502ba0b2427b855d0e16045499a891c8fff3eac7b2800f0fd70e8c3f4c5d310e6249c46d47d38f321e74702879b1c0e172434b80b91bf1199e3cc879d1c0a1e6c703879f0b9a170c1c8838703de18d431d85d50bb21864305841707521adc6fc86970f55199633385d50cc91f163cc879f1c0217342dd839106fe18f410a84411ade190c6f847ab9dde1e641c883871eca07bc0ee8d40850f1a3414347318d1e0bf412d469b87320f4a32cc685255d16a63cf879b0c2a18ca2a4c47b0a47000c45688f50f59131617e80fc88ff045c09e80fe87ab4a4445542b7924e1f1215ad2ff03250a1e3cd87990e8214f44da420585124b8a0ddc39106fe0054008820e837320e43d588df253905360ec818a826b1e642cb85d08267181438c411f867a0adc1ba4119846e05ec0e0410d821a0c4c1878ba0821b2e6c18e8bd481df1e5427485750b6502e623282f0816f2e0408a40858b761e6466c401d86fe16ec0a9401b803a006400d8083010a057c02f8009000e053405b80b9056a0e34077810d153a2b1c0308063157e2b2c6208119159a148c27184fb0a0e2b3c56a80b5108e2b0c56882cb15821a6c26285530fd22b2208cc45f071a058c056856b0a0217442c88548821b02b402f81b9059a03bc056805f1516231c1ed810d00c202d45748af109f61faa086c0ef15160f6c16688c705b60b4c1c68381056a02b40af8aa915462adc3ca833526de06ec55784ef0d36047c18a8a9f021a13ec5588847098a2acc2a980f908fd043622f87ff07aa2ac44238ab281df0e241c082b502be0b5416c82cf05ba043409a80630232333466d8d090f2a0cd4676809d1a0213bc34d811f062a03bc658411985ba0b3c16c82d5071a0ad4284809d0232117c1ea8133050e334c6948d1d1a4a1e54277869b0a962a22099c0b519c6332c66f8ce70a9613bc34d84c482330e241c082b51a2e333c66e8d110f2a13bc34d8335023e33bc18a80ef1965043616e82cf05b20b541c48381056a307460f8c310f2a0cd404e936f185213bc34d811f062a3064077cbe3022e42c205cc0b7029a03bc056801d0032006c041808502be017c0048005000e02e40868a9d158e0184099813500c62afc5658119040a1e3c3cd879d26ce2b5405087311599081605682050142148c27d8549959e02d4561819f002d04660568ac102321e3c3cd879d26ce4dcc56a411995822b1c22f820502322b3429184e30b6e)) (q (ReplayFast.packedGroup 6 0x2b9e2478ae308261e7c3ce879b07220e1c34b8fbf0d7e1adc13e85d903de18d2571c48f07620b1c3cd879f009a18cc2ea8fbf0d2e2a845718fa295431e7c3ce85cd0b922a82571c79d0f3217342e4839d073e0f0c72b4adf81b62a7c08a4add909a243e495890e8a47148c23b47ad8f5a000a56dceb7076a3ee23d5c5c90b9a0f143cf879d0f36184c3058abd0bae1eaa56cc2eb04952ad63ce879b1569250e2f98d30858f0b1c3cf879b0c6617644a14ad58bde3432568c79d0f36027404d86be959b17342e483cd0f3e1e743cc8b5b16ba2b145994acb80463afa564c79d0f361e6474d86c71d1d250e3ce879b0d72028435b42c7858e2adc3cf879d0f3617342e48391071a250c13e8fd10d72060c00a85d703922a861e2860a9287250c3cd87990f3a3a6c3cf8e990b9a17241c983911522025c69a807300ea17bc1e28db30cca39dc30986431fb50b1e2e6839307220e341c3837f058e0294054827d26fe004404b894380ae250a163c2c7154129661c8838d070e0dfc00a937e858f12ac55b86950f3a1e642e485bb07220e341bf827d04e2027c35682c7002a004c26c8d4b055a07dc52c8abd039529662e485cd078a1e7c3ce87990f1e184c56384f3057a2b146868be714b22cca562c5ed1f7113ce3ce85c90b9a0f143cc8e5716ba34cc0128eb6858f1e7c3ce85cd0b920e441c681c1058e4b841e642c7871a0e440e0879f0f3a1e643098ac7058e395c5ae8d330be22b12163c38d07220704563879f0f3a184c3cc878f09e634345f38b33058e29662f78a5889e70e341c881c10f321e3c27985ed1ec23de475f81a9172e2b641648822958f1e7c3ce86130f323a5c5ad8d311ca617cc562c0251d7d2b067cb92d51f052afe2ea8632957b1e7c3ce85cd0b920e441c681c1078a17843054ab789720ec2548c5cd07260e441c68a9103812ad6342929a95471f043f34a71803e3afa46dc39106fe08440098214908b028402d47ff8f3e1e742f081b70c19196646d85d2809b1e743cc8e630f3e39843cd8391070e0dfc31d804d15461ffc31985d50c2e07bc9c9860d0cb2343c18085ef108a38623ffc04d0f361e7c31d8391070e2ad40f787990f3a398c3cd8e650d2e39740268aa30f3e1e6c31d86330ffe1e743cc8e631cc205ec68785ef0b9a0e4c1c880991d7e29c400f809f166d2ad6551804d0f361e7c31d87990f3a398c730894302f6343c31985ef0baa18347ee4aa3809a1e6c3cc879d1cc639942e683930722370c55086991dde16a455180991d8e29c4555c08100263c42551cfe10f320e441bf82111efe07ec6c749438f361e7c4a1863a95431e7c3ce879b0d7217643194a9f901224e43fa404d8f3a1e64731879b1cca1e7c730804d0d32370c54f8aa10bde343a026c79b0f3e18ec0f5879d0f32398c7308391071a01340e58d0f0bde3f7431985d915461ae2026c79b0f3e18ec01787991cc21e3c2e685bb07220dfc2f586330b52185c30c8aab17da0134538815f045a116c33889050f7e1f94045805f042a11046c780651cb52aae3cc879b1cca1e3c2e185bb070e0dfc0ad855d063e1d6449f87bf101e044c07183050a8e38640748e5e95471e6c3cf863b0f3a1e647318e651cc21e3c163822b0bde2a8c0268bed0aba0c7c41187590b5624f43388aa58f7a2402551c79d0f32398c3cf8e610bde08ac163878f14e2015c22d867111fe1eec48f870b09de028472e4aa18f361e7c01787990f3a398c7328e610f1e17341c983910d2e3974050809f17da2cdc0ad855d063e045427b82c910121ee43fa88fd01b62a7c687822b003e19c4538844d012e01d472d4a9f8f321e6c732879d1cc61a5c72e838d0f3e18ec05085cd07260e4408c80571523004c04b4a5989ee208a4a1c391070e07ba43fc90310fd24a61c8891d871a072246fc79f0f3a05ec30948338f8220ca456c79f0f3a1e6c35b85d70c1521ce04786678fc21eec3fb80da83ef22b433387990f3a38143cf8e010f36381c3c785c90b8618d431981f710e616942d584ef09e613dc6fc8de7162a0ea425d8695013a2f1418f8759126e1ee441c88fd14b221ee116867090e707dc3cf879b0cce18cc45687990f3a3814703878f0b92170c2dd88730d2a1a5c34c8df91b6e12ec04f80a1073a0ffc1d48b15178a379c0ae855d063e21ec3dc8809126e04443ab80e30a8637ec28e851f1f9121ee3cc879f1c02115c43d83b690e722b43cc879d1c0a1e7c700879b1c0e1e3c2e68393072221cc5e2815b0aba0c7c411875906da24dc49f87b90f7e23f44078671022a116c017809914b121ce3cf879b0cce18cc31a88ad0f321e747028e010f1e21cc385891f0f7623fc41c8a59118f08b422d867090ef0c643ac487385920b0c58a809b1b6d208e18f855d0e161d6448e82f1927224da0fbc7990f3a38140fb8ceb058e11c43cf879b0cce18cc31a88ad1c0e1e3c4118df910e60bc438586991b6e21dc41c8a59003e027c58a48398b9a0e4c1c8883890ef1e7c3ce8ebf09524b82178c78f0f361e64703879d1c0a22b423881f719d60b1c4118df90f3e199c31985cd0b9213cc1788de690e71e643cf8e0104561e6c33386330c6a22b43c785cd07260e4448f87bb11fe19c422d8a591073014404c48238d2e13bc2aa870b09324ed448e47d390f23e3c0bc41f783ee1a0c96347afa622) (q (ReplayFast.packedGroup 6 0x1eec3de8937123e234c2798e7d01de0b1c73f871b0d1e1cf49c88e231b8e0c3434c875289e71e643c785c90b760e3427984d70d821a2c373939103ee371c15e86990e0913ce3cc878f071a120c3488e7f2722153c6e383378d3221da163c7990f1e170c2dd838d09d203bc73f85410d224e446e3869905861c2a077c54f01dd0996044879f0f3a1e6c3cc878f0b9a17242e185bb07260e44163826509720ffc20983af1d063a1435b8099079619fc340868314fa17ac26b854102be116c11686711cfa39fc480854f0f7a234c07742658f3a1e642e685c9078a1eac19a82651cad0cd656d8fa284cb1eac2e485cd078a2ad416386950f3e1e643c78391071a0e1c1bf8e5309e6072c0e4816904fa1f140c28dc10d0220e4161831904ca0c0453588571c2a057c11687b9066a219c0fb8375032a0cdc6c644f38b9217341e287ab11bd11ce3df815d0ff6036a044c08909e61a5c239848f0f3e1e642e685c90b760e4c1c8838d06fe0f1404b881309de29c47638fdd1e223eac1da88b514d607240ce8197002a02140aa889094e31e7c3ce879b0d6e22b62ec8634902717341c883930112025c23985c9078a13cc247838d1026296445689438392237e7dc88b58f3e1e6445a85ed128522d63cf879915aa394a456c697091e22b47df48138b9217341e2879f0f3a029c409861311be2af2409c5c90b9a0f143cc8acd0fc62b1c5628a6b0f8634323f1c391071a376a3e1c5ef14e10226279847315c6123c3cf879d0f3217342e485c307260e441c6838706fe017c0088013078a4dfc05280a70112105c04c86190f8604645638613158a29ac68685ef1d7e007c56647c38f3e1e6c31a408987220dfc1c3838d26fe17242e683c50f3200bc029804f09de2b340e48ac7158a29ac22d808889df1e7c3ce879b0c16175431a408982be13bc34b879f0f320b243e18089011600841168e528f87057c2aa879d0f1e17242dd87df0fc21f8c3dc87bb0f7a22d449b87f711a612643ac80db01ae11c418e802109b23092279c47315c61554247879f0f3a1e642e685c91d2e204c3e18b5d09e202940538ae915ce00bc2038053009e045c6ac8a83044e2bc40098aeb078a13cc49485d50c152bc63ce87990f1e17342dd8393003a10f46568e750b0a018c2d9808b15a2234a573cae90f3a1e643c785cd0b860e4c1c88387082e048c30c80e315d62b9c04a83e71cea2a0c07b80f9195a38cc2c28063067216cc09c8aef893a2332573c7990f3a1e7c74b878f0b9a16ec1c9837f07b23a4c5738a83045a110c31e866d12021ef446985b30aea15ec7468cad01960552575c79f0f360e3400984f3023218d2573c5cd07260e445734ae98f321e743cf8e970b9a0e4c1c8844d08b62ba473a8a83080e2b9e03a809490b316cc423c7f7124223423e1c8130f3a1e642398ae30aaa211c60a831f0f862162568c7bd0fc51f0e3ce8799182a1e7c74b878f0b9a17241c8838d070e0dfc3e18cad078a4dfc72b80c509da115c7468581016e00bc5738ad08f8717241c687c295cf17342e184170f3a1e640928ae701fe0f6473a4ad18b9a170c20b83cf0f3a1e645688cad15ce39d41ec8e9301ce15ec79a81110926204429087c111912b9e3ce87990b9a0e4c1c8838d070e0dfc04c937f150600440318f0695a316ec1c9837f017e054242cc79d0f32211c60a831f10261554247879b0f1e170c2dd838706fe1d6449f87bf101e04440718fbf156a1adc34086830606151471980e91d25211e3ce879915a2026c6e7869d1f7d204e3ce879902b6057460a8b5d15a2026c751869d1b9d11ce571879d0f3217341c9839108262b9c239815f01322a0a239c79d0f322b9c24783af15c6104c2e4838d08e6167c2d584e509e23a345ae884701c64d7c3cc879d0f3e3a5c3c785cd0b920e4c1c880ad018e030404c83cb03ee32b454185eb067e204a423c79915ce1e7423984e51d1a13c45ae85ab0b3e1e7c74b848f075e2b8c20983ff0aaa1e3c2e685c90b8616ec1c98391070e048c60a831f108e151c38d8757126e1ee447e809907962a0c2f5887a908f1e743cc85c90b763a4c42384df09b21a2424548478f321e743cf8e970f1e17342e48393072202b406380c101320f2c0fb8cad150617ac19f80e7102708b433881370a2b23ec24ec945102511ce5738ae307fe0e742aa878f15d611cc24e8ae90b651276571839d07fe2b9c575848f075e104c2e18393070e168428a8123093914563ce87990f3e17342e485bb0a2a3a4c4238cad0b0a39d421d843d0c2a01ec33085dd0795211e2e4838d01ee02943e1c0bf26bd14563ce87990b9a16ec2bb857b1cea32b403c843c893b15543ce87990f1e170c2dd849d1d26150c2a384710e36125c3ab8859116d1276247879d0f321e3c2dd839306fe211c2bd8e8d195a054406080a488e715543ce87990f1e17242e185bb119a233c46887c30f721eec4098809116a24dc3fb849d092e1d5c34e84710e36373c2a08e930e42147428c84730a2a38cc0888f3b1d1a305407a84d9013632b40568b5d026e0d8406b4aeb8f3a1e642aa878f0b9216ec1c3835f063e0c4c18e8c151c6635641f880e301f203d47498cad0af62ba42d98847119a233c74687c30f72204c45a8137092e02b423884d895d31e643ce879f1d2e17342dd844d08b639d454180750879) (ReplayFast.packedGroup 6 0x1e7c6d9866500ca3c3a277c79b0f3239dc41c88ad150a1e7c1c985c90b760e341bf80e102aa2d7c65780631d5a3c3c00f866509de34d245dc9050fcb235c3f248ad872617341c8809690731e6c3cc804d0f3a17242dd839106fe18f43218db3042e29640cf801516be381c6a6883890f717342dd844290ef08b422d808a90e71e743cc85df0de120e626f883890d312e41d748678dea20e242fc67f10b7177c2ed47bb8c02176a274c55d0f7613a241cc79b0f322b2441c8e8e84c3057416484f701ae098438547bd8aba0c7c3de480f91ae203a42bc67f0bb520e60598f208fef1fdc6078bd701d62dfa3fbc7f718de039c716481990720bbc1748f9a8f831f0440c48399e960bac7974813a66219c2404c04d0f3a1e6471985ef19f51fde07480e5194d1f8e17781d48f8b06247bc47c384fa07ba3dfc38d06fe0aa42f382ac8f7b04443ddc80f0f7e24fc3ac47b9863e15743d5c15b02291c163ce87990bce0a8434586f28e03057456f46e786ea0364434869992421fda2d4c86906e913ce3cf879d0bba182a277c39106fe0a3a229c15d10e50c663fb89210fc101363cc879f0f36013474c42c78f7e22ea161c7c110bd0af60ff8f7c84cb251442d42619246077e46b87fa823f088c3384089a4ea3de2039d2891ee101363cf879d0f361e643c785cd0b920e441c6837f04ca01341e280730bd6182c30984ef0baa17742f085df157a18cc08c8169042220e404481df1d2e2a0c6e78db108ae057c11683190ce223f448087b90f7a215c435811f03ee0aac158824304c20b040618b5c83bf17742f082bc81130dfc1c882110f3a1e6472b8dc11b1a1a647bf81fb1fc101ce2e485cd009a0f1413280890f3e1e743cc839307220cd47298e571c8e0b0c7508fdd0d323704050809f17ce2b3416481df1a1a08ac3e18a6b0132025c017933700e201cc64083431b19077e02683350b9217341e287990f3a395c13282c31fba1a646e0879f0f360e441c681cb0fc6077c31a42c38b86013413285c90f3202242e683c5066a391c25d879d1cae1e7c3cd8391071a22d40e581c90586077c319863510721f8c0f58a6b1b821a645558eee83bf1e6404485c90b9a01341e28e470f3a395c132861903be1c146e041df82d21e643cf8e530f3617342e180a102f62f9c31d8d4f02b6157418f8417044e00bc0ef90a709d10b0e3ce87991cae22d43cf879b070e0dfc76386990dfe3704765817b04da179c3448d4f0c6a1bcc30b8195060236340e68e14809b1e7c3ce87990b9a17241c98391071a01341e583ad082602641618e971cae2a0c1638d3303923adc3ce8799004229645ae42c78be22b2a161c5cd0b9201341e583ad07fe16ec1c8838d058610f421d861512861e7c3cc85e504161982161c5cd0722172402683cb0f3e1e641c682c30c2a197c2f289428587099402685cd0b920f2c1d7839107260eb42098099058e1e7c3ce879b0f320e3416181cb03923ee42298e531f7a190c6c68199032a3efc34c86ff1b823f0c0bd88ad0de5114e3cf87990bda2a043cf87991f7e3adc34c80211b9a027c5ad42c78f3e1e6471e8e7314ee17b475f8fdd00421a645a2809f1b890b0e2e685c90796237a026c2650f3e1e742e685bb07220e341bf804d075a182c30984ef07fe17742f0843b0232084407782bd86fe0e4410887991f7e3ef47b8869903f6357a077c79f0f3a1e6474b8e751b62190c7de404d81121e7c3ce879b0f3217342e485c30b7603bc74280b90952013431985a90c2e186421d85411cea3a4c1e88fb0854f004c10840ef8bd60994044879f0f321e3c2e685c907260e441c682c701de0a9c0268413017202647418e7d14fa057c22d822d0ce223f447f89010f721eec3de89370fee247c43582c31b8e114c37384f305920af45a681f7018e4d7a279c7990f1e17242dd87090d82137c05680d709e62d32373c7990f1e17241c684f70e022d349af84f3813603040638bff192e07dc18f833f06e9114e3cc878f0586371c279875906ce0c7c3858bff09ee114a279c7990f1e16942ae870b17fe0b24229c09b16990b0e34c82c3066e169438542a78bd60e74132879f0f3a1e6c2e685c30b760e4c1c883e90c760ec431985a90952175430b8619087618342a084530dce1ee447e8e9f054e02649c984f30e0b1a647df44f38f3e1e643c78a5110f63732153c79b0f3e0fa431d85590f3a1e643c785c90b760e441c6802f03d60fd40e088970f7a203449e833709d213cc26c84d7054e1bca279cdc90142301a274c31f022903be0448265058e17ac1ce879f0f3a1e6c2e685c90b8616ec1c9839109e602e4254804d0c7618cc2d485590baa185c30c843b0c1a150422986e70f72233c47e80ef013207ac54840ef89d21e7c3cc878f01de15f42d9815f06e219c454040ef9cda29dc0af80ee8dcf114c2ac87990f1e224c49b83370dce0fd41f7802f07a24e4c6e244538f3e1e6422984491ce51b9e3cf87991d22372c2299393005e0fd2279c4bd0f3e1e6c3cc878f0b9a170c2dd839307223a0c1d883ff0826026453e815f08b608b433888fd12021ee43de880911a603bc73f84890a82150c30b874301c603e45ff855d063e0442163c5eb0f3e1e743cd87990f1e17241c685d70bb21834319863525ea02e441c8e8314fa057c22d822d0ce223f447f89010f72))))) (q (q (q (ReplayFast.packedGroup 6 0x3ef479c82ef0bce17ac2ea879f0f3a1e6c3cc85cd0b923f0c3b4804d1c6617b45a04b4d95fa2d160098f1496871e7c3ce85c90b7638bc36286c31bae389414f84de96833854595cb2b0c652bf656f85eb070e0dfc1828acb0f3e1e741c8838d04222bf45778b411aee35d42f781c919712d065658072967b17ac3ce87990b9a17240268e33166a17b470a8b2b87fe0f0a587cad50f3e1e6470e86411c3d2bf61c8837f04220e1c18285d50f3e1e6c7f28f8515fa2c3c40c8b370502064c413892b106e074c0ec8634961f1e7c3ce8d771aea49e42f792a495bf2cac0098ade907f20fc395886312652b7e56f85df1f712b7e1bf8b2b070e0c1456f8b0e966f175c12d4b0f87220dfc5658211070e0c1407783cf10322c3c337807316652cd62ea879f0f3618ca599c5d50f3e1e6c3cc8d7b1af21c746b98b2f87b218ca337c37f071a0aac3cc876b0b8619bc7be876915aa387a3b5c79f0f3a1e646b88d7b1aee35d46b086c50c7e3f8a337c37f071a0aac3cf878f0b8607ec0f98f93051607dc6eb8dd30ed61134337932508512c3e7c28afd161d2cae1c3837f060a2b2c3cc83911e2a3c3c10a8f0d1df217842ef82ef1dfe3c4c0fd87691af52b2e2f285e30bba3c1c5658f7096374bdc23d4acb913224a47dc8fc315960a440088f1e95970e341bf8acb161b1e7c3ce8b0d1bfa37842f78de296232b0414582911e352c3e7f692df1f352c363cf879d19ca339c2f68cda960f177444c4a6b8bca177449443d3a5fe0642077c0ef1f6108162e485bb071a0dfc00884df056223ba077c3d30bae17342dd839106fe29ac2ef85e7042210ec7838b07040a24a444c8fc716163ee47de8f7101de0b7c0eb88371256209c0c9818f050206ac12b826d1eb503be3cf879b01de18fc6ba871f1b5d2c2e1cc879b0f3236646cb871f0e3a4c22102c5e700223f1c7b88f1f1f1a0bac1024b078bce01ca581cd151a2e17b467f4b018f3a1e6445a8d3295ff0a249614afd9fca07ec7c24a6b9e0e004c5354afb8ed21922477c79d0f3223ba57cc79f0f3a36546c985ed1afd03be45a80ee94d70f4c783879d0f3217242dd8391071a0dfc108801109be0ac40398fc311df29ac47786c50d8635a2477c7990f3a29ac0fb86c71b4d223649588ee8b873f8c0fd8f8287a717742f2927707a607c42e1888d1ee92bd62f68d28911b2bd498d45c387a607c493b8ac515f24a4c04285d50f3e1e6c2e988e3119622342e192b095f317947c285e31fda49dc57c8f9b15be0b7c9494adf8bae0e341bf8ade95f30a2c15a4af791ca174a1e9c3d31f612bd67e581ad1d752b7e12d8acb80220ac21e9c79f0f32199420c927707a5202674a8d2f0be63942042c7230e4202121e9c5d50f3e1e6c94683d30b870fa431941998b8616ec2a3838706fe0c143cd8af515f23f4c79d82ef15ee3f2c0cc8adf15d506667e6839106fe08440cc85e71596202257bcfcd07220dfc2f085df04222bdc7e74af99f8e0e64577929295ef1da45754af5a4ee3f1c2f285dd25260bbc7a08f2b0ba623744958827031e06b47574af3829a18d2578c3e925612bbe1778f38837306e40ea4aeb8f3202146d587211af52ba669e863f1a7128fe6a28b9b007228fa573c39725092b8e2e685bb158a110256fcd730e3a35e256dd32103a92b56322864300992b367a182ef1fc929261cc928c944b2924536806714492b2e3b48fce9593018c0328c44958f09b40544ac58baa17342dd843d15212ad66bf8e3d0c8238da555c89114b91f56093806f00064ae43ea4a9387324c22548c79f0f320e441bf86650cbe17941074a8582b60b1406d4a838042089401b845295031e5c11585f10ce129f611c809491ef191c1e992a911ed29de2c6878c94e3164c26b4a6b9ad64acc6d14a59a4fa07421e4c46f0482025a1e3c3c70b8e0f22528c45d1525251623285610ba1250e3cb866e926f088c33646b58d6a15a43b249238f360b5c3588714923f0e5413381ee92031a2c24648ff863e1d5a46fc59b06b61e343c588ad8d0e177c9ba488389f6164422f85d090f7185433448738b662bbc09d48678c620ec2423c4eb0162035a08ac15f0072156c08a47fb82b60c6c01b81148e131a0c255848a89e70b2427b80e18b66211c06b408581c202143cd87990b9a17241c8837f00260f1472c833509e608440398db281c30e4c1c6808500221724070801310f61e7c3ce85bb07220dfc38487fb0562177c345860d10e6070426c826d0952029a3fdc7990f360e4c1c68085002217240708b5f10f61e7470388670f3a1e642e485bb09b2137c34885df0de51c263cc879b07260e3404280110b9203845af801310f617ac3ce8e9b0b760dfc1548e070e1202cc74784d909be177c972470989ee0b240ae878f01ae3c6c78c87fb0516235c491870890f73ee43cd87990f3a3a6c02685cd0b9217b41e58e588ccf057c16484f70cce023241cc40100ad1f9e3f38871110513be29d84d6851f24140ddc8d711020eea042c04d0f361e643ce8e9b010a39642f68fb90f321e6c2e683910726025c54280850f3e1e742dd837f0c2613cc22181bb032e085a0ddc79b0f3239dc0268db30c86237a042c79f0b9a17240dd887b07961774042879f0f3a17342e4839106fe0f2c147860c83771e643cd88ad150a39dc41c84ef0376237e3cd87991cee) (ReplayFast.packedGroup 6 0x22440482bd0331202610287b78bba3ee22e1c28105be096a102c17f07220dfc044805f041e17542e685bb0f6e170c22182bd15fa08122e1c5c30bd60e441bf808900be083c2f18f8303f222643b547b78bd60e441bf808900be083c3db82bd16051ede044805f158a28a43db45c38d8217ac044805f0baa170c54885e88b87022402f8ae3145205fc36085eb07220dfc044805f041e17242dd87b70b86137c44c876b1012033c0bf85eb113213bc29d8b0d0d8a26d40bf853b0bae122c2548334936b1e743cd8e550e3a393a3dbc5eb07220dfc044805f041e0e4c2e68387003a0c1444c876b1012025c3db480983f23e123dbc76b0f3a20243db85ed0be226d23dbc80909de1e743cd87b714cd2cbe2f088988f6f1edc2f7871f1a152c1e37f86cc8cdf1e7c3378b070be617bc71b4b078f3e1e7473785f11c712c0e44c88ae9603177495b4afd8f8a2bae29d83e6947335943ce87991b321b146ca4a2982fe175c2ea879b0f3214e43a0491591ea2452497c8f5125d26d66188061147108163cf879d197a36542f78d9283ef1e743cc8d990d8636520bfc17f0bce081400a81f6840b05fc2dd85c90bce135c0ce85cd0bc23ee42e483cb040923be0328067145105fe044817f0bc60af402f837f0722085c2ef8899125222be7dc876b8f3a1daa337c79f0f3a2c0a0bfc17f0112017c2e485bb07220e341bf84d7055622bc10b82bd0cdd22be0bf837f071a0aac2e485bb09ae022402f85d70baa1e6c3cc8391041e2b1454888af0e863f1c7b881f911de2ccc1758f96915f175c2ea879b0f320e1c1bf830105fe14fc3a047b78f3a22bc67b417f811205fc2f185df057a26d425e892915d63dc42ea85bb0b9a022402f84430f8a0f9c2878fb91f6a0e6c3db818f035a3ada575c089057a017c1bf8391042e16ec2e684430f3e1e746c98d95197a17bc7dc49b5811205fc2f182bd0f3a1e6437a828115f923963cd87991b32365c6b8871f1f8d22d616f9312905f0e1c1bf89b506091f1657a8fbc82ff05fc7e1476b8ed62bac66285ed197505fe2e485bb09ae022402f839106fe083c0bf82bd11de0a047de8f7125d620bc43188e526063ed215ec1f9057905fe044805f0b9216ec26b85d70bba2b143e2828112523dc40fc8193104e24ac41b88b525560b7c12781cf03b205fa45ac5d5165d08163ce820516011f1658385dd07220dfc044805f041e23bc5358b35161a22d43e24b3583f23de2597c79f0f3618d4588c5d50f3e1e6c1c8838703de101c3194af5883e3ec2102c79d040a3a2457a4a6798fa36240308a66916b1e7427786c50d9222d23e2c79d0f322c4427787c51a192c4636286c91c952c061028e4b0bde340a56fc3971f452ad63cf879915692b2e48988f09037249c40d81748ed71e7c3ce876a9583064c3d9c0030f6620b2457c5ef1c211efe2e980030f66238a0fbc8af1f85022604481f70f7e179c3cc85d70baa1e6c56f87428f7f0dfc0fb87990bae17543cd80890e861d043ce85c90b760e1c17f853d1e0e00443df84d90de922d67448d28915f3ed42618f1e840b1e7c45a41f7915e022478385d50f32175c3cd87430e822b2c7de8adf07220dfc108879f0b9a16ec1c6838705560bfc29f843b00222b040fb8ded040a3f0a565c7990bae17543cd874315962b7e17e89b51ee12b2e2ee838d06fe0aac44c89291f722c340088ac196223c64560828d1ed52026277879f0f3a202438f8cf71c5e17cc70748098f3e1e743cd8808916b349c7448e4881130224457c0131e0d13be3ce8799009a22d458085f11cad03be395932908f502265658adf011203bc2778f07115e0a0437785c300e62bf67b88fb507360ad2457c5d70baa1e743cc85c90b761bd412b801109b214ec1f388af09152bae2f785f11b1122be03c80a101fd1dae6d68cc30be6361a277c37f071a13bc15880111e0d13be1c8837f1596084456f80ef0b9216ec277801109be01cc337c8ef1f85170e2eb853b091913be2ea85cd0b9216ec7878eff1e26110c0fd88ef09de0f9a044c38706fe0c045658799071a02242f38b450b86068415680111e1e3c4c780876b0ed20bac6bd45c381de2b2c56f838706fe0c040448b450bce170c457801307220dfc10a866f1e2522be565838706fe0c040448b450b86004c3b5c5cd0b76110c78082eb161d170e0098f0e81130e1c1bf830115961e7c3cc85cd0b760e441088fbd1f8e02243df80111dfe110c78081fb05d635ec6ba863f1ae102260778acb15be0e1c1bf8301072208447de8fc70b86177c044879f0f3a1dac4578d771aea17bc4948cb8915f17543cf879b010a22bc38f8daf1b5218fc5978d96915f17543cf879d0f361e642e685c9009a36c42f68afc8ed71e643ce85c30dea03bc5658adf070e0dfc180839104223ef47e385df01121e7c3cd85c90b7607ec77f8f6b05d62cf43208e310e3a389c29d801109b102263ce879b0f323e447bc808905d635ec6bc8d770e3a35cc29d8fd51fae22ba2e1c0ef15962b7c1c3837f06020e441088fc71f7a0e342f482ab0bd6170c3378f9705d62ccc3b5466f8b9216ec3b488ef09de2baa2e1c37f071a0aac1c88acb04220e1c1808adf01de0f3c2e181fb0ed23bfc7b58b3503ee0bac146866f1e320f64595c13d02092bf65958d8c95bf2b2c077838706fe0c1456f8afd169a)) (q (ReplayFast.packedGroup 6 0x2d3e2878b2a9207240c48b4b4d83f2064a5a2d27f03a52d0e8808b418022450259ec42b114621da59bc00f000e40ba59ac25f04912cce1d9848f075d2cbe0d4931a962307e40e94b0f9e8a4aa428d92b108f22c361f4848f07612c0e0d2818096031bfc3514afd9206174a577c00926192bb6986885304912b1617a8ac495c709d48e24acd88d2025a562c2fb07292af628580a6952309e40c24a8b8e5a176a542c2df03a92a0e20883b095030d4c0aa40498102012253ec25d049529de138890894d7130c8954a67835e2956003817494a30f5c9a788e891e30b7c4784a39844616a23e6c081000a1ea43e6804894530b541ca49b585be1a3c14f825a92730a7c398493785d21f62495c00b02e9249e174891c92431bfc48fd319121e1b3248ec24b03aa244e12e81d90309242e08b805a92131a3c17e825892073d1423b48ffa69e4ac247bc69d049523d6138825891e3097412c48e98a3611ea473d2a907ad239608b80a891c719b4470caa510ed03be1cd80ee91bf0c9c48f40b782b602da46ec459150523661cc88f689e7057427944e982b613a2411c7931045235e3cc88de8f7b056c3de43db95160f6a469c15b266d23462788a84919f1e5c49b48cb8732479a423c15d108d22963c988fe866f1e5419b411f8f2e047a099c79d02651dce166877290e31e7476f43a7872e0e9a385c7950e15044e0ad81128223056c088476f8f221dba3b8c7910ee10e961cb83a487470e5c1d147538f261d4a047c15f011d022e0af808a8ce31e5c33840db82ba036a06bc15d01ad03560ae80d481b3057406c47558f261d523acc7930eb11d463c987508eaf1e4c3ab43d787320f5a336c7970cd9204643888109103235c452486391ae220240bc8d7102d000e431800290ab218c42a47f190c61fc23e8c8630fa1201646588048fdf232c3f747cf91961f3a3e4c8cb0f91228e48188a2912f240c44b484992062122460c921118122de49088b690fb248443e485d92422172449c9391125233647a890a900723d440147cd92261f32463c92b11d11f1e49587c6915f249c4844899924e239a2e9c8e30ba516ce46c85b290ef234c2d9486f91a216ca436c8cf0b6521ae46685b286eb21b41ba47b590d60dd2001c7b500051e963d2800288ef0e6c23b447b873611ea09bc159026d04e60ac8138811b057c046413b82b204ea432c457150121462c58a50905f1e6453b46b58f361ad2413c79d1db120960b38a7c9037057c43b48198f2e231a05cc50101710466169811890130b4c9c8409982ce026204bc167012d02560b380948247058c091415582c205520a8c16102a119f63cf867c8fb7186497a47198f3a1c623c6c7990f191c5e3ce87168e2b1e7438a47138f3a1c4a0a7c161029d054e0b081528f171e643c547898f321e223c3c7990f0d1d963cd87648793059c1e443f1865a0fc23ecc24d088a07523e2c3750b6632d443747b7822e040a3d8c81b10491e3e4328374857b0e6414582bc8cdf0dd4438886e89df09340eb8445a686214221fc12502090e4e1cc82bd8ba6237447188e11256232c47a88270f6221440c8824902de000a143c5d3250223c210cc4450b7210fa109c21306f60862130c7ff003a1e7c3ce8abd0c1908160938c4283ef1e743cc804d1cea17b471e4199809a1e7c3cd8e1d0e3e39c20bfc8630fb5022646587d8803b00740ce808904c207dc2f58204818f315c0318a54811300740ce819902fe022402f85d50b9a16ec22180c70f8a3dc45148aeb105e299c59b40c7811206642dd85cd00be110c1c8817f003a17541c6828715d60af406385eb03910af62eb85d50f361e6417e8742850f1e6c2ea879f0c6a175c1c3837f0112066415e8287060a096400e82050bd6031c0bd8b10850f05fc2eb85d50f361e643a18741050e28a444c42058722247400e419994d60076044805f07220dfc0cc85e10bca085400e8b2f115d00760cc85e50bc2022410281990b761734044805f0bca110c0bf85d5003a2bac59787c50cdd00761c3837f003a098418081990b761734044805f0bca110c40c8b0f1f7900760cc85bb0b9a022402f85e508861784597801d14521f143378fb8803b0664597839106fe022402f85e5042a178445781990bca1784044801d040b07fc7ed401d833205fc59785bb0b9a022402f85e50886179c2ea8393070e0dfc277866f0f8a019c56a8aeb159a3f8c00e8305168633dc2f88c5e833308140cc81f704c305fc2eb85d50f361e641c3837f0e861d0429e82fe83ef02243db82bd0b76173402f844307220dfc107817f0baa1e6c3cc838d070e0c040fb8aeb0f8a36646cb8d711f721c7c2ef8fed055628e20fbc38706fe0c0404487b7057a16ec2e6805f08860e44107879f0f3a1e6440c8d711aea35dc6bd8fb9136a18fc3628b00833308140bf808900be175c2ea879b0f3217342dd88090886066457580c70a7a1d02063c5bb0b9a022402f844307220dfc10782bd0f8a3ee42ef80c71f9e2c2c7f640c78b761734044805f08861e746ca878f071a0dfc3608a3903ee0ac44728d91015a093c0638d5d04c22bb20ccc80906fe175c1c3819914520c1412d8a67850226d604482bd1ee2064c413892b106e3f1c57782bd03ad06660448809057a05fc2eb85d50f361e643e281990e861d04143889985be143c5498f748333) (q (ReplayFast.packedGroup 6 0x372c1ac865e9b97177433986629b9315842b3848a9b8f016c02b8239012d37162df81211b87129469cc0a9014a0b549af4c398ce618da00ec01d1a7128a600e8a2895cb007461c452f803a14ba562c01d1589251600e89449107007444148df803a237a2e8c01d15c90e5600e85d0861300741ca4307860e0ddc1844d959b2a32925eac0e717a9370658181d0850f0a1c324490d874e1e9c4864dbf90aa092a6dec691091921062c38347108136ee1a38770952f2dd40578a96951b2da40588a8c9b6f2fac64280e51c2d30ee29e80fe986f2d8c61d80e9186d36d60318061154136c640781109b5b06b40c74dab85de075a6d4c2890491368e98581d49b33334c52a4d959c5603946064d93a5e201b26c7c51f254d1f9e3f383ba9b1b146c23c4d89801e0e8a6aad2d11aa74b041244d3fa59e05e2077c76901dd2c6e2618b1a9a1b02244104c1d8a760f925f6cc1d00dd2c2e6328c4f01662a9a57cc71d18dd2bd620083e295e712ac244491f83fe2a82476c69119c5236e17592c28f3f0a3448f479b8d821dba2e6c8af0cb116ee00783a6809b06ac0c7401d8f3601342e685bb11b6007403d843c84c309841254799a60223b200ec01d0f3e1e646c24ae98502097412b4adf834a342256ac6150bb52a865f6869a8fb71904336479b8fb6186402681f10f3e1e6c31a81d9154120fe41f81d691b7236c0264ab58402063a495c7e90749239e0fd818e919f0bc443647ff91ce20f215ac1fb05691e7628c847a8e9f0e6428c8b1a8e0b1b2c48a92d08b934d7c0534391801e05d21c6c2eb0fb10e1e2498335874e1e9c1cb85d284c34bb423c41998446233c47d8905120e4e7c33788d50e9e1dc2042d319118e17da026cd89009a3ef2039c7b30321013602683350b9a36242dd843b07220e1c13080730ffe24aa039cd89009a1e7c00e879d0c160ecc30681a50e0a098419a80850b9a16ec21d807303320e32042c79f0f362b547b88eb71dce00140c7882d10521f2495492910056074c0eb81d9007618d49588617010a3f1a1c6c07316163f1a130c79d0f3e0074026860d0c1609843cf879b0b9a17241c8838d078a070420981eb0c750986382879f009a17346c485bb066a10ec3cd8261082618cc30b80131e0e3f1c57a81ff16151c1619a8fb0831707ec0c5404d9b1201347de4641954a252a026c3350b9a36242dd843b0b9201341e58ab488e71f841bfc69901b507de239837483330cd493b8ae8809b0ecc2e68d890b760cd421d801d0f3e1e747dc804d15f207dc03986411cde066430b86f90bb63efc34386ff1f8506661c3837f1f8e1da40cc8fc30e0a0c02026c33524ee1e7c3cd8ad515be17b40268daf15d23f1c38f929295d31e7c3cd861715e52b7e56a879f0f3a1e646d6863f1b6124ae0f7879f0f323b9c7ad81dd12562ba469f492b95aa1e7c3cc8d530c8235523b5c619080e0f8a19ac92b0ed617242e687db078636247de8335156b1e7c3cc8ab515aa361c31f8d8c95432b7c0c5492b8fb60074550492983ba2bdc7c7892a8ed716ec2e68d8908861f6c3b5801312511dae2e485cd078616ec6c4844300260cd46868f711b1e1dac7dc4d8f9d863f6c0d68f7c9a1b17242e683c30f3e1e6465d8d0d1a0e19047de476b83f61daa6c4c01d0f3e1e6430a86609b0b185432f4d838c320f8a6bfc65d0f1935f616887169af7057c43b886f15a21a64046836d01b535e60918329014d35de34792aa9aeb0d5c0a94d718d1a14f42454d6f834a05f26b5c2e925bd35862db83ca9abf0bc41424d5d898611da6adc48f0a1e122a6acd30f03a905360fc814c9a9f01940464d4d851606426a5c2910321352653e81849a8b14f464b4b0383b22c0a6a1d2c11a830a341264d3d8122072269cc327045e0e52350c74d0d4134ce7758ee9072934a679f8f3d0729349621593251285082630d820926c5345e98781d28d4b124c35246a18dfe1a82687c1d303b206040d2818e829b05340d28399263505361cc814d0301342612e818298fb0a2c0c881a518f9340648a882a98fb31f40c14cfd83b2075205ec4c301791c1e383877099f722249584a8583b22a1267bc2d3039109d60df8275030533ce083804a904b11a44124cef961e33b641e8853124d1cce39986bc97db2fb44474ceb8012408a673c0132215338e2548488998b33141d34cdda5821eb266cc7490e860d544174cd78a960e9a66ac2d10e29334e5c08820888b0754159c44504950abe1598379055d334617492d2999f143c5784ccd81d601ba665c1ad03213316247848a998712942454cbd89520eba65cc2db0e2932de3468cb58c3632ce2ee85da99631a3499f452f8a4e14bc2e84cad894e122264bc68d0919320604880549453045c3db80ff014a02a417a82fb02c228a263fc3990f7d31f612e824898e71064524ca490d3531c63e7804a98bb0bf43db4c57a69e11e2625c61b0df1310e16f87b69883003c0039042987303fc0b1811d0ba130c638a861294a3146c5284c25802a450260ec0891079306638a860c982b0a3459a4c0f802a453a05ec29101792fb698581d297c70b243e247478e9a1d9c3a2c7470bb21d125ebd10f174b00448a74a55835229525d0c1ff03a52e4e0ff818a9703001c9864b5f80e202fc0aa4b5d83f22d6e148819296af4e0c05e4b55902e0dd25a9c50f07ad) (ReplayFast.packedGroup 6 0x19cc30286031f7e3b2400f802514c53efe0b08163172203946164fb99f623ee27dec01f058a023c084866e9f73172c1c5871702ce296c0b28b210ce6181467a8fb5803e3b267668ec90ed23b027d8c5cf071e19fc386867d1c5318549a44dd58b7a0df43c587890dae185442b4c4f994e313c7144d95994e05840b18d9499470cec3b74c4f82c2058c6514bb7994e05840b18dd5189e039c5db4fab8c2e1d243a585bd06fa2a2c2f385e50f192a2e30b8a8a9f4f179c2ed4fa38c2a19cc2ee86609f3718546594f01886e3c027cbc38f06fa083c2f282149f2b08b433648e3845a116c4714be389ee2f8a76fc25b0bb6123414f8ede9f271da43674f918c32101c1f248f58d0a23d235ac2590d6a122a7c6c6830915329e0b0816302023cda48fc41f123d2be657c87210e3e329a57ccaf918cd36c66d8837486ff0dfc4374f8582c605840b28a8709d613dc5ba86d916f53e0e00c87be9eff1ff406d4dbb8b0e36ea098c13108b608b43e2837502161f940ef881b024e035a098c22d02612a7e11684f705920c7c7bf8131826204ac54f4f7f863e157422d822d09ee0b243e2812909e53df60b08c6702c60d1c19f87f70db637527bcc1df09ea3daa7b8c5cb02c20b141608c2d189a1acc4384f3f8b960e2c0b0894f12821dbc36087150d2a1abc7b846d98b9616f41c5837d0db21c5c79f87148edb1b6c3fb41f7858a07da3aac16102c6039436d87f702ce28ac22d83110b960e2c0ab89230e2e33547a98ca50e8a17ac34a8feb0eaa24f449f8aa511aa1db427046db8b9616f41c5837d0db61c5c79f8cd49eeb0e3c1be82109ee31d546524f6b8042036a055c6b10d5e02aa0fbc01f045207da480c68b04b61bb44804f658d662fea7b0c16102c603ac074872116f93d6e0b38161144208b46344c0d82c2058c63580e717a52f560b0816317a9302e0b381611442116c2278c690ca2318a547c16102c6059454780e7154d0b9e0b3815702c605945e78c0d1816285454c8c0905c60b9c3c982c9045a116c33789070cd9328e60580e519453d4e072855d19492ace0b0816302ca2acc0728a9896ab02bc15d8b5502753d460b081630e461c7c6ca4c6d82c2058c38e8bd597aa31b27a5c68b04b53d1e0fd8d6a85e70bcc12c417583ba05d27a1c1ff0c8d03de07b8f418aca048a79fc7891bbe1e32066c0cd0b2a054279ec2d70d661c6279dc239013112ce28284ba895b12b425983949e730ffc1f24f35a50e05e2799c32f1e5f08bc0f74f2b8d0e3c9e30b874a97db2fb40eb4ec39d8614744004f2187ca11741f34f1f87f2307278dc6170d021d6c3a4464d8c9a118433e4e0583d63b2c20986371c0a18e278cc399083e4c5a78ac84f1156092c23c825d1e27123c0544f118b361e2272cc561075e119472c4f0f95d614ec716c5d9091937b61a481851c5a060a64bc45d0d1a37243468c971bda122a786c49f075d3c1e25084cf090d3c0630e83e6853b0be414e825a9dff37642c583e49df30e6c97c4ef3836e183a077c4c301dd0a9e0b38161071e0df4153807c9de3130c9774eef89ae0342775c16302c20e141be8e109dd30b7c07e4ee79f6614ec79b4ee382ce058c02a480782ce058c02b4111822204dc24e8806953f035c34c85a886bf0d7c1b08a9f0f5504e62c3834702713b7e2e585bd0bce137a76cc68504ad3b5666e824c9da70ed475a4e93876a1bfc1d28e930bed3b2e0f581849d8f09b40c14ec38a3a11ea270c22d08b6250a18cc2c909ee036418c808c89bb13842db84dc9d7f01841a1813a9d770b34118819503913ade2cd81549d5f0e5c1cc921c9c4b1a44712825b1d5b4d641a6815309a63ab2712c69106a638940a98ead8b1e1232751c51d08f13a8620083ac9d3f07a40f183089d3707840f383089d2f0d542c986ed0f193a5619586b49d271e9c4754e918eb61d0a746c62f03013a2613e818290cf178430746bf90ce1afa742c5e7235939fe30e843707c539d624780a49ce7118c2c584429cdf045c07e4e6d880e07ac02c4e65a1f6480420f91fa9cc70d6c2cd81529cc3123c0534e5f836e0b5c0c14e5d8b1a1cec3c44e5b86aa1e2272cc589072a13ec27c83ae9caf220c2c883af09f20e5272ac3b107ca0eb4280858b0abe117c1ca4e398b1238e2729c51908f1393e0c282d303010e8e1da83a29c9711ac33e4e478de61bec27e87189aff165c6bf49158a322452721c4d1091938f629c8c969c7313ec4a24e33883e0f5a48ac3d7269e11ea479c91511e538c66be86d50bb538be2b084169c5b0b3470f4e2586a603342ca81549c47107c1eb935700dd387e11b8323061138760db85e10c2138660db81809c2b058c0b29346914f229c1d34e13a63e12ea453c8a708f1384618080fc9c1f058c0b280a49c17059c0b08165167628040318ab09c131a442444e05865618ac35a83b09bfb18d431b832b0adb15b43b2423588c2195411a867c9bf7175431c863508ce19f26f6c4f91bd316441ca46f18bc61dd43784de787324ab2039c28900e5378e66a86d50dbe4dd26f0c4fd0e2d377e30d85dd0df1377626a8689091121c616d88708227157417893350eae0bbc0894227844e19b26edc59306aa1bb43c44dd987fe360a6ebc24101311e660d685f70f32064254fca9f01ad374e29c83e49ba31a1c9a44dcf88260eb26e6c6730bba)))) (q (q (ReplayFast.packedGroup 6 0x39451583111566172c0ab81630b9e1ed4337828506ea2a944a093351ef231e408481f7022604b43e28f530ab6155c6db8c910c560ea460483cd0bd6204a096cca7016e03940b08c2d18f2059c51583110b9e0e3c2ce812d0cda3024303867d026236543ab8af90ca2194c5648c888263059c0b08ca7016e039451581630c5a1fec61b412d80be058465380b701ca16f42e7863d0842110c644411382ae02dc1888285021219bc4a087b5154a2b440b38161194e039451585bd02c60df418b808b0b3a00dc01c8c371b6e18c43178d9518121d5c7ca871b15f218f43c5410982ce058465380b701ca28ac188816308aa116c6db8c090c5618bc6ca8c37006e044a05bcca70716059c0b0815702c6173c1c7837d02ca319c5908a5b021202dc1af8441189e1e5427b812d1e363f1c3fb83470b0e04c471384530bd619f431e86150d56386c11a864d1ae6215c2ed822100c21a143da8b5510922edc101818705551aae0ab8ca702c2319c0b38a5b02ca2c842208c4f0f2a13dc1af810902c604b478d8fc70fee0d1c0988e270b0e02dc2278063062e08946a3862d1b2a157446a893f0eb10c5e3da87c515a2042c045412d82ca2c842208c4f09ee1e541af810902ce296c0b08c67194e055c0b183850b8a0c5c7138a9f045a116c0988e2b068e04b40948343067e1d943fb83191ae62edc30b872d003e008467a8e0d0f763aea18bc16118ce329c2de81630b9e0e3c1be8317068e0d0c3fb8d730ca619f43c588ad0f190fce3439374862f05945908441189e13dc3ca835f016e04240b38a5b02ae058c2e7838f08a617ac33e83170cde0fcc4a08d47006e3bb402e862b1b2a16b62ae8758862f05945908441189e13dc3ca80b70212059c52d816118ce329c0ab8163044a08846a38d73062e18bc3298d951c2e1fdc2ae875908aa161c46744538f2a208c3858e2b124a18b433782251a8d11061af80b70212059c52d81651642329c2e5838b02ae3df42208ea50e3217ac4098e27026633d400f8ec48883329c7be835f016e04240b38a5b02ca2c840b08c6702ae058c78d8fc70fee1e442208e27045a04c433785a509e2250471087590d5e38aa220c16102c6329c78d8fc71f721fda1afc0b70212059c52d8165164205846338ca702ae058c1b782bb05920b045db8c4f1b721b6c3fb858706be1ac43598d951c421574278875909d224fc01b803911aa351c6db845b0c5e389a1afc16516420b2462782bb176e0b1467a836d0b960e2c1c285c50266378c71387650d56365205bc1651642172c1c285c50d2a0d7c7158765016e0aec1648bb71bc6313a05bc16714b602dc6a38225021205945908ca702ae11042d685a509ee1fec627880f1efa0dd2220c3850b8a1a541af8e2b0eca185c0b38a5b016e351c01b822502ca2c8465385cb02c2058c2e788dd1c1a11042d3855b0aae114c6db8e21003e0ea467a83cd09761a343dd444182ce296c0b28b21016e351c46e8e0d006e089434a810902c2319c65385cb02ae1fec380880b101e007c34c8cf501ae21c40948c4f0f2a0dd21afc16714b602dc6a38037044a0594590816118ce329c2ae8441189e13dc16488d302520d7a220c69502ce296c05b8d47044a1aac7138793021205945908ca70b960e2c0ab87191efa04cc3018cf51c1a0b147bc8374816f1a54084816714b60594590816118ce329c2e5838b062e36543c9855d07e60db4114822d19ea389c099862f189e385c27b845500721eac05b880b02561a6406b43f3862e36542ae816714b6058463385bd0b9e1aac713862f1c2e115401c880d15a2225c04583f300be018403183cf1ae6386c32a8440901b059c52d83171b2a1aac713862f1c2e042440681148d5715743c9810902ce296c0b28b2102c2319c65385cb0716055c0b18a9f08b6313c38c8f7d0bd620644828907154a1f943378fbd057633d45db88710db638343fb84f50b0e21da18bc10902ce296c31686311c4e385c01c855b062e20343d5431782ce296c22d822d0b7a173c5688897154a206c1f9866d00be107c1e7863d0882386a084cca702ce296c0b28b2107160e142e2838f06ce0da418d8109062e0c7c6a38db91c5618b43138e271ec6007c01086ab19ea383434a817b10121d940e5868f0f753d8e0b38a5b08b6059459085cb011e114c3f284f109ee24147108c4f0ce217ac79e46ab9a8e189c6dc816714b6059459089c707160e3c00f8021003233d4706930d02f620840e581730f761aac7b14fcb8eb211544674813845a116c4094fc982c6059c50a8bcf194e08941168b9f0c5a30227e3c5bd06fa1e2c3c48fc38cfe38a27dac62b18d9238622d88e11031375622a803910da224c1f940ab994e3b2478d869502c2058c0b28dd50fee02ac0b0816316d60d1c2bd816714162a3c2e5838b17aa31b42a78751126a24f49cf8aa50ede1dc4360863d0e2e17ac40c8bd10c0a3ed45c34ec99e361a5465385cb0716059c0b0816302ca03a40758a05150e37543fb87230af20cec6508b7d06261d4c49a893d273e2a943b787710d8218f438b85eb10322de43028fb516c132860b281630155098e0b08163194e3c6c6ea87f716ee0ce4559869502ae0b8c7a882ed0d622ed41608285263a098a604c16102c630240728ca094c705840b18ca70b7a0df43c487f70b960e2c38b8ab302ce) (q (ReplayFast.packedGroup 6 0x5840b185790aea1fdc36c8b74822705840b18c0d01d62dea06bc0830b960e2c0558714816f020c2e5838b02c602dc5e980ab026502de0418ca70b960e2c0b0816301d62dec76481328107329c2e5838b02ce058c05b8bcf142a035c114822d172230240418c4f026618147d88716810702dc06b8ca702c62f3c0b38a15045a30240418fc91b2a08945cf862f17d6156422a862304522e441108baf06da0dcc0b08b7702ca2a641c5815706fa13dc08980d9015a02bc058812b177e300446a81950ee624fc1588337176a094437785da822702dc06b8fc91b2a058c0b38a15044a2e7c6538bcf045a30243178beb0ab211541b4837302c22ddc0ab87f50d320bc443787570b0a04b45f94087824e04bc42c80d88107058c0b38a1504522e441108baf044a2e7c0b28a990716173c1c78021010e020c5ef86070396072433e81eb04163b3a06bc16102c602dc5bb81651532059c50a8bcf194e080c188805f024e01840318baf17e60d7c1428367061a2ed40898c4f09ee035c0b180b704060c4402f816116ee059c50a8061175e018c5f9835f179e0a141868bb50226313c653830f173e18b460487f704c604bc0fb83390fe61fe49cf8aa505c619c42f78fbe850b05840b18ca7016e080c188805f16ee059c50a8061175e018c5f9835f0fee1e44131812f024e2f3c19c81651532172c1c58157062e0dd462782850f1e16a49cf86990ede036436084f10e2a1abc5fd437589ee0b24373435f871e0df432e8214862f058c05b8167142a059418b8a9885c7058c1c7837d0ede1dc4362863d177e065410b426382c6059c05b8a1502c22ddc1888ca7024e080c5e7833902ca2a644bb8157070a171438d82e30eca3f1c3fb879104c6313c27b82c90b521a6418ccf8301b10c4610181f702c602dc5e78ca702c22ddc19c81651532059c50a897702ae0e142e283110e360b8c3b28fc70fee1e441318c4f05921ed45688f8301190c460b28163016e2a640b38a1506220c5e4bb8019261a058c05b89770ba50c4610181f702c602dc5e7816116ee0ce40b38a150b960e2c0ab808d0fca0c4418b8c4f0e2a0a144918f1b176a3a9c1868374862f058c0b380b7142a07dc04687e504062f3c0b08b770672059454c85cb0b7a0e2c0ab837d0f2a0b2418c8375015a02bc058830f061a2efc6008b9f176a0ab415884db0c4e094476f431182c6059c05b8a1503ee02343ee939f0fca2f3c0b08b770672059454c8ca70d820c446278319015e02c40958bbf18021dbc37687f68623080c0b180b7179e05845bb833902ae0a141888375061e0c345cf8bb50c4e044c36882e68623058c65381610f223a9c3fb86170e5a0b9e36b85da850b05940b180b715320aec1608bbf176a1b6c089420383ee058c05b8bcf194e05845bb833902ce28546ca82030b3a15642aa8db717f60a1417387f70e8a0c441af808d0fba0c5c9cf879a86bf05940b18a9902ce28544bb802100322f7c3f583a91f590c5e1428163016e2f3c6ca83130f2605845bb833902ca2a642e5838b02ae1f7c3f282f106ea1d4c16486950e2a313a188c16102c602dc5bb8167142a0e3c1be805f00c22ebc10a80b702c605845bb8167142a018c5f98061175e329c17387f7050a07dc5e7863d0caa36ec3ed8c0885cf058c0b080b716ee059c50a85bd06fa0c445f982e700c22ebc32e8d7f1eea1e2c3438faa85cf02dc0b18d95040615545fd8161194e15646db859d179e0c4c3c981f716ee0ce40b28a9902ce28540ab82e68623058c05b8d95040615545fd8161194e15646db859d179e0c4c3c981f716ee0ce40b28a9902ce28540ab806305cf2d545df86db189e0b243da8ad1011a008405c8bde850b058c05b8bcf05de329a101c163016e2f3c6ca83130f2607dc0b08b770672059454c8167142a329c0ab82030e3e1fdc0968bf300c616145aa8be3177e1b6c627412d8e3616f41be816102c6329c6ca80b7179e1c7c3fb87890f16178c31e85cb071604b432b885705ce1c643688cb28407058c05b8bcf06261e4c0fb816116ee0ce40b28a99194e172c1c581570eae24d449f8941273e19bc15d82c905822efc6278bb50db61fdc2c3876f11aa1b042788f650e2907de0b180b7179e05845bb833902ca2a640b38a15194e172c0ab838f0b5e169c22a845b089e36dc6048bf30c5e18843158d95021a04b43ab89410cde0b1415d82c917222efc62786050c9a38c2096cca70b7a05840b1837d0e361c7c084c7f70ca21e2a05bcca7016e04b40fb82e5021107de0b38161194e02dc0728a2b02c61e5c3c98c09194a18ac3168c8500ba00e474e412d82ce058465380b701ca28ac2de816306fa0894110822d186e311460486230c5a04b4329878b0f1a04c63438748825b059c0b08ca7016e0394515822d1812058c1128c370c5e32143168f531b2a0c4457c88a5127e203c08a410982c2329c05b80e506222acc0ab8163070a1714084859f0b4a13ac27884f709ea32646488c4f18f21b647b887f70cde3cfc38d8f510d5e1d92084c161194e02dc0728ab302c6042415d82c9058231646278c4d0db61fdc0898d951ea61d147a888a5127e24d49cf812d0afe32643708a630eaa3022096c16702c2329c05b80e51456055c46a845b0ede30243608a628227172c1c285c512461ac479587648213059c0b08ca7016e) (ReplayFast.packedGroup 6 0x2a3c16484f70f2a16f40b0815706fa06ec0848b8701aa16cc43b88d515461ff444b893f01b62e6c112812f179218ac0948bd5021a1c6c38e87c50fee0d0c3c586531745036e0dd816702c6282c54782c909ee0e2c1c7862d17aa0cdc5d9817b01b600840e58607178d04be0b381631416172c2e782250076023c1fa8021073a2f1c30383cc825306ec0b1862f0c5604343ab8bd481ab020c65380b701ce058c0848b8702ce282c0558a8f05921e540b08455089e11645e48bcb178e18bc3038b9b01aa08943fb8347025e044a084cca70106039c0dd816702c6282c2bd80ab151e0b2427b87950b7a05840ab837d032a11542278bc9179618ac5ea81290e361c74084412981ce058c0b38a0b02ae2a3c2bd81bb032a11545e4862b17aa18bc086801f0452044c3ab812912761a6406c41bb82c6153c2a68bd50c562f220cac01f045204ce04385b315460232089c16702c6282c0ab85a708aa2f24317862b021a2f5433789410ead02de0558ca701062a3c16484f702ce05840b18a2116d6154405b8c21003e044c099845508b63184634812d8c5e30dc18d80370e01044e0b080b71842059c51080ab0106329c2de837d0226115422d8c0b18c231a43c6878b0c4218ac0984113951e05840b38a21003e058c5b58551059213dc3ca85bd02ae0e142e2837d1efe250448385b30a2e15dc4528c6317aa1d9439680d718d2035432893750bbe1e3206bc5ef103102de0b081671442329c0b185cf071e02dc7ad8225044230dc61f862f18c2115409981130ca619f205bc08302c2058c5b5855102ce28840558ca7151e0b2427b879502ae02dc3fb857901ae317c096812f0266115422d844f18c231a4631862f0c5608d461b8bd5187e0c6c3ab83451abd04ce653808302c2058c3fb812f0af22dac2a880ab151e13dc3ca85cb0b7a0e2c0ab83850b8a0df40b288d5127e22945ea87650c2e3cac3a5868f0d1a13cc05682ad09b62c2a097c3850b8a1c6c3b28c6c825b05840b38a2102ae17ac303812c81af008422c837e816f020c0b0816316d615440b38a210156329c54782c909ee1e540ab80b701ae17ac089812d91c231a2089c5bd06fa19cc2fd878d07e61e2a06bc16102ce28842e581570b9e0e3c0898c690cfa302c2d987fd1ed6035a089c5bd0716055c1c7837d11c618f43c6878b0c2e1a1c7d381c8816f05846538083151e02ac2de837d0b4215dc2ba8c6318ca02dc06a8c6902261e343c586e30dd24dd2089c16102ce288416485cb0b9e18f47ca89051ef2035e1e58c5e81ab173c1c786510cf902de0b0857518ca16842de837d0bd602dc3388c690ce617ec3c6878b0dc64dd205bc1610a2e058c5b5855102ce288454782c9070a171448288fd1ef20bc462f88a50c022f5454587648157020c65385cb0716059c0b0815702c6059405580e70aa203a45108aa718d6035406b88710e3204cc62f85eb016e31a427a8797103224147bc88d5057615e43b68bb681af03540418ca70156039c0b080e918d615440b185cf071e1a5478d8fc719421fdc5ea857918da0c7c3ac8935273e035c1b18f5b0ee2181431e867c81af1a540558ca7010603a4073816118d632845ea831f0aa21d6449e8aa5126a4e7c0b18f1b1f8e1fdc636857901aa059c51085cb0716035c1b0876f0d821c5c2f58605016e19c463440d78d2a02ac653808301d2039c0b08c6b19422f5418f85510eb2250449f81631e363f1c3fb879101aa055c33780d706822eda06bc79102c2059455381671442172c1c58157071e0df47bc866f18be0d143048c3f0e2e065433f8e29042103560418ca70156039c0b080e918d6059455381671442058c610801f01aa3c6c7e38ca10fee31b476640d5994e020c05580e902ca05840738aa702ce288400f822918d6172c1c581630e2a1c642ef80b701aa023c01b8039186e318431886290bb62f5436886d50da61a1c57c8b0b01a23c8a06ac16102ce28841c585cb0e3202dc2f58165154e007c11482c50fc21f9434c89050ce231a4301812d18bd02de22d845918d2180c62f40ab8106329c2e5838b02ce058c08980ab0e3202dc06b8a8f14160354097845b08b22f443018bc6825f059c0b18a0b170e007c114812f011903560b3816314162e1c00f82c502c22dac1c585cb0e3217ac02f812700c62f2c0dd8bd1103224140ef80d4837716f42e78673088504be0b3816314162e1c00f8229058a0e2c2e587190bd61f843f28699120a19c45e88603178e04b627a80da81af0e2c2e5808301561c642f580d70d82329c0b3816102c605940758a05150e04b45b082c50452007c0978b790c0619cc5b68ec109ea11640dd8831036207dc101c473011907de0c3816102c60e3c1be805f0402085c5b241bb82c6059c0b08a0508b2059454384f5037504be0b0816502c6329c04180eb150e059c502801f103223ec482939f025e3e143fb8723194504be0ef82c501b502de653808302260e2c2e580ab0e3217ac05b8871025e059c0b0815702c62a3c505897316d62f445e3857b0f2e08b422d881909ea008448287e510c6235404783bd0a9a152c00687a2825f0e2c2e5808301561c642f58ca702ce05840ab816302ca03ac5028971150e2de45b68797045a116c40c84f50042241455287e510c6023c1de800d000621e409688770a9a335a096c083194e))) (q (ReplayFast.packedGroup 6 0x371a32ec055159a016a194c27f0652029232bc2d509fe4d7a329c7e90219189e19483270c4e0e0c1948327012e0152328c2a1034516ee3e985ba82431054090805a8c4f016c234805487f70d2418443cd87f60f32311c6ff0f3d18861f38f211bd118163ba87408c03163c0a745fb82ca058c05145b38466025a2d7c4cd072916a60bb8d53103d168607e85468af710f42c585911b7915e60f681e5061115d628d92b08ab70a8412b455183f62d6a2a7c2ef24f115362af856707c9152e28d83d68a2f133c25084888a23034c05344f7818a029a279c42f07f60f8a274c5390442325c1f344dba59e212c9654473a6a211da22ac50f1b79114e12f8da88883003c210c3970f7d101628c8ef887ef143c77c43f58a1e3e421e6c40507290ef62a2801886ff0fa418b437589260d821b6cef9062e0da628783e907c90d9e4cd808486c70024749436187362bf21afc3970fd50cee3cb88e08673057c409433782be238a18cc15910810c5e0078334862739541f14311863e13a2084c5dd0211088e3418cac81d308b4074408f8446023a019c323006505d60058174861f0ffc77f4049800a0122186c61b1ba10b963c987bc85c7116c7ca41c78c323ce20e2c1c707120712158c3c11e190a7630c8f1e850b1a2414e42638c2a372a11ac6151b99088630f8dd2842f1a1c9a0420b8d0e1bc2104c5e5041107de34892aa839705949a541bb8aba2292041c34f010503361a980cc832b140c79e415786b63c42099c35b1d6d04c62838870825f11bc6eb412d869e3972094c69104b5044e3488258821b00241da83a4821319cc30640e988b6022c45d8f9481b71a2c151825681af1a1435d40d58ac61d9205bc22f041d02ae0f58180811f190c4a140878baa0fdc1d6845f07c5020e39d858d0f1500ce39f8300803316f40b0816306fa329c041801901d203ac01987f70156021c2ce85a10aee2dc40478b7d06261d5c49e8aa5016e1e2c3c68617026102de0b1816702c2281431e86511f2a2de2047c16102c6329c01987f70106006407580e90156021c2bb8b710aea2dd405b8a8b011d02de2de837d0cb61ba43c6408f870a171404740ab870a171438d8f61011f3f1c3b24087994e0064172816102c6329c0558083003203a40b280eb150e0b2427b8167140a1e542e581570b9e02dc06a8c37061e021c2a7854d0a962df45b78b730c56023c5bc4087928205840ab81630b661d5c0438b7c81ab058c0b38161140a055c06a85b308aa116c5b7862f16f103560b0816301ad02de0558ca701060064074816102ca058c0758a870592059c502879502ae035461b80b701af153c2a68b7d0c622dba05bcca702c60584041801901d6055c055879501d2059c5028165150e0b2406a8c3700661fdc27b85bd07160e3c1be80b716fa021c43b8aa50c4e18b45bc822d11c6238406b87c50c7a17ac5b0830d0f161e345b3872d02f6176c2f381c281ab0c3c112866e816f02ac6538083003203a40b0816502c603ac54382c909ee059c502879502ae0c4c3ab866f127e08b411288d516f230dc22a862f16dd00ce0558ca701060064074816102ca058c0758a87059213dc0b38a050f2a055c3918579067600cc5be854f06261d5c49f894111aa19bc22a845b044a2dbc5bc862f186d00ce00c833b010602ac65380e902c205940b180eb150e0b240b38a050f2a172c0ab85cf006615342a58b6f16e618ac3188b79186e0c3c047c8130bd617b49bb8b6c8067329c041801901d203ac043833b0af21c8c3b380ab02c205940b18a87059213dc4b88167140a1e541c58157070a0df443585b3273e1ff43b786c10d8a1b0c5b48b75011e3e0c06c80ad0065023e0b0816502c62a1c4b88167140a172c2de84db015a0c62043c16302ce0584502845508b62dbc3158b7880670ab43488f270d690066041816102c6329c0198f1b0032039c7e387f70af2059c510855101562a3c27b879502ae021c6ea851f1f89021e0418ca70032039c0b0816300663c6c7e387f70af2059c510855101562a3c16484f70f2a3184043812d02c2059c510815718d2116c1bf408782c2260c0b38f83144100660418ca702c6059c5058a8f010e00644b987be810f05840b18ca700663c6c7e387f701062dac2bd816714161a540558a8f059213dc3ca8157010e023c5e880b706d208945cd862f0c5a2f247e58bd4816f058c0ab8a8f02ce282c0b08b6b0af6023c5e88347026611540898fb51791023e116845b0265021e65380331e36020c28985110e123f62019c0ab194e020c54782c909ee1e540b3815702c602dc2bd80e7141603545e8822d08b600cc5cd80870266153c2a68bd50c622f22043c1630106329c05b80e702ce282c4b98f83151d00ce0b381630106329c05b80e714162a3c1c285c5010e153c2a6854b0a222f545e48bcd0eca1894019801f01b62e1a019cca7010602dc073816302ce282c06a8bd108b608b44b980ab151e0b2427b8109024e03643fc8ad1011e00cc3df40db82c62f244b981671416008400c80db178e1fac3dd83a90d1a3e92084c16702c6282c22d822d0ccd036e0b381631416172c2e7802126ee2f1a043c16702c6020c65380b701ce282c06a8bd108b608b44b9857b01562a3c16484f70f2a055c2d98aa31f06021c04640d582ce058c0418ca7016e039c505857b0156) (q (ReplayFast.packedGroup 6 0x1f9c046437186e2460c5bd923486e30dc4924851f23090dc628d8519231d0d962d8837106ca168c31f89430c821dc2650c2330cc90cb619681ee809f013c6504c9988de32626b7c24f19f2028408143fb85960fea159c2e905661ba26a9c39b26192bf630a86771bf91f263e487a7005a2bf41d24d4787360014385456b8146029c2b581229a1f1a1412c4d098abe16341ca4cfb94d646e267cc691091531b62a68c6c81b709b406d4cf59bba135415180db013e034266bc887195b223457d4ca781fa32961a9825a99471a4412b45718ae2048a161c2c3129d32862b7812280ef166403b814e9933090404a426f8d0a09bc12b8ded04b1325e3418c61091132460db818299131a0435e86b70a0e0b5c38b4c8580ae118c03a8dc698fb19cc2b4c6370c660cbc2b4876498f3175c2ea83e5091612342b38c6d89f21882302c61b0c09318663083ae957b2af435d4c6b87d64ac2634c11700ad319e235863298cb0c041a680fe98c738e41fe888307cd31861d88e390915317e140818c978f108400482890dda02b41cb8187178e005c21b901911b61d4c82d4bc78842002414486ed18ae316454781fb25c6406482d82df178d3166004905498af1084627c00d00123fe21b4c49306d1313603c81048da710dc3694c45822e197261fc399000515261cd85488677057c19d43378f2e0cda19cc79706710c663c8831889d3187c2744c379cb20ec2188c793062130b6344855a811f1134047430f8c320c3a279c61d09e506663c9819898430b7c0824c0d8f4a302e93d8b4c98130b5413f4c0180de143c5fdc2df087d2fce0fc88768a2302ec288824897d7045c0514bc78a7e1eda57ec0d31cc11fd60c28afd03011bb621080090dda2f1c82746ed88420034007800917d640a400990091ff2049c1748bf320b61fd482c84c3051a1bb23fac61f0bce1be43fa905697e70ba4093851d01e620146764beb884200245f590308feb124c1fa87f497d70e5c1748afe97c70c8c17f47418eb61d02419c3b310652c2e1448b0a8a2309742884bdf8bc22f4a5eac1b71a112f4e30f86f894ab4a5c52a4bc78a362f1a1b4c8b110f20da23fbc2ed0a3a1fda5e8c75b27492f3e1458b4c979b19cc3054bcba60231f25e4c37b05fd204e30f88128ea7187c3a94bc79df20e8495346ed8dda350256ec6bd0d6e097437e824915ba1b325dfc5df23592ede94892c112392ed635386349767296412e824b109a213c93d92911b82063a52cc183030a06940ec8a59031d2ebe21b82629747187442bc5e310ad2e7e30c885e97370e5c00680028e1b19fc38686b6912f4b04497824b112e1ca25c8c67f1f4d2e1e1468ef09707185431c4b7b8a3a48fa5bbc75b0c651c963b487248ff7130c3fd4b6f83d64c7a5b6c1271d852dae11e809696cf164c3c347fb85221fea5b0c5d70eb63c6c3a18dfb16af0dec4174b558ed220fa590c6730c1d1b6e36d872a92e30e5c4b84b0b9d9602ac57ec25d034a4b6257cc35b0f192bbe174885895bf1ecc97548e38eb6238c78d47e185d21f82566c75b0d791f8614587e09593124c08647fb8a323e4c3fd847a95830e5c00487be9567150c00c4aa7872e2bba54fc12701e52a660ff81d68bef09742fb86ba951f0a243ef4a8b834a02aa531c2eb1da91f7e17587de94b714641758a9294571d3431c487185d621c21dec5191f510c0e1be85c5070a0c0c1de4a219afa1aea50ac2ef26251e2e2c9878a94170a2414691e892ef14741768973824e20043d6447396b6130c2394551a63249ec2a84971801a4c324a0d29103b21ba2495c51d20c51f0699c813b0f82253a493c61f2359047608e8dc6914b3a8c45588a5116124960d292a2924707ec687490789261faa481c68f267d23fe28f92b091bb4bfc46e48e38e8223861a7878c91bb0a246aa8adf0321235616b8de0914f4a2c57b88a5a522215449348978e9a097435e487785122b0243ac41f0fa920c60d5883090e34c3c989486f85122bb242cc2891da9212e004835f876a0d7a424c12705d207fc5f64415881a10523eac1ff0fa92106960824690670fa46c448318f662ad2411c53f1f211d663ac824c8da31b441d3481fa5fe2d3240dc41f1bcd204e29f83e48e174c34385480d83fe345a405c2eb0499200640180f28ffb130c1468903160d1fee7a289168ff30ba493c47f7824e1fd23cfc6ff09861e7a3fac80108f10da61b483a68fd7130c1b0436986d211e23f4c28925d51f860fc92e28fbf07ec97147dd851a3e4a3edc34d02a11f4e2db81548f8b0bac0eb47bd8a3623fc3ddc4931b191ed6006835e8f63002c3d5c1dd25291e6e3ba874a8f1f06ac0ba478983561ec402647738ffa25020d8c1b11066241a371c45325ba1b8a035d2f100d51db66b781908eb303cc40288528eaf214c1254755839205f23a9c53f07cd1cb614481a90e3f1ebc0bb471d80120d7a385c83d16211c069a2806e8bef1bf42fb46f185d24af2377d18105d247e2371c1ab0dc51bb65ab884c817b33e405e46e985d20752373c1a51a991b8e14481908dc3123c77c46db90aa24ca36cc51d1df11b560fd8d168da70f9c1f1850f07d2229a368ccfb10e913661848b830b96136220ac41507291ad628d8c572561194e1cb86528d6306ac0d4900a8d5f045c05246ab801e0e5c495466d8976383a333c5c10ace) (ReplayFast.packedGroup 6 0x20e46e38ae7078a0f641ee8f0315564c9c2ef873c819f0e3c1be8015041e15ec2e585bd02ce05840b185cf02ca3bbc477883900ae2b9c1ec80cf1eda3c0c75983c51c1607e45558021149923be1c78303070a23bc70a81ee91df05942e585bd02c23bbc1c7837d002a083c2bd816702c6289477e8edb11de0f640678eb10102284c521804314dd23be00a816702c2033c7588d3b010223bc5394a2582ca172c2de81611ba63bba2d0c16702c2058c2d08a25190634dc01b8ba6990701840328c829ba70e3c1be8015041e033c6e98f049a77059c0b18bad149a00dc69d4dd382ce058c0fc8bad149a34ec01b8ee48af70c0c2de816102c617142bd8543098a15022bdcfaf00220c0c01880150b9e0e3c1be857b041e3c147b7850f02ce058c6b292b107d216846e5c05d1dc93596443888f24f64c2c5a6931319bb0a0416f812898633dbc153c2a72625302e007817686070c0c7c44ae79dc62b9c4034b71907200c47714651870a0df429c80191c220bfa181c0151ede0c0c0088f050ca2302c42646519ede2dc4181c30302c20594140828b0ca203425b8cc3104912d96018805c96c7058c0b284a901492bee1ff83ac941f001c5074ab3a596001c66e4a418a1e03fa181c16302ca029418187b51eae3ecc25c8f9f0bf6003c1cd825d002a3dbc75a8a0f83524a62181cfb304860e2c0b0816306fa059450780a50bf6123c12e801500223dbc7828eb5148212f4068828105560924426885324f63d1497584791f76143c18680ff060529062de816702c2058c2e284771162215412582df003203f428785430a9220e40028ee48e7f1cfc37c4a0f8b9617143364a059dd60c0e2de83028ca313547e0462983f24c6a2d0c16702c216843148651008628740338a3c8ca3059c0b081631412019c502462982c2058c01d806300722d8a2d0c0c700722dc2063c16702c629040218a0e8063031c3148031061a38542d040318062031c2f38629071e0df4559821516ca06dc3288afb26ea16825b2c38f06fa16f42e7843b156608540ec85cb07962d94555873d075a0fa47d7891f1f752d965598f0495f71a243438e269567004c01840c78062004c06349378a8203fa3ccc41f03fe2bea063ce1b018d1cf66ea8f9e8553179456a40c7806200541be85a103b20e3c15481f1042a3e5c30d8b650b9616f426f837d07160ab40b381611f123c147e08faf1e3a3ecc14684c3018e1e62154c5bd0b9e10f41be838b055a18a40188b530552179449b873d15652d4e0db85e103450aa62de85cf087a0df41c582ad1f123c147e08f1d1f760aa414681ff1ac924de2e585cf07963c145558dd5197a3e7a3ccc7d903a60b7c41e801925522d4a374c6ff0f3113661f48ada85533ebc70b8fba854f49f45a640318062004415381d9126e3c5c70d8f690b42186c1548f2915660ba4374868d1076176c96085e31a823e02154cf171ed20e2c1be82a902c2058c1c2838f1c22136410b8f81051a372a49bc6291e3a374c70a8f3703b23e2414489369ba73c7431481d902c2058c70a8f890512372e77487d896cb1a342ed40319f5e16f42e7843d06fa02dc6f4862900623c12525c38506fa378201fc16102c603fa018c1d902ce05840b18a4b1ede2c440fc883d255200c450f8a09007e4ac428780e701fe3cda01fc1d907d2201c772803f0e1500c6588883d255207e40b0816300c62d940188e21256100c6287870b0062374c7724a4b83b2292c7158dcb154138ae5b88e2187d2201c7104b7182c2058c5d4806116e1292e0b38a4b1b9707e47b742a78c5207ac2de85cf08760a9c0ec8faf1f76372c1c7837d0422059c0b18e171c563bf476781fb175200e45254e2b871e0df4108816702c607fc5d48a4b1c4300e47724c3d8b7a0e142e2837d1c412d7693d8b5c948b359452280631879389e2de83850b8a0df4180854100312ace2de83850b8a0df4559473d8b7a05840b185c501fe150439e93749c2305840b1838506fa30ec7084e21860a151c00c4e1b9c2a18a22d0c5bd02c2058c1c285c506fa0c042d080189c2f107c78247ff8ffe074a3c4c1f90f1118a6314838f070a201c0f746298c520e3c1c281ef08263e7a559c2ff156537a61cc8fae986309742fd46058d0e18124ffc1af035a3d323dac27d0bf51c7601289fe8c530fa457386290e3a1ed47544aab82ce058455546299baa2b9c1ce8385071e18a43178e0f03de37a42e5838b0b9e385c2ef83c51861385e2e5838b0bb6183438a86891bad383e1c783851c1b07bc7448de982f617ea6f1c1f9031d378670a82fe9baf172c0b185c502ca17ec052827d0975374e70a8dd29bab3b4c7db4aab91222aac523806714452aae0b3816115552b9e57384071f5d1cf62de816102c617142a185410e7a03f26e9c5cb0b7a05841c285cf06fa006457282fe95cf07641f48ae703aa0b7c00c8dd18a1e4a9a6e6d2bf0d35372e7dd891f1e0937060fc8f7a9b73037c25880a49b6f12bc25a83949b531a2c12b4d9585b6362611b81c89aff0d3c1824267836a099c0c140d78972035a652c691069a32926bec50501a135ce0c18e1f03092dee2c68dbc8ca3179c328419b9b7a33e427c859109bd05f60cd817c892f22dc24b49438f1a20bc2c98dbc8fcf13fc28284888ab71a2c2ad4641847a02622d8cfc30cf90cae19587648b47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36f2517c1dd02f128ae07f8325060128962c785951b79287e20f8cd707ad20fe3b482ef03f620fa50ec2ef107d2826838902d04be40f23cdc6870c361e6a502c45d13ff0efc1d649718d1a4dd22b5c38105a615aa477c8ef09112516190830884df06b41b14019803209ba477c01918c1237e00c8db6916b0064636462180321882441c019192d201e00c8c788f6b006468443fb80320fea3d9c01918c51eae00c8d72882b006420a44e9803213a21e6c019079915e600c8578895b006425647a380323a6a39ec0191d3d19b600c8c368ca300646f645fb8032387a2e8c0191cad0c4e00c8312803b006400e452f803214ba2e7c0191589172e00c89448b8b006444145bd8032237a2d7c0190ba104d600c8134872b00641ca430980320c222d4c4930da1168600c868907ce3c8424684330b5d15ee11d8e4a8a930a8c7a5454580a23cea210c18103060eb41d7862f0c1e184c2ef85030d660b5c38a43dd83c608fc0c0438f8c2e3a121c2ca41256100de001888f006e0f5a1beca971779058e3468484803300645b18fb30736058c3df416787fe186431941638032058c0b38b711dca001475a4161904205d200cc37d0032101c7cf8161001a002475441619f3e0e5c00c83e902c10df600c8f9f0b8a173c5738416831f1a4425582710d7905960d281f9254a2c4200ccf9f0842003400480191d52059c0b18b6480331084006816702c60df400c86510842003400788071bae3b5a0b0c16302ca39d43d1403f8a3e25ca01cc4c30a9100de03393148063049c4c140199f3e006401c838f070a0f747d78c3d006200341cb83eb1ab200fc0c78036807f059c0b084190b5200fc03e850f03e24c14635403782ce058c5368d51006e2fa21eec38500620e3c00c85bd0b9e017c1ee81f1087a16821c2c019071e0f740f88545071e00341cb801900720e142bd930d107a07542d4ce1503ba3bea2bdc5a90b410e162bd85cb03f23dbc01c8019072e0e3c006861d0b520e142e282a90c721a143b245cb8a8a3c122d4c1d91ab115ee2a285bd0b9e110a2a2c38f0032059c0b083dd03e201f421b80131ede07ec7dd43dd801a0e5c98a438f95ce3b921bec00f00ae0df21c5c1ff26290df670a8ed6856734fc442401980720b7c00c811304ba05840b180fd100e3854159837d072e003c1c587ab1da10e2e17787b11de90df679882ef1f590ace7b382ef1e49010e3b48992803300642de816102c6171407e854480730e141be830102c2058c07e8f890072010c4038eed1dc23bd476882eb071e214c9658ced1dad010e61e8f890b8a0e1401c8765007a3cc430c85fb0c7209740ec82b2807b0e5c4b885d2807328141c2837d060205840b180fd070a0df4180803d00860e2c01c8ed115ce3cc201cc16702c600e402b8ee08073059c0b1803900ae3bd201cc16702c600e40ec8dca871f2a9c7544039872e00e400c850f02ca1f8c3ec883d100a03cc05780b5261a2c6458f83a108fa2c72021cf8715ce3b7201ec38506fa0c0401e8f871f323cb41cb800d261a20f43f187b503ba3d3a01ecf37071630f400c850f071e3eb41ee803d0e521864515403d926224cc402930b01e20754021803d137e4c321eec02f1c1d0e3e61e802f070a0e3c30c8e0d07160064287816702c618e43a683dd0af6077451f457ba63e3d9a1eec72912e224c21c5c2e905d63d220c7c4191b99039620f8a48807300e478e40cf84be16a2063c1ab02e501263d9818e807300e407280311dc63b9201cc0110716033c00c82df0af60e6401c8eab1df600140ee8d5880730e3c1c5801506fa083c2bd80e50062033c00c82df1eae059c0b0816303ba075441e87cf00923ac40fc8a3d186a2e6401c8db4809307742de816702c2173c04083dd00922874033843d018d15ee1c580e50062059c1c7837d1e123d7400a820f1ee607e41ee8eb88717033c0b0816301fe033c52580188607177448140e5860638542e585cf00220c0c067801906fa0e140b0816301fe0c14347861f07ce16f42218f9b07960e2c00a838f0392083c0e3873d1d6a15ec07289ff1eed15ee0b0816318462e24682857b01ce3bda2bdc16702c232ec611806114610f7e6638d1900ce30ca072c1a9035a3d7a067c0110af60c0c00a838506fa033c23886910a7614e4182825b05023b9c7828fc505de30c2067c0151ede05940b080cf097a034414080150af6039433683df1e0919b60b3816310722b9c7cf43df82ca058425e80d105020e6c5a68ee51d6a20b4002930c81cb0e3c1be820f02ce058c7858ebd03f22d34414929107be075c072883915ce3e921efc16102c622d407e43dd8102077451e40e58716059c0b08163070a0e3c1be8f0b1a6634a40fc80811412039450f40cf802a3dbc75a8303002a15ec0b285cb0b7a058406782811dde0e3c1be820f11de3c1434581670b9e3b940fc808107ba289452343dd82ce0e3c1be820f02ca27e4345838b07660f7c012866d039228ba067c303002a15ec06782a31e0a1a2c2e585cf07ba28961e5861910b50f761c7837d041e29341ef83ad07ba0f642f18a2503fe3702512c16702c229121eed32707ba0eb2336c5df144a0eb21efc68b14861cf41ef866c949b059c0b08a531ac60184628466d8b96171442f866c94872aac39e85df1b0628961ee85da91df172c0b381630b9e) (ReplayFast.packedGroup 6 0x49f45d04e7591ce49f49834e619bbe32221d2c4650a0e0f12016c009056e4b3c94f802d01a60e922bdc75b075a2f442bd86329cbb1d6c31a4e598e46192272bc6891c512c563e5929f00960e9c0838f1295772c5405a8aba873f154c1cf47f3917e1fca260c6c90981025620380949cab116443644238896108a557cbbb17f21b245ff445182b20574557439f88a20e7c1f74e4b8eee1dec38b83890cf929be0d78a6e9c8f0d0c28a41c3847e070a6a7c21f003e353a721d027234e06b48c947078f221c1a664c57d0afe346a16ec50b05ba1c5a5cecb9d06820cf4664471d9c861c7452f4e438046007c5934aab9c862aac8194e43835206ac83744c1868213021a3c3470edd38e627d84fd179938c620784090729375630f8af51d424bcc22f8dd4959b1a045664d959aee09b43288b228e3f06ac38f4b6382521bdc37a85e301052c061cd86588e831a0430b87408f1717745b146bb84fa4c7c7448d950d751bce37b86f3069e1e2a2e6c5cd160138ae136865104ad2a5e3418735152d389e15087309c430de41c08269060123de5df83ca8c0b1d3470192c10c361a1c3ba86050e86143c16f88f708f1386e21883e29a1f1a444774c4f8d1a23ba61ac59518692d4e64283e295c709c476c47fd84da33c23f5c2570fd609623f8c2711a1e095c3f5c2df05020a9a152c7f112310a5e3c182a51c8d0676138855a81db003c00480ed205105f6313827e81db0024076817d0926067414b90370de21fac82c429782fa0024627819d002a1bb480c8117052e4bf47e84297801205f4627819d15c6414c07684930ffa41643769019022e09cc14b81810366004c32e42978bce07840bd87a3052e0d5c0d14ae39922386497e826d03c21e8c81b8ae31c351bc6136855a833b0054004901082fb313c00486f1033a40dc136817c833b313c7658c4f16a61a34055819d26e92d4e12e8b529c3f16242a34b538012416c00082eb25892b8e139811706ae2d4c381c34906a603f21abcba706ae03f2378c00920a103b6627800901da1c0c98f827d15c6387c00a90130de2006481d46f1801202b4378901b022e3f42378c1d900021bc270fc70304fa313c5718009003200547e88117206e404470dc6ed2031385613c830881db002400a801301da384480640ed81da385438184ab0d061aea0bec26703ee328c1a487a302f9385613e87038012415a076c015189e002461b8e1504ba09b413e9041202e386c0528107022e407c09382e901da1c0c427824a9c37065470bc1eb1c31385661b80a70956415a708c27d09561a0c35d8c37014d383e30a876b080e07ac7368437079218da706c1bd0301382e2e391c08ae3163c6ba406b810201ac3d24325864a03e42b84a4382ba290a1fdc32107f537b643588bf098d37a62c5845d072937863c3858d0b26121a6ebc5070e291fb61cd87a48a231fb496085109bab187c25683a90a660f926e9c3770706083a6e6c6890916122429284cd07291ece254932f0bb20f943d983ae9b9716542cc8f0e8f670ea424584870bb21eca413c2d10dbe209a6e4c6850d7621a4053825705ba030c9b048278bfa209a6e0c23103820de410740858dfe0212128c1dd03a5093e127825119b10a5e14b82a50f4536de1458cca9b6b23044a44d83875a0ebc22e88de9af7029c16583298652029a3d7c1ab05161ebc6054d79876a35ba6b9c0ff186a040a6b7c28b0dd1358e28786d0998b143c6624d5987060e2413f4d51a4de097c8df4d3fa362097c9224d3b876a414269bc09300ad34ce2e686a29a5312a46b84d25895635c268bcd790149195e32b80a4990b045c6424d099b7a22d467c45a18c3a0f943448dc90b4128f651e8e2519e930c61ad8c30953b15fc54e432b81aa0cac19880a89a0b11b404b47c181922a0214ac2b903120a52070c15d0aae03820d8c865004617c40d845158b0e019c32287c0811f023c03383430a2933862268d2488571134321808f264a10aa45dc33f0b0a04ea27ac021057613d406c421586ee0e0c10a423384660252304c4a3076117ee3198f330c6d13861a485fa86e7138445d860886df35ec1b783730405335e16d830895e71a0c57945ad863e16b2467c15b0aba233c0dd4ca1847e181c7254c978c06209a641c241194131e61e083ae98db0bac9144c638e220e520a9c58f02a531860ac844f00c630f62c28872986f0b74285935e986b0d340aa4c318b36054260fc56708ca0e52567c4690a892b0e28582dd0e292a76364876e9483290454e8acf016a2b0a54ec0af01623382520cc2b153a02cc60f4a398afa10aa35ec797147104462c080b50221182622d8a408263182409887170cfe1af25f4c6891c851c6638c81c5039208dc98f4ba786420d2c1844b998d1638a25b8c519254d2d969608e03125e092c23c869d0e512d8e3398d84874b05dc1d2825d1cc116be6ec81c70b5e2bea24fc49f07292c8622f83ca963f16bc1f243138c3a10041894b1d893e14241d74883894e220a58cc009001a3fca573c5dd16412b1639581d70ece07c443d4139929a205c09c45158a2a04ea555d1eb035e466254bc47d0d7929be0d5903094db0ed48f74a5383ba002c68b4a4d83f207ec0744a4b907a20140784a4585be1d22521c4eb10d92906116808c91df12a44774a3f8a7a1cc46b78908947b33d426a854901f6)) (q (ReplayFast.packedGroup 6 0x346c6988b9709ca1e4c1a3c44d119d0c666918c29197e391c68842e7959a1a043ad86b7025a0c9c16b86170c661c3c0cc80fb06121de456686810eb61adc16b86170e8604b4193830905f60fc4052419987f2100c1ca85330eee1d0207dc12d06f61a043ad86b70e1e185c3198acd01f6103c20483950eee1d0c3a085370ced03ee340875b0d6e185c07d82e70e850446272860281f71a0430b85db01f604440968237045e0794340875b0d6e1c3c36086170c661a5438d86d70dbe1b743a083c30c9e14ac07c8de901c6105c22381991cf63934747858709da0c620ccc15905ca2e3c5ee8bf1177a2fe46018bad180e0ae42768585067e190c0cc40fb822204b40f286810eb61adc38786170c661c6c13d86d70dba1d041e1864f0a5603ec07c8de9082e326c6438b75193e31dc64e8c8f088e1e5c2c1813789da233a088c6810eb61adc30b8633097a193c173812d0d021d6c35b8d7101c608e411b822f04361c3c30b86c10c661a5438d87410a2a14ac29b80f9072a37a42e5844702221b7c2ed41118e0e139408887b9026e0d1c1a08a9d128e252c17888a306d6311c6458a2d00ca191451c47b989ca05642c080b50c0637946748def1ada37fc52b8e070c8a01842f88ce082231394088834702b216043018def1ada391c7034347868e2da2088c111026e0d0454e857f09ca1ebe4a488c109910dae2aa8750826f32bc1728b7e822313940ac8581067e180c09b8451093a155c088836b10d51c1e38385810f5e02d419f8137102a205c42e894d153a348c14a8da08f5f2eec1728df68e0f2dcc1728c948c071e4c2aa86028c9f04b40f2837b0d021d6c35b861717c63824993864f0dae1d0233dc37b0ced19e62df85c7082d0f0e1e1846518cd19de1388be28c9f15842a185b9082d180e43682f10ea116c60af84e71ca916ae2da856111c50cf605a808e85270ae40c4833d052516961ac801c83630ae40c481b08a93185c3ad86810476173c18487490e861df43bf87790a5615242e386790e2d1526631867c8a2b185c3ad86810e861d042b0858f01f6150a285c5610b120e521e1c5070785126e1388acc87b71d0478d877f128904b630b875b0c6a1a0435b812d0bf24dd2096cacd04e204b21bec3db13fa27dc03389f883870df454680b501662a1a096cbd103861d042b0812d0c2e1d6c31a8467072a1a0435b8acd05ae1c5c29b830d0e860c845e4445197ee305c5be8bb117860d0428a422587362c6a096c6810eb61adc5e881c30e82185c3a1812d08e2185c31a84670a1616dc2b082250a86101c68b427b8c2e1be20e1cbd10c2e1d6c31a84670d021adc56682d704f615840e1427b97a2185c3ad863508ce0b5c3408f1b06420d3c184867b0cee09ec17388e2825b185c340812d0bb509ee2db8e4a844b14dc07c83950a1602920e1c58d072a1c4438781c30efa19dc13d830883872d5c33e412d8c2e1d6c31a86810d6e17e40e187490e861b5c09641c38d021d6c35b86170c6a17e45e88467159a0c8413881c30a160b7436b85b10e820dec2b083950a6e0bfa0e1c1c3097a1a042448acd04fa09c4190875b0d6e185c31a85f917a2119c16b825d0e3608941bd834f05f60d3433e85b10c9a1d0473085e50e2e158443485b70a86101c7a08349097a0344228913f225e457c8b291370f5e450a112cacd04e20c84340875b0d6e185c31a85f905ae0c2433b849b044a1d0224dceb105fd1146271850708a202d40598aad15522a1c18e8ab888a32a341a3858101622aec5828b0916261e4422588ce868f314c6288c5b063b15f42258793119d089636b87170b6e238a0e1c6170eb618d434086b7159a0b5c13d81c309c608943a08f1b069e0c2433d82e70e2d08960e185a50b3e138c566827b17a2185c3ad863508ce1a0435b82d70d2a1c6c2b083950b1a163c2c482251cf6323c73e87510bb624d42fc939f0e2e1b041a3422588ce138c2b083950a6616242c785371bd216ac2d286950e3613b4278831d0ea224ec49e893f116e2b44407849b073a105c01787b908a2026c0278ae115622cec5008063044a022a228cbdd0c060f0a18ec2d71c9a23dc64b41c3959a09c413d8549159a09f4138827b17a2185c3ad863508ce1a0435b82d70d2a1c6c5b18561072a1c4428584fd0e1e12242ed812d0e863ac42a18bc9080e18f42f286770c9e3d040e1830906660d3418e84510b0f155c2aa8c0488a322cc24c431d9b36114473d8c8f1cfa34745a38d57043e0c742c382c50e0d22ce45982c7273e24fc3a88c9d1b763a3a5e4cbc90cf93ac607c80a4825b185c3ad8635025a192c5b04b63959a09ec30b875b0c6a1a0435b82d70e823c6c1a783090cee0b9c3c6454997a2185c3ad863508ce1a0435b8acd05ae16dc2a487410efe392c33d83088a9316dc5e886170eb618d423386810d6e2b3416b85370b1a1d0c2ed85f90e2e2f242d842a39c8641240d5902e832b14c41ca40838546152426a808319461a446de8e0916c61bec2ef81949d57162426f85bf0a8d195e32b8488935309c425580a68db71b6c6a049638c3e14e41f042339352258c2348232962f0ffc58b8afa999b107c6668e329d530ffc6ec830f1d3d32b654c81ff195a20da753c1ff0f893a963f182ef14953a7e1d883ad08be237a74ecacf0c823a6e23683ac9d27045c02a4ab5956a) (q (ReplayFast.packedGroup 6 0x17f43198711023e044409b80e10bd6062443480528313295c52781890c864772029c22b02be241443188fb113a113402980e99b3e36946c584e500460eea029c44d0c86019421480e9079e014a0ccc7490b1a1d0a0afc44d0ce104de30b86810bfe176a08fc6811f360662088c45d1bd204d43a040e18d021d6c35b801f0e221c342f586170c662b34096832705ae1a5438d81110bb63e6c2f085fd01f6066409b87430e820364161850b0b12111c23484df015a047c060834d0612086c0af81df1a4234d46858ce9172a2b5c3c884ed057634642c180e083bf0dac2d68b8c82bf24ec49e8699154a19c46838ad3146e13d467241378bd61c6c46b85a50b2629c41ca84df1ae2111c23480ad07e2047e09b859d023e23f417887511a321614619411f823e161451988191a29047e617811f183504de09b8b8b19fe28cc68a8d111a321574276833a826f057c09b8d2f198e023c619415f985232fc0478d1e826f057c1b58603126a13b424e8c2319763afc5184111803e1a043ad86b70c2e04442fe85da82231a043ad86b7003e1c4438686170c6604b456682d715ce066408883f90ea60e5429983db0cf63c6a088c6810eb62b3430b86b705ae007c386886715ce03ec2f58633025a1a5438d815d051e111c23481370b4a057c0888d131856340c68e8d2b0b0a0aaa088c1110afa1604613411183be044468c8d2f198e0f7c21541df99be30a465f8d11067a347a0afc15902be286a09bc28f088e077c00f8ae702ba1a043ad8acd0c2e1adc16b870d10ce03ec2f58633025a1a5438d874301b20b0c5ce82c519920c64101879305ba1b245c28cdb026e337a16ec3c31a450b166898d2d1a0634746958d2706ca160c155c4ed0c050a3e00f8ae702ba21a40ef875b0c2e18cc38681990d022b3435b82d710ce03ec38885eb025a1a5438d83950ae6163429b874307e203645ce8319082e00bc2bc805105f201f41478d13185633046938e6505ce023a147c20306222e5c3648b84840734d43648ce883bf007c573875b0c2e18cc38681990d022b3435b82d7025a1d0478d88e3069e16e42bc82b88333185c34085aa82bb007c3ad86170c661a0446b84890a2903ee1278cd906920aaa06cc34b0039014e0178416803f1d6c30b8633159a04b419386810d6e0b5c34a871b01f61c5c16e88d51912171c2db84e3033216941fd849b10d2014c2038e3d0ea60fc42a2801f27260b8c31e878d06f61f0a00fc3f1003e080c0ae802501b2077c162828f0afa112c301831d14fd0a3e5fa828f1ce10c760ae857d0c0630446d7855700ca0dba162cc031d160a3e46887730375077e53c8bfd1d0239e473384590f260a3a06cc025058a17c44329065203a40f482489050dda077c06c420388a211641018a9516922d2c5a38b390f2e0a3e2be88ce840711640af820316b22d4418e8b3e8407008c22c85f1051e219200fc3f1003e11445938b3116522cb4592815f066d007e0ae83f10992007c61880111cc5007e00f8e4114be38fc71a8e451b0231d43cb855d0405007e2ab801f14ca39247288e371b0e31ec3c98203868602c4630401f8f2e007c5238a5d144611341a1806714c205742be80b110e5007e11582c5003e224422d8202899328345f08bd917ba2f945ed833788b60c762be811085c7161c1718a311a16340c6838cff0aba0cda171c31d099211643c985ad119e24f455282e31a4e15f468a431d946a28cc18e8a3a8b0f2e2c5c48a07171a2e3c5ca857d0896057c30144c99a4234ac68c8d2f0aae0cde2be833688a328044fa89fd13f60c7450143fb8eb603ec6448acd0d021adc16e82d70e2e185c31983fb0e920f64029c12d10d219e402980a487f70664340875b0d6e2b3416b80fb0e2e16dc1a7878d0cb62b521a3cbb90d922f9a173c28d15b90b0e07c83f083331d6c30b86810e861d0435b8acd05ae03ec38b85c70b7e322446a8633025a06641bd81e50cee14fc15cc869082d06663ad86170d021d0c3a085b70b7e2b3435b82d70b9e0664203822d8912150a0cccacd025a0c9c3e140fb8eb6185c3198acd025a0c9c34086b70e1e066407d822d052b10543e1422d959a1a043ad86b705ae04b430b8b910c661c3c0cc80fb10860c9c18487790e860bec1f887410ac237a41a68ba707f60ccc36086950e3615cc2c482e706320ae409d821f045a02b461b422d89ca11440ad8557045a0a546578db31d32019c3cb844d18790a563d7876e845b37bc73b8d970ede0b0c14a421f89ca0dac49a939f117e1dbc10f822d016a1322116c79316fe32ac1a38c8c843f1e4c6f88bc5068e380209dc32705ae0c241998695186e02b410f836b126a4e7c24e876f1cd6327c6d380670275087e6d28c9d1d1e391c73441b1845a06c2045c36b062224f45f88bad14262dd45ee8ad100ce087c22c808a85730c9c16b830906661a543278587191e39ec73c8df317f205643c985ad04560ae418f8d5e8c9f193c15c86d70ede2ffc6d08e871d060c7c14a885d02b61af236bc94712920bc442e8295175606ec6cf464f9bf231546b38e471bd5161e19382d706120ccc34a827d03de00bc028858717760c446fb4587816a0ae45138b73192a324c11688d28633161c68e8cdf185202d418c458787861dbc4a3894d05e2205c1b58d2b19d230cc1ef8d19016a22ea1e1cd2d1a6a) (ReplayFast.packedGroup 6 0x295222dc4071215093e12e86a1049d116627f850a88a311a428542d385a62e9a226c051104910d62be84e71bd910ae167935e8853185461c442389b60cda024c1f90091105e02a805703b213621fdc41f03fe2a4a1efc07d00221f6c07a805687b71bfc38243c39e420f94201839487771534280837d886a0e521b9c2ef19590dbe0d688e686d7100473f4365800e002c7fb435986b2486428f920886b3146c28e9210868f0a2c1a343578a36206a1a4ccd305fd0d1e96b8b348683027c1399361075d04461a0811121e10d060fc81ff23a50cf632b80a8867714941ca433784be0bfa199c5010f690cae2c8843c863b056c2ab886a843f09b43fe8ec71b52087c0c2431987d6212a17fc1af000e05da17cc56306550bc61bd835685cf12c455e42e587361e7a171c169155501ae002806a85bb0b6c38c42c794da40da01fc399007d0b160568cfa8587185463e42bb873625da0c4c18903090ae62be8422855712e46e4429585ee329a149c5e11de50a3e2ee8e3884cb14ec3d9422d801e2c62115c27d0ca108a62ee8bcc81af09c406b421f859a138210dc5611bd108462808c1e8407166c57c4201801e16ea0efc61716c1070e1cc88748377373c20981eb01563b2c650939b031106c62368b6a831306041d883ad1d2a18ec31c86151941057e18487a31c1905761cd852282770ba452581d682730ba498a412d827236ea08fc5910b26197a088c1fb220903a6258801e81c31d6c35c40b5886e1d4a047c383042102366ac8fd081174594145913e804b0e6c6a985d2803f1a043ad86170d6e04b400f823b004a176c2fc864c804b04b400f8acd064e1a043ad86b705ae08ec184808f069e1d0430b808d0a9202d4012808a816b2b3409683270d021d6c35b82d7003e08ec184808f069e1d042fc873e811f185c3ad86810e861de43be808f0bf2176a047c67d0b8e1c5a046c35906961d0a012c87b0bc61c5c46a85bf0b6e0092045c12d003e2b3419386810eb61adc16b823b0612152430b85db0bf219f42e085b90b8e1c5c3bc86dd0e820096193827d091207bc3b58542803f1a043ad8acd0c2e1adc00f870d1f3618cc388802503321d243a1882f06f604b4193829480a7164c47040258d02007c7cd875b0e1a185c01280530e82164c4714053804a1a043ad86b7159a0b5c09683270c2e18cc00f87110e1a047c08880d9159e176c2f08f9b01f617f409b80e10bd61a5438d850b0b121cec161844709ae137c2388d71015a022c02981df011e155c04680c101d2126445e88b915462a9405a8a7f1b5e353c5ac40e989e213b4598408d80fa0232047ce451d0237dc53d81b11b3d02360ad86950aae0234115815f120a0b1c24c84ed1b16080c534408d9952394453f8daf1d320d0c03184ed0f2230f2029c0ad0aba06ec49a893b127a127413288b7154a023405a80530932167c2768a651b0e3afc63d40539cce324c6fa805314f1023605680c1069a0c2410d867117c6090c0468d9d052637d2046c49909e213b4596408b815a1a5404580c1069a3ab4184805f043602345fa8c1118262f8450b8bfd1536160c27680230aaa0dba046c67111f6241447e939f0fca0bc4046836b011e077a046ca110e3a0232047cc1717860d042c1863f0ee1022e34a807d0116023c0ef8a191822080c5d8408f8ea20dac2ce8bfd17de2eac0478b72811724d449e849d154a022c05ac22b0ce1022e5fa8bc116f2285c029c06311750096340875b0d6e2b3416b812d0c2e18cc00f870d023e036456785db0bc23e6c07d85eb0d2a1c6c0298025088e16e41fc88e30e760b0c04580b5155e0dac49e8aa5045a173c10d867118262f043648c02816b1d6c30b86330d02007c386811f025a2b3c7cd802507f216e447180530d2a03a2045c75b0c2e18cc34086b7003e1c44386811f022204b45678f9b02ba01f447185db0bc20fa40ec8695016a022c074c2e501c608b205ad1ed23ca247c87b408b80fa444c91e92550402107c5d44025825a1d6c30b863301d20b0c00f870d023e1a0435b8711072a14cc2c680b50ae62b3416b811101b22b3c02987930bb617847cd80fb0bfa04dc07086950e3621a420b802f0af207941888333004a4164557836b0aaa022c49e82f1068e2a9443285b1142d009634a8025015a03440c4864f043e04ea0c4c311155e0dac045893d068e2a944328023142d0096188807d186e070c38e90e70116087c1be8025068d03a63ad86170c661a0435b801f0e221c3408f8acd05ae04b41ca85db0bfa1d041ed877f03ca0ae43ad86170c661a0435b801f0e221c3408f8111159a04b4193875304e20bfa05ac6811f36235c2c7874080a72b34340875b0d6e0b5c09680d90c2e007c38685db0bc23e6c07d85fd0c661c4408f8111026e03840ef80b5072a15cc02940b58eb6185c31986810d6e007c388870d023e0444566812d026e03842ed85fd05ae17847cd80fb01b2077c2f584470b720fe4471815d0e7601f40748e8b1b5e37fc6548e99016a1b2472340e984560624338890510c603a4101c64300ca0dcc87a827d035243ba0efce3b1bde365c53a81b11ce1014e00f86810eb61adc30b85db0bfa18cc388870d023e044409b80e10bd6014c7288a7f1d0236bc276844b004608a403285a280a71a043ad8acd0c2e1adc16b801f0e1a176c2f08f9b01f6)))) (q (q (ReplayFast.packedGroup 6 0xffc1cb910107b2410c1248e3d24523c3c8bd8fa11f3a07c41cc839b217e02044ae895f12aa112c2be8127098e10d446185130216228c119895305723d0431e8214884f07c4277442590fa22821f3c7690db509261ff824887b325844ed806313190b0616082e905de481a160d17705d6463a04ec3e7061e0272073c4a9090d02761f385990b2e10cc2b983d900860e5c91183970736487c9969227013a38f43b49228813b0e5c1cd921f090e27bc4f58993013a25f407f80e722f502761cd80a1013a26bc4b782c1016213ac42387f3098d0f9e1ec8043072e0e6c1ff921f07ce160a201c3c11b050f9e25084868773159c243439f93e627a436489b6854b0a94309922086e71764477431d872a128c54142a5854a27c44ea85f113350a9615289970bda2662152c5f30bde274a14ec12713122554032897e851f07ec2a64249872e0e6c90f4227873648d20cdc58307c504be1778dab269a2a7a05dc68d0a4e330a04cc0990c8204bc1c48c188087010c1cd8397243e0e6491a8dd900860e5c1cd921f073248d41ff861901763a7a067c3ff1d3e1daa05dc5890b220f82021c39701761864067819b07f2386c88083970176033c0cd829d22f60fe430c80432282089c16f82ef05d248a48f7868d0a72258c3a59399085e3a5a113c0bb019e0e5c26a92270336186479080bb019e0e5c0cd829d22f6143c24185392452089c20c842f06e6488a113c3f90c320e5c113883b125e1cac39487670ed21d349118675157e197a113c39715324c4c91182a92395010e1cb80bb019e066c14e917b07f216e430c8043015a049c26f822707c60e5c20c842f17da07fc91142278d120e5c16f82ef05d248a48f7853912021d2a0cdc0bb0c32010c19d819b080618820cdc0bb00860cec2fc40cf87fe18641d8847d116902ee1cc8397243a02ec20483b1019b0e641cb84a9243902ee06780d3072e0e6490e8043097a12a468788ef189e0ec42d283af23f61a0c91f840f247a171491d83950b26134c8a4828d017603343f786ff122e48dc3ee812b8f1648e2067c3970732487402180cf095238c41d840cf872e0e6490e84bd09a216242c88593247a134c8a484a9073233e48fd828d073233e48fd8397243a313c384923f014e48ec12e8249109a243c7c98b0724721e2c91b40cd81760a94366404389f613e41d784ff09f213f427d84e30b6e0e641cb839b097a3abc90f8619099e13348a09227019e45ec0cd83e70a1e120c29c804300be0f8c066863d051e48841cf842502560c744ea89d1139e1bfc2169225113e227435b93b511f618ac318849513a626742d38226863b0e5c8bd812b07d23abc3b590bf1f420e6400084270dfe25b44f289df015e10b422586cd1142227448b887d063a1f3c1dc8021008d109e1cb8eaf0ed642fc8bd8fa11f3a0e6491286b70c561d8c7a084370bda115c4f289df12f6109c44e831c886f0e5c4bc89dd13c6042c2258a88884b0e5c4c889850dfe17b4912898f0c561ada1cfc39722f645041cd921f024a05440098ca5239647bc2b182910eb103361cb92290736487c2669227099e45047d08f9d09fe13e427d84e30b6e12f49118b670ed227844f389d712de112c1cf8993019a05444dd8ca5051a47ba1cfc3990b0a02bc2128f93113a2444435892d0aaa1c92021c3971d5e0e6c90f819b07ce14e491480cf22f6133491384cf228218048808127073e488c5b38042873f3abc0cd83e7019e0e5c1cd921f099e18048bd91412202049c27d898509fa264424184cd244e186427c828f24421bfc2f69225131e1adc31583e283370e5c067917b0736487c2669227099e450475784f909fa13ec27185b70732066c2fe8497051e10dc91086012202049c4c58987132226142a9839f0dfe225445b8494892f0e5c757839b243e13e41109229099a489c27d84e30732488c5b3876913b2279c4eb839f0aa6125c44a45fd8b6e3abc067819b0bf318641f240cf872e0e6c90f84cd244e133c8a08eaf0c3213e427e84fb097a35c460e853b245234247c6880723de489414685f9055e376c06792210dfe2c1c4f989ed12321c8c42a8d40819f0e5c00086111c3a069406791a28bf30e5c4db89b30dfe1a5c91089b90c56182a0cdc3970736487c26784cd07b2066c2fc8437072e488c1cd921f099a489c27c85fd0d1a48a45b38563060e1da44e645fd872e0e6c245921e8bf30e5c8bd839b243e133c8a084cd244e47bc14684fd0b8e4404221814f024e0a3c4c8898124420abc37f85e5244a170e3418ad487cf18641f345bb8d1a0e5429784d3091916c66ee84d5091e358c99645ad8cd64e6a2d5c3991819169634488ee8b474c2c2644549801a00247f842a38546390c2a481af23a1167e3728e5a8b3b00340048fee8a23123c288458784b60c8412b433b8a5a0cea2c1c40307f20e522b1c6ef05de0bac8ba454d852215345ad45578522352c2a6cd010d9d15260d48e428a874284249909a8933001c24c4525836606d41844523a2a2124c8a5451589f235f211bc23719ad05c60b892c48a17475428c91ce89eb1534280839489e3097435144ed835618a20aec49309860572270c0152101136e1cc930c89b30ed401644d783f236b2155c2710555132698985c316990bce13582f2854f0a2c17582a6893b003c1cb8002893714fc082449983ba) (ReplayFast.packedGroup 6 0xc630c8167038e019431b40218042019c01840778c3215a2030c43106f900861cd8061004207fc6734061873601840104065865e0352030c1fb23b100c60188021072e07fc880403180420e5c0fd810a80430e641cb8095243a0e5c04a9223072e008c73f910103e2010c0188061004207e48e54021872e0e6c90f8dbd0a5a008c30e8c1d1cfe3894821917b2202179400a9141024e019414e8955085e13d419d89850a0a00844b240658c3a008c73f83c90cc6198421783330f6a025c281823d00c90186018804307360e5c011861d243e3074058856300c2472c2f28015072e0e6c8f780230c3a487c60e917b016239fc8809141024e01dc1f083070866053c4c14077872e44048bd9141024e0e6c90f850f090218040cf8759131a489c14080b30dee30dc4b24061872e008c73f81f9220100c6011861d00860f8c1f283970736487c0588c1d1c12158c8bd92291cfe440418381f9239600c405c8061130600543004031872e45ec880801500ee00c48a040959d520252058c0230441027630e83e307ca10bc19d409587320e6c91a80678952008c1d840638aca0cf2011c3990736008c91a8043013a039c0118399021e02742b0806323f6010c204809480c7010c0318023073203342448689247a0a34108914880c7027402180630d12338a031c023073248f4087853d013a019c0ab8cbd021e0e64011809d044648ec29880630b960ac428392370dfe1f041cf40678732008c04e810f044648ec298806310a2442409581630b960ac42838509246e019c37f80b082570e6401191490732008c04e810f044648ec2988cbd0766172c82783c1246e1ba40e5410f813a018c01183992212460c021810f02c60ea470491fb01ce056462785a50a1e15842a3923f247a16dc2c682ed033e45241e58211049a213c496872b0ed204aa108c3990516072e00a91d6833f049c146875882c732f404e410f8086027401185c10b72039c254810e82b3039c25485610b16043a058c0b113d1019e031896b12ca115c0338951086e259a031c399072e008c90e804300c6067c21c8159080608420acc023073248dc031845d0086058c0118399033e10e40e582232476360c011839902c638248fd83b302b108460b180630436039a0e5c567093d067e031804302c6008c254845d090e162c21d40b1816226420b1c3990046089a031c02307320e6c91a809d095202741d7801100460e648a4806323f6010c04e8465033e0f040b1923f081e0e5407383990a1e1634298878b2306122491c82ed0d120f9c91e41638a5e058a0cfc0230732010c0cf8af32475067e0118399246e0ecc03191fb008605661cc80130912413c8eb86891ade48f20a8c5610771033601180cc80c7010c031409d80463aba04acdbd1c1214c424f4063804623b475740238086027412480951b7a14b470480631e1e008c0a8846902a7128419d415180fa0044652815080cb0e5c152406387fe0e5c8808063012a010c04e82491e1e38946de852d1c120844348839b00ca276c4c489cf0b0205641a1806109ce257c234844d0676267c3f38503043a25ac4ef80b10f2a0b2426388c50cde0c2c18d804f12e901960318095008602741248f0f1c4a36f42968e09042201940338469131a261419d85031322054c4c7876b1931054e22584e707320e5c32185ed057210941db4063812a010c04e82491e1e38946de852d1c120844348802307fe0e5c1cd89a5134e25fc4d1858109ce112c0a9806312ae11a419d87e70a06259c4d680b1098e230c43f83b70bda0f244d54153872e440204ac023013a010c1248e3d1e1e0ffc1cb81cb012a158c183815280cb019c032895482a70e5c4c189a11382019c88040958396008c04e8043049238f478783ff072e02541838563015a398c1cb89cd134227040cf864513620d4c0a9848d2446175c2ec8668833f0e6c4e689a11382271432286c90afa13046da84ca812b072c021809d04923c3c0118e3d07fe0e5c0a7937926b2067c2dc837b0ac626844e08065012a256a0e5c023013a010c1248e3d1e1e0ffc02f81cb00fa00440cf41cb813a010c1248e3d1e1e0ffc1cb84690022004c8bd9229208647bc8a0854523960bb4144824d109a49ec0c881a5035206048d1419f87320e5c61883070ac626844e689c1138a0d14322857d085a22044a6933909821b0436189b113920d4c16882ac8047008c1ff8397013a010c1248e3d24523c3c8bd819f03960a040f883971b5620dc93d81930215072e34881290b0e4d720cfc397245245ec8f782ed084e004c8e582891681042e00991ca81730bbc4ad402387fe027402182491c7a0e5c9148f0f22f607c488084370046119405c83c51c12121c28491ef0ae20bb41ec81cb12a2042c9718959033e472a0e5c043013a10dc1ff83972202092478780230172121c2b883d922f638f49148e0923de0bb423283c50a12115c213810b872e0a0405980d12281008e21b83ff072e410c04e8043049238f49148f0f22f63e847ce839b021616dc2968dbd05820c1c4e089c7138a26f44ad844f0a26008c0108435132a25a405681ca821710dc1ff83972202410c021809d04923c3c6ba83d904660f3485f810b0102139c4ae4233808602741248f0f1aea10dc119445792ca018c4b5443788d216ca119c09d09c61dac085c043013a)) (q (ReplayFast.packedGroup 6 0x21e35b919d0d6e46c436d835f0d6e021c36b91b323460dac36ed1b50d9f1b3c81446d78d6e1b3684e90290d7f001418240878d1e1adc30f86cd234646d497d8087213a40a40028d530acb20b42b2435f8d6e1b5c8d886b70d7e46cc81491b5001239fc1f4835e8d7f46cc35f90288daf1a3c35b91b1205200246a9882d0dae15960fd856509e11b6e35b86db21d91afe00481ad0d7d1b6e35b86d523391b5e18191b48dab1a3c2d1c43105a249ec2d146cf835a1a72366c61f0bba4bec8ce46cb83f213f22fac1fb09f100ae2fa8a4d00551b2617481708d8b10bc264c82d107a13221d9c3b3075905b60b6818a8cf3097433c46c3801e009235fcd53105a239a35ec16d0ca11ade1828007001e3aa482143e783ba10bc0fc8485107a0f9c0e746ab876e000c12f836923dd1a8600183688d3b07ec08a45df8bbe177492a4699803e433a34bc55d08f119f60fc84f8805b0ed4016844c8cf706a4024467985022c8a33bc087077519c60fd84fc87773a842008b1f15e9021e75092f315ea021c1dd465ba0a214b60fd852c8cb306ac0244657a40249543f0910e8a7314e430f8d088cab06ac2a646518ae62c42327d1730bca4622326c4130af5191616f84fc8c8706a46a54641831e1c2457987611c3d18fe255801e8c7710bc41e462985be13c2312c28b0129139e0fd84e68c471c5466a82d704ad188617581708c23130c3ce460ba2de0c1400390188c07002c182460187d64a9a2ffc519103517f628c82248bef1a3c9ba417185a20c14985817103a917ce21788528be303b418245ef83fe13f22f6c2d1261610c444681ff1532206c20f8e588ba70bac27e45cd83e213f22e5c2d109fa3e3c16f817704ba095227ac28d09e9170e37083b08b673be4247843525522bc41d845a7800e0c122cfc4130761164e25c82710e6623d2119c68909524cbc6ee8489067a134411945919f1e0b422c3c3d71112112a161c2c3076116166d182d08b0710bc3ab458183f60bac278457f8d161bcc12d4573a6160b42152c289054915c612f849304c1159616f92a08ac72dc418283a10809157670184468aab10bc41643e785be0f9a2a8c00310f1000600085cc8a9b000449444ed800213b22a2c0011b3105c6000817080930004024452f80024a621edc00107b514b60008b2e8a4f000497f434980020d2224cc0010931144e00086228a1700044904139800204e227fc001172501ae000806a810b000404244fd80024a4a27cc00114a513d60008aec806f000401b44f180024c52277c001156513ae000897289cf000443b44e3800221ba267c00115fd13360008bf28997000442c44c780022bba260c001114d129e000855089470004385449f800220c224bc00110e1125600087d489170004406448580024a52241c0010f61118600086d480e70004039445780022e02227c0010f49113600087a0889700043d4444780021eb221dc0010cb110de000928a886b00042e9443180024c62217c0012619000e0008002885b00043e6442780024b0a212c00125cd0fbe37e869e87cf097467843e196e22c3420243d9875e08a457384af19710f4e0008a6287734b040cf43b78002283a1d4c00115ee3e3c0d48007054a2ba40bb4287800207ec9498de70e460a1a1cfc1d915ce20cc214439b85d60e6600092cc872f07c40d28fa302121d9c37e86ca81e73e8c0798262871712e400f437d891e007a1a9c73d1bfa06121a2c1bb0c2a38121a1c27d263e12e435f433380020bac559432f80022bdc32c86ab1f1e226424785f718150c7e0ec842886371e047d1430b800206a457b82ad1f1e0a0417f825d1b510c1600087be85f312e442f83b10c4a1c32168c00115ed0b2614882ac83bf0b7c0ef42b980020a2c576930d04ba20b43738182856b0e047e842ad80020f4a152c00103520f4a14ec48f0ca509260008d54846715942a3422780020ad2111c0011a65044e13681128443000456f421d8002236a108c1b71d8d072e00088dc838f001c396411399461944089418b8002062a0cfc00125a1058e0ee800b0f11055e145828922b5053e5158104825f0dec1c1830082570c84180411580024c6a087c50b2399042e81b8289202103ce2cb859e81ab17942e140b980020e2a058c00116ca4b4204ac001103d023e00084931a6500061cc83970002025490e406795b247c2021c1eb08510006000839b072e3aa490f40298d123734296848a80470d2c0478304804338b460e40018162008401183970c323074033922922f636ac1778837111a035405c80f313420004240807707c219ac32a8419021500061cb8067016248a40118619183a45ec17780f3137e010c4e2802101aa36ac41d892f107a201441b87c71f423e741cc80010942123419d850f088e287407887290afe157418f83ef1136224c4088a4310da410c08a84e7005103ce1cb80670172489405880230c32307406a848f245200848bd8dab106a22bc41e8805106e49ec1778043060e1a446de850f143a03cc09284a10676386c880812f2282005467a91cb244e2d343f586c509e1042e323922281ab0e5c914802122f636ac41d82ef0086382418391ef01aa1a0c242850f112d03561cb922905de00846d5883b258238248f7824b1386489434e89cb05f2121a066c4611bb102e60218af280cb129c11185c50755) (q (ReplayFast.packedGroup 6 0x1c01283b7208506360c691ff031a1a3c2ab464d8caa484a2abc3a920a504b6008914c817b130c2ab812d0179177e2618d4b26a223a20b7c51b0b65013630b864c804b00940638305000e00940c6804d002205bc80a40c78356031a012c679004a19ec0d580070bbe0ab4148830d20b119ee0c6800720a519e6043867918fe47ea33cc025085e20b43478245045a0634829924b03522e646a5924e8c8f004489c4025804a001c32343b387d20eca323c545009918a6008913a82df0a240b745ad8c8e0fa40ec85ac8a8b00448084393a09e14b491c42a583ba0fac100418d809a021c3148011054a0e4c0d48007085e20b46a688e70cf20a24265818d039a151233cd153061a453a1c9c24302160e4a152c011209e0a948a4466b9cde195e0388e928c530c1400390370606177e003809520a916ee14a857919020c222b2c537028a03fa24fc2df169d0fce28787cf073f33cc081433f98820c1219cc01122ad09162178564817702ec2dd417180060e7a0b6c003111e0fac6358d5b066902560b6869c809b05c404a804d000e0ce480586b1018d05c619f860b009a0ce41f980b5093d031e0b8811508760ab412281cd259e031a2aac1f10229127e007910087e70ce4314804c876f313c8284339809a05ae0fc849e809b021c0268656816b104c6e78117077e371a026c095010e05ac1db81f9085e20b40268339249e02d4186924a82d7021c0b543b78aaa2f3a0b5c1f9085e20b441e8bcf0cb2074c989816b076e02d482c85df07e51966456923c8caf31fc8844221822e14f46a28c3b0f6e032c61a416b82d609140c64095844202542c3c007206d0256110833f0c16025439882fd0b0e18a600590788b0f317473785370f8108862c3822121f5170e4728beb082612ca2d5c61717a239741f4866b11b1164e78d8ccf17a108862c382210cb247fa2c3c2210b0e0cfc30587310502242412e871f221a0cfc3058731050216aa2c3c221010e161c87e86592415161e043833f0c161cc4140890904ba1c7c91b40539e36014c3a045338cd63d0a297c8af0875088663f8220812b0cfc04a860a8443021c1109108812b1cc414080948443021c11091fb0d1e32d491c439f890a14bc43c839e8443021c19f860b23f61cc41408220817b02f46a54427883e1a6a19fc5a7067e40221b5c70915e623d41388a9686af0ba4213433f867e0d5c00780070d1a23bc821433f867e0d5c33d836b206d03ae27880eb0b0d0dae34686c4816b107c05a435786ae0dac88544cda6a2352a06bc68f01ae164c5718869104e1be21b5c357060a003c266851b2202002c1b59078899b0d5c043910886af0d5c1828007001e133482381f90fc20ba483581d7106e20ec93d92c1009a4b2c83282f920d113361ab84cd0a6613b492045338c36177497d91fc899b021c1828357000e48d481d906703f21a3c26480892552128e66684fc893f1af408a4471800e002c7ff8ff10dc640021abc3570daa11c4186849f0fc213b4927449f89da47fa238c3570daa0c1430d800719661a1c81b87e120b10fbe08392911e290d5e043849f115a11c41ab83ee893f1b5424f8087247a1f848fd449f86ae195a238d23703561a7491c43ef89da492a1cfc1a5073d082e1f7820a845b10bc416822c86d7104c2e1433f85d207e4278422d835608b219cc659246d08b60c886790a5d076e7cd9220839f007c91d408789d21adc04391b0834f002c0e74125988613f2043c087104611c4043836b019f187c20083e50a66033a05ac1fb09461b5c0018049089e127c11081db067e23e40d392f11e860ce40364087824a021c05a83e722dd02d61168125099a02d429f8163213a468c8ce91b5001a2f1c0fd912b0c522caa116c22d07ce13360928471810e45ba116c12508e21d4c29f84190d3241d484d822d09991a66092847121da1a643a984190a7e133234cc00d234513360fc84f117f61b5a238c125010e45b4844800d0049062e1dc824a824b1b2c40983ff024905be124816f055904960928441217d049609286cb016a07742a2818b20a9058e29f875305fa3132064c53f0ea6187c0648698824b04940b1808707ce11c20e7c1dd085e07e4416883d0326073c122848488e34244874800b085e20f40ee8ba108e1058e092816307cf0ffc4094163810e187c84890e922ee1a3c0ee8163230e32cc0c59188824b0f9c0928441217e44048a0800b09990dae043844122f504961f3861f06d61d4c29f81250d3247ba092c753083214fc30f800f0d3243ec85a81dd02491a6634782fd0d32165c3a54125885e07e436b883d024a30840e746998e620bf4540810486d70f9c043917b010e003c8749177224e1fb45ae836a87cf021c1f3917b217e204c0ee83e9220210b48214471a1d211c48c4816304be461c6ef918a87cf0f9c365881307d21b6c00782430c3e3fe419a86ab091e1a6236dc1dd031607742a2800f0c3e402482a800302c60da48298ddf20ad1b5e0fc870108951b2e0439091093240621f3c08707ce1d4c0648419206e43ec85a81a9010207e40ba8d0d00d90f9e8bb868f212243a480c81dd02c606a48c38ab507cd032629f873105fa03240824471890642421f3cf9b23110dae84890e907ce4632043cea90d6e11c41b58011010e468c376912a86d7021c35b90ed05d21b2a1afc0092051) (ReplayFast.packedGroup 6 0x138691b84e1243a003c0e78551209d138691b838f247a13841cf849c89c3104c1d8848f246e0134304923a893b48ec12f8349209d0e662f0827a86d3077c1cc839f0c06431c1b490cc873f179462543998c2e180c867825f0732432c5df87c921a213d427043998c06433c12f83491ff10da60ff85ac83bf077c876836922220e6483c84e91baa442c880801521ce1bb441190e88733077400582d10fa24c2c1cc877686d3187c274910b2012001c2d79101093a0da21ccc2df05d243a429f881307d20e7a0efc3990d9a2f7c13d85e70bca46d40ff84ff09fa07640ef46cd8c3e46dc27491b10d9a468c07686a08d9b1b3430f83ba8aa3154408647e58d7e42721ccc7e507310b4e1f482d28fcf23942828bea8fcb1f9419f45ef8bde41523f2cbdf17a637542f287e703ba1f9422b8821107a299c5d0924a8fcf169c7fc47e58f0e41520d7c00f001642fa0b0c1af08ae05821ccc33f0b4e415c1cc82e907ce40623f0c4d908991f7626d923a80df112c9a28f19083e143c03747db883e15723ecc53f0ea603fc2cc8d728fab1794658431d85620c723e6c00b000e3fea3e0c00f0f811f2600580071ff1038613b80e08f87002c0038ffc895b007c90141998c2e1a0400f875b033212b23e0c007208d148e29191408f7f146c00f848f0d6a11e41f488ab12822f420e7c48f0926073a3dcc2d107324c2c3bb90d48f6b104c55b43d59d460f543f147b385d61dda2b9c5730eed0c668f79037216a47fc18c91fa8f6305142a047af86020c8415a47ad81e63e6a3d4c73d0c6d03be28e80ee851f130c147477383fe1dca077c2ef01dd1e9628e8b548f4326d453540c7818e465a386c5bf0b6e1502176c2ed153d10fe287853d07f60ba430540cb8bc225c2037c43f00dd008629d81171e0e03fc6e580cb079a008236ec90b150a1eda33dc4db0006113c41e888f25e21e52322c2df11e904a6322812889ab1354996463ba52222243ca46238bc217da0bec8830952239435782d502f9157600280811b26113a032c2e90a362a4a018c0651bb20c3c01880cd0026110a279c55d1d45135e31d81d4867732f415883bf07fa0e5419d84d301cd11ce16882eb1b7d0d9e1358fd082a7100408b88391d36371a032c3ff07fa019204ec48f08e500a636e91af233a2e648ca919d005246c48d9809d23462c04168929f2602054c24991b715c607161408ccb2051054e0869028813b46e48d8919d2366027415591b6813b02748958a6b0e1902761689301002243b426b90288053343c8d1815305a22e6c84e84f3080e00a4250809c82a71a440a984ab0cf61f9c4d44153a366465468791a323720b448db81c522560a445cd850b213a12f42798dbd02a638220e2d1b9236646dc37f91a30d22145c31191b3232a40a40e281ad076a0d9a032c0651bb11e7e989927d1bc51b768ca86dd2365091600282448c830dbc814448d8a761864684436b86d61902208c4a925e5066e30c80610335020e34884d50106123208ec4110239088e36382228f23124c3c847999fa21e5e1c48c448f2b38cc20f81ff18022a623c9c1d9258235223c8c3eb001a0cd23c7c1f90ba51e360fc8bb28eb30a243ac4789801a31fa2d6c41f086e13fc5248acb0b591e1e0ee84fe8eef07740ea458585d616123b9c519143d1dc663f841f09fe0104524470185121c023b7c8551795133e26791428117282c04591368ec7003c00690968ec349943c790d6851f1da4147416d801a05b23acc7f503b22d122fdc5fb0ada18d23abc2ef0ce11d46002842e80a7351429e80528e7f1a7458184fe8e672464583472d85de2a62395cb6716f61e1a392c289043913660d784d88e470b449858ea68e3f0bac2f9c5f31a811c7617580b88e3344b401291348e230fa46e8470f847a1972386c2910a151ba637786e88e170ba427e4707883e2122382d193001642a21abc28d06ad1c063ec81d90fe91b8e371902f000a42a2370cb370dc11bde2ce9077000a401a379c54920fe001480746ef801200347fb46e9a06a001485946e78dce413400690048dcf001400490c48dcb1b94825800d20051b96002800921851b8e004800d01da3fd2293c5270fd11b8667591928dbf0bac21246db885e1b5e416883d12451b2e0c18d8903091b1658180488d7b09cc0c146b78d22168a143c41f050d1ac625588e48d570794682439785222d6c1cb8d4a849f0964127825a8d3307fc711467b8d222b8c1388a208cf338540c2432f835e0ed4197460984be00022e4c3eb06691156429883d05d62472116c22d03fe12f422a8a1e84eb1a0c13e827509560b9c2e445878ce61854214863303d21d922bdc1bd188915ae34287f0823716fc08d43d990d20f62018c3ff00610a5e2f3829685e30de4178442b85b215aa1e1c6190785008629d802087fb0ff430443a3818610aa195c6171cb90b4e00483a282c7117c19540c982c60322118c23105a500960b480248aaf003458a42db80121f22098c2db026103ee16580fa82b7056c6d8429786f20a5a1dbc6170af508b620f822d19ba32b2116cf9311e61e6208dc11b1b8500fe177803e805706b41da802b1b5906368158005213d031e8d88025804a19ec182402d84ee4d82012c0c7045a161c012868d045a063481b802d11de47ba016c1ab00590096116802523f908b60c6822d001e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae14f9010815b07fc20f80eb0159067651f860b05321a44093819d01c649544a180ac833b28fc305812705321b044a180ad060a05c60039054815b1a4420f81ff0d322fb428782df1e4d00c62208031033a30940778411002a453c3c390808063009c077869103ea05c401888ef243900c605680ef042a00c462084110f9100c60fe8030842b009c29d8cf9042a30b45f480a11ae5085629d8cf90952489a018c03122f505c601380ef03ea05c424686c10e56389415a800b000e406409382bb05de0a0c0ff8769189231bc10a935c857748a420890d2856b07f48bd9189082207fc27c909083fb10bc41e81fd03ba122c3f1925683fb07f4141d223082243320fec42f107a125439684190ed6434a0fac53902e1067600a914882fb00548a9412585de05f2077c3051882001c09287c920a203bc1dd80270606416c1f0904e82fb130c5b640ef804e40242f0905501de1a2c150819d0ab6096c82b825d05be2a6441e8835100a22bc0be857f0dfa0aec351417d802a40442f08e27124e182c827851b153d03be804802720b2188c82d80ef0ee6413a077c153002a40640779010824b001c013812520a2077c00385af02fa402482a904f0bfe416a092c00720a2001c01385af024a07bc82c904f20b610d47a280150c2240420f7c5e50bed049601385af000e1f2482c900920a6415482785ef024a035c16f819f0d1e415c30b88cd049d077e34582a882fb1a2c071c5e726e903562c7815481a70cb40f7838106cd02ce0029098815f19d41e5408da68a18ea040c413058501ae3398615085218d46fe856d06620ad2029c0d500a5013693982f924d9011e1ff92ba806f175433b4027806e43b402691bb233a40a417581df002a44ac0138009000a468c84e811702fa054c01691b1235e02341768c45107a33f2013c037233a005489581df01c601348dd82eb21da40a438e84f1088e135c8da81f1258207642f2880b04960a0412e81a3034a009c08b8798804f0bac27881fd1eb2111c960880b05063d540fa84d704960c5433788c9129e09742259291089a1f2c22787c70e3e000c49988b10e3a4274040802701a602cc05780a7014601ac247810708324cec23b8047158a1c9c2ac83d10aee14820efc037009a46ec8ce902921da45bc00a912b03be002400291a3213a0afc8d882e18952167a15fc7f70577123c2cf41dfa33a46ec175871d007e1c7c15d84eb236a46bc8dc91b101e3143c2d04045869a1eba01bc04d06d243ec078804523f6077c01b8117206e00540be800709b6000c227844d23de208441e888f25e213643ca91ff2402178406a808d188a07640e9839103e206943d681a2806f0da402291fb21f6013490391770a3e40dc003803683bf0da430190b4808b0da487d80f1009a011400a90372276001c0ef84472402200c30e82bf0a76045c57584331ae50afe8bb82c107ea2a7a022c36901e23e2c87d804d240e42d415f80e304ca47bc0229036857f0da402682bf2169077e05c81df05810afe160857282b71abc60488e481e301341b491fd240e03c48fd90370a32001c00188b1111e394c958848f07d20ec422091ee806f45dc160803681e30da402690fb23fa3e2c9039037000e115c41e89311d5247bc07880e3008a42d40ad92010c3a05d62038b5282b72e840ec845a808b001c22687cb08ae208404081dd09f215cc2418175085a01140fa81fd05c20afc1f6815a81e3111c401920722ee0b0428e84f30ae603c4394849306210eee30e83ba806f111c01b8800805b12e443488e5005a1aba242c7b303ba3cd2211c0070cf50eae3e48304873f1a0c255833c8733394c58692b0824b206c0ff850f024a0dc21b4c62106d10bb628c880525523d1417692b11ca6182c1f4848f11ca1abc1d582d526c10da602685a720b502361c4808c83bf14ec7c840b58a120f2a026c04d016a46720e6c005000505fe168843502fe4c2c954879481cb123c24984ac816b013421a8457206d01360ef804d016a0e7c8d790ed236a185c20f81ff0b5607645d0891f106e0fa4446853316ed02d602690ed03be46bc05a91b10faa1a348da81ff087e13f499782e9234603948b740b5809a077c0e6916f016a0cde2f891a2816b46dc19b91b3205202d43f24337871e46e4172806e81cb07fc40d80e509fa143c1f582df0f6e42720e6d1af05d2146c1c791b9170e01be00a912a809b0134182800720110136026839900dd05c62d3904e80df0da40ef804d093a108c270860b066e032c05a8d3f248a414490f848509de05c40e682df00de490a19bc007066d138617480cb248a13bc828449d893a0e64026449d809a0da424e80b5067d12760ef804d0846182c174851b02de310424e85710fba10d224ed04309de4892211d23b209e115c00a88532292305432c404d86d21384026839f084612741109240893b08848288d3f0691108e1cf860b05d2108c92684ef20a5108e3ea905108464912026c49d09c201341b44053871e014a026c04d067d0cde1109050809b01342a883370c16001c6949050866f154430584db0006112c410883d111e4d143ca905524a60cdc925455185d2169c2f7449d89c2077c91a9237093a4874827800f0fc11276441849c89c3077c1b484e10aa2310463f455183be0da42708dcf08260ec4280816f0c1613d61e5846d18d1) (ReplayFast.packedGroup 6 0x49248fe914b151e490a0c8d14923f648fc547923881e70d1406982b521a6416c8aa9257000a139a069d0b5206e480400286da819b02cc1a280e3043e09b40d08ec7030a3f440d281d903d21cf409182f704aa0a041a880f3032220b44148f452522034c06693072485034e73a9238819b4c1c8a792570c22495203bc0d30536020c1ff8b1715f60ec403b80cd07950aee0be90fc856b146422a92a91e8a0e6214dc01105350a9e0e191fa85370a7c14d82a182fa442214fc17d22150a6e0be83e122290a160be90fa83bf059488a910907c2442a0e9c40913fd059e059826d03be061412a829b0e79034e0418ea901a5020e25c931f10d23a2455b827d068618c404140d382ce02cc1a280e302fe074c924905123fa4324069924283a7038c059817f068a0a140e9801105d61e34804907901a6443a0e9d20123f61b5c28c92a91c66004487d417f868a18547cd86730b0e0d4c34983e906ee08d43c1876508323e8c31a81f103b2074c550817f10790a16059834521a6416c002842f0dae004492b91150c2a19cc0fc83530aba106411a416781660d14071821f04da0064763818503b207a439e87650536095416f834b03be35fc0918fa3158e123c0b381d5107a3d141b8828482cf2bec3038166850b11e49249185248e20fc921421581fa0414050809b0cda03420ebc5d90bae08343c28660834309b410a41358a324ac2069c0050b01019607182631f4610e45028403026900a67548283237601948d8818701a6146401440d38b6646ba032cea9034246ec069919d236246bc03291b681a746ec013828300d646d48d881fb235e44ac3fd91b901121a2c814930b048a074c6d581d7213a076430582df0cd501ae071808117320f641df83c100d6034c1ca82070872098a141c011004d096e900854f22ed093e8a6901106de453a116d1ff206e0dbc900420b8416060a10ace2b04b1082e21586ca840b47ec0e5914883fb0bac38041f5a2aa072c90341ef8022447a0efc26d05ee04920e1c4c1230506fe392912a805300a4392912c834346ec17c91b1235e2adc1f48519004e46e4958888b1c0618440cec011225506369359267242236dc831417fa18e1d44827417d83f21944581811482e315ec0c04165830a060c0ec816482b3002c24240e18d020382045c2430115054e0ac92ba815b0d9405641318f86063208ec5c1023904a63b18704824f006c6e0412581661eaa077c0b1232d02ce0df86bc8163004c00d40838a0e04c2013c02721d9019617580418a3202c2013c0272362010400d9194808301040328087235e07e421a865109fa4aa40ec82df0b25019603291b5237615ac391919c80cb15ac8ce91bb1eaa3d6434a81f9092e0bac1539313237220f49548f4500ca2e8c8d740658a32296c9588e530f3a107420d855309ca0e8454440418082021c8d781f90106467405991b5083e01940bf916e81d7373c209811700ae1aac48540b3810601048ce830d0c4a46e2056c0b32049020e36a8041810602b48dd8b7101d6194420283050082150a075c2d126162dc41f48651142a0764485860a81c7103c25a83b0815b020c1f091ba81131464458888f0731020e0418089236e46ec8d1919d03f2124c2d182d1033e13f434593011c06233416f91b9169a0a0412a825d011e1a94363872108e902262d791ae81071e3c8dd406f976a0422034c493033e0d844668605097a082a01fc58d0f1500c646f8c790729009e00d8031236a084c8ca81ff004e46ec04391af007e46e4034919d087e1354293912a80d346d400d9195010e46bc20f821901060a1451f912b26f208148b7403fa36a00fc312919c807f009c8dd8087235e1a3451f8d65099245bc04484a2804f009c01f91b88063006c018403f8d1200fa018ce57006100fe0fc85d3007d00c68ca91b9006246ec3468625007f168c8ce4031a32a009e15386b72339006e0378027015a038c01f868b054200c4075825b05be40a400a912b236a07fc54c80b9106e006c00292f100d201b484e8127083e45bc0a991ae81d702b4071803f03be009a071c0ad1a1e009a056c031066d00fe01f806f806243b201fc03f006246c201fc031237200fc0188027015a07bc03782c523761d3c8d740ad815a00c4037803f0bca009c481803122de04948dd403f806243b401f8031236246e48d180ed004e00c48da806f02ba02e432291b6807f00fc0188027236246e48da80ad235e086407189390ee646ea071c41f237246c426e8a6b122a46ec347873103fe36440d09374815b00c481481530fc900fe0188027236245bc8dc91b503fe0aac8db80ad237600fc8d7851b083e29443d083fa807f1a3c01f861f270a46ca056c2ef0f4900fe8dc843b09fa22bc16f82ef23761a3c30f824e806300c401f9101086a2a9c804403f804e343c0774031804e03bc0188691055100c6220803101de009c056803f01c603ac2f6914f147a4952075d25d147a4552071c03f181e00fc0568031004e03bc00a822d22a900fe01380ef0d2200fc4779222807f00c4056803f0c16038c2f68030807f03ac92b8171007d03ae09381c3000e416c28f869881c7108c82d40ad81de00c40138691033a02b4071817c815b009c0778031033a303c01380ef006206740ff80ad000e03ac09440ad806203bc0138a3f0d820a644a180ad0c15)) (q (ReplayFast.packedGroup 6 0x1be1a9873d19420602032c4a907fa099468b811f01e60cec9b0404f8046343c0118883095203d40918065002202b46e2838102b6013c03592bb08160ebc27d83ca80d712a465e92bb097e102c6b0404f8046220c07a81230952019400880ad0702056c119860b1b8a32f415883b1077e0e5469c83e9009e01bc051859500d5028e01180f5024612a44418065002202b41c0815b046637141d882b11a72013c0378cbd077e0e5407381530b1e01f40f880e70a1e12a41d883e90262182a037ccbd077e0ac41ca806f0b8a165403e81f10862045493d81a90216064a037c12301ce054c2c7807d03e210c4051927b024e01ba032c0f5002201948dd81bf233901ae0ac81f100fa106452491ae80cb008c07a8883095205fc95d8409075e02d4053825d002201ac21d819f259e4b040bb81ab035201920bfc02301ea32f415883bf01c60e540b581450a6200440a78379015905ae2548d17023e00449b04159826246ec28f91ae82634a9c385919e824f055c0c9412389520ff40088265015a104408fc3811a2e048c16a80a881eb008c44184a92576167c20483af01ea047c07983cb065235ec0528f0709f60e0407b80d0823f008c254859f25760ffc07184090062009c07a84d301461f3418240f5830e005a079c0b5197902b644184a906522c749af403f997a0efc071803111de175c25483b106e619cc08f80e710a200fa051c4a907620fa46e880e6810319843348467087901de49288a880df44f481c8643241d01ae23880ac80cb41c481e84532029013613185971f4500a60e9803080473aa403b8ea9004600a4037804d00ca1ed4035406580ca02040cf80112582492407a82eb049a4b2c14491628103049c035c06b0c42193485c406ba4da195486f4065a492188487f84ed242501360378023005217ac032806b01e6028c17c8131009a020417584cb02b21f7c145924682b300448b0404da4e207ec02640a3a3fa028c0ac82eb0ce1056686d8d5102b103ce3da801101e603d40b58a8f0a5a404a0b5d0671aa2071c8b040f5a42a14b481d40f3a4e214b4836406b80ca01bc011802900d648d407980a2810348540fd808081e703cc1758671248503ce90a828721fd028e93885f521bd01ae03780290f6a0642032c02303a6038c01885eb00de00a40c385dd1f3619cc03580650872075c6c281f10ece1e042cd858d0d261ed4026814f0c16287428f83591ad64982040d0b9207609440d492a4809b486402690df051607745a2406f804600a403780a301e603d4040817f03420b4410e930b05121ecc0fe40f59b9e167c20987b50022123c25780f5033e4b04701816b1d4613d48c1416ba4d24844229915c81eb10140b540f380de008c0148615024e03cc55b885707d203d40d0817f05d610ec21292cf0ec103ce011806f024e00a4040817f01e6068686c865524cd049e30a8dcf0b3e104c3da84af03bd03ce17587b88147008c03780290146049c079862102ff482c32a90b6824f0f84869865524a1028e014806f0146167c24780eb23061b6488d84ed24cd028e2cf848f080a4944276911480df00a403787b5075501be011802900de48ec8fd839b247d01be014806f024e028c040c3e1010105ae92b852d20b5049e037802303a6038c01880290c2a17747cd867300ca10e432f81f10f021a4c55b87b507d203d40bf85d323f503d65b880818c06434a037c0230052061c035806f05a24c2c0b580810bea1ecc90040f3a422446c0d390d8810305ac2fa925680df167c075848f0342182a035c1d301c600c430a8f9b0ce601ac3da806f0b2e3e8c6e9812702121a9c797863480df19cc30a823504c602dc093806e80d719cc7cd861501021a4c18d8dd31e5e17ea011cea900d600a401180f301ea06ac32a82d1260243340fd809518be172a07ac187219617d4171854c81e7008c035802901e6490432a90c881e7008c035802901ea03ca0fec011210503d61558b9901ea06ac32a90c721a643448678b710766021207acb99033e380c9279251246e184409640f3810603ca011c06b0052061c0fe802301d603d4168930b0416447488f875721d5082e276931324da0bbc8c840238b3e12bc2098dcf05560f2c59085b908da11ac02b8569022e02842ec825900460f7a0fec06b1b9e167c25782ab082618540efc0af0ad106861828ef9000e146c495406b9d5201ac15580290322414424c90c88323020432d924282d7434c8639079050e4332035c02902d601ac0ef81a90d3a180c866406b83420aac035819083bf3fe42fa9054834300440c8c1911ff219f480441918352153408a81f920f105ae155808101ea028e051839281eb167c24780eb06e23be2079d10d0caa41e2066c25f02b1028e21a92a905a24c2c066811701460b7c0ea81d912163a4c1f48071070903360b7860a81471edc737891b0f61020e0b5830480ef028c03b8083249247f40fe914a8107020c06680a300ee061c07a81d9030206140798afd19ed03d607a81f507c247ec144838c81e701dc05180f281eb45241f09154814709b4066834503be09b40c281d90306061c10586cb1d3a0b3416c82550146029c16f80f5095e29640f881fb00fa106459083ad1b060fa421c88cb2471033607181d300620c3c03b80cc82ff436435f9062819b0334059808301c605fc079c19101e6) (q (ReplayFast.packedGroup 6 0xb44985843124f6248c8fa84c122f900c66ca807b006247f2015c009005501ee6ca807b006203cc072814d08620b4487d927b261602748ff8653206d027604e810d92464802085c3090b9e03de0a18e6e81e701ec01880f3021a042c07b410d8c2e02740088bbf240244ec253920482170b4421d9301253e47fc116903705a639fa07bc03123f503ce0188284815b07540ec876c814f008c8f7407b8062008c6ca91ee80d305f488b405d835a0ed416d404d801a155c22640318062008c0c3805d016a013490f9247248249146bc9050809b061c018805d016a008c034807b014e067c0e592c122a64544969828b0099029e0e5914c80f74884912922722820a2c26180f280d30174034404d85be0132034c01101590176011805d243e01ec034914a80f70c14585800d219101a602e8011053d01763438031030e029c011805d00f6072c21882d122a249ec98580691246453a03dd1410512089c186922280bb00c407b810b00ba0534260810d1582415c24980690ca6415403d9018821b444424986532011017607b868702fa04340088e2901ae443c02e9078821b03dc018810b08764a7c0e7810d209d042e008817d221903de3438023002238a4880873f2445035e70780d681e71dbc39940e38e7a060206bc76b1cda39cc7c840cf8a2a12ea05ac681014f3a2413e875b003e1ae425882dc814b004483e4077802241fa02fc1cb1685013621d88af09261bfc7d483db0d3e143c3a3403180621a04744827d0eb604dc35c40318062027402680310bba249c056404d80620134885923503f2189492387750f163e8c20c805f0f36143c428831f0ffd013601880b30046061c02681f100be029411a83511c16029c3cd82170a1e12f40b1847b00ee2b9a053c7150452117c1e240a58e7a3834107409d816602743be873d030206140de8e14809b19cc30d8fa3009a098c3be843d08ba1ea204ec04f1f45017e059834b024a08c406c8180809f02cc10682070e7a19e2018c031009e072c07b404f80be013c04e8bc71749027602f804f24a6124c91c8011229e3164271833504ba0fac76590cc80f73ea424f867080bf090c01181872446487c0fd805f243a187c5df8011244e1374157914105163d1c261917b1ad201ec3a9405f83f6008c3ac914100be45ec09e904317661b5c16f842f1cde001485f405f83f6146c17487f907de04ea02ec00d0db500c6018861f177e02b2018c0b50541008e0118c4f0062008c01280a52362008c01291b3010e46bc7ac8f55004e017c02e919d01ae46dc21b82d1086a22249808f45013a182c2ba854b11d2363422484e50afa12443208b3c813b00940e2873080bb008c01291b3004e01748da830d071646e48db82e50339017601180250d9e46ca018c023004a02948d88031233a1a3c18191b503f6185c5df91b900ba4274122902880bb008c01280270022167c04e912a8063008c0128027006201748da403183f6008c01280270c2e038c0e98bbf006246e41458d6b25c6182c16f81450a6e0412052c0231b2a029406780a7216a0b440018005206d02960798115014e008c6ca80a5061a47fc81b9205035a0b2431440a581e6029405380231b2a042c8fe411581e6029c0118d9523fa47ec02e810b8046365490086d7161e45dc03780d281e7029c0118d9523f6053487d40c18a223572053c0c1004603cc05340f9882607ac0558e4f27360f740e440f78022452a01fc03f037503d63628d4681e7004403780e78396130489340a7814e0b443b7800320b2001486840c1814e02b6168817d0ede444a053cea900460c340538023014a072c05a801100de02b48a540b585a24c2c218927b029a248c88740ad839605bc89340a780460c3421882d124f64c2c1828923219a001482a40a58542008c6ca8011040902662cf841303d62114765406f8022045c2b2806b11be0262035c40b1a6d017607181d300621dec21c878a809f10dc218929124f6248a021c0a10362017201fc4130085008e01184a9009e00fc037801100d60266357834111c901ae01f802309522a0c95d8401075e119404c83cb09f601aa04cc04f00464aec254803f00de00440328341014a0fc40c081a504f209cc08983070b4a061c15788ef075e119418e815f0c0e052c0eb8de10aaa0d72037c023009e4aec01f84a9075e1194089806f01320a14051c4c102fa43a204cc4a901e61aba037c023009e12a41d792bb08ca00fc18e8187002e134c07385310a1e10041f48113254e460c26082ba80cb4aec0c283f1259100fe011804f09520ebc95d846507d2044c2d2803f00ca02641e580f309f6029c073825d0022143c9538431033e49ec8fd92c1031a055c03740998046013c95d84a9075e16940898465007e0ac447785d711060264051816b02a216d426f856f014a030403283e9015a02d4639807c816b0b042e640ad82260a9a051c4a9075e4aec23281130022046c01881450a62053c08284870696174403e403f809e008c25483af2576119401f83cb030e044c2d280f3014e13ec07385bf1a2e029407c827901ee005c10a80650502143c12e83e9254e10c40cf927b23f64b040c6806f85d6091a01fc04f0046061c05984a9075e4aec23281130b4a220c1b980e3007e00c46f0821300de028c298848709a6005a051c3071a2e4d84061814906b9) (ReplayFast.packedGroup 6 0x490a02ec04d04da0164008816522150166026804100c2017400880190046061c763821f034a1a741568fa900b20a442878f0124a9017600c826d20ae01cc926805d086901ce00c801122a200c492d821f24b20a3c024925280c3061c00b804d01b60064136803102ca444c80491152222124c21a826f1e8a4434751816721d101360268061004647cc018923105d601cc00884ce80e7008c8f9803124621e3c8814061809a2b048284059a022453c291801700121874369404d8082013402c802323de09f476580230062034c74481a5030e004403080730dca0c12039cd4d105645046368d4280b3013402c827d1d961bbc18240598082013413e80731d962f1c98f81d90062061c2a48061057201648b54061a63e3a2413e867f173e0b9c30c86bb05ba12dc35c801700c218c41f14073809a09f40208ecb00224c7c0ec827d0062061c0b2859d014a0ae403940a58cfe2e7c88686bb053a4022039d12300b30bac26b404d80e6029c05280730062008c0cf82d12582039402681cb228d0136960803100460bac10e824b051209748a2804d0a3a016489240e581ca0a24182880b0dcd039683f81cd201d034e06986f7220e035e223844b05d62eda069c78d05d6431437380f52099029601180310082004402f83050dce1e3c37b4073808201cc06b8023030e034c9018017206e124c03384350f4e0b44985803100120e9c1f481f51cfe3ea4052825a81a710d43d386e9050a039424983a707d239fc06940e5954e410206bc011050901ce020807301ae01045e380310046067c26092c101ca0fd47d440e5a2d244a41758a7d00b1035e0398067002200c40be91111f52143c03b80a280e72f1c0118073002201ee379830480e7008c21a817d0f4e1bdc03984931f520e9c28783e90bf101ce560900c809f0e0c1c0827903ce1d52024c04f175d0106020801900824c7c0f5804923fa010498f81d90b0a01ca024c04900824c7c0ec80730b0a01ec09190b480f70104011931f03b201cc2c291ee80e700c401186e706090126020931f03b201242c291fa8093010498f8e89034a01ec01890d924220034039804922ba004488d407b83b200c401190c123e248ac82282eb000a135a02cc8e517d6141425d855f0ace01dc0f3890a8083010402c806984da3b2a02cc0d700d2016403d804100ce00c40f581210eca0394056917881cb0b449858d8f0a9e0fa45c1921481af01ec05ec2eb033e0b44960930b123902b603b8711121501a602c80692411016602c807b0ac6016403d80411d960974056920d05d6092c42792912626446458580bc815b3b2c12e8031092647ec03382eb114a02b413040bd8022456203dc041006201ec931803124322c2c0a681ef22cd01ee020805900f600c405e921b029a072c07940bd806210dc168929110aa02f40ea81d9030a09741259206817b0b7c21a8f450f76124c0188ef91582143c3db902080f700c49348031242200c4260817d03963ea48c1911b00f64572056d183014b143c03bc11718ca1eda033c27903ce061202cc067004600c40208187015a01dc0f58ecb0156393c12e826d00b247cc1758671245a2bf40e440599c9e00bc0b48187014a05f45b890f907d234f402c40a58a320bac125844510a6213c9549291125a04d41eb87c50e5211240f9872e80ef02b4011804100ee3b2c055826d034a47cc1758b0b0f3e02f48a1407b8a1e11fa03bc0ad00ce008c02081eb1d9609b45b883e90852242c03d40678082008c018922b1d960ee412e826d00cd01361758b648083010403b80a501ca01345608ffc814b01dc020826d0306069410f803101ca035c0528127077a438408f9084824f421c16490e4814b035c0728077008209b40188127077a0594052412795824012026c26d030a07641f5826d00990396020826d0306069410f80d721ae0b240b280e481af00f403bc04104da060c0d2821f004601dc91781270592450a05ec011220501de0118031008209b40c181a5043e035c05e90c52186059483b8077023f133430840bd81ae010408f812704da060c0c281d9043e05940118031034a02f428c8023244e00e48a040bd88c202f2093c041024b0044136802302ca440208fc005022b008c82140bda28e48cc2ef80bc808300c40208115023e486c90b920d2176048e28c8600822b010408f811524be1e2486e4115806248ec08a83eb02460bac28c813515b61e4c44541238062496a08fc041023e4324020811f0f1248d208fc0310926047c3c8840521a5047e01e90c6822b158c87140f3a24200448b4406983960ce403440e583fa41ea020c02323de008c9128023243e02b4175804101af008c90e40ad804600c4914407599960174416405f81ae1dac03a8e6c806300c4274803100be0b44985843124f609b4651828103ee0b7c056405f80621a3401180e5196e017c8ff91ef23f610c421a87c724f6231c3d392a9021a00ac81b405f80621a340728cb7061a008c02f80f3029a10c421a84c1039649ec3d392a9021a04546b8848f023e194c2a2822120f1047e096910c822b46348c38db7203103ce011803101ca32dc0c3868d061a03cc02f9237247648f46bc904e80bf05f402f410d801a0fac6628c6a81e712ac35d40e588620b4493d930b021a0b44985843124f605f40e5892317ad02766a2917a80f7)))) (q (q (ReplayFast.packedGroup 6 0x104c02d81d9037103f620980568187030c03f8beb022e0bcc14a80fd04ad0556061807f17d6045c3488ca305e60a5407ec2cf0611030e03f88e517d6141406183a31945030e1e780c302e2104c0b540c380fe095c1c48beb022e030c7e8407f879e045c134826b02be03f414a830900fe05c207ec68f04a6059203fc37b02be03f41e7811700fe16dc06f815702aa079464041578b6e16fc262893680ff03f404f807f022e03fc05f81171a7101fe1f4850f043610542c7858d1cde0b7c07e809f02c6052408b8d3900224ac444392f1082e43cc1e7807f1906054c0ab806c82bf03f404f81170d223824062833c81fb09ac13481170d5e03f434884a1052a0c240b88415144a14c407f40fd8d5e0f3c07e8269022e12d42b3816b12160a542bc40fd8d5e09ac13483cf022e03f40af816b0b75057e1358269022e12bc03583950aca05140b280ff05ee162c1848091190208bc03e40fd8d5e09c407e80eb097503f60b1814901fa009c1e786af04d609a412e81170b8e12bc28185011b8e05ac37083e9052a15e41848e93047a0904309815f205e0d248e8415f8d5e05240b1848f005e1b440af91d882e3045c02b8239121505ae08b868f0d0a059412982f711ca2fac28284bb0b6a17042af856715ca2d7c02b4165822e1edc737858f0a8216fc2af86af017e34e20b1c0fd0161029e47286af05aa029c0ad938f02c30c84335415985a230fc0ac415f8a1e42ac62e8f9123c614648eb415989d2475a041c1ff0fb501ee03d808281fb045c136818317d6061416c87a305ee1c0c12a40d58206035407e415783fe47720a9d1d7083e47720a8c26123dd04ce09981048203051c080414d860a402400d80ed000a4404021907881e74bf439e80f282970d6c08241358c2e3a1400d910b026a440402190790d7e402209ad113073a052c09a85e10c4609ec87d911106ea05341118248829b2f5400d414b891e124c00f91108293090c03940439d9602ac6e7841303d6010c2cf413b800a035a09bc113004d04d680491010ca64432084c031004a009a071c2670c46042407140f381e60602098c1b3030104b61db84090331049e01b8902824b05a405841238062021a084c1b30e7a14943af8dfa81e7149439e8a90816b06dc0c182a90842042472f86a91bad00fe011904c806f02d401180f30bca02d431e803f006e104c8eb83b1091e3be4168816f0a1e4c2c36e864e807f00fc2f290ab0bba17948ed919502c240c2090c6bf2061047e2609172807f02d42f29031007e1afc85540f38bca476401180b5816a03cc08d80b501e600c48d180f50169046e01891a3004a48a207cc6df00e503ce05680b481cf003c1af40ad888202b205ac0f301ce17742f285d72396046c05a850f01f102d62f291e32396177434a80d30eb61d0405a848f0c9646541bf8abe823717942ee91db0bae175407c850f0a32475c1f283e9109640c207cd1db1df2123c35d9195065e40c2079c5e523b1039e2f280e723b2179407385dd23b6472c8ef84930ca640c2073c03101ce468c01280f52451039e0738031236e009407a925a81cf039c07980f90bc603d4012849324ba09bc82d40f9892600c42f191b904de40a2079c0f301cd03d6310807281e700c42f191b1248e06ac69d808481cf17742f180312366493c82981a9068e01ca072c0011666021206dc48f0926034e8ef801f23c502ce205839480e701cc2208073015b00c41af830481530d7c63f402b806210bc226882d11d60adc7cd802b2365029e08b8011073d028e41e882103ba1ddc478928e812b01c4049819501fd020e47a8271031e12ac3848325015101ee13886b106d501ce03980230062009c041910080e701cc03d80230b4e40d203dc0730062008c8cd407380f6008c03980950146489c053921f1e02143c00882252281029e90f80252452487405192270bfa2d02051c0a3012b488c04a830481471a2c821830b03b501ce011807280f7028c018807b004647dc8cd82d1260240d40d48d4b0c8d01ee01180730d2201ea052c0232345028e018802323de468c344807b8752410a03ac07100ad01ce01891a280c31d041a78f1a80bb146413040598a1e1a5a01fc345007e03e2027c5831226135a020c74b04060402018c041022600c2024c0491c21013602e914e806301040268031206e44ec168843126024c2c48789232402395c9028d4b072e06b48ff4031809a0104027803103ea0b440e582eb2602109402e824e809f013c073804d80220132027c03100820164026806100ce01dc29880b30022045c7e88073009e072c0fa86df22a501ce08b8011023617542ec833d09420e540498e9300ae202423284670c1d018602680230022072c03d404d809a05f40119100809b0a1402680a2809f1a2442d404d830e0104030804d0062315c02780770a7601cc15d404d80c2315c0208031030e013c03b853b009a061c0308c57009e01ce01881eb01590136018804c80c3315c0f5817080bb395c8a94059809209d2026d23f0f1e4422024c4ab04fa13dc579404180b2008c90f8041009a016410f801904da00c4011805d244a48a48a09227051e0a4426181652446142c88080492441017602c81250099016602c804d04da0174030821f20a2491c920914b052201d2030c04d00b209b40208ec7034a0594885869d0092) (q (ReplayFast.packedGroup 6 0x1da016c15500aa0764058850f005a163c73782df00ae0fa4033803300aa07640aa850f005a163c73782df00ae0fa400e834b0b16014403e841311ca123c02e802680cf2b6c8eb405d95b60c5c90e4057803a00b42c78e6f05be16242c685b70b72143c02a81170e060de400b805b00ae01745f588611b8d017624781d904ba4e3c3da809f0d66034437a80b100ba02c437084d680bb01cc0ea82611076022c420402d805a16fc2e0855f0ac2015e08b8d390022371a019c07304ba062a016c155003a0ddc02e82fb0c2e39bc0a1835b01d600b43408e90805b0de41bb8055002e016c13f80c2803b016c08b801d005a035419183010fb200cc028811701fa00b408b801d00b6005c02a80b103b2035416f83230602042401983e923ae2b6c2878d730b6e16d407f859b03ca1d0425d8a28806700cc00e81171b8d00ce00e80550162016c08b802d01aa0c8c180810905be07642dc8d730a1e00cc39a853f23ae2b6c1f4805708de18ca016c01d005a01ac313806680d7015400e802703b2005c058811700d6097408c806f01ba0b5c13b86af01d6199c25d85c70a02371c317815e80df0154058806b04ba00b40a0801d016e076402d811704fe0c246dc8171047601bc08e80b280df05041e6811700de0e5433380bf0d5d01be1f48055004e005c05885c108ba0174084807923ae43cc59b815305661a6a02ec01700b60172035c02d00cf02fc5f5405d8a8201da016c0550162007405b81d900b6045c73780ff05be0c8c180850f0a7e1cec29585370212475c01687e702ae0e52016c11701fe016c7378323060214ac00e8017005a037416582770d5e03ac067402d803a0154058805b1cde0c8c1808109022e03fc29f91d70a1e0b7c1848239082d00760088067064e015402d811700ba39bc3d78565003a01ac01688df02b5007608b805d01fe016c73787af0a560b7c00b80550162019c12e81d9003a01bc0128b3702f2036440e401d8b8e024c69c80570976117413b801d00f901be08b805d01fe016c73787af0a561594287801700aa019c193839501d2056c247809080bb045c037805d00e901be0a2801700aa02c4033825d03b2016c08b806f00e234e41ca848f00d6024c25d805704ee0fa422e8467003a01e403f80250402472a03fc0b1232a46d48d1912b233a039c27340798c3601e2038c06f00aa02c402d806702320c9c12e81170af203a416b815b091e12bc28080750c2e076400b80550c5e184c038803700fe143c3db80950cc21ce42ed4095802e015403f850f0f6e0b7c0f884372522074203fc07f012302c477c80c680e3015400b80b100b60b440388f8f05be053c3db83f7236101e601b866280e302c41688f8f260221540a79195049608b2037c145002e016c033832700ee150403c876a80cf016c08b88e517d61f9c03384b700223f4461b838101c20c047378095028a066a033c011002e045c0f6806700ba170a033c8e500b6045c02b809300ce237c0388565060239ba033c11700ae239400b87e70976157c03880fe80ab016c08b80df00aa1edc07f8143027a1ebc03381e10f4628a4139935b17d5019e02a87b7022e037c07f814300b604f43d782f500de005c4858c81263e017418482730185015606f8017022e01542db81eb1216004404c810e80ab037c08b80550b7e157c0088d3880ab019c48580df027e024402a805f002e15041ca87e704e6173c07b87a280cf037c09f809100be005c2b08acf0a82019c727810a827f045c9be405581be005c08b85c10b8e01ac04980570022117469c805509762fac9aa8e8880ab045c02a80df04e61e8c0a182f100f9043e02e8e131a71037e08b81eb01561c3c7494095802e1edc737855f0f6101762df85671a7100860878020807f4114817803f208e017481a407f85a2067c7c78e0302f211e43e0404582a2487a010d1cf04c2471a00bc05b022e005c274853b00421edc02280fe802f045c03f84a50942005c04a805701be051420a4111a54e475a06fc11700fe12942508017012a015c008805b1cde30ec07f821b00fa0d2c3d740c58f6e0c8403b4017818a01fc00b82210956128425284a900b6045c06f81d903d607b40f2802700ee1d94298848108fa105402b8c850792341455f816306f204fc38181c11cde034416f834f0df636145618613086e0b449488f8f029e04441c88a6f141206a48ed4111822207420b1c1eb004e07940f681d900b60c2406e8beb04ba202416b815f8c260b447c7814fa51e0a8c0b940df8442016c4858c45082a0dec2988141029d031600d80f303d60dec62240a79d2611a4485407f91ca097435782d51ae2016c08b80a71d26242c03f83e908d239bc07f845905be04ac190850f15e60dec0ad865d0062004c8eb92b111164b0412591c8814f239435782d500b607640628013014e00c48eb87a3028639bc16f81b881b34a440ea40c591ca1abc16a8117018a006c00a817b0f460cf438182f10bae068a062cd7100b6239419380770a5214c428781d90d5e0b5408b8017017e031406f8e6f15e60e5416f830101b20d3c0ad803123ae055e879841703aa0f24231883d0cca4aa40a983d680b7016c0aac61902e9030e47284b317d501fe05f81171d2601c432e935f06f61f4a02dc05b02c605248eb405b80fe0f3c0aa89090186059416f816b022e) (ReplayFast.packedGroup 6 0x173c24d859906b6110c3a2862b041101060c38017006600a400083188077078c09840359f52477a000c0010041007e2f081b705260e94306400181620004019861701e60bec00f8035030a0e3c01d804f0d1a35c43ea80a10081013e07982fb003e386497e838f0e26061412e8033078e013c24d80150206051c26e809b014214341e1404fa43a48ec91b923d246a1bfc0474035800200d201dc53d0a1e14fc90e923b1f5248d201ac1d901e6004c0a6804f00a214fc01d803480a30bec0a58744809f0764318862d1026082401ac4ff2471007e97e80f30c2e1a0400f875b04fa12c49c286b90e861de438b4001802631fc00080b1079e03cc01d81eb006600d40a6403b85f6185c3be936b041218b433a87450a6e004c21e403581da42fc821808324450006058803500020fac07986170026053401d8a491582107c82a403b98e64daa000c0330076487c0198053244a032c9108d71091e02c41c79227030a0974000403b806600d40589043263e48940798e19244200ec00a914105ca489c34382968077488c041803a806b00cc01a8017217d00d600b803507d202c40278e192195013e4258ff8806b2f4400b90cf006a02c486484931ff2386432990ca806b35c4065848f2196194c7fc4021806a465401080552155008602791d9006a465401991cb001a01448ef8493004217248eb4051803e123c3ad86810066472c00691d91d1209f498f86b903d208dc02c8060809f00d48ca803323961a3427491d700aa00fe0b690aa806b00cc8e5803f23b213a46b891d7091e00d4025c25f008b18fc8ef403f8066472c38d803f23ae036c30b836c807f00cc8e5871b007e034c247801721560fac18b403f8066472c12f8493006b0a9400b90aa806700cc0588023006a00de2d39030806b008c01980b1232900ce627802d0062005c09090aa805b00d4016838f016a03cc2578033041202bc1d64035802a0ec420483af005a0e3c05a83cb005a00d40d981b50b9e0ec415483e70c2e16dc2f28013032e020439b8132806b0ec40c0862f041203ca019c0f305f6102446f853702021dfc05087450c620612016c1bb071e0f9c019802d1c3200540e9801303b23cec8288ff920b2415482784dd20220864804848b123e130c20f803514e500b6019838f07ce00a401680150376404401b803b8026053201bc037207240fc3b88ff6806f00dc82e8ffd0ee2419a01bc03720e641843b89002806f0b9401b906f20be3ffc3eb888b107607fc20f803a805b00cc016868120ad00ee036842700762e8201bc28d0986380c060403383760f9c01986bf218d00ce0dd8033006e386400981d909fe053201bc1bb00660b4421b930b1112004c09a842707d20ec41d68501079611ac9cd81d9174100ce35f90cc805b06ec30b80f305f6004c09a802d08620b4421b888d111200dc0199054806f107c719850f0e961d9c0ff864880670734866402d80260e3c30b938501e60bec09683e7026a48e4168930b174207640c2818104ba069491e923b01ca48da014c68f005a4dd401485e50532038c058402d848601cc17e8d770162005c484825d025200b48c990a90b2228ba016c037147e0bf46bb80b114ee477c06491d7005a005c484873104ba0fac85680330e9a14bc35240338d1e185c3a48743006618cc1aa823b0b7900de51f82fd1aee02c400b8a7723be03248eb890904ba185c01f80b10252464c8548a2f03ba00dc1f98820805b28fc17e8d77016229dc00b890904ba0324121861707d201cc8eb91df025200fc8c990a9145e077401b88210a1e1f3c0258107005900fe05881290192475c484825d0d1e0bf401b850f0e9200b43a68107007e03bc85681dd18e2028a01fc493121a1a9201bc0b102524ac444292cf006e28bc85685a9215100de05880ef0b52464a019c6390c6a119c717402d85fa040a014cd0f0d1e4dd4484873105fa185c093802d0eba00cc2f480290a6e1d2c10181048067008c17e87310d1e4dd43758f2b0a1e03248eb85b323b100b607d86eb0e85008600b90ab001a00848f180c9102614fc30f91c90d42477c98f8681009e18c45224021802e42ac00680d72392006410f826d23be47840c1849302ba0694899816720620d8c8ed401d80e6472200bc05b003a3a4c053802d00a2005c5f580331cde04bc04b802106f22182010c017003a3a4c08b8033014e016c0168e6f025e025c00887ae802f0144016801d014e242c749805b00ae15841ca858f1cde3884095837b002e218404b4017822e00b402d8057003a029c028890b0ac20e542c78e6f02561c0c1bd80551c420c8413f82df0a6a3a4c22880170a1e09741f480b10d5e034424784b90d5a07040108ad500fe0c5c022402181a202c401b807f062e008401f81a900e62904130914280a31f9c0288057805a016c0624051802e0074016890b080e1c32016c055002e0074485802d0a7e143c1f48051091e02c404880250221014602a805b003a029c485802d0ac214dc1ca80e900a21f9c0b0815a80a300744858055005a029c2b08537072a1f9c02d80e91ab23112016c11701fe00b4019c01d014e242c74988e517d61f9c2b38395028a050404b838926bd00b601687b705f60bd400e8e9300aa016c019830904fe09041954033803a1e5a016c11701fe195c00ec05b003a0ddc01687b705f6))) (q (ReplayFast.packedGroup 6 0x406201bc013008500ce018801722e6001c018802d0066476200fc02d0062385c00f400f801e40da016c02d006210d401a8ac1206203b46a94035800e2a9c828402d80be3aa482186bf217d002621a8031205200246a9402b80320142014c07323c1009e000905a804b0ad48f140218de202c200fc00700524762005c0070162416c0169018800f001c0a4800b024a004c09b80068017002c00dc0372329002e0898007800e006c00e800b006202f48f1400b8036002c00380572452468c07a91ca8037006c81b800b001f2b048f7400b801e002c44180070042008c8ef91e3003e03348554021803a003e092800b8016006c8ce9037000e0d1435f90b48017008c8e484a90b3e008c00391e3073a0124818813b2155001e62780071b2a13a4005863f0c2e1a34003800100424e14007920523fe480c18c82c715160212007c001000e070c0078001000e00840768c7e804300c408f801c8017003c30b868d000e3a14456802103d602ac72781c9047e18dc206801d0016145c05d402180621b8c274803123ae00841f585b10055008601890aa801f003c00591ef1b2a001a007c015000e00c48e54007801e009405880072395003e00380b1004e464c0108072800f02c40078035000e01cc8ca40358506003e0588025001e0562015c00700390086008800a80370054005c0070026002c0159079001600ac00d8021000e00d413284e9217e434c07680d6806b002c015801b0042001c01a80ed00c642fa01ac00b00564244174804d003602e42f984eb219a03c4868402b8036017c010401b8016008400d802b217e13048488d29005f02f4869402b800e00840098043000e006c0099101005600bc0108007009a0ba43838ced244620143ea8a9f0a3e48a2017c01722f500ae010801b0132487200dc5f1000d002e01e80070016006c026802b071e489c1ab8d2522f500ae0058007071e002c00380b10036489c912804d0196488428984c1097a0272010c0b1000d006e627800b8016001c05e80b080171afc82d4007809a002c00d8021000e0c12010c1230062009c8dd8059236a3c0473f853b22de016c073806b0802468a00dc00b0042002c855801b232a018401582652396003406b402ba156018400d803b2329006e2b982eb00c1002e00d91d700164654015802f22e642ac01a800d00aa472a01ac00100c900be017868d19da478c9548034805f23bc01f91ca8057006c0059195002e047a005c01b02d200ac073800b2396007c855402b803640c400d804d00560a348f0802f0c42478a017c01b08ae208402588ad05fe476a015c45710a60f4c59a804523c5006e0268031003600ac003805b00cd001e01880e7000e0452015c0310056039c024402b8062006c814802f009a0a2402e83d3236a46ec346802b0091006e0268289006201ac001842f00ba223c43c88531016006c22991af213a46ec024868d0219006e018806d004a46dc00d91b480db496c00d925680d700c40738023035e0122032c0d723c5018e1fe84a900ca10441a08d16809b4044026915111062b048a0404da022018c8a7804d226600c4296912a809b018c8a7804d229213a400991550e46439a031d01100c644cc05885e500d64204002897101ae4552035c04d2292018c89983130be24502031d011009a4524018812322560ccc8aa406189d2478a02ac0bd189e478a026c04d00aa44cc05880bd09824554000912680ab00c415e912a809b0134899806b0062039c63f404d809a004c873404da2a6013402a85a52281015602a80ad2265015e073830480ab07fc0768139089602348934049814a465200dc049003601544418c7f01ce468c00b81ae80ab220c024801b00ae475c0398055051208740308d25088246f2030d1a5004a48aa02ac05723ae01548ae80f91f86456a02bc0490161006e02480570036182c030807b00390186364802680af004c7e180610c16015c007806300e60ba42128c7f2479018e305807b239244cc1ab91e080af4654039806d2262018c02b406d85120ba4126806390a6039c217406180f6182c44180612336464c1748fc3084a46aa030c8832396009434184ab15e61c2403184d100c2151a035c0232281019e00b860a80c712247558f8c80c312940318cc28067475c28d803280ab015438c405d89ce01ca02dc4c700e50166547807280af334403940558062475a029c8f515c608ac05840518f22477a027c00122e5011e24784ac808345dc35a91fa807745cc01d84c1239100d601a88fe8077044c13691d9030a14740ec8ea507aa041c2478ac6806b0fa401a91cb07d642ac765825d04da11cc8e440358e36062495d83b103b2476424783d4805300a48eb801722e6146c00f8035239500ce00f91cb006a00a60148b6f232900a600b802922e5007e17091d9003e3aa40b791d6805300848eb844102de472a010c05f232a00848ec8ea90d86472a010c05f232a011c22091ca803f005c8b94001809e00840278001008200ec01980290c2e178405880170df2007c37491ef216a47ec1f5838724050106027803b0052000402080cb23f9007e01d81b70066204c746801e809f013c01280312051013e56080330e36046a01dc03b008300cc38d80210062021c012811b015246ba010c0290042472201dc0410a7e1d4c40983f9016200ec97e80f30026) (q (ReplayFast.packedGroup 4 0x4242002c0070006003c00290bf1b2a434c864802d07c2431a002c0070006003c01890ab00424344864801500a6420448390ce8007001c016801300060014005923523fa0fac828884b04224902005c00500060034009802d001647ec010801500a648f48a4815d2475002e001800d07d6002c00b83870021005e002800b00a6002c00183eb000a0034136884b070e324492640118032415a005c00307d6004c00b8b71240d00160038003002600b401891d723b200ac00e4003800e004c01680310016475c8ec801d2062001400f80291b2a478c28c8039226600440038031001640c400291cb002600748ec802d23ae43cc041800323ba049c8f1401f8016004c10f801c8017002c00f80250d7e410a012cd95060a0014003905b07c2414200fc02d0d7e413a009c025007a007c016803123ae472c677804f00250096003803123b2007e121800a802f001c01691fb23fa00048bb80410f7a011a001c0030111002e35f8007005a413c81b9051002e410c67782b50015005e016904f000e0fac828800d070e415c5b8833506fa416a009c007006200948ec400f800e004c0078435006a010c90f4013802600ca007c0330026010c034800f004e005c00f8b6f098210ec8bd918723164a7c564400f806600dc00740279d9609742608473004e) (ReplayFast.packedGroup 2 0x18023000e000c000833f236200248d14003800202c400d4001800e00b40078003218e432400290b50016433c00890d30002424428d8cef001900460038003001e002c86790c9000a42d401690c7056a1464006cfa9217d002e0078003000a42d40178007001e000c00290b5219200b486387bf0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38466 : (runProg 6 (evenMask 217) (s38466,get4 s38466 0) p38466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s38466 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R Z6728 u68 68),(R u1 Z7 1)⟩,⟨Z1167,Z4745,(R (R Z7701 u35 35) u99 99),Z1167⟩,⟨Z1957,Z5178,Z1957,Z1957⟩,⟨Z2664,Z5704,Z2664,Z2664⟩⟩,⟨⟨Z354,Z3658,(R (R Z6923 u35 35) u99 99),Z354⟩,⟨Z1360,Z4900,Z1360,Z1360⟩,⟨Z2115,Z5276,Z2115,Z2115⟩,⟨(R u113 Z2924 113),Z5848,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z668 u69 69),Z3829,(R (R Z7128 u35 35) u99 99),(R Z668 u69 69)⟩,⟨(R Z1514 u85 85),Z4985,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2279 112),Z5375,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3068,Z6128,Z3068,Z3068⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4207,Z7452,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1648 96),Z5074,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),Z5544,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3254,Z6442,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z159,Z3495,(R Z6792 u68 68),Z159⟩,⟨(R u32 Z1209 32),Z4773,(R (R Z7735 u35 35) u99 99),(R u32 Z1209 32)⟩,⟨Z1997,Z5197,Z1997,Z1997⟩,⟨(R u118 Z2763 118),Z5733,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3683,Z6956,(R u74 Z504 74)⟩,⟨Z1401,Z4923,Z1401,Z1401⟩,⟨(R u74 Z2166 74),Z5303,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2968 u50 50) u57 57),Z5930,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z715 74),Z3861,Z7171,(R u74 Z715 74)⟩,⟨(R u96 Z1546 96),Z5007,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2317,Z5401,Z2317,Z2317⟩,⟨Z3115,Z6288,Z3115,Z3115⟩⟩,⟨⟨Z980,Z4379,Z7520,Z980⟩,⟨Z1730,Z5100,Z1730,Z1730⟩,⟨(R u48 Z2458 48),Z5571,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3317,(R (R Z6535 u35 35) u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z266,Z3528,(R Z6836 u68 68),Z266⟩,⟨(R u96 Z1247 96),Z4805,(R (R Z7776 u35 35) u99 99),(R u96 Z1247 96)⟩,⟨Z2027,Z5225,Z2027,Z2027⟩,⟨Z2796,Z5770,Z2796,Z2796⟩⟩,⟨⟨Z545,Z3719,Z6993,Z545⟩,⟨(R u32 Z1425 32),Z4939,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2202,Z5334,Z2202,Z2202⟩,⟨Z2999,(R Z6014 u68 68),Z2999,Z2999⟩⟩,⟨⟨Z763,Z3879,(R (R Z7353 u35 35) u99 99),Z763⟩,⟨(R u32 Z1579 32),Z5033,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,Z5453,Z2342,Z2342⟩,⟨Z3152,Z6328,Z3152,Z3152⟩⟩,⟨⟨(R Z1036 u68 68),Z4523,Z7550,(R Z1036 u68 68)⟩,⟨Z1858,Z5134,Z1858,Z1858⟩,⟨(R u112 Z2478 112),Z5616,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3339,(R (R Z6594 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z308,Z3589,(R Z6861 u68 68),Z308⟩,⟨(R Z1328 u10 10),Z4862,Z7801,(R Z1328 u10 10)⟩,⟨(R u112 Z2064 112),Z5259,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2835,Z5813,Z2835,Z2835⟩⟩,⟨⟨(R Z616 u68 68),Z3771,Z7034,(R Z616 u68 68)⟩,⟨(R u21 Z1475 21),Z4960,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2241 u99 99),Z5357,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3035,Z6062,Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4027,Z7379,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1628 32),Z5057,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z5521,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u118 Z3201 118),Z6380,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z1133,Z4647,(R (R Z7603 u35 35) u99 99),Z1133⟩,⟨(R Z1918 u97 97),Z5153,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2605 113),Z5668,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3394,Z6692,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3452,(R (R (R Z6739 u35 35) u68 68) u99 99),(R u1 Z39 1)⟩,⟨Z1192,Z4754,Z7705,Z1192⟩,⟨(R u118 Z1962 118),Z5183,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2674,Z5710,Z2674,Z2674⟩⟩,⟨⟨Z375,Z3665,Z6932,Z375⟩,⟨Z1374,Z4905,Z1374,Z1374⟩,⟨(R (R Z2133 u73 73) u97 97),Z5287,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2933 113),Z5857,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z679,Z3842,(R (R Z7137 u35 35) u99 99),Z679⟩,⟨(R Z1518 u85 85),Z4994,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u112 Z2286 112),Z5379,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3077,Z6138,Z3077,Z3077⟩⟩,⟨⟨Z941,Z4223,(R (R Z7457 u35 35) u99 99),Z941⟩,⟨(R u96 Z1652 96),Z5078,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z5548,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,(R (R Z6498 u35 35) u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3501,(R (R (R Z6797 u35 35) u68 68) u99 99),(R Z163 u3 3)⟩,⟨(R u32 Z1218 32),Z4778,(R (R Z7740 u35 35) u99 99),(R u32 Z1218 32)⟩,⟨Z2001,Z5201,Z2001,Z2001⟩,⟨(R u118 Z2770 118),Z5744,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3699,Z6961,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1407,Z4927,Z1407,Z1407⟩,⟨(R u74 Z2171 74),Z5308,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2976,(R Z5954 u68 68),Z2976,Z2976⟩⟩,⟨⟨Z736,Z3867,Z7304,Z736⟩,⟨(R u96 Z1557 96),Z5015,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2328,Z5405,Z2328,Z2328⟩,⟨(R (R Z3130 u53 53) u57 57),Z6298,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z992,Z4403,Z7528,Z992⟩,⟨Z1749,Z5107,Z1749,Z1749⟩,⟨(R u48 Z2463 48),Z5579,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3321,Z6556,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3540,(R Z6842 u68 68),(R Z270 u5 5)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4817,(R (R Z7781 u35 35) u99 99),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2032 48),Z5234,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z5775,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u67 Z555 67),Z3741,(R (R Z7002 u35 35) u99 99),(R u67 Z555 67)⟩,⟨(R u32 Z1432 32),Z4943,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2214 u35 35),Z5339,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3018,(R Z6022 u68 68),Z3018,Z3018⟩⟩,⟨⟨Z769,Z3883,(R (R Z7362 u35 35) u99 99),Z769⟩,⟨(R u96 Z1599 96),Z5038,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,Z5466,Z2348,Z2348⟩,⟨Z3156,Z6346,Z3156,Z3156⟩⟩,⟨⟨(R Z1040 u68 68),Z4543,(R (R Z7579 u35 35) u99 99),(R Z1040 u68 68)⟩,⟨(R (R Z1868 u68 68) u99 99),Z5139,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u112 Z2482 112),Z5642,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3357,Z6604,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3616,(R Z6866 u68 68),(R (R Z321 u3 3) u5 5)⟩,⟨(R u74 Z1336 74),Z4866,Z7816,(R u74 Z1336 74)⟩,⟨(R u112 Z2071 112),Z5264,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2839,Z5826,Z2839,Z2839⟩⟩,⟨⟨Z628,Z3794,(R (R Z7073 u35 35) u99 99),Z628⟩,⟨(R u21 Z1483 21),Z4969,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2248 48),Z5361,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3042,Z6074,Z3042,Z3042⟩⟩,⟨⟨Z883,Z4079,Z7396,Z883⟩,⟨(R u32 Z1633 32),Z5061,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z5526,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3222,Z6406,Z3222,Z3222⟩⟩,⟨⟨(R u118 Z1139 118),Z4683,Z7616,(R u118 Z1139 118)⟩,⟨Z1924,Z5157,Z1924,Z1924⟩,⟨(R Z2626 u99 99),Z5679,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3424,Z6708,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3458,(R (R (R Z6770 u35 35) u68 68) u99 99),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1196 u85 85),Z4761,Z7711,(R Z1196 u85 85)⟩,⟨Z1968,Z5188,Z1968,Z1968⟩,⟨(R Z2678 u114 114),Z5714,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z382,Z3671,(R (R Z6937 u35 35) u99 99),Z382⟩,⟨Z1380,Z4911,Z1380,Z1380⟩,⟨Z2142,Z5293,Z2142,Z2142⟩,⟨(R u113 Z2939 113),Z5865,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u10 10),Z3853,(R (R Z7142 u35 35) u99 99),(R Z694 u10 10)⟩,⟨(R u32 Z1522 32),Z4999,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2302,Z5390,Z2302,Z2302⟩,⟨Z3092,Z6160,Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4243,Z7468,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1656 96),Z5083,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z5560,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6512,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z258,Z3514,(R (R (R Z6809 u35 35) u68 68) u99 99),Z258⟩,⟨(R u96 Z1232 96),Z4789,Z7753,(R u96 Z1232 96)⟩,⟨Z2007,Z5205,Z2007,Z2007⟩,⟨(R u118 Z2780 118),Z5748,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z519,Z3706,Z6970,Z519⟩,⟨Z1411,Z4931,Z1411,Z1411⟩,⟨(R u74 Z2178 74),Z5317,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2985,(R Z5978 u68 68),Z2985,Z2985⟩⟩,⟨⟨Z740,Z3871,Z7318,Z740⟩,⟨(R u96 Z1561 96),Z5019,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,Z5414,Z2334,Z2334⟩,⟨Z3138,Z6310,Z3138,Z3138⟩⟩,⟨⟨Z1014,Z4471,(R (R Z7532 u35 35) u99 99),Z1014⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5113,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2469 48),Z5585,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3325,(R (R Z6572 u35 35) u99 99),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z289,Z3559,(R (R (R Z6849 u35 35) u68 68) u99 99),Z289⟩,⟨Z1284,Z4837,(R (R Z7786 u35 35) u99 99),Z1284⟩,⟨(R u48 Z2041 48),Z5248,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2821,Z5784,Z2821,Z2821⟩⟩,⟨⟨(R Z561 u73 73),Z3760,(R (R Z7007 u35 35) u99 99),(R Z561 u73 73)⟩,⟨(R u96 Z1446 96),Z4947,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2227,Z5345,Z2227,Z2227⟩,⟨Z3026,Z6042,Z3026,Z3026⟩⟩,⟨⟨Z773,Z3975,(R (R Z7367 u35 35) u99 99),Z773⟩,⟨(R u96 Z1603 96),Z5043,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z5473,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3179 u54 54),Z6362,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4563,Z7591,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1873,Z5144,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z5653,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3380,Z6626,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3620,(R Z6871 u68 68),(R u67 Z331 67)⟩,⟨(R u74 Z1343 74),Z4875,Z7829,(R u74 Z1343 74)⟩,⟨Z2083,Z5268,Z2083,Z2083⟩,⟨(R Z2866 u54 54),Z5833,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3821,Z7097,(R (R Z643 u5 5) u9 9)⟩,⟨Z1489,Z4973,Z1489,Z1489⟩,⟨(R u48 Z2255 48),Z5366,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3046,Z6094,Z3046,Z3046⟩⟩,⟨⟨Z900,Z4123,Z7409,Z900⟩,⟨(R u32 Z1639 32),Z5065,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2390 112),Z5534,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3235,(R (R Z6416 u35 35) u99 99),Z3235,Z3235⟩⟩,⟨⟨Z1148,Z4711,Z7689,Z1148⟩,⟨Z1946,Z5166,Z1946,Z1946⟩,⟨Z2647,Z5686,Z2647,Z2647⟩,⟨Z3430,(R Z6715 u68 68),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3467,(R (R (R Z6784 u35 35) u68 68) u99 99),Z152⟩,⟨(R Z1200 u85 85),Z4766,Z7717,(R Z1200 u85 85)⟩,⟨Z1977,Z5193,Z1977,Z1977⟩,⟨(R u118 (R u113 Z2713 113) 118),Z5724,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z405 u68 68),Z3677,Z6948,(R Z405 u68 68)⟩,⟨Z1397,Z4916,Z1397,Z1397⟩,⟨(R Z2159 u10 10),Z5298,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2959,Z5871,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z703 74),Z3857,Z7149,(R u74 Z703 74)⟩,⟨(R u32 Z1532 32),Z5003,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,Z5395,Z2312,Z2312⟩,⟨Z3104,Z6244,Z3104,Z3104⟩⟩,⟨⟨Z969,Z4299,Z7497,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5088,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u112 Z2436 112),Z5565,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6530,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3521,(R Z6831 u68 68),Z262⟩,⟨(R u96 Z1241 96),Z4796,(R (R Z7772 u35 35) u99 99),(R u96 Z1241 96)⟩,⟨Z2023,Z5212,Z2023,Z2023⟩,⟨(R u118 (R Z2785 u114 114) 118),Z5765,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3712,Z6985,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1418 32),Z4935,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2182 74),Z5329,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2994 u114 114),(R Z5998 u68 68),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z748,Z3875,Z7343,Z748⟩,⟨(R u32 Z1575 32),Z5029,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2338,Z5423,Z2338,Z2338⟩,⟨Z3144,(R (R Z6316 u35 35) u99 99),Z3144,Z3144⟩⟩,⟨⟨Z1022,Z4507,(R (R Z7537 u35 35) u99 99),Z1022⟩,⟨(R Z1840 u35 35),Z5128,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2474 112),Z5603,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3331,(R (R Z6580 u35 35) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3566,(R (R (R Z6854 u35 35) u68 68) u99 99),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4848,(R (R Z7794 u35 35) u99 99),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2048 48),Z5253,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2829,Z5788,Z2829,Z2829⟩⟩,⟨⟨Z590,Z3764,Z7015,Z590⟩,⟨(R u96 Z1456 96),Z4951,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2237 u99 99),Z5351,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3031,Z6048,Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4003,Z7374,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1607 96),Z5052,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z5507,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3184 u54 54),(R (R Z6367 u35 35) u99 99),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1095,Z4619,(R (R Z7598 u35 35) u99 99),Z1095⟩,⟨Z1899,Z5149,Z1899,Z1899⟩,⟨(R u113 Z2515 113),Z5662,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3388,Z6650,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3641,(R (R Z6892 u35 35) u99 99),(R u67 Z344 67)⟩,⟨(R u74 Z1350 74),Z4885,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5272,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u118 Z2878 118),Z5839,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z654,Z3825,Z7118,Z654⟩,⟨Z1505,Z4978,Z1505,Z1505⟩,⟨(R u112 Z2269 112),Z5370,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3050,Z6112,Z3050,Z3050⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4175,Z7437,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z5069,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z5540,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3250,Z6428,Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1160 21),Z4737,Z7696,(R u21 Z1160 21)⟩,⟨(R u118 Z1953 118),Z5172,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2659,Z5692,Z2659,Z2659⟩,⟨Z3436,(R (R (R Z6722 u35 35) u68 68) u99 99),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z3446,(R Z6729 u68 68),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1173,Z4749,(R (R Z7702 u35 35) u99 99),Z1173⟩,⟨(R u118 Z1958 118),Z5179,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2671,Z5705,Z2671,Z2671⟩⟩,⟨⟨Z359,Z3660,Z6924,Z359⟩,⟨Z1363,Z4902,Z1363,Z1363⟩,⟨Z2121,Z5277,Z2121,Z2121⟩,⟨(R u113 Z2927 113),Z5849,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3830,Z7130,(R (R Z669 u69 69) u73 73)⟩,⟨Z1515,Z4991,Z1515,Z1515⟩,⟨(R u112 Z2280 112),Z5376,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3073,Z6130,Z3073,Z3073⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4211,(R (R Z7453 u35 35) u99 99),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1649 96),Z5075,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z5545,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3255,Z6444,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z160,Z3496,(R Z6793 u68 68),Z160⟩,⟨(R u32 Z1210 32),Z4774,(R (R Z7737 u35 35) u99 99),(R u32 Z1210 32)⟩,⟨(R Z1998 u35 35),Z5198,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u118 Z2764 118),Z5737,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3684,Z6957,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1402,Z4924,Z1402,Z1402⟩,⟨Z2167,Z5304,Z2167,Z2167⟩,⟨(R (R Z2970 u50 50) u57 57),Z5942,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z721,Z3863,Z7172,Z721⟩,⟨(R u96 Z1547 96),Z5012,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2318,Z5402,Z2318,Z2318⟩,⟨Z3121,Z6290,Z3121,Z3121⟩⟩,⟨⟨(R Z984 u81 81),Z4383,(R (R Z7522 u35 35) u99 99),(R Z984 u81 81)⟩,⟨(R Z1735 u50 50),Z5104,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2460 48),Z5574,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3318,(R (R Z6536 u35 35) u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z267,Z3530,(R (R (R Z6839 u35 35) u68 68) u99 99),Z267⟩,⟨Z1254,Z4807,(R (R Z7778 u35 35) u99 99),Z1254⟩,⟨(R Z2028 u99 99),Z5227,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2797,Z5771,Z2797,Z2797⟩⟩,⟨⟨(R u67 Z546 67),Z3721,Z6999,(R u67 Z546 67)⟩,⟨(R u32 Z1426 32),Z4940,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z5336,Z2205,Z2205⟩,⟨Z3005,(R Z6016 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z764,Z3880,Z7355,Z764⟩,⟨(R u32 Z1580 32),Z5034,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,Z5454,Z2343,Z2343⟩,⟨Z3153,Z6336,Z3153,Z3153⟩⟩,⟨⟨Z1037,Z4527,Z7551,Z1037⟩,⟨(R Z1865 u99 99),Z5136,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2479 112),Z5624,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3341,(R (R Z6596 u35 35) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z309,Z3613,(R Z6862 u68 68),Z309⟩,⟨(R Z1330 u10 10),Z4863,Z7802,(R Z1330 u10 10)⟩,⟨(R u112 Z2065 112),Z5260,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2836,Z5815,Z2836,Z2836⟩⟩,⟨⟨Z618,Z3773,Z7035,Z618⟩,⟨Z1476,Z4966,Z1476,Z1476⟩,⟨Z2242,Z5358,Z2242,Z2242⟩,⟨Z3037,Z6064,Z3037,Z3037⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4031,Z7380,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1629 32),Z5058,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z5522,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u118 Z3202 118),Z6390,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u118 Z1134 118),Z4659,(R (R Z7604 u35 35) u99 99),(R u118 Z1134 118)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5154,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2612 113),Z5669,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3395,Z6696,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3454,(R Z6742 u68 68),(R u1 Z41 1)⟩,⟨Z1193,Z4757,Z7706,Z1193⟩,⟨Z1963,Z5184,Z1963,Z1963⟩,⟨(R Z2675 u114 114),Z5711,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z377,Z3666,Z6933,Z377⟩,⟨Z1375,Z4907,Z1375,Z1375⟩,⟨(R (R Z2134 u73 73) u97 97),Z5290,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2934 113),Z5858,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z680,Z3847,(R (R Z7138 u35 35) u99 99),Z680⟩,⟨Z1519,Z4995,Z1519,Z1519⟩,⟨(R u112 Z2287 112),Z5380,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3078,Z6142,Z3078,Z3078⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4227,(R (R Z7458 u35 35) u99 99),(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1653 96),Z5080,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z5549,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,(R (R Z6499 u35 35) u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3503,(R Z6799 u68 68),(R Z164 u3 3)⟩,⟨(R u32 Z1219 32),Z4779,Z7747,(R u32 Z1219 32)⟩,⟨(R Z2002 u35 35),Z5202,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u118 Z2774 118),Z5745,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3701,(R (R Z6962 u35 35) u99 99),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1408,Z4928,Z1408,Z1408⟩,⟨(R u74 Z2172 74),Z5309,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2979,(R Z5958 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z737,Z3868,(R (R Z7311 u35 35) u99 99),Z737⟩,⟨(R u96 Z1558 96),Z5016,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2331,Z5406,Z2331,Z2331⟩,⟨(R (R Z3131 u53 53) u57 57),Z6300,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z993,Z4407,Z7529,Z993⟩,⟨(R (R Z1760 u66 66) u97 97),Z5108,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2465 48),Z5580,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3322,Z6560,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3553,(R Z6846 u68 68),(R Z272 u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4818,(R (R Z7783 u35 35) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2035 48),Z5237,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2818,Z5776,Z2818,Z2818⟩⟩,⟨⟨(R u67 Z556 67),Z3756,(R (R Z7003 u35 35) u99 99),(R u67 Z556 67)⟩,⟨(R u96 Z1440 96),Z4944,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2215 u35 35),Z5340,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6024 u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z770,Z3884,(R (R Z7363 u35 35) u99 99),Z770⟩,⟨(R u96 Z1600 96),Z5040,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),Z5467,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3157,Z6348,Z3157,Z3157⟩⟩,⟨⟨(R Z1041 u68 68),Z4547,(R (R Z7588 u35 35) u99 99),(R Z1041 u68 68)⟩,⟨(R (R Z1869 u68 68) u99 99),Z5140,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u112 Z2483 112),Z5646,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3372,Z6608,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3617,(R Z6867 u68 68),(R (R Z322 u3 3) u5 5)⟩,⟨(R u74 Z1339 74),Z4867,Z7817,(R u74 Z1339 74)⟩,⟨(R u112 Z2073 112),Z5265,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2840,Z5827,Z2840,Z2840⟩⟩,⟨⟨Z634,Z3799,Z7075,Z634⟩,⟨(R u21 Z1484 21),Z4970,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2249 48),Z5362,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3043,Z6076,Z3043,Z3043⟩⟩,⟨⟨Z894,Z4091,Z7397,Z894⟩,⟨(R u32 Z1635 32),Z5062,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2387 112),Z5529,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3223,Z6408,Z3223,Z3223⟩⟩,⟨⟨(R u118 Z1140 118),Z4691,Z7619,(R u118 Z1140 118)⟩,⟨Z1931,Z5160,Z1931,Z1931⟩,⟨Z2628,Z5680,Z2628,Z2628⟩,⟨Z3425,Z6710,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3460,(R Z6772 u68 68),(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1197 u85 85),Z4762,Z7712,(R Z1197 u85 85)⟩,⟨(R u118 Z1969 118),Z5189,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2680 u114 114),Z5715,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z383,Z3672,Z6939,Z383⟩,⟨Z1381,Z4913,Z1381,Z1381⟩,⟨Z2144,Z5294,Z2144,Z2144⟩,⟨Z2942,Z5867,Z2942,Z2942⟩⟩,⟨⟨Z695,Z3854,(R (R Z7143 u35 35) u99 99),Z695⟩,⟨(R u32 Z1523 32),Z5000,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2305,Z5391,Z2305,Z2305⟩,⟨Z3100,Z6164,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4251,Z7491,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1657 96),Z5085,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z5562,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6520,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z259,Z3515,(R Z6814 u68 68),Z259⟩,⟨(R u96 Z1235 96),Z4791,Z7768,(R u96 Z1235 96)⟩,⟨Z2017,Z5206,Z2017,Z2017⟩,⟨(R u118 (R Z2781 u114 114) 118),Z5751,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z522,Z3707,Z6982,Z522⟩,⟨Z1412,Z4932,Z1412,Z1412⟩,⟨Z2179,Z5319,Z2179,Z2179⟩,⟨Z2988,(R Z5990 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z741,Z3872,(R (R Z7323 u35 35) u99 99),Z741⟩,⟨Z1572,Z5020,Z1572,Z1572⟩,⟨Z2335,Z5416,Z2335,Z2335⟩,⟨Z3140,Z6311,Z3140,Z3140⟩⟩,⟨⟨Z1016,Z4487,(R (R Z7533 u35 35) u99 99),Z1016⟩,⟨Z1818,Z5116,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z5586,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3326,(R (R Z6574 u35 35) u99 99),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z293,Z3560,(R (R (R Z6850 u35 35) u68 68) u99 99),Z293⟩,⟨Z1287,Z4839,(R (R Z7791 u35 35) u99 99),Z1287⟩,⟨(R u48 Z2044 48),Z5250,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2822,Z5785,Z2822,Z2822⟩⟩,⟨⟨Z565,Z3761,(R (R Z7008 u35 35) u99 99),Z565⟩,⟨(R u96 Z1450 96),Z4948,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2228,Z5346,Z2228,Z2228⟩,⟨Z3028,Z6043,Z3028,Z3028⟩⟩,⟨⟨Z774,Z3979,(R (R Z7368 u35 35) u99 99),Z774⟩,⟨(R u96 Z1604 96),Z5044,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z5484,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3180 u54 54),Z6364,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4575,Z7593,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1894 u5 5) u53 53),Z5145,(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z5655,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3384,Z6628,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3632,(R Z6879 u68 68),(R u67 Z332 67)⟩,⟨(R u74 Z1347 74),Z4877,Z7832,(R u74 Z1347 74)⟩,⟨Z2084,Z5269,Z2084,Z2084⟩,⟨(R u118 Z2867 118),Z5834,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3822,(R (R Z7098 u35 35) u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨Z1498,Z4974,Z1498,Z1498⟩,⟨(R u48 Z2259 48),Z5367,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3047,Z6096,Z3047,Z3047⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4147,(R (R Z7414 u35 35) u99 99),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1640 32),Z5066,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2401,Z5537,Z2401,Z2401⟩,⟨Z3236,Z6418,Z3236,Z3236⟩⟩,⟨⟨(R u21 Z1149 21),Z4727,Z7690,(R u21 Z1149 21)⟩,⟨(R Z1948 u54 54),Z5167,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2648,Z5687,Z2648,Z2648⟩,⟨Z3432,(R Z6717 u68 68),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3488,(R Z6786 u68 68),Z153⟩,⟨Z1201,Z4768,Z7731,Z1201⟩,⟨Z1981,Z5194,Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z5727,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3679,Z6949,(R u74 Z497 74)⟩,⟨Z1398,Z4917,Z1398,Z1398⟩,⟨(R Z2161 u10 10),Z5299,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2962,Z5872,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z704 74),Z3858,Z7151,(R u74 Z704 74)⟩,⟨(R u32 Z1533 32),Z5004,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2313,Z5396,Z2313,Z2313⟩,⟨Z3105,Z6252,Z3105,Z3105⟩⟩,⟨⟨(R u67 Z970 67),Z4303,Z7512,(R u67 Z970 67)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5091,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2437 112),Z5566,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6532,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z3522,(R Z6832 u68 68),Z263⟩,⟨(R u96 Z1242 96),Z4797,(R (R Z7773 u35 35) u99 99),(R u96 Z1242 96)⟩,⟨(R Z2024 u99 99),Z5217,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z5766,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3713,Z6989,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z4936,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2183,Z5330,Z2183,Z2183⟩,⟨(R Z2996 u114 114),(R Z6000 u68 68),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z749,Z3876,(R (R Z7344 u35 35) u99 99),Z749⟩,⟨(R u32 Z1576 32),Z5030,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2339,Z5425,Z2339,Z2339⟩,⟨Z3147,Z6320,Z3147,Z3147⟩⟩,⟨⟨Z1024,Z4511,(R (R Z7538 u35 35) u99 99),Z1024⟩,⟨(R Z1843 u35 35),Z5131,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2475 112),Z5610,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3333,(R (R Z6586 u35 35) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3572,(R (R (R Z6855 u35 35) u68 68) u99 99),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4854,(R (R Z7795 u35 35) u99 99),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5256,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2830,Z5795,Z2830,Z2830⟩⟩,⟨⟨(R Z591 u10 10),Z3765,Z7018,(R Z591 u10 10)⟩,⟨(R u96 Z1457 96),Z4952,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2238,Z5353,Z2238,Z2238⟩,⟨Z3032,Z6050,Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4007,Z7375,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1608 96),Z5053,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),Z5511,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u118 Z3189 118),(R (R Z6368 u35 35) u99 99),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u21 Z1100 21),Z4627,(R (R Z7599 u35 35) u99 99),(R u21 Z1100 21)⟩,⟨Z1900,Z5150,Z1900,Z1900⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z5665,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3390,Z6660,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3653,Z6893,(R u67 Z345 67)⟩,⟨(R u74 Z1352 74),Z4887,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5273,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u118 Z2879 118),Z5841,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z660,Z3826,(R (R Z7119 u35 35) u99 99),Z660⟩,⟨Z1508,Z4979,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z5372,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3051,Z6114,Z3051,Z3051⟩⟩,⟨⟨Z920,Z4179,(R (R Z7444 u35 35) u99 99),Z920⟩,⟨(R u96 Z1645 96),Z5070,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),Z5541,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3251,Z6434,Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1161 21),Z4741,(R (R Z7697 u35 35) u99 99),(R u21 Z1161 21)⟩,⟨Z1954,Z5173,Z1954,Z1954⟩,⟨Z2661,Z5701,Z2661,Z2661⟩,⟨Z3437,(R Z6723 u68 68),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3447,(R Z6730 u68 68),(R u1 Z36 1)⟩,⟨Z1181,Z4751,(R (R Z7703 u35 35) u99 99),Z1181⟩,⟨Z1959,Z5181,Z1959,Z1959⟩,⟨Z2672,Z5706,Z2672,Z2672⟩⟩,⟨⟨Z360,Z3661,Z6929,Z360⟩,⟨Z1370,Z4903,Z1370,Z1370⟩,⟨(R Z2130 u97 97),Z5280,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2928 113),Z5851,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3831,Z7133,(R (R Z670 u69 69) u73 73)⟩,⟨(R Z1516 u85 85),Z4992,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2281 112),Z5377,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3074,(R (R Z6134 u35 35) u99 99),Z3074,Z3074⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4215,(R (R Z7454 u35 35) u99 99),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1650 96),Z5076,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z5546,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3257,Z6448,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z161,Z3498,(R Z6795 u68 68),Z161⟩,⟨(R u32 Z1215 32),Z4775,(R (R Z7738 u35 35) u99 99),(R u32 Z1215 32)⟩,⟨(R Z1999 u35 35),Z5199,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2768 118),Z5739,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3686,Z6958,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1404,Z4925,Z1404,Z1404⟩,⟨(R u74 Z2169 74),Z5305,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2971 u50 50) u57 57),Z5943,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z724,Z3864,Z7297,Z724⟩,⟨(R u96 Z1548 96),Z5013,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,Z5403,Z2326,Z2326⟩,⟨(R (R Z3126 u53 53) u57 57),Z6294,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z989,Z4391,Z7523,Z989⟩,⟨(R Z1736 u50 50),Z5105,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2461 48),Z5575,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3319,Z6542,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3531,(R Z6840 u68 68),(R Z268 u5 5)⟩,⟨Z1255,Z4814,(R (R Z7779 u35 35) u99 99),Z1255⟩,⟨(R Z2029 u99 99),Z5230,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2807,Z5772,Z2807,Z2807⟩⟩,⟨⟨(R u67 Z547 67),Z3724,Z7000,(R u67 Z547 67)⟩,⟨(R u32 Z1430 32),Z4941,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,Z5337,Z2208,Z2208⟩,⟨Z3006,(R Z6018 u68 68),Z3006,Z3006⟩⟩,⟨⟨Z765,Z3881,Z7359,Z765⟩,⟨(R u32 Z1581 32),Z5035,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,Z5455,Z2344,Z2344⟩,⟨Z3154,Z6340,Z3154,Z3154⟩⟩,⟨⟨(R Z1038 u68 68),Z4531,Z7566,(R Z1038 u68 68)⟩,⟨(R (R Z1866 u68 68) u99 99),Z5137,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2480 112),Z5631,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3351,(R (R Z6598 u35 35) u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z310,Z3614,(R Z6863 u68 68),Z310⟩,⟨(R Z1333 u10 10),Z4864,Z7806,(R Z1333 u10 10)⟩,⟨(R u112 Z2067 112),Z5262,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2837,Z5816,Z2837,Z2837⟩⟩,⟨⟨Z621,Z3774,Z7036,Z621⟩,⟨(R u21 Z1480 21),Z4967,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2243 48),Z5359,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3038,(R (R Z6066 u35 35) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4055,Z7381,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1630 32),Z5059,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),Z5524,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3207,Z6392,Z3207,Z3207⟩⟩,⟨⟨(R u118 Z1137 118),Z4663,Z7610,(R u118 Z1137 118)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5155,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2614 113),Z5670,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3397,Z6700,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3455,(R Z6745 u68 68),(R u1 Z42 1)⟩,⟨Z1194,Z4758,Z7709,Z1194⟩,⟨(R u118 Z1966 118),Z5185,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2676 u114 114),Z5712,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z378,Z3668,Z6935,Z378⟩,⟨Z1376,Z4909,Z1376,Z1376⟩,⟨(R (R Z2135 u73 73) u97 97),Z5291,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2936 113),Z5861,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z692 u10 10),Z3848,(R (R Z7139 u35 35) u99 99),(R Z692 u10 10)⟩,⟨(R u32 Z1520 32),Z4996,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,Z5381,Z2292,Z2292⟩,⟨Z3080,Z6148,Z3080,Z3080⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4231,(R (R Z7459 u35 35) u99 99),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1654 96),Z5081,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),Z5550,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3262,(R (R Z6500 u35 35) u99 99),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3505,(R Z6800 u68 68),(R Z165 u3 3)⟩,⟨(R u32 Z1221 32),Z4782,Z7750,(R u32 Z1221 32)⟩,⟨(R Z2003 u35 35),Z5203,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u118 Z2775 118),Z5746,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z512,Z3703,Z6964,Z512⟩,⟨Z1409,Z4929,Z1409,Z1409⟩,⟨Z2176,Z5311,Z2176,Z2176⟩,⟨Z2982,(R Z5960 u68 68),Z2982,Z2982⟩⟩,⟨⟨Z738,Z3869,Z7312,Z738⟩,⟨(R u96 Z1559 96),Z5017,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2332,Z5407,Z2332,Z2332⟩,⟨Z3132,Z6306,Z3132,Z3132⟩⟩,⟨⟨Z999,Z4411,Z7530,Z999⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5109,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2466 48),Z5581,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3323,Z6566,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z287,Z3555,(R Z6847 u68 68),Z287⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4820,(R (R Z7784 u35 35) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z5242,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2819,Z5777,Z2819,Z2819⟩⟩,⟨⟨Z557,Z3758,(R (R Z7005 u35 35) u99 99),Z557⟩,⟨(R u96 Z1444 96),Z4945,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z5342,Z2218,Z2218⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6026 u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z771,Z3885,(R (R Z7364 u35 35) u99 99),Z771⟩,⟨(R u96 Z1601 96),Z5041,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),Z5470,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3158,Z6350,Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1044 21),Z4551,Z7589,(R u21 Z1044 21)⟩,⟨(R Z1870 u68 68),Z5141,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u112 Z2484 112),Z5649,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3375,Z6616,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3618,(R Z6868 u68 68),(R (R Z323 u3 3) u5 5)⟩,⟨(R u74 Z1341 74),Z4868,Z7822,(R u74 Z1341 74)⟩,⟨(R u112 Z2074 112),Z5266,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2864 u54 54),Z5831,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3800,(R (R Z7086 u35 35) u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨Z1485,Z4971,Z1485,Z1485⟩,⟨(R u48 Z2253 48),Z5363,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3044,Z6090,Z3044,Z3044⟩⟩,⟨⟨Z895,Z4111,Z7401,Z895⟩,⟨(R u32 Z1636 32),Z5063,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z5530,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3228,Z6410,Z3228,Z3228⟩⟩,⟨⟨(R u118 Z1141 118),Z4699,Z7628,(R u118 Z1141 118)⟩,⟨Z1942,Z5164,Z1942,Z1942⟩,⟨Z2645,Z5683,Z2645,Z2645⟩,⟨Z3427,Z6712,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3463,(R Z6773 u68 68),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1198 u85 85),Z4763,Z7714,(R Z1198 u85 85)⟩,⟨(R u118 Z1970 118),Z5191,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z5716,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z403,Z3674,Z6944,Z403⟩,⟨Z1385,Z4914,Z1385,Z1385⟩,⟨Z2157,Z5296,Z2157,Z2157⟩,⟨Z2946,Z5869,Z2946,Z2946⟩⟩,⟨⟨(R Z697 u10 10),Z3855,(R (R Z7144 u35 35) u99 99),(R Z697 u10 10)⟩,⟨(R u32 Z1530 32),Z5001,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2307,Z5393,Z2307,Z2307⟩,⟨Z3101,Z6168,Z3101,Z3101⟩⟩,⟨⟨Z967,Z4271,(R (R Z7492 u35 35) u99 99),Z967⟩,⟨(R u96 Z1658 96),Z5086,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z5563,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6524,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z260,Z3517,(R Z6829 u68 68),Z260⟩,⟨(R u96 Z1236 96),Z4793,(R (R Z7769 u35 35) u99 99),(R u96 Z1236 96)⟩,⟨Z2018,Z5208,Z2018,Z2018⟩,⟨(R u118 (R Z2782 u114 114) 118),Z5761,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z531,Z3708,(R (R Z6983 u35 35) u99 99),Z531⟩,⟨Z1413,Z4933,Z1413,Z1413⟩,⟨(R u74 Z2180 74),Z5327,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2991,(R (R (R Z5994 u35 35) u68 68) u99 99),Z2991,Z2991⟩⟩,⟨⟨Z742,Z3873,Z7324,Z742⟩,⟨(R u32 Z1573 32),Z5021,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2336,Z5417,Z2336,Z2336⟩,⟨Z3141,Z6312,Z3141,Z3141⟩⟩,⟨⟨Z1017,Z4491,(R (R Z7535 u35 35) u99 99),Z1017⟩,⟨Z1834,Z5122,Z1834,Z1834⟩,⟨(R u112 Z2472 112),Z5588,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3327,(R (R Z6576 u35 35) u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3561,(R (R (R Z6852 u35 35) u68 68) u99 99),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4843,(R (R Z7792 u35 35) u99 99),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2045 48),Z5251,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2823,Z5786,Z2823,Z2823⟩⟩,⟨⟨(R Z586 u10 10),Z3762,Z7013,(R Z586 u10 10)⟩,⟨(R u96 Z1451 96),Z4949,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z5347,Z2231,Z2231⟩,⟨Z3029,Z6044,Z3029,Z3029⟩⟩,⟨⟨Z775,Z3983,(R (R Z7369 u35 35) u99 99),Z775⟩,⟨(R u96 Z1605 96),Z5046,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z5487,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3181,(R (R Z6365 u35 35) u99 99),Z3181,Z3181⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4579,Z7596,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1896 u5 5) u53 53),Z5146,(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨(R u113 Z2511 113),Z5658,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z6632,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3635,Z6887,(R u67 Z333 67)⟩,⟨Z1348,Z4881,Z1348,Z1348⟩,⟨(R Z2105 u9 9),Z5270,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u118 Z2869 118),Z5836,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z647,Z3823,Z7103,Z647⟩,⟨Z1502,Z4976,Z1502,Z1502⟩,⟨(R u48 Z2260 48),Z5368,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3048,Z6098,Z3048,Z3048⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4159,Z7434,(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1642 32),Z5067,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),Z5538,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3248,Z6420,Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1151 21),Z4733,Z7693,(R u21 Z1151 21)⟩,⟨(R Z1950 u54 54),Z5168,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2651 u50 50) u51 51),Z5689,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3433,(R Z6718 u68 68),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z154,Z3491,(R Z6787 u68 68),Z154⟩,⟨(R u32 Z1203 32),Z4769,(R (R Z7733 u35 35) u99 99),(R u32 Z1203 32)⟩,⟨Z1992,Z5195,Z1992,Z1992⟩,⟨(R u113 Z2719 113),Z5728,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3680,(R (R Z6950 u35 35) u99 99),(R u74 Z498 74)⟩,⟨Z1399,Z4921,Z1399,Z1399⟩,⟨(R Z2162 u10 10),Z5301,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2965,Z5879,Z2965,Z2965⟩⟩,⟨⟨Z706,Z3859,Z7154,Z706⟩,⟨(R u32 Z1534 32),Z5005,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2314,Z5397,Z2314,Z2314⟩,⟨Z3108,(R (R Z6258 u35 35) u99 99),Z3108,Z3108⟩⟩,⟨⟨(R u67 Z972 67),Z4331,(R (R Z7513 u35 35) u99 99),(R u67 Z972 67)⟩,⟨Z1712,Z5092,Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z5568,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z6533 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z264,Z3524,(R Z6833 u68 68),Z264⟩,⟨(R u96 Z1244 96),Z4799,(R (R Z7774 u35 35) u99 99),(R u96 Z1244 96)⟩,⟨(R Z2025 u99 99),Z5223,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2787,Z5767,Z2787,Z2787⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3715,Z6990,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z4937,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,Z5332,Z2189,Z2189⟩,⟨(R Z2997 u114 114),(R Z6002 u68 68),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z761,Z3877,Z7345,Z761⟩,⟨(R u32 Z1577 32),Z5031,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2340,Z5427,Z2340,Z2340⟩,⟨Z3150,Z6322,Z3150,Z3150⟩⟩,⟨⟨Z1028,Z4515,Z7545,Z1028⟩,⟨Z1844,Z5132,Z1844,Z1844⟩,⟨(R u112 Z2476 112),Z5611,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3335,(R (R Z6588 u35 35) u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3575,(R Z6856 u68 68),(R Z299 u66 66)⟩,⟨Z1307,Z4860,(R (R Z7796 u35 35) u99 99),Z1307⟩,⟨(R u112 Z2058 112),Z5257,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2833,Z5801,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z594 74),Z3767,Z7019,(R u74 Z594 74)⟩,⟨(R u96 Z1458 96),Z4956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2239 u99 99),Z5355,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3033,Z6058,Z3033,Z3033⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4011,Z7376,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1624,Z5055,Z1624,Z1624⟩,⟨(R u48 Z2364 48),Z5513,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u118 Z3192 118),Z6370,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u21 Z1101 21),Z4635,(R (R Z7601 u35 35) u99 99),(R u21 Z1101 21)⟩,⟨Z1905,Z5151,Z1905,Z1905⟩,⟨(R u113 Z2602 113),Z5666,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3392,Z6664,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3654,Z6898,(R Z350 u69 69)⟩,⟨(R u74 Z1353 74),Z4888,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2110,Z5274,Z2110,Z2110⟩,⟨Z2891,Z5842,Z2891,Z2891⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3827,Z7120,(R (R Z665 u69 69) u73 73)⟩,⟨Z1511,Z4981,Z1511,Z1511⟩,⟨(R u112 Z2274 112),Z5373,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3052,Z6118,Z3052,Z3052⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4187,Z7449,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),Z5071,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),Z5542,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3252,Z6436,Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1162 21),Z4743,(R (R Z7698 u35 35) u99 99),(R u21 Z1162 21)⟩,⟨Z1955,Z5174,Z1955,Z1955⟩,⟨Z2662,Z5702,Z2662,Z2662⟩,⟨Z3439,(R Z6724 u68 68),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3451,(R Z6738 u68 68),(R u1 Z38 1)⟩,⟨Z1184,Z4752,(R (R Z7704 u35 35) u99 99),Z1184⟩,⟨(R u118 Z1960 118),Z5182,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2673,Z5707,Z2673,Z2673⟩⟩,⟨⟨Z365,Z3663,Z6931,Z365⟩,⟨Z1372,Z4904,Z1372,Z1372⟩,⟨(R (R Z2131 u73 73) u97 97),Z5286,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2930 113),Z5852,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z671,Z3832,Z7136,Z671⟩,⟨(R Z1517 u85 85),Z4993,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u112 Z2285 112),Z5378,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3075,(R (R Z6136 u35 35) u99 99),Z3075,Z3075⟩⟩,⟨⟨Z936,Z4219,(R (R Z7455 u35 35) u99 99),Z936⟩,⟨(R u96 Z1651 96),Z5077,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z5547,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3258,Z6494,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3500,(R Z6796 u68 68),(R Z162 u3 3)⟩,⟨(R u32 Z1216 32),Z4777,(R (R Z7739 u35 35) u99 99),(R u32 Z1216 32)⟩,⟨(R Z2000 u35 35),Z5200,(R Z2000 u35 35),(R Z2000 u35 35)⟩,⟨(R u118 Z2769 118),Z5743,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3697,Z6960,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1406,Z4926,Z1406,Z1406⟩,⟨Z2170,Z5306,Z2170,Z2170⟩,⟨Z2973,Z5951,Z2973,Z2973⟩⟩,⟨⟨Z735,Z3866,(R (R Z7298 u35 35) u99 99),Z735⟩,⟨(R u96 Z1556 96),Z5014,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,Z5404,Z2327,Z2327⟩,⟨(R (R Z3127 u53 53) u57 57),Z6296,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z991,Z4399,Z7525,Z991⟩,⟨(R Z1737 u50 50),Z5106,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2462 48),Z5576,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3320,Z6548,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3533,(R Z6841 u68 68),(R Z269 u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4816,(R (R Z7780 u35 35) u99 99),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2030,Z5233,Z2030,Z2030⟩,⟨(R (R Z2810 u51 51) u53 53),Z5773,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z3733,(R (R Z7001 u35 35) u99 99),Z548⟩,⟨(R u32 Z1431 32),Z4942,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2211 u35 35),Z5338,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3009,(R Z6020 u68 68),Z3009,Z3009⟩⟩,⟨⟨Z766,Z3882,Z7361,Z766⟩,⟨(R u32 Z1582 32),Z5036,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,Z5459,Z2345,Z2345⟩,⟨Z3155,Z6344,Z3155,Z3155⟩⟩,⟨⟨(R Z1039 u68 68),Z4535,Z7578,(R Z1039 u68 68)⟩,⟨(R (R Z1867 u68 68) u99 99),Z5138,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2481 112),Z5637,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3352,(R (R Z6600 u35 35) u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z320,Z3615,(R Z6865 u68 68),Z320⟩,⟨Z1335,Z4865,Z7807,Z1335⟩,⟨(R u112 Z2070 112),Z5263,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2838,Z5819,Z2838,Z2838⟩⟩,⟨⟨Z622,Z3793,(R (R Z7059 u35 35) u99 99),Z622⟩,⟨Z1482,Z4968,Z1482,Z1482⟩,⟨(R u48 Z2247 48),Z5360,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3041,(R (R Z6068 u35 35) u99 99),Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4067,Z7382,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1632 32),Z5060,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z5525,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,Z6398,Z3211,Z3211⟩⟩,⟨⟨Z1138,Z4671,Z7611,Z1138⟩,⟨(R (R Z1923 u69 69) u97 97),Z5156,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2616 113),Z5671,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3399,Z6704,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3456,(R Z6769 u68 68),(R u1 Z45 1)⟩,⟨(R Z1195 u85 85),Z4760,Z7710,(R Z1195 u85 85)⟩,⟨(R u118 Z1967 118),Z5186,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R Z2677 u114 114),Z5713,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z379,Z3670,Z6936,Z379⟩,⟨Z1379,Z4910,Z1379,Z1379⟩,⟨Z2136,Z5292,Z2136,Z2136⟩,⟨(R u113 Z2937 113),Z5862,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z693 u10 10),Z3852,(R (R Z7141 u35 35) u99 99),(R Z693 u10 10)⟩,⟨(R u32 Z1521 32),Z4997,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,Z5389,Z2295,Z2295⟩,⟨Z3081,Z6156,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4239,(R (R Z7460 u35 35) u99 99),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),Z5082,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z5558,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,Z6508,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z247,Z3506,(R Z6808 u68 68),Z247⟩,⟨(R u96 Z1229 96),Z4785,Z7752,(R u96 Z1229 96)⟩,⟨Z2006,Z5204,Z2006,Z2006⟩,⟨(R u118 Z2776 118),Z5747,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z518,Z3704,Z6969,Z518⟩,⟨Z1410,Z4930,Z1410,Z1410⟩,⟨(R u74 Z2177 74),Z5312,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2984,(R Z5972 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z739,Z3870,Z7313,Z739⟩,⟨(R u96 Z1560 96),Z5018,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2333,Z5413,Z2333,Z2333⟩,⟨Z3135,Z6308,Z3135,Z3135⟩⟩,⟨⟨Z1005,Z4467,(R (R Z7531 u35 35) u99 99),Z1005⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5110,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2468 48),Z5582,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3324,(R (R Z6570 u35 35) u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z288,Z3557,(R (R (R Z6848 u35 35) u68 68) u99 99),Z288⟩,⟨Z1281,Z4824,(R (R Z7785 u35 35) u99 99),Z1281⟩,⟨(R u48 Z2039 48),Z5247,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2820,Z5780,Z2820,Z2820⟩⟩,⟨⟨(R u67 Z558 67),Z3759,(R (R Z7006 u35 35) u99 99),(R u67 Z558 67)⟩,⟨(R u96 Z1445 96),Z4946,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2219,Z5344,Z2219,Z2219⟩,⟨(R (R Z3025 u51 51) u57 57),Z6030,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z772,Z3886,(R (R Z7366 u35 35) u99 99),Z772⟩,⟨(R u96 Z1602 96),Z5042,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),Z5472,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3168,Z6358,Z3168,Z3168⟩⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4559,Z7590,(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1871,Z5143,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z5651,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3378,Z6624,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3619,(R Z6870 u68 68),(R (R Z326 u3 3) u5 5)⟩,⟨Z1342,Z4870,Z7827,Z1342⟩,⟨(R u112 Z2076 112),Z5267,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2865,Z5832,Z2865,Z2865⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3820,Z7091,(R (R Z640 u5 5) u9 9)⟩,⟨(R u21 Z1486 21),Z4972,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2254 48),Z5365,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3045,Z6092,Z3045,Z3045⟩⟩,⟨⟨Z897,Z4119,(R (R Z7402 u35 35) u99 99),Z897⟩,⟨(R u32 Z1638 32),Z5064,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2389 112),Z5531,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,(R (R Z6414 u35 35) u99 99),Z3234,Z3234⟩⟩,⟨⟨(R Z1142 u85 85),Z4707,(R (R Z7688 u35 35) u99 99),(R Z1142 u85 85)⟩,⟨(R Z1945 u54 54),Z5165,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2646,Z5685,Z2646,Z2646⟩,⟨Z3428,(R Z6713 u68 68),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z3465,(R Z6776 u68 68),(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨Z1199,Z4764,Z7715,Z1199⟩,⟨Z1972,Z5192,Z1972,Z1972⟩,⟨(R u118 (R u113 Z2712 113) 118),Z5720,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z404 u68 68),Z3675,Z6946,(R Z404 u68 68)⟩,⟨Z1395,Z4915,Z1395,Z1395⟩,⟨(R Z2158 u10 10),Z5297,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2958,Z5870,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z702 74),Z3856,Z7145,(R u74 Z702 74)⟩,⟨(R u32 Z1531 32),Z5002,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,Z5394,Z2311,Z2311⟩,⟨Z3103,Z6242,Z3103,Z3103⟩⟩,⟨⟨(R u67 Z968 67),Z4275,Z7494,(R u67 Z968 67)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5087,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2435 112),Z5564,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6528,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z261,Z3519,(R (R (R Z6830 u35 35) u68 68) u99 99),Z261⟩,⟨(R u96 Z1238 96),Z4795,(R (R Z7770 u35 35) u99 99),(R u96 Z1238 96)⟩,⟨Z2019,Z5211,Z2019,Z2019⟩,⟨(R u118 (R Z2783 u114 114) 118),Z5764,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3710,Z6984,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z4934,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2181 74),Z5328,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z2993 u114 114),(R (R (R Z5996 u35 35) u68 68) u99 99),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z747,Z3874,Z7325,Z747⟩,⟨(R u32 Z1574 32),Z5028,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2337,Z5422,Z2337,Z2337⟩,⟨Z3143,(R (R Z6314 u35 35) u99 99),Z3143,Z3143⟩⟩,⟨⟨Z1019,Z4503,(R (R Z7536 u35 35) u99 99),Z1019⟩,⟨(R Z1839 u35 35),Z5127,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2473 112),Z5597,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3328,(R (R Z6578 u35 35) u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3564,(R (R (R Z6853 u35 35) u68 68) u99 99),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4847,(R (R Z7793 u35 35) u99 99),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2047 48),Z5252,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2827,Z5787,Z2827,Z2827⟩⟩,⟨⟨(R Z588 u10 10),Z3763,Z7014,(R Z588 u10 10)⟩,⟨(R u96 Z1452 96),Z4950,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2236 u99 99),Z5349,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3030,Z6046,Z3030,Z3030⟩⟩,⟨⟨Z777,Z3995,Z7370,Z777⟩,⟨(R u96 Z1606 96),Z5049,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z5488,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3182 u54 54),(R (R Z6366 u35 35) u99 99),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4587,(R (R Z7597 u35 35) u99 99),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u5 5) u53 53),Z5147,(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨(R u113 Z2512 113),Z5659,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3386,Z6648,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z335,Z3639,Z6891,Z335⟩,⟨(R u74 Z1349 74),Z4882,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5271,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u118 Z2870 118),Z5837,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z648,Z3824,Z7105,Z648⟩,⟨Z1504,Z4977,Z1504,Z1504⟩,⟨(R u48 Z2261 48),Z5369,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3049,Z6110,Z3049,Z3049⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4171,(R (R Z7435 u35 35) u99 99),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1643 96),Z5068,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),Z5539,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3249,Z6426,Z3249,Z3249⟩⟩,⟨⟨Z1155,Z4734,Z7695,Z1155⟩,⟨Z1951,Z5170,Z1951,Z1951⟩,⟨(R (R Z2652 u50 50) u51 51),Z5691,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3434,(R Z6720 u68 68),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3493,(R Z6790 u68 68),Z158⟩,⟨(R u32 Z1206 32),Z4770,(R (R Z7734 u35 35) u99 99),(R u32 Z1206 32)⟩,⟨Z1993,Z5196,Z1993,Z1993⟩,⟨(R u113 Z2724 113),Z5731,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3682,Z6952,(R u74 Z501 74)⟩,⟨Z1400,Z4922,Z1400,Z1400⟩,⟨Z2164,Z5302,Z2164,Z2164⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z5918 u35 35) u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z3860,Z7157,(R u74 Z714 74)⟩,⟨(R u32 Z1535 32),Z5006,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2315,Z5399,Z2315,Z2315⟩,⟨Z3109,(R (R Z6260 u35 35) u99 99),Z3109,Z3109⟩⟩,⟨⟨(R u67 Z979 67),Z4339,Z7514,(R u67 Z979 67)⟩,⟨Z1723,Z5097,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z5570,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6534 u35 35) u99 99),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z265,Z3525,(R Z6835 u68 68),Z265⟩,⟨(R u96 Z1245 96),Z4802,(R (R Z7775 u35 35) u99 99),(R u96 Z1245 96)⟩,⟨(R Z2026 u99 99),Z5224,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2795,Z5768,Z2795,Z2795⟩⟩,⟨⟨(R u67 Z543 67),Z3716,(R (R Z6992 u35 35) u99 99),(R u67 Z543 67)⟩,⟨(R u32 Z1424 32),Z4938,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2193,Z5333,Z2193,Z2193⟩,⟨(R Z2998 u114 114),(R Z6008 u68 68),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z762,Z3878,Z7346,Z762⟩,⟨(R u32 Z1578 32),Z5032,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,Z5430,Z2341,Z2341⟩,⟨Z3151,Z6324,Z3151,Z3151⟩⟩,⟨⟨Z1030,Z4519,Z7548,Z1030⟩,⟨Z1856,Z5133,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z5612,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3337,(R (R Z6592 u35 35) u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z300,Z3579,(R Z6857 u68 68),Z300⟩,⟨Z1316,Z4861,Z7800,Z1316⟩,⟨(R u112 Z2061 112),Z5258,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2834,Z5810,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z595 74),Z3769,Z7021,(R u74 Z595 74)⟩,⟨Z1466,Z4958,Z1466,Z1466⟩,⟨(R Z2240 u99 99),Z5356,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3034,Z6060,Z3034,Z3034⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4019,Z7377,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1627 32),Z5056,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),Z5520,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3193 118),Z6378,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R Z1121 u54 54),Z4639,(R (R Z7602 u35 35) u99 99),(R Z1121 u54 54)⟩,⟨Z1911,Z5152,Z1911,Z1911⟩,⟨(R u113 Z2603 113),Z5667,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3393,Z6672,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z353,Z3656,Z6922,Z353⟩,⟨Z1355,Z4899,Z1355,Z1355⟩,⟨Z2112,Z5275,Z2112,Z2112⟩,⟨(R u113 Z2921 113),Z5846,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3828,Z7121,(R (R Z666 u69 69) u73 73)⟩,⟨(R Z1513 u85 85),Z4983,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u112 Z2275 112),Z5374,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3054,Z6120,Z3054,Z3054⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4199,Z7451,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1647 96),Z5072,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),Z5543,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3253,Z6440,Z3253,Z3253⟩⟩,⟨⟨(R u21 Z1164 21),Z4744,(R (R Z7699 u35 35) u99 99),(R u21 Z1164 21)⟩,⟨(R u118 Z1956 118),Z5177,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2663,Z5703,Z2663,Z2663⟩,⟨Z3443,(R Z6725 u68 68),Z3443,Z3443⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38466 ok38466)
