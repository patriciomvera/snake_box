import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s41275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473689) (lf 1044912086746726412) (lf 90117)) (node (lf 1433647) (lf 1144014369366392867) (lf 1433647) (lf 1433647)) (node (lf 119310502125765) (lf 9297978763947629002798) (lf 119310502125765) (lf 119310502125765)) (node (lf 194620672196642) (lf 111061681578020) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 927837191354318991) (lf 3227973) (lf 9224416950041839468558) (lf 927837191354318991)) (node (lf 12416622757) (lf 7379481334988652527632) (lf 12416622757) (lf 12416622757)) (node (lf 5436448841) (lf 9298276005921082507318) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 134153975636084) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 120409073885339) (lf 3441009) (lf 9224416962136467374116) (lf 120409073885339)) (node (lf 16845889723) (lf 7527109337371195686940) (lf 16845889723) (lf 16845889723)) (node (lf 14564384967) (lf 9372026966613175435342) (lf 14564384967) (lf 14564384967)) (node (lf 140204444672231) (lf 97867541135396) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1026919682362613892) (lf 900827138327379996) (lf 8560235113882099269700) (lf 1026919682362613892)) (node (lf 1515697) (lf 9372026940224896368670) (lf 1515697) (lf 1515697)) (node (lf 8389369947) (lf 725157614727577612) (lf 8389369947) (lf 8389369947)) (node (lf 14020102025499227619420) (lf 137455463252086) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1351813) (lf 3195173) (lf 7305649321597894688782) (lf 1351813)) (node (lf 7583703087) (lf 981897974504865827) (lf 7583703087) (lf 7583703087)) (node (lf 119860593516738) (lf 8043744282121173909550) (lf 119860593516738) (lf 119860593516738)) (node (lf 16443547813) (lf 1157540564095877158) (lf 16443547813) (lf 16443547813))) (node (node (lf 12147990681) (lf 3457357) (lf 7748380193164053757978) (lf 12147990681)) (node (lf 135802102669491) (lf 9372026932528314974224) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033618231379) (lf 8043744288718243676218) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161131920359472) (lf 1157560359734657128) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14832345243) (lf 3539321) (lf 882796793812254758) (lf 14832345243)) (node (lf 8389107741) (lf 9298239962830412316700) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 9298276023513268551766) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957162926262) (lf 11140972582) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 819750800968704134) (lf 963857187447791646) (lf 9003056051943247773766) (lf 819750800968704134)) (node (lf 46734412161093) (lf 8855256902879259574312) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1157552656979132428) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 6125057699778824273932) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 42333143965709) (lf 3391789) (lf 9224119712466432475150) (lf 42333143965709)) (node (lf 16174686353) (lf 1117012562409111587) (lf 16174686353) (lf 16174686353)) (node (lf 14027432077) (lf 9371846808334429126708) (lf 14027432077) (lf 14027432077)) (node (lf 136905372803303) (lf 1157559256599134258) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14429708441) (lf 3473751) (lf 9076897047244492931098) (lf 14429708441)) (node (lf 3825655861) (lf 9372080980121890029592) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158341) (lf 9371873840927309676616) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 115458116829196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14966579343) (lf 3383707) (lf 9224317884044176670758) (lf 14966579343)) (node (lf 4228309023) (lf 9371729702649489375262) (lf 4228309023) (lf 4228309023)) (node (lf 9150562459341049888920) (lf 17248124940) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812360888) (lf 127556503011396) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128104984289447) (lf 981877083783626787) (lf 9076897078030818508882) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 8855364989270316662824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 1157532865903755278) (lf 14967070879) (lf 14967070879)) (node (lf 2105597) (lf 9002758782482003574796) (lf 2105597) (lf 2105597)))) (node (node (node (lf 25840603766799) (lf 3359031) (lf 9002902898769591320590) (lf 25840603766799)) (node (lf 31339638579237) (lf 8043483056850111528976) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912858267791) (lf 9150512902146787754038) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175112365) (lf 1157562556342026308) (lf 16175112365) (lf 16175112365))) (node (node (lf 1261056277933719577) (lf 3342691) (lf 882795694300626980) (lf 1261056277933719577)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 16443449557) (lf 9371900864724097204300) (lf 16443449557) (lf 16443449557)) (node (lf 9298276040563618382004) (lf 134149948997646) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10773132750418941878306) (lf 981863889644052496) (lf 1126010969463406642) (lf 10773132750418941878306)) (node (lf 516153) (lf 8043681222930297585694) (lf 516153) (lf 516153)) (node (lf 122610245066907) (lf 1654913) (lf 122610245066907) (lf 122610245066907)) (node (lf 13946306041455445884986) (lf 16510435446) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1417261) (lf 963865983540813870) (lf 1417261) (lf 1417261)) (node (lf 118211393151111) (lf 9298275998224501112872) (lf 118211393151111) (lf 118211393151111)) (node (lf 1827037) (lf 891801247240732698) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 909835985775804428) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1161964990027087876) (lf 3277083) (lf 9076897039547911536652) (lf 1161964990027087876)) (node (lf 11142112670088899641358) (lf 981886979388424227) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 128107132035269) (lf 7600959373956556062766) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990887) (lf 141298250924068) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898509) (lf 3162439) (lf 6125057707475405668378) (lf 44531361898509)) (node (lf 16443220149) (lf 9297942718657935556624) (lf 16443220149) (lf 16443220149)) (node (lf 7583965201) (lf 8855337977568157040698) (lf 7583965201) (lf 7583965201)) (node (lf 69826438324271) (lf 1044950573076250706) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 981886983952629915) (lf 3539313) (lf 9224480012531250675748) (lf 981886983952629915)) (node (lf 16845856923) (lf 9150422815860589019164) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 9150566961834990714964) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775440055) (lf 115459727441956) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10846928735012546469922) (lf 963877533110681628) (lf 9224317900536851087428) (lf 10846928735012546469922)) (node (lf 2105521) (lf 7600842277067709333544) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 738678858970333196) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025498824769596) (lf 7231763265011608305676) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 738668411596603406) (lf 11208351879)) (node (lf 3288670225) (lf 1135020368882270286) (lf 3288670225) (lf 3288670225)) (node (lf 1495245659191222340) (lf 8855419035764380090414) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 15638257831) (lf 1157560355305472038) (lf 15638257831) (lf 15638257831))) (node (node (lf 14295670937) (lf 3440975) (lf 8560090975604278968346) (lf 14295670937)) (node (lf 105015642841255) (lf 6862891440528599253016) (lf 105015642841255) (lf 105015642841255)) (node (lf 1522266157846519874) (lf 8855419042361449857082) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 16577896691) (lf 141304022384750) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 3219847) (lf 909835987520634918) (lf 1302559)) (node (lf 16980091067) (lf 6862945487022662680606) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 9298239996915272777818) (lf 5973286937) (lf 5973286937)) (node (lf 66528440393817) (lf 107764085456946) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1035927981531652230) (lf 1080950779504255006) (lf 115462277808210) (lf 1035927981531652230)) (node (lf 11953868503918561476612) (lf 7600896320263237877800) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6376087631) (lf 1107962482066202636) (lf 6376087631) (lf 6376087631)) (node (lf 140204578889919) (lf 909817294077853708) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 95117487743109) (lf 3408175) (lf 8560090969007209201678) (lf 95117487743109)) (node (lf 1378131176279400482) (lf 1144034165206794330) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14832738445) (lf 9372026952319524274228) (lf 14832738445) (lf 14832738445)) (node (lf 136905372803241) (lf 891820487016497220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12282224775) (lf 3375457) (lf 909818395200110628) (lf 12282224775)) (node (lf 3825639465) (lf 6641539521041959993372) (lf 3825639465) (lf 3825639465)) (node (lf 12544308438262711230546) (lf 8043744296414825070664) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1675407239156768852) (lf 135249326424076) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 270365) (lf 702640709056036880) (lf 7305793456577180106802) (lf 270365)) (node (lf 8523341855) (lf 9150404802561591132190) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195859) (lf 11007172644) (lf 67626341195859) (lf 67626341195859)) (node (lf 2056315) (lf 137452107808836) (lf 2056315) (lf 2056315))) (node (node (lf 828759099802173604) (lf 918828887084204067) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 47834058006599) (lf 8855392010868080934952) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 141300801323022) (lf 17114587343) (lf 17114587343)) (node (lf 3187075) (lf 7305712370893166362636) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9961593105863934074890) (lf 3506487) (lf 111060204765198) (lf 9961593105863934074890)) (node (lf 64325524299813) (lf 6641539514444890226704) (lf 64325524299813) (lf 64325524299813)) (node (lf 122609439662223) (lf 9150539923744552026166) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980418765) (lf 945864784204152902) (lf 16980418765) (lf 16980418765))) (node (node (lf 14564139161) (lf 3342697) (lf 7748524313849688014884) (lf 14564139161)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 16443416773) (lf 9150539936938691559502) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 91269800181786) (lf 2023543) (lf 2023543))) (node (node (lf 99517413531813) (lf 756688304778575896) (lf 909835989533900868) (lf 99517413531813)) (node (lf 466993) (lf 8043708244528061857822) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 15570575464) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067229371) (lf 134154512400466) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1351112876781576204) (lf 1116988373153112110) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8486430125394151096454) (lf 9372026947921477763116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1826977) (lf 1157540563290570778) (lf 1826977) (lf 1826977)) (node (lf 3383707) (lf 9076689873965052117004) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 13020217476) (lf 3473693) (lf 7231817309306648477710) (lf 13020217476)) (node (lf 12819226791) (lf 1080973869248479299) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249747652) (lf 8043708253324154880046) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1908965) (lf 1157562554194542628) (lf 1908965) (lf 1908965))) (node (node (lf 97316511015053) (lf 3293511) (lf 8560027925209495666714) (lf 97316511015053)) (node (lf 31339772796967) (lf 8043618164838932889616) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448465) (lf 8043708259921224646714) (lf 14027448465) (lf 14027448465)) (node (lf 13503521126143666798638) (lf 1098993768604794962) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 33537051025421) (lf 3342709) (lf 7748434242956652068902) (lf 33537051025421)) (node (lf 4094124077) (lf 8043699236229295472668) (lf 4094124077) (lf 4094124077)) (node (lf 14967038151) (lf 9372062998708729348180) (lf 14967038151) (lf 14967038151)) (node (lf 140204310323415) (lf 135250937036836) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 100617059377319) (lf 1144000075715338268) (lf 1126007667170328644) (lf 100617059377319)) (node (lf 565315) (lf 8855220874082240544808) (lf 565315) (lf 565315)) (node (lf 14832853205) (lf 1157522970164740108) (lf 14832853205) (lf 14832853205)) (node (lf 16980549853) (lf 8559928838321111941132) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13356032135) (lf 3260711) (lf 7231871352502177021966) (lf 13356032135)) (node (lf 11879702697) (lf 1144030862041055299) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082829) (lf 9150666020136072118318) (lf 114912724082829) (lf 114912724082829)) (node (lf 1108013067185733798) (lf 1157533967831318578) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14295670917) (lf 3227987) (lf 909834887203684378) (lf 14295670917)) (node (lf 135801968418983) (lf 8043492068447412797464) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929206034056162730178) (lf 9150666026733141884986) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846348531) (lf 78074720927756) (lf 16846348531) (lf 16846348531))) (node (node (lf 10551960982613844549658) (lf 3375485) (lf 9076689888258703278118) (lf 10551960982613844549658)) (node (lf 12684992669) (lf 8043555122140730982430) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 9298276037806919712880) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445950812216) (lf 127555295051826) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727112241189) (lf 774711499381112872) (lf 1099005865984163944) (lf 57727112241189)) (node (lf 125908377215173) (lf 9371783751342576058408) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604055) (lf 725164211931660302) (lf 8523604055) (lf 8523604055)) (node (lf 1153061709118423230) (lf 9076536751577721241612) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 112711552835717) (lf 3162419) (lf 8560172033800502018062) (lf 112711552835717)) (node (lf 133603213615283) (lf 1144046259834699888) (lf 133603213615283) (lf 133603213615283)) (node (lf 52232104501263) (lf 9297996782744185028662) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579048063144) (lf 945863684692525124) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 100066162573446) (lf 3490145) (lf 9076545771971115532324) (lf 100066162573446)) (node (lf 8120639529) (lf 7526983236581629083676) (lf 8120639529) (lf 8120639529)) (node (lf 14564368595) (lf 9371909869724328706120) (lf 14564368595) (lf 14564368595)) (node (lf 139104933028053) (lf 91268994875406) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319069) (lf 774698303698001936) (lf 909835988325941298) (lf 1319069)) (node (lf 17114325179) (lf 7896044219945569435678) (lf 17114325179) (lf 17114325179)) (node (lf 12765696389844770185242) (lf 11946696754) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727732002907) (lf 13288456262) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1044936280432255142) (lf 1135014320024813612) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1468220762355195970) (lf 9150548923247225389096) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 778329) (lf 1157559254183215118) (lf 778329) (lf 778329)) (node (lf 3252619) (lf 7305793435686459179020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 113809185431687) (lf 3408193) (lf 8560235084195285319694) (lf 113809185431687)) (node (lf 12416622771) (lf 7895918111459421437968) (lf 12416622771) (lf 12416622771)) (node (lf 999913480378728590) (lf 9298122883533751631926) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 138554573095116) (lf 1157559257941311558) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 50031738724379) (lf 3211631) (lf 1044946175231066148) (lf 50031738724379)) (node (lf 67624193450011) (lf 6862972507520915324956) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151174) (lf 9298122896727891165262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 13557252122) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229469349) (lf 711654507528044572) (lf 9076689904751377694788) (lf 125906229469349)) (node (lf 1564857) (lf 8043735266125826129950) (lf 1564857) (lf 1564857)) (node (lf 8191345281055680184474) (lf 16375881844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1144052860663513306) (lf 134155988795496) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 12684992677) (lf 981883680853491747) (lf 12684992677) (lf 12684992677)) (node (lf 44535120453701) (lf 7822230230848925761582) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810593) (lf 1157562553523453978) (lf 1810593) (lf 1810593)) (node (lf 3408145) (lf 111060070547468) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 4630814725) (lf 3408159) (lf 9076491716680959082510) (lf 4630814725)) (node (lf 1450033) (lf 1144026463994478627) (lf 1450033) (lf 1450033)) (node (lf 120410416455883) (lf 9371873826633658515502) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 1157532867514368038) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252850316) (lf 3457353) (lf 6567788572444494970906) (lf 7674638256168252850316)) (node (lf 11437260579666835947558) (lf 7896134284241535614992) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16174948553) (lf 8043735281518988918842) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 1126015366369067090) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164998020239958042) (lf 3408249) (lf 9224173768856100552742) (lf 10478164998020239958042)) (node (lf 4094074909) (lf 8855419025868775440412) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 9298140915524447191126) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968363734) (lf 108862791794726) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127004935774343) (lf 878304192522305566) (lf 1098989373041311814) (lf 127004935774343)) (node (lf 1630403) (lf 6715425583125804515368) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 111061480079372) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 7231817308207136849932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1155085) (lf 3424553) (lf 8560036925811680657422) (lf 1155085)) (node (lf 11879686289) (lf 1117010363385823299) (lf 11879686289) (lf 11879686289)) (node (lf 14832738507) (lf 9372080992216517935150) (lf 14832738507) (lf 14832738507)) (node (lf 62129453998121) (lf 141300801617970) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 116560313385092) (lf 3391829) (lf 8560181047596826542106) (lf 116560313385092)) (node (lf 16577454263) (lf 9371846792941266337816) (lf 16577454263) (lf 16577454263)) (node (lf 1089990970954113218) (lf 9371864833728054919240) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 97865930522636) (lf 16846315699) (lf 16846315699))) (node (node (lf 12819095707) (lf 3473789) (lf 1107996570148585510) (lf 12819095707)) (node (lf 4228341807) (lf 7895990176750040891422) (lf 4228341807) (lf 4228341807)) (node (lf 14564368537) (lf 88520082333708) (lf 14564368537) (lf 14564368537)) (node (lf 136905775554745) (lf 137450899849266) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10920940896786848227364) (lf 918826688061136936) (lf 1108019662308687988) (lf 10920940896786848227364)) (node (lf 117111747289221) (lf 9298059825442386935848) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523603999) (lf 1157516373229092878) (lf 8523603999) (lf 8523603999)) (node (lf 1056893) (lf 7305658327697637818380) (lf 1056893) (lf 1056893)))) (node (node (node (lf 918828891648401540) (lf 3309875) (lf 9224254820455253835790) (lf 918828891648401540)) (node (lf 133053122248883) (lf 9371630615761105649680) (lf 133053122248883) (lf 133053122248883)) (node (lf 12322920488879407095822) (lf 7822347328837284118582) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 9150666052578913616040) (lf 141300398407748) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 117659959279750) (lf 3195235) (lf 909824992269975588) (lf 117659959279750)) (node (lf 12416639129) (lf 8043492070646436053020) (lf 12416639129) (lf 12416639129)) (node (lf 14295916741) (lf 9298239987019668127816) (lf 14295916741) (lf 14295916741)) (node (lf 139104664461493) (lf 13557153806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 918813493921341456) (lf 945866984368259122) (lf 319523)) (node (lf 12819226783) (lf 9297996769550045495326) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 13288874054) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243630651) (lf 14094516306) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 12483674284) (lf 918829986596020270) (lf 12483674284) (lf 12483674284)) (node (lf 113812943986823) (lf 9371927866530652176424) (lf 113812943986823) (lf 113812943986823)) (node (lf 729169) (lf 1157515274522755098) (lf 729169) (lf 729169)) (node (lf 3318163) (lf 882782500161093644) (lf 3318163) (lf 3318163)))) (node (node (node (lf 113811198828687) (lf 3522881) (lf 9224317870850037137422) (lf 113811198828687)) (node (lf 134702859460787) (lf 9297870661063897497616) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436465229) (lf 9371927874227233570870) (lf 5436465229) (lf 5436465229)) (node (lf 138553767592108) (lf 141301338685522) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10404369013426366930954) (lf 3309935) (lf 1126010968523882532) (lf 10404369013426366930954)) (node (lf 12685107355) (lf 7896026204447548293148) (lf 12685107355) (lf 12685107355)) (node (lf 119311441748167) (lf 9298140911126400680014) (lf 119311441748167) (lf 119311441748167)) (node (lf 1684415537855774774) (lf 134150754304026) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 125906229436549) (lf 878296495806578716) (lf 111063828643908) (lf 125906229436549)) (node (lf 1548473) (lf 9150566932148176764958) (lf 1548473) (lf 1548473)) (node (lf 9224371956382669815962) (lf 16778215457) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1144052310303523002) (lf 16509747310) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1548461) (lf 981884780365135907) (lf 1548461) (lf 1548461)) (node (lf 99135754527527676485877828) (lf 7822239238048180518958) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105553) (lf 1157522971775352868) (lf 2105553) (lf 2105553)) (node (lf 3522833) (lf 8560235083095773691916) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 548869) (lf 3490073) (lf 9003056020057410568204) (lf 548869)) (node (lf 26941189316623) (lf 1144014369366499382) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 9371765740242601426990) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 141300801503268) (lf 1892581) (lf 1892581))) (node (node (lf 927837191354310790) (lf 3260741) (lf 1098956382189502478) (lf 927837191354310790)) (node (lf 134702591025317) (lf 7895990169053459496976) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965261) (lf 9372062982216054931510) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 141303620386932) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 120409073901723) (lf 3457393) (lf 1098968476817408036) (lf 120409073901723)) (node (lf 12550824091) (lf 7600896313666168111132) (lf 12550824091) (lf 12550824091)) (node (lf 16577667287) (lf 9372062995410194464846) (lf 16577667287) (lf 16577667287)) (node (lf 140204444672215) (lf 107763145932836) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026919682631049348) (lf 918820090991108124) (lf 945863681269973060) (lf 1026919682631049348)) (node (lf 1515681) (lf 9372062969021915398174) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 1157503178955145228) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025499227619388) (lf 6051171644292049518604) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1613957) (lf 3227941) (lf 909817294212071438) (lf 1613957)) (node (lf 3288703017) (lf 981897981551394894) (lf 3288703017) (lf 3288703017)) (node (lf 1679437) (lf 8855401021365870575662) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1157552658723962918) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295474329) (lf 3490125) (lf 9002758790178584969242) (lf 14295474329)) (node (lf 12416639143) (lf 9372062961325334003728) (lf 12416639143) (lf 12416639143)) (node (lf 12470404365078758056002) (lf 9150548933142830039098) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 16175145169) (lf 1157562558757945448) (lf 16175145169) (lf 16175145169))) (node (node (lf 12684861581) (lf 3162491) (lf 9002893904764476096550) (lf 12684861581)) (node (lf 12685107381) (lf 9372026939125384740892) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 9372062999808240975958) (lf 8120901717) (lf 8120901717)) (node (lf 9372058511608756486326) (lf 134151559610406) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1035927981531660455) (lf 981871586225446942) (lf 9076897071433748742214) (lf 1035927981531660455)) (node (lf 11953868503918762827842) (lf 9150404808059149271080) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16980353181) (lf 141296640311308) (lf 16980353181) (lf 16980353181)) (node (lf 115457138711704186097745982) (lf 6567779557548658819084) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 42334217707533) (lf 3506477) (lf 7231925395697705566222) (lf 42334217707533)) (node (lf 1466419) (lf 1135026961187029027) (lf 1466419) (lf 1466419)) (node (lf 14832738501) (lf 9371864822732938641460) (lf 14832738501) (lf 14832738501)) (node (lf 132506789404841) (lf 1157560356110778418) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282175623) (lf 3539287) (lf 6567788577942053109796) (lf 12282175623)) (node (lf 3825655849) (lf 6198817663272125448220) (lf 3825655849) (lf 3825655849)) (node (lf 64327403610181) (lf 8855392028460266979400) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867061) (lf 127552744914956) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140627843104910) (lf 3473791) (lf 1098969576329035814) (lf 8191210140627843104910)) (node (lf 8523341879) (lf 8043591150937750011934) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 10805690382) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 13154238532) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128105521160359) (lf 1080956277062393896) (lf 1099005860212752488) (lf 128105521160359)) (node (lf 8412670170696942895236) (lf 9150512894450206359592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 891801246435426318) (lf 14967038159) (lf 14967038159)) (node (lf 2105593) (lf 9076545758776975998988) (lf 2105593) (lf 2105593)))) (node (node (node (lf 43432789811215) (lf 3408183) (lf 9076689875064563744782) (lf 43432789811215)) (node (lf 33538661834789) (lf 9371648630159615164432) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609439695047) (lf 9298086854736732602422) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980517069) (lf 111063962533921) (lf 16980517069) (lf 16980517069))) (node (node (lf 1261056277933719577) (lf 3178857) (lf 9076680879959936892964) (lf 1261056277933719577)) (node (lf 12416524441) (lf 6862945485923151052828) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 9372026965513663807564) (lf 134705007206597) (lf 134705007206597)) (node (lf 9150688575524852891828) (lf 135249460641806) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10773096719422698307588) (lf 1135014318145765392) (lf 8560235103986494619698) (lf 10773096719422698307588)) (node (lf 516145) (lf 9150485867354883948574) (lf 516145) (lf 516145)) (node (lf 138003676356811) (lf 2105546) (lf 138003676356811) (lf 138003676356811)) (node (lf 13946297033705294348346) (lf 16778870906) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 33538124849165) (lf 981880382318559267) (lf 33538124849165) (lf 33538124849165)) (node (lf 127007486173319) (lf 9372062974519473537064) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827033) (lf 1157533966220705818) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 7748524300655548481548) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 6051225688587089690638) (lf 1106053)) (node (lf 11142328850567662002214) (lf 981891933633462330) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128107668906181) (lf 8855337970971087274030) (lf 128107668906181) (lf 128107668906181)) (node (lf 1892547) (lf 1157559255659610148) (lf 1892547) (lf 1892547))) (node (node (lf 82209907429036952849072140) (lf 3211591) (lf 7231862351899992031258) (lf 82209907429036952849072140)) (node (lf 16443154597) (lf 9371729694952907980816) (lf 16443154597) (lf 16443154597)) (node (lf 14027448525) (lf 9150485882748046737466) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 1157552661676752978) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 119859250954395) (lf 3178869) (lf 7231925408891845099558) (lf 119859250954395)) (node (lf 9224227824150620029082) (lf 9297996768450533867548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14430134471) (lf 9371927890719907987540) (lf 14430134471) (lf 14430134471)) (node (lf 136905775308983) (lf 127554355527716) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1324083581899038754) (lf 981870486713819164) (lf 1044942873072304196) (lf 1324083581899038754)) (node (lf 2105505) (lf 7822203205952626606120) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 1157515273583230988) (lf 8389369933) (lf 8389369933)) (node (lf 16980599029) (lf 7305550241306580729868) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 9002749776382260445198) (lf 13355835527)) (node (lf 7583703081) (lf 1144027563506122787) (lf 7583703081) (lf 7583703081)) (node (lf 1495245659191222284) (lf 9150566940944269787182) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16577781959) (lf 1157562554328760358) (lf 16577781959) (lf 16577781959))) (node (node (lf 12147990661) (lf 3490127) (lf 9002812833374113513498) (lf 12147990661)) (node (lf 12819292339) (lf 8043483061248158040088) (lf 12819292339) (lf 12819292339)) (node (lf 120410953392339) (lf 9150566947541339553850) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 1157560360539963508) (lf 16846332147) (lf 16846332147))) (node (node (lf 34636696870927) (lf 3244411) (lf 7748524314949199642662) (lf 34636696870927)) (node (lf 12685058221) (lf 8043537107742221467678) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 9372026973210245202010) (lf 8120901657) (lf 8120901657)) (node (lf 66528440393785) (lf 108863597101106) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1384489) (lf 1116979577060089886) (lf 1098993771356258386) (lf 1384489)) (node (lf 117111747322053) (lf 8043618178033072422952) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604059) (lf 1107974028415385612) (lf 8523604059) (lf 8523604059)) (node (lf 1153061709118619870) (lf 8560027917512914272268) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 112709673787525) (lf 3440943) (lf 7305793436785970806798) (lf 112709673787525)) (node (lf 1378133375302656034) (lf 1117024657037197379) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 8117504253868195217548) (lf 9372062981116543303732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789159081) (lf 1157533969039278148) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429708423) (lf 3408225) (lf 7748380198661611896868) (lf 14429708423)) (node (lf 3825639449) (lf 6715326497336932417564) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230532) (lf 8855401035659521736776) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1675405039931916340) (lf 137448349712396) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270361) (lf 711647908310794256) (lf 909834888814297138) (lf 270361)) (node (lf 12819325111) (lf 7379535385880762466334) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905947) (lf 17248321572) (lf 52232909905947) (lf 52232909905947)) (node (lf 69827377979499) (lf 13557612614) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8560118009301034123428) (lf 927836086473351212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12027664488512367419458) (lf 9150539916047970631720) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 14966972575) (lf 1157540562485264398) (lf 14966972575) (lf 14966972575)) (node (lf 3195139) (lf 909824990659362828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9961593105864873598986) (lf 3391803) (lf 1098989369283215374) (lf 9961593105864873598986)) (node (lf 11363464596172608782372) (lf 6715326490739862650896) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 999913480378728646) (lf 9371900852629469298742) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16980418733) (lf 1157540566243360838) (lf 16980418733) (lf 16980418733))) (node (node (lf 1269787) (lf 3457387) (lf 9002902910864219226148) (lf 1269787)) (node (lf 67624059232307) (lf 7379472334386467536924) (lf 67624059232307) (lf 67624059232307)) (node (lf 9003002018649834406084) (lf 8043744299713359953998) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827109511255) (lf 97866870046746) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 95119098552453) (lf 927825091357073432) (lf 7748524331441874059332) (lf 95119098552453)) (node (lf 1056825) (lf 8855364983772758523934) (lf 1056825) (lf 1056825)) (node (lf 138003407855771) (lf 17248878696) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067032763) (lf 135254024044626) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11879686309) (lf 1135002771931029550) (lf 11879686309) (lf 11879686309)) (node (lf 8486466154191170060422) (lf 9372062976718496792620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1810649) (lf 1157552657918656538) (lf 1810649) (lf 1810649)) (node (lf 3244303) (lf 9224263826554996965388) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1089541) (lf 3490077) (lf 7305604285601620901902) (lf 1089541)) (node (lf 11745419407) (lf 1117002666804314179) (lf 11745419407) (lf 11745419407)) (node (lf 1044953874296258756) (lf 8855364992568851546158) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443580645) (lf 801732003941990438) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697059469) (lf 3342663) (lf 9002749782979330211866) (lf 114908697059469)) (node (lf 65424767508519) (lf 7527172381168909221904) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027432137) (lf 9150512904345811009594) (lf 14027432137) (lf 14027432137)) (node (lf 13503584177088541343790) (lf 1157559258746617938) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 51129237069837) (lf 3211639) (lf 801732000519438374) (lf 51129237069837)) (node (lf 4094124061) (lf 8043708243428550230044) (lf 4094124061) (lf 4094124061)) (node (lf 16577650887) (lf 9372081013107238862932) (lf 16577650887) (lf 16577650887)) (node (lf 140204310323383) (lf 137449960325156) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 96218610196615) (lf 756691603313459230) (lf 945866985710436422) (lf 96218610196615)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 14832853197) (lf 891801246301208588) (lf 14832853197) (lf 14832853197)) (node (lf 16980549821) (lf 9002650696090946486284) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1006739467) (lf 3309863) (lf 7305658328797149446158) (lf 1006739467)) (node (lf 11879702673) (lf 981902372551442467) (lf 11879702673) (lf 11879702673)) (node (lf 121509793849541) (lf 9298239972726016966702) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 111062620192801) (lf 1908841) (lf 1908841))) (node (node (lf 98966516727940) (lf 3277139) (lf 882790196742488090) (lf 98966516727940)) (node (lf 16577388723) (lf 7600842268271616311320) (lf 16577388723) (lf 16577388723)) (node (lf 981902380739748034) (lf 9372062984415078187066) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16577880275) (lf 84671790792716) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572614550798350) (lf 3391869) (lf 945866983562952742) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 6862972508620426952734) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 9372063014101892137072) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 11946278962) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10920724719606218145828) (lf 783718698635870248) (lf 1108013065238921320) (lf 10920724719606218145828)) (node (lf 117111478853765) (lf 7600959370658021179432) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054815) (lf 1157509776159227918) (lf 6376054815) (lf 6376054815)) (node (lf 1153061708849987774) (lf 9224110704167666089996) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 112711552966797) (lf 3195187) (lf 882783599672721422) (lf 112711552966797)) (node (lf 133603213631667) (lf 1144050653250650147) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028197523471) (lf 8855337975369133785142) (lf 61028197523471) (lf 61028197523471)) (node (lf 8855486620552901755048) (lf 945863682545041476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 117658348617862) (lf 3514795) (lf 9224119724561060380708) (lf 117658348617862)) (node (lf 8120639513) (lf 7600770212876601507868) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 8855419050058031251528) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028021) (lf 97866064740366) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319065) (lf 783705503086960656) (lf 7748524321546269409330) (lf 1319065)) (node (lf 12819292335) (lf 8043618172535514284062) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 17248436274) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732002875) (lf 134153707094086) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1044936280432255140) (lf 819750794189783086) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1468220762757849154) (lf 9371909852132142661672) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 778321) (lf 1107963581577830414) (lf 778321) (lf 778321)) (node (lf 3260675) (lf 909834886264160268) (lf 3260675) (lf 3260675)))) (node (node (node (lf 113811198713999) (lf 3440961) (lf 945833994456023054) (lf 113811198713999)) (node (lf 134702591025331) (lf 8043492064049366286352) (lf 134702591025331) (lf 134702591025331)) (node (lf 999913480378695822) (lf 9371909859828724056118) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 138554573095084) (lf 1157560357452955718) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 50029859659787) (lf 3244399) (lf 111061681160228) (lf 50029859659787)) (node (lf 67623924949019) (lf 8043564128240474112028) (lf 67623924949019) (lf 67623924949019)) (node (lf 12617996333166656897094) (lf 9371909873022863589454) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1684415537923154006) (lf 115459056353306) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 125905424130181) (lf 878288799225069596) (lf 9224263857341322543172) (lf 125905424130181)) (node (lf 1564849) (lf 9371900839435329765406) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675162) (lf 17248977012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1144052860663513274) (lf 135255500439656) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 11611185293) (lf 1144013269854871604) (lf 11611185293) (lf 11611185293)) (node (lf 48933166964805) (lf 9371756733043346669614) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777873) (lf 747687708901818404) (lf 1777873) (lf 1777873)) (node (lf 3440913) (lf 1098989369148997644) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1155205) (lf 3490079) (lf 9224065669270903930894) (lf 1155205)) (node (lf 3288719405) (lf 1144026463994478659) (lf 3288719405) (lf 3288719405)) (node (lf 981897982156300482) (lf 9150539919346505515054) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1876165) (lf 891803996489564198) (lf 1876165) (lf 1876165))) (node (node (lf 936845490254913678) (lf 3490121) (lf 7231871359099246788634) (lf 936845490254913678)) (node (lf 93696104730989123407855654) (lf 9150512881256066826256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027399313) (lf 9150539925943575281722) (lf 14027399313) (lf 14027399313)) (node (lf 62129856913457) (lf 1157562557281550418) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164998020239958028) (lf 3424633) (lf 7305793449980110340134) (lf 10478164998020239958028)) (node (lf 8389107765) (lf 9150566931048665137180) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 9371927891819419615318) (lf 5973401673) (lf 5973401673)) (node (lf 9372063017957968363702) (lf 13557350438) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 100617059360903) (lf 900806791725080606) (lf 1107996572296069190) (lf 100617059360903)) (node (lf 1663171) (lf 7822230227550390878248) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 111060070703116) (lf 16980353237) (lf 16980353237)) (node (lf 69827243729007) (lf 7305604284502109274124) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 42334217674763) (lf 3457321) (lf 747675610851360782) (lf 42334217674763)) (node (lf 16174686381) (lf 1135024766928781398) (lf 16174686381) (lf 16174686381)) (node (lf 121509793849485) (lf 9371765743541136310324) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500509225) (lf 1157540564901183538) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 116560313417860) (lf 3424597) (lf 9002902905366661087258) (lf 116560313417860)) (node (lf 16577388711) (lf 9371900836136794882072) (lf 16577388711) (lf 16577388711)) (node (lf 1744981) (lf 8855365006862502707272) (lf 1744981) (lf 1744981)) (node (lf 16309182643) (lf 107761535320076) (lf 16309182643) (lf 16309182643))) (node (node (lf 14966579355) (lf 3506557) (lf 1126010968658100262) (lf 14966579355)) (node (lf 4228341791) (lf 8855220868584682405918) (lf 4228341791) (lf 4228341791)) (node (lf 16711885001) (lf 17247879201) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 108864805060676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 97318121824421) (lf 927833887450095656) (lf 1044950569653698642) (lf 97318121824421)) (node (lf 125907840311429) (lf 9371846801737359360040) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070935) (lf 801729253887852558) (lf 14967070935) (lf 14967070935)) (node (lf 1056889) (lf 909818393589497868) (lf 1056889) (lf 1056889)))) (node (node (node (lf 918828892453732493) (lf 3326259) (lf 909835985910022158) (lf 918828892453732493)) (node (lf 133053390684339) (lf 5829873768000938803216) (lf 133053390684339) (lf 133053390684339)) (node (lf 100949364644900102929432590) (lf 7896134305132256542774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8255299691) (lf 1157559257807093828) (lf 8255299691) (lf 8255299691))) (node (node (lf 1253401) (lf 3228003) (lf 7305793448880598712356) (lf 1253401)) (node (lf 16711622839) (lf 8855148809891132719132) (lf 16711622839) (lf 16711622839)) (node (lf 16443416787) (lf 9372026963314640552008) (lf 16443416787) (lf 16443416787)) (node (lf 139104664330421) (lf 115458251046926) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 417827) (lf 927820693310300176) (lf 1044946176170590258) (lf 417827)) (node (lf 17114325167) (lf 9371783745845017919518) (lf 17114325167) (lf 17114325167)) (node (lf 121510733373595) (lf 17248600134) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243499579) (lf 15570911336) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1425580) (lf 927837185984806947) (lf 1425580) (lf 1425580)) (node (lf 127008023060679) (lf 9150666016837537234984) (lf 127008023060679) (lf 127008023060679)) (node (lf 1056857) (lf 1157516374034399258) (lf 1056857) (lf 1056857)) (node (lf 3326211) (lf 9002893890470824935436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 783713206245908614) (lf 3547567) (lf 1044913186258354190) (lf 783713206245908614)) (node (lf 12148170917) (lf 9371657637358869921808) (lf 12148170917) (lf 12148170917)) (node (lf 5436465225) (lf 9150666024534118629430) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574827) (lf 141302815080552) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10404369013426501148682) (lf 3342703) (lf 945846089083928612) (lf 10404369013426501148682)) (node (lf 16845873339) (lf 8043600157037493141532) (lf 16845873339) (lf 16845873339)) (node (lf 135804250415315) (lf 9371927887421373104206) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672243) (lf 135250265948186) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 810742502202318980) (lf 783712101566103580) (lf 1098989372907094084) (lf 810742502202318980)) (node (lf 1548465) (lf 9298140884738121613342) (lf 1548465) (lf 1548465)) (node (lf 1810525) (lf 16778535034) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 16778215534) (lf 2072701) (lf 2072701))) (node (node (lf 1417357) (lf 1080963973643788342) (lf 1417357) (lf 1417357)) (node (lf 12101532535098593321030) (lf 7896026214343152943150) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1712289) (lf 882795697723179044) (lf 1712289) (lf 1712289)) (node (lf 3375385) (lf 945832894944395276) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286731) (lf 3522841) (lf 9224416948942327840780) (lf 286731)) (node (lf 34637770711055) (lf 1144021519950659638) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035271) (lf 7600896323561772761134) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990885) (lf 1157540563961659428) (lf 1990885) (lf 1990885))) (node (node (lf 1187857) (lf 3293509) (lf 9076897040647423164430) (lf 1187857)) (node (lf 16443187381) (lf 8855220860888101011472) (lf 16443187381) (lf 16443187381)) (node (lf 5436448785) (lf 9372080996614564446262) (lf 5436448785) (lf 5436448785)) (node (lf 62129856700463) (lf 141303754604662) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 102265185861787) (lf 3482023) (lf 1107975676206366756) (lf 102265185861787)) (node (lf 16845856947) (lf 8043618171436002656284) (lf 16845856947) (lf 16845856947)) (node (lf 122609976631495) (lf 9372081009808703979598) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204444672183) (lf 108862657576996) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1368103) (lf 927827290380328988) (lf 9002956971651933814852) (lf 1368103)) (node (lf 2105529) (lf 9372080983420424912926) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 725164211797442572) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 6124958620587021942796) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221798021) (lf 3260709) (lf 7748371179367729233934) (lf 13221798021)) (node (lf 3288702993) (lf 1080977167783411747) (lf 3288702993) (lf 3288702993)) (node (lf 44535388872717) (lf 9150548926545760272430) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 141298385141798) (lf 16577798375) (lf 16577798375))) (node (node (lf 12147957893) (lf 3539277) (lf 7231925402294775332890) (lf 12147957893)) (node (lf 135802102669479) (lf 9372080975723843518480) (lf 135802102669479) (lf 135802102669479)) (node (lf 1522263958689046594) (lf 9298122885732774887482) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 16175145137) (lf 141303619682414) (lf 16175145137) (lf 16175145137))) (node (node (lf 14832345229) (lf 3187075) (lf 9076680881059448520742) (lf 14832345229)) (node (lf 12685107373) (lf 9372062967922403770396) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 9372081014206750490710) (lf 5973385241) (lf 5973385241)) (node (lf 2039929) (lf 135251071254566) (lf 2039929) (lf 2039929))) (node (node (lf 1035923583082487942) (lf 981891931754414110) (lf 9224471024023693590598) (lf 1035923583082487942)) (node (lf 11953832472922519257092) (lf 9371765736944066543656) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1826911) (lf 1098955282677243916) (lf 1826911) (lf 1826911)) (node (lf 115457138711701987074490430) (lf 7231862344203410636812) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 42334217805837) (lf 3522861) (lf 909824990793580558) (lf 42334217805837)) (node (lf 32439284441139) (lf 1144034160575987747) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 9150539922645040398388) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608430249) (lf 1157562555134066738) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14429659271) (lf 3391835) (lf 7231871364596804927524) (lf 14429659271)) (node (lf 3825655833) (lf 6346391615862070296604) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632900) (lf 9150539933640156676168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 9396142092) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1318945) (lf 3539327) (lf 1107976775717994534) (lf 1318945)) (node (lf 4228243487) (lf 6863008537417445982238) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 17248141326) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302006923448) (lf 134153572876356) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104984289445) (lf 1116985074618228776) (lf 9076897090125446414440) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 9298086847040151207976) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 1157533965415399438) (lf 17114587351) (lf 17114587351)) (node (lf 2105585) (lf 9224119711366920847372) (lf 2105585) (lf 2105585)))) (node (node (node (lf 43433863553039) (lf 3424567) (lf 945866981952339982) (lf 43433863553039)) (node (lf 64324987412517) (lf 6198817656675055681552) (lf 64324987412517) (lf 64324987412517)) (node (lf 113813078204559) (lf 9371873831031705026614) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980517037) (lf 111063963017286) (lf 16980517037) (lf 16980517037))) (node (node (lf 1515673) (lf 3211625) (lf 9224254832549881741348) (lf 1515673)) (node (lf 16711622825) (lf 8043537106642709839900) (lf 16711622825) (lf 16711622825)) (node (lf 14832804037) (lf 9372062994310682837068) (lf 14832804037) (lf 14832804037)) (node (lf 9298262528114529304756) (lf 137448483930126) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10773132748219717271556) (lf 1143993478645309456) (lf 945853785665323058) (lf 10773132748219717271556)) (node (lf 499769) (lf 8043699237328807100446) (lf 499769) (lf 499769)) (node (lf 122610245001371) (lf 14094180434) (lf 122610245001371) (lf 122610245001371)) (node (lf 13946306040904549089338) (lf 127557442535506) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 11068316686594672459788) (lf 1080959575597105187) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8486466157489772093634) (lf 9372080988917983051816) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827025) (lf 111061480194074) (lf 1827025) (lf 1827025)) (node (lf 3514795) (lf 891789699415851020) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3326235) (lf 6125012664882062114830) (lf 1597573)) (node (lf 11879702695) (lf 927851479636181059) (lf 11879702695) (lf 11879702695)) (node (lf 8560262142083443769540) (lf 9150485876150976970798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990851) (lf 1157560355171254308) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090458612408334) (lf 3227975) (lf 7305649328194964455450) (lf 10035389090458612408334)) (node (lf 9002857885867424759972) (lf 9150404794865009737744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 8043699252721969889338) (lf 14027448521) (lf 14027448521)) (node (lf 13503584177088541573198) (lf 115459526344786) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 119859250970779) (lf 3277173) (lf 7305712385186817523750) (lf 119859250970779)) (node (lf 1548349) (lf 9371783744745506291740) (lf 1548349) (lf 1548349)) (node (lf 16577650899) (lf 9150666041026793046100) (lf 16577650899) (lf 16577650899)) (node (lf 140204310421719) (lf 11006754852) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1324087979945549858) (lf 981891931620196380) (lf 9076843027138708570180) (lf 1324087979945549858)) (node (lf 9445588753034933305504) (lf 7895990182247599030312) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 747686058225090572) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245789) (lf 909805199449767948) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1368199) (lf 3211559) (lf 9076536752677232869390) (lf 1368199)) (node (lf 7583703057) (lf 1144027568137027662) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082885) (lf 9298140893534214635566) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 1157532868319674418) (lf 16577781927) (lf 16577781927))) (node (node (lf 14295474309) (lf 3162451) (lf 9076599809669085937690) (lf 14295474309)) (node (lf 135802505322675) (lf 9371648634557661675544) (lf 135802505322675) (lf 135802505322675)) (node (lf 133605361361107) (lf 9298140900131284402234) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 1157562559563251828) (lf 16443662547) (lf 16443662547))) (node (node (lf 52228882915343) (lf 3277179) (lf 891803993067012134) (lf 52228882915343)) (node (lf 12685058205) (lf 9150341752166807830558) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 9372063002007264231514) (lf 14564384981) (lf 14564384981)) (node (lf 66528305946681) (lf 13557448754) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 26940786663461) (lf 1144001175226703902) (lf 1108000970611015762) (lf 26940786663461)) (node (lf 125907840344261) (lf 8855274917277769089064) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087583) (lf 1157560353560641548) (lf 6376087583) (lf 6376087583)) (node (lf 1153061709118619838) (lf 738667312084975628) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 112710479126669) (lf 3457327) (lf 909834886398377998) (lf 112710479126669)) (node (lf 1378133375436873762) (lf 1144046255204073507) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1695823) (lf 9372080995515052818484) (lf 1695823) (lf 1695823)) (node (lf 136904835670185) (lf 141300801765444) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14429905055) (lf 3440993) (lf 747687705479266340) (lf 14429905055)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 119311307530437) (lf 9150548940839411433544) (lf 119311307530437) (lf 119311307530437)) (node (lf 1675407238955171892) (lf 84671925010446) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270353) (lf 711647910458277904) (lf 7748515314347014651954) (lf 270353)) (node (lf 12819325103) (lf 7527109338470707314718) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 11141390374) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827377979483) (lf 115462009143366) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1044931881915957412) (lf 963877534184423468) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12027664488512367419458) (lf 9298113868637915480104) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 17114587295) (lf 1157552657113350158) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 7748434228663000907788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 87420906365063) (lf 3350935) (lf 1107996568537972750) (lf 87420906365063)) (node (lf 11363716799950966136882) (lf 6862900443329807499280) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8191291231262545068174) (lf 8855401025763917086774) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15369609389) (lf 1157552660871446598) (lf 15369609389) (lf 15369609389))) (node (node (lf 32437673631771) (lf 3506539) (lf 9076689887159191650340) (lf 32437673631771)) (node (lf 67624059232283) (lf 8043555121041219354652) (lf 67624059232283) (lf 67624059232283)) (node (lf 1761367) (lf 8855401038958056620110) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 107762474844186) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125905692598437) (lf 981868287690563608) (lf 8560181070686570725444) (lf 125905692598437)) (node (lf 96718788214909369626001440) (lf 9150512888952648220702) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407790235) (lf 1319022) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578660539) (lf 137453047332946) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11879686285) (lf 1144009971319816227) (lf 11879686285) (lf 11879686285)) (node (lf 8486466157489704943750) (lf 6715425586424339398702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810641) (lf 141297579835418) (lf 1810641) (lf 1810641)) (node (lf 3293455) (lf 945866981818122252) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 2483134469) (lf 3522845) (lf 8559982882616152113166) (lf 2483134469)) (node (lf 12819226767) (lf 1144024264971190339) (lf 12819226767) (lf 12819226767)) (node (lf 1044953874766045382) (lf 9150512897748741242926) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15638241477) (lf 1157522971909570598) (lf 15638241477) (lf 15638241477))) (node (node (lf 114910844559503) (lf 3408201) (lf 9076536759274302636058) (lf 114910844559503)) (node (lf 65424633258023) (lf 7600959357463881646096) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948557) (lf 9298086856935755857978) (lf 16174948557) (lf 16174948557)) (node (lf 13503584176538449985582) (lf 1108000967859552338) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10478020867438799962124) (lf 3252619) (lf 9002812839971183280166) (lf 10478020867438799962124)) (node (lf 8389107771) (lf 8043735265026314502172) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 8855419057754612645974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 97867675353126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 127005338443943) (lf 783713199668355102) (lf 1044946177512767558) (lf 127005338443943)) (node (lf 680003) (lf 9297942731852075089960) (lf 680003) (lf 680003)) (node (lf 16980353243) (lf 1157533965281181708) (lf 16980353243) (lf 16980353243)) (node (lf 139104664395965) (lf 6051225687487578062860) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1812045835) (lf 3326247) (lf 909818393723715598) (lf 1812045835)) (node (lf 16174686383) (lf 981902379597906006) (lf 16174686383) (lf 16174686383)) (node (lf 13758980293) (lf 9298276001523035996206) (lf 13758980293) (lf 13758980293)) (node (lf 66528037642313) (lf 111062621102130) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 116558702772356) (lf 3293523) (lf 9076680874462378754074) (lf 116558702772356)) (node (lf 12819292327) (lf 9371765728147973521432) (lf 12819292327) (lf 12819292327)) (node (lf 1089988771796639938) (lf 9372080998813587701818) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16577880243) (lf 90169349013516) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613844549646) (lf 3416479) (lf 111061815377958) (lf 10551960982613844549646)) (node (lf 1564735) (lf 7379481342685233922078) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 9372081028500401651824) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 134152364916786) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 89464347826477860678582308) (lf 900812289283219496) (lf 134153975529582) (lf 89464347826477860678582308)) (node (lf 125907571875973) (lf 7896107275837910876200) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523604047) (lf 1157515273717448718) (lf 8523604047) (lf 8523604047)) (node (lf 2105473) (lf 6567788564747913576460) (lf 2105473) (lf 2105473)))) (node (node (node (lf 774704907479523460) (lf 3227955) (lf 9002893891570336563214) (lf 774704907479523460)) (node (lf 102266796671155) (lf 1144050653250650179) (lf 102266796671155) (lf 102266796671155)) (node (lf 61029271330831) (lf 9150485880549023481910) (lf 61029271330831) (lf 61029271330831)) (node (lf 9150634525732254580904) (lf 1157540566109143108) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 117659959279768) (lf 3539297) (lf 7231925407792333471780) (lf 117659959279768)) (node (lf 12416639157) (lf 7822131141761518780444) (lf 12416639157) (lf 12416639157)) (node (lf 14832804051) (lf 9150566955237920948296) (lf 14832804051) (lf 14832804051)) (node (lf 136905641074869) (lf 107761669537806) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319057) (lf 783705504496336912) (lf 9002902918560800620594) (lf 1319057)) (node (lf 12819292319) (lf 8855274911780210950174) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 13154656324) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727731871803) (lf 135253218738246) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12550791341) (lf 837765192699297838) (lf 12550791341) (lf 12550791341)) (node (lf 118211393167559) (lf 8855419032465845207080) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 1157560353694859278) (lf 761945) (lf 761945)) (node (lf 3285391) (lf 7748515293456293724172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 113810124955783) (lf 3473729) (lf 9002956941965119864846) (lf 113810124955783)) (node (lf 103915996995749) (lf 8855148803294062952464) (lf 103915996995749) (lf 103915996995749)) (node (lf 999912930287337614) (lf 8855419040162426601526) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 131956697825452) (lf 1157562556476244038) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 50031738740763) (lf 3260783) (lf 1098989370759610404) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 8043591149838238384156) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12618104422856315822162) (lf 8855419053356566134862) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1684415537923153974) (lf 127553684439066) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 99517413499013) (lf 756690503801831452) (lf 945866985576218692) (lf 99517413499013)) (node (lf 1564833) (lf 8043744273325080887326) (lf 1564833) (lf 1564833)) (node (lf 9224371956933029609626) (lf 16510099574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1144052860663316666) (lf 137454523727976) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1417381) (lf 927841584031383587) (lf 1417381) (lf 1417381)) (node (lf 57729259987013) (lf 7379517380278345973806) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105561) (lf 1157516374705487908) (lf 2105561) (lf 2105561)) (node (lf 3457297) (lf 1107996568403755020) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11074117765) (lf 3522847) (lf 6125057700878335901710) (lf 11074117765)) (node (lf 3288719401) (lf 963883575726948387) (lf 3288719401) (lf 3288719401)) (node (lf 113263389532354) (lf 9298113871936450363438) (lf 113263389532354) (lf 113263389532354)) (node (lf 1876133) (lf 1157533967026012198) (lf 1876133) (lf 1876133))) (node (node (lf 936845490254913676) (lf 3391821) (lf 7305658335394219212826) (lf 936845490254913676)) (node (lf 101717107957927) (lf 9371873810140984098832) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948497) (lf 9298113878533520130106) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132323012656) (lf 141302814326888) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10537361549) (lf 3449251) (lf 909834888008990758) (lf 10537361549)) (node (lf 4094009373) (lf 9298140883638609985564) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 9150666042126304673878) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968232630) (lf 115459861659686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 127005875364007) (lf 927828389891694622) (lf 1126010970805583942) (lf 127005875364007)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 141300801306636) (lf 14832803997) (lf 14832803997)) (node (lf 69827243663455) (lf 8559982881516640485388) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 24740152582149) (lf 3506473) (lf 9002758783581515202574) (lf 24740152582149)) (node (lf 11879653521) (lf 1144031961552699459) (lf 11879653521) (lf 11879653521)) (node (lf 13758980237) (lf 8043618184630142189620) (lf 13758980237) (lf 13758980237)) (node (lf 1621357445551554600) (lf 1157552659529269298) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10671562887) (lf 3359063) (lf 9076689881661633511450) (lf 10671562887)) (node (lf 9076653869361651925158) (lf 9372026936926361485336) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48933972369477) (lf 9150512912042392404040) (lf 48933972369477) (lf 48933972369477)) (node (lf 9224480056519836713138) (lf 108861046964236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122606218076303) (lf 3539325) (lf 945847188595556390) (lf 122606218076303)) (node (lf 8523341883) (lf 9150368773764572102686) (lf 8523341883) (lf 8523341883)) (node (lf 14564270233) (lf 137449759055994) (lf 14564270233) (lf 14564270233)) (node (lf 136905641107641) (lf 13557596228) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 101716168335525) (lf 954855485616971816) (lf 9076843034835289964626) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 9150503887250951602216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 1157522970298957838) (lf 14967070927) (lf 14967070927)) (node (lf 1056881) (lf 7748380185467472363532) (lf 1056881) (lf 1056881)))) (node (node (node (lf 918828892453707908) (lf 3391797) (lf 7748524301755060109326) (lf 918828892453707908)) (node (lf 133053390700723) (lf 6862891436130552741904) (lf 133053390700723) (lf 133053390700723)) (node (lf 114912858300615) (lf 8043708257722201391158) (lf 114912858300615) (lf 114912858300615)) (node (lf 199019792810091) (lf 1107993271278157892) (lf 199019792810091) (lf 199019792810091))) (node (node (lf 153935386247193) (lf 3260771) (lf 909834887874773028) (lf 153935386247193)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771141) (lf 9372062992111659581512) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298276040563618513108) (lf 127552879132686) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351717) (lf 927820693310562320) (lf 111062620684338) (lf 1351717)) (node (lf 17114325151) (lf 7527172388865490616350) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066955) (lf 1654817) (lf 122610245066955) (lf 122610245066955)) (node (lf 67627146502203) (lf 1654894) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1523884) (lf 927837185984978990) (lf 1523884) (lf 1523884)) (node (lf 127007083520135) (lf 9298239969427482083368) (lf 127007083520135) (lf 127007083520135)) (node (lf 1056849) (lf 1157522971104264218) (lf 1056849) (lf 1056849)) (node (lf 3350935) (lf 9076680866765797359628) (lf 3350935) (lf 3350935)))) (node (node (node (lf 927828394321764486) (lf 3178821) (lf 9003056021156922195982) (lf 927828394321764486)) (node (lf 134702322573477) (lf 9150341744470226436112) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965263) (lf 9298239977124063477814) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929871) (lf 17248632942) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 102815008792731) (lf 3375473) (lf 1044925280886259748) (lf 102815008792731)) (node (lf 12819325107) (lf 9371765730346996776988) (lf 12819325107) (lf 12819325107)) (node (lf 14564384979) (lf 9150666037728258162766) (lf 14564384979) (lf 14564384979)) (node (lf 136905775538391) (lf 137449289236506) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1026919682631073957) (lf 837755297094647836) (lf 1107996572161851460) (lf 1026919682631073957)) (node (lf 1548449) (lf 9371927861033094037534) (lf 1548449) (lf 1548449)) (node (lf 6241869909) (lf 16778272890) (lf 6241869909) (lf 6241869909)) (node (lf 68727732084829) (lf 135256305746036) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11879686309) (lf 1116992771199623222) (lf 11879686309) (lf 11879686309)) (node (lf 12101532535098593321028) (lf 8855256906177794457646) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9445732885817342951584) (lf 1157532867380150308) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408153) (lf 9002956940865608237068) (lf 3408153) (lf 3408153)))))) (node (node (node (node (node (lf 548875) (lf 3244315) (lf 1107962482066833420) (lf 548875)) (node (lf 61026049777679) (lf 918836583665786938) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906183) (lf 9371783754641110941742) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876163) (lf 1157552658589745188) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854093) (lf 3342661) (lf 9224470993237368012814) (lf 26939175854093)) (node (lf 12685058213) (lf 9150368766067990708240) (lf 12685058213) (lf 12685058213)) (node (lf 5436416017) (lf 8043681238323460374586) (lf 5436416017) (lf 5436416017)) (node (lf 69826438324303) (lf 141304023040122) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 119857371906203) (lf 3506545) (lf 9224471005331995918372) (lf 119857371906203)) (node (lf 138001260109979) (lf 8855274910680699322396) (lf 138001260109979) (lf 138001260109979)) (node (lf 14967038163) (lf 9371909876321398472788) (lf 14967038163) (lf 14967038163)) (node (lf 136905775440087) (lf 13557334052) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 30239724216359) (lf 954870333855924252) (lf 9076743947946906239044) (lf 30239724216359)) (node (lf 1450145) (lf 7379481348182792060968) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 1157509776025010188) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227422780) (lf 6567680478356856487948) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1171591) (lf 3309861) (lf 8560027918612425900046) (lf 1171591)) (node (lf 7583703085) (lf 1117005965339246659) (lf 7583703085) (lf 7583703085)) (node (lf 51132458639373) (lf 9371909855430677545006) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257863) (lf 1157559255793827878) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295441541) (lf 3359055) (lf 7305712378589747757082) (lf 14295441541)) (node (lf 16577405111) (lf 5829873772398985314328) (lf 16577405111) (lf 16577405111)) (node (lf 1522266157712302146) (lf 9371909862027747311674) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153054011328954544) (lf 141303753916526) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 8117414157133615939724) (lf 3195259) (lf 9224254833649393369126) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 9372080982320913285148) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 9150666044325327929434) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 137450094542886) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981128999046) (lf 1080950779503992862) (lf 1044950575827714130) (lf 1035927981128999046)) (node (lf 11953868501719538221060) (lf 7379535391378320605224) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6376087639) (lf 1157559254048997388) (lf 6376087639) (lf 6376087639)) (node (lf 140204578889951) (lf 7305649320498383061004) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 86321394720901) (lf 3359023) (lf 7748434229762512535566) (lf 86321394720901)) (node (lf 11289668611578937106466) (lf 1144034160575987779) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 13758931085) (lf 9371900851529957670964) (lf 13758931085) (lf 13758931085)) (node (lf 136905372803273) (lf 891820483057057825) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429905049) (lf 3318163) (lf 7305658340891777351716) (lf 14429905049)) (node (lf 8120639543) (lf 6420178592157042720796) (lf 8120639543) (lf 8120639543)) (node (lf 12544200349672429731908) (lf 9298113886230101524552) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727329169461) (lf 134149814779916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 270367) (lf 119859854393379) (lf 9076897053841562697766) (lf 270367)) (node (lf 8523341871) (lf 8043600158137004769310) (lf 8523341871) (lf 8523341871)) (node (lf 67626206978075) (lf 10805788698) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445854496202495295672) (lf 135253084520516) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128105521160357) (lf 1144006672785104936) (lf 1108019656671527022) (lf 128105521160357)) (node (lf 1630279) (lf 9371873823335123632168) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 111061480095758) (lf 14967038111) (lf 14967038111)) (node (lf 3162371) (lf 7231925394598193938444) (lf 3162371) (lf 3162371)))) (node (node (node (lf 43433863667727) (lf 3473719) (lf 1044946173754671118) (lf 43433863667727)) (node (lf 64325255864357) (lf 6420178585559972954128) (lf 64325255864357) (lf 64325255864357)) (node (lf 122609439694991) (lf 8855392018564662329398) (lf 122609439694991) (lf 122609439694991)) (node (lf 16174915757) (lf 141300801781830) (lf 16174915757) (lf 16174915757))) (node (node (lf 1777817) (lf 3309929) (lf 909835987386417188) (lf 1777817)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 16443482325) (lf 9372081008709192351820) (lf 16443482325) (lf 16443482325)) (node (lf 9298276040562678857908) (lf 90170288537626) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10773132750418740527108) (lf 1143993478645571600) (lf 9003056040948131495986) (lf 10773132750418740527108)) (node (lf 499761) (lf 7896134291938117009438) (lf 499761) (lf 499761)) (node (lf 138003407855819) (lf 17248698450) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204713140467) (lf 14093762642) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1351112876781576228) (lf 1080959575597277230) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 7896134315035445444742) (lf 8043618180232095678508) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2105567) (lf 141300801421338) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 9002902897670079692812) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 6567734522651896659982) (lf 1597575)) (node (lf 11879702671) (lf 981894683016511560) (lf 11879702671) (lf 11879702671)) (node (lf 972891882211819716) (lf 7896134300734210031662) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 133056343867586) (lf 1125990077601628196) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 10035389090458612408332) (lf 3260743) (lf 909817295017377818) (lf 10035389090458612408332)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 16174948559) (lf 7896134307331279798330) (lf 16174948559) (lf 16174948559)) (node (lf 13503584177088541573166) (lf 141301337931858) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1286173) (lf 3309941) (lf 909824992404193318) (lf 1286173)) (node (lf 4094124085) (lf 9371846795140289593372) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068487) (lf 9372026969911710318676) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 134151425392676) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1324087980348203042) (lf 1135014318951071772) (lf 9224416979728653418564) (lf 1324087980348203042)) (node (lf 1597507) (lf 8043564134837543878696) (lf 1597507) (lf 1597507)) (node (lf 8389369885) (lf 801729253753634828) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 7748272099076415275020) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1630343) (lf 3227943) (lf 9224110705267177717774) (lf 1630343)) (node (lf 11879702701) (lf 1144030862041055267) (lf 11879702701) (lf 11879702701)) (node (lf 14027432139) (lf 9371927869829187059758) (lf 14027432139) (lf 14027432139)) (node (lf 15503777959) (lf 891810593559330866) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295670941) (lf 3195219) (lf 7305793443383040573466) (lf 14295670941)) (node (lf 12282388647) (lf 6862900447727854010392) (lf 12282388647) (lf 12282388647)) (node (lf 133605361377491) (lf 9371927876426256826426) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1157562559697469558) (lf 16443662515) (lf 16443662515))) (node (node (lf 52231030431771) (lf 3309947) (lf 9002902911963730853926) (lf 52231030431771)) (node (lf 16980091061) (lf 6862963501421172195358) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 9372081016405773746266) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950943288) (lf 115460666966066) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31338833174565) (lf 1144001175226966046) (lf 127556905713768) (lf 31338833174565)) (node (lf 112713432342661) (lf 9150422822457658785832) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376054863) (lf 1157562552583929868) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 9002749775282748817420) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 112711552868493) (lf 3506479) (lf 7748515294555805351950) (lf 112711552868493)) (node (lf 102816619602099) (lf 1144046255204073539) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523106831) (lf 8043618185729653817398) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063176) (lf 945863679390810145) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14429905031) (lf 3473761) (lf 9002758795676143108132) (lf 14429905031)) (node (lf 3825541145) (lf 7379409283991684235292) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 9298122893429356281928) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576213) (lf 90169483231246) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1319071) (lf 756683906732064784) (lf 882803390882021426) (lf 1319071)) (node (lf 12819325087) (lf 7600896314765679738910) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 17248337958) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827377979451) (lf 127556637229126) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1044936279962468516) (lf 981879282806915107) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1468216364308684866) (lf 8855401018067335692328) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778333) (lf 141296774529038) (lf 778333) (lf 778333)) (node (lf 3227907) (lf 801717706868277260) (lf 3227907) (lf 3227907)))) (node (node (node (lf 96216999387271) (lf 3375425) (lf 1126010967047487502) (lf 96216999387271)) (node (lf 101716973740197) (lf 7379409277394614468624) (lf 101716973740197) (lf 101716973740197)) (node (lf 936862535504150670) (lf 9150548930943806783542) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16980222125) (lf 141300532625478) (lf 16980222125) (lf 16980222125))) (node (node (lf 50029859676187) (lf 3162479) (lf 945866983428735012) (lf 50029859676187)) (node (lf 67624193450035) (lf 9297933718055750565916) (lf 67624193450035) (lf 67624193450035)) (node (lf 65426781003847) (lf 9150548944137946316878) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440148023) (lf 108861986488346) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99517145063557) (lf 1143997876692082712) (lf 891820485741428804) (lf 99517145063557)) (node (lf 1564861) (lf 9371873817837565493278) (lf 1564861) (lf 1564861)) (node (lf 9224371956933029675210) (lf 2105454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 138005018534075) (lf 15570157672) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1450157) (lf 1144009971319988270) (lf 1450157) (lf 1450157)) (node (lf 1646665) (lf 7600869301964008489006) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 1157560354500165658) (lf 2105565) (lf 2105565)) (node (lf 3375377) (lf 1044946173620453388) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 4630618117) (lf 3359007) (lf 693632415322816526) (lf 4630618117)) (node (lf 855780697969049742) (lf 981896874993221667) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1044953874766045380) (lf 9298086850338686091310) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15638241445) (lf 882796797234806822) (lf 15638241445) (lf 15638241445))) (node (node (lf 792721505079378060) (lf 3424585) (lf 9224110711864247484442) (lf 792721505079378060)) (node (lf 65425170161703) (lf 9150485859658302554128) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432081) (lf 9371873833230728282170) (lf 14027432081) (lf 14027432081)) (node (lf 1974385) (lf 1157560358258262098) (lf 1974385) (lf 1974385))) (node (node (lf 10478164982626875817996) (lf 3277175) (lf 9076599816266155704358) (lf 10478164982626875817996)) (node (lf 4094074925) (lf 9371900838335818137628) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 9150566962934502342742) (lf 1777753) (lf 1777753)) (node (lf 135805189939383) (lf 107763280150566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875314855) (lf 783713201077731358) (lf 111063962861638) (lf 127005875314855)) (node (lf 1614019) (lf 9371729708147047514152) (lf 1614019) (lf 1614019)) (node (lf 14832853149) (lf 111060069916684) (lf 14832853149) (lf 14832853149)) (node (lf 9445872513900345000124) (lf 6125012663782550487052) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1812062219) (lf 3375401) (lf 7748380186566983991310) (lf 1812062219)) (node (lf 11879686313) (lf 1080981565829988419) (lf 11879686313) (lf 11879686313)) (node (lf 112713566560397) (lf 9372062977818008420398) (lf 112713566560397) (lf 112713566560397)) (node (lf 66528037642281) (lf 111062620839986) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 116560313417880) (lf 3342675) (lf 909835986715328538) (lf 116560313417880)) (node (lf 135802505322663) (lf 8043618169236979400728) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089990970819895490) (lf 7600977402648716738632) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16846315731) (lf 91268860657676) (lf 16846315731) (lf 16846315731))) (node (node (lf 10671579279) (lf 3441021) (lf 1098989370893828134) (lf 10671579279)) (node (lf 4228341815) (lf 7600842271570151194654) (lf 4228341815) (lf 4228341815)) (node (lf 16711885013) (lf 9372081032898448162936) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554777) (lf 135251876560946) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10920940896786848227366) (lf 900827139132686376) (lf 135253487173742) (lf 10920940896786848227366)) (node (lf 125908377247941) (lf 9150485872852442087464) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 747675612126429198) (lf 6375989279) (lf 6375989279)) (node (lf 1056895) (lf 7231871351402665394188) (lf 1056895) (lf 1056895)))) (node (node (node (lf 918820095555379332) (lf 3277107) (lf 9076680867865308987406) (lf 918820095555379332)) (node (lf 1089973376620331187) (lf 1144052856904466556) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12322920488879407095878) (lf 9371846809433940754486) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 9150666052579047833768) (lf 1157552660737228868) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 117659959230598) (lf 3162467) (lf 7305712384087305895972) (lf 117659959230598)) (node (lf 12416639145) (lf 7895918118056491204636) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 9371927884122838220872) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 108861181181966) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 837748700024881168) (lf 9076689894855773044786) (lf 303139)) (node (lf 17114325175) (lf 9150422816960100646942) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 17248583748) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243630683) (lf 137452242026566) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 12483674284) (lf 900815587818102830) (lf 12483674284) (lf 12483674284)) (node (lf 127007486189767) (lf 9150566937645734903848) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 1157562552718147598) (lf 761937) (lf 761937)) (node (lf 3293443) (lf 8560172032700990390284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 113811198697607) (lf 3506497) (lf 9076743918260092289038) (lf 113811198697607)) (node (lf 12685058227) (lf 9150296708473952649232) (lf 12685058227) (lf 12685058227)) (node (lf 1712209) (lf 9298140897932261146678) (lf 1712209) (lf 1712209)) (node (lf 138554572898476) (lf 115462278226002) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 50031738707979) (lf 3285391) (lf 1107996570014367780) (lf 50031738707979)) (node (lf 12685107379) (lf 6863008536317934354460) (lf 12685107379) (lf 12685107379)) (node (lf 12618104422856315822150) (lf 9150566958536455831630) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 1684412239320891446) (lf 10335666202) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 125906229502117) (lf 774704900767768604) (lf 1044946177378549828) (lf 125906229502117)) (node (lf 2105535) (lf 8855419026968287068190) (lf 2105535) (lf 2105535)) (node (lf 9224362949183415074970) (lf 17248993398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1135045111048782010) (lf 16375513198) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 12684992653) (lf 963870381587324982) (lf 12684992653) (lf 12684992653)) (node (lf 57729796874309) (lf 7600878309163263246382) (lf 57729796874309) (lf 57729796874309)) (node (lf 1777825) (lf 801730904430362660) (lf 1777825) (lf 1777825)) (node (lf 3490065) (lf 1126010966913269772) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 13221601413) (lf 3178789) (lf 7231862345302922264590) (lf 13221601413)) (node (lf 3288719377) (lf 963883575726948419) (lf 3288719377) (lf 3288719377)) (node (lf 119860459299010) (lf 9371900848231422787630) (lf 119860459299010) (lf 119860459299010)) (node (lf 16443547845) (lf 141300801519654) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537345157) (lf 3440973) (lf 909818394529021978) (lf 10537345157)) (node (lf 12416639155) (lf 9371900831738748370960) (lf 12416639155) (lf 12416639155)) (node (lf 1728595) (lf 9371900854828492554298) (lf 1728595) (lf 1728595)) (node (lf 111225898279995991730552880) (lf 1157559260223012968) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12684861595) (lf 3506553) (lf 7748515307749944885286) (lf 12684861595)) (node (lf 8389107757) (lf 9371927859933582409756) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 9372026971011221946454) (lf 5973401625) (lf 5973401625)) (node (lf 9150697582724241866934) (lf 127554489745446) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 127005338427527) (lf 927828389891956766) (lf 9002956972751445442630) (lf 127005338427527)) (node (lf 1613893) (lf 7896026211044618059816) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 1157540562351046668) (lf 16980353229) (lf 16980353229)) (node (lf 69827243663423) (lf 9076491715581447454732) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 24740957921293) (lf 3375405) (lf 9076545759876487626766) (lf 24740957921293)) (node (lf 16174686377) (lf 1080983764853276707) (lf 16174686377) (lf 16174686377)) (node (lf 14027432133) (lf 7822320306140008218676) (lf 14027432133) (lf 14027432133)) (node (lf 1621361843598065704) (lf 141299190448178) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 12282224793) (lf 3424599) (lf 1107970178648227866) (lf 12282224793)) (node (lf 1515577) (lf 9372062965723380514840) (lf 1515577) (lf 1515577)) (node (lf 51132995625029) (lf 9298086864632337252424) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 13557137420) (lf 2007157) (lf 2007157))) (node (node (lf 12819095695) (lf 3359103) (lf 9002956955159259398182) (lf 12819095695)) (node (lf 4228309039) (lf 9297942726354516951070) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 10805673996) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 115461874925636) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104447402149) (lf 963862685005930536) (lf 1098993765584846930) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 7896134297435675148328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 882794047180668942) (lf 17114587355) (lf 17114587355)) (node (lf 2105599) (lf 747674511339733004) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1171471) (lf 3424565) (lf 8560181040999756775438) (lf 1171471)) (node (lf 1482805) (lf 7379400270195359711248) (lf 1482805) (lf 1482805)) (node (lf 114912858300559) (lf 8855364996966898057270) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517093) (lf 1157560357318737988) (lf 16980517093) (lf 16980517093))) (node (node (lf 1261056277933719577) (lf 3309923) (lf 7748515306650433257508) (lf 1261056277933719577)) (node (lf 12416622745) (lf 9297870667660967264284) (lf 12416622745) (lf 12416622745)) (node (lf 14564368581) (lf 9372081006510169096264) (lf 14564368581) (lf 14564368581)) (node (lf 9298276040563618513076) (lf 9530359822) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139809902597) (lf 963877532305375248) (lf 1098989371699134514) (lf 29139809902597)) (node (lf 516157) (lf 7600959365160463040542) (lf 516157) (lf 516157)) (node (lf 138003676356819) (lf 1654945) (lf 138003676356819) (lf 138003676356819)) (node (lf 13946306041455445885018) (lf 16376217716) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1523886) (lf 954858784151855150) (lf 1523886) (lf 1523886)) (node (lf 127008023109831) (lf 9372026945722454507560) (lf 127008023109831) (lf 127008023109831)) (node (lf 106390194915959185433296928) (lf 1157532866709061658) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3416479) (lf 9224254819355742208012) (lf 3416479) (lf 3416479)))) (node (node (node (lf 927837190414786694) (lf 3195205) (lf 9076842997451894620174) (lf 927837190414786694)) (node (lf 16443154611) (lf 7379472327789397770256) (lf 16443154611) (lf 16443154611)) (node (lf 5436465169) (lf 9372026953419035902006) (lf 5436465169) (lf 5436465169)) (node (lf 62129856929839) (lf 134153975529505) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 120407194837147) (lf 3408241) (lf 9076843009546522525732) (lf 120407194837147)) (node (lf 12819325083) (lf 7379535384781250838556) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415303) (lf 9298239990318203011150) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 91270471270436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1026915284316102788) (lf 878304192388087836) (lf 1126010970671366212) (lf 1026915284316102788)) (node (lf 2105533) (lf 9298239963929923944478) (lf 2105533) (lf 2105533)) (node (lf 6241869901) (lf 17249026170) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084797) (lf 137455329034356) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 11611185293) (lf 1135007169977540662) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 9150404811357684154414) (lf 114912455614661) (lf 114912455614661)) (node (lf 876611) (lf 1157533966891794468) (lf 876611) (lf 876611)) (node (lf 3424537) (lf 9076743917160580661260) (lf 3424537) (lf 3424537)))))))
set_option maxRecDepth 524288 in
private def p41275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c2619c7c50f8249524fdc5ef0bce48442b887c10c120ddc0c48ddd1c760e54301839b030a05643e183890dba1b7c12f84e9051602c47168df90022006401382171b7a076c01b81e1048f00248f48166831317bc2f392110ae20e6c2a181590f861f043df89fb0c0618243b982e91866479c9268e930dba1b7c0c4828f052a3a5c31586250e3a39ac74584ed072631cc12388330fb222441e883f509d23952639c2071b96009c4fbc0b10021091e0ac92670315062630186090f821f0c36f825f0dba090c0c281590f8a17d42f3838506ee091c42888530f921f3443e882d1116244c93482bd1d2e27dc63984ed0a2a3a2c37c86f707be0f6c62f81890c6e18ec6294c5f8d161a0c62f52698c0618243e087c30dbe05643128e8b031a499e0d8828b1c0927de8fd8dcb09760e6c0c2838506ee0af44fb8c730c6200ac232841d07ce108c1f783ab07463952926c6090c061f0c3e08395249a129c25d86dd1ae547ee0ac91faa4cb1f0c3df828f052a1c74755524d8c12180c0ac87c30f8222d43ec88590496097c36f8d72a3cf1f0c3e08e8f1d4a0e5436e86df0976097c8f34c338bde179c2b8854318664932931c4ed0951493e2779244a49b359c301924f072a180c25388ad0f9221f4926524f8982493a92ec3950d861b048f3c24b2486129a67fc8c7116930ce2f785e70ae2359c1ca86030a861f143e187c10f7e30cc42b88590faa1f6446e88b5094e479c67f925d1a6619f49288d02a4bb33fc3e287c10f7e1b0469a867d24b933fe3e287c10cf61a1c93186c124a233fa931c7c50f861f049288cfc98670ba42f785e70ae2150c0ac87c50f861f043df824b1866498c9328d311a6e1a0c92c8c34a4cb0e543629260a4bf497c3005263872a1b1c930c601094e497e46e925b91ee22ca619c7c50f861f043df8c3324b619f433f925f24b230da92fc7c50f821efc361925da4a2341292dc7c50f861f043df8d330d8634d2619c7c50f8219ec344925b0d864964619525b8f8a1f0c3e08c3124b3075433952578042060a92ac1f50ce531ce30181590f8a1f0c3df85f50bce189c28a8e6b13ee06340c781ab0cb20fbc1e786850d1631fa4fdd21113f61aac358876f18e6359a929c7c50f82494620c86709937085c0ef4c818f8a1f0c3df8c8318f61a046304c73830a090c1bb8385057a18142f785e70ae20e6c2a187c50f82326c6408ea50ce2108c20c8435087a396c6d3801724a23aac3e287bf0bea179c28a8e7109de31b4639868118b549461ca818507120ddc92884a9115a1f240ef887d042e0e9401583ef07d14946276802f07d9320664d818504860ddc1c282bd1901493e3e287c1193a3962926c3950f8a1f043388423086a10f472c8da324971304924c017075132060ac854319021f5441881df0402063a640c3950f861f0442b88b30492320425352478c0220b449488d8a473008c0084c9d886a19c264dc2951aed2e663e187c119361b0c64e49ff916a129a4fdd2110bde179c2b8839b0a8605643e187c10f7e1dcc174860f13f60a3c14a871b1d2e0e5491f84a70c32187445a8eab1c1a1f6442c921293f7090c0c287c50f861f043df838506ee2e6492382bd24720e441ca89fb13fa27fc5018e551d1e1a0c30f92270d863a4a923c1590f861efc38c851309da49147358393241549161ca84a9049a490e45a88c710b12e660ac87c30f7e17fc126885110b21f243ec881f116a490c2548b9909da1c62921c1590c32186c30e86111d2639547028e8b003209940d881649733056412688590fb222d42ff84a7173212a2920c14301b12e660c2824306ee0e1415e8b99247d47ee103818e9733090c0c287c30f7e0e241c2837f0c32186c30e8611051a072c5cc91f717461bac5d24b99870a0e240c281cb098237f48fd8265173148fe30c861b1d56130472f49f78f861efc1ca89fd140627dc3758e96a473056490552118f821efc1ce86b70ace1dcc17483052422183c91992391c7148f64948852a47706c40c6523982b23a1414a824d10a61f3430e8611105a47f40c6523782b20a54905c6012416093291ac01f002148ce3e187bf2463143438c52118d6e159c3e087bf0ee60c149084c818d8a1b1c640522f905a1f34429824ca45b008405d522b8c061f143e185f90bea189c2078658a4530084008522782b2091c912c18f2447475c42952219d56487e14a824ca43b2374300521b90a24866492881ea42f484c9058600a42b07ec339521384ca092a908d2110c061f143e085f90bde0e2c1c2837f241a19cc0fa81fb051a049c225802309b202ea908c603241f1f143e08670a41b1f0c3e084db0db9482e46e920991ee215a903c6251d4d48163788c36a4071bc4900c6ef1a0547fe3e187c104fa1b7a8fece03036239ea8fdcdfd0362395a8fcc02b002147de70581b11d3d2f6e3e287c30f7e2f8c5ed8683172547d6492887ca3e71f0c3df85090e3147c60538010a3df1f0c3df89d313de1bb44f451ed804e00428f5c27f0dbd47a640f89250f8d479e0ac8600a3cb18041e991e391b24786494888a8fa31f448efc8db0c012fbe3e187c117de30543618c16a3bb33ec3418cf4a3b7142c25c51d9922a236a8ebc929105947561fa8e58a3a70e4c73351d1836238228e7c159031d4736316871aa397056c12351c982b60922251c3950945) (q (ReplayFast.packedGroup 6 0x1efc3b8856b031149ae41a926b07a14b9628592d8a5c700bc96c52e18f7e17242fe52df8c921d1a96ec23702d20722577d2dd062a0c4457752dd95d20c7c58552db8f7614742d385dea5b30e641f652cf89264b3a96bc5e708e54b561bb85e702854b4e2ef87a1127e2322966c1510b2e4b32968d2c70ae14b3e1d5840ea59b16f42fe52bb872e12342de92cd257617f420c853507894b362c8859307894b2e20c846ca59321c41b652bb891a4aec2fe52c7896612d435b8574a58b186c1e14b5f96be01940318b3496bf2d7c0308c08a58707240e9862903514b061cb83c2a57f05a40e952bd8d521c6a95dc40108d94ae61cc83d900211c7638e86090e414ade3068010a56b1f9c46a52b18afa4ac2420c93510814ac62d392b0a56705442d08053024d4ac628c84a10bbe131c46592af926a22e2468c7e511a2177a451c8d3114524fe4a0893ea55b10642b8485d926a217294cc53b0e8937f60189298900f24544034dfb9bfa37ec1c652ab8422077a954c6b904b9362e32687469b13362c6c4838ca54f0d2c0ef4e0f9c1e38441c6485f923a217a952c6b10c1d4a8e355860ea54305a4195828ca53f1844307529d865608dc1c6529b8a6a124c1d5841685030a040de8180a50f0e5c94352998c5e06a294bc27b01654a5635c860e93f727ec416529383ea0772948c82f0fd724543f5528f87361082946c30503bd0f961cc83e48f4b1edc2da87a4a5171ef434f928986da240c4828874a50f136425b5285926a23fa458c8b125072454495528183f6015293fc1f300a949f64a088bca4f7491c0c5523391b218025d7c54f1b212eb60c287c10f7e0e241c2815d0362072c5dd874b17711d762fc838b0712013c04c47518f821efc3a887530eb21d746974ba78f8a1f0c5d78ba70c6a2eb23abc6b324651d463e087bf0eae32bc3a88cb48eaf1d5c3a58caca4f349041e75277918e22423e7c7cf001149d614780d88fbb20d425487dd116d49ce90c882aa43f1f143e1921ea4e31f7444347d980121f5e3ec87d6a4df1f7441a526d906a0f4c935c7dd112549a61ca8beca4cf142c92ac02f01b148be0ac922f031d48960ac8295244a4842925c39302b21f143e1864f0ca20fbc0d583cf0316490644888c7106548863e287c30c7218ec63d4d91872a364290fc6390c7634726c8c4ef17db0f4c2548b9b911627ee49488ae831305643e287c10f7e06243ba877105d21814304860d0d561ac435b86b913f62e6c5f68e411c7637747168395098219c43398c33084607ec6fc8d91003200d4634c3a918cb21f43e487c78f8e00225f6c2e918d206141bb8385057a0ba40ac87c50f861f041bf86710ce630cc21181e103aa07ec1468bed1cb63194705801910a21f2440f8163035619448fb4bed872a056490f921324362fb290fce0d243e484443e892510a12fb60ac87bf04ca2fb40b382950032397a90fc3951bfa492c6c54bed84ca30ec5f68d9f8d12482a634c1590f8a1f0472a8e931d2e484442887c9103e19cc61981e11c0a0994601c01902cd2e6e1748159173638ec7498e97242221443e4881f0f8a1f0433886731866111c0f08e051b3e099400a816697370ba40ac8b9b116a1f6442c8c6518d2300c908c159243d31a6721921318663832632c159244239025cdcb9b0bf2179c60182951d0a10840118011005e009c2394c03998a38e25cdc39505d227ec1bb8185070a0af40ac8c031736129466283951c723a0c3e287c1049a214c3e689130df21bdc360920b0cf631f2601ccc51d092e6e66282e90f8a1f043df8b9b19021bac63f8c650d0a49646014b9b89da17e42f3846b08e200ac1f584031ae60e543e287c30f7e2e6c63d8c830cf648dc71c4b9b8e4e39ea4fdc18506ee0e1415e81591c7e3a3c7528ea7052a093442988590f9a1f6448988b513f631a427684ef1cde00bc1f68b9b1cf931a674783951d4e1f143e187c10bea179c37b84a50e4e1b0474e8c710c9e100c28a4b9b8bce0e2c1bb84ed09de39bc232802f248127ee74783951d4a1f0c3df85f50bde13ac72c84c1094a31a43758c6a83131f043df9211031249544fd86050ee60c145cd4bcd9d1e0e5472c818502b21f0c3e085f50bde0e241c286190c3a18442758ea51c12072c74e84c1003206c45e68bcb094e1b0c45b816524931f744144b9b8c3238ec71681850f861f042fa85ef07120e141bf84eb1c82130430e86111bf20a3471e81cb03622e6c5e686c3179527ee92a89fb031217bc2f392110ae20e6c2a187c50f82183c35586b90ede38ec7208e2d03ba0e5426084a7115a1f2443e867103f6108c9248d90a4ab17bc2f392110ae247a630d8cc4a3cf1ae4663c3050ee527ee3e087bf0c121dcc18289fa998b1f143e08c9c98e70e542534c3fa3ea22b24fdc1890bde179c90885710a8638ec1ca89fb1c8230fc25488ad0f9221f41ca86030f8a1f04338843d084610d46c8924b1c5930fe8f381850c1238ec63984ed07361f0c3df85f90bde179c1c5838906fe0ddc8f4862b0e3a30fc01180110186009c059821708e6049c0ed8053083930fe7188e3d1c8238ec3e187c10bf217d42f784eb1c5a103426083f5198e33143618c3ea3d30e6c2fc85f50bce0e2c1c28377057a18c4017801101b2008c0a1841708ca0f9a8f3c603070a0dfc619828c98e718943138e4309de) (ReplayFast.packedGroup 6 0x161c3da85f90bea17bc2f3838b07120dfc0938b25064215242ba87490f0e24cc3ef88ff013a10545518633187515263e187bf1a5a1efc3e187c51a661ed42fc85f507160e2406380c1013a10541688b83154618cc1a080ef099708b4350813111fa131e4a0881688fb4cfc99c843500460e7c1cb85870f6a2fac26584c708fa177a263d339072e0e7c0118435267e2fac25d84470bde0e2c1bf85d30a92049c26345498f861efc2fc85e70a9234b445c8b830b6e11ac68148b981fe004405e80b48a931f0c3df85f90bce16a42d68d03170611b403a8010898f161c3e187bf0f6a17bc2f385491a5a15c42ba849f0e92131c3c393031175152625d87c30f7e1ed495885ad1a462e0c06080b488fb11f400844cb8b0e1f0c3df87b50bde179c46488cb119a1fa43ef87e1102e203c45c89330ffe132c26387870d8e127c3a48c4b0ade34b43aa854f0a9232cc08c8de7164a03f40508b83157e04c41b080de97d71f0c3df85870f6a0dfc1af8321062a0c7c5928cb317d64acc075810101fa00446968b830b5a11f42ef88c90fd2205c098447d8f7e1f0c3e28d330bf2179c23e84891a062a8c038846ca67f008c1cb84bb0c360f0c1cf85870f6a17e42fa86c10a46132c45c88bb0fbe1f8448c89370f120d94399863308294ce625d9339267b0e5c99d5339a67a4c4c0bb87bf0bf217d41c48385241e1874308840d26721b0472d8e9f074218dc0e98bbaa6734ce46ab533da62605dc25d87c50f861efc2fc85f514a234cc360933b1cb60e8466d840d0c22483a99dc61b18f14ce63e187bf0bf217d41cf83a1081a3372071c0e32622046a99bc92912254cd6179920aa667055c0ad8df8a65b1f0c3df932c8fa71f4c00453318f861efc315871aa65f1f0c3df838506ee0af4354862b265b144c38c52fd8bea17e420787c50f861f0430986590c9e4c6c30492fca6571b7c4fb86dca3d71f0c3e091eaa653029400853278c762f7a992c63717754c8e3e087bf0f8634dc3e28d350bf217d420b932199be18d46b5531f8f861f043df8d370dde349298ec7c50f8617d42fc840f0cb21efc44c8cdca6371f143e185f90bea0e241c281c9081e18a432753198616077a8f5c6af23d54c5e10981a48ff31f9c3fc4d5b8796339e8f1860099cb17e41c583890139338e3e087bf052a3abc670c77319730c240c44c438c2e1f143e18629037e194250cc29505a1281646b860082ef4c4c621825f1ab61f043e2867703c21efc50c8a1b0f8633946738ce30bf217d42f781770d82338498b920f0c061814308861b09d628143938635197210348f98e5f24e23832502cda11c0e395c00a8a04a62f1f043e281f50ced05de6218d5b0f821f1433b87bf1432286c3e18ce519c64c5c0bb86709887356c3e087c50cee1efc50c8a1b0f8633946738ce318864c4c36181f5262f369c3e087c50cee0784705920f002a184430d8e9f1cb618d431b9315874a20a40b153138f8a1f0430c8670a623203c49a87fca61f1f8c4814d5b8f821f140fd86768cb3196430186569133356c6ab83f51ad51b9e48288988dc31b9c30286e0a6130e24980c38503a1320e3e287c302ee05a432c4c7f8f8a1f0c3e086130dba18243274c7980460f12635c02f0021315e0478afd8fe62ad63f087ff01c52a3e01680108fcb47d444442d1a6020b443088d6a85a34c043df87c319061f1463f87c1190a1ed42fa85ef0ce619c416887e50baa176429185270a5631ac62b8ab5075613ac35f80a315fa0c843c489330fbe4c1c47f8a8f187708b435047e585a21f143e086710f7e1f0c6418c850f6a17d42f785e70fca1afc36086c318d630ec27580a9015e10d455a8afd0296163c19093090fbe203c49981190f0e03ac2b88c79261b153c73c53098f7e1f0c64182d302961ff406f47e5a6021efc3e18c830f8a31fc3e08c850f6a17e41c5838926122bf40a4858f06422e943c48369126624ec3ef87e511fe204c350811b091200e404e8a8ea6131f143e086710ce64c043df87c3190631fc3da93090e66246c3f08901260e2a3c985c22d09121a8218dc31b0f114c2616982cd156a028461d4ba58642163c399878912321f3649a893285a31efc3e18c830f9a2e94168849f0f824c0464287b5255e4c2463553078bf20e2c1c49306a6131f143e18d6b09b248ac3285307809e0272957c6c10a46161c39984c9255e2462502ca05075149c61d18019140b221c92481668f9b1f34500c6ad241920a641387d5918e22123e6c7bf0f86320c3e281ab0f8219c4211867303c24c045008c85140a280c1c2930718764a840b486bb0c1e097417487cd0d8231ac26c87d51c0e395c0b08019105249c41d447d58f821f1433983850c524b723e6ce9f0c5218947138eab1d4a4b9c756818d0cb620b441887cd0faa249c48b87650df2150c27684b8a60f1efc3e18c830f8232143618d72a6031efc3e28c7f0f86320c31b8ba50c660e241c29301260b30cc0e95303923a24da980c7bf0f8a31fc3e18c830c6a315c31985f90bea186c20b48058fce201297fc16903954bf614586dea5f7180443e92f9924a235a97bc58f0642046497ac8130fca24ec3c452f386fe0ddc0c4830aa5cf1adc97343078d720c1c12e52f18c0a0972977c62123ff1abc8ff52ed8952002445988f70fa54bae09b8106a5d3491c0c752e78f82))) (q (ReplayFast.packedGroup 6 0xfc163417782ee030c3ef880f0f821efc3e28d350b1e052448f85f907160e2461d8041058d246630e8c328787188c1e1487185661c7240cc3210b1e1cc60a4811a81871efc3e281490f8634cc3fe80c3157a14ac16980de8187247c3df87c50bf20e2c1c480c3058f027455040c38f7e1f0c3e28d3310e2347c28e88cb10321f0469a858f0292247c3da80c306c20b1c16880bf170216cc2ef813501123502061c9190f7e1f149818c490f8634cc4388d1f0a3a29443da8899014a1cc437782d101860042438c7bf0f8a4c0c624891910e21f0469a83210292247c3e18d330f6a17e41c583890182031c5c082d1058e0d041b68899015202746878aa10a4608a4112873317be2fa43198beaa60721c440c87fd0f821efc3e28d350642052448f87c31a661ed42fc838b07120b349818abd260e174428e8d1f0182031c5c082d106820db409a805f01322a8498d9304a63b0314008531b8f8a1efc1b18087026a03045c053078f7e1f0c3e28d33059a1f0469a86c30f6a246439993050c661efc3e187c51a66097c087891f14a217e41c58389070a0274550804102ee4c1c5dd81d103a600b491453078bf217d420b8023075602ea982c91f1a814c0e16681490a56037a95fcdeb0e4e37ba95ec7c30f7e18b415886b50e3520ee482883aa41b006c0f9817e81c7052c0714d0b8642200a683c7c30f7e4af266dc7c30f82135c35686dc993f0db40708873190724743ff4a9f90e60db248fc7bf0f8a006c54f891e954718543274a9f8f7e1f0c3e28d33153e2af4169852b00721f0469a8aa30bae163c2c58b2302ee014c0268be91542089462bc14b18ad311e3ff891d0fe5310668780af18912dce30c920c95471efc3e187c51a662a7c55e82d30a56052c01c87c11a6a1ed42fc85e70716009c01780df0ffa1ffc3ef87e1101e233461d8b23023a4b545c08aa30bbe16dc2398d0095471efc3e285f907120e2c04d8aa10bea179c23f8487090a340466d817708da10dc2074a9f8f7e1f143e18d33153e030c06282d10e3a347c3778d76953f006c3e287bf123f294400848998f821efc3e28d350f8634cc36086c31a1e02a4624486192822182401c7b512661e22396c91f0bb3234c40144cb8f8a1f0c2fc85f50e5a103c26586110cb217640fa931a899717d42fc872d081e1f143e187bf1132336c66e8aa30e5a22642fa85f9081e1efc3e18cdd09962a7c74f86c318821f143e08389070a074c5f58b178c3a19ca54fc72d099617d43df85f9081e22643e18cdd07120e145dd81d30c3a1f0c3df8cdd17761f143e08a9f1ae52aee31c8d6a8e5b1cb42fc85f5082a186c0118397078210d46b14a9f8d86320c62047e38b1e177a396c61b0f8a1f0c1c483850e5a193c32c862918660722396c61b08fa1f0c3df85f50e5a327c688472f80520042396c63308fa1f143df87b50bf217d41c583890e5e342c0bb8447259e02746878d07153e0534244822d0d4223fc48089030fbe1f843f189330ffe246c43a92bf188e4c0c3968b1705a60b1c55d80c705a12c5e3df87b501be2c5a396c7bf0f6a14ac3968b179576028406080c7162e2dcc168832106820db2981c7bf0f6a4afc62393050f120d941908733162e14ac98153058f7e1ed42ea858f0e662c5c169930381422aea95fc6c3059a0c6c2ea87329a17186c211920e98770c8408d472f88fa132c39786330c3617d461d8c9fa59e483a61dc4ed072e1f143e087bf0f6a17e42f785e707160e24687933b086a111c04e8a9f029a122411686a111fe240c3ef87e3101e233c61d8d0b096a15bc2b8877301d6040458b858f06420462397c6330c361f143e187c10f7e1ed42fa83850c1219443388673198a4b3c9838d0f153e0534244822d0d4223fc48089030fbe1f843f189331236233c3978d0718764afc68587490d721dbc9508c9f188e0c3c36187828e5f1efc3da85f50bce0e1498185150dd21ad438792a105a2311c16386c30e5d4c0e3df87b5070a12bc35d8d0b25421604623831b8d860c6a95fc7bf0f6a17bc2f383850a3a30ec685856f0d764a8462386c3059a1cca61dc58125b5132e23e87c50f861f043df87b50bf217d42f785e707160e24989861909960e5c01184e9086a111c1e18d0f1a221b7404e84150d521aac3568a9f0c6614542b7814d091208b43508d071a16240c2c087e3119e4b6a265c7c30f7e17e42fa840f25fa226466e92fd0c320e241c293050bea17e420792fd187511f63e187c10bf217d425d847d09961b042078d730dc24bf463f8beb18754ac6308931a990705a43394c7f8f8a1f0430c8672987735ac5ddc7c50f7e2eec31a932697771f143df932519b52a8e5518bba97d70e241c292be954718dc6b545d98f8a1f042ec44cb88fa132a45cc4c71191176630886728ba71ffc48e88cc89971efc3e187c509761f042fc85f5081e4c7466e88990c2231fc339931b1ae6320c2654587803600422a4c7e30fe9132e3638c4a88fb4ce43e187bf0bf20e2c1c48447267e11f40a6809d154511f63e187bf267e008c1cb84bb0c360f0c99c844708fa17442ec85190a4a348c55f854901d61efc3e187c51a661ed42fc85f507160e2406380c1013a10541688b83154618cc1a084ca8a931efc99f87c308fa14646918525157e17642e887c51a66008c1cb84bb0c360f0c99c8447086a) (q (ReplayFast.packedGroup 6 0x1f042fc83890716280404e8a59017a1f0c69b8a5700ea1f141c28cdf0c6a2ab45609329189a004401080a70fee344c3628e9f004e19640e4862704260fac060807a955b1f043df87c31a6e149c2fc83890716280404e8aa5029a0b4c551cab50f7e1f042fc83890716280404e8aa514b24c8c31980750f6a2a86480930a94031f043df8a5700362802531c6b10ee5296601187c10f7e295c500ca0100212946935818c9403009c09948ff829a0b4c2958afd011922f610981de90271f143e1862708062a8a0ffc62b102504ce6a287c10f7e1f0c45e8133018202fc642871d263e35da099c91903fe28041c283890266072440ac611113104ce3e087bf170a23fc0ff85f907120e2c500809b154a018c68283d5117a04cc06c80611872295c0c888990c0a47c40ff88ff1402100c3df87c114ae12d440a48bd83fe23fc5008403102a1f043df87c31a6e2b0429582d303fe28042fc83890716026c552814d0c4e0f1c09985e706ee127c28592e501be349406987fb0286250445e84f30b4e34bc2b4847094031f043df87c31a6e01d46b5863717ca24ce48c8389070a074a47fc0750f821efc3e18d3719be18d46b587c30f8a07fc313864f0c2a1f043df8a5702660fac2858814914f37446e687271ba9205e35d860e902b355c05e8d730f821efc2fa85ef1ace13ac2608d1290271acc8f941ff83fe008c01087f78bea17e420787c50f86204c95886588feb184432841ff82661f043df8a57002104ce01781ff0f7e1f042fc83890716026c55281330f8a1f0c2f383770cb211cc3fa8193042d1fd63e087bf1a0a01d461c86850fe907fe3df87c100ea1f0c69b9321026704cc3df87c108b22a941c483771a0a07fc01682170feb1f043df8d05187201946e745b791a61fda22cc38b0bf20e2404d41ff8f821efc03a838906ee1a1461c802d042d04ce2fc85e707b211ca08bc22d0912022a05ecc7f0f861f0430c80bd022e1b8436e828b0c1200bc3e287c3070a00b496e86511025045e05e802f09d2045a05ec0bd02321f043df8a570022008c08bd2fd264502f63e087bf14ae006c05e8010822b1aa430986250c1d02f6989813300ea1efc3e0804f154a12241168053164e00e43e18d3703fe01d4244814d0f821efc3e18d37017a2e1408a8d05083234bc2c180ef022e205443d88d525b60314692411580ea1224116814d0f821efc08a80630b6e03b40458cb50fde250445384590d0a075461c41ff95820b4c2958c56826701d43df87c12626013c5528489045a014c593801b00721afc3e18d3714ae1ed40ff893301d6161c47f8633004e04cc6828115170a02f43968ac0826717e42f38470822b053403185b701161fbc3fa8941120a205c408813306be0452499c7c10f7e28046978a570716179c1bb801112662e140138142940317bc2f385750ae21aac5b9493381de379a47fc02f102701d43e087bf0bf217d41c4838503a610545f28abb19bd200e2c792f518751f7e28580d2858f187c66d4119858e03ac35f83990f861f043df87b50bf217d41c5838900220464011809d0ffe1f7c20b86331006052c3968d3725ee2c92396c14b05a614ac06f872d0e651f7e03a87c30f7e1f7c4018abf0c6a2ae23ffc7c30f82029c05286e08fbf01d43e187c10f7e1ed40a587ff25ee34dc55287df19bd1ffe03a87c30f7e1ed45928b0f14c61f7e16986350fbe4c2a3f0c8d310251f7e0a587c30f821efc47f89010fbe1f843ff80df0baa14ac69b8d0b1649200e03a87c10f7e1ed452c8aad15821224116858f06421a84942880287db0e642fc85f507da0f9c48fc627082d22663e287c30c4e1942163c39906fe0ddc163889906161abc3e4860323d5226635587c30f82186436e86df073227da407c61f0c1d1f2630c860e858f17bc1bf838b024e1efc40e880f1132181430486ad0d5e07740ef81e12626108c3e481771bba056c0fa82c682ef05dc58f8b0d01ea2b823e4c3990bf217bc1c592d500f21fa41f4844b075e0042163c7c50f86361c6f88dd91bd200541ca82c71bd6194432781ab07de100c98a8dde858f1d4403a87c30f821efc30088d70f92207c0b181ab0c6e0b1c69b87551a5905de0bb8b5b01de32ba44cc81d101e0e643e187c107120ddc0ef86190dba183c31782170fd217bc2fc931309d2112a40ec7c10f7e1aac3b9480f8c3217bc2f38a010ae51fa61cc846508411f9e1cc86ad23b5132e3e087bf0ee913263f3881c86374a2435042c780ea1f0c3df8cb30c6e2ec20bbc0f101da2df2061ce231d420a5471e407581861efc3e28075164604645288c6b0f8a1efc3e084cb1a6904663e187c1015602b437040c39ae61efc3e2807516461f0469a87c31a661b043618c40816324dc3f088bb099101d63e087bf0f8a34d4190858f02921f0c69987b50bea17bc06187df101e24cc0bb87890f0e1afc3608d0f1132046455e852b05a6037c3fd87e9117a0b1c5f4866d123e3314275849f00ea10642558d011a3e16bc27983c7099501d60bb87c10f7e1f1469a832101861f7c499858f0f6a1e1c3e18d33063631243c486c11a1e05244078119123e02c452880eb00220e2c695842101de2e0403a92d4923f03ac3a4891f0f8a1efc2fc85ef0bce112c2ba84d9261a34aa163c7c10f7e1f1469a858f0292030c3ef880f1876247c2fc838b0712) (ReplayFast.packedGroup 6 0xba410092f51c4a385432d92fd82b6482a97ac39302b2063c41a886d11c248bc71f92db8cb61802672c01b19c9367e305802723e600443128be5261204dc1c987c30f7e38ac7228ea31d5205645dd92890e3a034c147809f020a0ba46cf922ea513182c0138011026e180c3e287c10e2e314c942c0d1013e496408251f38726336c31287c50f861efc2f785e706fe0ddc185857323e60a3c38e84ed1afe4a147118e251c2a38846ed854f05e612a46548cab195e22bc31a86811252222c1e552858ea2182c942844d084239e46f3854f23d54a160ac839323c9334e48c81ca97ab1f143e18cd31a4e18ec5ea51f386fe0ddc18581df0402179c2f78573072647cc3a893051c2a4a146ed51f386fe0ddc18581df0402182430187c30f820e241c291f299b718943e187bf25b6336c73a8e311cda0dfc1bb830b2512378a96dc7c30f7e4b6c66dccdb1bb12e463e287c31721336e2fc85e70e2e347c09b846b19b54b6e312860b0f861efc1bf83770616077c100850d0e3a0a3c013801100264b6c97a92fd260e388c70a92891bb54c1e32d930587260564974530385e637aa97ec3931c5637c46d78159006a063c3ebc0090fae20ca97ac60b0b0d4b6e1bf837706163aa474e8e3f1bda4a261799288a597207c0d892b1802a058a944c7c326122f945d38c890c72322e31b8c8aa50b056c99a526ba40a377a92fc0271a1d31c61bb8385057a1f047548e251d4e38fc7478159052a13bc1688c710e9e493e3a69244a45738846ed879b09de153c68d52058c62182c1c48385004e00449029221a4520722902c023245547ce7158e4502b2063c416892910a6092412f86df1d5a099448c8e0e9a270ddc1c282bd1cde39d47398e1d1a2638c28f8c60100121f5c46f51e39d5238947538e3f1bda0a54179922e98a7182c1c585f90712009c09b801118a601ea6efc7c30f7e17e42f3838906fe0ddc6eb8db91b8a36f40ac83931a32085c6e7847303be196c174830b1bbe372c8f191eb09da3096612871ca3d70e4c0ac8cdea3c7182c2a184211b91361e3e28d869bbf377c38b8d1f1b9137a63418cfc97f71f143df8bfb181d377e3e187bf1bb3143438e4d87a45e317c1684d199a32375a6a0c201245d34d63e187bf00ea348c31a8cd09a67316c3768cee9a5f1f143e18d1d0dda31b2695cbbb171a1a0c5e7c7c5179d337615780d8981b182c01480110c120e241c282af181a0962665c2af13ee0962658ce3d1cda3a84061924f1d1532265dd87c50f862fa43a78ba7196218ec6444be98f8a1f0c3e08be897c71f143e081870d062f743a68bd4979f2f3c90f8cca97771f0c3df807517762f8c31c8cdc91631d9445884a897a31f0c7378e9d1d4e3a3c5ce84ef17a61bb45e8921f199930360d0816f25852e363e287c31719302e31b863918192e3e3e087bf172e2e543a68b8e972330c45c8863b181534963a68bec9a3f182c3048569097134661bb8385057a373c6dc8dd51b7a344e3cd8a189a1f04dc06c4bd38f861efc03a8d230c6e2f4a685c137004e0044082809f01a53096147920a971b30945c6863718453416304825c9a03012c04e4cf987260f4c004888b12521f2a3acc7530eb202f266fd25f0951336e3058c55871617e41c48027002201f4629c01b01392e763e287c3173a4884629863718a933664638cb5916a12a23eec3931d5e391474d829509de1f740c74c959aee0a546a94c7f9d5e48947224ba39c46030c5d0d22f1c792e763e287c317422e8c31a8b9c98df491c0c64bc1978230225e1c60b0022182412c80a5814a03425cfcc6d173e18dc6374bc198fe1a0c5e08cfd0c7632ea5d9cbc1178618d45d94be38f861efc5dd8be299231e6c34a4c85813e034255ec7c30f7e2af2604c7c50f8630546098635181131fe3e187bf1776340a5fdccf30d0633b255ecabd18fe1bb43758bfa98ff1efc3e18abd05a21bbc6134c51804e04dc04148f1925223c2626c38506ee0af406182d0989318d45e84c41852a38ea61dcd190e9e346a619c60b0c1230ca61cc8e10c0130ce12d8c07804e04dc00880ab02092fa66988bdd0c7633625f2c5f90bea10525efc7c105a2313c3a68c5097631d6c3aa80bc970b04dc0864b8196d633ec3a78cf896e7182c301801f07812dae3e087bf1922325c3a68c94966f1efc05e8c2f0eaa301a593c7bf13de1802542c681150a018c59d4b238d161a1403a4b1f82b249ea587c7c50f7e2dbc5b58683166d2c36515860095fb18048f183ce952b3024660868319751b5e5af8a948d9f1b3c36b860e95c308e404c4ac18b7e1eca55fc5c50a292af65ff92051849104e24e82410135104620885f308252ae624592ca956b124c2c985fc8db71b6c2cd8796955b1f0417086d30e852a96037801095470c843c34aa18c360f0252cc61b0789295e29785c3091a17f2500c38106e218bc10b491b804e01ea45cc5df117204d206fc51f01bd046e0a680410b1a046a3fbc149063a00fc08d47e382921ee43f145d38d5a0e7426d84b68a470b4c29581338bbe174c06f40bd8f821efc3e18d37071617e41c48a01013a2a940a680bd15820b4c2958aa2817b17e42fa8a59017a105c3198133004e1efc3e083890716280404e8aa50f8634dc52b80750f6a4ca46268011059a029c68985230d8a1ccc48d891d154102f609980270f7e)))) (q (q (ReplayFast.packedGroup 6 0x39f205fce6d1d4637ac5d78e8a80a318243e087bf10461dc405f80510ace3722028c8230f7e18243e08773060a02fc6de830900a218b46ea815b0c5e37141c592d50ee2150c17485f50bce14546e584ef248a0a3c668c02d01b102fe3df86090f82208c3b880510c5e182c109802903b6004405f856719a102fe30580510052004401092f9070a014441187bf0c121f043b98305042600a430580110bea479405f83090c061f0c1c585ef06fe4cac011801b051a13ac09380b6a5f3014430580290022084c0ed862925eb0e241c291db03414b2e0ad824ca5130e4c1e74ccd8c063312411c82306fe0ddc0288ccd0426077c185860b24f300a4935c011240b04dc8f2cce500f5476e0b581d2999b208c028862f0c12180c3e287c30f82375c6e28dbd1b9e196c1c9815b0ce624640fd81e11b6a360c00a8c0d04be099436f8dd090470144316862f0c52182430187c50f861f044118dd71b8a373c6ea865b07261e6c339891903f607846da8d8302ae0054606860104be236436f82591252229c14789130de92ed65e78ccd0c6e2ed26d9c3930722392a606c16717c7180497c881e97af077c0ce825c904701441098c0c80a318243e087bf00a2208c3b98771060a0c240c48db900562f5c5f185671c3d2f8e2a185ef0bce15c4710839517c52f5e70a815b05d2182c30486030f861f04125825f0dbe389c90992291be9208e028862b0c1618242f785e7070a0ddc41182bd1a3200ac0088bd70a1612d425c8cd707ce119492f857499af0f5c1d9c3b307d92f5e305802b002217bc2f38bd708ca10842b98c77826e31da5ebc60b0056004431393090c560ddc1c282bd17ae497c09b83df18ef339403e4c338f3639f25ebc5ef0bce15bc31586270f860dfc1bb830b17ae3abc7508e431bde33ac62982f3195618dc5d54bd786fe0ddc18585ef0bce15bc743862b06ee0e1415e862719d631dc0618bd717b1208e02886270c1618242fc85f50bde179c66b8d27186615d48ed88231b66375a8edccd70bde179c0288c330aea349c31586270c1618242fc85f51baa36ce01584650022107428584b507ce0ee420b4da184be1b7a411cdb30cb6335c2f785e700a230cc2ba8d270a86189c301838906ee1e6c6d08db9042e37340ac81db03be07841748765123233144958db51b8224540d880191046058a6d0c60b0c1200ac2328da1002130ce1c48377186536ce0288cd71a4e182c30485ef0bce373c015801124d615d42328da1883a142c25a83b907d9349e2f785e707120ddc2b98c338606077c619821699af0144305860923b601443158da10c4e1f0c3df8d27251e0f5c2328dd71b9e37346ea8dcb1b661e6c2a780751a5a18d466b4d279d0e01443158da11a4e3a126d0c38906ee35161818d2983be2e1410b4d279cfa0144675879b0c4e4c245ec8d6a99d739e466ac54f1bcd2f663e187bf00ea34b431b8bd897af1f143e186f10dda345c6938bd707b618e466a4bdf97be2ec463b4cbf8f861efc3cd86ef1a5931de3e082d117be1d3c63b4c538f8a1f0403a8d290e9e32a2028c60b0c12180c3e187c10f7e01443b9877105d20c141848543031236e470e8e150726056c70f85671c42009c0088be30496097c36f8e27242600846fa4be38c12180c3e187c110b2231c45a84a709761b7471384c1198a3862028cc531a8a48140288303056634125e2cbc50c7232fa5bfc39307a61a44446d285111901466298d4500a248142868b7e96432eec3418b2117a921c60ac91e4814b2eec5f18b9c80a3481431286030f8a1f040288e6f1cea38747368e6b0cb605641ca86010ce624640fd88d703c237fc6ca8925259501462f385ef0ae6481431287c30f7e4c246758e2b1be20144276887080a3056475486251d462f9430586091b421c5c12c80270022004c743928f083e113467c80351b5e014405281da9b432eec3e187bf0e3a2f3c1478d158d061a046674ceb8c4a2f9430593090c061f143e08b7f09da1c5c68280270022496467540a58c16009c008928f00f20292675c0130c16076c668928f083e014422687c31a2a33ac9368b8f18162e42675ce231bd633ac6d0526d97762e743418be317aa38842a78dda9a2b38946f68da319d7056401a8cf899a30e2c2fc85e7071211ac03f8049809202725bfc7c30f7e21c2590c7c50f821a0c3a68be916fe2c840778dea999f0e4c93691ce98431f143df8d2b1bd63a2c2a78c211a361a0c68a4a958f8a1efc54a4cc98f821efc6788cf30e9a33aa653c7c10f7e3344664874d199d32961c99279239d30ee3e087bf18762ec4653874d19494a1648a88f2a4d70c0c619522b8f7e48ac7124ddf8726179c2f785730c12180c3e187c11d5e3a6c2778e87251e11341e9888b125222bc25284bb0dba3ab42608cc51cc1367e5ea8cd50c722f5a66fd1d710fd336e3cd8764994318ec67e4c3b8f821efc61d8ca0815302a406a47d18eca1f444954c538c161f0c3df8ddf24d6336c0138d9f1cde39d470e8e311cd6196c0ac839518a61c741478cdf026e0044069809f020a47ce174920a99bf38c473583951cea4cd46f14c539cea0564737865b004e182c30187c50f8213b438b8cdf026e314c942801099bf39ac1ca8e751bc6153c66f4d9f804e182c3e187bf072647cc09b80111b3e4a2438e80d3051e027c67281051236) (q (ReplayFast.packedGroup 6 0xe140e88ba1089a014402f8a710c5e0ddc1c4821703be0ba431586270c162e341ed882316462e1c73d8e231d1610840ac8543173e38f40619244973f29c43178cc71a4d208e53883db0c5618bc313838506ee3a9c7128e9d10460af471f82951739208e538862f0bce014402f83770712085c0ef85ef198e0c0c2b98822971b2e84028805f14e218bc1bb8389042e1f143df8b8d1646308c3408c26971b2e84028805f14e218bc1bb8389042e18ac31383851d4e389474e8b8d00ce2f0415e8e3f052a2e7a5e0ca711d1e014402f862f06ee0e2410b81df071617bc2f38cc706063aa42b992d51bda153c5ba4ba194e218bc1c48627070a334c028805f14e218bc1bb8389042e077c31586270f7e2e445d083db1ade2d9c7118ea1040e30643cd8cb91d452d9e54a87c50f862d9c5dd4ba18f8a1f0c5df8ced19de2fec31b8e9c9723014402f862f06ee0e2410b862b0c4e1efc1c283d707be2ed47118e9d1d42081c55e8c27057a1e6c6638ea294e317d42f38b910c5a1454028805f0c121f043df838b17421dcc18492d5005a29c40ce80d894e32e4431685f50bce14543df86090f822e843b983090bde1dc42b8838b00a2017c96a8a7119ee182c2fc8473083a1f140ed875d17822c8c5428a8b00c62d025e0c5e700a2017c5c887bf0c121f045d08773061217bc3b885710c5a17d428a838b25aa29c40168cf70c5247745e0819701b12f062f385f900a2017c23986290f8a1f0c5f28bc096cf2ecc98a8c0894e3182c2f385f900a2017c239841d0c061f143e0925914e12a0e73684531d3929c6028805f03b62a0c3ae8a7115332d9c0308a989743179c2fc805100be2e44239862d0c522e840ef8195191e47748f28cf717ca2ea66448bbb0d022ea2647cb911742077c0ca819d0bea179c31685150bf2014402f84730c52323c5f28bb517a2114c7364c8f8f8a1f0c3e087bf191e33b46798cef19e22efc31b874f1d4530466998cf29743179c5c8862d0bf2014402f84730c52180c3e287c1174247745f28cf724b2182c01680110c521f143e181db1822065c5dd8b8716461a0c54a8ca1176533de6248ea6982300b497a4ba18c061f143e0925917412f5e2fc85f5075e10325d0cba106fe0ddc18582e90bea179c5c8862d0a2a17e4028805f08e6182c0ed8a1d18161074210875d02062a0c538c06500ce29c250ec7c30f821efc6798a1d19de33c45fd8ea71c7e3a3c75486ed249d2e865c8860917ae331c2f38b910c5a17e4028805f08e6180c3e287c10bde0c0c2b9928f181633d492c85f50bce14543e087bf1742306460b8c110e9a479267ac5e70bde15cc2fa85150f8a1f0c3df8201174247946758cf719ea33ec37586831d4d2e865fd930d1d512e463df87c31bbe3494276871d051e014402f83770712085c0ef82e9172218945f29309263e2e1c5d08e22a63f377c312930917ca014498d924d840e35ba692c05100be0ddc1c4821703be2e4430487c10f7e34943b883090a864bcc70e8e21172649a2692c05100be0ddc1c48ddf042e077c2f385f908e62e4431287c10f7e0dfc1858be5261249345c38e6d1d3a3a8c745839308a630646928c16970f1f0c5c3524d80a2017c1bb8389042e077c0ed86252636081c9268e9d0e2e2ed298dc05f06ee0e2410b85e70bf211cc3e287c31c4a388c5c98a9517762ecc98ac683194149362f385f900a2017c23986250c16081c74e8b9d030e2ecc605806500ce1074210875d020629925d9c7c50f862eca6efc05100be0ddc1c482170bce17e42398b91070a0af42fa85150f861f043df81df05d2377c6898c9318e22f3c8f2845302b2081c55e8c19182a305c7218e970e9a49749264ddf80a2017c1bb8389042e077c5c883091bbe4bcc5c94c9380be0ddc1c482170bce17e423985f50a2a344c638845317f52e7e3e287c3173d322e3768eae978b1f0c6458ba6975332243e187c1178a1d3c5d486371925479673a91e51d5d2f3e5e78e2899c7338c72252f983f607728eece6d1d4213bc7454ddf972218243e087bf0ee20c242a192f31c3a4c1c7144cd58bf217d4662840c972738742298e249673179c2fc805100be11cc30587c10f7e10846058c19182e30445f7874d1d592a0e02f838b0bf20e246078b3900c6026c5414b9180a2017c1bb83891bbe085c2f385f908e618942f78cc703be0c0c2b9928f18164c245c88b9298174be473e4b938bce17bc2b987c50f86304c60a8c11171233ac31b8ea29723179c2f785730bf2017c23987c50f7e2e4470e8e251c4238ac2298cd523b92e461038e7c970f2e446058b930c6a2e1a6efcddf1aed4c4e181825ca61b1f043df85ef0bce33cc6788cc90e9e15cc1818c8e979f38742778e20976b1f0c5e78bb4a60f36447104ddf9232377a97cc4531ccd331e30487c10f7e331a6efc38900a2017c1bb82171bbd48ae085810d019202ac00851e589de3a6a6efc5e700a2017c3e287c30bf217bc1c4838503be4a34181857323ca0a3c3188473251e39f46ef83ef039219626efc5e70bde15cc2fc805100be11cc9478e670bce17bc2b985f50a2a01442298ddf2456081c6524c499cde13bc7474bcf8f862f3c90f8c48a3cb179c2f7928d03be0c0c2b985f50a2a014455e91e5040e38749158e2aa3cb179c2f7928d03be0c0c2b9805100be17e42398823a51e) (ReplayFast.packedGroup 6 0x38f4532819d033e2aec59c8e7a9577182c008801302b6014402f838b25aa37ac01b8cf9152b13b406c4a65852e18a431785e70bf2014402f8473151a208c3168ea115062e7c74e87bf03be2a5453283091d461e6c03a8abb178d2996314837f06ee0c2c6118e7a90470a5c31785e70bf2014402f84730c5a208c7398ea708a62e7c1ed4823852e29940ce8a8d0c5e179c2fc805100be11cc1f6860b0f860e2c1bf837717462eec1ed8b9d18161bb420e8c2316720c2c96a81dd0eba33344118bb31cde1e6c73a4bb388a647525d1cb9f052d299614b8b9f14c92a3614b862f0bce17e4028805f08e618b43148b9f151a3a847398ea708a60f6a546ccc7052e18bc2f385f900a2017c2398629174639b474e8a831d46196c3cd8bb30402067434a82d111f249dc5464bb380a2017c1c581df06064b5401682af17852e8e14b83ed173e18bc2f385f900a2017c239860b0c120e2c1ed8c0b16724b54532819d033e096499480d094cb0e2c028805f0c160fb414b862f0bce17e423983db18162ce496a841d0f8a076c5c3875d00ca019c53a8a6f0c7229925cfc62f0c522f9214bc05100be0e241bb8217052d2d8e6448bbb0f861f044118bc50c6e1d3c5dc4a97a6062e8a546c3930f861efc90183d28def1c9c37b482396c6018c54b43db8f8a2ecc1ed863b0c6e32ea1edc7c50f8633f431c8cbc87672a345da429787da014402f860b0f8a1f0c3df838b03b60a5c1d986270c5638a47508ea7040e2e1c1eb8b891d0a107459c875d25aa2a1441143b3852e014402f85f90bce0f6c1d98e290c4a11cc5c98b891c450ece1ed829703be0fb4028805f0c1617e42f383b325e611cc59c8c0b171239ec57ec6251d090f7e276828f0e390ece1f692e700a2056414b87c50f860ecc3128659240e39cc75783ef0726114c32d8afc87b70a5c02885f90bea323c7148625082a4c6a1d9c3b3056618c21d9c3ed0f861efc6ec8630852f0f6c14b8b9f0dd20e141bb82bd07da142c01781df00a2017c305860907160c0c96a83df07652e7e1f6850b15790f7e1f6860b0c120f7c1f18b2d09690a5e1ed86e900a2017c3df85f90bce0e141bb829708e638945c98c1914fa1e6c15e8cc71c550a5e1ed86e903be0fb4028805f0c1617e42f3838506ee0a5c15e92f308e629f46058b398ad2108214bc3ed25ce01441ed81db03be017c30586090c061f143e187c10bf217bc2f3837f0606309c319865908e60fbc14b824f0dbe2ce42ba841d25662e7c5d0c0c7095602da5cfc3ed0c1618242fa92cf09690a5e2f385f900a2017c23983ed25ce182c30486030f861f043df8abd052e29f46058453084239d4255879b0dba02f461b8c1f0d8239c253ec3dd17ed0a5e55e84ed23de179c2fc805100be11cc1f692e702b2182c30486030f861f043df8d3b1cde3aa41e88891118e20cc73e818f0316108414b829309561b7475283dd089e29f437680bd17231b0460f4a7d8f8a1f0c3e08c31186a08ac5c843dd8f861efc60c86ed18290f6e0ef80510f8a1f0c1ed86270cb20fbc1ee8a7d1c3a38945c98e1507260f3c0ad888b12522364587830925b638aa587c37f06ee0c2c6118e1e94fb1ba41bb8385057a1f0c3e2865907de189c17483ed00a24b9c10392f31a2638fc1c9829514fa13b45cf83d094fb0b441f685e70bf2014402f84730f86347c6058c5b0dd631821eec3db0c4e179c2fc805100be11cc0ef87bf07160e24663830325aa0f747128b931c562c3c3cd806101362a721eec38b00a2017c0ef830325aa0fb466387c30f8a0f6c32c86270bce17e4239863303b6182c30486030f820dfc1038d3b1cde3aa41ee8e7d083a10843ae92b309561b747528a7d049e2d9e06380b694fb080c10282070f8a1f0c3e08a7d0e562d9c0328067089e29e453a8b918efe4a2a5b3c7c10f7e2d9c63186c118b12d9e0c386ed178d0f76028805f07da331c2f385f908e6182c30485f50bde12e425a8575259e10721edc6e903be014402f838b070a0ddc6138ca1057a32e47128e2316462e445e08b6706120f741ed92d501b12e4671283d717422e4265cc6e906ee0e1415e83ed00a2182c30482070a163a7471f84b5052a2e741ee8cd70021328661386e900a2331c6478e251c4638ac5e0879b07ae2eea1d9c01107ce0ecc25a4c8fa49a0142613c6e90c61308e1f686090f821efc601c5670ee12e7e445892910a6484248bc8f7122d2d260ab8c02925b23dc4964b2d8022029c0694a8d8de22e7253eca7d030e2d240308a8c94fb2cb40308a7c97131f143e18b89182a18dc6094b278f861efc60c86eb182929c63e187bf1c4638a4715879b104701d461b8637172d0fb6538862f0712189c1c281d114e22c9c1ee8b9f104613b4305801100460fb25e0c7c30f7e2c8c1038e231c5238ac3cd80751a0618dc5e34b9f80a2017c538862f06ee0e2410b81db0c4e182c1c283d707c62c9c0e5816b00212c9e028805f14e218bc1bb8389042e208c276862b0c4e0e145cf8ba102b2081c5c38ea1157a0a3c15e818f198e20d4751886d0cb61e6c4708b2697430e141bb8e231c522eec378879b173a38ac94682bc973f014402f8a710c5e0ddc1c4821703be208c31586270f860e147538e8f1d3a2eec37586f1173a0af46638303173e3aa46f6854f1b3d2e362b68188904729c431783890c4e))) (q (ReplayFast.packedGroup 6 0x1f0c3df85ef0bce06743578a990ae62a345424a99950617d42f38515030a0e241bb8a9783be342c10b4a8d830a0ddc1c48a83033a077c10b82010bce17bc2b985f50a2a2a34210844d00ee01e454b91e524ea333a54bc185150606740ef83770712085c2f385ef0ae62a34210807900ee113410085f50a2a06643a88c3b23ba335406c9309051e2c7c644863919492a362f385ef0ae617d428a8e8719d630ec67b91dd15174c245ec8a898f363a12541c5f50bce14540c28389070a0ddc54182bd25e62874543d25f042d28760c292f3061217d42f385151a2631c41bb8385057a0ba40ac8a1d150e4a3c2a18cb11512114c92f8d189513061468985f50bce14546388a87070a0e246288d19040e07445c44a87830a0ddc1c282bd0bea179c28a85f924be4b5a50ec1850bea179c28a8d1318e20ddc1c282bd0bf211ac50e8e451d5e0a546c34a1d830a31c41bb8385057a3a146198abd05a22c8c41a8a1c9507014430787c30f7e17bc2f3819d06061abc2b98a83150b39bc7398e6d1cea378c7358e710f361c9c2a78d2c95071f143e086730bce17bc0ce83030ae6014430782530d5e06640c281d5150624a44458a85084211341e783d326120fbc67b91dd23ca49b45c34a858bce17bc2b985f50a2a1f0c2fc846b1d0e33ac7428abd19ea39ec5918c491d4a1c9c68b4a838bce17bc0ce85730bea14540c288af11b22a0c9848a851d523a8c8f28cd51a552a160cc818502b22a1496d8cf6950b4c242fa85e70a2a17e420a8c2117a12a0e2f385f50a2a06642fc846b1d0e33ac7428abd19ea2c8c7478c49095105860ad816094fb0ebc2074a7b8736208a53cc0510ead29ae359830314d529de1818a758d6a29ae159825c94d30e241c2837f06ee0ba40ea824b2426097c92b8e0e94cf0a3c276872087bf1f0c3df888b105a0f4c1ef91ce93eb38a40ad8e1d07261f043df85f50bce14547108bcf07a6222c4948853115e12a4252854313ea092c1748bb10eea38aa4fac4bb0f861f0412f86e11c4e1c9c3638d2091c30144308924a91231f043df8309171a1dd241ac4ef1881208e028929e8feb1f0c3e085ef0bce05640c492f30ae61ed473a8e311bc639c473582f30a9e1fb6655925d19591ed6028924b0c0a1ed22dac6170c2a16d23f1c0510eae38540ad8e211bb6388c1cd87c30f8217e42fa85ef0bce0dfc1bb830b1c5615cc179854f083e314c6558cad0c6a49746438e27081a06541d586a90db9058613281608f6b01443e187bf0e361c6414784ed199d1d2e97987c30f7e0a5437886ef1bba2c9465980ed17051a7e1fa861b1cbd195e7518a971c79191646387ec8b6b01443e287c30bf217d41c483850392103c32b45278bf217d420a83be87db075433b417187120e140b881ca876317e42fa83b108190f7635a83b385661c6a166c0510f8a1f0c3fa419f87662eea0cec7c10f7e479a0ccc393072a39aa0cac5f90bea0eb4206405180a20e14317819d0712189c669405180a206740ca81990c52182c1c4838503b605be8ed801080a305bc1f6805100be182c2fc85e707120ddc239821703be067c6058b9316724bca0cfc05100be0ddc1c4821703be076c2f385f908e605bc0ce83ed0c1618241c283dd0c4a067c59c830923a6344c57e82cd020612e4065816a859b01441bb816f070a189415e805f0712085c0ce81ab0f8a1f0c3df838b0bf229f414b83d31122231c419809b14ca208c37689f518be0634712419f86ee05bc028805f0712085c0ef92f3161d05be0ce860b0c120e241c2819f0c5206640cb801104b205bc0e9419f833a0e241c2819f0c4e07420cfc5e70bf2014402f847306ee0e2410b860b07160dfc66381db03be0c0c96a82cd033e302c20e875d2566149c1ee8625240e114c739452780a2017c1bb8389042e2e4c0ac819d0356062c41a886d11c21f143e087bf0dd218c431986450a4e018c545895515122a14754874b0c01149e3e18a690f8a1f043df87b514ce2d0459d8b3f166a2b1c244822d0b6a2a1429387e30d3e4c3c4674a69967a018c543419f859a014402f83770712085c2f385f908e606740d587c50f7e277460c8c1313b6067c1ee8625240e38a433d927a87bb0e24980819c833f0b34663805100be0ddc1c482170dd2067c3198630859b0e2c028805f06ee0e2410b81df06064b540ed85e70bf211cc0ce860b0c061f143e187c10f7e0e141bf83dd18162e4c03280671646107410282031a7639bc3ae92b3089e29e452d8a7514f629dc19082cd240e072c8ff81691d4a1b0c53442cd8dd21bb43188a6b0c66093c94582cd14d10f760288389033a0e141ee872d0c4a0742396ce29040e3a9a1eec38b00a2017c1bb8389042e077c18192d503b6331c2f385f908e60fb430587c30f7e17bc1bf872d0aea10743ae92b307ba093c4118a650dd62e8454c4a6596de018454e482396da018454d472d80a2017c1bb8389042e076c1f6819d0c1618241c284b907ba033c0b5c01102d607221eec05100be0ddc1c4821703b60674304838525ba096214bc7c30f7e0a5c90082d0852f1bac3788c60833f179c2fc805100be11cc3e18c150f6a29f41ee8b27033e303c12780c717de1cb4559419f8f821efc60c8c17180a2c9c3a78e2b199e39d20cec3ed00a2017c30585f90bce0a5c314862f08e62a344118e6d1506) (q (ReplayFast.packedGroup 6 0xe4c0ac8a350c022364494888b07a20fd430d8e58946b246430d8e091cb20fd45d645278c0e17e42fa840d032a0ed4293487d830a0f7c98480bf0c0e181425a83b1177629a46b743b78726033c1ef86070c0a06142fc85e7251e107c25b84b9089a11cc211819509760edc276930907a6009c4448011124a004c43e83a91cae397c72c879b177502fe1ef8607030a17d42f3838906ee145405f8303152d02fe2fa85e70a2a033c3a483df0c0e06142f78573251e107c2268195017e28d467b9309177629a63cd8d76946b0e4c1e98ca7112649bc51a40bf817e3a8251ac18502b20e241c2921f176a062c0e5820102da076a067c0cf1ccd21c61d981719cda39bc1ef81850bf217d41c483851ce61e6c48c861b039610345dd40cf87be01440b88a350eae033c55d8e7c819f18143e187bf00a21c6438d8757019a033c2f785e70e9215bc54591d30bf211ac303838b07124bcc083801110e2302c6e4807d008e0272438c0510c0a1f0c3df8870946b0f7c30287c30f7e01441d981708caf2c8c974417182e22a1c0ac8a8b23a605c430088d91252222c0c28377070a0af42fc85e708d61d241c4865707a60f3c276829707de497c7538ea1042e34641038c088caf17e42f3846b030a302c68c8a8d040231420b8c3df0c0e18140c2838906ee29a432b825b02e228d40ef8c07042d28d62fc85e708d61d241ef86070c0a17bc2ba8a0f096e39ec1d88a851cf9195e3a483df0c0e18142f785e70ade28d432b4a8b8cb639f250ed2f314922872534c5e70e920f7c3038605030a17bc18185750cae12dc1d88e7b1cfa3a143cd93091775195e0c285ef0e92179c2ba8ceb1cf62a2c73e43ed804e004c00843df80a217bc2f3865715361d5c559839b0c1e1ac41f68ea307be10842b98a67030a195c0288a9b15660e6c30786b107da3a8c1ef8ea91cea17e42fa838906ee085c6eb820708a6105460443df80a2183c3588e750d523ab47228757033217e42f38389070a0dfc1bb844d08e629a40ee81df03c208041ef89291042246459d8e0e94d3009c3588e450d523ab40ac92f3026e0044672807b040229a491e83de87db195c0288ab30736183c3548a9b0eae06640ac83ed1cde39b47358e710cb6180446f88d711ba231c49288f7116a207c42b8b3d0842150c25384c1198a392a59ece310bf2179c2398027164a07740f089191bfe2cee0d88160964b38c40ac82e9242628b69148dfe87db195c0288ab30736183c35881850eae06642f785e707120ddc1f681df042e28b4210857314cf04dc62a4a2d83be08040ac844d07be24a446c86010f8a1f04928875087db195c0288ab307362a6c3ab819902b21f0c3df82e925e62c9432d83ed0842150c0818c55145a114c6e58dbd2416299c8f54a2d82b21f0c3df860111b224a444583df07a6081c2768a2c87db195c0288a9b25e62acc1cd83ed0c1d2c960c2865700a22a6c3ab92f315660e6c30786a9033205641c483771d1e38fc74e8ea5164a1134210810318aa085c6e781db166b07841cd844d083a108c48c8cc51c1239645d98265098249c2592c65700a22acc1cd860f1d3a061454d92f307da4c245f283da87db0e6c3e287c10bf2179c2398027026e0044587809f19ca041c03d841907d92c3e068870f01a52be60c4830914c52ace559865715f2298c7434afd87120ddc6944a638f821efc5314af995662a6c97983091d0d2ace7338a9b0cae01443ab8e7d15662aee2f785e70e9215bc2fc846b141e302c71c8dc9170a17bc2f387490ade1efc6758de718a60bcc3408cae941f2dac5d88a0e9567179c02887570e9217e423581990f861efc1bf837705d20c2c5598c0b164638e46e4922f004e0a3c38d8c77256d2ace3a4837f06ee0c2c174865b02b21f0c3df860111b224a444583df07a6080410384ed18a228b66128dbc94471f043df8a2314521d345164a9d882a0f6a54dc65707bb01443e187bf07b92a661ce860e90e31c642768870950b2eec3408c88941f1f043df8b808caf283c32b839d030a01442fc85e7070a0ddc30786bb057a2a1459c856908e6009c09b8011190a041a542ca0f25ce3a1c5078051073a183c35d8e7d1aee06141bb8385057a205e3cd8a8505a1195e40b92f3030a06246898377070a0af4507839d00a21f143e1860f0d5a077c100865723c62a3432d8e451d5e3ab414a872705a219ec63d4a8d8726056430088d9125220b464a91ce950f062474385ef0312179c2ba818525e60ddc1c282bd17be35dc542c2951c712a0e71f82951d4d205e507839d00a2205a51ac30304ba48ac12d4a0f830a17e42fa8a83072e103451a8a0f149217d42fc8397081a061451a8a1d03bd29260c28377070a0af42fa85e70a2a0e245434a0f8312283a51ac39b0bde179c1c48377033a15bc6a28a0f8bde179c1cd856f0f7e283c7378e731cea1e6c6758a48941f17bc2f3839b0ade17e423585f50a2a3a1c6758a0f14460f2451a4a838bea179c28a818507120e141bb8a83150a0af43ee8835950e077a3eec18506ee0e1415e85f50bce14540cc81590bde0dfc0c485731a26077c100865703ba20d47228e871be23abc63f91e50fba107c14a80f125662be241ac5e70bde06242b9818506ee0e1415e87c50f861d4461d8bdf106a37bc74b8e4305e6153c6558ca90c6e2c7a542c0510c1e) (ReplayFast.packedGroup 6 0x17d428a887d0f8a1f0492c8bfa876f17d42f385150f8a1f0c7578ea323ca067c6778bfb19da18dc0c88bbe809317e42f3846b0f821efc1c585ef0712084c014807f0fa215c4743877103b61834024429782f20674743416d80a20e241c282130052076c0d2816d03a5067e14b87c30f7e30420bcc0510f7e0e2c2fc85f50bce0dfc1bb8749033e0e740bc83b714922a6c51a830b03be077410984730286108420e8435081a00b4336860f095e03640c88ba91c7a3a846f58dcd0f360bcc2298c96953705e41db8a49033e0e740288a9787120e1435d860f005a0abc543c011034e05ce0b981d294d300b466e4a658f861efc03a8d030c6a3302524c0bf0bf217d41c483851c4638a43cd891903962eec8f4840c876f179c1db85f908d605e40cf839d017e387c22c8a48876f05e405f85f90bce11ac70f83b70e920dfc1bb830b0fa229263ae8e7b15121f0c3df85f90bea01d46818635082a33021dbc0bf033e387c3a486bb076d1d766058dc882f3067c1ce8749017e01442fc85e706fe0ddc71281791cfa28d418581df03ba084c2398421083a1d74257866d0c1d1d7605f8e25033e3a740bc8e7d0e920dfc1bb8a350616077c10981dd073a179c2fc8473083a1d741c581431b9e38fc6f682f3005a0364008819117ae2e9c64483db0c722d8a51ac39d0bf2179c59c8a5108e505e60cf8051073a1aec30780bf1c4a0e241c2802d055e00440d3825902f2074a438c051055e1d5a1dbc3b710e111661c585f90712084c014807f03ae01260248010876f1aec1ce85ef0bce0c0c2ba84b7005a332a0cfc3b70bf2179c51a839b149229a48ee802d033e077c1098473083a00445eb8d770f3613bc5dd8dcb0322114c14b419f833e0edc5248a69005a477451a839b0bea179c28a87490bf20dfc1bb830b14a211cc0088421083a11645eb810301b235dc3df879b09de2eec6e5819108a629945934a69833e0edc5248a35073617d42f38515072617e45348c3b03be150c1098473083a2a1c546c7bf0bf217d467984531b9a34d42068195198929a61cd85f50bce14543a483930bf20dfc1bb82e90616294423984210a8629a4543c79b1d2e3754542c45317d929a632d83930f7e33cc22988b11b9529461099278949317d42f38515017e0e241c28e231c522f3c3cd8cd317a528d60cf85f50bce14543a480bf0bde15bc70f87dd8fba28766bb887d89de39e23eec5f90bce11ac3a4837f06ee332461d8c0b061637243e8c21318a10ede0cf85f50bce14543a48393017e38947478e3f19ee056c73e83b71876077c0ee8543042612a46e7891903f622cc7048da311ee00cc00a87d2876f0e6c71f815b0bf2179c1bf837705d20c2c1db828f248a00b42a18011251e11cc1099204876f0e6c02885f90bce1d5c2398421020633420cfc051076e067c32b839b0fa2183c3ee8871855e09723eec39b0e9217e42f785e7060615cc947841f08e6084c33681da8fa30edc0cf86570e9201443e881dd005a0abc0d38beb04a91f4602885f90bde179c18182530ae64a3c2398757842600a40d446578bea179c28a874900a20e2c2f7856f005a0abc0d480d901ae084c96a83030216097404f92b687bf17bc2f387490ade1efc61d83031d0a33ac3cd8d1a833f17d42f38515017e0e241c28e231c522f3c3cd819f17a61c9c0e592ef1c4d0ede2fa85e70a2a3a747538cf7033e1c9c75286af0c32014473e83b18736183a0cfc7490f861f043df85ef0bce3484691874f0e9a328c68b818f860615ca067c2130052183c12981a8817f1f043df83df0c0a02fc0678ce11ce9033e067805102b20f7c05f839315f21f0c30287bf0e360a3c38c84ed1d52063c4948853115e1d5c30287c30f7e014438c84ed0e360a3c30382b31c8a3a6c12684a905d2150c743841f0cda0772067c393017e0f7c302818502b20e141bb80cf057a0edc9738eaf1d52338c1688e87033e13b40c7892911b218043438689199d067e05f83df25ce3a8c3038605030a0e241c284b9096a15a41d892f3033e07740b681ca876f195c1db8751912206221dbc0cf0bea179c28a818506ee0e1415e80bf07be181c1db925f143a1f7232bc5f50bce14540c28377070a033c15e80bf02e2292492f83b70a4f0c240ef43b7a3ca324c68c417183123a1a067c0bf033a35fa05fc3df0c0a056402887c30f7e02fc73781710cb61c6c38c828f09da033c7188757033239ac1d9c60111be482c4638bb11969033e3e183df0c0a01443df8871017f0f7c30280510f861efc067871b0e321d5c14784ed07663a7405f8bb10c362f321d9c39302b20eca0c7c39302b2063a05fc7c307be181402887bf019e1c6c14780bf0726056471f8527146a482a067c0bf019e06141db81df0402195c54687490cb61d442b491e28caf0f7c3038a490fb90ede05f80cf25e628742b483b6831f222c41683d31646063a1d9c65b0766195c1e943b38cb60e4c0ac8ce6817f1f0c1ef860500a21efc1d980be8a4f18143e187bf00a21c64276871b051e0e4c0ac85f90bea0fbc2068a510c46474205fc39307be056405f82e90eb24bc40ef8601051e080446c91d7239d02fe05f83b70a860e4c0ac85271d3a3a8434fc65b0f361f42293c18507be4c2405f83b70726056443e84ed0956149c5dd8a690cb61e6c30088d91252222c34f83d094d3))))) (q (q (q (ReplayFast.packedGroup 6 0x17e423585f50a2a066470f83df0cb6056430088d9125220b405f8afd141e33ac59191cf197e3a1205fc8db122a24ac32d82e9060633ac5448764813f027c0b680bf0f7e1f0435b87710ace399a05fc16d00a21f0c3df87e3013e02fc6e285e70bf211cc7378e750cb605b41ce8e6d0bea39cc3cd89191bfe055c0bc8c0b083a108421e84350a8636542068db3002a2eec30081ab11b6235c48a89251256207c3b28163058f0ba4126c1e103b905e673687c30f7e17e42fa8d0314ca1c9c0bc840c817f05b405f809f1c3a093435983b6849b02fc04f8e1d00a200a410981a50356076c0f08757051e39bc73a865b02da39b4739879b123207ec6ff8d9502ae00540b18821103e24a4492891311ae1bd430087271b6605e61638e7082db02fc04f8e1d00a21f0c3df817902da1ac415d871a82db05e404f88710bce17e42398e6b02da38c40ad81991cde39b405f8e1d071617d41bb8e730a2a399c1cd842108b2150c2b681430336180446f88dd118e23dc45a8857094e00b412482e9103a39c426092391c9509260ad92750499066e343867d00e905e604f88710bce17e42398e6b02da38c40ad81991cde02fc70e80510f861efc73a865b0c02237c46e88c711ee22d442b847d1cce0e6c2108543095213b438c871d02f21aa414782e91ce209240ef8265033628b223ec09f1cd605b4718815b033239bc73a865b0c02237c46388b510e2179c2fc84731ce61e6c05e8e67073610842a1847d094d21c605f809f1c3a01441098029034a06ac3ab828f02da38c40ad88bd03b60ba40f0824d10ae23dc412891903f637fc9588d9482db027c0cc8e6f017e38742fc85e7033a4af473a8e730cb61e6c48c80bd1bfe055c30088df118e22140b684731cce0e6c20e8423087a10d46ca8e4b002a11f41d4416d813e02fc4388e1c813f027c53c816c8fc71acc91843db842600a404143b780a20e7452443b58606077a1d9c9191be9027e0b680bf00a21f0c3e087bf07ba027c3588a630ee21c6c38c82e90a860a3c27682bb1c2a38840cac15b2489027e0b683dd00a21f0c3df809f032a0ed41d984ed005a0aec38d81a90c0a18342f385f908e60e4c1db8e9b1bae114c5f68543251e3a1a1dbc5e70bf211cc1c9865b076e10842a183db02b6180446c88df1252231c44588b507a6114c2548dca87b70e4c71d8a851b790ede3e287c124b22aea1d9c195076605b21dac1950bce17e404f847302da0f7402887c30f7e3a7471f8dcf076613b415d871b1a0e18143068ea51cfa0ed42a18420876b3a3c0ad83930f8a1f045f68b350ce50ece3e187bf05761c720cac5e70bf2027c239816d07ba0e4c05f838906ee38947158e151c42085c6dc865b08a6077c174817909da2fb42a1928f1c3d05e60ad87c30f7e309204fc16d00a205cc04f416f873610840818082813f05bc1cd816d07ba0e4c05f8e250fc638ac70a8e210cb604dc0ad8027002205e42768195161e027c300810711be150c66c419582b601443e187bf0e360a3c1d9417982b61f0c3df871d1a160a3c8f9416f82da01440b7817385761d5a0b7c0bf1c3d05b63e087bf02e605b40b786b7180505be0b683b502e60e6c0bc80bf0bf217d42f38389070a0dfc1bb8eaf1d523a8c7158e45146a056c6f8830b03be084c2398dd7083a114c01b8435081a398448c8ab31c1e13b400c8cf882db05cc1cd816f0842150c0b68d6f032a3a847458dcd052f114c6c8419582e60ed41cd816f083a10842a1816d02f20edc14b8d6f0bea179c28a839300a21f143e183db08a636f46e58dd502b613bc2548a8d11661a0447b8d1d11ba229c0ca92a287b705cc1da839b02de1074210854302da05e41db82970ada35bc2f383770716050c2fa8515072611640168a510ede077c668819107b62f5c0084a51805a390c0ad85f50bce145402887c10f7e1dcc30782e924ea27d222cc39b083a2acc5eb8a8e852f0a5c75443b782f202fc1db8e2a82db05cc1cd816f08420ed40bc80bf00a229441db845902da1dbc30743b782e60e6c0b784210a8610742fa85e70a2a0ed41c980bf00a21f143e187bf1c4a388c7148e15179e38841db815b095222cc47b88dd032a183c3558e270e4e180468e867b1a4506560ca86010d0e34d2528c87d1c5505be0b9839b0bce17e4239844d076e084c02881db005205bc0d249ff9c763a4c0ad824d10ae23dc412891902c238120b7c389070a05ba4face431d2e093442c88c7247e27fa43ec21303be0dfc1bb8a5106150ede1da80bf1c4627d470a43b582e60e6c0bc80bf00a206747158a97017e05e40ce8e2b1d5217e42f3887108e60a5e6eb8453076d05ce0bc80bf00a217e42f3846b1c3e0a5c43e839d15361d7474386b70c1e2a1c73d802d00a2183c2fc85f5002205cc0c883db076a10320b9c02d00a20694028860f07120e140b98010950f00b40288389070a2a1a559c19f0f8a1f0c1ed8a6503222fec60486eb1bd12a761ce84b895370e74028837f06ee1f4422c830b0d6e29260b6860e90fb39f405f81791c3e17e42f3846b0f821efc2fa851500921d741db887d06121dd40ef85431492067c7424a498bea179c28a85f90322292454e91dc94930e4c3e287c319de33b45df863717da3a2a43ece8502f217e42f3846b017e387c73e80490eba0edc3df87c10bde15c43b886050eea) (q (ReplayFast.packedGroup 6 0x1adc94f40bf817e027c3088049073a00b4008809f00a21f143e1864f02f2483a0b0c65b192102fe024839d013e014405f8d130d764a7a05fc049073a17e42f3838906fe0ddc0b080bf02d611cc10b8b39263105ae0248161017e05c41ce8b3906fe0ddc18581dd070a027c1c4802702d60b320b8c377070a02fc15e816100920e7404f805106fe05c42b4830b03be01dc03c80d9095e4a7a0b8c16100920e7404f80510f8a1f0c1ef41618bf2179c235839300920e7404f805102c202fc68c8c0b1d0e2a2c0b8819909da12bc1e9860f1116185c4949333246506662fc85e708d60ddc1c28161017e0af468c8c0b013e01440cf8e290e5a16d4925417195160ddc1c282bd072605c40cc819b09da0f4c445892911b23a143df879b1619066e1ce80510972067c3028e290e5a492a0ccca831c4905c63e082d118c61d3462e41618bf2179c2358049073a17bc0b08a670ae905b64a0884682c317e42f3846b00920e7453380bf1c720ddc1c282bd06fe0c2c7428e871c3e0a545ef40bf80920e7404f80510d7616d43074049813e1f043df85ef0bce02fc02486b114c61dc41848a7b0ae1012604f85f90bce01241cd847d00920e6c05f816d013e014445e81610ede4a7a024ce6700920e6c2f385f902e211cc3da417180920e6c05f819d013e05b462193330332014410980290eae22f40d281db051e0ba40d581e102c2150c3b7860f0c2627d44ff84ef248a354a0b0c39b0fc6107a024c09f02da310c2fa85e70a2a02fc0ce8749033201443e287c30f821efc2fc85ef08d601243ae81710ae20c243b9881d03be077430281e10c9e19441f781ab0322067c7218eab1c1a05841e78173a3c220820b8c16d017e1d240248e7d0eba17e42f3846b013e17d428a80510f8a1f0c3e087bf07160ddc3ba8771061218140a18651005a03640c88a1d17f505b62fa85e70a2a02fc0ce85f9070a0ddc15e816d1cde38c47398e1d052a0624168889108d6067c64086810dd634ba0b6c0bf033a0ddc1c282bd0bea179c28a85f902da0e6c0b8847308422e347128e291b72114c0cf417182da02fc0ce8377070a0af42fa85e70a2a066404f925f031238947148bcf1c4238540ad81710a8612a445988f711ba4c1c0cd860082e3067470a815b00a21f143e187c10f7e1dd43b8928f05d21814355844d0c9e389c1f783cb111624a44299213076505b605f819d06ee0e1415e85f50bce14543a483891c3e05c41848834817f027c2fc85e7017e05b42398816817f02fc0b983b6817f02fc1db83dd1c62056c73a8e6f0cb6066404f8e1d0c022364494882d08b23714103818b03560b3222cc0bf1cea39bc32d8e6b03320edc1ee8e3102b638740b6839b013e0454738860111ba23dc42b88df118e22d4013874b0cae2c9422682010fea2bf42a192631a150ede04f85f90bce0edc0b6839b08b211f623987ec88b3014425343b7817e17e42f785e707120ddc689816d07360edc239821708b10ede05f8d1302da0e6c2f3809f00a21f143e185ef004e1d2c008847d0ae60edc20f416d9cce02fe2fc85e7017e05b40b984730e420e6c3dac41d0fc6027a390cd7f00a21f0c04f87c5017e1efc0b682bb0e36181432783ef18861c84276817307ba4ccc0cc8a8b0eba356a0b9c05102e505b605f83dd013e05b41cd81150bf217bc2f38389070a0ddc3da8473042e107421081df03b615cc08082cd2542027c16680510f8a1f0c2fa8389070a29ec302864f03924b3c91647b582da0e6c04f80510f8a1f0c1c48385004e208c30292210ca11d2e013839b071617e42f785e7071210742108573026e0044680807c8caf009c1cd837f06ee077c935830a82db02fc04f816d0cae3aa47158dd70eba1d2a32bc38902da17bc2f3856f0bf211ac04f80510f8a1f0c1c2875d1446195c3028651123207223a5c2070f6905b674380bf07ba17e42f3846b013e01443e287c30bea0dfc1bb8e7d15760c2c0b686570c0e0e5c3a546579046027a0b6c1370c1a315205fc09f0bf2179c0b68473017e195c40b8e870bde179c2b785f50a2a1f7240fc4890bbe233c48289032615195e04f80bf0bce17e40b684730cae205e1cd87ed883a1f8e02887c50f8617e42fa8611086a1d2e207864e8caf179c2fc84730bea145432b875d1d5e0abc0cf40bf8bce05b42fa8515013e02fc6388d191926114c5e7820711c102fe0b683770712085c2f385f908e617bc05f868787361166210818f831e077a05fc16d06ee0e2410b85e70bf211cc2fa8515017e3aa48f2875d17f502fe05f8e7c82db01440b6839b08b2129e3ab82af10f911662fa85e70a2a1f141c2837708b231c415e84a71c56391475791e5052a0b4468a8c6c894f0ddc1c28459057a17d42f3851502da0e6c04f85ef06fe009c68785730616107c0ef81dd18764acc5e7928f02b208045ef8c3b004e343c02887c30f82113403c874b24963a5c7218def0c0a184c2a782f30fda499222cc16d073617d42f385150bde116421085730606342a22cc16d0736179c04f80510f8a1f0c2f7845908fb027c18185b524a62e1222cc57307bf107c0138011076f05e4308864e82f317e42fa8a7c82db01442fc85e706fe0ddc235816d0eae22f415787d1061505b62f385f50a2a05b46388e8706ee0e1415e8e1f102e3a120b6ce7d1d0e02fe2f785e70ade) (ReplayFast.packedGroup 6 0xe149614a718bde0e7c2fa84eb00921f0c3e0881514e22f145c78bd109822f5660d8c1d0d862fc25e8ce970f363a6a5c7cead23ee2e3a5e2c7bf017a2fcc5cb8c1f0d8e47da44cc7ff0d0f1aec2f386b90bde1a1a3ffc39f0c0a1f043e286710bf217bc90a844a81870e7c3e287c10c0a19cc33885f90bde2f4430287c10f8a19c421e8049123200bc02481190d5e1aac3e287c10c0a0e240ef86a9073e35bc3388423073201443e183850022004c3ff80c317aa06940d581d30c66193c1f783a5110e49245e288991c212f562fc85f507120e1499781c9102a105c5ce8bea81870ddc1bf830b009201442fc85f507120e141478ba7258620540688417018604dc0818b871a321a0c1038be917aa1d347154beb9d461e6c7504be58cf6180244cc389070a381c70688990f36046401881c897bf144c38e4bd9a48631ca448c7c30f821efc6178c2b185a1d3c4484bd797d61b825e9c82123ae06325e8c1fb08952f3e2fc85f5082d2f3690c88cc978f320c0704bc58f8a1f040b181e10ce52f0e41483a4978310f420e47e58fca4a225dfcd6b0362353a5dcc2db09712ed6093832d01710c9e1938126976716442ba4bad80f22e925d4c02507812e9e01881a8974b0d640a14ba39b7e37042fe4ba18d6e15ac25b4b9f87de194a5c9c02102fd2e36041807d171308cc04e4b8399fe12a25c0c4ef07a52dbe3e692c896db0a3c0d34b6b852a06325b1c4ed168312ec25a4b3f89da12ec2584b3d8ad6299259dc5cb02852cd61ce8010964f0cac117838c964b13043664b0f852a4722570c62915c12c3606885330a292bf627783d095f3123c1f44ae1837e0692560c4bb1577150c6394ab9892e1eaa559c4ed09492a8e2528aa187de13b41f54a9b857a034254bc4ed07a51556285874507d612342aa4a8d8faa0ea22aac3eb14ca101c2aa4a878eee1dcc1ab87ae950b15f41d44a8385b6129a53ec201239d29ee26a84b68aab15542af85fc94f3007c1e04a6789ae12d2532c6b715390246048805494c70a143714a518c52294252ccc65074929460e182a3034d29261f783bc946b49dc1e84a2da4124b2a511c4a70cb1287635586130c1d283e25d8c7293eb00c448e49418c4e100c1f4493580460efa48ec627123924ae92d84a892530a548e7492580460f0248ec40307d5245667383d0922709940b3490d8a62129a485c543095124161cb86150c1d240e00c8f1691ef09948e448f387de12ec96048ed87ea0f42475c7270d9522ee45d860091cb2e6c25248e390b24722470c1371235237e24b809a91bb14fc05c4287850e060a46dc7670c1d111622283c491b333fc41348d7894a490c8e4478d8d561e343bb48d584ca234e8e488cfa436059a466c01502c5232e1cb880f8d56203a464c4c10949231e31183c4918b047402e48bf8c4600941e248bb99fe129245ad1e107a122ce1cc8c6a9163097c0b348ab82ae3032450c395116122761cb92c4900701443e445238296148a0a4c1491005226e3dc8ba4912f0e74963489182b64972445c14925ed22163dc92ae81bf052c06f487d8f722a8a43dc7c325bd21e616e929c90ef1f0c6c543a387220e8a1d4c39107511cce3dd87328f431edc3d047a38f6e1e8a1d3c391074d0e961c883a48f071ee43c1416382ae058a1e6c39307990f461c983d082cf055c0b3416582ae0592047c14d011d022e0a6808a8d431ef435040dd82960372070c14b01c11e163dc87848f131ee43c447818f721e023c3c7b90f0d1a763de869c908b21ec422487591a622aa436c8d31135206e469881a801321b4004485b90da216a406c86d1019202e463880a902f241440b4873920a2282426c905109921c648e88be90df247445d486b923a225a432c91d10c9215e49a88c4908f24d444e4839926a21aa41ac8f71219202647b8808905b24a44724823924a242a40ec92511c51976476865c902f23ac32e460191be18022efc8d50bbd1fd646785de8fdb23342ef47e39196177a3eec8c90bbd0db643b836c8fb721d41b640098fb600223e5c7cb001112961ca84a489530e5425447b5872e48d2098c147026102360a6808c8f67056c909424b82b6092a0c6c1590319062e0ac818a87a70e4c1e94135828e04d23d8c5bd15711ebe3df8ac08db71f0436d47ad8f864a623d5c15515c10f0e01283c28f2f0e5c550475d872e296208bc14d022d1d2e3de930a8e8f0e5c63c4745805e4b923a1c05126591d0629a92ce8e7f0b7496e472d803a49fa390c2dd25410a060108280813b055404e409782aa025a04dc15501350f061cb83c08133055404c412782a2049a20ec39b08391a9e3e286a6877f0e5c1df43c5872e0f1225ac39d096912ce1ce84b289630e7425843bd872e0ef21f5c39907d50f9e1cc83e687d30e641f444b7873a12da20dc39b0835107e1cd841e8caf1f0c3a345b58f7e1eca25cc7c30e89129e3e1874288fb1f0c3a044758f861cfa0a1c14f028511be3df87b088b31efc3d744218f7e1eb2209c7bf0f550f7e3e0879687bb055420943cf86624aca1e5c1b7076f0db443983b3923a20e21c5c36d0bbe4ad443c42cd823a042a0cfc86f06d9066e1b6887b10f1066609b807c82f300ac96c417182b248ea05fc60123b223ca04fc4750bca11ba024c049017e0144359809f073a4a7a05fc049073a027c02880bf02d7))) (q (ReplayFast.packedGroup 6 0x27409b807a8d0f01241cc80c300a2183c30d861112320e241c281cb0bf217d420b8b871ad50ee630e860e874705d412d42d18f9a1f8a023c105008e01ea0c4c15b0c01061e3be877f071505be48b921c8187012440a88130c0a1f043e28051018600c40d2867307120e140fa81d2818706240618d6f0f8a1f0430286730ce201242fc85f50bde179c1bf8377030e38640fd820708962e8c3a884650056077c343816f0615061e30287c10f8a19c421a81870d721aec16841878c0a1f043e28671009210d40c381ff0d620b461d182d11c3d0e8e5458e8685a3012440986050f821f143388447086a05643e287c10c0a19cc0f08d9d1cf20e540fa8a0523fa2f3470141878c0a1f043e286710092204c21a83a31ade06243e1838506ee0af40c386831d0a38e470f8e7b052a1c9c63d4187870a0ddc15e8075189a0b4433f802f1d0a01443e187bf0e4e294c52a921d2466245c41686f309da0fac1f7863f030e387a1d1c0c31ade35cc1d183b90d521abc3ff870f1cbd0ee60248d730d5e0e8c99786a90d5a1aac0c48d6f0f8a1f043028671086a111c1dc802f02310ee62f785e70ade0ee4544889887731a0c3e287c118fa31d43a68e86874735bc061804900620e8c40983b887471f143e086050ce61ffc1d143b980a2012401881a50f8a1f0430286730ce21f0c1dc43c382b2477a1dcc3b907562f5a1dcc81307320f0c1dc801087870e241c283c303a5062640a8049102601440c4803112660692448c3af23d920560618d568fff1aac3548e610f36397a1d1c1fb0231062606186050f821f1433880490f861efc2fa85ef074602f461b818903fe1aa43ff8049086a204c73d88130f861efc61b807507120e1446641898f861efc1d18c3700ea030c0248389070a062472f8813119a3a820c4c1890f861efc1d18c3700ea030c30287c10f8a19c40248389070a205421a881311223134466c63703a22e5a448c5ef0bce1abc35d856f1d061f0c3df8c37017a1b0c3938bf31d46094459b48158f861efc61b80bd0bea17bc38786af0d761ffe72d84eb17211c3e70c838506ee0af450c8e2c83130e8c061838506ee1ac435c8189057a38647168a191cbd0e8e0618d6f0f8a1f0c3e085f50bde0e141bb870f0d561adc35886b9057a062470c8e2d1cbe13ac72d829507462ffc3608c00831318143e087c50ce210d470f852703111c3e06186050f821f14338870f1cc210d4743470f9ade1c3c35a80c30c0a1f043e288cd0ce11c3e06186050f821f14338804900a20e141bb87ff051e4cbc38782bd03fe00bc96c83eb1afe205470c8e2d1caa396c726841911222ec491748158c0a1f043e2867100920e642fc85e716cd1ffe0618d6f00921f143e187c1171e13b4289850b16462ffc5fe8c010d0220545fb8e6107aa204c3ff8bf4971f012401780c30c0a1f043e28671073201443e187bf0bf2179c96c8abd0e3a0fac72f8b67875e10d48f684709647030c6b786050f821f1433880490a262264466c79b1cbe10d474248999c563abc14a8e44902b35bc5e88395018618143e087c50ce217bc2f3879b0e9a397c721843502b615bc2548c2919fe2f92061c049005e030a3ffc6351d451dbe2fc85f507120e140fa81c9102a105c3b78e23040e37323b7c7c50f862eec3418d0d179218ec66143a398ce1a0c5fc40c39232233444c87ff01860e7c02487c30f7e0e8c5c788150ede2f7c02886bd14e32f3c4ffc50b07d51dbe0288ba703be1ac43a8876f1c52388c9478abd07aa2e1a1d1c89900a20e141bb89ff0d620e8c0d282bc93ff0a3c3ff86050f821f14338843d0ce622640618d6f03c2108c024839900a21c3c96c83eb08ca0fbc4ff81a517d200440098bc523f620cc3ea83a493ff014438783eb073227fa466c8990c0a1f043e28671018619cc0f0842300920e640288a71119a07d45c7870f07d627fe0d583ef0022004c1d2888724922fac6a5470f8e1e142c35e48cd809229c444c80510d622c8c5d383a391320a3c2f7839f0bea030c35b84eb0c0a1f043e286710ce601243ff843d0e4206ac0f0842300a20dfc0fa81df05d20c2409383a307de2d9c1f543a3919a0e8c4ff48cd9b4e382c00b8bc311990e8e26083a3110e492442d8beb259637e25f5c01902c52fa66de8d831ba236d400b88d496471f143e086050ce60e141bb82bd03ea2e3a538cd6f164622643ff80c30f8a1f0430286730092014440a81a514e21adc3588be90ea217bc1cf85f509d61f0c7118e291c4e38846dc8727098211946744be98bde0e7c2fa84eb0f860e141bf820703ea38546fa8e231c52389c710828d1643099439384c1188929c602881a50092205444c86050f821f1433887ff01860e7c6b7867303c20e6453889191642106423280110f861efc0098be9051e1c741ea8beb040e353a5f5cdd71b7202946e64be9978a081c6de8db511aa37425e2ce151bea23547134b2180a217e42fa841707d129c66b780490d7a24641cc87c30f7e0e141bf8377051a077c1858b3908ca34641038e151bea388c7158e291c4e0994393879b1895226630287c10f8a19c43ff843d01860e7c6b78673009201442fc85f50bde0dfc35a86b90d76226420c846503ea077c1da825304a2049c5d38b8f102a29c420b83770bce050c5e282071c462c847154bc59bae49b46e64b8f8712) (q (ReplayFast.packedGroup 6 0x2f60ea8772814b0a3c12f825880a30c2497c4049809247a40288d5680eb242c947405180ea17e40618051072207fc30e876f0bce1c3c05283e925b2107494783ef09da108c3368543074a077444388830faa0ba442d925b0efa38140ab86010ffe06743bf40a58bde47a42fa80c30d7e1c3c27581ff0c3a1dbc2f3861100ea17e4100805107120ddc2268465042e06140c781e10cda0754265841f0a8602f495e9333014a1ffc2608813104e0dfc704865b1c2102961c880510c02281440992191c0a244c05240bd872201443e187bf0d120e144098e8f1c0a3a2c74b8bd10e4e22ac05e86c71a210e1647c83848d1301443ff84c11026209c47c868906ff059c5cc87591afd063e1c4837700ea119410b844d0bde47a42fa80c30d7e1c3c27581ff0c3a1dbc2f386050c220e4410087c50f861f0433b81dd084610640c78743257a0c0c40a88030ffe13041bf8e9d1d4e3aa46f687270a9e34221bfc65b06fd20561d484c11acd200e43f87d511e20e1630081570d110dfe1c887c50f861efc1c4838506fe0ddc7078e9b1d463abc0ab84c10e4e0ea46888d0d0faa2f923a1c44d0bce08043a1933310064a141c286bf06fe0a343e186891102205474e8e8f1d4e2c8471f48818f863a6c7518eaf1642391240ac39102c2196c74b860109822a32401c3911102477c1d484c10fff3a3c32d8e9a8e1f07fc30880750bf247a4387476f8f8a1f040fd843d0ced1d462858a9c8e1f014453846899c1238340b08e1083ff24642f791e90bea030c35f81ff09d635bc3e287c10ce60784338843d084601d42fc839b00a2183c2f386890e1e0e941d483ef09820fa474d8419031d1c3e38780c30f821f1433884230ce607846b781ff0bde47a42fa86bf09d60e6c028843d0c1e179c34488871106492492d816704ca35fc0ce8e3b09822aec0c7470f81861f043e28671084619cc0f08d6f03fe17bc8f485f50d7e13ac1cd805106fe10f41c4860f0bce1a2403a85f9070a0ddc7028e0f0982063c1d4841911064b6492d8ab28d130e443df87490cb61a2435a870f1c0a3834260879b075228bc97d470f87221f0c3e087bf02ae180450287d524320ea40b384c10d8a1b1c5e88d368d130e449998601140a1f5490c83a9098238144898e3a8bcf0e241c2837f06ee006400b8d8883ff35bc3e287c10ce60784338843d0846030c1c880750bf20e6c100805103fe246430786b70d764ccc2f3844d0a160fac1f786890cb6180491987d511e20e940b080171b591a266d78e111c8a005c13283a51052059a2f3d2d9095e4a3a08cc4651781030e0618d7300921f043e286190ce210f403a85f90232179c3cd8d6e8bf30e241bb802b0062085a2f3c5f90d5235da061c0c30736179c6bf45f98c320e6c028860e8bcf1aac40140c39d5a014402487511c4e00c40c784cb08320fa41f780c2899701d43e287c10f7e19dc33881d50c0a1dca0c7c0750f8a1f043df87710996181492c40c380921d44713803123d2396c48c8e0b0032014420e928f25b2108c2a1856709da0e94749892b1105029671d92bd1c4101d605291e9018601241cc80510f861efc2f785e707120e141bf837712321a1c30781df03b6200c30882e90cda107c2a18d6f00ea37ec7058e071b12005c3448e0d03fe4cc438c8e05051e13b40ca85f9031e37e2344c3910a86077c17487c30f7e1c9c2fc8e110f36294c34f45f98a86077c1748051251a1d442b38df91bea38140188ba710260a3c42c92ca80eb35bc05280490732030c028860f03b619b420f8543083a11940ef82e90c221a1c401891923d21f0c3df8389070a0ddc0ab80751ba2396c6d38391003200cc2fc87191d561a2434f8ead251a1c3c15e46c1925a1d92344c051174e2af41038e268bf33a7c2328dd100a20e241c284ed07aa1a242fc828f174e072c7138207170d1a262b38ead0cb647c22fcc54303be0ba42f785e71d2606547208305031d01d605291e900ea355a1f0c207031501d60ab8d6f0712012405283990186014430781db0cda1074232841f03c218444018919070a0e4400c807503fe15a41f081d30bf200c45df8beb17b6209c45392bf0cff00dc3ec45f98bea01241cc80c3014a0144307861123d217e420b8385071224640e981db0cda107c0d283eb177e12ac33f43e1897612d41f080510f8a1f041c4838503a606945df8bdb0d8202f45ee8683172901d61c88d6f014a01241cc80c300a2183c0ed866d083e0784308880323d217d42f784eb00ea00c45df8beb0cfe13043ff467f871224641c281c91ade012405283990186014430781db0cda107423291e90ede2e2a03ac0190722055c2a181db03c2014440a84c11026209c0b3825f11321804344867f00e922663e187c117a9205674580190722076c0f080510ffe058c0d581b1034a3882409ccff0faa13043be8aa1074d1ffe41292092492055c3ff8e9b0cb630e23ffc1df05d24a343bfc7b31c751df626084a2814b35bc02483990186014430786870c222464052838507120144387c03103a60692343c1fb03b50296343891900920e6406180510c1e184430d80a51c3e081c6e440a5814a01440158bcf07d502960158389070a072c3e087bf0bf217bc2f38bcf013a01ec3878513019a142c7018571177e1dc45ed8e1f1cf602945dd8c8b17391c3e01583890bf2) (ReplayFast.packedGroup 6 0x1cd436f4ca18d66183a64bc01b1a7d32560aa8c93887a2052648c6130e6a1952647c1e102cd322e357825899130a3c0684c8587ea3562640c43d0cee1dac20f4c7f85b2069a609c491182531f616e82d5034d31ee302832b065e19e2143c1f1050d31e62a784a898ef114c63ac3f5251131c61cc839b091e11aa623c0e1188e0232637c2d7046206440e840cd8d76033412e834f0286141c63740cd8d760d54066814318df170454e4c6d8a9e31ca5b9c43716e5319e1cd858698cb14d429683ea987f129461f83a68db70cbc36d4c6388ca107257ccc2915f21a9a630c235179a30a45e44c5f845e0e3262ec62d2549316e2988474856b00b415a81a88937126c04d4c598b7a11ca62ac11d0209314e0d3835305aa0122626c2810719276e20b83ea932b4574229915092b70d742e6814292a7124404e494b92a626744ca894a92a7276c4a9806712b5276e030899513b5312e09380b6965f08340ea8b2e986b07740ef81f103d63076108838c965f06fc30b81db03ba3074597821105aa30d2612c1f3184930b631292a4984b076c0ee8b231849305e3128ab2982708cc0398098944b0fd41d249ed8e9e1d6c52149e593da304c4f2868b1449304e341868113b52e4e60981f5182e304c022861d185a30cc5c94a4d86b60d440ef49ed9456293434289ec98930d4c9534c4586b63042621c5c906ae1162463c41d004a188c463841f175214d42de8591091a17f2620c41d251e0fa496c8bfb8b762fea61dc2d702f930de0fa861d0cf130be2e38ba4932b01940318994984b00740f9920d184a30bc0c14c3586460e32618c00b03ba076c0bf818318560c8c6184c2f864630ba619c1dd03b630c61a68c2f84620e32616cc13004230ae0c182dd02fd30960f9801d241a0b740c14c17982607c46128c17050d2f260188bc8985312643534c27804205ea612c61d1825308e091805c984316642fe4c1f8a26035a60ec1bf0c5205fc00581a6983700c496c4c1983e2077260bc021182530562e4846e9827055c0ad8f00982317242da4c0f85c60342606c5bd0b862a72605c3f5074d30263148a1c980f159c532432583be0c940ed4c0583f20772601c2f9023e0412600c15702b20b3c1dbc3b703652ffe24e824117fb1a1c04c4bfb8a5e2ad25fcc6ad0f912fde16d8bb90cae1bfc3e44bf583f22fce17d81dc902b07ec40a4bf1886610042fe4bed8c5e00c45f64bef83b60d2c16b8bde97db069416b81df06962f8e5f181de97d3027c01885cb013e11c4317848d019a0faa5f2c1f703b92f8e0ed8bdf846e0c941c64bdb85ae0e325add2a7034127260f581da929300a44a44813829e054c4094045829e054c0ab8159008a27245ed8df317ae002c40949f7829e05441818104939301140a88153004202d24a8c155029e2522022c045072e25444e4922902b605640168e1292a30114011839712a200424bbc02d0b0d01161c1815502a20df41c3837502ae01144bb8d8900364a024bbc15502a2056c4e4872d1b1d011602281f512ed2726010815102a64a5a4c1cbdd075125de0ab8d489293084c03d40458072055c02289491a9125663158b5a92a3055c0ac802d1be525262f885fb08960e6c0ad8159004218740c1827b13ee384a022c15502a201144e48951008225da022c1551292011401f8958929305540a88983008625224fbc0210c3a27dc0ed819302fd2f7661f8c7297b7056c0ab8df697b3008c05a4bd782a2054c05a4bd58d7612d25e8c6730cea0cbc5e7c59f07bd2f3624782350d4d239e1fa863d251249dc4734bc98c5e0fa25e2c6030cf22f0e3398bbf892a1a9a5ddc52d1763170c2fe4ba78d72096a5d1d1d723c20f44377818c973b1ae412c4b99813a08cc0ed4a8385b62a0c32b86ff0e124a7a5cbc53109712e5628686b3096921de1728876972321040f44aeb8b8a0d5c38a845894ff10d420e4a5f94be01040228a7e94bf2bac0218a5e971f090404e4b8b8a7e14cc38e4b8782462d9e00d80b296b700bc28992d8966f4c440704b318a7e195a597c61702f92c9e2b3841e94f3111c53c4b2383b60d340ee4b218b26166425b4b1d80ba015c585c23901352b160e182a5034d01260248b268aab01242aa4ab580922ad252bc04914ad2af602492ba957701249664879809221e22fec0490bf90e36024838c95671a9c11a8aa183de076a546c04903b606940d481ef05ae0e32545c4231513113420e4a7185d2077a440c88116f5294e0778b0a945f00cc3ec48d991b231ca516c019074e20a40b24a198b720d24969490b92160ea2499cb1116ca03b4646492b958a2cc40788b2e92330c240ee49138a922042485c15725f523360ac8c6e914f00840c048a18faa0e9a44cc2e91459220e28982bc910332b40768b1c902b006c02c4813855e0342361c1570d862f8c0b248038c0e00423ffc019074902fe05f81608f8b13041d343858062069a0b7c16f07091f0e90e87c1a41247223dfc01b0c0e31aa3bfc20103b51df600d811d01751dbe01681a48eb3056492391fa8e870c0c086470f8f362282379d21916911a262b4841e8cdb1d345ad45f9886e10722fac4db096917be01883ea8bcf1adc30744cb8dd21e821c4c4ed09510e163cd86f2809301246b1437f852a333a1bbc019075107fe01191ec833b06c40c5418fa4b631ca061cbd90495)))) (q (q (ReplayFast.packedGroup 6 0x4242fb8383028a054409784891636195c69086330e96241c484930f0b6e066c6a282c517562bdc43b8d13190e05dc29485b90fe91cc618c8155152219943378ca9191a01042c68d6710221cc26b3c155152212246b1c87308550c66084836506ce0c74088831906422f9c61e8cad0cca32a40aa8a910912054c55b85f7011e315c2db85250a56241c64c8b1b0d4218cc6764d5b8f121214168431b845a122418d4d5382a205545308b05021208941168aed0cca2c62685c5e906ea11ba655c66316b1211e24280410fc6211c21547818212355c66b86bf029e05440a9897f195605dc685814f02a22b341a485ad14a62d642c08d530f01355e66b86bf0212053c0a880f101ea25cc65581770eb616ac19e8b7715be0c543c18d53926224fc3d086e91a752dde0a981511a1509b60a781510212335c4c68cab02ee2b6419d8ab10d7e05141768d0105e61b4c57a82cb259221741364b19829e054458c80ed16ed11660a78151021217a41ba84591a7605da6a7c14f02a22b940768b2a9a9734dc69d4d45859e023c088819a9a7735ec6ba879b1ad934de2fd83870e6a1a9a655c5e906ea11643808ce29637042458d8caa910304240a78151110134d619e87a0989f488c0c64b4583ea076258dc14f02a22c6a57bc109029e05446278b4501de2bda46dc02d01a519a633488da9a6718b43074c118eee1dd43588c108213053c0a881091a8d34be3cd86f89a5b10f420f4b7d8d5e09fc12d49139226023a327c6130e6a193a3aac6130e6a19421bfc4ef06fd19b633687550e9e2df2336c66d16a534ae3e687869a5305440a78153154e147c2958ad71a322b72693c80501c134962f485fb08d6142473b4d23845a327a097c22d0a560b4c1908d23025e327a691c58f0912148a690c14f16a605441a4834102ee344c6274d1f8bb2347629480e09a3717dc0a782cf05962cac5a186d510ed34362fb8383029e251449e87a10dd2129c35f86d11a1934662f483750e0616d268bc14f02a20cdc19e8b471a2b344c0bb4d09859e3422689c5e906ea1c142da4d118bd20dd4687c5b510e211ba686c78516f5342e36986d1016d34261148c9e90e31ac43bb47ed8daa2c5227ac7ed10e213d2683c155029e29b41168b5496f3053c0a88b5701de2c22529c14f02a2294a554c14f02a2054c55480ef155d2c6e58d80ed16f1340e076858f16f52ac60a7815102a62ac40768aaa9a03053c0a8875b0e9e22025acc14f02a21d34529ca5316b133f601681a699f7339c449928899ef31942fe4cf586b6085c31685b48f1b164c3c64cf3872a0e4479f4cf1872a0e448c049db99ca276a48ac39307ea245207fc0ff19df165c0934ced85c21b5432b4ceb84720272271c0370011137626e84e30bf933a621a841e99cf05640044ce587d6123496c4ce38d521f22670c6b10ef1337620f848b251d3366217868899af1aac3c5877699ab123c3534bdb8606008413d825504b618141da81dd030208bc1a981f117b5334e18181dc96730e6c59c4cc9842a083c1c64445803e1112658c25b05aa097248fc5e30bca4b6448f83e6954b07ec3438397088e007c5528058995f059c163824a994f18746184bbb89161adc59086b714ca2eec25b4ca589a213f4259490b8722242a396ca7f0b7a107a251c625120901de1ca9260800b00142f885e90e5a127c2b8856f02a2053c1848104800b1cb40aa814f02a2054c2a18ca5083201dc00284bb1962128c0198caf194e33244fb8dbb0166097c08282e90185063e0c7888e995f32942a1872d02a2055420c8cb10016329c65744a389761134251814f02a613b427780d51b560a3c15d82b31b1a363c63988af116e475c661c85b199932be0a7815102a633244fb8105195e0ba46614005994e0012663c16724e6473a653c077194a1134396814f02a6150c65e800b194d0016652841902aa054465880049737053c0a9800b01a5128e1e98b9b094532f61cd91ec994f331c9344005994a01dc226872d0a86053c0a98005051e03542769268800b33240a8814f020a0ba44fb8caf02a6001492284ed01a6002c05a4c898402058203bc72d00ee329c6698cc913ee32bc65e8031029e05440a98543020a0ba466a80b7097631cc45b885b19124b2a66accc902a2053c08282e913ee32bc0a9825f0496216467f8cc70951334e0aa814f1291329e6528419194d01de03b8ca50832318c6538cc913ee220a03bcca50832329c70d8ca502aa053c0a88cbd1b2600d46f089f71c5e0414174891b029e054c1008077191248ba441c383029e0dd40a9802f01a2220c0694cc9999200cc01b8d849993360401a8db0994b32946644ccda39e4b2c665c20114e133265e08d43006634fa663c4ed01a5331606880d5005e1452661c0d101a60a3c27681948e1f196c3874cc1851a02da65fc14f02a600b415d80d0997b364c0198dc299770a3c06a4caf9b1e00cc6dd4ca582aa053c6574c958d664a7a396c72d194a325401a8d3e997305540a78cb58056119403e4c95992a1cb2659d27302c532966a385691ac91cb66528155029e05446e38033006e36646f2872d1c0204144fb82e91c6a006c0aa815102a601540f088cf04be02ca467c001119e092a658c01b00ad32be013807c994f055440a4ca582aa053c013807d0bd217ec2358e770fbf053c0a987de9947) (q (ReplayFast.packedGroup 6 0x4b4178833b0ff6200449f930f05da1a8431b8d4e88ab053c0a8810901c626341b5836d00be2b640aa8a6100c22bcc0318b130baa05dc3db826d025a2c1419d8153155617dc1c1814508aa2c6c265819f153e24fc64187a101c21ba429284a70da22c522eac5e90bf60e1c1ba8cf508de11c42e8c669083d0bb60a8838706ea1e8437685d084db0544071814f15b204241b58b050676054c555814506fa17c43a482ed07be342c0bb87b704da2c6c22ac52b05a6327a1b6c36b05e205440718b050212053c56c833b02a62aac0aa8a61028a0df42f8836d0e920bb41ef8d0b02ee1edc13684548b9f16e409a436d86d60bc40a880e3160a053c56c833b02aa29842fb8383028a02342db85cf0baa2c6c25384cb155a335c57a8d3d061e0db22eac15102aa038c53082f102a623fc55545cf82a205540718a6105e202342db81531556173c47f8b1a8b9f0dac0a880e3160a053c56c833b131a051426585d506da0c441878aed15ea19ac18c86fb0b9d17560a880e3160a2634084814f0f7a1edc69e8b1902ee1d9c32f85cf8e02183a265c15302a2038c55582c505962bec57a8d1306310dae178815101c62c14084814f15b20cec0aa8a6106d6173c08d8d1102ee175404687ef0bba24fc26545dd823605440718b0511020c543dc814f15b20cec0a98aab0bee0e0c0a287f10b6e1f341b6878305a61afc2538b1a8bab34443ba814f02a204240bb8d3b02a2038c0a78ad902aa29840308af300be0424688817706d6046c2e78b0511020c543dc833b02a62aac0a2838706ea1ba43d0894503360b3c1628ae50ba32bec0c8821688ab2c6c16987db0a9202321b5c88106d6046e3a485e906ea053c0a881091102038c08d8b0486d705440718b05062a1ee4178814f15b20cec0a98aab021217dc1c181450f0e24c449d893d127e066c16282d305962bec58d8af51a2605dc2dc87a111a21ba429287ed094d0bc60a880e3160a053c56c833b02a62aac0aa8a61021205141c385dd0bae1214244847f12662c6458986670cc6220457782f10f0e24f40cd82cf05a62b9458d864919a90bc608485e9029e05441ba874902371d3c089c46f02ed038e084814f01c62ac4076811b06d6044c1b082f11a2e2c6c29584551102340c43e8459978e24da22ac10901c603b408d836b0226053c0a8833d02ee0cdc5a3815514e60c4c22a8b1908b224ac335814f134a17a41ba858f88de16d438992a488b3122401f81e9108616dc0474455829e26942f485fb070e0dd432f86a708de30b42da436b82aa053c08480e301da29cc0a887bd0f722c645bd86630cca2d9402d80411a71046e0aa814f0212038c0768a730bd205441ba8225045a24ac58c86651a1e05540a7810901c603b4539822d16320544112892b0cce2d943328d0311020c4c336887d12761f8408d4113829e042407180ed06262ac40a2815106fa17c408985d10baa147c292852b0a522dd45b88b1b16c2346468d8177033634343a48d010da20f7a089c14f0212038c0768ab102a2044c16282d305962d1c58d8b431a2605dc18c88811a061dd4680887d126224fc1b585b116ea1c2c22c436b8f421ba422c43198bee0df42f88aad0da633841ef411382aa053c08480e301da29cc1898ab10bee05140a885fb0fb64b241b68873261e347c5b083191a12044c1b5838b1a0616342c4893316e2198c1d58b19082e18cc18d436b8212038c076814f16562d842fd838706d61a7458c864b0d4d0dae2e7805f029e042407180ed134a055453985e902a217ec1ba845516d211cc1ea83d716ea16c40bb846f0b6a1ac43bb866916ca01042154113828a038c18992c90632066c49e87db0a9205540a7810901da29cc2f4815106ea044c04585cf007e010449589330cde22043c3874908de19b218cc155029e042407180ed14e60c4c0a88485091224cc58c8667125600fc5c841138fb60e2c2a481130115038e0a98ab70b1e2c6c29587bb06d60c640aa8a91029e2d4c084814501c632a411684891a4604ac47f40e3829e2d4c50581090bd205442fd838706ea038c1a481770d4e11bc2da86d58c4a176e358929e81c7054c55b858f163614ac1b580e30632055454881450bf60e1c2ed86330d4d176e3dd889b0e6632b44908665033608945f3458f81c635c40848d2106d6038c18c81551522054c55b814f028a054466b8d0b02ee1edc2c78ca9045a348c0cd85d50a4a24f464c87890da232b22c7c14f02a2042466b8d0b1a9605da1b5c0e3063205545488153156e053c5a98109028a05441b582c505a60b2c57b8b1b187a344c0bb85b90bb61b4c36a88811932163c2928789029224ec01f804111a22f9c49984890cce32a22edc153156e0b4c58d82c515ee282c2fb8a8281c7054c55b8a0b0bee1afc07182c505a62bdc5418b1a81c7055454880e317ce089418c8153156e04240a287310bb6175429587f716361f84690836c8e63055454880e317ce00fc1128153156e1cc42eb8c568e6305545488153156e038c5f3812f966e1fda071c6bf063205545488153156e17dc1c187311102163c0978369045208b45d58ca910f6199c58d8c8d0a560104071412f8e6222042c78155152204bc6548667191a12140208d6302aa2a443988881025e32a43338c8d0632204408d412f8b1e1ee418c81551522054c55b814f16a6) (ReplayFast.packedGroup 6 0x32ac58040f3845a1224046408f821200f466b80e30a8e15142e98e98807b037408480e315520b4c29587bb02aa05140a881b70b5a03bc52e8113160e08b4244803d15d202342c0857f14a619bc580403d8212038c08d858114a606dc077815102aa29740898b07091208b44bf897d01e6037455482d30a5601140a782ed00be018403180e115e22c0c40085d50a924c3c0bb808f0d3a19ec01e91f085db05540a88a5d091208b447f411b82aa05440718109036e03bc52e8113160e122411685ad01ba2aa4169852b0f760514046411381c604240db80ef0b5a0374554852b0f76051419d81130bbe201455482d30a560382089c0e3021206dc077815102262b8c0aa8a5d090e2bfc325811a8227042407180ef067605540a88a5d0b5a037455482d30a561eec2f4814f028a0dd417684851602198c52983610e921d34089436181de05440aa8a5d028a2aa42d6833b05da1214580866314a6199c57784590f0d0cee0a885810afe294c3318b0085db08a4046c2ed0bbe1fe4046431982aa054452e81450bae121458086670cc62bbc529819b127a1e1a0dbc0dd0212038c55482d30a5605540a7815114da2b342c181b706c212142448b4d16aa04be333812f125506de0a781b71652055453680dd01c604242f48375063212142448b4d16aa16d4237866310e10c66554814f02aa29b40a88acd0b062664169852b0f7617a40a2837d0be20dd4693893d1212177c2a6887d14a60f7c3b3826d16aa046c94f82f18c4a16d2136c6370e9506de0a7899902aa29b408481510bf60e1c0db8d07044a24ac3338b4d090a0d8417886a6836f038c0a78151159a160c0aa8a6d01ba042455482d30a561eec0a281b702ee16ac1368b4b06320cec1b08485091211fc5a68b55169e199c3318bcd1256294c599831d0f0e0d1c5b743618212038c0a7815102ee16ac566858301ba2aa43dd852286770df42f8874907be2d6218cc14f02aa29b40a286330c960c62136c487026506de071814f02a22b342c1899902aa29b406e8109155214ac3dd8145036e09b431982f10633207c5aa42f18bd20dd432185b50bb611ba136c14f133217a41c1838706ea16d423786b103a2074c31683b8836f053c4cc810901c617a41ba854b0b52169c5a78b510b6a11bc692870d0e2217443bb411b8bf60e1c35340dd81c604242fb838302aa053c0a2815102a6046c077858301e229b45578b5701ba09b443b865710f62d2c31981b716aa14a43de874b120e347c46882c50b56345457b426d81ba038c084811b01de053c0788b570bf60e1c1368d070c921a9a136c6bf0236042407180f101de053c5ab8b7714a60c842c1878912724c3c498893f02a2335c685817716b216ac06e815514da17dc1c1826d06c21e8437484b90c6619240db86a116a909b635f811b0212038c07880ef029e2d5c5bb8a530642160c3c4893d1276054466b8d0b02ee1edc06e8145033609b41a18af684db053c4cc8153155e17dc1c18d1f1696193425c870917ed03760718109023603bc0a780f116ae054c557858316520b3c13686bf16ee294c1908789126e320c06e426d8212038c08d80f102a6053c0778b57133217dc1c184a70cae189494f86ff0dfa03520dbc489090e2d543238b4a8237038c08485f7070605540a882f10f0209b432b811b036e2aa452e833b063212242438b070c8e2bfa18cc15502a2297457182290632023219dc15502a2297457182cf029e2b341c185f70cae18cc02f806100c62bc4581833b160e1d2c48385d901b90cee31285e90bf60e1c1ba8647042e11cc28985ee863305540a88a5d15c608a416783830bee195c31987f30b6e320c48386a1160e191c68e8afe836f0e0c2fb80e30f02195c319826d0dd204240aa814f02a2054c07a8a5b154e0c6456182cf04520cec56d8647159e35b4294848706ca20f40db8c47030a053c0a8838706ea017c1038217158d0d960a88155029e296c2438153154e14a42f485fb0b6e21b404683fb00be0f1c229847315a50cee0a7815302a2042407180f5154e055452d874b11fa241c49f833b1a5205dc3ad8d348677176416780e08237042407182f1070617dc3c086570c66046c43b833b008a05540a7814502a22aa452e897d159a2c1c57f80f30b5a1ef411684890e9614a448385b710da234404783fd0afe15f400b8c6886770e0c2fb80e30f02195c3198109008a05540a7814502a2054c07b80f514b625c45538adb159e1ef411684890e9614a4483930f0b6e21b404783fd002e002444383190fea15fc542431981c604240a781510b56169c0bb8d1915ad0bc60a7815116f203d456e426d81c617dc1c18781094d046e07185f70706054408d8b090f0221ea08dc0e3021217dc1c1814f02a203d456e8d5710f5038e08485f7070605540a880e3160a29841368229045a2b9458c811b163621ec3248d370971046e071826d02a20da40a98aab0a560384071826d1aa622040a8815514c208945768109160a08b458c86671622162c1b387fd0f9a046c3c342ed825a04ca136c14f02a2038c56c8153155605545308b05131a0dac1b6805f00c2018c5798b130baa11541b2830f15ea0c6458d852b01c20544071898d06d60db402f814f15b20554530806115e6018c58985d5160a11541878af506322c6c084831115da199458c817704da))) (q (ReplayFast.packedGroup 6 0x2a3a438c2af04b11e0632783a88e631cc443884bb0f0121c64028847a0d613048324843a056130481247bf8e1a1a1a398ced1100a408c3df905b0c221cc241ed1cf0402149a417c559083d207e01784070a020faa402c7fd0c222f0422e8d2d087a4be40fd868715662c8c10b867719020dec07a48018d0e475c38647fd887a2f0469685bd08e6124440a47f9845e085a3f7d0290cb61fbc81747f38b22166420f47f1a076196c82087efa5f207ec3438301190208d410b47ed84ca2c3a3f0c4fd0fbf134425a47cd803602e23c0c605096a181c00d87808f8713f425a4733a4ee33fc03ac3d3089a01d2398d0670e661cc23d1c3f51db91e263f283a68f070c1418c477f83c21dfa32fc1570cbd1e0698e80b88eeb159c5938bbb251d1d9e2c885fc8eb7486442887b28eab0c0c12d474f8a261d3601783ea8e970c243bc473384021a1a398c01907ea067466f83a68dfb00641c882650df91cb617b838c8e270ba414791ca8e23163c61c470d84020672385c1b107ea28b2384c6111782409c2268c748e0349bc97e86ff9996473a37ec16703c2077417485d68df70f3c376c1dd0da72c8c18546d188460dda33dc7990e4519b60fb8bf2832b0bcc2a78194887710ec2fe466b8ae600f2334cbfb251d198e45b8c6c8cbf01dc2d5864f8a86108c20f46438982190a324c30525f1190e25288af115a47848fa83a915160f4a2f7c15b0f85177e1ca88ba82df196c0b745dd872229622ecc15b25d9175e0ab92168bab053460045d1828e2862023c00b008d1556313855484db187413640e3866e038a2d6c15b09c516ae00c890a86430ffc5f84149864205222d4c6ad14cd163e1c98ce68b0710d4396458184222d6a2bccceb173115de5f68dfc8a9b08344e445498f72222a2a3c6250c9d14ae31287548a5300a498b45258c3e008c27492c0839f1aec54e41cd839e0e040e6452383ea329a265c01b118911663128ac488ab0d6c2da4113805a044a06ec35101b90ff629b8cec86db00bc3ef436b8c5e306a1b4c5c918e10d9e31785ee86cb14ec43b436385ce2cc21b0c49d171d0d7e30d8a78867b1aec12e433b8c462ea218dc02d14a10c6635d825a85e3108c20e42ed95fa13bc472426d83ea05f40ed8c6f04b108b60d381a9037a06ec60e41cb892202620dbc3990c5e183a0bbc3f50ffd05a62298207199d051617b8cc882671614215412f8af217842bb411ba50a20ba089c62d057606a2084c6b50566096207ac59507bd03ce194876907bd03c611f864319a9038e18782c10fb50386246841c81bb1db42df846e811f17a41ba82f0811b189494f403d8bd2053c0a883750212023c0bb8d0f029e0544084808f02ee038c01e80f501e2037404685a715ae03844b98d0b0ece183c33581dc81c317a41ba87110b6903763a48d0a811b053c0a88109011e05dc06e80e3007a03c40a980f5154e14ac0aa8a5b0f7617a40a2837501c20d7c19b8acb01e6023456f87871276234423f8ad3182211ba046c0dd0f760424071803d01e203d40a7815302a22a9c29580e106be023c0bb8337159603cc046884506c6055452d89730bd20dd40898ad1023624ac335858e8237010c0f441138cde0772079c14f02a225cc2c0857f15be2b442f4837508de16d4389866881c3053c0a88109011e05dc06e80e3007a03c40a980f5154e0b4c295815514b625cc3dd85f70bd205142fd837501c203cc4958311011a16042bf857d15be2b4456a866315b60c6c3198635159e11bc2da83ab0cd218ac206408d927a053c0a281510bbe1e1c0468ade81e705440aa814f14b6051407985df090a1224568866715b503ce0a781510225038606e810901c600f4078814f02a6054407a8aa705a6055452d87bb028a03cc49580e1022716042bf8adf0cde2b42070c10902a2053c071803d01ea051406e87bb01e2055452d8153154e0b4c079892b011e05dc29589730bd20e0c1c3837501c22b7c04687f5261e19943358adb045a207c136838b0c662b0c187846f0b6a2b243b381690c1e18b40e540f3862208940cd40e181ba0424071803d01e2053c0a9815101ea2a9c169852b02aa296c3dd8145062a1e1c0cd893b045a08944688adb125612143338ad0811f037408480e3007a03c40a7815302a203d455382d30a56055452d87bb028a1d6c2d5833d011e2b7c2c083150f0e24ec49e88d103361214244822515a22b6c333892a811f00f419e80e30b561d6c06e810901e2053c0a9815101ea2a9c169815514b61eec2fb81450bf6023c2bf857d15a22b54331866f15b624ac11683110636066c3198635128a2b3c3d187a107561a04375840d15a60f5456b408f8212038c01e80f101ea02342d580dd029e054c0a88aa705a614ac3dd81450bbe20140a7815302a20384553408d82a205540a78a5b090a1224568866315b500f6071814f02a2042401e8cd7011a03bc68581770b560554536858301ba2aa429587bb028a211c0718109011a03bc0a78151007a335c68581770b560554536858301ba2aa4169852b0f762d34097814f02aa29b40a28b55091204ca046c14f02a2042401e8cd71a1605dc0718acd0b5a055452e86bf01ba2aa4169852b0f76051404780f3160e02341b3822515d2199c3328b011ab6294a046c151028a2aa40aa8a5d029e2b342d680f3160e0d2404684850632) (q (ReplayFast.packedGroup 6 0x29425f9c019187d2aae27782951556260a5f8d0c71c3630947dc4bef841a2a824a2c4ef128a48425f6c7b70f721d825f3c4ef094922861fa88a114312f76277870e95230e4400b8a9096d32da497c8d2d0b2a03ca5b4c1fb16d12b863148ae097a71aa46994bc78c5a338a5ddd2f90d0e07ec1a68c2306152ec635a862507611dfe937877e975713bc63c4ba9a17a00dc8314b99a232196c889474b8e96149a5c8c78b0ce12e3e8eb92190efd2dee87c865b21e51d7e3cd875e96f305640ab908896ef07e417c81dc96eb17142094b7183b6083c5e24b6f83c22b4656881dc96db06ac5cf4b69887a19e25b2c1fb25f234b421e876b0cf129e61c88a7896c34be434382e9040248925adc62723651bfe37f921096b30d742da469b83f610f433a46998d321a6c3cf879d07152d5e32d8cda96ab1e443384b118cb62c425a9c6970d211f5e3eb91fa960b1e2c5828cd696a31e2c3724287850e31325a7c29523f52d36789865b1e192d2e01b9064968f406c32d901696873bf432d8ef6966f1174231855b0bf92a8e2608aa289ef49f427b4b33898201da335c3750be20df4185866a966307e433c455b8872156c20f4b2b97a6058a594c1e104022a7a3bfc1b10efd2c6e2e2846e963311346444b15a39e09140b34ac5958a1c6253cc01714f12c4e25f84bd07152c4690e89171a5d2bbe2898aee96131aa439a86e28cd332e4232866918c51c060ac870095c32b840df818118a605fa583cc7d00912c163b88b0386a216d23f7cc2503e61fba580c951042615da52ec15914b912c63f984b095ff1c6429d89da95f707840eb49078976241a57bc61123292bd60f0891895d3055c0d88ae895e7181430185130e3d2bc61ad8c1495df256c3914ad782a617c41be8151070617dc2758cc08e2706ac0f087128893006456b444188821122576c4bb07512ba63eb83e095cb11a423085fc95af055c56b4ae38ada107a56fc26512e52b263cc86928e9731142b6874a817f196c05f4a599592296256ec0351f192b6e419818c95b305640ab90c695af0e448f84ad5872231a2569c7d514b12b460ed82e91a81193e32783a8959f119465c8c40959b22dc4438aa295971f5467f8aa395460e9a564c7d519fe193c1bb4ac78ef61b82562c71f06ae305227fc4ff07d52b0e16d8656956f186c30e90dc90e721cc3fa4ab18982177a557c6110c3246c2530c39314c12ab600c80171f512a2630e8a88955749bc6614a97889a2a5a554c03320152a9e30d8fc6953f06c4659819c934b08044d28722952300d40044a898c363e92542c83310b23332541c4c1181529e601a87d894e721641254a6d8ace4a3a512c3f524ee1f549448a8b14491c063808c3894b3099452c4a678ada4a3a530d2fb1449297601b91f094b7108c544928894b3209c42c8cae94a70fd4449888714a34a2454581768cff0e4c33f4a198362209c419877f82c61dfc0ce4a0b83520b5c0d249a58f321a524ccc39309c5260e44988b700e925fe4a8860304261d5c2948bef117925ce924885b195d25c61098112927706940d482d703a524ce3088f6e91bf0aec0d3471383ba1c4c0d348ad860a07723f2c3f50fca05da3c0c7d50f012016947841d0a86108c4c1470d8e1a4a32398c1ed03b9016e398805b115a2012224c4490bf923662de8bb2915b00c445648c589da0daa456c60318fa350c97c8323118a0a32402c8051db1222e08e80b490f708ec1208058908f181417e825d06a6077a421c2f706560772400d28f083a16ec2c9857280bb015446f805c80b721ec02d47f1851a0cb405a47ef82a2055402a410f821e03e204dc32d065624cc1bd832d0656026c02a47a3a4320936174824d02cd1c2e20e85bd0ae51c2616a832305190f3600c888a82e70cac19181dc80b71cc40b98709079a12ec02d81fb25f21a1c591866d060a0a341c0821680b7181425a84b70b7607ec97c832301ea016c2ba810106060a3400d82df0169016e59085970cee0f7402d43cd8c0a12ec25a84ed04be1c2c00c83cd2066184482f81b102ca200441043cd8c0a12ec25a84ed096e159c385801902ae097c1c88611178211341e683d31112478490c923302ca06c4840865b20f50f365e0844d0c22055c1c8903907ea0f348f087f124651c2e80e902102b2184481387ef12291c2676b873104be1ff476786110e11063e138838c82e71cc412f818f108624ec3088173089a2f04423417380321c2c260903702e641c2385c019207a41f40b9c1b107ea05940b99288831f1cc40c7905b031e408c308825f0e1340d43858edc831f184412f8d2d0a86063c384903720e21c2c82e47098032097c384903320be06c446c81648e131e8c456418f9a5a150c8129021031e1c224a2d243094924f61a9804892774184260905c926f08440d4493380ba125c02a493186960e3221dc431087524ae3028603125524863b58920925713e463284b492430ca41ef48c585fa2312485d28f19ba2ec2484c02d0546303c0d34907910e0e9a47fc15302a202ca472c23301351f060b287c1104923461ad846e918b0bdc462820d0719231617b81db03da0e3245dd24910b621f2398c87b0e6122b65ee83a691370ba497c488ba43247d44118165074e18ec365464f8c9e31ca43ec87d02c922060b382c70f6521f60d58b6d239121ee00d88778c0e) (ReplayFast.packedGroup 6 0xe32105c2711725075e5c980e313f2022c00e804502ae0c0c17b8c2f174a256c1c6802d063628cc2f285cb148a035c3538a210de20b9c51f871d0d0244120d9c0e30116007410b4131853e2e4a071c08b1726055c0ac836f05fa0d641a9821106b628243a189a316f22914076898b25520ce44f690d2812f022c0ab8159012e258411289cf0262038c108901d010e07ec7d040e3812e258411489c1011608944e781d50262038c00e8b93008a055c0ac8879071a07dc12a8191203a021c7d040e397260b740714131812e258411281f5139d025e00e83dd147e089c11589cf138204c40f980968263022c0ea8b93008a04c40c8821110f20952098c08b03aa00745c981c90e7e038e16b82548117278c0458221043e28fc18889608117278c098801d172601140ab81590116258410589a300c2082442583b310ca038c17b82fd071a0afc0a689f905ae06cc4e0414d857e045e0ad81590531038e4f181590262022c4b0820b134601841048849107205b45c98743029a0074022815b1412045c4c581d70672290c3dc8315033e0afc071838c83af0cc40eb40e382b6278c098820b13460564045896100c2082442488391412045c4c5884d02da2e4c3a1814d06de0c4c4fc8a090672290c3dc831501c6067c4f882c5014225b219cc5a325f2049a189c9e30262022c4b0820b134601845c9815702b20aa45a2901c8417278c098808b12c2077c098801d172601140ad815906060bdc17e838d02860afc14f85cb13f2288414c806510ce2134104413197260d1c19c8345148a28244d1830312b5022e09889e302b2022c1054311803a32e2098c01d03ce04c44f141e7a51a2e4a045c9e3003a2e4c946808b026304c465c8a3e82631a0c3428a451442293460a408b82da23f400e808b17f9045e076831305e9022e23b849d0d3a28fa00ecb9302b208641bd8131003a258411c823d022e022c4d18cc3026a172c947913481172e4c66089e302b20d1410586870115045e00e8961048228fc09889e306e62e4c3418685148a28849468c148117273c0ab88491082022c4c5831d03cd022e4e78157024e168c521831f03cd007609889e306f608645c981590116270411b823f139e330451f801d134601841a28209109e16dc08b8039007e010c4c58a1702f71684093408b835604c44f182191726055c0ac813502f640740f589cf198200744d18db7011505ee09889e3172601844d183b5003904d601682af0341022e1a28135059e17544b6401d8262278c1b98b93019a256c0a18a450b4a172c2e3801d144228cc045898a826b05340ac8061068a0824167884f02da25b440d819f026a0b0c2d989f9018e28ca098c373172608bc0bd8131148a22b423741e5a1a2434c3cd90cc82630dcc0bd822f046608c44e08235147e1ef422d814313460d244b0814d139e08640ab8159059e25b42ea813113e20b241db4131939e08644b08349059e25b42ea83110b720d240a68b9302ae00fc0f2883f1082131c9648131058603b44fc824f1411175618b831d13e20c46050898a859f2e4c0ab815b02b20b3c2ea81b3062e0c4441b89f114122184127829913f1116e6698b9282f72e4c0bd87430b96116a0bdc23312c208c4117820d1726178400d87a504f605ea3d2c15702b23bfa2f0c5e1139e0dec5c9815702b2049c4c5803f1f4209ec613401d8bc20dec00e812688b74a3c56c408b88fe08640ab815900ca0d1c345820b109e21342db88751286022c22d87a5007e13bc4e781eb20492b665c9804517b60ed40ab8159041a432200ec5c714662e4c0e785cd148a172c510928f128e055c0ac8bf1199a1bc44fc82af0192004400f801d123e2b648654bf180722e4c022815702b21ad44ac82b30e46180c3168c2517e2407422990cc999b07b40ac81db041a44e2661c373046608e40a18cc18606075a04cc24101312b662778ad897ff2ffc4a54cb9893a2ff2659c6ad096d2c7629d847480e3015c2488071163932be33a86710666166c1ef4cad8c1232ae20f84b7153a1664654c52d1215329e2c8852d0b7617f264fcc9f2581237646e86e299471cf429f80d701a60d5415e4bfb97f610cc52b928e993f0f145fd84b698434b041e0852d18411f5e0ac80330fad315e1178c5699331304327474b8e96299a646c11d00b9321e1c987d88bb30e542ec47b7872633ea2eac2290ba917463db85d08aab00bc2aa4b6d8c322db25b4c60516d1320e1cd92a499030e6c94a41498f720522600c6131801179e1ce85e6903f189c40f474f8c561d3a409c02d102531d611f82dd039131c61cd91f898d30ba40864c57821a314e1ac8216956b101c55a4c4d8c56338a623c39b002131161cc91f8987f1aac30c81b6987b1e2c3b84c238c324a8a595c1b116551fbe00e87ee92ff00a44bf4c1d95160e92570c61715c12c060188b0098130e6c6044529805218a42944a5989822962566c0310032130413288bb1599193e45b88870c9d306e00c91c911a621640f087d50da219e2607c611181d296600c8a58981f0e6c6164c0b87361cba0bcc46502f12b3e0158ace98031aa46514b5396a625425fbc78b0cf1296e93b8a5a97e713bc5f94b6d8f1607ec33c42ed87ea0bb24a8d1e123ae4a245b6818a81ef03dc254452992a2084c45e852903b60c040e18bde94a30fd450c92770faa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30cc116423d82b604c45c981b3060a0bdc181801d04de08f42ca80f50ae618840fa8c3b036908f65c9815b003a06cc18183050262045c61b81f38b2610642ba411782b604c45c981b3060a0bf417b8303003a0114097823d071a09bc0da82d7022e2e4c0d982fd05ee011411e838d003a0c0c1828131025e056c13781b505b2076c0f98cef016600840ad423d84a22e4c0d9815b03d6007418282f7047909464e4815a847b08c411a822d01ea2c5a116c27d0c4205f20adc15b0f49087635a85130c560acc39140a9972a143415980a90211082e3b2892d11e904be105812e83cb2e4c17e804505ba05145f1415b82622e4c0d982fd060601140ad8143055e084c04b87570c12076c43c887082b72e4c0d982fd05ee01140ad81bb841a0e340b6c29d005a242410e80e282b72e4c0d982fd05ee0114157802d01a204d4171825082632e4c00e85c10b7629a40b681b3003a16f42df85c10b7604c40dd85e317260c1417e804503b6056c0a281e482b704c45c9815b053e06d20b6cb930262056c0da81b3003a16f42df85c103760bf417b804503aa05b4116823b057d05b60d981d5172604c40ad81b5003a16f42df85c103760bf417b804507b60a741c6823902d9056e0d9801d0b7a16fc2e08131037617945c982fd05ee0114127823d03aa21e415683db034618a45598b0b02b50ab65c98045045a08ec0c7423d972609c40d9801d0b7a16fc2e085bb026206ec2f18b93060a0bf417b8045071a076c0a2820d03c908b60ab815913ca43320ddcb9304f62e4c17e82f7008a05640da81f5184e0b5c1c68231047a08fc040894b13ca06ec81d4131826207d409882ad172606cc137822d04b204c40228b9303660c14181801d025e0e6c3028c3124510ab60d98b93026208b417e82f7008a0e340f58c3304f60c4a116cb9305fa0bdc022824f045a0b5c128cbdf186508b630e88a681172e4c17e82f7008a15341c6829d17260bf417b80450a9a0e3413780e317260bf417b8045045a002c045860504a230c40c081d5037a2f8a045c04517260bdc17e825904de022a14dc6b5056218b43914131972600742e085bb14d22e4c0d983050606007409785bb0b8216fc2de804502ae056486682ad05360514013813101b10a6e20e808105362792156cb93036600742de841d0b7617042df85e30bca0c1417e815702b240740f2894b03b6013c3d541e582ae056480e90cd1726085c1c0823504660ab41628a2b03ca1ad408482b30e3a1c8c13f86250cad0b160ab8159219a114c03190c712ca25640f242ad935a267434089a68537076c027836084d7210c18c41b383be06cc0ab815904d63bfa13bc049115909ae5c9819f83be08440cf421f972609bc14e80ec83672e4c10f825506a607740f581b2843f09ec5c9421d853e0b7c06841e582ae05640f2421990860952105c5730b261072104c29f04e209520d9cb93008a30641c6826f053e09520cfc045055e00b4106825d04aa182463e827682db08ec0adc1570b7a16fc4a589e52051022e2a6838c803b022c00e8947004e48a208bc1d5184d022e5c9808b05662e4c0b6830505fa045c0ab815902b643420b6c11701162e4c0ab8159219a067c1a98357055a079c0b6419f822e2e4c0cf825b0366022c02282d5009207720d9c15702b2045c0458b93251a056c15990d0822f2e4c157808b803a2e4c08b808b01c61d5a045cb9303664a34045815702b2082435a81df21a20bf40ad42099726045c12c41b58d7609620adc6e902b2055c86990cd0842056a0d9c117011600745c98213042a09640cfc15702b243345c986b50d720b140b6d0d121a6056e3cd8a44822f082c08b801d172601144218cc8829b0bf40ef41178116007408b82dd172601140ef82fd17c5045e4fc89e3067e017c5c9815702b605644e0821d0586082442583b310ca06d414d809704e22e4c13f86e90c66055c0ac847d219e1c9c520409780520682045cb9304f627e400e805f172601140d980ed05fa022c08b896d029a212c04b89e3199207541718312812f01140ac8209012e08641c6414d93f203b40458865029a27e4076815b13e20b0442f8b9305fa06cc0228157071a07ac10f411793f203b40458b9305fa27c416081b3003a017c02281590296045c664838d13c608640f58209139e0c4c0b68317047e067c3de8a3e822f27e4076808b13e20b0400e805f02ae056c08b886710c6213442e809713c6075410fc26b139d025e1c0815904120874110821f138228fc4b081c7093a1a9a045cb93060a0bf41a18341148a268c2e6846e803b2e4c04b82cf003a09d40d9401d812e2e4c13d82cf01da00740228b9305fa0e3404b808b03aa09bc30e9256862705f4188c60504b10b3e00e808b06a601145c9809703ae0afe14f838c83af0bdc60c41b385ee0952076c2551725038e3048258812f2e4c0d982af0366038c04b808b003a2e4c022815702b627e40eb89a3068203b417b81d5071a273c15f814d10ce218c41d885d059e27c4135c31704d50b3e15f834102ae056416f82e105ba25b452089c10f7606d4167863712c20f7451f40ed8366075c4d18b930e86038c00e80ec858b1ad435c842081db28245c9804502ae097412a86b50d721084522820b071a0cb4197898b13da03b484b41d781c600745c9804503ae0954105827784ee) (q (ReplayFast.packedGroup 6 0x2a1a22ac62f07320a2c12185e9029e05441c38153016e097c8e4885919fe12a42a181070cd64a8c35586130db224ec22a87708daf19fc121815102a61a7401180b511fe12ec12f869f005e356234fc14f02a60344069828f09da235a340c009116d19fe0a781531cd219fc340828f02b11a0633f8657005e053c0a9868101a613b4728869f07223a5461f8e990b6e3a3234fc2430d3b17dc2f884eb02a2054c05a802115ad1a0633f86571d2a18bc01782430bee0e0c0a7815106fa054c01188ff01a602d412f84ed09d2472474884a7051a214c31193370dee3a2420181bf0ca919ae2f4866a8cff090c441466582aa053c5498b5d00c632da32bc031029e054c28980d284f709ec6aa4621829e05440834601a5120024449429f8f16199414f45e181a612ac05a45df8bd2053c0a885f1020e0414184856e838f0c44413401d803a071a2eec01d145d06ce00e81b28bab007455845b9803a2a422dbc01d1621168e00e8a788b430074388459f803a2cca271c01d09c5154600e8a60848f007412344df803a19fa263c01d1331127600e8c8688fb007448a4477803a47c203bc01d00ed116e00e85de817f007405f416f803a05ba1f1c01d0d3d0ede00e87ca86ab00743e34347803a1f3a19fc01d0fa50ce600e8c388663007490e432f803a2812196c01d23bd0c5e00e8600862700749194311803a1f62004c01d00110b3e00e8cf8858b0a3447f42bf8bd217ec1f184728517008414588fe853f17dc1c185fb053d09de0aa814f04ed0ab600e85dc853f189c312840f144509f600e8ad484f732146b4427796be09dc540806714dd09de0aa814f0dad09be26f84e50bf906060178c1e81c706f413780e3062206020cbc609032e0962136c3ef0ca9094e41c886284a3087c0d48359071908f629c80d4845b09ec0da422788a61a5210fc1a7046206a210cc5330a7212d2071c00b01c6069a105c35501ad07c619783de83d7009c06b41e98fc6215c2a8417f8c3a05fa0f3c6030ce10796311817e82f71834372404d809a05ea04cc49d0131071e5178ada807706c400c83f50fca239c94487891112161490c8165062e1edc01d8483044e10ac452884503d106ee16a893083670e543ec41a385aa22b449e928c831f1e2c66b87730b7e16442b8415782c21e6c105414d854209c412c4131857633f2076c6af04b5027e313860e811742c4022d1750a9e45fa00ec1bb011600742a18b93060a1ae43bc8045013e03b412b835703ba317c0ef40ed8116079c04f808b003a150c5c983050d721de4022835b04ed027e0458b93060a1ae4658408b803a2e4c0228157011603b4098814d03ae07940da833d05fa027c0d18b9303ca055c00e808b01da05340eb833d05fa0bdc0da8131008a08340c7409f972607940ab801d011603b40a681d7067a150c0ad81b50db604c4314809f041a07545e2409f811603b40a68b9302ae00740eb81b3026218bc87981eb013e079419e82fd0c5a10840e38bff13c907ae0ab902283cb2e4c157813083af423c87c854f21dd071e0988b93055e2e4c07681310366075c2e38045038e0844106802d01ae079430481a705c60e3417b821883cb2e4c022887104ba0b7c39641c7972603b409881b303ae17940a681c702ae022c879895b13ca00b409a81a9047e18a435341d782862e9415782fd1a0a0ad20e3c09f17d2172c5d28dfc836704c45c982af0eae18240d988bc829b04c45c981c70c12053445e82af036706cc438414d803a150c9478b930262071c317814d19ba11cc2e58a68838f05345c98131038a00742a1928f01da033c59d8a68819f0e6c45e897f019d06ee5c982f71809067e67b8472829b2e4c09881c5029a18240cf8253037600b40d441bb803a150c94785c301da2e4c09881c5029a18240cf82530eae050c17b80450375067e5c9819f0261071617e92aa829b01145c9801d0a86107c0a6928f0b8604c407681d7038e0b8416a82df04ba071460a81b3239a050c66241c782622e4c0e38045071a08345f1813483af21c45c941c785ee05cc12d41c58a662e4c00e8543251e170c09880ed04b2097417e81b3028605620d9c21303ca025a0d1c1a310f2076a0acc02d01a1053635d814c826303b4045801d0a862e4c022815702b22de4869854f219204c4865414d82b62c8465440ed803a150c5c980450e8603b40d9814d06aa07140248cd2838b0ed45c941b3972609c4076cb93060600742a1810b0e86011412a8355076a07741178331057d022e5c9804517b603b45c9826f03ea022c16b8c26811707d4076808b038a2e4c137801d0a8605640da83130366071c94781db179a2c5a045c08b043d07165c980ed04de0de40e283df03ea18740f881bd02f907165c980ed0d5e09bc0fa826d038e08b2076cb93008a03b40eb929305ee0bf41c681eb0a9a07c41ef86af04fa08b40e2826c83e300742a18b9302b2167c2cd841f02b606ca0ebcb93008a2f6a0a6cb93003a150c3a18303008a09541da81dd06b20122076cb93008a075c0f581f1071a0bf40a6835304f603b20a6c14d1725075e5c981d71726011458b81db046a0e3417e81dc836744cc89d854f213d056e35d84b682631aec65541178fe632a200ecb93003a06cc18183050262056c08b81f3186e056c5c981b305fa0bdc022823d071a07ac182801d01ea) (ReplayFast.packedGroup 6 0x21e60ef8325061521d640d8cdd0a1600bc232846309661fcc0cf46c18d820cc215fc453040e0afa438d14304ca444a432c8651e29219e09b80d090cb3c8c1328efe90c73c3479982651eed171e2e3851490c30a2c94448298032059c41483a68417082c0a1400580461364002485fa6261d5418183b504e221760ee83530091215e2de891e909f18bc1b58ce50b7a17f2426c027026e034a425c02f13fd1556313802f0e8a1d442858555103e16f44218ce50aae17f2424c2bb0a2621223acc65b0eb12126315836b06ce00c40d483851092276c32685df15e21c72424c5e30a76177c468871c908b0a549134409891610241e04843896a236454e416b873a05aa420c52d0a29001600284b4801b00343074005800a327a41fc005160d20ee0028c2084df00141374117800a045a41cc0051215206e0028cac834700140d14813800a329a0ddc0050375203e0028bfa833f00140cf4251800a09423f2c00515690a1e00282868883001422047e3800a2b823ecc005166d1f4e0028ae48eeb00143ba443b800a10ea26ec00509b9051600281448f9f001461a4523800a148a3e5c00519911f1e0028b2e8f5700145f147a5800a30ca3c4c00517bd0c8600283208ef300146204577800a15da3b8c005118d1d9e0028a8c809300140244555800a15523abc00514ad1cfe0028abc8e5b00149704721800a21e22fec0050bf90e36002838c8e2f001430192d90b7a339425a892b0ecd1c5632d83128e2310b420e46f7886a186c0058a7f25720f020fec005086a186c1de840308020ffc2c18ce90bfa16543388679047630a20f2c1fd047e079236dc13d17191b661c883a90daf47d4197469d872e187c5e94375872e0dd2340ca0f077d19961cb9238855b0fd4156462181e619ca30bc6bb09b609fc37245fb8c322fda2fbc611176117c66399289097629222f4c27f0f05178600a82468bbf1ac438f438787320e0e313815286eb186c307417f83ea05fa1b6c435164d055613287c082a71ae494f414f873a1b5203dc6b9060a097201ec3050679001600289f70bd2053c2f88153007a0acc05486b50302035412e8d651ab213b46a383050ae635ec2a79269089a055201ec36d000a27dc03d8305007a0e0c1ba85e90be20e6c1ce857086eb0014409928d070e0dd40088027042d0e0e1c1836d00f6001418292a9051e2e9c12f8013115a4a340f081750402331c6a4436d872a0e4c6ac836d1ac901ee0a7815300f6177c069407b80f6177e01780271aea35ec1c18d591a8635b436b8207017d05569478d5e80f713b46ba8d6d029e054c068828f00f620c448b8d2f1af501ee0a7815301a20a3c1c1815523f6473c100807b1a850e0e00288131a990df601b81b2800b00146a842c5a39e49041e8429fa3ae0eda047c395011d0a2e8f0831282a300640b2408f8d0212a2002c28b06da35646af828b000a32f41ba837d0486023c2b3856906160e1c0a8802d193505461458005011e053c0a881530bc10016145808f029e054c00580d1173612ac1478013000a0e4c0a880b704be09de18888e2811f1a74145839d04860df41c38375007a188418586b714ca143430b82770bee177c162808f0ee2085c0ed85d311fe1c8414f42c587060df43078a1d058917de14586b7073a09ee314929e84ef0df401e824306ea1884145830b14ca143430b836d0bd217ec13b8473251d09de145836d0d3a09ec2fd85f7081a0df401e824306ea18841858a650a1a185c1ce85e908da1b64016827702aa05442fd85f103aa004464b803914be112c3328d428db30a2c1ba837d048600f4310830b0d6e2994286861706da17a42fd846d0d3a09ec25b84bb09da05441c385df07a2222444991f524de09dc10081d500ba1b641d380171a7d1b6672e89291c2d185e121838302aa053c1ba8153004e252454d427784f617ec2fb840d04ed0b1630b82c48d3b1a74145469f916a214a34ec15102a613645ec467f89b22e5232bc4350f2d177e14582430706053c1ba815300162e6c068850d05791156314890485170a2c6b242bf80d24a440c541c7838e0592145c2bf004e00b4145800b04860e1c1ba821707060df40ed88ff03ea0a3215fc28b04860afc011869c857f2f5c25d88ff04be1a7a145c455078e090c2fb85e9029e054c32b828b029e05440828309029e054414585df020e009c65f84550bd217c42b78619001e04542fb83c70bf61054354860f057e19fc20e843504f5177e14586a9029e054c06880d30e2e18641d885de8daf1b646a1467f870e0dd436b466b806a06ca145c243051619fc36d83970cd6189440746db88aa17ec1e3828b0bee105429246d988a635b233fc24308aa0f1c2fb85e9029e054c32b428b848611541e385f70bd2053c0a9828b0caf195c662428b88aa0f1c2fb85e90bf60e1c1ba828b081a19fc016802704f611cc36bc21704ef09dc6a1467f8c32053c0a982430cd6034406987171906053c0a982430cd6034406987150d5617a42f8857118790a2e121814f02a619fc06882bb0e6a18943098455078e17dc1c185fb070e103c32a828b039119fe31286130cd6003c95146578bee17a41c1814f06ea054c28a88db0579115636b867f0486053c0a881531ab20e64017888301a2034c3178657051e13b422a84bb094a22dc42d92cb05d2041433586ab0d9e))) (q (ReplayFast.packedGroup 6 0xbd61198b23042d094e19b830f048a0d6c12982f486b7091414c435786b20d4c068434f8a5a251a195c4e1007d0b463c586de849f0b443c34189872a06cc0c4423b89ee1f7211ac35b069a1dca081c5c1069e040c0a1422b83de0e32112c22b0d4107063bb85bf0ee5052e2458a2b0e5a2a6a0a4c563251d02c60a585af117100fe56a803f0d5618643c586dd05c202c207ec23b0d4d02c619581ef071a0c043b981df06b6012201fc6ab0c321e2c36e85fb0ce612540a4839b073a070412785cd06ba00fc3bb878d0bfa1cdc3d7403f838217ec0a4839b073a093c1ae85cd0c321e2c33983690d561b7424a83990e06003c1cb8ad505c21afc3a483230eda0e343528235048210345ac807f0e6e050c2fe80eb01fa15ec01f8225131a261c4bc898f13021284290831f016108962a48a2913a2258c23f8224807f273451d895f007e2622127c78b0d561dcc54d85930b82040c2b841c18d5618643c586dd0bf619cc24a814907320e74381800f0c162b5424a878b0d5603640e08773049e06ea0e0c2e106ae1c1432381c10b691c0e298878515361c0c55f47858b2616ec2fe440d8a7610320a4c6190f1619cc35586dd0f0a190494f403f807e05223c2c5fb0c321e2c339864d892a2aca2efc5930b7a4ab20e0c6190f161aac2f281c10b7e1dcc0dd81ef0ce6093e3528ab283830b8430c85e31536335c1ab87a7049e06ec5dc82bd0d4a070432945619e063d040d88f168ab316f42ac855788ba17f2145c4530cb60a2c1e945098c5614241f243fd946a2a4219ec5610bf90ab600b82ac83470acc53a850d01ba06d435d81cf17aa0cf4391862507f900f601e81a30f050c9e18183b50f0a077215bc02f19c90a962ab84d5096509e63a785130c4e00bc15d811311be036432683590bbd040615b82a5071903b61398279071902de13f80ed0bea136c2e980b70f9a04042cb832682af196c0ab448d8c3610d453f8583091912c631586b30a12301c5628b170aa612c258bc46308ba17f429b8a0e96231f5467f8aa2924b1acc54e448d8e8e2494246826e96172b3c37b871119d2160c53f81fd0b22067a52dc39107ea154452d83168fdf18743f74255860609520d2c0310c5e06923f1c02d0fc51c7608e80548bbf2564289862b0bbe305438e488d911a05821f4c40307d12c1e1c98476874316141d047fba4fa1fea22bc3c908f6115a1d0c481074210a2572c3930722436a570cf2103623dba56dc443087e17f256cc46100560ffc1f34ad7885a17f256ac6ab0c322d4255ec53707fa2ee412c433d867a037438e4ab5801616f42e0808295630e541974aa98f261b7463d86e095371aac61e480f8046203a549c55d12792a461c983168e23117438844ab8956045a546c71f0e360d4458d4a87843e06a463e88d8950318540024a7b823a2d9a080c4ab020202da3fbc50509a617f2112c2250fed29e6356861f000926b62a1807690770fd44d688ec8813117c20e43e98c2a0fac1f484090c2a20ea4a0c615128129be35d800494d71adc0024a69897612ca533d2c114c7181425a4a61928610724f1c60313c5297e2cc85fc93ff12444ff4a5784fe0422524c27f191529161cd83991e95026e04d828c82ff00b400c817f0026311c78348618b7615d20c1c3f510c105fe0fa80130a4605fc0c18010911b22341e940e3853a038a510c6b9144104a60948a949487002c520c62b0a1228fe54e8a33896a4b6467285bd0b2231942fe4a2f8cb60c5a0ddc323037528ae2de848b0bf9129e29d84a69077170c41d409f8732027a511c51108c60f9a510c305142f096c42e825c8e7b1aac39e84e114c51a6e343869b179a2f024a0c91d1282100c2e189e2941f1acc25b84b50aa613ec2fe4a098016203e26c92870c0a107c40792c0940b172c59c480f8756203c25949ff80e6239242ec2d510ba077a4fcc2d5057a0dbc14649f785560bf412a43858c5e0e120c1c607030527c60fa817f030707740ed8183185608c446c49ed8a2217f24f2c9191652149a4f1c02307824b04245826e8fe302e416a87f0939f00bc3a680d31393039c20b49c19dde0fd477a47f18fe202e24d6c4ed16820e9a065c0cb0219269e5d0856b061202b408549a3805e0fa24cec1b102a1266693b87d5183a4a224c5d1bf04ca43ea4a1c00b1285252e302856912962a7238bc50b0e2d25b626c8ba092cb1434285919a92c3136c5d0495b976a02d24a5c6050ad2045c25b49478a6602d24a1c11d00e11c5e3028a9d005e1c5a3d8c7cd189511b62de800b0f620efc1e2848d0c0a11b425a85530ead24f60e7811702b502a653580cd015124c612a872103b9244e1578dfc8f0b096c6588048860f1ae418381a30ea9126e119849a8b6316c43c247f78fee00fc48949298be614c41b384728843081c3cd89d314060d6c210491f8b7a11c248ac4d30e8e181453d490b877a181425b432986520e323d6c301071917d635685f48c9708fc3258c288c8f191c3d64905881e11a448f48ff804e161a47ec5c301b1239e288891e91c716643d0c4930bf90b9e29f82e7094d1e1637887a0816302c43c248db8c321b9246cc323069a0e3232bca7f0c3633a439f86569143006445048d794ce15b41848c10918f107439f841e916b002c266853d0432181496048a7806a2aa2441c0171d6901e609f813700f2) (q (ReplayFast.packedGroup 6 0x10fc4f643ff8c360ffc3a348538082259a1ffc4ab0c36008c1e083ff10a60e5413785051eb121761ca8f5890a707f4388881319d1211e2dd85c3083512ae1c983950956464c40ec391091a45aa255c81d09560e4c1c88f3a906b281c4ab804112f912ae296843509561d4c20d85c3105b24542fe44ab886a186c25580e181c20ef240ec391072645a430d852d0a0e136456d87468a5b14bc296881d0046227240ec501103920ae2be81e8903b0e441ca839309fa45aa262c89f10de1312323cc630b261fa2216c02f08ca191c216881d07cd209601285cc903b14042fe48198c4629aa408c7510a16182497147c18d66001218ac62f096a0c5454e46c38c4e339436183ea8f5f15a440d47a182461b4a3c3c25d064609623a9c55d0f5d1b5e21c842f0bf90e961c886d707491c7e75d80151e051c5600c8f088e13268c97185110f411b0e20385fc8c0f1ef43dc87bb1a6108f6296823c8b3b1c2442e459b872a45d2295c605181913ae3f985350bf901261078215009223640ee4417806e3e121fbc1b102a10f3610682f707190ee63bd8b24862b00c4295418b8c0e180c30283b91d6a060601d818b0c6618641e6831503023ae21e6c3151d72062c1e681b1108e3ada1e6c6191d8e0f3438a86c30c3618640c586330076057430184c1108e00bc0e68ec90e4e1c7c62d8501179613ac2bd85ed0b3216742cd8417177a2b9c5f08bb710320fdc6b188108e3f0fac4ed8b1d18ca2f2a38ac6c31d8105461c8832f0672486493781510d9b063412f828f03691b162688bd483030acc0c046c38e2e00ea31fc4c117e500ee01d8315108e3ae2099c315154d00ee75b818b00760c540998fc90c7e05c234fc2f715420e3231fc61b1fa20e440d886051056475c90c815104be096c7f283050e2a3faa099c03b03160f340b8882b103a486441987d524de06c430c83f502a216fc31e863f0f7a1b146d281328b5f0804550403b8076062e3088ec280770a3c01d8fb90c0a0c547da825d060a3f1430d8fb700320fd41c98fbb13320c5c32d8fbe80770a3c18a860503620f3400c85af0316208443f816502c605dc12f803b08460964226841d1f9516be1c886051f92097412c830504be3fac0a89219065e196c7f2418ba3ae062c41691e10c0a180c1fa88ed251218fc31e84ed0e4a2e8c342871f200d0c5630d83150b5e006475d45af862a181c3018605077216c454445199132077a18ac315079b186c75d4133910e224c1fa928907a205dc2df85af08f204cc2c2851910e50d8e5b78b2a862b26341b1861112f2099434f831511ee21441e684c10d863b0218ac28f0d3e18444bc8363062a06c40d58eb7070a3af218ac69f062a1b0e38b8ebc862b214c308897906c61a7c3e083f704ca059441292090f6620d441387d507220ddc36586cd062a1b0c3a9858b0f0e358c49c485389823b023e0c6110c3209943e08165104e1f543e28a2d0976214c1c88ec10e2e25fc7c58311006e3f844a58f9a90a70a3c4298fe31f7a0a540c08ffe90a71c5c5ca8fb9052a3fa234fc36304ca18444bc83f5139a1f142df84bb0d3e214c14789f104ca18140d88fbd096a13b44768889111e4864904888090a7099430288f70f82214c0d891e114463ef234fc3630c2225e41fa89cd0b7e12ec3e2860513a21a7c27684b51d811a7e34f88f693a30d8c308897907ea27342df84bb0f8a099414789d113e3059441091e1105a18fc392872713e21814301871f096a3ffa511c4b513e313b447649d18c0606ac67e49cd95a60d8e30386030c0a0ee475a418183020d8c579498f89da17d24c6c6191d8d26262778a9119fe31e24c3caeb18864b624c0c4ef130525e64c0897912c6186c7eb885b1fde29647fc8775200a186c7eb83912002196c19c498192f2258c132824b1fde186c7eb897912c629647fc894b0eea3e74179900492f3181c30286030c220ee47d544c389860fcc1d346c98f721eec36448b1a43222c24b1c6190c223dc24afc01b1919211e01682af0f4d0c9e3028847064d1e9e30286030f4e09620c9c19307ca00ac3138a0103a114ce299878486530d341944947804e020a027c04f1571250e16f804885af0b5c16e81b492531864372867909761b42490c9430b0d241617e814d0719238e66e841f087217f246fc2951509237623385fc8dff0a5437f407380e60162469c40109f20faa45cc0151d7113fe20084fe91070b8c63f484f84ca0a5446980030bdd1f3614a87cc901f00547c4477fa4921dfa3e6cc4f11ed11be526846e8f5f154c2fe465996d60a540d586f50e4a19623d3ca8704b9177e2de84f70bbe164c20c88968e8313dc1d5874100561e9a2e7c2bb19a114ae2c88c650b9d103e39a86130c4a14ac32a8499081d1e9e2f289048c030e4c300418f831e00fa3c6c4e111b90a2e1c9828a8ebf14ec49446db8bca1b6a396c23725fd1c7630c8aa888af16bc22b47058cb61d7a2e7c031109d0a1e010828686930d242e747038ad2203a350c01b0e39191e0178a228b9b18744f845b18032220a1a1c3430b61148e2918c468b8b186c64e41e5804a07922dfc019074d07ce2de81f28b43184c58445958d66290a2a4c593145513de29a88e288ff1654490440d8b9a2d621f4c3930b410da63558b04850f1534143435d8e3e171438d435b98c20692187c62707d1) (ReplayFast.packedGroup 6 0x3041c99169072a45d4017874501a60f9c31389c8832703040268391072a45d41c99169005e1d1440883e70c12170427b84b481330e4402680c1072645a4249802f07cd019e0608067072201341c9819322d200ac04c848b071e028c2c3844a83330134037419380ce030404c804d09b2122c25984b50b7a1524304846b0056234a04cc04d072a02641c991930722166c03380c100560fac23489e2813301341ca80670726464c1c8859b0802110c3e9406780ce01341ca83910b360e4c8c9802b01320e3c4484099809a0e541c9919301820f9a037c3931e95019e04c806701820134051838f00de125c05884d9112d02c601381988147164c2cc84b280df009c2fe84cd112e314409b806f00f90266013838f028201f4037894680cf03041c8804d072645a4015804f25b2019630484b500c714d43a0404d8182028c4298335039e2f5402680b1079e125c2688752809f00ac1f3404d90a6030419a81cf0aba2f5427b86bb016210d405183910726013482583e50a12189c55e81df0a5a076c82886670a21013603183350182028c4298b39019a073c2ae8bd509ee1aec1ca839300ca287c4cf8a0d0b66051c1a280610a36257424b804f0ea6272c10c8537043625ac51387bb05a613cc461819b061a0c74026898480cb018c19a80c10146214c59c80cd039e15745ea84f700ca019c24b89a113361d4c29b89ab032626a45e08098832711ec28d839107261a1431a845703260fe2031c3350182028c4298b39019a073c2ae8bd509ee02c4536843507220e541c989dd13c2265c4eb85b30a3611ec24a806312aa125c3a9853713d213cc46086e707f218d41ee89e6892b0e441c9904b20b21424829841320ae12263cd89ee866b02c405180c110a629b459c843507220e4c19a848903be0c940ed830b009e29341a5849513ba27844f7899713a62554378806320ae256482544958182028c21a80b1066a12241c88853167229b40ef832506160d2c0ed804f072612544ae899f00c2495482544958146214c5368b39086a02c419a84890722077c192830b149a076c02780650cce1254829406580ce01944a644958d161a145274489866a02c405181df02064a3a1e7c02700fd0cd605880a3128e02c4051885314da2ce409f887880df125c5c4806f00960042165c6bb142d03be24b88e4816310d41c880b107263cea058c0a30182214c21a8391016217cc249849507ca0f9c2848627005603bc50084b90a223d02058c8530182028c05881790056182431383e7253612d2058c8530182028c947875301620f9430487de8163028c060836b0722214c947855d16722e943a98517040210d427b87e50a7614f424d8bd51566147c16582e903ba07d4117866f079e15840e682170c0e253c4e18975137a26fc4dd899312d20cd4244858900c602c228fc3911e510b2e1c88cbb245e3c5a0c9c86b115103be1188192814721a42c180a281bf136425940a390d2172c2e485a50f4a10640608391072645bc1c88393072a45ac49291710146301c3cd917281470e441c9839522d612cc5238a3d135e028c4c8810701de42ba051c395072602bc05189f312de0b2c28f80df0ff613ca434c7a5083203041c88395072610d48b588690dad21b631586b3162e2b12434c4d10965204e3cd8813147a1bbc5014853872a0e4421a8f3e8f4b10d43d24847872a3d9a409ca5514721bc44fe47f794aa27a43418a4a8f4b106443a8cf28f13464482c8201040e15dc893472b8c061ca630480048d7b13e428283a10cd2141427c83a108ba0f543fb8753121519a63888753083518e600f8c468af7280c12289f28aaf1aec50b852d85ae0bdc17e87890f49111626984448a2314445258a130c722712288c511136a18d44e145118c7618dc50842e185c22432216cc630cd210b2287c0310cc91316103911e821f043c05d44ab803631121ffc62714390e862198ad6818314b44398357018214b42558873068310742ac841e818314b425588730682030214cc7d9083903060608633095621cc1ff852d07220e541ab82990742144c8c343a1872a0ffc1c891852312460c060852d0dd221ba1abc439085e1e1441c42998c32211c20e841f0fb211742b98ab316a90306255887307fe14b41c8838f072a030435f88d9230646248c08627189a2dd48c3879b005e14443bc86d711c611741ea8a1b0532204c50a8a310a4213141d040c1895621cc29680c10683141436b80db883a107c22e875281830d0406080db095621cc3748b7507fe14b41c88395230646248c0879b0c22189c0178511159e1b5c04f88530d7a244c18d82af06ae331410f838d16ee2e921a0c4ab0a2621cc255852d06821b5c1ff8391072a461c8c68899111d0d061ff84ab07220e542878505230d0a664398847095614b42bd8557083a21ca060c4ab10e60ffc2968391072a1ba45ba88d9230646248c091850f361844313802f0a2225bc44f86d7013e031c06087290e56286c35e8a03135e090c1a08853030a0a64434886d127228541ea841c92730e441c9848107f1214e50d839507222b3c8279183223e081c4f78779083e2da422e8abb18263f54429899091b3142c255489f92de0b9c52a4899895e107a447c6270c220e3c307487387fe12ac1c8850b0b3521be5ba879b0c661c9c23a8a5487ff12ac29683ff0886)))) (q (q (ReplayFast.packedGroup 6 0x19dc4478bcc837f01340208689174a08bc22e824101b606fc2758367042e312411e4241809a107402682410aba010422e87530d12318c1a2834887470dec10b434989f21d3430484b4868b13e41ec820b8a7a034e10580d284431acc507855d096d072e375848109e906662478a7e8083013420e841f0aa608841a4804d083e154c344841d00860e441c98003033211fc61b8ae5068a19dc33881e103f207bc0fd81d50c223f4409389d912f645b40208a9f12aa446c4bf81ca868b013420f8349033211fc20e83450cf2076c1b0c61117990d1602681990d120e441c9841f0aa6010c0fc81fb03aa3f4409389d912f601041b08954833301343448391072642bc0cc9173083e154c20e81df03ba4be41658c1303f23f440938344869303042fa4345906a0bcc8a443338c3e135c2d4875707790886011822085af0bcc1254221813213643ab83be8223186c2e28ce9022219d20cdc61b195d010e0cd804280c3117c46e404380c20e541c99193091a010a030c04304020134030822103fa1c44186841f03be118c26e847e8443066c42e40618086186c030804d0ce1066e0268043018202620aac6750ce2044619980f481bf118c06f40f98a16026206fc02308ba0f5406ec26f077d026601184d914c60f12033c0df013101860218023008601343cb804300c2100c2d78c2880c30134021875d00c20134021875d0932160c27540618726019c021c155040201341c8838f000e0e541c985ff083a107c0ef81db0a860ba406e80610dd204447238e4922d6066434486b322e642bc0cd84090ea6145c27d822105ae010c51e8a1b0eca26bc527892f0b66120c40584f101f249f42c687dc85af198460b860e8087010c0888391072605541ca916b033245cc3ce8683009a107420f806103360884204875309f6145c02f86e9146e26a427888c309920d22110c1a300f1066e08883910726018402182012096081c089911a822301840268155083a010c1008391072a15dc63184b1044101860aa8043040201341c88395022215dc631819b00c21e6c3c48b27044313148274061809a055463180608337415c103912480c305541008aa1009a107434381cb03be107c08180dd064a0e441ca8a1b135e259c030904f1f121a240208cef132104460aa820103b60784021804d083e077c06e82e90a8610742268391000e0e541c980030bfe391c724916b22e206643449173215e1e6c50d8765124e24bc49188f11016486434680fb01f2088424183450b1a07d4343842915ca3f44452816302ce0444164819a837f13e406d415581820e441ca9175072645a40218201071e05540d2911d040e413401583dd0722010c100839322d205540d2911d040e413401581bf081a020c23483d6837f0e448be804304020e4c8b48155034a4474103904d00560e548ba838f037e0b5c8a581cf17aa00f4008859122fe2ad42ba879b0d86330418189c722ee0e8c0d890dc85af06fc1c8839322d20e548ba8555072245f4100839322d205540d2911d052a000c8bb81db03c22cac1d541bf872245f41c99169072a45d41008155034a44742ff86bb0d5a076c8a5917b03c20eb20aac391072a45d4021820102aa4474103904d05ae1acc35d917d037e452a16bc391072645a4015911d072a45d41c783df22fa06fc8a581cf17aa0b5c01e80110b222ad4361857519821cb43aa43df80560f762ca8010837f06ac5b58295037d0f5e58181de837f1464418415587220e548ba839322d20d9c19a914b062a010c3258391072645a41008dfd051e00c43178a0b03560e548ba80030d661adc356917d130e45ec25387f70e4e45dc0df815521b90cd635d831480870e44021833522f10eb642783ab83ea437219dc7170bcd0cd60218201009a0e441ca839322de460c12085670ad2318c186845d0ea613e40ef832502060cd4362914e866b0e441ca9183072645bc121831d86160d2c933430d809a1072021c48d0085079600f865683330134593406f8aa62452033c39509b2464a021c06f072a06648d4804d061a100419d80670332079402180c106ce0734288853703f90c360cc839523520664060806700860c34585804d072a0f5c20e91a8861b01340f2839506760d9c0e68511061a0ef41e0800b07d60f9c31591a908ea118c22e84dc861b180c3a64241809a107a0f2c3952375066638b84d9009a1d1a06fc4cd08020ef41df800b1255026638886690ea6118c416404380ce013442380430d7a16a438880fd0d4e186c0fe867906f6301c26983de8087080404c8067009a030456c80fd0d4e08fc12081e5034a43cc57089b11372253c0218ff1003e21ea04cc847018200bc39592d919ca247c06f40678182189c201874c809b01341ca8f590332019c04c80c1061a028e05184930756100419e84b280cf026402683930bfe019c85b80c1063a0eb41d58bd522a2037c53587c10a86164c2ba919d2336170417983352596215494187650f36465a19ac393051e0a5406c802d22510c76060830d81320b4e01184d914cd064e06f84d90b2616f4968406781320134033819284370a5421041938a1600bc0c9874507ce18241d584b48327142c24581930756177c2594193805e0fac304891f0ea102661c8804d0132122c1ca91750182028c225839322d200bc1c785868133064c04c8391009a) (q (ReplayFast.packedGroup 6 0x17d43c88860843f087c17042c7858e091a22fca211dd5116608982bb005a256407885cb17590b4e1f784ed05a5115e277808e88972e0c54844458a621b72158c6b5056209743c38bef120904061328420801f1ac494f800f17ea2fbc22c838d020224da214c31110b1108619883392412492443e4413805a084c15a83250ecd1026147838488070a3c11843f9804e19921f5c31114e5030e13284c101850f968fa832e87c70e7464a43df862220ca0c1c313171e0cba001c0030305071e00181c687bb000c51743d980061b021ebc0030eb109de001827687ab000c2f0401d800600721e2c0030bb90f0e0018700877f000c3eb43bd800616da1dbc00315d10eb60018a5c8757000c27142478006091a1cac0030b5902fe00180be8727000c1e1416f800605ba1c8c00307c50e3e00183b686ab000c1aa434780060d1a19fc003067d0ce600183388663000c198432f80060cba196c00306590c5e00183168627000c189431180060c42004c00300110e2e00188aa870b000c97e4381800648da1b4c00308ed0d964788b52832703e41cb850b03261d121b0c3610d76008c26c928717aa13f428385750bda2c8420a83be86c31aec07c84d9250e2c845ea85050ae903ce223844503f64be4079867886930e5c0118c6a814b02940b243458d5e1f22191c0030bad06ee28581ba83b307848eb8a7d03b10c762608ef8861f127c355803f031e12ec1748944861b06c411842ef89d200fa173c4bb007d0b860e988830593034461780d6826318b4098429f873231320d2c003034a0e14100828f017e16dc22688c4853b00bc187429b8092077a120c14505fa1a7a11ec399245108c600188cc843b000c2f7421b80461fc20e8c62314dd02e617382e10171072e30986ad153106fe001829f23f506ee356802f14661f9a0dbc6bb0337142c0178a3e8323184c04f416b87360452074c62502d6184464186b10f161cd42a3818f1802195435281bb06460b7438d87a90719037e2458a5e81bb142c25940c18a621cdc651409980062c7a026c6b3096e045c4924041953617241b440038722000c79e80c10082013404c40438e322b0c391404190ba000e020800307260e5440e4007891e1072001c04d18c6013420e804d00061c44231800700160f6406e40078006001c3178b0a800f000c06f891d000e118c0268711039a09bc45f40078006037c48e8463009a1c440748007179a07f426e819a800f06441c280070006037c48e83950082010c0db40df809a037c001419181d20e540208f6d0396000c0748041037e086c06081910c5e00c44c3836706d627d42008bcd17720e540e88f65138e293c31b8a54843706fc3178031039603a44c383950082010c0e889ee837f000c02687710396000c0748041009a06fc1a9841d083e085c2318381045e0af466985730fe607f20dfc04100860e540df8627039a06de0db89b283a33d9c3cd8f6a839718ac0dfcb0b000506de78e81759eca06c47844007800601343b8400381d20e541c88041009a460c7278e53209e462420e841f089a118c2a1846f0006447c317857702ea0a3c0c881b7229a001c0989186800f010c02680070f3605840ab8a1b138e23e447d88f505de0bac322885b122e24b4034806b23921be437a87050452121416485b30a3a162c1c541b7841a084414e83cd180a0e320bac39100820e54001911f0c5e03a48c4804d083a118c237802f2306069c06083eb02ea45343d3829b036e461c3578365102505d61c88041072a000c88f80e92312013420e846308de00bc20f8543089a460c060804307220e3c1ca884901ae461c3cd8157265215ea001c04107220e540749189009a1074017841f0a8611348c18043000645340ba82e90206055c9179187051e03c20bac39100820e54001914d030a03a4827918303be07741178217189205d41c883952312086c8c3417583be06140ee822f042e31241ac802f01e3144c06c4003830a01041c8839501d24624026841d08c611bc017841f0a8611348c18043188e08748c380f102c2055c47782e924320774117821713ee07841c88395000605d412f816721bd03c61c883952312460c021918708261222074c04d083a00bc07881fd08ba118c060804d105e1b0c559834101e22b8c0748577042208341b38ba50a7a0354151819f97ea0e32074c39100820e54510914d19e2145c026841f0e92010c88f80e913b2277c0ef89e70b0a0ba43b68103090648bc4f78997052a1742074c04d15c62e940cf853d0a7e03a4288823103a1067e06080d5051e31243fc8ad081e3013457180c10082107420f87f308ba118c2ac84eb0a6e03c45d2802f0d862acc0cf8cf10a2231bc11e419f88c6117413740f180820304026841d0fe61174231804309d6275c20f85590a6e27a40178391072a1b0c0cf80f104de4602078c0430c6a18ec4f380f11365051e33c83610ced0106026804118c62c9c026841f028e072c1208041009a157420e80db037e133c23f81dc839709040268041083e036c0ef84cf08fd051e02680410d12010c1a2814714e2275420f832502060c720a3c043068a01041ca804d0d1209044f5830d08ba118c28589e113b2162c3dc81cf019a154c3a9899710da13ac28b8537028e16cc20989d713d2072c4f74345809a107402084630482013420f81bf095a) (ReplayFast.packedGroup 6 0xec6238f110d6218ac1d884ff07760d02078c5050a0e00ec28e90db1f4a1c7c01d901f21c203ac1df828f052a438c01786b10c5603c228ec5b10a39147e01a80371f05147601d851f1f0600dc28e451f807603ac453851d807600243278c99097600fc787427d87ea09f41564519952201d667f927709de01d228bd0e109464412288c627159d142664c89628a0f00ec5108f0087ab0e841a042f18b72326213eca8b0f6d095e7b481151ed504ce35184728077141401d4043883e158c23985f30922010c02c8a4d0eda07b464d410f89761284087408d8c0222dc1f786808077095c01d87751d8100ee2468133011a095c1cd83ed04fa03dc764803b1d86103475d403b878e0e6c01d427d94423ae207bc4d3130213bc14a88df10b64b2c67f80f684af12341ea808d0eea00d400a84851eca00d400a82570a0e134c16387750736184461691c1230e00fc25d87f309c209f403082f08a0f1dd47974257802a1ae418288ad251a078410083111066095a1eac133091a0f5227dc61b086a33a453f8543089a17c21eac035002a00240d98833090a0f542838f31058e13ec7a04507806a00540d98833001226041ea8507058e0e6c3088c2d1e8e193c25d803f1ef9141e00a839b1e52326479b81151e690f5635c8305115a4a340f0820104af473c147825704be0f5227ecce914fe150c2268d90811b123404644c58026195a070c61b086a33a453f85830a8611cc63984bb01c10b1e188885904ca0b1c3d9408d944213141cd808d20863e2400a8035090a134c82886d520ad0236262808d09fa3f5c38f848e89fb00541e28a191e8102362628a21011a3f1c099871f078e0e6c2648fdd007700ec616408d802a28842628133011a13f42648c0f0eea461a27ec7752299023601b80150b1e260404686b11e8d023601b80150b1e26041cd808d1e8d138e5f388f315f913160998019081a138c76e84ad098a3d942638c9909f73dc427bc2e70c9d138e09980191442138c27b8edb1d6200d426244f780320e6c01b84c51e5e132436a8f6a89c70e6c2718ed31d6229642dc89811dc2045477144e3881a00641cd84c71932260427189631859138e01b81531ef913162b386b7164e4a3c211844d04fa2cfc16744ad806a00dc7c8440d803229420a9ca1d0c12180c00c803f0f1612ec25884230bf6079c0f086411b42091a099c505026502f617a81da80ff2b3c313862b0c121fa42328c63005615e465a807f081a131405e8b708267054c0998c630c8e119427980eb095a1b5a262c66f0ed60772256c02b0be615e403f8bf50a02039c3e583e701ae0b5429a87b0826704cc0a9849589e612b2099c49502a6288409980130cae1c7a099c81f098a13dc3158c8309c600d409944f789ee00d475844f7890a4124269907e898b123c262862b16163d0227ac39b19c5131679884c91ee512560a98a21092a006440f84c509ea00d47c38f910efe296432782e71f2513d600c84e3890a3b72262c019073600dc2478009193213144b18c83254647142699166898b00643158f7309a63cc2256c6d7068110b601b84ac88070ba420143218fd2158c323846518c600ac216832107cd12e600c80151fad06360d880190319054e0a980150a0a3af20a9c153092a141425c861b007600d427b84fa8973125426285050736308c51084b9006a138c27e44b9873612540a984c51442308c2828c83097213d452c8f2a89733f9c25c91a08a0b34b421e8bc125f21a1c0fd876b028d13e63ad816682a713140a9839b143a2da494f43c1803e10dc2fc841f0c2a1cfc1e044f1801232620a9c39b098a176c1cd84c5092a054c27884fd006a13d60d9848d09f113c6262839b02a6287424a84e3006a13d2271cfe714b23f22262c4e3098a006400a84fc898b131427184fd006a13c227ec48d1fa113c627884c5091a13ee242916c89e312343128a21098a45242699170898b13142718495144213ec01a8fc914b23f9c01f8a5909e23f9a27dc49509f6189427bc009193213da27dc495144213d2278c4e109761fcc0308804898b138c2788a21098a18942428f4e898b131476b44f9a292237c8b844f78012121432782e7234113d60d980091932193c25d803f22aa237c8d144f1806a00dc7c5418d8366071c419825f031a0a3c5ce44998c062dcc00f8498899300dc26944c5806e3cac2698f54893310dc463449589321dd424a8a210c4e18ac30184e30992131463184f709ea13c227bd16322ca13ac82344c5898a03ac27884f508ca00ac279842f08722fd436b857900fe140407387cb07ce035c39e85350b3a1ec227ac48f09723e3a279c463029113c67fc91bd006a134a262d163098a3f32275c037076d06fe01b81be89c7180c5b244d38622237a258c03704f90f7e14783df0319126624c87750962134c7a644dd852a0efa269cacf1902320c5b28f2f1db600dc2698833169e3daa258c6110961135e379832e89631dd42588f4c89a70c44264c0151d8112c656784b11db5131600a84b9806a1212258c39b1eca123c009801900221bdc79f44ad87be0f82078caef01e112663ba8f66892b1dd47a6448f806e1212201c1b10c12100c12e448ba12a18b48444489a11a18ac84a448586222862241c0290cc911de174818e88eb081c0b0446b8cde1bb214dc24105360c62170c6170ba6))) (q (ReplayFast.packedGroup 6 0x46c462691b2830300dc0d988330f7e46520a9c153030a184404fc09f0c2207ec97c868716461da410b86a50ce5054e30880370366054c1cb81e282a7192401b835523ea06cc42c80eb22d245440a983ef25f20b1c1749199242203a48cd41538f8a16fc173919881fb189c951401d81fa3b6c07e801d007609f40758f4d040606040a98fff1f9a0a5413b8311037e099442c823b1ff9054e01d820302a646b426e91a883030604121803b02a503f600e803b04fa06347c680fd1fc108ee355818f05d23f3c908900681fb080c0d98859106603ac7fa80fd1f960d243f683631fe503f607e8ff0831b0634102c03b1db1063600e803b04fa08ec10183c510b220cc075874906860d241b183830319080e358862b06e906361e288591066080c10287ed04ca06348d94205a36246e40d88b6a84070f1441980091c6e38cc8af915b0362067419c81c7040a080c40b826704d21f6a1c1c3b71eb50d8e35588cb031e18ac174836322ba48448db4363876e456c5a791b28693186c1cb83ff185a0d221a8d15d236e1fb48da43499e5a3d7c3f68f6086870f14419838701fa1c348d7423b8c360e5c1e281e3232a13ac8cb41e390b203ac616919b03c645443f6921123320ba4355818e83c7465c07ec351037d007607e803b1fa603f476a80fd007609f400e8f3a831b06c40e3401d878a2164075801d22960634163917a831b0e64355818f189a0ba4908917c803b0e1c00e917682a7078c8ac40fd868603f401d839904fa3fb47c6831106aa0cfc42c91f524b606347e5802f04763fcc0a98fef076e3fc211dc7ed154618ac7fa418d870e06347f741e795f6091a07ec03b01fa3d620f1c01d070e469a00ec1b1003903f61a1803b04fa03ac1888355067e21648fa925b069203f4822802f03ce078c83541e78fda2a8c315906c83c70e64355818f18460ba4315921120d903f619f925b06aa47d4188890f10661d241b184b10b7e108c212842701fa079c36488c903c631cc2d3851b04ca38cc3fa86e707f60edc40b836883cf39fc8af8e81094a31cc2d3851b04762d3c8da40fd873203ac0a9803f0c32079c3c584e70bf619c407e857086c712ec260803f1ebd0d2601d827d06860e640c683490706419a1a4c03b04fa0cfc92d8343077e31cc2a28543007609f41df84b1084a0d548fa85bf031a1ae43a483490772078c12f83b283c70cfc92d88c90a360c444878827048e0d8c59281e31a5622521dfc18d0976130435c803f07732abc04f91b083031ae40c0809f1ff613ac7fc401d803a0d46147807a83cf0e640a98c231536335c3c585fb0c56079c1a885b501fb179407e4349860a335a1a1c03b06860d248c943b3860a2e9a1b1c99d07f50d2613e833f24b631cc25d84c1007e46621a1c03b1e9a150c13e833f24b60d548fa8311121e21642a585451cca398c1a1915106c6466426088c90fda1f141a4837686c700fc66b84bb05d20ddc2df84a524220d26240851b04750d0e35c830504b62df43bb825f0772466213ec03715b908c61cc8fef07fe3fca01dc7750075010e00b827c8077010c7848341008600ec3ba8ef284531ffc1bb83ef0976150203fd093022a4242021c5050682010c03f8ee6811b08740af823080ff12341a080431d6601fc0218a21011a3bb42068ef4811b0e6c04690a515561b5485a408d87363bac5558a591df6045477c407f8452010c03f808d1ddd01fe0218229002a0d0c1a4822918c610bc03f4349876642e485e829506c50d0e2888eee84530d040218eb306820d2400a834300862aac1df83e10066406435884a3202a1dfc11443e1802a0f560048228877f00541df80331d990efe5558485058e3bd4004839b0daa42d427b90c086930d0400a834300860e6c1df8a21201e00cc0048485215218546168348877f00541a1804307362884852900f081a00cc8548009193242ac08a8349930242b21a1c04306860efc1ea83491f36404c00a80330736134c1638485217a42ec08a90b8877f0d0c1df83d5886a2b8a1dfc34300860d241d9ca21214d0d0e021834306823bb21a1c3430682010c7598eef1d9a00640198a59090a0e6c77a83ff1df10d0e021845f068315b4571830912320434337813911ad0ab601980088087141402140f1852a0f0a021c48d03ca03c401d8eb50086009c28380350b1e0c444c18a8509da0a3c06c80d7027e0394148cbf5071a1f2c55040f1808603c40098cbc81e3010c01d80f106423c1207bc43514fe33a43b58cd50ce103c60218507007603c40468fa721b616e43278c99097600fc87540f180763c4401d84d3006a3ad2046c62b159d010e07b84c501ee03c41e385070076061414883c10932007c21b85f91196107c22685431b2249a4276808d205a1ac4021408d806e0e54046429181e203dc01d851f0b1e08a645b889309f503de28280f6844b407c00b8f8281ef03dc0f2c5b10e3d06e687180171f6103de01d851f01e2141c2c781b3106603dc5428983052206e40f28fad21c243f41fa82ad151618020f2c39b220a1ac408a85171932440a0dcc749073606e480f8f83205a1b5413e902683730d1c3f5858f11f606141f08453040e18040348487045206e431983f50ac106e60dc8837076624fc4808343044a1a4a078c50701e207942628340877713cc1ea43418076147c78286f709a6) (q (ReplayFast.packedGroup 6 0x13bc225407b8b463bc202cc205000a016410a891903c2032c075803b0e920fe47af8f3d1eb235846ae84c104ca006403d4205800a081402c421580b20c1c01d8f2c840b149c10a878b052207041428c0083d347b405692ea831f039c426407b860a059a02cc005031e004c03d805903c70e748f640599442005400c8f3f072e18546168ec100b23cba0c7c18f00763bc40028a21073a3cb40f1803511fe3afa0f1c311058e20cc42c8f5f0dfe04547b0418f80f600ec7ac418d858e3d120b4c1531ea501ee03d80c3807600140df839707d901ee061826900763bc4002807b02d218541cb818d006a30b40c781d9852a2b440f088d51ebd06360d9883310b230b40c6416982d200d435584a3061e063e5528ff482d31aac0d988591066128c37f8f6080f700ec002807b1e9503f601a8fd2818703f4134803b1de2001479e874902d200d40ec8ebf1136063c42c88510faa208c6ae8d611ebe099406187c509862c94467854b0a8a0fc418f824e831f1ecc7af4169893e06cc413883310b2063c12587b304be05a47af41d9893e1aac23b849f007e05a425d825f0496233c42c81e10faa1b442fd418f85d207740ef81e104022c520b4c6130d561e2c0c786df06021cec148415384ca13e207ec26900763bc400280fd1e9612ac75f40fd806a05a43098f4b073203f203dc02b1281001601d80051de2007403d801503b101ee0f4803b000a3bc400e807b03c606140a941e3802a25b4760407b80f6007401d80051de2078c1848527123208047ad819d13f60b320f1c0151d7d054e18485270e62314c62a4085803200ec79e407b803a01ec01d80051de2078c0f48153002a08140658084840b032c7f6415380a218541cb80150e92366c6cb8527185a08040a98ff483d3007400c803b000a3bc4028871e82a7054c14a84ef06fe2f9c25482c5089e1144290882a83c707a40f1801d002600ec0028ef1053a032c7a641e983c6007400981e9053a09da0f4c07b003a0054009803b000a3bc40a9829d1d7a0c2429382cd1231078e00e8015003200ec0028ef102be01447e841d980a23ac200ec03b1db200ec0028ef1046200ec0028ef100f6081400e81e903c618541cb803b000a3bc40c28c2d03b246b20f1c2950c2a20f414a883310620f1490488f72392097c5358fed03c646aa0f4c61503d218541cb8c2d1ec107a63a484ef046a49dc67f83c515fa2e042718be7095211ec228801f0a4215f46cd8d9703d108d6419823484ef18541cb8c2d1ea9007601d80051de20074118c9e51eb5078e274877c803b00ec0028ef100f608140f180330c2a00745358665005e464a00ec615072e00ec118801d0c4e4a947fa802f0f6908c63198235106620c467f9209161e1fb4908825f05d209dc15f823084ef0afc7f0420393ca469a0f1c2770692078c1018342869327948ca434393ca46ca0f1c3111066078c5b54277862220cc13b82650c2a0e5c616823523360ffc8dc4235852a20f2102c23504090c161338826846b08d401d800500a23bc2173c0e507190b3600d82cd18aa0afc2a1835918e6250c25d888a84cf1f5467f83770b7e12941338c72857f1df456082cc84ef2bd412342678b4e15fc28d848103d108d601d8ebf00f600ec0028ef1078a21644198827006624644f282c70dfe3cf47ad81e117d62d240d5825f046a0f1c7b08f5f0b42138420742359ec23d7c522811483b315ac184852718ae24620e0c78b0d560c2429381c10ee616d4355878b0469032e1ce856b167a269c18480cb002101ee01d80051de20c1c796401d985a466a002c2050076007403d80190d6e3cf413384d9000a2a0430f8f5b1ebe06c43e68b951ec1053e30d800480f700dc00e803b00f6053c1c18f5c829f00ec01b838f23ae053a0b4c2c71ebd053e7ae8b4f029e3d8203dc01d007600dc03d8f2c81d349bc42d86fe80f701ec147878304be0c141c781d9048d0076102803b003a3d62042c3970c2a30b402ccb611ed5007601d801d01d206fc13480150026000401d81691ec23d7475f86b109463d6c0d882bf010a07ec223805882d313bc14a81691eb909a601d826794423cb20dfc0191e79057e1cc801318d5054e45b885b115e475c5b5815f161d03a6510801d003200ec79e80e904063d2a074c03b002a3cb47b08b611d7d007601d80e920ca007401d80e9169606fc1888152837f2d2c5109159067e0e3c90491d70dfe46b435882c72356184c0df91a88477189464840e9807603a476c41e7893601620bac28f054e0ae456881ed071903a600e80e909be00ec0a9c15302e9078e0d88f5a82eb28648d74153806e0e0a074c03b003a054c01b861101d205d435881bf22ba0b1c8da41bf8c4a137c47c8037071e114c10381bf059e254414784ed0d2e2b24391417589be21640ba8350831b0b1c37f91b882eb131c449845317023d82074c4df10b200dc1e380eb0d56063c3c5803f05d205d40748c0107de097c300824b132905d626388b709762f9c7b0415389be20cc01b86b9060a01ec12d828f04be473c10081e6813f114c1038364803b054c76d803b02a6007404f8175085a123c8dd4181890a469a04fc1850c22027c5a5864922a60e541638887233e2db401f8423088e12ec1bb916a82a7081401d801d02a606041cc80370366216432492f9091e0ba48ad87b32422) (ReplayFast.packedGroup 6 0x3c421bfc28f04a9086635d821909a209c43d8436b86d6430c866865b1442434a1bad0fd0cb644021b5c03b16990d9e32d8f1286a704440cc8ab28697440c32d910686772f0421e86871a5a07ec19ac47f028d0cce2a7845684e70a84139431989b2008c3328a0900de11b42ae85f9083a256c45a83a0862b1d4c268822085b30ccc53f42bd857a3c1a162ca5721e90af615e8f0a8583114c01b8600857b3c1424682bc857f2f0411242bd857a113420e8bc1084607942a88f02857b000c78142b7862e49dc15b8c771e050ade80f82e1144909d65c480b084a717a4129423d956e29aa021c035008507ce49e85530aba076435d87e083b3018436b841c836f1ebc4a583b083471aec28681a31539064e30186e482f3323c48c415f841a08445bb831b0719030e00c8f3e813b0b1c89f408d852a0ef2041c7cb03bd01963178acc80c700d42244047871a084415a4011811a0042005c00b0056142c0238bd500ca1194631806307cd0196285804717aa002c0158399057e011c0db86270a162f540e781f3001600ac04140478a16002c015804708ca05e4631806507cd011e023809d1de1011e285800b109a011c317836b06ce0adc234853d01850276005802b047a3cb4005802b03260274160815f1e0e07647b0420b9eba037632d8f62813b027413a910e813b0b040f982752276082c86480dd226d020e1b082c4808f002c01581930a160e6409b91ed109a497c16c82bd06e60d4c1a580831236011c230809c857f04dc59642a9909a497c16c8c4905790a962fa912284eb2c0400541f3801600ac1cc81f304ea00149148f0684eb07cc28586b7062a3c6a071c019002e3e82033c0e300cd09ce139825884633d8c1de8f5c841744d432d913a83e7002c2328a6c837700d41b4419b83b607741a683a30da500461798010810b00cc1b4400b84ee002a033c2a904e9002e0058067010a002a033c43500cd0376179832281b7108c57640d3a1ca005c7d940cd88ba10145e4401d8ad224f2005c00b0d76033442f801c819b3c1c005850b066a1aec2aa80d322f241a489a91af003206c442f80cd1de2499c01b83de81a7002c35d87510a86142c19a8555036e02a4069906d063240d483790670722196c20140d380161aec42f800b019a499c147850b17aa12ec19a86bb005e034c00c80db10860f9c1f783a710fe1f548eb83dd23f644ea06dc00b0a160cd40028f1a81a7447400283d722fd00462149210801722cc008800b01a64112005c0111166002c069915c8017002c45980db0f5e06ea06dc00b003b22cc0dd86090039002e00888b30016436406e86270c5e456c0cd910f03624584053c2070cb6026200ec81b0aba002c05340119166002c0088f5d003a18243d7881b0aba029e28580a6803b22cc00881bb1eb9004600888b301a63b62008c8b300223c1c00e87750b2a004c1e380db2212196c0dd83390f5e0e5424440db8eea004c14a83d703761ebc2649096803b00742ca820b21a1007600e865b062623c40f981bb0f5e206c06d908883e7002c317857716321de200ec7750416434a008c8b30b2a002c0098011003a034c0f940a7814e12d20f9c2071ec6196c1eb8099052a06c45ad80dd8a160e6415b874508e2247c06e40119166034c00840db8a860bcc1c840d38eea002c28581bb0c121ebc40d84b50aba034c29c80db0ea607cc24983e6841718bc0dd41a58aee06943bc41bb8016142c15b884b0e8a118c118856904161d4a008c0111e350696100844d017d066e28588b300161adc59e8a65096a157c053c0a701a50046459800b07320f1c317801112ca066c15b874506ea11c406ec0dd0b962cb2008c62f1166004c15f865b034a0cbc0d5921902ca09940dd82a5002245ea15fc8b300260afc8bf82a50023004419d43758c5e12bc1b58ce5123d0d8e4b9833880b3016425943518cb611221a4c5690ba50d0e253865086773bc4317850b056e212c3a2891f07de12cc1ca8906863f2ab47e9801521b90c6681a800520450c3e86280151f6d0c1e79480191e010c164818efe844b089400c880e85c33b3c00c8ed4811b0a5404640858e2e1ca404242cd87ca0e9a162c1cd17650b0628585f484eb15341c6827505ee0c6215fc62f06750a9631787450a160adc23885cb04d218bc042427780421732134c2b7139d094e30c82e081e718140794111886a0442127c2f7120908d61608252846321d4408400f8c52003a10ac2110799080e2f1875e839b16ec42b4071801601c20c9c6b31481060631283e280df10cc03741778c32185a0a6c6b5029900160ae800481f30cbc3d1832281870a942fe40858a161d340428192815b0b1c89140a386220f72008c031073a0044313850b25c60adc238891f0276041c05680dc810b142c05180f880b312ec2d54005818608540028059073a05dc0028059073a00ec47f8ef1090a00d475f40598362021402c80050076061401382312326080c7788665030245d401a83f51fda0734208824e84630014042803b004e12ac7f68665046245d20bbc56b03d22e82042c00507f2021401d8f3d0e9208d410a81b111420fd450c877f046212fc93b87d511d20ce494481770c7a11e433e842b1146197211ac005046a12ac01d8f4a849f26dc47f423580763afc10a8231807628644f2807a842b00ec02c8f5a840b))))) (q (q (q (ReplayFast.packedGroup 6 0x47e1ce86ad17f2206c2a9855d079a0762085c06f19d2160c21a83530aa60764266840b126903b6025839d03fd02c631684f480f3131c4c0404b9e1a3c24025807903ce28845bd80b10d6a0acc98981d70b3e0b12058ca2102ea288407680b11de243e45d790f6816328841818137170a04142a185970b3e15bc2de80b121e903b6510844d21f243dc27785d521ea1abc0588ef103ae31e438788af05d24cdc1d9825c81631abc989875501623144155823301d9012e03c81e70096047c085418b8402223208fc243078e0ac42fb82bc821728841cf810b0cb6442414b85431a5a3ecc0698033056d042e02f8a21073e042c08f818b006e0da47888305071e3c4a0c5d09721120e3c84a411f80be0f1c0168c4700260da43fe811e8217334c42f83b50d5e08bc201821706b208dc3a1404b80f2079c0258a21205e196c1cd8243078e042c81686b514ee285c80582fd05ee153c2cf902b04e604541c68bef0579042e510902f0cb613bc2ea902b0d5e285c42f82e92016033e2a78bdc80970f1c03c8243019e0af42fb80790096113451080cf073647b410480130216196c88490d3212e13bc6c8840d0a8600d46968fb282170824013839b23da004c1cd83690a32425401a85871f61012e03c928f144208240258141025d01e6784807903ce042c783834104a20b34282818a8263044c098820d008d062e22986e900760e6c08f818b1906317424580e3032a3e820c5c18b002e180400483f50a110b361a0803b203a003c09842518a0a0d041cf811f04a2079415bc383059d09461a0902d1f0601fc805410b82163c020fbc20103ed042e0858f06843f18b401685cf01ae220c1284175a04643e41f6828a82b32fbc023410b80f2079c0ac810b06de0d9c1cf821f03ca0b8422982b702ea3c2a10fc21f00060bd4785821f0736045417181758c4a0c5c189927711e20f4c77f84ed02ea0b3217ac21f00063c2c1cd8625022a1844171831306d2027c1ef42e3a0560c5c26087810b3d0b3610383ff013d042e0ac839b00f2079c1cf83c70c5a042c166865b205e425c3fe8ce3006e034c278834a859b0e6c0168c4700260da42c3811f8a3e229c7ca410b83ce2d341cd802d188e004c10f8587000600b462380130216409c0428faa8217044c106839b008e045417c811f021608de2a1859f1e1d087e1cd844d08a6107494784230a8615442cf9027022a40aa0acc07903ce056410f819b05c607ec11b421f878e00b410f8c470cb6004c88490970ffa0f8a10fc2f508a6079c0168c470026087c18d81f7041a0b3402342f5a05e402c1f0902c859b08040fc861103ba0ca4339869716fe1a4427788f9205a137c84a415983ce056416682e38cb6442455590d2859b08dc15ac1fb087a1a1c17a8814846f0e7c11b80e3155606e211bcf1115560f7c1b4415983ce0f1c0168c47002605640af821f06ea196c1fa902f0ffa18040198fb2843f0c5c001807521fd057e0af81f7863618a415a87ab0edd05662298ece80f301e4784407d97de0e32025c39b23da009c20e807d092e012c2bc40d9851e0a9c15c822b15a101e67838f0103ce05641cd91ed002601e401d8341211203640cac03b0b72326427b90ce81b300ec1cd88ff1f4101fe2dc898080f308dc013807f01d601e40fb865b05e60654276840901b106562a780eb032a49a4147844d100203620fbc02700be087c1668a95051e2a1456885a31f6607dc0ba42cd8736260c2dc88ff1f6501fe11b802707363c4c32d82e321120b3423e85d500fd0b8e09b8c03082213b492f8c49054e0e343e582e303b5104623e85d507363c3c08a8f0a85c708e448d4237846e3c42166c4ed07860a3c06c8079828201e4097928e846f2aac16690d282b305644b88f1082b322f41e3823706020d0427782e904260c944b880291306216c965824b051e097c04b87ab05c6035c0ac81410b8e21041d3c5eb0f6108de109832503b622f411b8c4905460c2c1c681370472252211bc4130c52084c19281db117a25c41d38097061608dc1b881d2881b163c4c14209860604dc1da8c0304121f2a067c1c5019e084c157860903b604d43908258880b12347834197917a084c2098241026a0b740cb4403838a0abc42f83b519a600b412a8609107d0d7e357885e808f0c6c3148046843f434c4b8902e83cf100c783401f803e111c1af81fb03ce1a1a098c62d0576044c098802d043d100e2468f0287ff1a54302867a828f07e40a3437b94fe160c0ccc111033211ca038c0710c710dbe1b7837b042e0c921fdc45320450fb627790f687cf004c54743e5859e408a1d3c7d108ce0e9a038c4370bf2107c03885bd024a15ca1f1c4ef1306002401a8fb307c3153c1798bdc87bf40740198fa0859b01d41ee40c787ea0b3205bca490bea031c05b42cd862647841e88b630599046e5a7811b070d0f3626787c2877f0e7447f43a987520f4c211844d0835045e08b8a9c877315a408e8ca5020e281421d868883d30e742b481e925d63294259812110710b3e22982ce87670a3c1d1438f89de0e3a1d3c027026e2c3492f409b8efa222c16f809a82530a3c094414980c205221d1c4ef1a5d0e8626c933c871f114c103888c870f114c23a42d988a62e02037c43500de0b621b5c30325f10af6783836b05790cee19d92f8866700d4199438389de) (q (ReplayFast.packedGroup 6 0x24242808b97071a17f436b84e70e3901a63178d7d1af200c43bc844d0aee08341088201067e0d1c1aa800924121fac90c864f10fa01a4035826104c6021c044812b168604b65bb87d9032a0e32095c12d02562c4a0f3c29f1ec1078e31781f30732186c21a81fd0b8a1b3c65741d396223cd20e5c62d1845068e00c80151fa1067e260826682d3414c0329082816702cc79580b303a63cb20a0c035058d02ce0598f0503a63c1a06bc629039502ce016866501ae05a4059413185122e1a059c0b3026205041cc80310b0e3e240f28fd309e615dc1a08ba51f32078c01b82c71fb505061cc80310b0e18bc0cf8065187e3fca098c3990062161c0e98fec81673d3479d80b307360d0452c897700323e2c7cd8fe7072a13da059c019005a3f8433685870c16183409880b31de2416c8cc8395006e0c44443882710b221f43c581fb04be24a2059c02d0b0e182c336801b0a4e246408e8211041a20fc17380b2826300b400c8265098222ec45b891118e62c942a1877b0eee0c24098814080fb2fd403e416981ae05a431781a31e7a067e279857706822e94108820d033d068e0d181d389e615dc1a08ba503a5078e6048577041a084431780310ef22424134838d0a020bec3c785591821074e2bb820d042218bc0cfc909033d068e0d18c3f1ebd068e0328f5882d33cec00a81690c0618a40e9905d20b629640d1906083a700540198f4b058e3d347a981a397de00fc25d84e109ce20140a58cd5172105a60b4905d20b629641cd8c2320c105a600a80331e960b1c1cd8c231ea5054e5fa81588283466c13284c1117622dc48888c911d62c943658af70ef61bbc60d40978e72025a06bc77500ff002c7a5404b803200547ef404380963cb4014804b0346010c10981df01ae076c17481e1073a1cbc009807e808700a4025800b008503de09b8104809700a43ba81e303a5010e02190e680532c04014804b04f6084c94682750e5e004c06b8f2f0426076c0f088bd05d2054c7b440298052084c13d928d04ea076c0f088bd05d225c439780d7002603dc8ab90ed02a6468a07bc213251a09d4397801301ae076c0f088bd05d225c406d8f3702a63df2014c27b005203dc109928d04ea076c0f088bd05d21cbc00980d721ce3cac0a9919881ef084c13d928d04ea1cbc00981490906149c01486871e56084c0ed81e1117a0ba40b4908d21b63e9c17890ea81af084c45e830105220974209860912fe025a014c27b0052084c9468f2d04ea1cbc109801301b622f4180829104ba104c30481db03c20ba44bf807f012f0a14168407f82a63d7a014c21304f64a3413a872f0026036c5f788bd12fe14a407b8149005201fc04b83f50c7e3cd204bc52904264a34277864322cd01fe109928d1e5100a613d8149117a084c13a872f0026036c0ed81e105d2149c0a98ef9056601fc17684bb04f622f4109830105221a1c293832512e200a407281e70546035c0a080970a2a0b741d3407f84261a1c294807f20050ace294897f117a2fbc07b8f44856316e45294149807e1384273814903b10aae004898084f7065c0d1c1d304ea00a42c381a28097012c87442758c16104a139c5bd0db5097617282db012d074e109802903be104c192862906160dc41b981d30b0109461a18652847f0fd47ad400380063d9211ec3ab0cc508de14783d68467182442f422f8606285c3048ace83e700c4317835b047e2be20f1c7af0825073622c8f10825f00ac23287e918c62004097804f039a0ebc63841bb9f4a0f1480f41b98576087a0d1c13703cd0656018862f1106140415180d682db00cc051413584ea3142064c39d0b0e1aec18193130192315206dc0db1e1903b63fe81e481b7010c51080db01da04d487c83fb20464324103804b0086068c0ca41358096010c16582e9127a150c0d18f1307223c42081c6a30ce103b6783804303e6012a06dc0db01da012c021810321ba2dec1fd86bb073a000c13d90f08207012c021893d0aae0b2c081813502da0852076c1970085036e0218a2101da012c02186bb078e29bc5408327010b0c641b040439e1a010c02587751e0d010e06d80850086005c025817f037243640f18fa283733c1c02580850086036c0bf8f130cb606ec00181b903c70ee40fd819a837302140218017073e012c11280e31f56046c0c081b883770e7c2268453057d036e021801303c6012a021c04301b61a1c100808500960f1c3fe8b7b21f20fec00190f10302065605f90f681b7010c7898f07010a012c32d8ecf065e0c5c14591f5032a13b42b4868901b612ca021cf0100960e7447f8f07010a012c0f481bb032a0c5c32d90d3212e3ecc01a804309a60dd40c091088377084c45e81e7064a04fe09f830a832b3ad42d18ee6810b012c042823306da08f2042c0850096065486e8013188e06ec80f822f046e0cec0f242378302186434d81e4845f439486a90e3023600b486241bb8026078a0cac1bb010a004c025839d01da065487c90d921ee408c08d8a8f219102160258085045e08ce3ba90dc845f021402580cb06da3bc41fc9023058200dc16983e483ff23440ef41e787b625240ebc4910af106ee33f804a832b012c1e3819482eb15a402640859e0e012c1e38175032a439480f865b0ffa02147d2419580de0dea0bac04b0216439432d81e92116047c19d81bb1f49) (ReplayFast.packedGroup 6 0x4a2034c65b00ba3fda00fc0e11db2007c01880e1001e3d7c0348f59030a3d74132810d104e2164440410d84ca1f547b1865b15620c8c10e9219066e0bac0b3816504460b0c086406980d23d643a480eb1e7a35846ae819e821b3cf46b08d5d15060f2a034c265104e05e200fc01f01da00c4070800f021a099416380331fee01a47f8410d872e186c62e826512320b1c0f080331fe2059c7f68ff508a620848f08b8081db3d7c070c00f006203842b48775078e107c5bb8bcf17de2ddc2b48cdd251e1ebc4a5802d02b22acc49d84730ce628140ea810c81c3045c00780e106823b8456f80ed19323b6a076d0590256414a070c117025a038419d814714b203b20a3c14715be0b1c019812b1fb1051e0598fde81c3045c096833b1d8e3d140198f7701c211220a1c2ad193104b61a0800e822f00c408b800e8257196c19c4117878e0d041bd40ed81663b02070c65b1d963dfc059c033058d003e00780b31172007c183404d862a013206bc435074102ce0078eeb001e3b4c059800f1e5902ce05980ed01c2035c0078031022e3ca2070c0ed0062003c1cd80e11e52045408bc4c714a63cc2076c00f00621a7403780e19e6e01e479740b38062003c79a80b31e52038479787751e72137c1ee8f3281c3131c64c40b3878e02cc18c8f2e81670f1c26380a3916e0382007c02d001d011e13282d6801f00c400780470cca06fa023c3c7091a03b2007c031001e3bc40238ecd0066319c7594047878e011c18c8775168611247764047808e02cc5a38368808f3bdc246804708a60f1c77e8eed1de6296477c860118122702007c00f014600dc76c40a3801e00d401b8c671d61003e018800f0146011c7ae40a3801e00c408b80a31dbd045e1e384c7058e045c18c80471e863ddc52980d71edd045e24e8859067e202426388b7008e03ec7b34047893a0f72007c00f008e3b62007c0471ec63d7401882cf09da0b1c00785f51ebd003e16084c71126199408b8f5905b208fc0078f60822f45d416784ed098e224c16c917d17ea06e2023c031008e3b94059c775091a0e6c00482c7022e41540e580b2822f00245298edd18123b82059d04f1302415a023c031008e3dec16384c7059e13b405985f51efd02ce16386650166258c1cd8f6d1efe26045e98f808167294c7a440478eea011c3168629098e1234035c06b1eca26047b9406b94a602cc4c08f46808f1dd424e8859058e131c023806b0cca045c3198c09131626048e389631905045e1cd8f4314a6308c8e1406b858e01ac16040b394a63cfa035c153073612346118f4507ea3dc2023c2470e26071a018c0471e0a011c78080b300ba01ac0238031022e19940f2812b21e6408c0b68fa8825715dc10682110c5e00c40968778822f01ac0238f07006218bc2bb8779040211340058f091e1a3b9c2a782f302ae0732035c04701663c4a032c809241201aa023c0471dae011c0328f4a80bb006c5f781fb25f2257c3d0805c82031ab408b8cb2811f00dc1a388070a9e08f4087808e80cb011c3fe806480e310dc0388689063101c61cd84370bf2248403840cd805a319a061c79b0cb61a3a034c65b06c5019602380b31eae123475e8f3b00660d447a8404780ca011c796406580ca01a402380310c5e3ccc0d282791e6d01a6059804700ca3cb4034800b1e5d01a60348019006218bc799865b034a0c5c79b84f503a501a60f18f2880cb02cc79c8047816601a476c80310c5e002c0a1839f008e41cc0b485770ef2083423180650c2604aa035d25b01f501960059073073e01ac0b440478286030c018862f0016011c83c81a504f241da023c0310c5e04040d2827900ca18bc018877908c615dc10680cd008e4212080c065006218bc3bc84630aee08340669087008f184c02340c3803200c4317800b018641e432d81a520ee13d40809074818718bc0188779089a15dc100839f028e0694424801920fe374c061414780ca0e7c0359086828718bc5858ed481f70bcc2a78c7901f64b2a034c0690a1e02cc7ae8f3d006200641cc80dd0b0e0c5c094c3c51d7d01a600580b300d204a47b3862f0062002c7b681a504f23daa094c0690a1e02cc0948f43006201947bb86130aee18bc3bc8463041a04ae0668047903e011c2fe87950dae2cc2094c12b028503ee09480fa8257019400c80310c5e15dc3bc8463028e0694095827918ce4024309818d174a3e7c01b82f30a9e06cc2ec885909da09220c6c577041a0844317803103861de20a3c0650aee18bc01887791efe118c10680cd103e011c2fe87950dae051a0a1c14303e606320e1c7d916ee101c101838d038619520f9c62f00621de4226857713fe080405f827919263f720c6c62f00621de42bb89ff19263f7a0a1c62f006200540198f49034a0e647a38115031904ae32d8033089101a628780b300d1030e32d80310c5e0c5c196842115964a141308263097e12f434886950f7a1a62034c0690016030c018862f1eda3d9c0d2865b1ed613d40808f6880d304ac0348033028606560438ec4828702243178031034a196c08080871d8e13d4764412b810e0792034c0691e8629647bb806b8c5e00c43bc84630aee0834108806a80d301a405180899d96021e34d8619067501a61b4865b00d23d22035c06b025a050a035c62f09ea00c43bc846308ba15dc106821104d2))) (q (ReplayFast.packedGroup 6 0xf64079824c818300bc947841f0fb2108c06080e70a0208a2079c25f066224b448b879b07b201dc382823509761dec07986f48233112484d406582ba010c0178065013b1124893402382ba010c0118f1480e71a1c21e8bc113fe2052011c15d0086008c0ad87751e39010632d8f26804705740218023003614140fd8687087a2f0426580730335008e011815d0086057424680e302b60d040208149010b054c7db909b0282448a020c48d0082446c84d912500f240c2020ca59008240f404290a280830e6c611803f0c320cac31884bb0fe620140a580411722158c0994085a28e01e4897402382ba010c0118b990a0a3ed41a08015213214147da849500164444246832b22160bc488a4023801605740218023227a196c8a0800b0a0a3ef41a090a1006a005424a832b0139008e0ae80430046046415a402382ba010c0a7815f09e61d2c0b183210e220eec1b785eb0802049c292802304de02ec042828c82c7057c24a832b02b1057e0ae804302b5053e0ae8043029e056e793865b1e41053e0a786090c0a0e6c951815982ba010c0abcf1702a72964791414f8c122c2a0a3c147201a00cc7cb4147806a105a0a1d2190149024e3ea92770ad2073c0ad84ed09760ea2036c06d01260cf40834031803206c4018924924de1b340b240a583620294186413982e2414209ac1d90aa6238a097c41d083e154c030412d826e02d2095c1151d9104a62818060824313bc321411b867216e4778405180a21b6208bc54f1de1044e313881f05321f6421c870881ff03fc20e4111822a3e02032c065067d03fe217813481f3132c35080ef03b503de13e8ef081c32f443538bbf0bda07c461b40b5928e075c48d406b970a009c07b812104e615ba006c00d00d63e22053c0210a45028e77985a31d8101a61fc8068811304e462a406980d20014412802c80d32094034408586f2256c09382df017501a6011839723da029c0348a6f064e1854005808480d3008c1cb91ed01f2029c53c84d90016008c034814f01c202241d0843f113a10542f18ca501ce14bc051821b01aa02d45bb80fe81f30fe4053800b00d22a0430486150f8204447b1865b06263d2c04f80f920890446053800b00d23d72053c825091a029a086c015006a0fa207cced902363d82053cf59080a0e5c01191ed1ec63d741058ed9014e0c4c0d88f5b0c2a0a747a5828b09de027c3128f6081e71c9437040ed801604ba069c3790431012e02580d281c7038c18740e18d5a03ca066c6b5049d032e02189f88163006c445400382ba000a021c043001d00a6014800e8147225c2b84051884626b420f402d9d9e0144784800f005a3bfa044c61b011100b606d802d1e0901f611b8a48805b028c20280b100fa032c7868f130cb6033404b8f01062e03c401640cd853e01f2065ca49051e3c4c1eb8f0c8163025c0f2407d80fa028e01d8f06812f006c4594089888613943a3407d9e0e0cec03e8b4d1d6a0c5c0f283c480fb3c1c04480970e2201f204bc0db001e0af41e08fa70066131400480a2811310147838f1301b6022419d80b10cb6025a058d0e122063eb4019801709e1025e1e18317052a07941e281bb1f623ebc315802f16210226875833b21b63e9c0f2814280fb2c2c0888627156501a6381831880a3036c0058f04805b0f147d8400f801e100c01682af038a01443048a1704b201a40ed872103410146157802d0352069c1648883038a0142038c44d0ef101ae01a901080d30abc016821505be0b2202cc20103c23302028c215126100c644388931075003e018800301b5003601b80331f31000e00680030032003c79e81e518ce10f4530400d872e0f9c001c0031da601a40068003001e00c41e38f291e5a33642b4805116721a2423984230b860162034c003001e00c47968f2f00a23ccc229831724ee2e041e98f3709da0aec5bb821e80a30d04028400d801a29e40068397178e00c40018f2f1e5a13f479b40519e72196c799401f89de0b3a006c003001e00c41e3800d06f63cb2006c3411e59000e00f800d001e000c1a48ed8801b00340018ede801b0034001801f00a202c476c40518006003c01880511db20cc448b8edb078e3b9477183a3005a08141478543251e3374239813b11f90146001865b1dc9003600f800f0a4e070410886ab0c32025c03e4003803e000c0078031001a014435681b71eb901464c7828a801b1ab44b081b71ec5000e018801f001a000c7ac820b1ec63d74229828b065a13b427792851ec2044c15d862d0d522692001c01f006201441b4803307361afc1e380691ece3db4760845300e23cfc001825703ee02fa034c39b00d6045418b807500d101ae18b807500d21a740668ec314b63aea034c0cd1d9101767b781151ef10146007815f0062007c02880330112196c0ca405187361274028811500ba3d9c1ee8f6c80bb00244c08f790cb63e02028c009073618642468bd300d50036018801f001e0d0400680510c260172006c341001a014601980511d7d00361a0849d104e1aac1e3891903c2091c0b1825f035601743148455001a1e3420781c080bb01742298f5c80bb180411f82ef1e79007e02e801f01c2003c83580cb20de0994834865b01f101760768069058e00cc007801f01c2032c02e8ff080d303b41638033003e038400780cb00d20c8c18b82e925f2) (q (ReplayFast.packedGroup 6 0x3cca025c00901063b7c0048127010600b4025801580e60052025c01d006e01040258009024e0e6c041802d047a12147b780691e8613047bb805d099201e47998f510c4e0d12025c10b1ef60026085865b01423db4041802d024e0074020865b009602ac05780370736042c27580091eae3dd403c83d51f023d2408a8c991efd02be085865b01423db408580410106196c034801d015600dc0258127073600b427580091e923dd464c86271efe02cc67184c91f0102ae32d808301a1028632d808302163b9432d81270142002c08580631e91028604180410cb6042c005804b003a039c093836f005a3d5c5288f750c2206047c084c91e72019635d893d15261f8405b87530dae03d4081404181ce042c02080d8803b020c01680e7003a090c032812700e6020c01681270182196c00a801d01423b7a00ac019002a12347ec40a19d8a0e6c01982c7090a134c02ec05d1eed0076060865b024e020c01680e7021603745a18f33064e00741af8a7719a60ed4181823300e63d9c7bb81e103de0804246821703ca3d0c1b88c4906b22a7c26081c904aa04147b7825f01560284057882901aa02e413640dd8182196c06cc0e71e410306073810b1e4e0304093808302163b9401980731d950306034810b1ef6020c0858ee50106049c06080d90016042c0168207168600740ba8b39069215a466c8f391f023dfc2398265027631a442240d982163db2060c083021603440608f4881a3042c77240c18106012c016810b16860edc7ba8127021603040898f568183012c0938083005a042c5288f7501823ce45558a591f0205ac7bf40c1810600b4073810b14ee334c1da8f8103c207bc16c8217111222c44fb404b824e042c039848d009502b653b8ef08107049c1cd808301ce042c5a680dd0cb63ce479380ad00e63b2c0608b43006a121416384d31eea04447bf40c1821603040f48f6c8183042c2ad8b7701d605047ab8aab01823e04013813701b203fc57880d1171601820a0c10b02510376085807301ba3d44094c46501fe03b206ec0e7021601cc79080831e6603745a181291ef22aac0f48f668253156c5bb80d901fe04a492f40dd82162d3407380731d8a00547908f7b01063ccc179803507d6134c24288631ef205ac7b7408381ce042c06e81271ef62d34790807301063b140908f5104122d0c0a48f67028224f20a4c035002a06cc1998a191ef217dc7b74121845e03b206ec10b01ba048432d810b01063db449e801d02832a4c2a980d30269048632d810b028205240a0812110be01cc04185b10cb6042c0a68ecb01da2d0c7c08f57006a0aaa090c1410cb6042c0908149891a3d22090c10b0cb605043578f7f00e6182456786b50b62196c0858f8102423d5a041c145048207e4041414583b605140ee414182160372096c24103be012412d41278416042e085803d824e00f208cc54d0231042e085812d007709dc01d412d824e04b477f4133891a3c5a096ca210005049e053810a82331f3c17d87ac821709dc085803d1442000c864403d805200f4021410b800a3c1a07dc25f07d503ce1ce8625194100c635d803081cf010c0cb800e819709dc06d40c1825a3bf2059c3451e7102b6002801900d23d2204ec565251d021600c8f0480eb00147ab406f883e316420e401f8e16107a001c01f00de25c4001406f9e2a019678d801f007e18ac585815d00e6038c567800b053e055c81b913f01663ef201fcf211e36019400f839b0daa1234037911b0eea44ac52c803f225d01be032877500e60d0478f803f02ae447c7de82b1214100fe01f832b0fe601bc20e928f0ac61b5a037c619029617ec5c881ef19a9019678c8f1b008201cc1cd801f00de0454246815d01c601941b1406f891a01cc78f815d01c6296c78b406582ba219200fc01f02ba010c78d404f806a03ea00fc15d0086007c78a40238712013a00fc15d0086007c011800b1e39018e53f858306da01bc0858198804712340ae80431e42007c039802302ba010c0718063223e446c7db8065206200cc16782c709da0a92032c369006a07a484d406382ba010c19c92490dfa018c2248ed100663ada031c06302921dd489f40638672216c7938f1d023e07a443282d71dd1007e0ae804300e6008c246806517ea0d0400f8495065601d40ae80e300c60034056406394b2428c0318fc080eb17ac1a087e90a860c5c03b8cff097612a427680e70f62032c0f5401f80e60d04246801f02920574071808480cb0574021802300ca3c84039848d003e01d488d9127224a13bc1f0909b01fe04dc226818b016901d6039848d003e0c4c4788f27089201d48988fb9006a427407f8137089a322405a401f803e44b428c9144803f0574071801f013a01d618b80751e4902767dc80332065007e224911b224a007c818406582ba010c039848d01c6008c032846518c61fa42118543062e33fc25484ed009e0fbc1d29127224244943cd83d905e603fc84d406582ba010c039848d01c6008c0328fbf1f863edc7e28f8514b20f7419c8fc10faa0e5404e8f9680cb05740218f2102ba010c039848d01c6008c0328035006641048069031207e2964558903d23ea0276079854301810196011848d02ba010c03980e300ca027408c844922490466246815d008604640ac8ab123ea03cc2a180c11e2d03ce55892190f36) (ReplayFast.packedGroup 6 0x4a143cd82950cb20ef434b83c9028100fe08b8148800709dc0738002807b097c0f0814a806b097c087400380063c6a010c1ef01a2085c12f8c4904a9000e0108003007a3c72001c03d007e000c1a48035016e426201ac03d01ae029c01f807301c6012c7da80350016031c886404b807e02dc001403f8016012c01e803e8097029c01e810a800702f4055804b007a029c06280d104be026c07986b3076202c40f781f900060b2c17e80f50369026e01e80a7018a02ac04d800b007a18c41d886bb0005026e05e803d0eea3c9c791804b014e03140688153125a035c19d80e30136107494784230a8605a4363814905d202ca04dc7750156034c05e803d1e4e012c0889249014e03145f581ab01ba23c406b833b01c6002c06a8697017e1a2420f854301860ba406c86bb00de026c09740d9a22e0e4488940c3807a1dd479382cb03be080406140bf817a00f43ba8f27009603440a9892d01ae029c19d80e30846199c20c816903ba24f417480be81ab1dd406a84230832038440d8b9e81ab055420f40d3885e1a8c0aa8cdc818b002c08540bd815600f4791804b0eea3c9c06e88f102a624b4088885b01ae029c19d80e303c2076c0ee820105d20d340208423085e05a425d80bd044203141d884b5096e1ebc3c2854308fe052433986c70d2e1a9410b824b0186026e04d812c818b00f4053800b0d760432061d1170186444a05fcf2304ca1b1c43891170f36051a05ec1e1008202ac05880bd07610106020841e817b077421c864d0c4102c60ee881b008211fc2178ab30ce502ae30280b10fc202aa020c41d0082076a059c2cb000502c62ae852b251d02ae4a5803d01ae029c19d80e3026a0362025c03d01ae3c5a010c49f004200a430e849f0052012c24f80ab005100860598a211e4e04cc0a9892d01620c0c17480a70042024c25d84c11e463ba42a781490ef61abc13f88da8167029c00180208163029c01080030266285c3578f230982029c04980218042042a01fc243007d01ae024806a814b00bc059409b8bd6034a031c27700c5010e13b8f06806f010c1544011806e0042048c019004711943f48c630a86108c070815307de496c011402181aa31140108efe811302fc665839081033df453c8f4680db06cc05c4057898205a202ac79308d5012602a801b00ae0124036802910ee0a1a024c1fb14f61a84265868701de012401382d510cd01b602b811d0036039403682f9071a07b43508091017901b6072805717ca1cc41c6405785fe022202ac01b023a2cd404d84d509a20294036805700aa04f422040558036047459a809b09aa1344052806d00ae015462a81070a92075404040a583f603e204dc01b166a0dac3f783bf013602c406285f48137006c04d4009801202920c1c009030505fe00486fc80a30024028411b8012046a078c00901e105f60048226813f002404f417980120c32008c009002105de004818882eb00241b24151801205420b8c009131105b60048a9082d700241ec416980121b620b2c0090785058e00485d482bf00245f6415d80120eb20adc0090b5501de004807682b3002422d415780120e4a0a9c0090661053e004832c829700241c5414980121d8a0a3c0090ec1050e004869482830024346413b80120e1209cc009070103ee0048518811f0bcc01b80fb011d04de13280190231049e132811980120d8a088c0090671017601a805c821b000c085c0db218d041600483fc8133002404c410380124c1207fc009089103d6150838c81c300241d240dd80120c4a06cc14700b90326004832e8173002418b40938012197a043c0090219003e00781811dc63b6405c8ee50d76285c49e82e90a8600c61c88ede801f00c400780691da1019e0048277005a0cbc0a18edc801f003c0e8803180623b44007822d00623b44033800e806300240058277005a00c482583f720bd00c613b82e1001200c48288277030600b2018c6bb10be09dc01680870062094c004832d250602e484080870d76285c49e82e90a861d8c3bd8176810f002c043828f0206417c04980dd06760362049c00900160c4c8eb8087051e03fc081905f01c20c5c04980c901e9040e0048277061a00b207fc277027200b2070c00904ee00b400c830d20a103760048277005a089402e830d01b9021e04380e101ea002413b802d0626475c3df8277005a002c82f90510032031a07ac00904ee00b419792190d760894052906681c300240058277005a1aec19792190676089405280c720bd021e0048277005a002c35d8001065e4864052905f2626405406c808709590376256901481b309dc01690670062413206ac2770059034600484d6818f002458340b98172002c76b40b98172003c40c8ed50172003c01087e30d6e02e476e817f018102e605c8ed08183002406340b984ee0014016405d80120da201ec03d00b902ce23188e6815f02bc11c88e0815f31444a988e081570a0408c40a185ee09aa041d1cf00f3097c1bf406580d23cf2031c069063d0176073804b8a9a07d430e81db03ba1f1c0258329037a05f414180e0809718740fa8bc3186d010619a81dc801309dc004401d9d7a0f1476b401586223b540198eba8013020c01681270012005404180410012012c00e80e7024e0dbc016810b1dbe3d9c00580631ea23d0c5288f6f126606047bc84c900ca)))) (q (q (ReplayFast.packedGroup 6 0x2c7b1813905d20bcc0354033803a005c001801901fe00dc01180f10a2600ca01bc00309da058c0028f5d1ec63d7c04681e6803b000c05c9277000a09dc01b804309da23b41e8815902c60fbc25d8f5d1ec63d7c7ad804b003a3d82021c00300e60a3c021813a80e701fc00c8037023602e41e2925f1db100de00c800300fe021c1e380b9078a04441cd8a5914a22aac3998165133213b41478073006e020408a925f1dc1020692f8edc806f09dc01b8ee280ff00640018ebf07362964763807f002e2944555812b1d8501fe00181110032008c75883950efe3acc0898ec280eb3b841e28ec680673b240198ee280e7000c4e08ef901d2045477d40639db20e54039404f807604a200ec01d0b4100a635481930e4500760058029047631d42a34017800601a40058f4d1e960e6c00b88ff01723cec13b8085002e007476b837d00fe000c13b802d02223cec1cd8085002e007476b80b906fa00ec52c80ff000609dc016877f0092429c85c80e90101007613b8f3b010a090c02780031dde057476b40179e763af400e80171e56013e02780618006334c1da81e104020444068926f0105013e13b802d0412435a00bc01700ba3bba00ec08f0136006405c801d00ea026c0318ebd0222216c05c8cff029e201c00c811904be09947a58a451ea6024c35484bb004e013c77786190f9201843718707031d01d604d80750005026e13b8f0480c7002c04d800304ee3f84031919b21ce00148ce80b902720f1417482f320b601ae0358ef08137000c13b80850076090c04d8ed71eaa3d447ab829502720ef417984ed006e3bba04dc003022202e41e280e91fd10106001802580820094044c00b1eb1017e13b8f01000a3ce2020c00b004a010413b8f4b1e0e3cb40028f6302e23bc4181806a80833d84012c05f07360094020827701123cdc788801901720054104866b1df502260058f6a8083000c0128041011e09dc042803b1e563d5c7a8879b02ae4a14941809b089a02240a1854f04020ed4777409ba51e10742a1842316ae015c1748b7d1ea5023e0058f4c8083002c01280fb07363cbc0b688ff0412028a012c00300d2009402080fb1e7501060058f3e804b002c0208f471e4a00a40128c0a81030124040811517510206024801b234a42ec0478ee080ff0124853407380923bc202cc04903c901560ed81df064a02bc09f80b4809b000c020c0691e8d005677188ff1d91004602c8102801f036c782400b84ee002c06d800f00220b2c05b8055002a0134066842f03de010202ac00f000600ec03480110d76217c03980b900aa3bf42d18f4880ab000c01d8eca802b000c005800f00221aec49e854305960ba40398153125a02e424f815f02d6052400a8019018226640a883f307e206b40d78055013601fc2d18ec480ff1aec42f8ef680ab003c03986bb10be015485f85a3200d015605b879f0f3a01548048da9030d015635d885f0b463bea00ac00f0006002c01d806900221aec42f893d0a860b2c1748073015600541c88f46802b021c8594011800601a40088277060e0054088877f03023cc200ac00304ee003c0348011060e00ec005849f01ba04448f088f10efe3cdc7948f331e72026c1c38ed30a86107c947809d194a119c06f401180fe015400780150d7e29e408085690bea000c01d8f491daa3bb4008850d01010056001806900fe01540078277012a079400a80b8812b000c01d811110b63d247a28049008e3bb203fc39d11fe000c0348055001601fc0438eba80ff003c02a800300d207a47764055801e002c00c807f00aa025405081371df1028600181112492021c0bf8ec6813b003c005928f152e12ca04ac0dd23c22ce43448569089a108c1e9816909da29a202ac00f020215a42ae85530d5a002c12180dd23c217d426d84ed07a6113420e8095000600ec0ec861900aa111204ac003007606140cd866f0dae1864222407f801e01fc08085690aba090c001803b001617d400d84ed01ba47841e9844d083a10c421d8533069e04c437d407f8676003a021cccb0205003e0078f2d00fe010c005898f0209010e03f8003008600141ce8095022a17d427680031ec20a54118409580fe29e40058f5b07ea3cf203fc043007201fc09b8f5e80ff003c796407b8306000a007c00b04ee003c06d406580d2000a007c00f00730194001400f8006006405080dd0222475c01c8ebf00923bc43438201239e0a3c0da82710f960eac00740398032002c35d807b04e200e414d885f01ee031a03dc0b90d761d5403d400b80163d2c03f800305960ba449e854300760254054800b013a002c7a8409585960ba449e8543000600ec00580951ea202767ab83911ea9025616580cd012a013203fc07f00163cac0018069013a02c43448569084602e43ea80a706ee12ec2598ca506ad02c6001803b00d201cc04e800b03463d5c005811110b63bbc1ca80471dae047c7a940a780163cea04ec00300e601a413b800b21b63e9c13b802d001602e40f485a3211901be1ae871b151a07fa030c55b00c202740ec400780de10bc003406f800606140378ab30cce1a940ed81dd05fa085a04ac5f3127a154c04a80a681573f747ec83911fbd029e1078061079d026e00180b91332053c94180890e0a11341e4841d077a05bc2118293110a05a2025c3ef01ba475c0a98917029e) (q (ReplayFast.packedGroup 5 0x2600f801100110066001818504aa312466987f907690046181800304ee00b40c28cd303be078401040098022000c13b801f005a006401186b5001200ac778805103220c72015c003003e09dc016801900461ad4008800901720df43358eb11db22ec40c8805a804700440018277003e00b40a79285017233fc08880191442008c0ae8ee51dc631b42a784c11dc22df41748030804709dc0168ecd1df63bf40178ef100061dfc77b8ef5040e189c0388160802309dc00f802d029e4a1405c8cff022200645108017004600ac00880331df63bf400b8003070e3bda019c00319a60ed40f0820101a201e408140119442007c13b802d0032044405c8cff002e008c01580c924323b34771801109de1abc0b18ee08057131c7728bab1dc5004600187552626097c14780111691008e35a8003003e09dc016801914ee002401185f71de1008e001801f04ee00b400c86b514ee002400b8111098e17dc76c40098192486413b802d001202e4033837d1de9007e0018a21048609dc00f8121002e009406d814d028a0784068825f0211007e12180030172007c0118025073e09dc0f28ebf0cd602b2011c39f04ee007c0f280b91d7e008c3358ef0804709dc1cf801f0056079405c830304662df45888f5e803f12ac1218003004a28847b180b919fe01247788c6d0982295c7af401d803a3cb401180b90032007c75c8033078a3b4a019c00b0066005c01180911e5d00ce00580031e66008c002801f073603747978019078e294479880331da6009402a8625022a080479a805708461074308844d02e900ce005814f250a02e493b80dd1e5e017c16c828b07ae081c0be8f3709da0a3c3cc86250e46181404f402384ee3c0200ec277003a00b406d8017188a006c783800304ee013c016401d803a006c001801d000a007c088885b0032012401984bb0046038404484c100c63d8c7788f5f188a00dc16b80171ec2097c2d0823e804700740248003000a008a019c003000a056c011c4231775007e00580c92432000c00280490036008c01980bb09761fcc0ad8423003d00ce001800504be05cc5a481e10dd9008e0058049024604943768053003d007600580190006001405c801d1eda3d9c7ac839b004629444cc8f65009604dc12b40238016000c7ac81110032001400b81291db61dfc1ca8f6502263bca00ec07f003a005c0198019000602e41e280dd266e053c9418005073e010c52c80230232024c76f8ee500ea097c25d80a508de01ac77182950f36023437a84a10e4a2b1c382406b805e0e6431581150d522bfc3a740438032000c1e280051db200ac01b8f610c562c4414f8f5e806f) (ReplayFast.packedGroup 4 0x84004806504ee3d04776805900f5001e03280068043000c034801904ee002401680cb002e18ac56790dc8033000c0348019000f00240038f288033000c07880090099001e0058065000e00360048f3e800f001c04b8007003e002403280031442048400e8019001a01b200cc003000e007c00e8277144204840168cd3007a0062008c0091e79001e00180690022295c0034011804600840038011002e2884004904d06be002c004808b22f20a5c7a340238042001c3578011002e2884004839b06be285c1748023022a009482c901120ae033c8294025800e000c524828f002e002408182071e85008e0018277002200b40038a49051e05e451080092316463c1eb90508043002c0048011209e000c5109189000e01f48c14007800e007e0048038800f0cec00b801100120194003800d018e019413b81e4800f04449379249000609dc0168327046629dc66983b503c208040038019033a026412f82710356059c12884b88023090c008401d84ee01a40f2400980120072008c02300810026005827700121c5408880111de600840058009003e3dac011c14d0d6a04b2010c3ab1db5007e00586e9000600240a7928514423db4121801f012e005c0128edb070e3d9a00fc00b0012004477982770e2a01747604011801609dc00480611e11))) (q (ReplayFast.packedGroup 3 0x21c005839b024e03ec0b2873302321dfc009828f09da3d2412f8245012a153c636816b029212ec3cc877b00520052005c00b001a001c000800302ee00640a792830222216c0ae8065000a03ac004804501fa45fc826807700360bcc02382d7007e009c8f684bb22f6097c3bd880302f5004e7ee8fdb022a3f5a000c00300d2004c0008003000a0034003801900123d242a782f3022202e403b880d10b633fc12580350951003600180690016003200cc0030042002403280070032007c04a801d024e3d1200cc01900461894354861307623bc439a8003000e00840028625000601bc14782a705722b445bb822a8047) (q (ReplayFast.packedGroup 1 0x3a000c00900ca3cf4003801700060064000815d00ca0014075800901da3b52003c00d000e000c0a79283017233fc08880190002057403280050012) (ReplayFast.packedGroup 0 0x180690022000c13b8001005a0064075803b01da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41275 : (runProg 6 (evenMask 217) (s41275,get4 s41275 0) p41275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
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
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h37 h50 h51 h57 h68 h69 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s41275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3436,(R Z7023 u119 119),(R u1 Z4 1)⟩,⟨Z1148,Z4509,Z1148,Z1148⟩,⟨Z1846,Z5530,Z1846,Z1846⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R Z6370 u37 37),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3635,Z7162,(R Z350 u69 69)⟩,⟨(R u74 Z1347 74),Z4816,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2041 48),Z5705,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2795,(R Z6619 u37 37),Z2795,Z2795⟩⟩,⟨⟨Z654,Z3828,Z7556,Z654⟩,⟨(R u85 Z1507 85),Z5139,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u75 Z2224 75),Z5834,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3030,(R (R Z6795 u4 4) u68 68),Z3030,Z3030⟩⟩,⟨⟨(R Z933 u81 81),Z4152,Z7748,(R Z933 u81 81)⟩,⟨(R u96 Z1652 96),Z5309,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z6030,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3179 u54 54),(R (R Z6883 u4 4) u68 68),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3489,Z7086,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1210 32),Z4629,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5572,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u113 Z2557 113),Z6424,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u74 Z497 74),Z3675,Z7416,(R u74 Z497 74)⟩,⟨Z1390,Z4900,Z1390,Z1390⟩,⟨Z2084,Z5738,Z2084,Z2084⟩,⟨(R Z2866 u54 54),Z6668,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z704 74),Z3864,(R Z7593 u119 119),(R u74 Z704 74)⟩,⟨(R u32 Z1535 32),Z5188,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),Z5860,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3050,(R (R (R Z6814 u4 4) u68 68) u119 119),Z3050,Z3050⟩⟩,⟨⟨(R Z983 u81 81),Z4231,Z7784,(R Z983 u81 81)⟩,⟨Z1723,Z5359,Z1723,Z1723⟩,⟨(R u112 Z2389 112),Z6080,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3234,Z6946,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z262,Z3528,Z7106,Z262⟩,⟨(R u96 Z1247 96),Z4697,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u118 Z1966 118),Z5616,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2659,Z6524,Z2659,Z2659⟩⟩,⟨⟨(R u75 Z545 75),Z3721,Z7486,(R u75 Z545 75)⟩,⟨(R u32 Z1414 32),Z5056,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2144,Z5767,Z2144,Z2144⟩,⟨Z2958,(R (R Z6724 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z768 75),Z3881,Z7617,(R u75 Z768 75)⟩,⟨(R u32 Z1578 32),Z5234,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2292,(R (R Z5956 u4 4) u68 68),Z2292,Z2292⟩,⟨Z3100,(R (R Z6842 u4 4) u68 68),Z3100,Z3100⟩⟩,⟨⟨Z1022,Z4293,Z7830,Z1022⟩,⟨Z1761,Z5393,Z1761,Z1761⟩,⟨(R u112 Z2431 112),Z6132,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6968,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z308,Z3572,Z7142,Z308⟩,⟨Z1309,Z4763,Z1309,Z1309⟩,⟨Z2010,Z5684,Z2010,Z2010⟩,⟨(R u118 Z2773 118),Z6568,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3774,(R Z7527 u119 119),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1452 96),Z5072,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2178 74),Z5801,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2995,(R (R Z6745 u4 4) u68 68),Z2995,Z2995⟩⟩,⟨⟨(R Z905 u50 50),Z4029,(R Z7711 u37 37),(R Z905 u50 50)⟩,⟨(R u32 Z1628 32),Z5272,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2334,(R (R (R Z5999 u4 4) u37 37) u68 68),Z2334,Z2334⟩,⟨(R Z3127 u57 57),(R (R (R Z6861 u4 4) u37 37) u68 68),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1095,Z4399,Z1095,Z1095⟩,⟨Z1809,Z5415,Z1809,Z1809⟩,⟨(R u112 Z2472 112),Z6314,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3333,(R Z7001 u37 37),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3446,Z7034,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z1169 u21 21),Z4533,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨(R u113 Z2512 113),(R Z6388 u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z357,Z3642,Z7398,Z357⟩,⟨(R u74 Z1352 74),Z4824,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2050 48),Z5713,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2802,Z6630,Z2802,Z2802⟩⟩,⟨⟨(R Z668 u69 69),Z3832,Z7566,(R Z668 u69 69)⟩,⟨(R u85 Z1512 85),Z5145,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2229,Z5844,Z2229,Z2229⟩,⟨Z3034,(R (R Z6799 u4 4) u68 68),Z3034,Z3034⟩⟩,⟨⟨(R Z958 u51 51),Z4168,Z7753,(R Z958 u51 51)⟩,⟨(R u96 Z1656 96),Z5332,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z6046,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3184 u54 54),Z6891,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R Z7091 u119 119),(R u65 Z126 65)⟩,⟨(R u32 Z1218 32),Z4644,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5577,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u74 Z501 74),Z3683,Z7438,(R u74 Z501 74)⟩,⟨Z1397,Z4910,Z1397,Z1397⟩,⟨(R (R Z2109 u9 9) u57 57),Z5743,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u113 Z2921 113),(R Z6700 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z3868,(R Z7597 u37 37),Z724⟩,⟨(R u96 Z1549 96),Z5197,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),Z5864,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3055,(R (R Z6829 u4 4) u68 68),Z3055,Z3055⟩⟩,⟨⟨(R Z988 u81 81),Z4239,(R (R Z7799 u37 37) u119 119),(R Z988 u81 81)⟩,⟨(R Z1737 u50 50),Z5365,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2403 48),Z6093,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3250,(R Z6951 u37 37),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z285,Z3538,Z7122,Z285⟩,⟨(R (R Z1278 u9 9) u57 57),Z4708,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u118 Z1970 118),Z5649,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2672,Z6535,Z2672,Z2672⟩⟩,⟨⟨(R u75 Z555 75),Z3758,(R Z7493 u37 37),(R u75 Z555 75)⟩,⟨(R u32 Z1424 32),Z5060,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2159 u10 10),Z5774,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6729 u4 4) u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3977,Z7688,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5255,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2307,(R (R Z5974 u4 4) u68 68),Z2307,Z2307⟩,⟨Z3105,(R (R Z6847 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R Z1036 u68 68),Z4333,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1770,Z5399,Z1770,Z1770⟩,⟨(R u112 Z2435 112),(R Z6140 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3318,Z6983,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3578,(R (R Z7148 u37 37) u119 119),(R Z323 u3 3)⟩,⟨Z1325,Z4771,Z1325,Z1325⟩,⟨Z2021,Z5690,Z2021,Z2021⟩,⟨(R u118 Z2777 118),Z6574,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u75 Z601 75),Z3800,Z7532,(R u75 Z601 75)⟩,⟨Z1466,Z5091,Z1466,Z1466⟩,⟨(R u74 Z2182 74),Z5820,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2999,(R (R Z6780 u4 4) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z920,Z4059,(R Z7733 u37 37),Z920⟩,⟨(R u32 Z1636 32),Z5287,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,(R (R Z6006 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3138,(R (R Z6866 u4 4) u68 68),Z3138,Z3138⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4411,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1814,Z5505,Z1814,Z1814⟩,⟨(R u112 Z2476 112),Z6324,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3341,Z7007,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3455,Z7072,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u85 Z1185 85),Z4575,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1867 u68 68),Z5561,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6400,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z382,Z3649,Z7405,Z382⟩,⟨Z1362,Z4854,Z1362,Z1362⟩,⟨(R u112 Z2065 112),Z5727,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2810 u51 51),Z6642,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z679,Z3849,Z7581,Z679⟩,⟨(R u32 Z1521 32),Z5160,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2233 75),Z5851,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3042,(R (R Z6804 u4 4) u68 68),Z3042,Z3042⟩⟩,⟨⟨Z967,Z4187,(R Z7765 u119 119),Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5336,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2375 112),Z6060,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3201 118),Z6895,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3503,Z7097,(R u65 Z130 65)⟩,⟨(R u96 Z1232 96),Z4671,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1954,Z5581,Z1954,Z1954⟩,⟨(R Z2626 u119 119),Z6500,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u74 Z505 74),Z3701,(R Z7445 u37 37),(R u74 Z505 74)⟩,⟨Z1401,Z4932,Z1401,Z1401⟩,⟨Z2130,Z5747,Z2130,Z2130⟩,⟨(R u113 Z2930 113),(R (R Z6713 u4 4) u68 68),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z747 u11 11),Z3873,Z7603,(R Z747 u11 11)⟩,⟨(R u96 Z1559 96),Z5217,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),Z5869,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3075,(R (R Z6833 u4 4) u68 68),Z3075,Z3075⟩⟩,⟨⟨Z993,Z4255,(R Z7805 u37 37),Z993⟩,⟨Z1752,Z5372,Z1752,Z1752⟩,⟨(R u48 Z2407 48),Z6110,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3261 u119 119),Z6957,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z292,Z3553,Z7131,Z292⟩,⟨Z1287,Z4720,Z1287,Z1287⟩,⟨Z1995,Z5661,Z1995,Z1995⟩,⟨Z2676,Z6542,Z2676,Z2676⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3762,Z7499,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5064,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2166 74),Z5778,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2984,(R (R Z6735 u4 4) u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3989,(R Z7697 u37 37),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5262,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R Z2319 u37 37),(R (R Z5986 u4 4) u68 68),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3113,(R (R (R Z6852 u4 4) u68 68) u119 119),Z3113,Z3113⟩⟩,⟨⟨(R Z1040 u68 68),Z4364,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5405,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2457 48),Z6160,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3322,Z6992,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z333,Z3615,Z7152,Z333⟩,⟨(R u74 Z1336 74),Z4778,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R Z2027 u119 119),Z5696,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6592,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z628,Z3820,(R Z7540 u37 37),Z628⟩,⟨Z1482,Z5104,Z1482,Z1482⟩,⟨Z2210,Z5826,Z2210,Z2210⟩,⟨Z3018,(R (R (R Z6785 u4 4) u37 37) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z924,Z4123,Z7739,Z924⟩,⟨(R u96 Z1644 96),Z5293,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2343,(R (R Z6018 u4 4) u68 68),Z2343,Z2343⟩,⟨(R Z3152 u117 117),(R (R Z6871 u4 4) u68 68),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u85 Z1126 85),Z4449,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1819,Z5514,Z1819,Z1819⟩,⟨(R u112 Z2480 112),Z6348,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3393,(R (R Z7012 u37 37) u119 119),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3462,Z7080,(R u1 Z45 1)⟩,⟨Z1201,Z4617,Z1201,Z1201⟩,⟨Z1899,Z5565,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6412,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z403,Z3656,Z7412,Z403⟩,⟨(R Z1381 u11 11),Z4877,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u112 Z2073 112),Z5733,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2846,Z6650,Z2846,Z2846⟩⟩,⟨⟨(R Z694 u10 10),Z3859,Z7587,(R Z694 u10 10)⟩,⟨(R u32 Z1531 32),Z5183,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),Z5855,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3046,(R (R Z6809 u4 4) u68 68),Z3046,Z3046⟩⟩,⟨⟨Z972,Z4212,(R Z7773 u37 37),Z972⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5340,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2385 112),(R Z6070 u37 37),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3211,Z6936,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z247,Z3510,Z7101,Z247⟩,⟨(R u96 Z1241 96),Z4683,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u118 Z1958 118),Z5586,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2647,(R Z6504 u37 37),Z2647,Z2647⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3708,Z7455,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1405 75),Z5020,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2135 u73 73),Z5760,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2937 113),(R (R Z6720 u4 4) u68 68),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 Z762 75),Z3877,(R Z7610 u37 37),(R u75 Z762 75)⟩,⟨(R u32 Z1574 32),Z5229,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2281 112),Z5879,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3082,(R (R Z6838 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨(R Z1015 u4 4),Z4279,(R Z7815 u37 37),(R Z1015 u4 4)⟩,⟨Z1756,Z5380,Z1756,Z1756⟩,⟨(R u48 Z2411 48),Z6120,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6962,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3560,Z7136,(R Z296 u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z4750,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2001 u37 37),Z5680,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2680,(R Z6556 u119 119),Z2680,Z2680⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3767,(R Z7514 u37 37),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5068,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2171 74),Z5784,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2990,(R (R (R Z6740 u4 4) u37 37) u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4013,(R Z7705 u37 37),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1606 96),Z5266,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,(R (R Z5994 u4 4) u68 68),Z2329,Z2329⟩,⟨Z3120,(R (R (R Z6856 u4 4) u37 37) u68 68),Z3120,Z3120⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4387,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1798,Z5411,Z1798,Z1798⟩,⟨(R u48 Z2465 48),Z6296,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3326,(R Z6997 u119 119),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z346,Z3619,Z7157,Z346⟩,⟨Z1340,Z4782,Z1340,Z1340⟩,⟨(R u48 Z2032 48),Z5701,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6604 u37 37),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z643 u9 9),Z3824,(R Z7545 u37 37),(R Z643 u9 9)⟩,⟨(R u85 Z1500 85),Z5132,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2217,Z5830,Z2217,Z2217⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6790 u4 4) u68 68),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z929,Z4132,(R (R Z7744 u37 37) u119 119),Z929⟩,⟨(R u96 Z1648 96),Z5304,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2347,(R (R Z6025 u4 4) u68 68),Z2347,Z2347⟩,⟨(R Z3157 u117 117),(R (R (R Z6879 u4 4) u68 68) u119 119),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z4493,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1839,Z5525,Z1839,Z1839⟩,⟨(R u112 Z2484 112),Z6360,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3399,Z7016,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3437,Z7024,(R u1 Z7 1)⟩,⟨Z1154,Z4511,Z1154,Z1154⟩,⟨Z1847,Z5531,Z1847,Z1847⟩,⟨(R u113 Z2506 113),(R Z6372 u37 37),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3637,(R Z7167 u119 119),(R Z352 u69 69)⟩,⟨Z1348,Z4820,Z1348,Z1348⟩,⟨(R u48 Z2044 48),Z5706,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2796,(R Z6620 u37 37),Z2796,Z2796⟩⟩,⟨⟨Z660,Z3829,(R Z7561 u119 119),Z660⟩,⟨(R u85 Z1509 85),Z5140,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u75 Z2225 75),Z5836,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3031,(R (R Z6796 u4 4) u68 68),Z3031,Z3031⟩⟩,⟨⟨(R Z934 u81 81),Z4153,(R Z7750 u119 119),(R Z934 u81 81)⟩,⟨(R u96 Z1653 96),Z5311,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z6032,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3180 u54 54),Z6887,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3491,(R Z7087 u37 37),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1212 32),Z4632,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1924,Z5573,Z1924,Z1924⟩,⟨(R u113 Z2558 113),Z6428,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3677,Z7420,(R u74 Z498 74)⟩,⟨(R u75 Z1394 75),Z4902,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2105 u9 9),Z5740,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R u118 Z2878 118),Z6672,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u74 Z714 74),Z3865,Z7594,(R u74 Z714 74)⟩,⟨(R u96 Z1546 96),Z5189,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),Z5861,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3051,(R (R Z6815 u4 4) u68 68),Z3051,Z3051⟩⟩,⟨⟨(R Z984 u81 81),Z4233,Z7794,(R Z984 u81 81)⟩,⟨(R Z1733 u50 50),Z5360,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2390 112),(R Z6088 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3235,Z6948,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z263,Z3533,Z7118,Z263⟩,⟨Z1254,Z4701,Z1254,Z1254⟩,⟨(R u118 Z1967 118),Z5624,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2661,Z6528,Z2661,Z2661⟩⟩,⟨⟨(R u75 Z546 75),Z3724,Z7490,(R u75 Z546 75)⟩,⟨(R u32 Z1418 32),Z5057,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2150,Z5770,Z2150,Z2150⟩,⟨Z2959,(R (R Z6725 u4 4) u68 68),Z2959,Z2959⟩⟩,⟨⟨Z774,Z3884,(R Z7627 u119 119),Z774⟩,⟨(R u32 Z1579 32),Z5242,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,(R (R Z5958 u4 4) u68 68),Z2295,Z2295⟩,⟨Z3101,(R (R (R Z6844 u4 4) u68 68) u119 119),Z3101,Z3101⟩⟩,⟨⟨Z1024,Z4299,(R Z7837 u119 119),Z1024⟩,⟨Z1762,Z5394,Z1762,Z1762⟩,⟨(R u112 Z2432 112),Z6134,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6969,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z309,Z3574,Z7143,Z309⟩,⟨Z1312,Z4767,Z1312,Z1312⟩,⟨Z2014,Z5685,Z2014,Z2014⟩,⟨(R u118 Z2774 118),(R Z6569 u37 37),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3793,Z7529,(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1456 96),Z5077,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z5813,Z2179,Z2179⟩,⟨Z2996,(R (R Z6746 u4 4) u68 68),Z2996,Z2996⟩⟩,⟨⟨(R Z906 u50 50),Z4044,Z7712,(R Z906 u50 50)⟩,⟨(R u32 Z1629 32),Z5274,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2335,(R (R (R Z6000 u4 4) u37 37) u68 68),Z2335,Z2335⟩,⟨(R Z3130 u57 57),(R (R (R Z6862 u4 4) u37 37) u68 68),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1112,Z4401,Z1112,Z1112⟩,⟨Z1810,Z5416,Z1810,Z1810⟩,⟨(R u112 Z2473 112),Z6316,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3335,Z7002,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,Z7068,(R u65 Z19 65)⟩,⟨(R Z1170 u21 21),Z4536,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1858,Z5547,Z1858,Z1858⟩,⟨(R u113 Z2513 113),Z6392,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z377,Z3644,Z7401,Z377⟩,⟨(R u74 Z1353 74),Z4825,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2058 112),Z5714,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,Z6632,Z2807,Z2807⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3842,Z7578,(R (R Z669 u69 69) u73 73)⟩,⟨Z1515,Z5146,Z1515,Z1515⟩,⟨(R u75 Z2230 75),Z5846,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3035,(R (R Z6800 u4 4) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4169,(R Z7755 u119 119),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5333,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z6048,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u118 Z3189 118),Z6892,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,Z7092,(R u65 Z127 65)⟩,⟨(R u32 Z1219 32),Z4645,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5578,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u113 Z2615 113),Z6448,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u74 Z502 74),Z3686,Z7441,(R u74 Z502 74)⟩,⟨(R u75 Z1398 75),Z4916,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2110,Z5744,Z2110,Z2110⟩,⟨(R u113 Z2924 113),Z6704,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z738,Z3869,Z7598,Z738⟩,⟨(R u96 Z1556 96),Z5203,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),Z5865,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3056,(R (R Z6830 u4 4) u68 68),Z3056,Z3056⟩⟩,⟨⟨Z989,Z4243,(R Z7800 u37 37),Z989⟩,⟨Z1749,Z5368,Z1749,Z1749⟩,⟨(R u48 Z2404 48),Z6094,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3258 u119 119),Z6953,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z286,Z3539,Z7128,Z286⟩,⟨(R (R Z1279 u9 9) u57 57),Z4711,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z1972,Z5651,Z1972,Z1972⟩,⟨Z2673,Z6536,Z2673,Z2673⟩⟩,⟨⟨(R u75 Z556 75),Z3759,Z7494,(R u75 Z556 75)⟩,⟨(R u32 Z1425 32),Z5061,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u10 10),Z5775,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6730 u4 4) u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3981,(R Z7689 u37 37),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5258,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2308,(R (R Z5976 u4 4) u68 68),Z2308,Z2308⟩,⟨Z3107,(R (R (R Z6848 u4 4) u37 37) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z1037,Z4339,Z1037,Z1037⟩,⟨(R Z1786 u51 51),Z5400,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2436 112),Z6144,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3319,(R Z6984 u37 37),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3591,(R Z7149 u37 37),(R Z326 u3 3)⟩,⟨(R Z1328 u10 10),Z4772,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2024 u119 119),Z5692,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2778 118),Z6576,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z618,Z3806,Z7536,Z618⟩,⟨Z1473,Z5092,Z1473,Z1473⟩,⟨Z2183,Z5823,Z2183,Z2183⟩,⟨Z3005,(R (R Z6782 u4 4) u68 68),Z3005,Z3005⟩⟩,⟨⟨Z921,Z4091,Z7734,Z921⟩,⟨(R u32 Z1638 32),Z5288,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2340,(R (R Z6008 u4 4) u68 68),Z2340,Z2340⟩,⟨Z3141,(R (R Z6867 u4 4) u68 68),Z3141,Z3141⟩⟩,⟨⟨(R u85 Z1122 85),Z4415,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1815,Z5507,Z1815,Z1815⟩,⟨(R u112 Z2477 112),Z6328,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3385,Z7008,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3456,Z7073,Z35⟩,⟨(R u85 Z1186 85),Z4579,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1868 u68 68),Z5562,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2550 113),Z6406,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z383,Z3651,Z7408,Z383⟩,⟨Z1369,Z4859,Z1369,Z1369⟩,⟨(R u112 Z2067 112),Z5729,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2812 u51 51),Z6644,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z680,Z3852,(R Z7584 u119 119),Z680⟩,⟨(R u32 Z1522 32),Z5167,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2235 75),Z5852,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3043,(R (R Z6805 u4 4) u68 68),Z3043,Z3043⟩⟩,⟨⟨Z968,Z4191,(R Z7769 u37 37),Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5337,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2376 112),Z6066,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u118 Z3202 118),Z6898,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3505,Z7098,(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z4673,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1955,Z5582,Z1955,Z1955⟩,⟨Z2628,(R Z6501 u37 37),Z2628,Z2628⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3703,(R Z7449 u119 119),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u75 Z1402 75),Z4971,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R Z2131 u73 73),Z5751,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2933 113),(R (R Z6716 u4 4) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z748,Z3874,(R Z7605 u37 37),Z748⟩,⟨(R u96 Z1560 96),Z5224,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),Z5870,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,(R (R (R Z6835 u4 4) u68 68) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R Z1010 u4 4),Z4259,(R Z7806 u37 37),(R Z1010 u4 4)⟩,⟨Z1753,Z5374,Z1753,Z1753⟩,⟨(R u48 Z2408 48),Z6112,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3262 u119 119),Z6958,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z293,Z3555,(R Z7133 u119 119),Z293⟩,⟨Z1293,Z4725,Z1293,Z1293⟩,⟨Z1996,Z5668,Z1996,Z1996⟩,⟨Z2677,Z6543,Z2677,Z2677⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3763,Z7500,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5065,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,Z5779,Z2167,Z2167⟩,⟨Z2985,(R (R Z6737 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z3993,Z7698,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5263,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,(R (R Z5988 u4 4) u68 68),Z2326,Z2326⟩,⟨Z3114,(R (R Z6853 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R Z1041 u68 68),Z4375,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5407,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2458 48),Z6161,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3323,(R Z6993 u37 37),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z336,Z3616,(R Z7154 u119 119),Z336⟩,⟨Z1337,Z4779,Z1337,Z1337⟩,⟨(R Z2028 u119 119),Z5697,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6596,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z633,Z3821,(R (R Z7542 u37 37) u119 119),Z633⟩,⟨Z1485,Z5110,Z1485,Z1485⟩,⟨(R Z2211 u11 11),Z5827,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6786 u4 4) u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z925,Z4124,Z7740,Z925⟩,⟨(R u96 Z1645 96),Z5297,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2344,(R (R Z6020 u4 4) u68 68),Z2344,Z2344⟩,⟨(R Z3153 u117 117),(R (R Z6872 u4 4) u68 68),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R u85 Z1127 85),Z4467,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1820,Z5520,Z1820,Z1820⟩,⟨(R u112 Z2481 112),Z6350,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3394,(R Z7013 u37 37),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3465,Z7081,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u32 Z1203 32),Z4619,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1919 u69 69),Z5569,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6414,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z404 u68 68),Z3658,Z7413,(R Z404 u68 68)⟩,⟨Z1382,Z4880,Z1382,Z1382⟩,⟨(R u112 Z2074 112),Z5735,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2847,Z6652,Z2847,Z2847⟩⟩,⟨⟨(R Z697 u10 10),Z3860,Z7588,(R Z697 u10 10)⟩,⟨(R u32 Z1532 32),Z5184,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),Z5856,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3047,(R (R (R Z6810 u4 4) u37 37) u68 68),Z3047,Z3047⟩⟩,⟨⟨Z979,Z4215,(R Z7774 u37 37),Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5345,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2386 112),(R Z6071 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3222,Z6937,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z257,Z3512,(R Z7103 u119 119),Z257⟩,⟨(R u96 Z1242 96),Z4688,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1959,Z5597,Z1959,Z1959⟩,⟨Z2648,Z6508,Z2648,Z2648⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3710,Z7458,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u75 Z1406 75),Z5041,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨(R u113 Z2939 113),(R (R Z6721 u4 4) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 Z763 75),Z3878,(R Z7611 u37 37),(R u75 Z763 75)⟩,⟨(R u32 Z1575 32),Z5231,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2285 112),(R Z5938 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3093,(R (R Z6839 u4 4) u68 68),Z3093,Z3093⟩⟩,⟨⟨Z1016,Z4283,(R Z7819 u119 119),Z1016⟩,⟨Z1757,Z5381,Z1757,Z1757⟩,⟨(R u112 Z2428 112),Z6126,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6963 u37 37),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3561,(R Z7137 u37 37),(R Z297 u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z4751,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2002,Z5681,Z2002,Z2002⟩,⟨(R u49 Z2692 49),Z6560,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z565,Z3769,Z7522,Z565⟩,⟨(R u96 Z1446 96),Z5069,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2172 74),Z5785,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2991,(R (R Z6741 u4 4) u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4017,(R Z7706 u37 37),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1607 96),Z5267,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2330,(R (R Z5996 u4 4) u68 68),Z2330,Z2330⟩,⟨Z3121,(R (R (R Z6857 u4 4) u37 37) u68 68),Z3121,Z3121⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4389,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1799,Z5412,Z1799,Z1799⟩,⟨(R u48 Z2466 48),Z6300,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3327,Z6998,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3620,(R Z7159 u119 119),(R Z347 u69 69)⟩,⟨(R u74 Z1341 74),Z4783,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2035 48),Z5702,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2789,(R Z6608 u37 37),Z2789,Z2789⟩⟩,⟨⟨(R Z644 u9 9),Z3825,(R Z7548 u119 119),(R Z644 u9 9)⟩,⟨(R u85 Z1501 85),Z5133,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2218,Z5831,Z2218,Z2218⟩,⟨Z3026,(R (R Z6791 u4 4) u68 68),Z3026,Z3026⟩⟩,⟨⟨(R Z930 u81 81),Z4135,(R Z7745 u37 37),(R Z930 u81 81)⟩,⟨(R u96 Z1649 96),Z5305,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2348,(R (R Z6026 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3158,(R (R (R Z6880 u4 4) u68 68) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z4499,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z1843 u4 4),Z5526,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2485 112),Z6362,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3432,(R Z7018 u119 119),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3439,Z7026,(R u1 Z13 1)⟩,⟨Z1165,Z4512,Z1165,Z1165⟩,⟨Z1850,Z5534,Z1850,Z1850⟩,⟨(R u113 Z2508 113),Z6376,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z353,Z3639,Z7170,Z353⟩,⟨(R u74 Z1349 74),Z4822,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2045 48),Z5707,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2797,(R Z6624 u37 37),Z2797,Z2797⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3830,(R Z7562 u119 119),(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1510 85),Z5143,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2226,Z5837,Z2226,Z2226⟩,⟨Z3032,(R (R Z6797 u4 4) u68 68),Z3032,Z3032⟩⟩,⟨⟨Z936,Z4159,Z7751,Z936⟩,⟨(R u96 Z1654 96),Z5312,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z6042,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3181,Z6888,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3493,Z7088,(R u65 Z71 65)⟩,⟨(R u32 Z1215 32),Z4633,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1937,Z5574,Z1937,Z1937⟩,⟨(R u113 Z2603 113),(R Z6436 u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3679,Z7434,(R u74 Z499 74)⟩,⟨Z1395,Z4903,Z1395,Z1395⟩,⟨(R (R Z2107 u9 9) u57 57),Z5741,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u118 Z2879 118),(R Z6692 u119 119),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u74 Z715 74),Z3866,Z7595,(R u74 Z715 74)⟩,⟨(R u96 Z1547 96),Z5191,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z5862,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3052,(R (R Z6816 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨(R Z985 u81 81),Z4236,Z7795,(R Z985 u81 81)⟩,⟨(R Z1735 u50 50),Z5362,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2401,Z6089,Z2401,Z2401⟩,⟨Z3236,Z6949,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z267,Z3534,(R Z7120 u37 37),Z267⟩,⟨Z1255,Z4705,Z1255,Z1255⟩,⟨Z1968,Z5635,Z1968,Z1968⟩,⟨Z2664,Z6532,Z2664,Z2664⟩⟩,⟨⟨(R u75 Z547 75),Z3735,Z7491,(R u75 Z547 75)⟩,⟨(R u32 Z1419 32),Z5058,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2157,Z5771,Z2157,Z2157⟩,⟨Z2962,(R (R (R Z6727 u4 4) u68 68) u119 119),Z2962,Z2962⟩⟩,⟨⟨Z777,Z3886,(R Z7628 u119 119),Z777⟩,⟨(R u32 Z1580 32),Z5247,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R (R Z5960 u4 4) u68 68),Z2302,Z2302⟩,⟨Z3103,(R (R Z6845 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨Z1028,Z4303,Z7840,Z1028⟩,⟨Z1763,Z5395,Z1763,Z1763⟩,⟨(R u112 Z2433 112),Z6136,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6970,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z310,Z3575,(R Z7145 u37 37),Z310⟩,⟨Z1316,Z4768,Z1316,Z1316⟩,⟨Z2016,Z5686,Z2016,Z2016⟩,⟨(R u118 Z2775 118),(R Z6571 u37 37),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3794,Z7530,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1457 96),Z5083,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2180 74),Z5815,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2997,(R (R Z6747 u4 4) u68 68),Z2997,Z2997⟩⟩,⟨⟨(R Z907 u50 50),Z4045,(R Z7714 u119 119),(R Z907 u50 50)⟩,⟨(R u32 Z1632 32),Z5280,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2336,(R (R Z6002 u4 4) u68 68),Z2336,Z2336⟩,⟨(R Z3131 u57 57),(R (R Z6863 u4 4) u68 68),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z1116 u21 21),Z4405,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1812,Z5417,Z1812,Z1812⟩,⟨(R u112 Z2474 112),(R Z6318 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3337,(R Z7005 u119 119),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3449,Z7069,(R u65 Z23 65)⟩,⟨(R u85 Z1175 85),Z4559,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1865,Z5548,Z1865,Z1865⟩,⟨(R u113 Z2518 113),Z6396,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3645,Z7402,(R Z378 u4 4)⟩,⟨Z1355,Z4846,Z1355,Z1355⟩,⟨(R u112 Z2061 112),Z5720,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2808 u51 51),(R Z6638 u119 119),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3847,Z7579,(R (R Z670 u69 69) u73 73)⟩,⟨Z1519,Z5147,Z1519,Z1519⟩,⟨(R u75 Z2231 75),Z5847,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3037,(R (R (R Z6802 u4 4) u68 68) u119 119),Z3037,Z3037⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4172,Z7757,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1658 96),Z5334,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z6050,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3190,(R Z6893 u37 37),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3500,Z7093,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1221 32),Z4648,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1951,Z5579,Z1951,Z1951⟩,⟨(R u113 Z2616 113),Z6496,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 Z503 74),Z3697,Z7442,(R u74 Z503 74)⟩,⟨Z1399,Z4920,Z1399,Z1399⟩,⟨Z2115,Z5745,Z2115,Z2115⟩,⟨(R u113 Z2927 113),Z6708,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z739,Z3870,(R Z7601 u119 119),Z739⟩,⟨(R u96 Z1557 96),Z5205,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),Z5867,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3068,(R (R (R Z6831 u4 4) u37 37) u68 68),Z3068,Z3068⟩⟩,⟨⟨Z990,Z4249,(R Z7801 u37 37),Z990⟩,⟨Z1750,Z5369,Z1750,Z1750⟩,⟨(R u48 Z2405 48),Z6096,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R Z3259 u119 119),(R Z6955 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z288,Z3540,(R Z7129 u37 37),Z288⟩,⟨(R (R Z1280 u9 9) u57 57),Z4717,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z1977,Z5652,Z1977,Z1977⟩,⟨Z2674,(R Z6540 u37 37),Z2674,Z2674⟩⟩,⟨⟨(R u75 Z557 75),Z3760,(R Z7497 u119 119),(R u75 Z557 75)⟩,⟨(R u32 Z1426 32),Z5062,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2164,Z5776,Z2164,Z2164⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6733 u4 4) u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3983,Z7690,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5259,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,(R (R Z5978 u4 4) u68 68),Z2311,Z2311⟩,⟨Z3108,(R (R Z6849 u4 4) u68 68),Z3108,Z3108⟩⟩,⟨⟨(R Z1038 u68 68),Z4348,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1787 u3 3),Z5401,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2437 112),Z6148,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3320,Z6985,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z331,Z3613,(R Z7150 u37 37),Z331⟩,⟨(R Z1330 u10 10),Z4773,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2025,Z5694,Z2025,Z2025⟩,⟨(R u118 Z2779 118),Z6580,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z621,Z3808,Z7537,Z621⟩,⟨Z1476,Z5097,Z1476,Z1476⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨Z3006,(R (R Z6783 u4 4) u68 68),Z3006,Z3006⟩⟩,⟨⟨Z922,Z4101,Z7735,Z922⟩,⟨(R u32 Z1642 32),Z5289,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2341,(R (R (R Z6014 u4 4) u68 68) u119 119),Z2341,Z2341⟩,⟨Z3147,(R (R Z6868 u4 4) u68 68),Z3147,Z3147⟩⟩,⟨⟨(R u85 Z1124 85),Z4417,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1817,Z5509,Z1817,Z1817⟩,⟨(R u112 Z2478 112),(R Z6336 u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3388,(R Z7009 u37 37),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3458,Z7076,(R u1 Z41 1)⟩,⟨(R u85 Z1188 85),Z4587,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1869 u68 68),Z5563,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2551 113),Z6408,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z389,Z3653,Z7409,Z389⟩,⟨Z1375,Z4860,Z1375,Z1375⟩,⟨(R u112 Z2070 112),Z5730,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2813 u51 51),Z6646,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z692 u10 10),Z3854,Z7585,(R Z692 u10 10)⟩,⟨(R u32 Z1523 32),Z5173,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,Z5853,Z2236,Z2236⟩,⟨Z3044,(R (R Z6807 u4 4) u68 68),Z3044,Z3044⟩⟩,⟨⟨Z969,Z4197,(R Z7770 u37 37),Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5338,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2377 112),Z6068,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3203,Z6932,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3506,(R Z7099 u37 37),(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),Z4676,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1956 118),Z5584,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2645,(R Z6502 u37 37),Z2645,Z2645⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3704,Z7451,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1403 75),Z5001,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2133 u73 73),Z5752,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2934 113),(R (R Z6717 u4 4) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z749 u11 11),Z3875,(R (R Z7608 u37 37) u119 119),(R Z749 u11 11)⟩,⟨Z1572,Z5225,Z1572,Z1572⟩,⟨(R u112 Z2279 112),Z5871,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,(R (R Z6836 u4 4) u68 68),Z3080,Z3080⟩⟩,⟨⟨Z1011,Z4275,(R (R Z7812 u37 37) u119 119),Z1011⟩,⟨Z1754,Z5376,Z1754,Z1754⟩,⟨(R u48 Z2409 48),Z6116,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3264,Z6960,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3557,Z7134,(R Z294 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4727,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1997,Z5669,Z1997,Z1997⟩,⟨Z2678,Z6544,Z2678,Z2678⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3764,Z7512,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5066,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2169 74),Z5780,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2988,(R (R Z6738 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3995,Z7702,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5264,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,(R (R Z5990 u4 4) u68 68),Z2327,Z2327⟩,⟨Z3115,(R (R Z6854 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R u85 Z1070 85),Z4379,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1796,Z5408,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6164,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3324,Z6994,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z344,Z3617,Z7155,Z344⟩,⟨Z1338,Z4780,Z1338,Z1338⟩,⟨(R Z2029 u119 119),Z5698,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6600,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z634,Z3822,(R Z7543 u37 37),Z634⟩,⟨(R Z1487 u21 21),Z5122,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R Z2212 u11 11),Z5828,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6787 u4 4) u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z926,Z4127,(R Z7741 u37 37),Z926⟩,⟨(R u96 Z1646 96),Z5298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2345,(R (R Z6022 u4 4) u68 68),Z2345,Z2345⟩,⟨(R Z3155 u117 117),(R (R Z6873 u4 4) u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z4481,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1821,Z5522,Z1821,Z1821⟩,⟨(R u112 Z2482 112),Z6352,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3395,(R Z7014 u37 37),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3467,Z7082,(R u65 Z67 65)⟩,⟨(R u32 Z1206 32),Z4625,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5570,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6416,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z405 u68 68),Z3672,Z7414,(R Z405 u68 68)⟩,⟨Z1388,Z4882,Z1388,Z1388⟩,⟨(R u112 Z2076 112),Z5736,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2864 u54 54),(R Z6660 u119 119),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 Z702 74),Z3861,(R Z7589 u37 37),(R u74 Z702 74)⟩,⟨(R u32 Z1533 32),Z5185,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),Z5857,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3048,(R (R Z6811 u4 4) u68 68),Z3048,Z3048⟩⟩,⟨⟨Z980,Z4221,(R Z7775 u37 37),Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5353,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2387 112),(R Z6072 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3225,Z6940,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z259,Z3514,Z7104,Z259⟩,⟨(R u96 Z1244 96),Z4691,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u118 Z1960 118),Z5603,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6512,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u75 Z543 75),Z3716,Z7459,(R u75 Z543 75)⟩,⟨Z1408,Z5053,Z1408,Z1408⟩,⟨Z2138,Z5765,Z2138,Z2138⟩,⟨Z2942,(R (R Z6722 u4 4) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z765,Z3879,(R Z7614 u119 119),Z765⟩,⟨(R u32 Z1576 32),Z5232,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2286 112),Z5951,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3094,(R (R (R Z6840 u4 4) u37 37) u68 68),Z3094,Z3094⟩⟩,⟨⟨Z1017,Z4287,Z7821,Z1017⟩,⟨Z1759,Z5387,Z1759,Z1759⟩,⟨(R u112 Z2429 112),Z6128,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6964,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3564,Z7138,(R Z298 u69 69)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4757,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2004,Z5682,Z2004,Z2004⟩,⟨(R (R (R Z2705 u21 21) u37 37) u54 54),Z6562,(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R (R Z2705 u21 21) u37 37) u54 54)⟩⟩,⟨⟨(R (R (R Z586 u4 4) u10 10) u11 11),Z3771,(R Z7523 u37 37),(R (R (R Z586 u4 4) u10 10) u11 11)⟩,⟨(R u96 Z1450 96),Z5070,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2176,Z5787,Z2176,Z2176⟩,⟨Z2993,(R (R Z6742 u4 4) u68 68),Z2993,Z2993⟩⟩,⟨⟨Z883,Z4019,(R (R Z7708 u37 37) u119 119),Z883⟩,⟨(R u96 Z1608 96),Z5268,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2332,(R (R (R Z5997 u4 4) u37 37) u68 68),Z2332,Z2332⟩,⟨Z3125,(R (R (R (R Z6859 u4 4) u37 37) u68 68) u119 119),Z3125,Z3125⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4391,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1801,Z5413,Z1801,Z1801⟩,⟨(R u48 Z2468 48),Z6308,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3328,Z6999,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3632,Z7160,(R Z348 u69 69)⟩,⟨Z1342,Z4796,Z1342,Z1342⟩,⟨(R u48 Z2038 48),Z5703,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2790,(R (R Z6616 u37 37) u119 119),Z2790,Z2790⟩⟩,⟨⟨Z647,Z3826,(R Z7553 u119 119),Z647⟩,⟨(R u85 Z1503 85),Z5137,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u75 Z2219 75),Z5832,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3028,(R (R Z6792 u4 4) u68 68),Z3028,Z3028⟩⟩,⟨⟨(R Z931 u81 81),Z4147,(R Z7746 u37 37),(R Z931 u81 81)⟩,⟨(R u96 Z1650 96),Z5306,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),(R (R Z6027 u4 4) u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3164,(R (R Z6881 u4 4) u68 68),Z3164,Z3164⟩⟩,⟨⟨(R u118 Z1134 118),Z4503,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1844 u4 4),Z5528,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2487 112),Z6364,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3433,Z7019,Z3433,Z3433⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3445,(R Z7032 u119 119),(R u1 Z14 1)⟩,⟨Z1167,Z4519,Z1167,Z1167⟩,⟨Z1852,Z5541,Z1852,Z1852⟩,⟨(R u113 Z2509 113),Z6380,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z356,Z3641,Z7171,Z356⟩,⟨(R u74 Z1350 74),Z4823,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2048 48),Z5712,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2801,(R Z6628 u37 37),Z2801,Z2801⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3831,Z7565,(R (R Z666 u69 69) u73 73)⟩,⟨Z1511,Z5144,Z1511,Z1511⟩,⟨(R u75 Z2228 75),Z5842,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3033,(R (R (R Z6798 u4 4) u37 37) u68 68),Z3033,Z3033⟩⟩,⟨⟨Z941,Z4164,Z7752,Z941⟩,⟨(R u96 Z1655 96),Z5330,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z6044,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3182 u54 54),Z6890,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3495,Z7089,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1216 32),Z4639,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1942,Z5576,Z1942,Z1942⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3680,Z7435,(R u74 Z500 74)⟩,⟨(R u75 Z1396 75),Z4904,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5742,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2891 u119 119),(R Z6696 u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z721,Z3867,Z7596,Z721⟩,⟨(R u96 Z1548 96),Z5192,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z5863,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3054,(R (R Z6817 u4 4) u68 68),Z3054,Z3054⟩⟩,⟨⟨(R Z986 u81 81),Z4237,(R Z7797 u37 37),(R Z986 u81 81)⟩,⟨(R Z1736 u50 50),Z5363,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2402 48),Z6092,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3249,Z6950,Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z284,Z3536,Z7121,Z284⟩,⟨(R Z1275 u9 9),Z4707,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u118 Z1969 118),Z5637,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2671,Z6533,Z2671,Z2671⟩⟩,⟨⟨(R u75 Z548 75),Z3756,Z7492,(R u75 Z548 75)⟩,⟨(R u32 Z1420 32),Z5059,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2158 u10 10),Z5772,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2965,(R (R Z6728 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3954,Z7630,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5253,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2305,(R (R Z5970 u4 4) u68 68),Z2305,Z2305⟩,⟨Z3104,(R (R Z6846 u4 4) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z1030,Z4311,(R Z7849 u119 119),Z1030⟩,⟨Z1765,Z5396,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z6138 u37 37),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3317,Z6982,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z320,Z3577,(R Z7146 u37 37),Z320⟩,⟨Z1322,Z4770,Z1322,Z1322⟩,⟨Z2018,Z5689,Z2018,Z2018⟩,⟨(R u118 Z2776 118),(R Z6572 u37 37),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3799,(R Z7531 u37 37),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1458 96),Z5085,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2181 74),Z5816,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2998,(R (R Z6779 u4 4) u68 68),Z2998,Z2998⟩⟩,⟨⟨(R Z908 u50 50),Z4047,Z7720,(R Z908 u50 50)⟩,⟨(R u32 Z1633 32),Z5286,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2338,(R (R Z6004 u4 4) u68 68),Z2338,Z2338⟩,⟨Z3132,(R (R (R Z6865 u4 4) u68 68) u119 119),Z3132,Z3132⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z4407,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1813,Z5459,Z1813,Z1813⟩,⟨(R u112 Z2475 112),(R Z6320 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3339,Z7006,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,Z7071,(R u65 Z27 65)⟩,⟨(R u85 Z1177 85),Z4572,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1866 u68 68),Z5560,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6398,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨(R Z379 u4 4),Z3647,(R Z7403 u37 37),(R Z379 u4 4)⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨(R u112 Z2064 112),Z5726,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2809 u51 51),(R Z6640 u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z671,Z3848,(R Z7580 u37 37),Z671⟩,⟨(R u32 Z1520 32),Z5156,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2232,Z5849,Z2232,Z2232⟩,⟨Z3041,(R (R Z6803 u4 4) u68 68),Z3041,Z3041⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4184,Z7758,(R (R Z962 u3 3) u51 51)⟩,⟨Z1659,Z5335,Z1659,Z1659⟩,⟨(R u48 Z2364 48),Z6058,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3191,Z6894,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3501,Z7094,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1229 96),Z4669,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u118 Z1953 118),Z5580,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2617 113),Z6498,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 Z504 74),Z3699,Z7444,(R u74 Z504 74)⟩,⟨(R u75 Z1400 75),Z4926,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2121,Z5746,Z2121,Z2121⟩,⟨(R u113 Z2928 113),Z6712,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z740,Z3871,Z7602,Z740⟩,⟨(R u96 Z1558 96),Z5211,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),Z5868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3074,(R (R Z6832 u4 4) u68 68),Z3074,Z3074⟩⟩,⟨⟨Z991,Z4251,(R (R Z7804 u37 37) u119 119),Z991⟩,⟨Z1751,Z5370,Z1751,Z1751⟩,⟨(R u48 Z2406 48),Z6100,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,Z6956,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z289,Z3542,Z7130,Z289⟩,⟨Z1281,Z4719,Z1281,Z1281⟩,⟨Z1984,Z5658,Z1984,Z1984⟩,⟨Z2675,Z6541,Z2675,Z2675⟩⟩,⟨⟨(R u75 Z558 75),Z3761,Z7498,(R u75 Z558 75)⟩,⟨(R u32 Z1430 32),Z5063,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,Z5777,Z2165,Z2165⟩,⟨Z2978,(R (R Z6734 u4 4) u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3987,(R Z7693 u119 119),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5260,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,(R (R Z5980 u4 4) u68 68),Z2314,Z2314⟩,⟨Z3109,(R (R Z6850 u4 4) u68 68),Z3109,Z3109⟩⟩,⟨⟨(R Z1039 u68 68),Z4349,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5404,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6156 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3321,(R Z6988 u119 119),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z332,Z3614,(R Z7151 u37 37),Z332⟩,⟨Z1335,Z4774,Z1335,Z1335⟩,⟨(R Z2026 u119 119),Z5695,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u118 Z2780 118),(R Z6588 u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z622,Z3818,(R Z7539 u37 37),Z622⟩,⟨Z1479,Z5100,Z1479,Z1479⟩,⟨Z2203,Z5825,Z2203,Z2203⟩,⟨Z3009,(R (R Z6784 u4 4) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z923,Z4119,(R Z7737 u119 119),Z923⟩,⟨(R u96 Z1643 96),Z5291,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2342,(R (R (R Z6016 u4 4) u68 68) u119 119),Z2342,Z2342⟩,⟨Z3150,(R (R (R Z6870 u4 4) u68 68) u119 119),Z3150,Z3150⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z4419,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6344,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3392,(R Z7010 u37 37),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3460,(R Z7078 u119 119),(R u1 Z42 1)⟩,⟨(R Z1199 u119 119),Z4601,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1870 u68 68),Z5564,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z400 u68 68),Z3654,Z7410,(R Z400 u68 68)⟩,⟨Z1378,Z4865,Z1378,Z1378⟩,⟨(R u112 Z2071 112),Z5731,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2840,Z6648,Z2840,Z2840⟩⟩,⟨⟨(R Z693 u10 10),Z3855,Z7586,(R Z693 u10 10)⟩,⟨(R u32 Z1530 32),Z5177,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2242,Z5854,Z2242,Z2242⟩,⟨Z3045,(R (R Z6808 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z971,Z4199,(R (R Z7772 u37 37) u119 119),Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5339,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2378 112),(R Z6069 u37 37),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3207,Z6933,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3508,Z7100,(R u1 Z205 1)⟩,⟨(R u96 Z1238 96),Z4679,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1957,Z5585,Z1957,Z1957⟩,⟨Z2646,(R Z6503 u37 37),Z2646,Z2646⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3706,(R Z7453 u37 37),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1404,Z5007,Z1404,Z1404⟩,⟨(R Z2134 u73 73),Z5753,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2936 113),(R (R Z6718 u4 4) u68 68),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z761 75),Z3876,(R Z7609 u37 37),(R u75 Z761 75)⟩,⟨(R u32 Z1573 32),Z5227,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2280 112),Z5872,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3081,(R (R Z6837 u4 4) u68 68),Z3081,Z3081⟩⟩,⟨⟨(R Z1014 u4 4),Z4276,(R (R Z7813 u37 37) u119 119),(R Z1014 u4 4)⟩,⟨Z1755,Z5379,Z1755,Z1755⟩,⟨(R u48 Z2410 48),Z6119,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6961,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3559,Z7135,(R Z295 u69 69)⟩,⟨(R Z1302 u81 81),Z4732,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z1998 u37 37),Z5671,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2679,Z6548,Z2679,Z2679⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3765,Z7513,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5067,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z5782,Z2170,Z2170⟩,⟨Z2989,(R (R Z6739 u4 4) u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4007,Z7703,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1605 96),Z5265,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,(R (R Z5992 u4 4) u68 68),Z2328,Z2328⟩,⟨Z3119,(R (R Z6855 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4383,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1797,Z5409,Z1797,Z1797⟩,⟨(R u48 Z2462 48),Z6168,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3325,Z6995,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z345,Z3618,Z7156,Z345⟩,⟨(R u74 Z1339 74),Z4781,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6602 u37 37),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z638,Z3823,(R Z7544 u37 37),Z638⟩,⟨(R u85 Z1497 85),Z5127,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R Z2214 u11 11),Z5829,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z6789 u4 4) u68 68) u119 119),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z927,Z4129,(R Z7742 u37 37),Z927⟩,⟨(R u96 Z1647 96),Z5303,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2346,(R (R Z6024 u4 4) u68 68),Z2346,Z2346⟩,⟨(R Z3156 u117 117),(R (R (R Z6878 u4 4) u68 68) u119 119),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u85 Z1129 85),Z4491,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1830,Z5524,Z1830,Z1830⟩,⟨(R u112 Z2483 112),Z6358,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3397,(R Z7015 u37 37),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3488,Z7085,(R u65 Z68 65)⟩,⟨(R u32 Z1209 32),Z4627,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5571,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2556 113),(R Z6420 u37 37),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u74 Z496 74),Z3674,(R Z7415 u37 37),(R u74 Z496 74)⟩,⟨(R u75 Z1389 75),Z4888,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨Z2865,Z6664,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z703 74),Z3863,Z7590,(R u74 Z703 74)⟩,⟨(R u32 Z1534 32),Z5186,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),Z5859,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3049,(R (R Z6812 u4 4) u68 68),Z3049,Z3049⟩⟩,⟨⟨Z981,Z4223,Z7779,Z981⟩,⟨Z1712,Z5357,Z1712,Z1712⟩,⟨(R u112 Z2388 112),Z6076,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3226,Z6944,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z261,Z3527,Z7105,Z261⟩,⟨(R u96 Z1245 96),Z4693,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u118 Z1962 118),Z5610,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6520 u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u75 Z544 75),Z3719,(R Z7484 u119 119),(R u75 Z544 75)⟩,⟨Z1413,Z5055,Z1413,Z1413⟩,⟨Z2141,Z5766,Z2141,Z2141⟩,⟨Z2946,(R (R (R Z6723 u4 4) u37 37) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u75 Z767 75),Z3880,Z7615,(R u75 Z767 75)⟩,⟨(R u32 Z1577 32),Z5233,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R (R Z5954 u4 4) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3099,(R (R Z6841 u4 4) u68 68),Z3099,Z3099⟩⟩,⟨⟨Z1019,Z4291,(R Z7827 u119 119),Z1019⟩,⟨Z1760,Z5391,Z1760,Z1760⟩,⟨(R u112 Z2430 112),Z6130,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6967 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z300,Z3566,Z7139,Z300⟩,⟨Z1307,Z4758,Z1307,Z1307⟩,⟨Z2007,Z5683,Z2007,Z2007⟩,⟨(R u118 Z2771 118),Z6564,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3773,Z7524,(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1451 96),Z5071,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2177 74),Z5788,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2994,(R (R (R Z6744 u4 4) u68 68) u119 119),Z2994,Z2994⟩⟩,⟨⟨Z897,Z4028,(R Z7709 u37 37),Z897⟩,⟨(R u32 Z1627 32),Z5269,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2333,(R (R (R Z5998 u4 4) u37 37) u68 68),Z2333,Z2333⟩,⟨(R Z3126 u57 57),(R (R (R Z6860 u4 4) u37 37) u68 68),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4395,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1808,Z5414,Z1808,Z1808⟩,⟨(R u48 Z2471 48),Z6312,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3331,Z7000,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3633,Z7161,(R Z349 u69 69)⟩,⟨(R u74 Z1343 74),Z4803,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u48 Z2039 48),Z5704,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2791,(R Z6617 u37 37),Z2791,Z2791⟩⟩,⟨⟨Z648,Z3827,Z7555,Z648⟩,⟨(R u85 Z1506 85),Z5138,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2223,Z5833,Z2223,Z2223⟩,⟨Z3029,(R (R Z6793 u4 4) u68 68),Z3029,Z3029⟩⟩,⟨⟨(R Z932 u81 81),Z4148,(R Z7747 u37 37),(R Z932 u81 81)⟩,⟨(R u96 Z1651 96),Z5308,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),(R (R Z6028 u4 4) u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3165,(R (R Z6882 u4 4) u68 68),Z3165,Z3165⟩⟩,⟨⟨(R u118 Z1140 118),Z4507,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1845,Z5529,Z1845,Z1845⟩,⟨(R u49 Z2500 49),Z6368,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3434,Z7020,Z3434,Z3434⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41275 ok41275)
