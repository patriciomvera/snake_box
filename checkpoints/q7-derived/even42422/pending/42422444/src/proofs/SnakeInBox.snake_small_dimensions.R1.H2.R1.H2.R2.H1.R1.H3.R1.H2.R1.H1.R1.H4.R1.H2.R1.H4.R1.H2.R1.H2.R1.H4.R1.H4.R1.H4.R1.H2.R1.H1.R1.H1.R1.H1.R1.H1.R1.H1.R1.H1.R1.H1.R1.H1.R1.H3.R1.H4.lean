import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s20652 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 1107967979624366102) (lf 141841429446666) (lf 141841429446666)) (lf 138001528610971) (lf 69827243729007) (lf 9126969352)) (node (node (lf 26939175854089) (lf 909811792090791962) (lf 26939175854089) (lf 26939175854089)) (lf 13490503816) (lf 3162419) (lf 693631315408535564)) (node (node (lf 270353) (lf 134151559610406) (lf 270353) (lf 270353)) (lf 1794203) (lf 3309941) (lf 78068681310222)) (node (node (lf 3288719401) (lf 137454926381166) (lf 3288719401) (lf 3288719401)) (lf 132507191861423) (lf 1135019267223158860) (lf 82465788182548))) (node (node (node (lf 900803498022609028) (lf 135249997512726) (lf 900803498022609028) (lf 900803498022609028)) (lf 12685058205) (lf 3285391) (lf 91268592222216)) (node (node (lf 30238650343447) (lf 91264028819492) (lf 30238650343447) (lf 30238650343447)) (lf 42336231399437) (lf 3522881) (lf 137448349712396)) (node (node (lf 95668787273890) (lf 1098969576328986662) (lf 95668787273890) (lf 95668787273890)) (lf 2072733) (lf 3391869) (lf 9224119712466432475150)) (node (node (lf 1482805) (lf 134148204068914) (lf 1482805) (lf 1482805)) (lf 2007283) (lf 7822239241346715402292) (lf 4563697684))) (node (node (node (lf 42334217805837) (lf 9224434968838395494422) (lf 42334217805837) (lf 42334217805837)) (lf 12819226783) (lf 3178773) (lf 1062924286098292744)) (node (node (lf 17044376608779) (lf 111055640870948) (lf 17044376608779) (lf 17044376608779)) (lf 113813078204559) (lf 3293515) (lf 78069889138702)) (node (node (lf 101716168335497) (lf 13288128580) (lf 101716168335497) (lf 101716168335497)) (lf 1621357445551554600) (lf 1134996726765027356) (lf 1098956382189010958)) (node (node (lf 30239992635415) (lf 1098987168515031110) (lf 30239992635415) (lf 30239992635415)) (lf 205617131094135) (lf 9529729038) (lf 16509747220))) (node (node (node (lf 25840603750411) (lf 108861986488346) (lf 25840603750411) (lf 25840603750411)) (lf 1459212463588810818) (lf 3195173) (lf 78074720927756)) (node (node (lf 15944730714125) (lf 1098989367538040868) (lf 15944730714125) (lf 15944730714125)) (lf 133055538430098) (lf 3178857) (lf 675618016410648590)) (node (node (lf 129754989961356) (lf 129755928952906) (lf 129754989961356) (lf 129754989961356)) (lf 68726792233005) (lf 900818892459933748) (lf 8707773007988211138574)) (node (lf 8120639543) (lf 68727731871803) (lf 1107996567665557578) (lf 135247849914388)))) (node (node (node (node (lf 10872832132) (lf 747680006079299606) (lf 10872832132) (lf 10872832132)) (lf 137451705688218) (lf 140204511772862) (lf 1062924286098046984)) (node (node (lf 96766755192972) (lf 1098962979258925082) (lf 96766755192972) (lf 96766755192972)) (lf 43435877294091) (lf 3326259) (lf 91268860657676)) (node (node (lf 417827) (lf 91266444836902) (lf 417827) (lf 417827)) (lf 14698504347) (lf 3277175) (lf 1071934784022020110)) (node (node (lf 7583703057) (lf 111055641018418) (lf 7583703057) (lf 7583703057)) (lf 131957436039342) (lf 1144046255204073539) (lf 891795194289242132))) (node (node (node (lf 1006739467) (lf 82470351814678) (lf 1006739467) (lf 1006739467)) (lf 9298010295745849426076) (lf 3350935) (lf 9127362568)) (node (node (lf 152835740385303) (lf 409636) (lf 152835740385303) (lf 152835740385303)) (lf 15906480331) (lf 3227973) (lf 1098955282677383180)) (node (node (lf 26940786663461) (lf 9076870032243798425638) (lf 26940786663461) (lf 26940786663461)) (lf 12987084340326780502048) (lf 3539325) (lf 111060204470286)) (node (node (lf 64324987412517) (lf 1126035154961088562) (lf 64324987412517) (lf 64324987412517)) (lf 2007157) (lf 7822257255745224917044) (lf 11140382740))) (node (node (node (lf 112709673787525) (lf 84665751076890) (lf 112709673787525) (lf 112709673787525)) (lf 1564861) (lf 3162391) (lf 1125974681821151240)) (node (node (lf 50031738724379) (lf 137447141163044) (lf 50031738724379) (lf 50031738724379)) (lf 113813011087502) (lf 3391829) (lf 1062927584632930318)) (node (node (lf 101166882300040) (lf 15972810820) (lf 101166882300040) (lf 101166882300040)) (lf 7315742795) (lf 1134993975838007326) (lf 78072305451022)) (node (node (lf 65424633159703) (lf 9224444004624952574026) (lf 65424633159703) (lf 65424633159703)) (lf 17114800375) (lf 1056788) (lf 111055640870932))) (node (node (node (lf 9961448981879765196810) (lf 130852219371546) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 179225227747394) (lf 3162407) (lf 747674506507747340)) (node (node (lf 17044242358287) (lf 1071986461069115428) (lf 17044242358287) (lf 17044242358287)) (lf 2007253) (lf 3342697) (lf 9224047654872394416142)) (node (node (lf 61026049777679) (lf 137452510462026) (lf 61026049777679) (lf 61026049777679)) (lf 139104396091621) (lf 1080962877555081268) (lf 1062927584633618446)) (node (lf 12416639145) (lf 1144052860663513306) (lf 5534662808028219293704) (lf 693636809342795798)))) (node (node (node (node (lf 40134926016521) (lf 10066739222) (lf 40134926016521) (lf 40134926016521)) (lf 4094074925) (lf 1056881) (lf 84671522357256)) (node (node (lf 1237139) (lf 909811794104107034) (lf 1237139) (lf 1237139)) (lf 99740291179273090748661770) (lf 3391803) (lf 9395798028)) (node (node (lf 1315079681179164706) (lf 91266444984358) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 1794253) (lf 3506553) (lf 747675606824828942)) (node (node (lf 16174686381) (lf 134148203774002) (lf 16174686381) (lf 16174686381)) (lf 111225898279995991998988336) (lf 6862999529118679597084) (lf 891797393312530452))) (node (node (node (lf 5033287691) (lf 1125982378402398230) (lf 5033287691) (lf 5033287691)) (lf 4228309039) (lf 3211529) (lf 129751499767816)) (node (node (lf 819742003801809042) (lf 852004) (lf 819742003801809042) (lf 819742003801809042)) (lf 1695823) (lf 3162439) (lf 1107962482066784268)) (node (node (lf 57727112241161) (lf 13288128562) (lf 57727112241161) (lf 57727112241161)) (lf 1990819) (lf 774708755769425936) (lf 134149948997646)) (node (node (lf 12617973941) (lf 130849266532420) (lf 12617973941) (lf 12617973941)) (lf 1675407239156768852) (lf 8043735278220454035508) (lf 409620))) (node (node (node (lf 774704907479523460) (lf 84669374955546) (lf 774704907479523460) (lf 774704907479523460)) (lf 1548465) (lf 3326231) (lf 1062924286098735112)) (node (node (lf 10404369013426501148682) (lf 134148203773988) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7583965261) (lf 3514795) (lf 1125977980355641358)) (node (node (lf 33538124849165) (lf 111063962566726) (lf 33538124849165) (lf 33538124849165)) (lf 1941613) (lf 837764099630121004) (lf 1125977980356034574)) (node (node (lf 135802102669479) (lf 9224444023316650246252) (lf 135802102669479) (lf 135802102669479)) (lf 66528440393833) (lf 294945) (lf 1062958370958917652))) (node (node (node (lf 113811198713999) (lf 84666959151130) (lf 113811198713999) (lf 113811198713999)) (lf 1646665) (lf 3309863) (lf 1107962482066096140)) (node (node (lf 855771350710796430) (lf 1126035154961088548) (lf 855771350710796430) (lf 855771350710796430)) (lf 16510402710) (lf 3244399) (lf 7305604285601620901902)) (node (node (lf 131403519221903) (lf 16509747304) (lf 131403519221903) (lf 131403519221903)) (lf 1135039063399366860) (lf 918834390481076278) (lf 1125977980356329486)) (node (lf 12416524441) (lf 2072701) (lf 7305550239107557474312) (lf 8707556839604143472662)))) (node (node (node (node (lf 1188989886728962057) (lf 10067181590) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12685107373) (lf 3219847) (lf 9127100424)) (node (node (lf 1243022086335823893) (lf 9224434971037418749978) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 14631403723) (lf 3408193) (lf 129751768203276)) (node (node (lf 1324087979945549858) (lf 8707755006783841157158) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 2072789) (lf 3277179) (lf 8707610878401625505806)) (node (node (lf 11289668611578937106466) (lf 111057654333490) (lf 11289668611578937106466) (lf 11289668611578937106466)) (lf 16175186096) (lf 7822230222052832739358) (lf 1071941381091704852))) (node (node (node (lf 42334217674763) (lf 891795196571336726) (lf 42334217674763) (lf 42334217674763)) (lf 17114325179) (lf 3293453) (lf 137448081276936)) (node (node (lf 84628054252200188107210760) (lf 16509747236) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 61028197556239) (lf 3342663) (lf 78067741655054)) (node (node (lf 57728185999397) (lf 15972810802) (lf 57728185999397) (lf 57728185999397)) (lf 62129453998121) (lf 774708756574732316) (lf 909805195020877838)) (node (node (lf 1499191) (lf 1071986461069115460) (lf 1499191) (lf 1499191)) (lf 139104933028069) (lf 9127862280) (lf 851988))) (node (node (node (lf 918828892453707908) (lf 747682205102555162) (lf 918828892453707908) (lf 918828892453707908)) (lf 581699) (lf 3391773) (lf 9224434961141814099976)) (node (node (lf 981871590655615122) (lf 1062958370958917668) (lf 981871590655615122) (lf 981871590655615122)) (lf 14698586259) (lf 3228003) (lf 675618012786769934)) (node (node (lf 130304812884109) (lf 134153707094086) (lf 130304812884109) (lf 130304812884109)) (lf 59930564993069) (lf 1144008871808360492) (lf 9002902898769591320590)) (node (lf 1107986675685179542) (lf 16712106168) (lf 13556596769) (lf 1107996566926999572))) (node (node (node (lf 113261375783055) (lf 1062934181702942746) (lf 113261375783055) (lf 113261375783055)) (lf 57729796874309) (lf 3391789) (lf 7305586270103599759372)) (node (node (lf 104464276177038) (lf 111061815083046) (lf 104464276177038) (lf 104464276177038)) (lf 1794139) (lf 3457393) (lf 8781343811501069385742)) (node (node (lf 1071953480082833550) (lf 135255768875116) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 69826572574827) (lf 1144016568389754938) (lf 9224443971639603740686)) (node (lf 67624193450035) (lf 139105067245805) (lf 675614712372822024) (lf 82467935780886))))) (node (node (node (node (node (lf 1204357) (lf 1125982378402283542) (lf 1204357) (lf 1204357)) (lf 104466222637210) (lf 140204578889967) (lf 74770146295816)) (node (node (lf 79724190736521) (lf 84669375217690) (lf 79724190736521) (lf 79724190736521)) (lf 1663051) (lf 3195187) (lf 8781343810401557757964)) (node (node (lf 1335331) (lf 135251071254566) (lf 1335331) (lf 1335331)) (lf 16846119115) (lf 3342709) (lf 78069889269774)) (node (node (lf 3288703017) (lf 135256305746036) (lf 3288703017) (lf 3288703017)) (lf 140203773255855) (lf 1144026466477916236) (lf 747680004065902612))) (node (node (node (lf 900812294115631236) (lf 137449020801046) (lf 900812294115631236) (lf 900812294115631236)) (lf 16980091061) (lf 3293443) (lf 747672308289945608)) (node (node (lf 1252030385236410391) (lf 91266444738596) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 59928551710733) (lf 3547567) (lf 909804095509250060)) (node (node (lf 100066833784994) (lf 1107976775717945382) (lf 100066833784994) (lf 100066833784994)) (lf 1135026967093543068) (lf 3416479) (lf 9529868302)) (node (node (lf 31339638579237) (lf 137447141605426) (lf 31339638579237) (lf 31339638579237)) (lf 16846348531) (lf 7379535397975390371892) (lf 108856349065236))) (node (node (node (lf 9887652997286160605194) (lf 9224470997635414523926) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 17114325167) (lf 3277077) (lf 1071931485487251464)) (node (node (lf 32437673631771) (lf 6979731492) (lf 32437673631771) (lf 32437673631771)) (lf 131405532717199) (lf 3342667) (lf 891790796242714638)) (node (node (lf 101166882300070) (lf 13556596804) (lf 101166882300070) (lf 101166882300070)) (lf 1621361843598065704) (lf 1144003926019784732) (lf 1107963581577969678)) (node (node (lf 65424633258023) (lf 9076897071433748742214) (lf 65424633258023) (lf 65424633258023)) (lf 1684415537923153974) (lf 9530515470) (lf 16778215444))) (node (node (node (lf 43432789794827) (lf 111061009776666) (lf 43432789794827) (lf 43432789794827)) (lf 1459212463857246274) (lf 3260709) (lf 639588117464072204)) (node (node (lf 10478020867438799962124) (lf 129749620686884) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 1744981) (lf 3211625) (lf 8707538820807587446798)) (node (node (lf 1433647) (lf 130855440597066) (lf 1433647) (lf 1433647)) (lf 13429788193594314407980) (lf 918833290969448500) (lf 9002920913168100835342)) (node (lf 3825639465) (lf 69827243630651) (lf 76974940848136) (lf 1108016358136594452)))) (node (node (node (node (lf 9463472261) (lf 747680008495218710) (lf 9463472261) (lf 9463472261)) (lf 4094124085) (lf 140204243271870) (lf 1071931485487005704)) (node (node (lf 96766755192968) (lf 891797395594592282) (lf 96766755192968) (lf 96766755192968)) (lf 58829040082955) (lf 3506487) (lf 7305658327697637818380)) (node (node (lf 1368227) (lf 1098969576328544294) (lf 1368227) (lf 1368227)) (lf 16846119067) (lf 3309943) (lf 1098956382188896270)) (node (node (lf 11879702697) (lf 6979878962) (lf 11879702697) (lf 11879702697)) (lf 139654017433774) (lf 1144052852273938499) (lf 1107967979624251412))) (node (node (node (lf 1812045835) (lf 1062931982679687190) (lf 1812045835) (lf 1812045835)) (lf 4228341815) (lf 3514795) (lf 108860778528776)) (node (node (lf 10671562903) (lf 557092) (lf 10671562903) (lf 10671562903)) (lf 13758980237) (lf 3260741) (lf 1107962482066341900)) (node (node (lf 31338833174565) (lf 9224471006431507546150) (lf 31338833174565) (lf 31338833174565)) (lf 194620672196642) (lf 3383707) (lf 9530310670)) (node (node (lf 64324987412501) (lf 1098987168514752580) (lf 64324987412501) (lf 64324987412501)) (lf 68727597867061) (lf 8043618184630142189620) (lf 91262820859924))) (node (node (node (lf 112710479126669) (lf 84666959036442) (lf 112710479126669) (lf 112710479126669)) (lf 1564857) (lf 3211543) (lf 8707754990291166740488)) (node (node (lf 32437673615371) (lf 6979878948) (lf 32437673615371) (lf 32437673615371)) (lf 130855776862350) (lf 3318163) (lf 1071934784021889038)) (node (node (lf 1417261) (lf 16375513156) (lf 1417261) (lf 1417261)) (lf 8255299691) (lf 1144001175226966046) (lf 1071934784022282254)) (node (node (lf 93696104730989123407855654) (lf 9224480033421971603530) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 140204444672183) (lf 10066599958) (lf 6979731476))) (node (node (node (lf 9961593097067841052682) (lf 134150754304026) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 179225630400578) (lf 3211559) (lf 9395404812)) (node (node (lf 86441664369572614550765582) (lf 1126029657402867748) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 2023623) (lf 3178861) (lf 693632410356760590)) (node (node (lf 11142328850567662002190) (lf 15838576744) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 132507057823917) (lf 1080962874132160564) (lf 1071934784022577166)) (node (lf 12416622761) (lf 1144052860663513274) (lf 639585916293333000) (lf 693636810550755350)))) (node (node (node (node (lf 40134926082057) (lf 10066886678) (lf 40134926082057) (lf 40134926082057)) (lf 8389107757) (lf 3162371) (lf 693629113969360904)) (node (node (lf 1269907) (lf 1062934181703385114) (lf 1269907) (lf 1269907)) (lf 99740291233316286277107722) (lf 3473723) (lf 108861046964236)) (node (node (lf 1315079681447600162) (lf 1062940778772856870) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 2072795) (lf 3539321) (lf 7305658328797149446158)) (node (node (lf 11879653521) (lf 137447141310514) (lf 11879653521) (lf 11879653521)) (lf 132507192107185) (lf 7822230220953321111580) (lf 909811792090447892))) (node (node (node (lf 5033385995) (lf 909809593067536406) (lf 5033385995) (lf 5033385995)) (lf 12819325111) (lf 3293449) (lf 130851011411976)) (node (node (lf 1253401) (lf 15838576676) (lf 1253401) (lf 1253401)) (lf 61028331806735) (lf 3211591) (lf 9076870017950147264524)) (node (node (lf 26940786647049) (lf 13556596786) (lf 26940786647049) (lf 26940786647049)) (lf 16242213026) (lf 918823943845543952) (lf 135249460641806)) (node (node (lf 134153036562613) (lf 134148204068932) (lf 134153036562613) (lf 134153036562613)) (lf 1675407239156768820) (lf 9298113875234985246772) (lf 557076))) (node (node (node (lf 918820095555379332) (lf 1062934181702828058) (lf 918820095555379332) (lf 918820095555379332)) (lf 1515697) (lf 3490073) (lf 1071931485487693832)) (node (node (lf 120407194837147) (lf 135247849619492) (lf 120407194837147) (lf 120407194837147)) (lf 7583965201) (lf 3539297) (lf 675618011847245838)) (node (node (lf 59926403915789) (lf 13288407110) (lf 59926403915789) (lf 59926403915789)) (lf 62129722712109) (lf 918828892922937388) (lf 891790798524825614)) (node (node (lf 135802505322663) (lf 9076897093423981297774) (lf 135802505322663) (lf 135802505322663)) (lf 113643749955258445145505848) (lf 409633) (lf 1098987168514752532))) (node (node (node (lf 113811198828687) (lf 891797393312727066) (lf 113811198828687) (lf 113811198828687)) (lf 57729259987013) (lf 3326247) (lf 6124994649384040972300)) (node (node (lf 87421510402190) (lf 11140481062) (lf 87421510402190) (lf 87421510402190)) (lf 5973385289) (lf 3285391) (lf 7453178238191565750286)) (node (node (lf 131404458746023) (lf 16778215528) (lf 131404458746023) (lf 131404458746023)) (lf 1135039063399170220) (lf 1116992774085738550) (lf 9003074035555431710734)) (node (lf 9150418326558640242840) (lf 68727732084845) (lf 7453124191697502322696) (lf 9002704744784033169430)))) (node (node (node (node (lf 92918464454789) (lf 129752439291926) (lf 92918464454789) (lf 92918464454789)) (lf 12685107357) (lf 3227907) (lf 74771354386440)) (node (node (lf 1243039680132481045) (lf 9076870025646728658970) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 14631420107) (lf 3440961) (lf 130851279847436)) (node (node (lf 1324087980348203042) (lf 9002902911963730853926) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1745053) (lf 3309947) (lf 8781397854696597929998)) (node (node (lf 1378131176279400482) (lf 1062960569982206002) (lf 1378131176279400482) (lf 1378131176279400482)) (lf 16175169712) (lf 8043591150937750011934) (lf 1098962979258581012))) (node (node (node (lf 24740957921293) (lf 9076707893861119770646) (lf 24740957921293) (lf 24740957921293)) (lf 12819292335) (lf 3211535) (lf 74771354501128)) (node (node (lf 10268885128) (lf 16778215460) (lf 10268885128) (lf 10268885128)) (lf 61028197523471) (lf 3408201) (lf 747675606019375118)) (node (node (lf 57727112224777) (lf 16375513138) (lf 57727112224777) (lf 57727112224777)) (lf 66527500509225) (lf 810737553593761820) (lf 78072305303566)) (node (node (lf 31339772796967) (lf 1099009158747635780) (lf 31339772796967) (lf 31339772796967)) (lf 139104664461525) (lf 747674506507853836) (lf 15838576660))) (node (node (node (lf 1171471) (lf 7305658335394219212826) (lf 1171471) (lf 1171471)) (lf 614467) (lf 3490077) (lf 9003083039456151584776)) (node (node (lf 981886983818403986) (lf 1071965570347876388) (lf 981886983818403986) (lf 981886983818403986)) (lf 1794195) (lf 3260771) (lf 675618013994729486)) (node (node (lf 103365905588364) (lf 135253218738246) (lf 103365905588364) (lf 103365905588364)) (lf 68727060930637) (lf 1080959575597277230) (lf 9076689875064563744782)) (node (lf 1107989974220062870) (lf 2056315) (lf 13557047370) (lf 1126010965704917012))) (node (node (node (lf 113261375897743) (lf 1071941381091901466) (lf 113261375897743) (lf 113261375897743)) (lf 57729259970569) (lf 3522861) (lf 9076473701182937939980)) (node (node (lf 270367) (lf 11140923430) (lf 270367) (lf 270367)) (lf 67626072629275) (lf 3482023) (lf 9002704740385986658318)) (node (node (lf 1071961176731410574) (lf 137454792163436) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 13503584177088541573166) (lf 1144024264971190339) (lf 9076897040647423164430)) (node (lf 67623924949019) (lf 16980599021) (lf 693629111150739464) (lf 82470351699990))))) (node (node (node (node (node (lf 1335429) (lf 91269531746326) (lf 1335429) (lf 1335429)) (lf 137451705696443) (lf 140204310388927) (lf 74771354255368)) (node (node (lf 97316511015053) (lf 1062934181703090202) (lf 97316511015053) (lf 97316511015053)) (lf 50033081294923) (lf 3277107) (lf 9395535884)) (node (node (lf 303139) (lf 137450094542886) (lf 303139) (lf 303139)) (lf 14698504347) (lf 3211639) (lf 909805195020763150)) (node (node (lf 3288702993) (lf 137455329034356) (lf 3288702993) (lf 3288702993)) (lf 139654084813006) (lf 1144030862041055299) (lf 10066509844))) (node (node (node (lf 900812294652502148) (lf 82467935895574) (lf 900812294652502148) (lf 900812294652502148)) (lf 12684992669) (lf 3318163) (lf 8781397851398063046664)) (node (node (lf 152834129723415) (lf 1098969576328445988) (lf 152834129723415) (lf 152834129723415)) (lf 59928551661581) (lf 3178821) (lf 76972793675788)) (node (node (lf 100067236438178) (lf 9076861025044543668262) (lf 100067236438178) (lf 100067236438178)) (lf 6376087583) (lf 3473789) (lf 9530015758)) (node (node (lf 33538661834789) (lf 1126029657402867762) (lf 33538661834789) (lf 33538661834789)) (lf 2023667) (lf 7527109350565335220276) (lf 6979616788))) (node (node (node (lf 9887797121270329483274) (lf 9224480004834669281302) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 17114325151) (lf 3293461) (lf 1098953083654127624)) (node (node (lf 50029859676187) (lf 129749620244516) (lf 50029859676187) (lf 50029859676187)) (lf 131405532684431) (lf 3457357) (lf 909805195020632078)) (node (node (lf 96768366002312) (lf 852036) (lf 96768366002312) (lf 96768366002312)) (lf 7449976939) (lf 810734798842003486) (lf 1125977980355887118)) (node (node (lf 65424633258007) (lf 8781713139655863271498) (lf 65424633258007) (lf 65424633258007)) (lf 205616728432694) (lf 1062927586042937358) (lf 4563812372))) (node (node (node (lf 43433863536651) (lf 10335617050) (lf 43433863536651) (lf 43433863536651)) (lf 1630279) (lf 3309861) (lf 639588119879991308)) (node (node (lf 10537361549) (lf 134148204068900) (lf 10537361549) (lf 10537361549)) (lf 64327135043605) (lf 3260777) (lf 9002686725987477143566)) (node (node (lf 61026184060967) (lf 134153975529546) (lf 61026184060967) (lf 61026184060967)) (lf 13429734148749316948012) (lf 954862087988478004) (lf 9076707889463073259534)) (node (lf 8120639513) (lf 13946297033705294348346) (lf 630578717978099720) (lf 693636808403271702)))) (node (node (node (node (lf 9396355205) (lf 8707610882799672016918) (lf 9396355205) (lf 9396355205)) (lf 4094124077) (lf 1056893) (lf 82472499068936)) (node (node (lf 96766755176584) (lf 8707755000186771390490) (lf 96766755176584) (lf 96766755176584)) (lf 50033081278475) (lf 3522871) (lf 9076545758776975998988)) (node (node (lf 29140078370853) (lf 1125991174495420454) (lf 29140078370853) (lf 29140078370853)) (lf 138003407790235) (lf 3408249) (lf 1125977980355772430)) (node (node (lf 16174686383) (lf 129749620391986) (lf 16174686383) (lf 16174686383)) (lf 1974385) (lf 7600869289869380583448) (lf 10334978068))) (node (node (node (lf 5033271307) (lf 1071939182068645910) (lf 5033271307) (lf 5033271307)) (lf 4228341807) (lf 3547567) (lf 111059801817096)) (node (node (lf 100615985488019) (lf 13288128548) (lf 100615985488019) (lf 100615985488019)) (lf 130305886871693) (lf 3293509) (lf 909804095509397516)) (node (node (lf 22542605918217) (lf 9224480013630762303526) (lf 22542605918217) (lf 22542605918217)) (lf 1990885) (lf 734172510832263184) (lf 129751902421006)) (node (node (lf 64325524299813) (lf 1107996566926999620) (lf 64325524299813) (lf 64325524299813)) (lf 66528305913909) (lf 7822320306140008218676) (lf 91266444738580))) (node (node (node (lf 112711552868493) (lf 891797393312612378) (lf 112711552868493) (lf 112711552868493)) (lf 1564849) (lf 3277079) (lf 9002902895471056437256)) (node (node (lf 50031738740763) (lf 129749620391972) (lf 50031738740763) (lf 50031738740763)) (lf 1071970524325265550) (lf 3473761) (lf 1098956382188765198)) (node (node (lf 26941055082509) (lf 16509747268) (lf 26941055082509) (lf 26941055082509)) (lf 7449960523) (lf 1144006672785104936) (lf 1098956382189158414)) (node (node (lf 93696104730989123407757334) (lf 1126029657402867816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17114783927) (lf 10335035418) (lf 135247849472020))) (node (node (node (lf 9961593105863934074890) (lf 135250265948186) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 13893181639) (lf 3227943) (lf 891789696731086860)) (node (node (lf 87421577519247) (lf 1126030756914511908) (lf 87421577519247) (lf 87421577519247)) (lf 1630359) (lf 3244397) (lf 84671925010446)) (node (node (lf 97318524477583) (lf 15972810856) (lf 97318524477583) (lf 97318524477583)) (lf 139104127590605) (lf 1135006073083625524) (lf 1098956382189453326)) (node (lf 12416622745) (lf 1135045111048782010) (lf 78074452492296) (lf 7305604289999667413014)))) (node (node (node (node (lf 1188989885655154697) (lf 108861718052886) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 8389107741) (lf 3187075) (lf 7305604282303086018568)) (node (node (lf 46732801155093) (lf 1071941381092343834) (lf 46732801155093) (lf 46732801155093)) (lf 99740291233317385788735498) (lf 3350935) (lf 111060070252556)) (node (node (lf 1368103) (lf 1098969576328691750) (lf 1368103) (lf 1368103)) (lf 1794205) (lf 3187075) (lf 7453232281387094294542)) (node (node (lf 16174686377) (lf 909835981346619442) (lf 16174686377) (lf 16174686377)) (lf 16175186156) (lf 6862999530218191224862) (lf 84669374873620))) (node (node (node (lf 1155085) (lf 82470351962134) (lf 1155085) (lf 1155085)) (lf 12819325103) (lf 3326217) (lf 134149546344456)) (node (node (lf 13745439023113) (lf 15972810788) (lf 13745439023113) (lf 13745439023113)) (lf 61028197556295) (lf 3260743) (lf 675618010907705358)) (node (node (lf 57727649128485) (lf 852018) (lf 57727649128485) (lf 57727649128485)) (lf 16443613413) (lf 981874338628845584) (lf 137448483930126)) (node (node (lf 16376070325) (lf 135247849914436) (lf 16376070325) (lf 16376070325)) (lf 1675405039931916340) (lf 9150512902146787754038) (lf 13288128532))) (node (node (node (lf 918828891648401540) (lf 1098962979258662938) (lf 918828891648401540) (lf 918828891648401540)) (lf 104466222612656) (lf 3244315) (lf 1107960283043528712)) (node (node (lf 120407194820755) (lf 137447141310500) (lf 120407194820755) (lf 120407194820755)) (lf 1794261) (lf 3162467) (lf 6124994650483552600078)) (node (node (lf 11068532865974057410572) (lf 129755660517446) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 68726792478797) (lf 1080958479508570156) (lf 8707754993589701623822)) (node (node (lf 135801968320663) (lf 9224480053213180903534) (lf 135801968320663) (lf 135801968320663)) (lf 16712122612) (lf 557089) (lf 1126008766681628692))) (node (node (node (lf 95668115996815) (lf 909811792090644506) (lf 95668115996815) (lf 95668115996815)) (lf 40136939708425) (lf 3424553) (lf 82472767504396)) (node (node (lf 104464276209814) (lf 11140628518) (lf 104464276209814) (lf 104464276209814)) (lf 5973385241) (lf 3309935) (lf 693632414920163342)) (node (node (lf 131403384938639) (lf 130857722298476) (lf 131403384938639) (lf 131403384938639)) (lf 1135037413527748780) (lf 918836589504331834) (lf 9224434964440348983310)) (node (lf 1531963) (lf 14020102025499227553852) (lf 639585920856735752) (lf 10066624534)))) (node (node (node (node (lf 110512261111941) (lf 130851950936086) (lf 110512261111941) (lf 110512261111941)) (lf 16980091067) (lf 3252619) (lf 74773770305544)) (node (node (lf 1243039680132513813) (lf 9224443978236673507354) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1679437) (lf 3473729) (lf 134149814779916)) (node (node (lf 100617059377319) (lf 9076707902657212792870) (lf 100617059377319) (lf 100617059377319)) (lf 2072781) (lf 3342715) (lf 9002758783581515202574)) (node (node (lf 1378133375302656034) (lf 1098989367538040882) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 16577896691) (lf 7379481348182792060968) (lf 294932))) (node (node (node (lf 42333143965709) (lf 1107967979624923158) (lf 42333143965709) (lf 42333143965709)) (lf 12819292319) (lf 3244303) (lf 909801896485994504)) (node (node (lf 12349284502) (lf 4563812388) (lf 12349284502) (lf 12349284502)) (lf 61029271330831) (lf 3457353) (lf 9529622542)) (node (node (lf 89464347826477860678582280) (lf 16509747250) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1621361844068098120) (lf 837759151358033948) (lf 1062927584633176078)) (node (node (lf 34638307680295) (lf 1126034055449444420) (lf 34638307680295) (lf 34638307680295)) (lf 9298276040563618513108) (lf 747674512614801420) (lf 15972810772))) (node (node (node (lf 43431850270731) (lf 10335174682) (lf 43431850270731) (lf 43431850270731)) (lf 11953868503918762827842) (lf 3408159) (lf 9076897037348888281096)) (node (node (lf 981886983952621714) (lf 1098987168514752548) (lf 981886983952621714) (lf 981886983952621714)) (lf 1990803) (lf 3309923) (lf 7305586271203111387150)) (node (node (lf 129754989985965) (lf 137452242026566) (lf 129754989985965) (lf 129754989985965)) (lf 68727060930605) (lf 1144009971319988270) (lf 9224263827654508593166)) (node (lf 3825655861) (lf 69827377979451) (lf 852001) (lf 129749620686868))) (node (node (node (lf 1187857) (lf 1098962979258777626) (lf 1187857) (lf 1187857)) (lf 99135754491495030974873608) (lf 3359023) (lf 9224047653772882788364)) (node (node (lf 270365) (lf 129753513033766) (lf 270365) (lf 270365)) (lf 1794251) (lf 3178869) (lf 747675606019506190)) (node (node (lf 1071961176664227982) (lf 134156391448686) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 13503521126143666798638) (lf 954875282128011340) (lf 9224470993237368012814)) (node (lf 11585104751533025091610) (lf 16980549869) (lf 74769206771720) (lf 1062931982679572502))))) (node (node (node (node (node (lf 1335443) (lf 747680004871340054) (lf 1335443) (lf 1335443)) (lf 137451571470490) (lf 140204511772910) (lf 74773770174472)) (node (node (lf 97316510998665) (lf 1071941381092048922) (lf 97316510998665) (lf 97316510998665)) (lf 58829174317131) (lf 3309875) (lf 1062926485121433612)) (node (node (lf 319523) (lf 91264028917798) (lf 319523) (lf 319523)) (lf 16846119115) (lf 3252619) (lf 78072305188878)) (node (node (lf 7583703085) (lf 137455463252086) (lf 7583703085) (lf 7583703085)) (lf 139654084812974) (lf 1144034160575987779) (lf 82466727706644))) (node (node (node (lf 900812294652559497) (lf 909809593067388950) (lf 900812294652559497) (lf 900812294652559497)) (lf 16980091053) (lf 3326211) (lf 9127215112)) (node (node (lf 152835740336151) (lf 1125991174495322148) (lf 152835740336151) (lf 152835740336151)) (lf 12249124497688531386380) (lf 3195205) (lf 1062926485121548300)) (node (node (lf 1384489) (lf 9224434977634488516646) (lf 1384489) (lf 1384489)) (lf 6375989279) (lf 3506557) (lf 108861181181966)) (node (node (lf 29140480991253) (lf 1126030756914511922) (lf 29140480991253) (lf 29140480991253)) (lf 2056435) (lf 7600896326860307644468) (lf 137447141048340))) (node (node (node (lf 9887797121271134789642) (lf 10335059994) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96718788214909369626001440) (lf 3326229) (lf 1062924286098440200)) (node (node (lf 32437539397643) (lf 134148203626532) (lf 32437539397643) (lf 32437539397643)) (lf 130855776895174) (lf 3539277) (lf 78072305057806)) (node (node (lf 101166412513416) (lf 15838576708) (lf 101166412513416) (lf 101166412513416)) (lf 8255283307) (lf 837756396606275614) (lf 909805195021025294)) (node (node (lf 65425170161703) (lf 9224434997425697816650) (lf 65425170161703) (lf 65425170161703)) (lf 205617131085878) (lf 270356) (lf 108856349179924))) (node (node (node (lf 43433863667727) (lf 129752707727386) (lf 43433863667727) (lf 43433863667727)) (lf 1468216364308684866) (lf 3326245) (lf 693631310173995020)) (node (node (lf 1302559) (lf 137447141605412) (lf 1302559) (lf 1302559)) (lf 1531287650886656068) (lf 3309929) (lf 9076473702282449567758)) (node (node (lf 61027123585063) (lf 135253487173706) (lf 61027123585063) (lf 61027123585063)) (lf 13429788191944845393964) (lf 981883685752750132) (lf 9224281842053018107918)) (node (lf 12416639157) (lf 13946306040904549089338) (lf 639585915219591176) (lf 84672461881366)))) (node (node (node (node (lf 1122313) (lf 9224119716864478986262) (lf 1122313) (lf 1122313)) (lf 8389107771) (lf 1056889) (lf 9076473698983914684424)) (node (node (lf 10403111059) (lf 9002902905366661087258) (lf 10403111059) (lf 10403111059)) (lf 58829174300683) (lf 3359035) (lf 9395650572)) (node (node (lf 1315075283132653602) (lf 909818389160558630) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1794261) (lf 3449251) (lf 91268994875406)) (node (node (lf 11879686289) (lf 130849266237490) (lf 11879686289) (lf 11879686289)) (lf 62129856946281) (lf 7822230218754297856024) (lf 84665750994964))) (node (node (node (lf 1812062219) (lf 1098960780235522070) (lf 1812062219) (lf 1812062219)) (lf 4228341791) (lf 3178761) (lf 9127657480)) (node (node (lf 12282224791) (lf 13556596772) (lf 12282224791) (lf 12282224791)) (lf 15906480269) (lf 3342661) (lf 9076689873965052117004)) (node (node (lf 57727112241189) (lf 557106) (lf 57727112241189) (lf 57727112241189)) (lf 1876131) (lf 734173610343907344) (lf 130851414065166)) (node (node (lf 64324987297813) (lf 129749620686916) (lf 64324987297813) (lf 64324987297813)) (lf 68727329169461) (lf 7822347327737772490804) (lf 1107976775717404692))) (node (node (node (lf 112710479093893) (lf 909811792090529818) (lf 112710479093893) (lf 112710479093893)) (lf 1548473) (lf 3293463) (lf 9076707886164538376200)) (node (node (lf 10404369013426366930954) (lf 130849266237476) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 7583965263) (lf 3490145) (lf 1107963581577723918)) (node (node (lf 59926672416805) (lf 16778215492) (lf 59926672416805) (lf 59926672416805)) (lf 8255266891) (lf 810742501865848876) (lf 1107963581578117134)) (node (node (lf 101717107859607) (lf 1126034055449444456) (lf 101717107859607) (lf 101717107859607)) (lf 1144050661371822262) (lf 10335821850) (lf 6979878932))) (node (node (node (lf 9961593105864873598986) (lf 137449289236506) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 13826064583) (lf 3260711) (lf 76972793430028)) (node (node (lf 105014032031887) (lf 1126034055449444388) (lf 105014032031887) (lf 105014032031887)) (lf 2023575) (lf 3211631) (lf 693632411296284686)) (node (node (lf 131403519221927) (lf 16375513192) (lf 131403519221927) (lf 131403519221927)) (lf 139104127590573) (lf 837769590745808950) (lf 1107963581578412046)) (node (lf 16711622837) (lf 1144052310303523002) (lf 639585918440816648) (lf 693636812966674454)))) (node (node (node (node (lf 1188989886728896521) (lf 111060741341206) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685107381) (lf 3195139) (lf 693629116385280008)) (node (node (lf 46732801187861) (lf 1098962979259219994) (lf 46732801187861) (lf 46732801187861)) (lf 13826097355) (lf 3375425) (lf 9396092940)) (node (node (lf 1324083581899038754) (lf 1107976775717650470) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1745101) (lf 3219847) (lf 747675610448707598)) (node (node (lf 16174686353) (lf 1098987168514752562) (lf 16174686353) (lf 16174686353)) (lf 132507124990128) (lf 7600869293167915466782) (lf 1062934181702746132))) (node (node (node (lf 42333143932939) (lf 7453376400973216923670) (lf 42333143932939) (lf 42333143932939)) (lf 12819325087) (lf 3244301) (lf 135249057988616)) (node (node (lf 48929945329673) (lf 16375513124) (lf 48929945329673) (lf 48929945329673)) (lf 43435743043599) (lf 3293511) (lf 693632409685622798)) (node (node (lf 31338833158153) (lf 15838576690) (lf 31338833158153) (lf 31338833158153)) (lf 16376496357) (lf 1143993478645571600) (lf 78069889384462)) (node (node (lf 16376103093) (lf 137447141605444) (lf 16376103093) (lf 16376103093)) (lf 1675407238955171892) (lf 9127075848) (lf 13556596756))) (node (node (node (lf 918828892453732493) (lf 91269800181786) (lf 918828892453732493) (lf 918828892453732493)) (lf 565315) (lf 3293467) (lf 1125974681821446152)) (node (node (lf 837756402579759250) (lf 909835981346619428) (lf 837756402579759250) (lf 837756402579759250)) (lf 1745043) (lf 3195235) (lf 82472901722126)) (node (node (lf 130304007577741) (lf 130855172161606) (lf 130304007577741) (lf 130304007577741)) (lf 68726792478765) (lf 1135001675037114412) (lf 8781541969884674048014)) (node (lf 1107989974287310998) (lf 16712122552) (lf 13288128545) (lf 1062960569982205972))) (node (node (node (lf 113260302041231) (lf 84669375070234) (lf 113260302041231) (lf 113260302041231)) (lf 57729259986953) (lf 3375405) (lf 675616913275142156)) (node (node (lf 104464276209806) (lf 108862791794726) (lf 104464276209806) (lf 104464276209806)) (lf 8120901657) (lf 3408241) (lf 8707556835206096961550)) (node (node (lf 1071961176731410598) (lf 134156257230956) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 1957999) (lf 1135009371618508858) (lf 9003083042754686468110)) (node (lf 67624059232307) (lf 14020102025498824900668) (lf 9076437670186895654920) (lf 82466727821334)))) (node (node (node (node (lf 110512261177481) (lf 134150485868566) (lf 110512261177481) (lf 110512261177481)) (lf 12685058221) (lf 3260675) (lf 1098953083654012936)) (node (node (lf 1237015) (lf 11140382756) (lf 1237015) (lf 1237015)) (lf 59928551710789) (lf 3506497) (lf 135249326424076)) (node (node (lf 819750800968704162) (lf 1062940778773151782) (lf 819750800968704162) (lf 819750800968704162)) (lf 1679517) (lf 3375485) (lf 9076545759876487626766)) (node (node (lf 1378133375436873762) (lf 129749620686898) (lf 1378133375436873762) (lf 1378133375436873762)) (lf 16846332147) (lf 7600878312461798129716) (lf 3355738132))) (node (node (node (lf 42334217707533) (lf 1125982378402840598) (lf 42334217707533) (lf 42334217707533)) (lf 17114325175) (lf 3293455) (lf 74773770420232)) (node (node (lf 1269787) (lf 108856349179940) (lf 1269787) (lf 1269787)) (lf 131405532717255) (lf 3244363) (lf 78068681179150)) (node (node (lf 97318121824393) (lf 16778215474) (lf 97318121824393) (lf 97318121824393)) (lf 1621361844068098088) (lf 918823944650850332) (lf 1071934784022134798)) (node (node (lf 34638307680279) (lf 9076707920249398837318) (lf 34638307680279) (lf 34638307680279)) (lf 9298262528114529304756) (lf 9395511308) (lf 16375513108))) (node (node (node (lf 25840603766799) (lf 10335322138) (lf 25840603766799) (lf 25840603766799)) (lf 1459208065542299714) (lf 3178789) (lf 639588114242846732)) (node (node (lf 1286173) (lf 1071967769371164708) (lf 1286173) (lf 1286173)) (lf 16309248147) (lf 3342691) (lf 7453160223793056235534)) (node (node (lf 129754184654988) (lf 13556842570) (lf 129754184654988) (lf 129754184654988)) (lf 62129722466349) (lf 837768497676632116) (lf 909805197034340366)) (node (lf 3825655849) (lf 68727732002875) (lf 1107996566926999585) (lf 134148204068884))) (node (node (node (lf 9346855575561) (lf 1125984577425653786) (lf 9346855575561) (lf 9346855575561)) (lf 1646790) (lf 3457327) (lf 84671790792716)) (node (node (lf 270361) (lf 130853024677926) (lf 270361) (lf 270361)) (lf 2056411) (lf 3277173) (lf 9529753614)) (node (node (lf 3288719405) (lf 135255903092846) (lf 3288719405) (lf 3288719405)) (lf 140203907735727) (lf 1080976071694614604) (lf 9224480000436622770190)) (node (lf 138001394393243) (lf 2089087) (lf 747672307484491784) (lf 1098960780235407382))))))
set_option maxRecDepth 524288 in
private def p20652 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x982568c3d107812b3e25b8a42959b052c0874acb8a320f9a564c169022d2b1e0178422958b129413040ad815a03d2561c50909b52b060e089f4957f11844ec8118957b278408c4abb948610d425c4ab9855a0a5a55bc27315112ad62908a429513290c54484b0945309cc51443838706102a559c17902f6062c0914ab1874e0c2c04982e0955f0f4419f451782c6145a148c2b505212a3e14f8a8e955b0b8c17c82e0955706e4091404781c2011c21b89ee9553070c08c482d812220b2553c1c902312a960e2819e952f096c54b4aa387a20d0a1d9c3d107652a86284846e953f0e341a04a9d81ce02a254dc2750c2d2a6613d84a2952f27bc54384bf09d92a561d382ff05c127a64f4810e9527097c0edca2d021d07660ed824b03b12a46139825e951f0a4c17c82e105c6098a546c1c913ae0f1c50fc163143d2a2e098811889db09c4276414383e2050a275c4eb09a92a264f6825e950f105412f4a85896e126a26cc291097e1362541c4b704d12a061c7834094ff039406c4a7d838a29ca53dc12d021d29e615a849a94ef07244eb4a75889602a227bc4f704d11246248849894e706a40cd4a7184e609a2537c27704d129b60dc8a6b824e048a30ac27b0c2929a61e883b494cf108c532c4870335298e076807494c3049409080ef14bf07a40eb4a5b83fe296a52ec1ab0335296e100825494b3127c2404a57856e278a52ac27504d1287e1ff838a89db13b413749fb832a0e6a291c13b021d145e0dc81248a2b05d409044d382c6134a289c163071a0e22283c19b09ff280408944fd89ae13ee28283c489e70714524442788fe109a276c2b10521138e4ee82688997067c24484c289470a7c12f4495881a144a131c25704c50f4e20783d281c703f4071425d84ae0972130c25704c1097e12b825e821f0414087426984b209a2088c105022102e607f80b887ef10341fb43f5881a0fd2148c25b05210a4e12d8292852b096c14a439188220e4223dc4a308f5000624a8000891312542444451892a1142223c495088d10d624a843488af132c22b444f8996113a222c4cb088910e626584388867132c21944c589f6131223fc4fb08fd1246291849089c313cc27f444389e6110a26ec50709d910de2838436899b145c27144318a2e10c224fc51509f9127628a84e0865713741954329899a0ca2123c49f048d109e24e82468003109c000450f821227ea0cec109033904660838118822f041c08b449b84b209aa075c0fb01d505f61a5817c88eb041450f412182160482091c10b024504960858124823f042c08f413d827a091c24d850f08e9134e1c682b107111286123832909a61282529c0e501b5125e24b824694a3091c25184a093f30d3c1a3896082fb0d144bd417982f209340be452b853e27e223ec52b08f9293e4ee8460949b006c03a4a4b801628ba259c9dd0905099e2598266887f132c21f4a27820a289a20dc02f083529261e883c4948f0c2414d4a4584b209ac1e284b50a1313cc2844113820a044a28cc4f30a31067e084819e948709641334a278226117e1958a2708bd28d60828a3489e3141c2784a4193b2129a4fac10913e928de0848a3693c709644f14a1188d604624f5c0ed00f513be28b84ee89bf137c19544d989b227aa4efc107142110f619589df04cd106e074806f0002106c21e4a3f831e022251ec19701151f1e05580f88a2708541fa4511835206bc3e3443b88760462268c14b00b11236293845b89a2116a216c2c10535073628981cd085a1232229c51109a2114a51dc3c71473120c282c5170a0928de0fd89f4946b098c516811089ef277c195447989ee11e2519c4a504c5135626a832a897b13ec25e4a3180160022517c08f001114864f684b08a1b14342918520945b1194256c4cb095928ae19a83a1066528a612f84a586561294513c51509a9289612d80310521288e07680d888e711a4217c515085d10ee239843b04d128860498008943f06bc0894a1d843608cc12a4a1b873e0cca24cc499048d28661c7837c8f5f07043d744d3885a134a267c52308f1132629184c8885710ac26783288897145c22544558a0e115250bc3a3066528561198202942708dc078448f8a56123a22cc52308b113e612384f909f612721b1c40d08220d8a27bc52309ed13ae28a84ea942311ac08b44d789ae0caa507c46f089b13cc22644b7899612da214c42908e510ee21484b88833145c21d411b820e106408d4485896e132c2384421890a108420fc41f000112fe28384be941b098c20ac4a5082a104e20980009407041c50144678852119a4f3c00113ce044a220c5150881033e01580e1019d282e0838a0a88d70cac235851709ad282e0b4811a9413041c0e189f5865627d40cf441988d61064241819e940f038404e4a0593b2120a501c1c3033d136e26d832a940312044ffc51508bd27f64fd89f5065527ee0d4819c93f3096c1a4841c93ef0cac0ce89f589b627ce27984848837141c20d49f1810601e2260c4cb0981107614984bf083a27be20d800093db145425249eb84b60caa4f0c9e108d5109619584dd08471094211800093d300044f3c45f0a2a104a4f2c03302a60a8c070804693c709ac259c4b313c3106420bc4170001277e26b89dd8a2e12ca4edc4d90655276628b846a93af041c08d4199821206620cdc1090335) (ReplayFast.packedGroup 6 0x1cfe3bb87570ed62dd40d4873e8eb70d3439445a188ca044215fc30f062e0a620d6c7310dfe0afc3ae81ad03b62db42d082e50eb60bb435a475b8ea61caa15fc7310eba1bfc15f81ad0e4e1ccc38783b10eab0bb436b43b184ae0cbc0e4875516ee1d6c25784e90a06098c14e872b025e0f4408c8aaf076211a41c683f113fe2b323adc10508521b8c08c812d025e17d456e86f48eab1d7c3a9c12f0db91c4e082825709b627cc53e87108dc700cc00046dd839204645508a48857f06b415f8a330b431d6417286c2857f06b437f875d0e261d6c2d08759057e2d8c14d82970ee60c1c14e877d068e2bc22d0cb6b0b420afc5b182ed05360a5c14e8263094e27642828a8d0dc60d1c5c545a18b421b7457a85f1025a05843a945a1813e07242d082d716c20a642778b3f0ea92d861838b608b43076428885a096d72bc414e8a4185fa0a623adc75b057e081a389c71314670afc38bc29b06220a5a0d6c6ff0eba2e140d64477885e12c4134425d81221ad20edc77b05ca1b3a0d6c71714662dac5c481ad0eda071e139826116b2129a0d6c72906a20ddc395812f04e62dd452081db04ba06b40e3847696d72ae41588b6b03d52e263bd876f17122dd257ac091171d28ce5198b8d15e92e4613085218a4209a25c7c32f14612e365b28b6697170c1c3744af5820a095c57a832a971306bc36747178e3e1c7438b827304c212ac2708a69035e1aea5c3cb3f16112bd625b84ad15e92db65b6871c970b1af41728730958706a45614b838066104a1d6c111075a0d0a5c0c12f03520442520c27315b629041304b778e5a0d2414f8af086af0704576435597020d5413184af0956119c270835702250d561ac835502262ddc1db4b81820a095c26d84df15e2138423383b706c2044a5bfc40909bd2df60d786bc946704143948a330e592dee1a7873496f3095c19584ad16d609825bbc4e108c528ce12b8349053e28ca5b9c16315b51d865b9834f068e1d825b9c76706921dd23aecb7305d61c9a3aac75d068e1d525b9c70f0e621bfc39181a916e61cac5bac12f04e62bea5b9c2e50d792dc63a08b6f85ca1afa35cc2e50d712db617286ba96d709cc3954b6986220a6a5b3c735068e1cb25b2c2ab16112d8e15f8ab896c31cd43938347057e2ae43964b5f860e13ba5aec2e5035e095c26d84df15e2110c233829d09a3027423a80df09a12bd61318b03093511de0bf847695db042457644fd821213f21e0c34b07812a1e12b8a8694af00c452b49fd820a27f20c2c34515e900fe0c2803e968f04245a44a35820a108a246c2571469102612c8b468313084c2464021801600820bbc2f702ed051e1698188828b051c1298144852b00cc14a40af847a02ba122c24508112d6e12280f896b309cc2714b5784f6098212ec10704ae09cc08c847113b212dc25684d714860a1c12e40bd83e202f2278c4f108d911de0b5847702a907961298251036105de0f283d2807f00fc0aa411d823a05da5aaca0502312d4e503844108250f161e883c496a30b0c14d418983120e421e3c401078d13be156829886f713bc1bd4b2f868e2cba5a7c34908492d361d3833296972d1c25c8a4289ef096413984f6815f02bc07a4b49805e00025a3c107000107560ea8b1c86af0d5c1db47c7843e06c21cec39d15a907ae0f58a4284970e7c1fc83ec81571f1c055824b01792d1626684609687107c22189f3013a03240ce4b4182be154a511c00314452cfe1d38b06967b097c1438a4295e3095c5784b3b89e2286259cc153021d2cde2018384966b09d421e4b3387e60b940d783b69663069c0ce4b2f87e60d9a569c14b02251086210819e812b27b44ff8261012a04420f5cad30961079e0f581e6965b095c211416184f60f441308b290685057e0af825102c12cae15d827314850a461a68290965312b42734b2785820a5a592c2c3052d2a261728261013613d622384ae83cf079c091443f887e13d21c1c2751511090e1218382831b0e141c5818d07352c8e1fd83e896430a8412f4b1f84f6097a58ec17502492c6e17287b0823f049c08f4b19820a042445443d987b20f3a58bc435095d2c5613a825e816307c40584b13816a006223bc47d08ed2c461728260961f0a74131443b84b210ea586c2730682290c25b84e688a302a424d845109712c2e1c389fb02410a561a782fb05292af608381c115791236020836101c612341fa4ad782620d0c56b811896130c1c14c4b0786220c5c170420980b2014c0c7808a840f0aac14b41b7840e092410441b5836e093c0da4415882a0982582c2b105352c0e14e8b0185620a5a513c153144d2bfe014842295fb12b42804afb84c228b40884af98562290a57bc25708492bc6578826295eb135c2668a8095e7024c18580d88043020c01043c5899a14141a18a6d07892bc608284a49423041c5084aef8262045a21dc107039210ea561c1c1033501b620c806c875704141d5445f93fe04421d5c3ab08be04421e0cac307812bb626d8aeb93e6066a574c4ad04c12b9e19c810e83b7076c1304ae584e610f2235c10708d6282a571c259084910fe21f806e95c30c2414c4adf82160cca27ec1c509f92b760058a2089d70e9419943c188020f021b3c4eb06cd2b6e097811695b306bc0884ad7885213a220ec25b08392b5619a8332959b2b341b94ad393da)) (q (ReplayFast.packedGroup 6 0x12cc24d45a1891214722cfc3cf0b37020c2ccc00309a20a622cbca350b41164e13a8b108b1f119c56c443d8a460d4e1a98340817b020c00180bc858f09d4521417184ee2aec22c414384ea2a2203ac277087900860018083004201d407a8249049a057414240218106000c163827f02ea05c40108143004502f601080bd0045163627a82628a0f10c422c44f184ea07aa1bec37d09e22b6a268c31500a5117613a812d016a117458a448d868a255a22ecb1700310d96573836488b309dc09d8b12880b049c28a4055829601f402a43cf855a0cda1e4c003035e13421c0c2e5066e09cc55c82b103d501de04189f100ee090407a437f96e60e2a1b5c27313fe27b424e810f15220d7c1a04327831e0572166c035010e1c92025c04b062a0a62142c051063e0152127c0330dd908fe240819a846b0d242524233843e057210ec27b043908a65bd8728843b04ec57d41f195fa2cca0e7c72906921cb20d6c27304ae2b120b0ca4f1485056619683ce810f06d45c2808682af071453e80f794722922066c273019700cc12b86e3084a12e42578b3c818b12e413440bb865a0f341f783e9043a2852058c12514be0482043c1ad01620cdc37f86cd018a0bb404382eb014203e405d824f02b208740eb812502462acc0938afb091a09c414e826f07020dca05dc0a1047e08141858a7e814308cc11a408b87a213f2043c0b105da02c40d683370dfe03141978009010e0c045294087801603143668257065a02ec17580f301ee028418c831b160e021c045872300ae052c089850708ca0714256876f16ae17da050c5a90b1e166405080cd01961bb2066cb19083e2bac39140c58d9a024c04886ed05ae03340db8a130b3208fc10d8593018a0bfc2d840cd8122024c16d85a90b62033438940f78dca1b8437385e901d704ec0b040c38e520d3439740b1866e1bfc0ab80b101221b3458c8257065a030c3ad8b0706360c64043839906e6052c089872708ca27fc25684d504c209cc3af834d0ed5030e2778af505aa0a042f887270df616b2058c1ad066e055c048809f0dfe1b34197832d0e36030c16a82c9160e0c6c18c875d0162292c06d808b03ea015c0a58763022502c60b9875d01ee02c412a815904520dcc0fa81b70ef60dfc09281210372049c088846313e6066439140b1839e02c409140c3865a0b84164817306020cb417080f70b321d6419682e1059216bc19385a9045e03ac22e845906260c542d98593041e030c0714157866e1bfc39f874103e2055a11fca15040608d611a812482af1b34196875b05ae2c1c18d8319010e0e641b9814b02261194231844513e61c8c0ce81f501b603cc16682850dae1af404e809b0e4602cc0cd81b9014216342cd80c90de1021e0ab805706e6021c51e417382e6049411f838a83e306b419b87410e7e1bfc366832d0eea0b5c583831b06320bc4164877314fe07c40db81f388060fa20f8c75d16321b5c35e836b079a10141e4822904aa07cc0f8812283e7095c2c681f3024e0504088848d08ca27fc22284d501360a1c05a85f284530564114458d8b3e165c050858c86d71d741c5838502e60dac114805704aa28f40e885918282048a142c5a70b2a16ac2c885a5018a0a143794775866e1d0437f86cd065a0b842d8809301e616643ba85a90eee0bc23bdc32d070a0da41f44777865a0b8404981b708062c8a3bac0cd0dd91dce07c8b5b04820e2a3b1c46313e60674391475d872605bc1c447418dfe1b343a0475b859a1d6c2d746f18de61be415a86f08eb71ca439382b50e5d17c614085ad04e609ec2f847418e820c043acc2ff036d1d0616a85a906020c5413f80f30b2616b42cc80c30dea09cc378473f866e1c6e17e84ee8e2703cc2cc46cd96fa1b340d387408e170444384caeb08c51bee13a85f48da3119c244825c8d9706a412e46c393fe27b424f811104c20cec1da46b994b20eda1e7c403079d17ae23283b1890e097608881271556066a0edca6b022106b612b81ad07620b8c12e85eb020a076c38e87770ec60d3426d832b09be142425b8a790eb20bac176877b0dca072437183c70df62ac43be41db85ca1b0c35c82e5020a095c26d89f305d60bb40ed86b514fa1afa35cc2e50d721b0e365834d0d891ae6172810504ae1b2c19584b70d8629e4362425d8bd62db412e86d10d720b943bb834506961dcc5af877c8d731ae43658307068a13bc36446d1820a095c368877709b6142417582ed0ef61b940e483c716ca1df2368c10504ae0b9436584db0a120bac17686cf0d6a07241e38b650da109765b68b6504ba1ae4172877706961df235cc6cb06961b4212ec10504ae097419584b70d710d5e0d383568d731d6424d82b10e2d097617182e5065a1ae412e86eb85fa0b8235cc257020a136c4f98ac316dd17ae35c870a87631d74384875b0e621d740d685eb0dd61c243898257020a137c23383b1025e04440d482eb05da1b6409786dd0e650ec63ae81ad0bd61bac384871305d60bb43b783b10dc11c4e38e8715069a0bac176871f0e261b52384c1ad0e5d1bae0d6875d0bd61bac3ad81ad0eba17ac393810516f11bae39f871a8bd7095c19786fd0e121c14083834d0656137c256870716ae17ac0058a210dd6041c12b86e28ebb06b437f8b6b0e5e0d141a5875d055a2c2439a475d96ca1dd23abc27504c1) (q (ReplayFast.packedGroup 6 0x12c3d888111276167c454843d0c4d01d658c809300a2012c12c87b112762174172802f0b5a283420f8465053a110c1e488a880ab09cc25b84ad0be50146025826500ea01542cf829d0126024402882d90fea1e7430c81ab02850b660d4810904b20b642fc82e504c612bc4f6844709120274302850e8bf306a43008b15095e12b424485eb0c250b6630887e702861e32028c8b700061efc40f8635034e014203ac0750126024416c809302120964423879d005e16b417281ab090e28340ce829d03f62c2445d42d98c12042412c82d9005e16b420f8465090e110c2fc86138f522b0c3c242d985b22192304c1a9021217ac25685ad0f1a0b94130827310c901d602588b70122024c025807502121efc435881f1202069c30440758126012c08487bf00ea21aa305cabf0b4d18260e085ad14c91816063841280a309d405a8b15094e12bc218844708ce005404c811300fa037c0a580508c0711c44eb45f985ca0d5450645a9868a10921aac29d07910b2e17281af06a90a5e186829a8097012c1558265052e015402d82ca8b4f069c08844a5838206360968abf022101d62d6850680970cd413285f900960154161829d053601d40498091060e01dc58c8259115622cc45d8619068e129458a4075831a09942fc804b05860a6c02a829d066a096404985a701220c1c03b80750f8a16a44c64075963209641398a91095a0cac313813b00ea24da2d3c2650bf2012c02a818d01260b0c14d829d066a024418380771632096430187b30b4e251a301c2591522129c25784ad08621224195851b0c06208c3e184590c71180e0fd8347033a14760d387ba8a3721bc1a38866831b09942fc804b00aa24d419a82c3031a0ffc14e83350536251404982f901220c1c03b89730a360d1c4b5451b90ca07ec1f3851b0a3a12b4244825f033a09d40d386068be30a742f845ff80fa008a2fcc5ff012622c44558b1904e617e442345ff812617fc16c892f0f66069c58c885f0b5a11942838111025e23d216ccb1904e617d42fc84670852122442e878d0122069c3f3811103360d4c16c45ff81222c6443285ad126a17f624387b9034e141c0cd8819038223ea2fcc02f06ae2a1c25c85f7853a2c0452145f584e612e425785f394862c0c54845ef868e28da2f4c307053a17ca2d7c353025e0dac23445ad84b22b1a2d5c347084916a658c892f0b4f069c4a785a910bd166e09781108b3326cc19a89ae86cb0d944a34507834e17aa1a9c12f06a507a609281e902410e060c985a280df03a4037435784b22d221a9c1c102310b660938aab10ad02160e8812480df1064225806f0a2e02a203ac25f094e13341a98a9280e32ad458a405584b2012c14b82b105860b3419a82d900ea166c04980911612166403e8071010a168c1c0805504ee26c44c589af0f9e20d41ab891087032c6431d86470c2618142d5864880eb0a5c16182b11632166c03a42d9866a0a5c16182b105b2166c04980911612166403e8071070209d402a4381852e0ac412c838104e6141c52145a3824204940f481488a0f09cc12c8b19096227744ff849d0a0e168c1b58111034e18222d1c127025e048431285af09ad141e32186411502049c09781210c450e0658c863f0ca2185c30385ab0cad0b6619a829705860ac412c8b190b362c2416c8b3504b22c64572861c859b012c14b82b10b3e0b3431483810a0e02442cc807d00e2015413b89b28a0f0a5c16182b104b2024c0488b090b3201f4038805504ee26c44c588830a0e26da02aca43096210bc4ff8017002a0154093813b02421eb405a880a8a0f0d2c2d34381859a23441668629117a06d40498b0911960a043d0884b11aa06dc13b81ab03f6168a16cc2d9068a0d2c47542d991d20d1c47642cd852e0ac416682d904ea290c258842f13fe27b402a8380875b04ec1d6438184ea0a5c2cc807d00e2005c093813b02421eb42c9892085b30a04166829705860a6412c8b190b3206d403882d9070216b428386348b5b0d2c58486388703191431f83810c050b6632d86430ca6182c16c81a904e60b942d642cd852e0ac416685e9148607ac258842f052e166403e8071002e049c09085ef11ca04c445245ef85ca1e722f4c61f0c3a0e042fe45078006141c5ae80910bf116be1a2834b16121962283c1a900062d7457681b9038204942ff443d835e050e05a814280eb096430d88cf119a232c1a2807486cb0d144a44055800604b453d8055002d0b3613a82730c39012e025872684d70cac4ed84d5095a13744ff836504bd012e135804b053a17a416687370e921b042f781a70276024408886db0a0e1182166cb19059a09ac025829d0bd20cd42d785f70bea09641398a91094e12bc25684cd08ce122419586f1034e1b242f3813b087917d62fa830704ea1bcc58a45f78bee1cea2f4c5e90e0508260e28a3a8097000c2cc804b04111bce253829b13ba2be2135c2ab04d51bc6088819b024e04bc0dc81230e1d17de18385f3853617c61588ab68b5f0a7412c8335163217c42d78a908be3096419a8b1900060cbc363873b14421da43b881a70b521bd22f4c7070b6709cc290c52104bd16be2568b67065516ae0d385a983f60d1c4fb426b8b3e0cd414b82b104b22c645848b67065612dc13545a783f627f22d2c34515d90d5e1a283568b3f167c16644b394fa) (ReplayFast.packedGroup 6 0x16523b1c04b004624ca1bec38f06f91d6e049878e8eb3024c43a43b981221fd20acc09301221f92065c403065a0fa405d83b902b1012e06588ab0096032c3044741869216ae08484df15da119c2d5471b81221e12378c091103d1826048881288a702443f5404b88a61824065804b0de223d403589448de3166438985fd92260cd448a404b88a617f4065810904b2141c21180330095181630289468823222419a8884867f1044207833e83331194243811114da06622fcc5f912c118ee1a289628c13114c2fe83490c121c4c0658259034e042426f8aed08ce06e42d38a6b11e9182606589448bfb032c011894288a7032c3d9417781261e52010c02100ed026607e80ff013102e60bb84530171147e04986f08a1b024c44842d981261e4a11fc0930f2d032e11f85fd0c76143413982d90196182428f470391660cd445b451f81261c0c19a8854819709cc084825905ca06ac13084af095612b4223848909c20cac04e819b033a0edc1a78215092a08ac28f848f019607f216cc63b05b2143413986098212032a16cc5fd047e1c6c30482e501220b62304c0930122182238dc71b066a143413985fd0e26024c435885705ca2ba4283471b847e1c6c39fc09110351c6e31d871b0066143413985fd047e042412c86e30e26108c25c84651486169c15b82b5024e23f4396851512e91c6e11f86778126219a286c63b0bfa08fc33b83350e362394049809105ca214428687fa8e3719dc19a863b0bfa08fc4b782e50126024443282d90a1b00cc0d5810904b21b8c21184130a06121c22083b7076a066c0ce809d013607140fd81770a1a1252381c09310a519de11f896a8c7717f4084802304b2186c139863b066a1c0c470809305ca06ac33b884e8e0718ec19a861b04e617f401181a712ca0b941308b75095a141c47c467784c212bc223848900020274063c0c7033918fe19a896e8c7708fc01189608bfb1ee413985fd0212032c02345f9866a259211fc1090bf208fc13fc03304fd187612c8a288b1b16345034439887211922d7c459027610c423085a68b5729b42d3423f8c3617e401185fd115e069c04888170b5600bc394861d068a258c11f85af11f108fe28a8b1d024e06e41b5823e8c3b0424011825909aa2bb41b581b90382049c09188f88c37008c4af45fd80461eda2fcc1090046024c432886304b20d2414f8a288b5709cc084802304b22a1c13f842506b2279c0d387b684ff09645a7404b8126217a011c27f0046012c2d5802b0d0916ae0498023108d10f6466833511a109fe13f8023115509fe21e8b19004609fc461443d96320964209844104fe024c01185f9087a0cd447288510b561e9221ecb1904fe008c21e88e28b570b9430d443d84b22c6400084b904fe008c21e85ab11cd17e6011804b0d0909fe12c80010be9015617286c2806f267c19a89a0804709fc04880370bf2008c02a8824804709fc12c8091006e024c2fc87e90056041400084af105e0cd441480230bfe20aa2fcc091006e204c048809304fe00dc08282590bf217d4000802b0fcd17e6048809304fe00dc08282590fde00ac21185fc886f024433b427f809600dc0488674808718fc3d84037806e17e4497402384b2262c08282650006264443887c5066a00ac070898d13de104c0a9843713fe043c2918043024e18ec03e827f004517e601b80930bf21874381806b0352041412c8707084617ac47a47038c3a024c01b810504b2252c3d9885f066a069c0158703128d1c4e1a9812f0de711a44ff85a68bf3024c01b810504b2187437985f908461c1e015885e8de71f3c0d386f28e07054c4f346f3820a16640a989e70056220a30ec0370c391bc644b8335112510f6183829b008b0ac424d4037808a10f401b805584b21654015805504b2041400085f50f9501561728652806f10f4022810504b206a401b80550bea01ac2f580010056195e0498856806f01140d4843d020a096404985f9088a12b4211802b006e1e322fcc1a9090e17ac56188fa806f0b9404e803704c510f6022804b0de2015432b81a900d617ac3444045820a0964379804500aa17d4000802b087a1656049885c887b11c41a9843d012621aa21ec04b066a10f4023c0930f1901163798595134204140258259066a267c04982a502a6011443b802b008d1656379896f066a04140258259012601140d38865005617e44f34045866a041412c80030f2a1f742ca802b054a054c23289ef150e043c21b827104ea0112379c6f10cae0154238804b06a61bcc37dc3350d391bce335843d834e10f2378c04b0d2d0fbe20183ee8cb71ec432cc1af1275195e025868e8ca700ac08281af16a51946408808f10b9191e01580008c871e6c19a87968c7f054c23a46258882120230fc1930111187602586908c3706ac503461783220e6a309ca01033918263f883350fe5181e0d485ea8c0b0cd44a545ff854a2a422fcc15312d517ce0d481a70f7d165612c866f08af00ac2114045824e181c2ff8044887b11942f58113079f23f40a9868885b3069c40c827316ea098440284ad0a0d01ae5618a0506a5014620c806a8097012c028892e81a3034422b8486859b0f440e28a448097012c028894b0f6606ac04888130126217c13281b5079e0b34584805b01d206dc4a780f303f6165203ac4870339014603a809100a2)))) (q (q (ReplayFast.packedGroup 6 0x95c21184130bd623ec02a87a882e700840b98ac3090627641a9809310c905ce32b8021035217ac0b98445095a140c049878d05ca027413183b701be0a741f882db05ae0c8a0b9c46709121b2a05ec023017a2b0c24189d906a6254a05ec173017a06a41d480230b5200ac01988f70d2625442f5859f12a61ed4256862b05ca2d5a2d4c02311ee06a408282570b5116c616d82d70b6118ee1728a068bf30d3426f45a9884617aa283c2e5161d0a1605a809a82e7008c0b940bd8352041412b8023050a108c05e848715850a1601781738126218205ec1050046108c2f588f68043008416c80bd00420a140b984ed806624ca0b9c173020a1904142802112650a160b9828500420d560258722850b0a1401082d9926e0cd449d428582e6008416c893302e6041412b80bd005e008451985a9127105ce010876e81eb09ec5894021817a008407a8173006600bc14287130d7a012c3db428592be012c395417381ea041412b842308e20d4c0b9872b00960a14148c63f12d50a16082864112bd05ce0828257082e112c0e080e9015103d601180cb8f6a1c4c4a94021850a05cc14280bd0042032c05f8291009602bc276833501ea17e41a6897c81eb0d5407a44ed81ea02f405f802101960a1414880af0096095c2d5848d8f8a258207ac28501e90a4639683350e610a1605e80210196095c00182910f52069c38788fb009623e4019829f069218f4276862108ca044c0a581530d12020c1424291817e12341488507015e0d542fdc3490c75141e24682910bf61ca2148c257146619dc148448d891a141c01987b68a0f041432087b6891b012c35e44398276169a1aac2570b55032e0828257005e03a4209841713fe032c07a85a7024e03340b9c8fd066a240207ac7bb066a1efa065c02f020a095c20989ff082e03a416c80cb0b4e049c06688f911f628cc1aa40cd824606e453a40cb85b200bc3db810504ae28cc2d487bc804302f401180f5019619140198283017e095c04f802306a2254c0668727034e18f431580210d26054c4f284390225032e05e80f50066041412b80230846032c33385070d05032e05e80f50066041412b841f089a2d1c26180e9017e008c14f8349144a0a4c15c82f905f602a40e2895912ae2574065895a81eb008c32282570c8602fc04f8023019a1c9c4a888f701ea12342d540f582ea0b0c0b980f500f51a0e48d83351231199e3c787d28c8b1e4c4aa464384ae008c06688f7005e169608284230a0d147e4f08ac88a1b00cc1a4829f0c89050e14f834900662a5a05ec1430126217405e851f0e26190a05ec0230d060704082809f0a1a0a7c1a482d9152e00b42d283530e2611c435b8667095a2a6405e825e8b4b1e540d3825715d914360118683020a095c28683530e26276435384d68a1b008c34181c104ae14343ca81a70b4a28cc44a46838f221c4c445463d946a04ec23285a689db12b4260823f89da097a0a1c6570126050c11f88668287050c049878d0bf621722d5c1a70b5517ee0d382570e810b660828349053e18f20a1c6570126050c11fc33510d5050e42e814305b2095c11f80290bf6218a33bc1a70fc917ee3c68a330cee069c12b87e5034e095c34185ab068e2d9444e42d985b221d402586ee85b30b6412b8863034e012c37b8a330fca1be216cc2d900961ada11fc105084608fc28388750f2e28cc2d4887a847f08fc16c85a90bf51f961a285aa81a303440cf47cf8066219a3e2c34d12e91eb60828af68f372c640004799869a0caa186c30d05311e5e43e833510f11e4e19a89588f1f0cd43e847738d86104a3b7c02312611d6e04386608eb3095c152802914191aa61a487b68d4f0d241a287930bf728cc3cc40bd8bf609c405e443f868a10fc50c4645820a2a5a1c0c2571419007e16281750a2a007c1c080788c830a7c1a48a96803f0b140ba851500f2007c137463d80622a5a30dc2ab053112a601188ac815f05d458e82c5015e01ea22cc02f0b5110de02586fe882b07045054355805e108c238842506a60d1447f429180961cba13fc1fb12b9050e0118860819b008c3da404b964e0b045b4403796322b8a011c03704fe012c01182591632230446283350126231c45e88c310921e7c17282730066105201bc27f006e012c011879b019a0cd43d287a10286024441241438ee606bc3288033020a0b941398b7504c22bec25484af024e12fc223846706ae281c21b83c9053a0a444168091100e145436c40cd812220aa01bc76f0286041413f804b04b2033401b827306aa0cd422c82e504c212bc371859488b309cc04f8105009609643c7809300661b8c2098a87097212bc21782a11486098422c86a905620adc5b880770c890d56066803704e6027c082804b04b2024c43c80330dc6104c54384b9085e0a8452184590d4e0ac415b864100ee1cf201bc1050096096401b82e50f2e00cc329841f08262834352844313fe0d52066c10500961d6c06687ca828709fc30d802300961d6405f809f020a09644cd8335133a26243e481af04e60b940a1826103d6194c31e84af05621a8c1ab80770e711d8e04887f684ff012c3b18b1900462304049827f10911e96048882e8f430244414479b8122209a3cbc09310ed1e3e049887c8eef04bc4f44775812220423b9c0910f0d1dbe025892e8ec7012c3b1810504fe) (ReplayFast.packedGroup 6 0x61e1688187054e131c23d815484cf2adc1af8b0c81eb2a2c098847301e9025610581e3092d0066217812d012a0062111c3a105c106b608281ac826b09dc133402586b20b5401240c7826a0442012c10b06b20be401288f306620cbc18982ff05fa0c04111890511f2215c231834f03f6031a111c22306b2042c44f831506220eb2149c02d05420a4a1d6c1130216227c002832f029601641ba83ce86b30094198800705d20b82111c10b11e6040c44f41ed836e081411b80d883670cc40038b068207069c3d44025821623d408589010fd6042c44f88f31202009413881a904c212bc25584670912138408983b70206143c16a83f1021623cc44f890103520cc40fa83ed120a0f840da856682070fc40a5810b0662001c19782e1062215f41ba836111f9009608588fb0216009413788f711e6227c48081a9036a158413988f4804b042c2b988f704b20ac444f890111e606a40028103065e23d41398561148612c44ee89ff13da127436184d70222044c54883ad024e052c1ac829d0c42009447e81ed06ea088c0d945738216240447982ed05d607642cf890307a20f542b94235846a128a3f5c2e50f51041e4a4816911e902d6083802901691fa60d386bc810f00d404345f984b617e23ccc25b0f311f9612c84228dc7096c37147c584b22d2a3d2c10b142d114e04984528f43042c56e424f8062093a3cbc349151d1e563858793834e1ed23c7c1a70f711dce1cf876f866a2b7a3b1c3f907d11d6e19a8a1a85b700bc387410982120b6a3a0c10b00111cfe1fc83748bef12dc2fb464787e2052c1ba448f891e07f2051c0fb01fe028a28cc1ab0f390f9612b8646818f27cc28c819d018e0f92384c34712a91be64ae86f7869e2542378c95d0696255a351c03100521a8a377c34d069e269a35bc02d0cfd1a9e51989328d070d3440e4677869a24e22d0c34f10450f9e2d083e68ccf0b94534443188622c4a22bc25708ad195e0d881ef077919461a787c28a1b0d2c2864643800e286a20ac3f9082a092a320c3f9077d18fe0e18a0a816b278450540a7816a029a31ec905069623fa311c9690696258a2f2c9f912f516c62d8834f069a27422d8c9c7069627120b9c10902e51636084858c8b57001c50b42338696208a0c7c18f046516a61a289c88b3f20140e28902847f0d2425784c3047d165638485a68b1b1b4426f451f805e03a420f844d0151143626d83c78a120f1a254c0310e1d11b651987bc88b30d1c4c04437962e2c4a210c001000e0b7616e8332847f0a7c019823e882b0fa4205c23908150f5e162817507110ee61df83bd03de0f5a1b6c34912d1031e1f880c684d707ec45d40c783420efa000c091000103060d588dc8003030400080231029030606087b104d602440634355820a04bc28f40c786aa0414060800106da20ac19a87a505ca0ee4413804b018e1b621dcc355018200041b6882b066a1e940d782e50f42041412b80330ee50db6060800106aa041412b836d104e012c51986d908b220b21b6c50d06ab0004060876284d70304000865082872c645a440c18122030400080930fcd03061aa8001018209ac0a182e5034e0f24361825702122e0a0a1c14306a2000420a41438122050c000881a8287030401981090c8103061aa80c10002050c20a82e503561cfc1dc836d0d860f221b6c001035612040ce81f503f60cb40488823060e2c241b683ec882b1bc4048833510350306060835580021c6a060c1430182000412b8a3304d60d541a285ab06f90f26048881886fb024440240c1828604240008257146609ac0d38355068a137c5768b47038603021aac091103909ae00083b8828700040488816819b095c152815304d5031e01780cc8183024402582eb0dcd01be12b81071419000606380010126050c423879d11661c0c454833505ca06ac0da80c100de00cc58c8257168616c2060c14301260004423879d0e0622a40e080c082870d540a1806e86ab0d540a1cb19012600040a1884686ab024c000825706a9030658c825705ca06ac52e8483090e112c2228423013a030405443559632211c45788a9086e28cc01788b5084611c420a42db8382299a16bc41502d20d1459d846c82e7070421040cd84ae283414e82db053101be0378001113d01be0638001019a1bfc0008b190126095c42388af005e1c5c20b82b100dd033602588ae818f000425440bd83562bb2059c1af05ca0332010c34506f9000606380bd004202cc019800105ad0336150858c816703340b980c7017a00842cf80b300030b9412b8653000102ce1aa84ec80030b940d7810504ae000c21180010826283423284af08820a7456c826101360f240938271016602d42ca459f8d7e012c3e440cd818e02f4010810504ae2d2401784af019a0b5c0828257082611042118465000606bc172865315b22834130809b024e04b414e827101660f242cac0250bc9033606682d7817a1ec2066c10504ae031c01784130882108c2328417169212bc07480bd0042000c0d782e515b2098404d812704e202cc05a80cd004a188a0b9c0bd0edd031e2ca80bd80420ea40828257017a05cc0638ac30906121c4ec842306a600bc015803312be012c3ad40c782e6008405e81a907520b5c017802b00661d6c02588f912be17ac3db844505ca1b0c04e8481018d0b5e01081a9020a)) (q (ReplayFast.packedGroup 6 0x32604b81a701920c7418982990f6d032604b81a7004a0cc419787b7057e0efc2f94097812e03240d0831d02b903260d98097019205761898299126503260128563029e0d44198832f0ada0d6c1b085690a9e06440ae82250432032418783bf0aca24bc58d893a812f053c1a88025012e06cc2b181bb0546153c347836100a615b20ddc35102be0094198832f0ac6014c14f856d06b615a40c8815d044a0864064830f077e26441f982ff132503262af853b0ada0cc4003856701b60fb406483e110fd025e0a781bb012e1a3c0c3c35102a60a8c5a040978376053c1a880530f62061c04b4053800a0c8402c8053044e0c9a04bc1bb065e053c0128331000e1ec41df81af13220a7c2be80970a7e0c5417041bb804a0cc4197831d062e1ec41df865883431ec40d7802506620cbc49d818f85d20efa0c4c32700a5053e0a780e303120ba42f94189829e038c3d88187835e0ba449d414f81c6053c0c385f30cb5061e0128331065e17920a7c51d126d038e012814f0662001c197818701c608841df4187804a053c2b28331000e0b8417f8301036e157c0ad82e50f1a1f0c0fd87b082b724bc4a781fb10bd053e0128005065e0c5c18c831b061e158c29d803d01ae153c1ba8059119d00f62b3853b0ada0cc4003855f07da00f2071c331000e25dc583814f05c20c6c071414f9276009417f8301036e261443581fb0abd038e012853b000e0cbc18c830f06ea159c06b855f01b60ff206bc3310432038c1f4823901ad04ae09581a7035e2682095c7df03521f2a06bc203017e035a071c00703d9035e01285630ada08541ed81ff031212542a7852702b6116c01a80e28113087c4234025800e00941988b06807b03241f080db10dd00960c38371031e238c002832f064601641ba8657004a154c2ab85390aa2035c01e853102560d6c2aa819701120e5a095c12b128e0a8449b897b12c207ec182886682570c0c46a88d081af063c1b880250aae061c2a9832f06ea001402c869906b607941cd8554804b195c197818f06e20dd4002818700b2238c19180250a8216042bb80410d3200ec18188e50d4100ee348829f0d29009632b832f031e0dc41ba8005030e01640da83a90342084c29e853f0aea150c01d83f70d3225ec29480fd0426103401288b3126e05340fc8a51025606ec385403b8a86195c29e81870a7e238c1b881b5000a063c02c832f06ea0f74109840d06620ef41ae857f01ae00ec29981970735035e2ba86a111c214fc07e8007004a1a14347814f03f6087c07180d708b6091412383cb037615c22a1c18711c60dc417f83228a7b0cbc0c7837106ea00140c3805911c60c8c1b0853d0606234434c453d86c2238c1b88187000a063c02c832f06ea0c8c32b897b0a7a1a64468830510a607ec49b43dd86620fac2a183dc8a7b233c29e43dd8aea160c1ee897b0d42054c45d454386c2233c2a1853d07ba25ea32bc21706e2238c198832f0cae06d20c3c33106e2238c19781b5077a07bc0c348e58d221a3c14f81fb0d2a0c1433f48e183f21a3a044c553007a0a94151853101122c944a14853843e214a1fec0c910d50dc618988e0843f19fc0a98866807700ec01e8552831f06d410f831d06420ff40c7421f843e238c198832f0cad056e197815f06e206440ad48e3861e23820c7c15f000a014c0c7805891c3001c08281b491ab0a94151894291a325841508946919f010434c48cd800e008c199446b93ae283c054437b869611aa0a0c38f06f611ea09fc13f028209521f7c3a307dd17961fe83be86db27e41b685e4890b045c242849a847f1b0c11f48cb800222aa1f2c3e50d09231e12b88c584c6230e4f684d491830adc51248bd875a121c55245fb860e0a6a246c5fb0919229613983ce913b0d1c195473f866a1cfa44ac2570f35224607484010a95221615884729107119c26d487d83521c2a2b0c29f0ac121ee12d802d075921d61a485b090e300ac1d64855825a0442428c2591092045a427c4b5109714245244849875a11c2301c3ad0c0511564ee847a819f033c22a84de906b0eb4532482f89c6120a2cac1a70b29031612c80c4905b04b42cb482b8a1e0eb424340c58f360312414c3d115ad209e52488258a12135a403ca430f3612e23fdc2b714851f9612b82e50fc91fce58c8afe826b2c6409a452b963214aa11acb1904690f9658c83e48a1b2c6428644579632115a3f7cb1916fd17e658c85f88a3f2c6428f475996321d623cccb190f311dde58c8776819b2c64066461d963218723f5cb1913cd16b658c85ac86af2c641ab47e596322832371cb190fc91b0e58c86e289ef2c6427b459f96322cba1b3cb1906cd109658c84248ae72c6452b4185963206121e0cb190781107658c841c8ac32c6454b44d99632136220bcb19082d104e58c841289bf2c644f7441f9632107a26dcb1909bd135e58c84da89ab2c6426a44c79632276a195cb19065511ee58c84d688372c6420d44739632278a211cb1916590f4e13a83ce83e70e8c0f943cf96322a1a1d6cb1908450e0658c8380839b07341e94359963212bc25584ad09121384195819d07be0eda168cafd14d1099e091818b024905b609f816d024108861898104830f08840d8410585d2088a01cc259025e04141398ab7161a099c52184b113ba27fc08882110f8a00e40c3828b09ad) (q (ReplayFast.packedGroup 6 0x285a0f3c40305fe1dea0e6c22b03c207320ebc27503a504fe000832d09be1e6c25f8067895e1e5a026c04d147d01961568b2480c704fc090406184b2018423580a908a21134032841e80c3096403084b90936019c031860280c310a4204806113ad06d61e88825078506c61548298828310c423040f1869e1092064c3450281008e09281e90b4609340eb402184b600c42d240018002096c010400187f2105400081b10046182407883dc804700040118455082a0fe447a802f019100861f080210002116c5198948820f04bc22440f18e2622aa064c5a5115502be0d386130b4d008620a83dd0002008c22a80f1015e0fe421e809107c206d406488090ff205a401040c98002008c22a80f1015e0fe421e80c9005e0f840da837701d2041c21f40c987c202bc0da80f1004611540008453019209041ee40af80461154057802f0363024c24540c98002024c20840af87f20f7401188cb034e08ec0d880c902c604840578124836303c424a40c986ee0d441c783950ad6156c0f380c9036108ee1f0837700460eb423285a7024e048c090823b02f6094c04882eb03ad090616b809310b106d6011845500020ac415c8717121e05a4049809105d61054440883306c203a423540f19196024c1ee841501e21074000806b11e903c61fc8415035e0ea420e800110be06d40118455013e00bc07480f108260eb44ff83b081e315141fe80f10482049224ac0010c09112622485a6887b166421e85fd02d204bc3798ada8047232c011841488ef2c7428a80af8372049c2ca4023892a11dc000802301260fe40d3894111ea02bc36885f91291125620a83f907ba232c00087130c11123e44185a68917000442f447787c2012c22dc001128511560008724889328d4232442f80660092215c25b075a1e6220ec0010c111056000892e87fb06d42a2823d01e10fe600087b287ef070c0978b5514e506360e1818c87cf096c1a484da87c30004011894086c307041b043dd800225121e5c03107590efe0838724877b06a41cc439b800a1d6a056c23d01590d7e33f868f03f61a8201fc35f007d0e6609d8110872f0964403423584b608d20d0c3a703410e461418874870f0b1413741bb812606ea003c0070bad0dd612c87ee86e30e7c20a4361838a245a1aec17500f50d6e0a9872c812f025c3e687cb0f3e1e1c3a987aa849713e41c8423984ea031205cc1c1038602e2060c0c1132e144445f42178cf607043554197832e0e620f7ca4f021d034e2478496818303040d381a90fa5030606087a2819f0fe419a839f077a034c0f787c7019d07960158674819f1cfc19a83f9073e0ef4069831103de033c1258239042e079412a43318d720672197c4ff0a1d074e12b880683a3074c0e88254864f0f9c552432384ae09cc30e85f706550c5e01682a109b10c562c98a2d15b104760c5823b023904d612c8134862717a4584430f8ffe1fdc0d58780861b09a425b8082839710ac250848b034a072a182c12d025e18ba146c02d0839081e0d78a69025e163c28140ff888e140a07ec02d004903ee1398b1081a70e7c19a8640819f0e7c3b1408384b20caa03bc02b019d005600385d705da172c07f80fb014a0c3c2244007800e16dc00a85d4800f0c3418982b10106000c003809301220c142e685bf005e01dc2e0408386260ac418682070b9a020c52385d881070ac410385cd01a604040168031051a16fc2e080830a6a28c2069c0fd020203ec18485d9005a00c42df85c1010628c429780d30a59081e01580330b7e081c2ec43138baa17741398a4309620c3e22085c70ba202640d385d2861b175406282730bb90c16015800901261732181c32f0046002200ac0ff020209d423b801485d310bc22442a3869218c202cc27300b10a5e02289ea84a3069c12e4249833618941424247874a1baa122c31f01b1058613b81610a4508de11b8273153508de30a888a844b09ec11240f981b203e406d4227968a0d0a112c1c3105108861a78984843f0d2414f861c84330ad45678798842b0a5c2f8830c842712dc2568a431606097a104c3b5093e1352101c347019907b60f6883b05da26fa0f6c2eb05de20da0ddc32d061206ce15f82e083430c1c170419188060e1a064c24904a205ea04bc09701921e0a0c7c03300561a520c4c12d030f070c305415d8f221fb4426888b10e61c4c42d40f9846e03e20a7ca23145d038e1048aa481af2b2c26b40c9838a1eba04bc1c103861e2a02cc455148500f612d847b13ba1fbc1448a42803309d400c403b834e1f02012c25b08490016002803b007a0ba41988007004a014e18982e0804b0cc4012832f077e001401d803d9152146445b4005807600940718005063e0c542b1829911560a7c4574005804a00ec00285650f3a0164455400580a60094187800500790166029803b004a0cc419782e305ca0efc45b40538662001c189804186320b82002c025063614ec18b830f0ada0cbc002835101ae0dd2002c025063614ec18b856300760014029854f00b20d84020868680a700140af8219031100ee0648097029e0d44012831d0626014c2b1829902be153c0a9803a8193025c0128331000e032458385628193009404b856d029e0d441ad83610ad2185c2a740978192025c0128331065e063c2f940c98192025c0d3814f06a20c7402981870cd5) (ReplayFast.packedGroup 6 0x165a0dac0110369022e008808a897b004441344bb800a13aa03bc01100ed12d60028ad48943004445e40d78022035a1bdc01106f5053e002814e893f004441a44998022227224ac01110550d660088358891f0044438448b80221fca084c011021112160088ac0816b004405a447b802214320b9c01102e50d56008835488d7004428f40bd802202f222dc0110eed050e008814288ab00442f7445380221faa228c0110ca511260088b46887f00442cf436780220d9a21ec011157910c60028a4a830b00440c2442d802213f21e0c011078110960028a20883f004451a44178022105a209c01108251076008841e8837004426d44158022135a208c01109a9103600884c6865700441954407802211ea1ffc0110f350ff6008841a8013001400443f9802227d21f0c011141101be150806e874709cc5488ab7094e0ac42668a9f166d0bde17b885e86ff0e8c20181e7056212141b4816303210bde4318395108e0f8417b83f908060ecc432812f07fa0a7c430836b156e11a4158837e87fb0044446827315060caa17bc3a3066609b417b840306d206440b1886507fa2b6a1b4c36905fe0fa217bc26d05ed0e76008888307390bde1d182f710c50ff62388469096e27fc538839c85ef2184434834d05ed0cce002833287f3219c14f886510c221a415a8ab687c30bac1ca42f7800a0004435885d03520f1417383e10cfd04fe008813e81730bdc05c43f58022224c3408349144d0fc6008882c872b0e5443643eb84e600f430e43e3853e23021e5c34f0692226211ac27504690eb600883ac872b0e541e543e1946218421e5c3cb10ad0f7e00889fc8797218c42383cb078e0f761a7886e8797070c42e43c7802221740bd8aec878b0a841468aad15e10ee617687e687670d2443343b190ce219410f8860873b222c4478b8110e50e564368395108e215c431885d10ce21940e18349073304bc194439590ae0e6c423886b10ba0fdc432439185420e021c7c12d06510e161e384b486732ca4551432980222842193c011054a2312192c0111186164a18fc0110b190c76008812d091d0c460088aec85e72a8c5a2811080a70e8402983b883b727fc0ed420980220822173ca55149e2152169c0111092282a078c01101e1071e17181c685570bfc082427d800a28c2136c0050739096e0e181c110750966384895c84af0ad418b41b7825a183a0d9c01113bd062e542808282f7069c3c6415f838e24d208ec3a50365042e0858a2a8203004421240ab8fea0bb4456401184b6095c4a182fd00220a62046c1fb033901260028b4c8023096c12b80111285006e0c980490036023202fc401064d01363e887d507e61f4a013c11d1261004612b83851466252400883b304ae009c200894e804f0e1412b82eb1299004612b8259002225041d98a3305d6101a008c15f0732156400886170b11004612b825912820c441d9815f0ab20c742c5840d00be15340bd825704b210b42c3804d0a6e0404169829b04da15ec15f80110672161413e82f3097612f4264832905ce0c941f9854b0c9202ac013415f82f6057c12b82ab0d21057e12b815e82f7095c1cc894682bf054c455411d84fe218202fc05f070a0bb412b881280bf0e141758257129a0ecc12b894f07620e141d98407013e0e3c02582fd000a186c16e861f01e6047402f40f3863e2b8202fc38f05fa04141d98407013e0e64079839102f610042a585370aba017c16b815f0ab105ee04f80f30732095c4dc88870e960fcc07481b70632152208ec257031604740bd81790142056c2bc856f038a0e5216ec00105b90c7e18f80f887630ec41c742e9838a0e32053c0a705d22c4a1d9c005071e2e1c0008b4c8763095c12c8a3312810eae097818687330e3c0d8c2fd03610e564c98401131d0e4612b8889137626f4448874c871f096c12b8942836f095c0d081b702b6151a1c6c0f714b90e1612b8259128100961a4802480cf130c033436183f61f0a098caef0a2604c21adc2571186097a19ec505099a0f44568833d07fe0e341c2434385ca231a098c13106810b5e330835b0dfd0ae61c885b1068e16a2064c40101910a9e0e4884f14e1083e1e8820f068509e61a784da84872a9c0aa8470842f0e645278a6e818f031c347420f90961392063c0c70d21055612d83ca818f031c37d8698827300c415b8396818f1a1434b81a9018e04e453984830902141402a8a490cda0bac3384139818e1a5c3428139025e049c0dc81230d16083c0e28154841f031c34b8685027204bc09381230d160bb433941398d2e1a14063821704f206a4385811108c627cc28784e108ca12b4230850513fe095c09c820f04e20b9433681b904ae049417582ed04de090c33881f5065a071456883b309aa0f8c1f883eb0cf9083e13183b5076e083c1d583df07ea149426282a705160eb210bc1a90e1604442308465095a04e4588869305d60f143384139827207040e2868b02ab0bac346413982720bb4177868b03861aba09cc6730cf2070c1758216818f1a140d48697018e03ec0aa8139025e19a20aac6850d2e09cc0aa882f14e505563428697035206e4535813982222d6423040c78d0a06a434b84af095a119c24481110226031c2878a73025e04e4106822b02aa133c2f585bd0b7612620b0c03902c1093618d80da8483024c5c3423b800a))))) (q (q (q (ReplayFast.packedGroup 6 0xa841498aad07010cbe0d4832e88eb183413e867487e312b43ab42e792be1edc389881681670ef40598027012604aa103c0290d2907be01880290d59071e0e183ad0a2611c424381a51552275c5018129020208b40fe834d02d611fc249412b825607bc39283bd0166009c103872b038e2ac2103c20705ce1c9c330872b005a04bc21e875485cf1c9c35e827d05d6069c2f6818d0e6507be23a812b877a081c0958943006213fc4a2412b877a04ac10382e7006207bc0d3810707e2144c29e857312a507be0aa847103de0d4c3dc453d84fa0bac31b45398f820bac3da42e78a32069c13e862d05ce06344a882eb12cd14661de87b6873f176c248412b840e04ac28c8031020e0ef40598027128a0e7c150838105c62ac228cc20702560ef40d3839f091611942cd895e873f1a5434b812f0062131408081a906921a74063839f06651406097810d092f042440c412b825619aa0f7c1ef092d04ae1de87b70256081a0f7c7b303de1ee224bc7b505da1e12095c57300520ffc3da812b05d61502103c723092e1c8c21583bd0166009c49a820705d61402103c93d15620b8c1cd893b040e1ec2280c92f03de24c224bc42b0062009449b442b877a24ca059c51f01650ede11d853486ab0cfc24b40cf806610aa059c355016614e41de854700660eb423880cf0a961b6a067c3ad08e215242438465074e0edc06786cd0b361b8429e873a819f0ffc25783ad08ca033c1718261070209cc14e873b0e7e069c5694475877a1ca2059c355077a1ca401980b305de1b0439b85190e9d02ce1aa8033075a119415586cd0b3602cc36343b780ce1da42a1812f0a8902ce01983ad0a0211941d380670ed20aac3b682e5016606bc3f28475076e199414e80870c8d152e39b83530e91152635a86bf06a61b1a2a3c6c50dbe1d7c38987388a8b0eb423280670b4e1cf22a1c6c100ce1b2229ecac30ed914e61aa872705d61c8c39586bd07561cca29ac93d154e20421aac3550a7a15cc017841713b2112409585390a860bac29a8353020e1e2229ac5351071150e017841713b2150c1a981070f15150e29a883c8257105c4ec81c315520f9c24f812f034e04ac1cd87dc8a7300bc29c82ef0a8325c408387c08a7300bc20b89d903862aa424f812f0f1d13ae0d3849e86ab14f41de84eb005e105c1aa89630a7200bc3db851912cd14fe31f896689d70ef429f84eb12a114fe176895083df04bc15b8273007207bc3fd453d877a24cc01783a70f620eb42328935025e2b6449d839b125e019c49b44eb85d6205c27589668a770d241f145398a72045a165c94305961eda29cc12f12bd0d561aa895e8a6f0d343d64535838211aa299c4eb117114c6430852f946621a21cbcb03072d14b64568529946622d2293c275042514961d388cc8a3f0004024451d8c4e04b418a4519834e144e0e1849e8a230e9c4668b868a1b0c1c442829a89ff041c3d944fd805600bc33044fb868a03320c2c27b030913e6006800885a700bc169445185ca1142275c1c908d50ef60248001170d089e1de813b04ee089a10cc277043113961dc83b285ef071417b44cf825e061c3c64395872a0b1a20fc34f08450f662c883d887eb17cc18f43dd838a0fe21ebc1a906210f1e26c886a87670ffc25c841313da09cc59e8100876306a420f85ea87170f5c4fd851484f30d242b04237875a121a013c0270716218c1ee884700a72174263878c804f009c029885e82ef09cc3d68397050e0f3a029c8630716211c17582370766014c1958861043e1f3c0bb4237908e08dc3d2826d076209e443281e7056211cc1dcc28b0b650ec619584eb04e62a0a11bc2eb10c105de371888c804f21b442f8863004e0f1c1d84053865612b443b888b112605dc14f84cf04be0e8411b889704fa06a41fa402790be0ee442383c70716218c1ee832b082a12dc4f980530122009c0bbc877098e05da013c4fb14e21fb40138aa480a70e2c42e886307ba10544f9886500a6139226cc41b08ce10544f986ca80a7218c1ee805305c606b43c880271661014e19a8052878f0ee443183c7108d131e0d3831e87730ee4436442380620402210c0310f590ee61dc83a710c6211c42f83b310ca0cac256842308422a6426344238f9e108a202c1a909b10ee642f839b0716218c1dc84f904f2211c432886110d6217413981a902720bcc20286ec89f729c443944f98736139442344eb8836119c20a89f3112e1b2c43b44e58836119c20a89f310d61b2c42e43b987360e2c431884709ca09e443583b9003e093c275885c89cb0e6c27244eb83520f2a272c86510d60ee4045885c89bf0e8403344db8352071426cc031093d135e15a847289ab108403343c787ba0ee41e381c510b9133627d84068797071424f438b82ba215a08bc9d913ba100c08b8163008a0e2a1cec4670bf10e564ee840680eb0eb403a42f7834e0c420aec85f10c60bdc1ce83cb072a211c26682eb09aa02440ae821f10c913561d28861099f08d426344cd90c60f2c449887907d6101c44689d905da0d4c3f844c993da1042263c3c5098d019e1ff8066898f184413e867e85bb04bc16e439d85ee0e5442382eb10c60f741d284b5073a13dc43242dd84e60ad4521803903dd09e61a688688023004413c4005800a0b7202cc01100b1032600880c8820f004408344c58022) (ReplayFast.packedGroup 6 0x922012c02501e2025437f809705da0434097810908ce10a42d383530d69043617683a10752090c370841b012e045414181c102021b0c1c78311005a05740d380930bce09f432f4095804a1bfc078802505da0e8425a82830ec20ddc04b840d080e137422589d90dae0704051811913ae0fe41888129045a05ac086847d012a0d8c2e2402581e2025c1d082ed096a00c401283010201090e1a48291066504262fc841b069e1de2078c2eb012e042407887430e761d14380812f002210a455382ed0db103c6084809705da00c412180f11191090e210812f08460d3c41882431351108601880f113450426176810887ef0d3c45d4109812e04242658421069e1dc43be806b0e190426018810902020d3c4228803107e0fdc421410980620704084815508e2142c080834f09b6239c4788a4911dd136e1a981a9139d132e37386e50da61ba40e181a9069e0c42210c1c108410c061a4834f1081095609788a8849309242114025806204040aa8349069e11c40128353139909261a4834f1349009601288ea82df00b4018866080c709540b78062829f0a7c463409785d6025c124814f06010e4626386b4829f053c155c1bd0555053e0a787230062053c209893b115224bc02a87b0829f053c17686d70e661bfc0ab8730866f1a0c40f84d90fe9053e024833706a20e4401882ed029e1fd21c8c03105da0a0c0aa850b0996009c1c8894b0c0e13cc46944cb88d607144c1860711710e4655880e505c60e440634301812e0924180872b0ee60e9c4a2803109aa25aa22dc1c508d50c0649a82ed0601092604b824908b61c8a1e0c3d10781118620081b488b71cd41a781170dfd1086188873103521bfa20fc36902010f9e1a789728493025c124815507420a0c195876f06d90926124842306d30d3c49f424982aa121c232803102020d3c4c2824904ba22ea124c1a903561e9a04bc2eb0e1e025c4508249012e0da401883ff07ce0e6c4894369812e241c48b8155090e245453e82ed1011025e387889f11e6025c12484210692107c176839b050620341b4845a883f0e6c4924097883e00c404b890b082601543d54097883e0bb4480803102aa104c2438055012e29ca22dc1c508d6009a20fc03104920e9c45189091246107c26a839b123d107e018892103520f2c176880a84930bac1244405869e2412124c2ed080a0d2412484230da9092620283490492108c38f440588b6107c2308405092f0e8425a441f924e107c38c445b901e107c36a424988b60cac0e281550622092437e4405880a116a230c92d083e1c7a22dc711083e2432202c1c508b6229c39084051255116e0e2834f00220cac24481550dfa29cc38e443d85620a521c0c03109a909e613c881a86d32ac417188fd11ea1c3c14f8031070106be1d3836880ab06bc02a43b780661ada1d1c351018d078600085aa839707740e540b983c202e21bfc1fb09960a52180c72b116220644b884db12dd0b9e0e284ea85bb06bc172809c8493069c35d41ed869e017e17d805e838f071422a41a380022b7a0a7c8110762207a08bc4c70d7904160498104820f071423d410586020412072c09301ca0c0407c40f5808e22aa059c34d1169011e1de804712be041c02380f50166053c05f830b1562024c3dc81a7022e00b42a7812d0c1614f40e08818822f016c1ed83ad082e071c26b8465022d053e083804701ea0ef40138033075a105c23284d70f1e144c08bc97112da045c08982ef0a01041e02380f5029e2ac404982e312a61ee417681a71032041c0e0802d0492153a0a7c04701ea0ef401380330f72069c24b82ed12a5041e20e844d0826110455882e3034e144c04e854310720bac41e4047808e041c28c404781ea02cc02d83bd002a011c0a78558808f041c0238784829f00cc0d14107808e03d41de8107029e04bc2d3846113ba0eac0f682ef14e226b20a7c0f5077a0b9a083c0f5025e169c23284450756069c16e804701660ef40838033005a009c1858ab105c6027406f814f104211d4175821710290b76023871b01ea0ef416e809105cd0b761de854501ea00cc083404781ea0ef404f82e7008e03d41a9846f13e611c422784b7038204bc21e8713077a00cc0168027061602a407380dd03ea2a94335827d0a7229bc300404781ea027c1de82e701ea1c4c097843d0066011a07ac93501ea15541de8093004e13b40978001013e0eb423883b681eb24bc07a8555077a24cc49a812f04e60b7421d8939127a0e8c11d829f06fe24da0f3c1e7097503d649a85551262116c27f87b105d624bc07a81c91279116e49a8555077a24cc3d8802d025e027c262845b075a06bc0a98471127624dc13685348aab1dd44088555126a02cc1de85590aba24bc1de893300661a3c13e82390c4d157605983bd0ab224bc015842b0ab70a844524559804e155e185853d15611556498855385da20421aac65504fa1ac2098c47109ce04c20dec0010c85068e09784c5075a068c0d2846508e2139c3cc810f15b604640bf81bd02d611f41aa4551805a1a5a0c3c1870f6d153e34b827d0c5d15361cd896089ff13fc313454b86920332213c42702d515261a689488a8f17cc18845458126009a2a1c0df03822a745794541805a11fa29ec31b029d0a2e147828b070513fe13e868e89270c64205c3e908160fb223fc3ff0986)) (q (ReplayFast.packedGroup 6 0x41402f408182e60b04523405f8346017c246839b02e5017e004801f11f2257c12d8329025e22ba025c1c102d5007e21780268013000c0258003003e017c004893880bf002402f8003003e258c4bf881d038a0204084810512fa02f43de40818006007c40e894912c62ac404082e30ee612340a7897480bf000c00f8009103a000c00f800900be03ae4b18869130225fc084842080bf017c040c003003e25fc4b6897d02ae22d202fc7730006007c4b18869129208fc4ba40098102002402f87e71042208c40c83c1020a207a040c0eb0012020449f8935127a0f0407bc105127503ae00481a302e603ac0a188b881d7002404081a302e60414083408180be000c0258026801300241bb805f074e02043f3400986ee0d8c02f800912662174497893d0cee24d44548ab105c6024c1d3810512760f1407584fe8013017c004886d06ee0d8c4b3834d117204141374009838a06dc1bb8363069a1234457877312be002407b8964836f07141bb836300be0fe40fa802701af024c185824d1561017e0d181b700be05cc40b88111042208c0fd840105f6035a0dbc1a300be205c408881300660ddc13c8773066d068e02580028333261452e87c2820f071420d8311091217cc3ce8a5d116d017e083817300be22e449e8143898e1f0202fc14300be24cc27685371151017e0b9819904d622ec02f88ae83330f74263836082e70ddc1a68622828702fc0ad894f125e07b44a14107874e068c083412b91561ecc263892e820f0ddc1d382ff09262a52081c27104c20b8c54a40f981f20d344a140f9845a24ba079c34b11f6240c2308900814b1004071409f805219fa027c0290d1100ee3db81ab12c900760fd801c804b1aa43eb40099266259453e88168007009400186a7004a000c51980090e51007611b8a0280130024001802514660292004c0031466009400488af004a0bac5198967038a1edc0d38595079600a434a800b0c5a04ec4af4009884a00940018a33115e000c5198027001205cc023802f146600941758427139500260018a33004e000c01282eb08d600bc1d68465146606e40e2891d0246049c2d387d8800700743918003003a154a001c01d12720024027801d0006027c01d8003170e24fc1a5841b016b050c42e404f803a0094499401d803a1cbc00e804f004a14a446f404f803a013c176881c809f007400480b5009e000c04f80f302e6041a027c01d016a00240818003170e027c17589d51252066444d830915c2072c1d089d30c0e03e41d6804f00521aca081c009003a02d404f81030942000c083c03b0a5d040e0048003016a0074079cb87130102d600e802512c5007600e86ff003a002405a80f3020e0bac09581c308f6040a095c2ed0dcd041e081810705da1b52083c34b05da0e42081c003170e0bb437440f3804a0bb436f40b5803a002400180b5170e03cc0e0810306961cd2081c7e9062103ce05a801d00120bac0018b8701e61c7c3bf834b05d6136a079c1c508f6000c5c38734816b007417580250eca071405a83530ece0d2c18881a70d8902d601280c3098e1b1200ec009003a02d417687f4816b000c05a82eb01e6041c45c40f3970e22ea05ac025115d00760048003003a04ac05a82eb01e60bb41bd81c306960cac00181b704fa122c33d40f385da208a05ac01d0012000c09580f3038202d408a82eb08fa0b4c350830900161372079c01d0012000c095811505d60094264401d803a03cc176880481e7007417680f30696131c3c240f3801203cc1768003170e007441140f3803a0094052c2ed102d007600482eb004a007447c8903038a02941a58103062102960018b87120900ee18480f2803b002400e80a5037e041c1a582eb007621b40e583a104df13644c141cb83762b7a0dfc2eb130e06fc04f8003099600a4350886f06122b8402780f8837f00bc26540a5801200741758025014a0d2c08384c70fb102960128968803b0bac0018025074e2e1c00e802701032ac4185849280d3131c3db401d805e03a4224830108d6105c25782b1057a0acc0dc81c5037e1064225826f024604944d685e10bbe02941388127003a058c13084c50c9e01a417a80810395128601781fb094105ce01781fb02e513ae0d3808c836f0d2c0b4837b0366070c0db42d390de261c48281c305a513764c389050c72070c0968329016a05f427786a086b30b941ac4009800a002226dc4c70d9d066601781fb075a066425081a70fc501d60d3802f03f601d201dc02f03f60eb40cc84a10075132e20e89f314fa04040be810b13091326311841b085223e429f896288fb07041bd4427875a121c1e58aa5034e07ec3ed442183f60f721fec60712c90e06114810086c70c1c1d38adf05d6000424981a086a71c540238704861f0e9c56f430188d6145c1fe42498692251a116c9451296022c4a6416b83f60fe20aec34f07f104a60fd83e081a307ec17d80d0812f1324130406f892e24da012c025012e01bc02386fe81eb060411680e58416078c213406f812e009417580f50062025c01282ed008e0e9c03787f71002144c26a87fd07360c3a037c097004a011c141806f0a66009a037c097004a011c018804905da0e9c55882e3070222cc072806f074504361a7894e82130d341a7898081e30d3c4c34095912a0042012c0250e4603c401283a1096a) (q (ReplayFast.packedGroup 6 0x261c1a5897e824701cc00d8497024604ae4c2834b12f9048e20d8489130a21ac27587be80e7053c184807280a7006c0db4025804a014c499812b0a2a049c58e81b9004a21f4091412b804a014c001812505962582029c00300a604ac5c340538036014c05084070a0a24f449f801b12721004568893480a7006c00181a30352006c050831e804b00944b2800300a604ae04882f080a7006c00180531276006c5c380a1098e1efa029c16b11b9009601281bd00a504960b588d6804b048c012842b00a5009602983bd128604ac58e85150372049c2ca8025024904ae02983bd091a014c1de8943024b000c4a88157065612b44b0862d04fa1a542ff895e8247014c1de88ae82430db4001895102ae18b2029c053003624cc090805300360db400d80688243014c03dc8af003701ec00d40c989d607ec552871a80a704ac0db80530572000c034899509ee2662029c1b70256000c0508053019224c406ec4f71269032605080a480a702840018053126e24c449c893509f6055c27f40a182fa0372029c1430442000c02980a102ae255c4a9818512a9028620d848908ce131c09081fb033e06e40918125024e058c08780c904fa0282064c62f0c62032431942218006053c17840a58286024c02984c702421c6c05287bc82570d94095421b837e237a105c549128508164af82170c5907b6016868e83a31e54456419783fe296c0e8859081db05d40764057832e015a0f1c275072e0f4a076c0ed14c1039e0df88da80bf07ec0cf805f090e039c260843d06b903560c98068815b1e54498407b82ea2c745a882c300f60354056401b80361d020ecc3691265072e1a5893e839315444af41938212188a0c2c13b0309008e28a81750b46008c0c98a6282431f0c263893e81df219442e878d0872184206ec45912e902863dd81530cd501ce05080730535006e161817500362c9206cc6f1063d01e626387b480e703bc03980b0803701e400d81208143037406c821b014208120e3c0dd143a03620dfc377036f05ac0dac0031159068e0b588ac831700cc26b411d81260c2408e40a583f602920b9c38514f101b6014806c82d705cc292816a82e705cc45a418189720b1a0b9c16b170e22bc1a682b502ca22aa0b5c0f902cf22ac18682731161059602c88b082bb1a1413e861902af09d418640e384ea038a0a7c30901da0914570414795620b8c5c8407f85620a741c1406d80fe01b420b4129805a1a1208dc8bb108e123c24c410780561072081c347116503e645d834b116903de17e811c81d70ac40c540e384260caa069c277018903462ca87c2819f252c1cd8946807f04ec13d8523163e005c1a0803f08f2051a055c02d0f5902a61ce8438812b131c335408b80120402040c34911f901be168826280070bb4001405f80660342025c34d11fd000e1758002807700b43444009805a1a42001c003102200ec001800911e624d449e82550dba03da01dc003009628cc00488f3126a24f4499885d039200cc040893f06d20bec49784bd0a5601bc49d40038006012c519800903b2025402f8105011603e40e083d5146600ec4c1898712ce0d3c0a7403b858a00541c3827114660ddc02d80a901e628cc06981c107a20cf42da8483082e066c147803a80bf000c1c38271058a099408280d700be07d402380ab117207040718a1f023502560258a3300120254067808b01d603e640b881f104220642d081c3097903ae004804b1466000c04a80cf01160704075886d130e259c0fd815c81d700541bb805b015203ac079c3e712bd03ae00a837700b602a4069806b01cb0fdc45740d384422592045c8f91202201447d8903080a022a067c003002a28cc1bb805b074212d41b680cf01a61f9c41081291045034e0e080a910da261c22a8978815307041f084cd06520cac1888407081e113c4ec80a913ae08bc0c080e4819f241440288571206071c47e409580060e1c13882c500920004155805f012a204c40f882110320cf42538102812b011c45888b90382011c45b838d0f39017e480880511f6240c19e81c5090629cc44f404b8096204402589390096025402f8935127a072412a811908d211bc214849d0a12041449d83d1155e106c1bc83c2812b017c025885d125e068c49984ed0102025449f4081808e22a202fc04b001223ca025c04b103a012c410805f0096033c082808081470e9c18583fb081502060e18819103e028c04080bd0f09033e02580091009017e02588210012017c40240a382ae205c1a684bc80bf068c0e187e7102e0d341fc81fb1046011c3fa404b8012012c47f896d00be25f403588b480bf23fc08281a301d6011c45a404b80be0024025890312e2260c03588b880970024025805f0146033c08380818102000a067c157008e03e4067834d115d033e55882e3008e0714216809706520cec45840a3838a240447d80f302ae23e41a6808a8097017c00480d30146240c43689870696012a051c05f0012034c0e280f30146068c0b989690842218a051c1c5069a028c067840110ca06d443540f381e62412069c15701a6259c4818983069a07040a7c0bd0f81034e0ab83db029e011c45780a3838a0d341f08329082a101c18881e3089a276410580a314ee059c0b280cf0b9e034a0a7c1571202053c47c415780060b042fd414f838a0d3405e87a880bf) (ReplayFast.packedGroup 6 0x18e001802112b9017e33380ff0c75014e0ff806280430084012c003126100860da80210002000c393809301221ed44308815005e0b9c3d2895a804306d45c380030e4e1ed40108950803f004402f81e1003e004402f83bd1266009449c82b502d60bbc40880530d1e09f431387b102e224d2029c933005a014a02fc011074a233400f801105de017c58e8515003620440dc812703b201cc347827d0c4e1ec44978275014d01ce008801f003624cc1d2802d08fe24ba02fc01f00be01e437780730d1d01e602f802d003e014a039c92f04fa055c313405f803e004407b893280a7135c49c4023853a16ca00fc011003e0784008801f004a05ac1de8023004e014c01980250dc6119424384d704a21ef2029c011003e0ef4012816b0046009c02987b7034e250c02f827d0c5a16bc4af405f831e1a54229845102a615344b2405385de00941de881d0316205a011c011003e00940b5830b004a0e9402f80230736014c2f9827d07f601a41f484b1079a076a011c3bd004a1234029827d004501a653c82690c6609d44a4405f877a1edc0d3820504fa014e212830b074a00340b6819701b60c841f6402582ea08ec0c88403035e2c2a00fc011074a23340128515024e2c740dc801b0022007c029827d0e1616540d480690cd617cc136805e80d3250c4af896504e609b41b6830c80a7014c00f8069069e008a034c011003e009428a8127163a06e400d89430e1606a44b2826d0241017e01683ad093e11940d38b390f75014e029827d004a14540938b1d0372006c008801f12d21a8401683ad08ca121c59c819904da25ea029c011003e0bbc01288230a2a049c31c894f04ea014c3e1402580be007c0088025032601a413e83a5011601cc12b809480e7150434d405f80be007c14181930045017e00f802501a9014e0a085a6804b03dc0084023898e1ecc0ab8600803f05ac00d801f0046024c01388bb163a06e402f40238022007c011827d02520fdc1d2868508fe22aa011c16b0022007c1fb8175010a145401188ab004a22cc0a4875d05620592012c16b003e1454093829f0c3209d458a84370f39008e00881d50fe9007e03d816a8023004428f8003004624c40118011004a014c13e88a9127a1a3c00f8b1d0a2a01240dc8127125e24d4139854b041e0b62029c0230022009449e862700f22c7428a80490372049c4978275046a0b6410789348047014c28a8127163a06e4011800303a1014e0118011074e0094001807312ae0d344a083c50d26014c4a940738006039a011c011074e009400f8b1d0a2a06e4093807304fa008c1db80a501460d2438581a904860ecc06740a58092028c1a488b911621a1438188ab04e60ce459040a386560edc37140738022007c28a8127163a06e40ba83a7004a0a0c0118027006601cc38581a90b4606541c482b1085e090c09a82a3021618d2039c03311620ecc455401f8022009403c827d00e60edc051801f12da0ecc2a4401f8506007a051c07304fa0edc26b4079802200941418073004e00cc03c80a30c6608e42a440a3850601cc00f4079804a0a0c00880730316009a039c0030aae0bc2008c011000624c4012828300f2024c0138011006601ca03cc011000624c4012828300f2008c01380330022107a03cc011004a01e413e81ed00e501e600880251272189c10c893480e70a0c0ec8036802300440128283000601cc0498091004e01e437c895b0f6a0bdc40a407980f205d458e8515016206e4093823d06ba0ac41bf80d080f300cc0518079090e032427587c08147135c4c0407980661b8a039c0730a2a049c58e81b9002200941418023004e01e408585950ca2151a03cc36d0b2a0d841fc40538006014a039c025021200440018079004a0044084832b096e131c3de82b50f66095c163866b04fa1802029c27d0f6a02a43154011804a0a0c0db8b1d0372008c013826b033e122400888ba804714540ba8425004603b45264025804a014c499802500e6014c051809112ce257c1cd89650f6e0ba440b40a3804a014c03980a50146009c001896712a2257c1cd896503520f44113862d04fa1a544a187b701f613d431d40a3804a01cc18580a302ea2c74076802303d205b40e340a5804a014c4574073804a014c499802500a601cc58e810b0372145409388af10fa2592039c003004a014c06a812480a7006c0298073060e09045c384ef06e20374052892f10ba1ec4228868e81bb0c1c14d82b116120a7404882410006029406e895b102a25044a987b514fa015424040dd81ba048c3e0886d08a21a7a091c1a909661c6c1e480e185ca01ba06ec813129a0b344a240a5800625644a5831312dd01ce039801b01b901ce03980a500a6006c0d4800100060ccc16f829b05621b4426c84b909361bc206cc233103901ce052805300e6036400d817d000610441958441126224bc42e85270c4e09f434787b101c20b7206cc053014a01cc0d4801b0006048c06c81a900360c7c1a5894910d2023424384450a4e18cc13e869b0c761ef2091c1a90036000c18f86f10352253c43786d10972048c55c827d05620b1c31c4123929e1a8422887c2814b048c052818481bb000c0be80dc830b000419983a11275029609180530036000419983a102560292091c123092e24ea0bec1cb1271037649880dd125d048e09180528287)))) (q (q (ReplayFast.packedGroup 6 0x1af2033c05300622d9c08b405380621c8c026806700de01cc18583ef032e094c0294073809a019c03780730092010c018801304ca01ec16481e680f71ca4127813f0e5901ce201804900020e9c12083070342027405d83d880df010c02483a700620ef403984b5010e0e8c03d8ab105c61ca4399872b0e620a840d4806e80f700c401386cd0d7a17ac222863b0e6101ce018801300860ef4394872d043e1caa033c013009a00c4033807b15620b8c12080c30f4206b4039407b84821e843a586630e8e0ad4016847280cf00c40338027018601d6217872880e71dac3af82570cc9019e009803100e9014e100805280871c94018c04d002600c402187a100e601ec03381d912660adc18b80590d4901ee55882e302be24ba039ca4715c20ac414e8072808700c40218351009a004c0338085015201ec02480a5126a0ffc257827301f604e43e4408580ce00c400980af07fe17d449a407b83b21eb2033c92f0063010c009810b00ce0554243846500621b2c4a5817712dd019e021810b009a019c042801280cf019c02680430026042c2f986d10bd61b8c2d680290bea1a5c3d0886480cf01340218013014e00a43d986910f4213bc42f830700f5010e0338013009a010c054893707fe130c036c92f0a7624ca021c937125e010c00587a1060602bc02486e300da020a021c0a30126233405783a10dc6010a051c0b100da028a058c1a105c61d6434740af805e2172054c02f01521a8a052c29104e60312033c013009a019c05280af01621b8c23284870d9609740d387ad06da012414881770fad02c605280af0dc60ffc2328487098609740d386a907c61eda057c02f006200a401387a10d29029605780a5020102be01781ef01531e840134067809a004c054802f0052019c43387a10d31019e017806700161e8413e8303119a01241d0851b078d019e01480670126090418486a100aa0d1c1fa40a9802602a4371848708ca09443dd40a98026013405486e307fe119424384af04ba069c2f983a1119a1ee413e85ff0cd502a6053802f0052217c3d08690814f1b8c232848704ba069c3d940a58492250a051c10100521a3a021c4650085026633b8932810b02143d082070dc60ff2042c0270b5a0ff203fc4fd0dd9019e27e809e809b019c391807f0026013415b803100ce021203fc067125d01360098067009a189c4978071126501ce4978ab7126901b649f8347126d010e49d893700861a3a033c07300ce01b4026801300fe17b404c8275061a0a0c085876081331d441a7809880ff2ac417185ed0e4a1af413a81eb00fe0a3c14383d281330cac25684b702021c9413a82c70512097a03fc41b08ce10544f9844307b602fc0d380990b4e0c44089819d026e04cc115820d00fe07f2033c06d009a019c039409d80920eec0f9406780620e84049815508ca121c08582510f66019c3dd407380da013400980730742025408589430c5a27e40ab407380e60e844b4809583760cca039c2410f6e069c102405d930e0d1c4bc4017802e0174521406d80da004c0398730811b0c640f9407f8b861242039c1a90bda085c395406d802615cc026806d002601fc316894300e625a43db81a906b2164a039c265156201cc17183f0811707c42c9407f80da2592039c3db035202fc2328487022604442878a73030608ac10681df03fa001c1cf406d809a004c0368241061201fc27785ed0e4a2d9c03984ad010501fe04984f880e709d4045825e80db0c2403f806d00e613bc03882410c7218c41a380eb148d01ce120807300e309d45238ae105620a7403840738352099408a8639000e178c2dc802908a6131424f86e307fe05340a881df090e143c2fa81f9027901b603f8309048201b4277894f00e6251a036c1a90c522c14036407f8612252c31a829b00fe2b82045c29d15c101b6036869080e70d1c26c406d805201b424f84c502c606e408f404d809a217402680730e4502160eb862680e7004c0268627125e00bc11c404d809a1bb4026801300e61ca42f6824f082627b41d887310e4a09d4251810b0e5901ce026801300e601d439a807902162d9a03cc41b091213ac35e40758e560c4c3924073802601342f6873103521c940398735011a121c25685930d7901ce03984fd098a04ec3954073810e0122026c01300f2009c0398449095e130c0178085011601d4026863904ea128c085897a80eb00bc22480750117022c15b81810216012409f8630811708e43164085805e250c15b8629026a251203ac96900ea1eda039c01300f201cc013407980f2004c42f861104ea2a0c23280ee80f3004c01780790472004c2d68465128a10e43d9407b80ea253a03cc629089217d431740738b5a121c23285f304b9018e14381d2809b0adc14a4013802606d2010c30900a9004e001893100061c9c010800300261be421189508027000c3da80130216000c010804c80ab0afc111404d92ba069c384831e80270084001805500c6004c1568ae110c1004e4ae80130f422182009c95910c2250418480930352004c0fa80db12aa1ed406f82e5166603fc04e401380260b943da40138352143c1988487009a0fcc22284ad015e2c4404d80130c95018e010800304fe00bc24a895880ab000c4a9806312821a4c3da81a70da2140c10189550216256402a86670902256c275811d10c1) (q (ReplayFast.packedGroup 6 0x2c1a6889f008622d2029c07d005d0106020824102fa01041418377011a0004038892e80a3010c009404180820262025c04b11f101060ec80411152011c479804383aa0042020c1d90026007402388f28073101447c402f805e00e41de802f014228cc12c4039807202ec021804100a2017c0008161056209dc050802f0a4e04c2028c905068e23f2020c10d005d00e61de802f891a00bc01c81cf071602a2017c02f010200bc47c403980b6004a018c27500c60f4a017c36d008e014a011c3a70081000607680010017011c1de8103115d0006076800b000600040c980e50df200e407940018006002c0768023023a00c4000801d00be22b4458884700ca0f9403740018046002c017862f017612ec1a88291023a2194000827d0d2e11443dc402f8016008c076803109760ddc08e8003007203bc0288531068e09b4322805d08ae0eb4349802f00ca021a02ec28308ca166c0d4808c807304bc139806f1506119c21484e7021e2b6c1a084d3007100c605081110062125c095403181f205f403582ef01b1008e001800b01da008c05080f90de204440a18273025e125c09582f3035205f2011c003001603b4011805f00a202ec02e8273025e10ec01880b100f601d2011c3770006002c00a80ed06a2008c30c862b015e18ba011c003001600540768073004602fc49a881912a625c44b980610e5601945a8869705f20c243dc886503f601da05fc35106ee0a0c00180bf102a0234035849712b102fe1bb80af84e604bc2fa821308ce10a4273859b021e2b6c08c833f0682077401c821102fe08c4167824a8047000c00e88ad1162008c592407386ee000c0738073015e00744588685164a023c139829d01b6211a057c07500fb0aa4570407580ea219443684cf10b901d60738075126a25c44b980bf0d2d01d6001837701ce01cc097807501ba00ac33583ab0d1d01d613988510f8a10240b182b109d22a7c1c44073850622b44a9895b011a0eac06740518e1203ba010c7bd06961f0a005c075018603b44a78629008622ac0058093023a0c24010892f129a2d44277894b035202bc289400b8f66217c083800b00ca2ae415684ef01ce134439282b1102601f403980e900a2105a083c8ab10be1a4408389f309d624ba086c0a10037006c00940ed821a0ef408680ed0026006c001801f0de104464b6834b12e50436076810d00060d34009801f115a255c49884770f6902a600f80a8821b03b4084c003003e2542076c0ed0c420424086870f022200041be8093097623cc42b845b1205044651988f7021a1c3c47a8111053a2b8442b835700de23ea088c27d146623dc086870f11ea013c45288fa821b2d441838905068e06c447e410991f223ec00188f70c4223d401d800b084a215c0198177113d00ee47c803b000623dc47a88fb0ab61a22076c8ff068a23f41a688f90c7a0904183885709de1a2401580030a1a23da01ec0fb007a04041418033025203b4013403d9156186413a803d06b503d620389d907f20c4407a89d682070e9c07d80ff008e2334455854102b903fe1ed80fe81f70d3c07d80ff800603ba07dc0fb008e22c427288aa81f70d3c4b9810d05060394001834f12ba0ee40bb40f183ee06940ce40ef915a011c4ae405980b20a2430e40ed812609f2075c27509c5039e048827c81c309b44a640bd84da25c205cc2e30171005e13b84b70866005a05cc2b709e1025e0d582e5082202f41048097064a110413980b90135037e276885c81bb21b4015869e81b700ac1e740d58e0e1a42068c6a1005621ba004c0091285033e23687b481931f0c1a787b6818b0c245a840c3821a250a05fc45703f6121c50140bb92d60d1c4b9408d811a24c2058c639068e18c2057c69100521c92054c95506922542053c033115d029601583748147063c1db8862813f05bc1038728811b24cc519893880ff023403f403b807623e204ec3bd004d023e047814e811b00bc04f401f803e004a008c0110025007637f8003115a00741de88ab1152007445788b104e61fec25c81470892009a00ec8ab02ce00741d2833301ca22a445881bb011a211a00ec8ab003a22e203dca470be22b8200ec167013a22a407280a307420072030c1c300c1007645b88b1003a0a9c112884702b21864570827d053a01ea051c0a3003b22ec017801c81470254423409d8026227a046c44900dd0216001894080eb25241a5894e80e700bc42f40558b42205a026c0f112cd00c641183471035004e00980311151004e01886ff0062013402a80e5002622ac45782b702c90156018807315c20a74049830900aa22ac03a87a100f722dc342879d00521f9203ac013006201cc570829d148e0ac445583830c3101ce0188847002600c403988aa80cf0e9c04682e0809b004c0188067009901ce22488b100df12e453840678a22004a029c053115d017e08188ba80a70d24459404d8ae622ba021c947068e253a018c0310e46013401880530086017c3d0872902de0e0202fc027045201d2021c0130062010c1d2872500ce09b4199808703760e8c39881a90da217ac25784450d7a03ec31d86f4808700c4009804300ce042c02f88cd0d9a0b7c3688299095e1cc428386bc80bf0134018804300ce042c13e805f15c21b3414e87330e561cc407086bc80bf00c437687330cc21cac39881a900be) (ReplayFast.packedGroup 6 0x14e00380a301aa037407780390f7100de023803701a2001a027c2ef002900de02f8489006e13ac335403b807600f447c82b501b20194310403d91f202ac344403b802a00ec387808f10ae02e43d4403b8076188406c804f009900ee15d8064802b005400f8022802703a40094023836a026400ac015007a070401181b5000600ea011c03d00ba00f401183bd002a014c030815b00f501860e0830900b2012602487b280a7008c022805280b300745a8816a80a700f40118015077a0704029806100b20342030c3bd00a60364030405380a622ea030c3bd038201243e180cd014a184202cc0cd00e9014e0668846807b008c01888f5007223ea011c023000623dc00188ad0196005201dc0490f69008e01e803b00460364310403b807600f60118015007a024c0e0804901b2180201ec015007a03d40568092807b070402a80928047005407b80230026003c02981c1007a04b408c8471096e01a2029c8ff056a1ea40b5817111f5008e00a80cf0046240406187a900c223d2011c1c1010e024a00ac015102e008c029860d014a204a029c003102a005440b87f51026013402287e701b2079200ac8130046007c4028283019e02ac02940138026033c00a88f5125e204c06387b2802b03dc00980cf015a000c07c801511ee20543da81a7094a0364315401581f20ddc00a805911f5005601a80150382014e3c2808d01c9005600a80490b92014c2b980b281f3000c49888f3016224d2057c00312620a7c06c845d0c4d02b61d080ad01f202bc34740f981f202bc34440f9815e19ac0638674815b000c47a894100120172009c00300262c7428a801f0372049c05688ac81ef24cc07ac8af102e000c4a8801f11f2070402487b68067017405080a30066036431640cf8006033c44f40f38006255402e88fc808b012c4ee8045148d03be0e180488177115c03e4077808627fc0a982a50122044c1d78076800b001405d40b9800a02e2076c00509bd03a600280f681cf00141aa40e5800a11d2071c005048d036e002822281b3001413e40d7800a0b82057c005015d034e4b3803310d9033e04988ac80eb05ec03a4099800602643da40cd83f601ea064c45f0085031e0e08048812700f44574059808201641d640578386018a024c1a700e900be0e180748047000c40a400d8892017a005c003001a002c07f88f68017003400588f5001600340178023042a23ea017c8f3001b045400f8003001a24c2011c8f911ea0034011805911f5008e017800d800623dc006804902960cb419a836f00222ac418582e307da0fa40f981f5079a099c0cb80c103460cbc4d5864d043a2702006c023006a00440098425001a035c0b681968047008c15780568047008c02bc351018e0c3a011c01101262ac4185802306e607cc18d80568187071403140bf805a00ba05dc05f0d862e1c47c40b980be12245c3890509d6227a05bc04f0dc5019e049830b00cd000600080fc8167000407a405980020162055c0010155025e0008096816300041f540af80021502054c0010685029600080e2814300040ab409b80020e6204cc001098d02460008326811b000418e408780020e3a041c00105190206000829280fb0004041407b8002121203cc001019901de000836680eb0004188407380020f7a038c001082901be000840c80d700041f0406580020e52031c00107ad018600082e5035a06a42c984af0956111c24484e1050a026c0ce819b076a02dc0e6405f8002106a02ec00106e90156000854680a700041944051800206ca026c0010f59012e000840680870004208404180020caa01cc0010645006e3918001003a006c03c8734806f0004052402f800200da00dc0130a3e0004080801b170e12a438a4021800213da00dc0470039001e08080018042006c1a68283005e0004007800700061be44ab810b12a625644a08013115a09ec58e8175027606e42d1820f072606444ad40078042001c018c00311ed008600d8031003e010200dc00300720ef400d802080730424010401b803e006c378402180720084001800711ee000400381e311e9010600388f48073001c47c83bd000e18f401c88570082013c062870e808301040174039800e00bc01582db00ca1a22010c8f9000f00e402180470192012c021804700721ed401087b30086012c0038039005e0d441bb80af0f71012e0218047007228cc01040438f3a00e601c81bf008602cc07c83bd11bd010e01c804300160392021c01d037e00bc000806516a22c942968685053a22ac1e9802b0612211a01cc043000204b402380390c16169c0c481c108c627cc411882100aa13ac08e87e68087000c4988043000204b449783151275010e24b802e8073010c026804b0072014447c40398072010c02688630f6e250c00088af008e25a402980030ded014e457804712d2006424084eb126501361a7800300a6013402e803180620a2c000405d81de23da018c0310001014e00180010072217c4a0803301a62512026c0510097010c026804b02120d3402180390002009c019820b000608e44ab404d81f6010c10d80470325010e0178001001e024452082ad09f101061568ae08073010402d80530086017401c8001025a03ec177818700990176000805300b6002c47a88f90aae1c3c00188f701722ac202dc2ef0021010e00e80e5115e))) (q (ReplayFast.packedGroup 5 0x29c07688d8807f000c023827f00d6256a01dc7d311ba270c0c4864c8067008c00980d9007604140198026807700ec049804b00aa03ac0e1865c807b01940184023801e0bf45a840138026003c5a882d501c5004e009802280770094454893b0f6214744974013801e0014177801300ce0364032803b12022414018889f11fa1ea4310808b11e900ee00a8005102222a4499892f126e02bc3d8402385de0e9400a80df004624ba01cc0110cfd00d600288fd11ea0044344401f800a24dc49780110d1d003e00f800f0049007e00a805b001e000c47b800f009e0066001895b007a22b2007c16b006a003c00f88f5003224ba01ac945001f000c01c803512da007c47d816b007605e43958169001e0364317400f801e04b413a8281028a167201dc03902d600ec49a4035807200d434b4039807e05ac10f801f008600e447c4043825e0dac021403f800a05ac00f803f11fa001400c8936807f00144b54035802202ec002886700fa21ec02289608023004415280bb006a00fc17c8051003e01dc02983090099014e04988f880a30a94041404d800a0274044843f10dd00fe00880bf00ee0164457401180220b8c0484011854a148405d807d098200fc435804d01ae24ec45b80530021013617c83090102259201fc2730176036c17c808112be0c244324023800a24dc26a893280230a942d9801f11f500160028011004a000c47b8023115900f600180ef0f69008e0018953025e1e4c0644011800a000c00882ef0045001600f80050362033a002c005125e008449a4005807a001400a803f009a015c028815b00e601ac070894a80af0e841d2894b00ae2532028c041096e017c2148095128a250c56d857302c60a5c392404d802a013402881fb00420284432862f008a10c40e440538742014c0e180ef00c61efa029c3a50742260c04b87c080a301cc0358021017a25ba01fc005129e0014010897280330064097805100420efa01ec01f11e623d402084b7007a014c47f870f165623ea01ec005120a01c44f980f10086127402084ad00be119c21a835106ee00f4310803f11f500f6020803d01b2018405b870e80c32c9414e85b311f500f606c803c8017019447a4005800a002c1de8061004d001603280470016001404e406580060044177801f0047008c4984061814e001a029c05302d500ee00f8019007623fa029c01f003223fc01d88f48033013c00a816b008e006404780530386026c047896d12be05cc4b9405392e2259c058894c80330174027816b00c2034c0b5804f00a6018401a805f0086119c00c812f0072169c3d940198fc226d400c80e680c3070c04d80ef0f71) (q (ReplayFast.packedGroup 4 0xb5c21886bd011a17b2007c0090006002c006800100be119c391801500361bb453d85ed086219840088724801b009400a82ef0032002a001c0050006255400080050e5a001449b8005128e005400680070142219c014863108621a62005c00b007a019401088fa80130074000c013005a00243428001077a009c08d4001802600243428001115d0026011800900ba00ba004c009003e008c01680470026003c06880a3164a0a7402f84890062054c015843f10d500c6347835f0a1e1a72004c013004e007c011802f005a017400480110d2a1a7414f821f015219ba00fc02f005a004c082801f0072217a00fc023005e007c0828013006d007e009801e805f000c4a0800300261a4c016807912a500b600980050d32000c4aa8065128e02ec433802712c200b40794027818a003a011c065002600c403280348027009c0118065002623e406c800511fa188411a88f4804f019401880138046004c06c8003004e0ea4019803b018200bc4ad403b81b2004c0118027075200cc032803b019e17cc4a6818d0c5100ee01380d9004600cc025809701d61802019c0051266009449b8627046a24ba013c027007600cc497403b8046009c04980848067009c01981c3009100ce009894c804f03640118013000a000c019802500760414013803f11ae) (ReplayFast.packedGroup 2 0xd00be00040018005008a02d2001c005001a000c03784bf00da00060068001002a00240058431000e011404f400b8002001c06c807e80130024005800f0c02069c18280c8801f0014005800d001204b40038041011a005c3dc40058012002c000800500361c8c3768015001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20652 : (runProg 6 (evenMask 217) (s20652,get4 s20652 0) p20652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h105 h107 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s20652 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z7318 u82 82),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,Z1508,Z3222,(R (R (R Z6752 u21 21) u74 74) u85 85)⟩,⟨⟨Z359,(R Z7445 u98 98),Z359,Z359⟩,(R (R (R Z1867 u98 98) u104 104) u116 116),Z3553,(R Z6940 u116 116)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7575 u21 21) u85 85),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u110 (R u105 Z2328 105) 110),Z3848,(R (R Z7084 u82 82) u89 89)⟩,⟨⟨(R u32 Z1206 32),(R (R Z7684 u21 21) u85 85),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2823,Z4614,(R (R Z7174 u74 74) u82 82)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z7341 u21 21) u85 85),(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1557 96),Z3324,(R (R Z6806 u21 21) u85 85)⟩,⟨⟨Z518,(R (R Z7491 u82 82) u98 98),Z518,Z518⟩,Z1931,Z3619,(R (R Z6981 u21 21) u85 85)⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7620 u116 116),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R u112 (R u110 Z2390 110) 112),Z3874,Z7106⟩,⟨⟨Z1307,(R (R Z7720 u89 89) u116 116),Z1307,Z1307⟩,(R u113 (R u105 Z2927 105) 113),Z5591,(R (R (R Z7205 u74 74) u82 82) u98 98)⟩⟩,⟨⟨⟨Z267,Z7391,Z267,Z267⟩,(R u96 Z1606 96),Z3412,(R Z6834 u89 89)⟩,⟨⟨Z620,(R (R Z7514 u82 82) u89 89),Z620,Z620⟩,Z2016,Z3668,(R (R Z7043 u74 74) u98 98)⟩,⟨⟨Z1023,(R (R (R Z7643 u21 21) u85 85) u98 98),Z1023,Z1023⟩,(R (R Z2651 u50 50) u51 51),Z4182,(R Z7125 u89 89)⟩,⟨⟨Z1374,(R Z7784 u116 116),Z1374,Z1374⟩,(R (R (R Z3020 u43 43) u51 51) u57 57),(R (R Z6121 u21 21) u85 85),(R (R (R Z7236 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z314,(R (R Z7425 u21 21) u85 85),Z314,Z314⟩,(R (R Z1736 u2 2) u50 50),Z3489,(R (R Z6889 u21 21) u85 85)⟩,⟨⟨Z676,(R Z7543 u82 82),Z676,Z676⟩,(R u105 (R Z2134 u97 97) 105),Z3793,(R Z7062 u116 116)⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z7662 u21 21) u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2754,Z4430,Z7147⟩,⟨(R u32 Z1420 32),Z3115,Z6623,(R (R Z7281 u74 74) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z7322 u98 98),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R (R Z1518 u85 85) u89 89),(R (R Z3260 u111 111) u128 128),(R Z6759 u74 74)⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R Z7450 u98 98),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1875,Z3561,(R (R Z6959 u21 21) u85 85)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7582 u89 89) u116 116),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u105 Z2339 105),Z3855,(R Z7091 u82 82)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7689 u89 89) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R (R Z2836 u115 115) u117 117),Z4719,(R Z7179 u74 74)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7347 u89 89) u116 116),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1570,Z3328,(R (R (R Z6819 u21 21) u85 85) u98 98)⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R (R (R Z538 u3 3) u9 9) u43 43),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,(R u110 Z1958 110),Z3635,(R Z6989 u89 89)⟩,⟨⟨Z990,Z7628,Z990,Z990⟩,(R u48 (R Z2471 u46 46) 48),Z3879,(R (R Z7110 u21 21) u85 85)⟩,⟨⟨Z1316,(R Z7732 u89 89),Z1316,Z1316⟩,Z2946,Z5601,(R (R (R Z7215 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z286,(R (R Z7400 u82 82) u89 89),Z286,Z286⟩,(R u96 Z1643 96),Z3422,(R Z6847 u98 98)⟩,⟨⟨Z628,(R (R Z7521 u82 82) u89 89),Z628,Z628⟩,(R (R Z2025 u104 104) u111 111),Z3708,(R Z7048 u74 74)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R (R (R Z7648 u21 21) u85 85) u98 98),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,(R u49 Z2687 49),Z4247,(R (R Z7131 u98 98) u116 116)⟩,⟨⟨Z1380,Z7814,Z1380,Z1380⟩,(R u107 Z3031 107),(R (R (R Z6187 u21 21) u74 74) u85 85),(R (R Z7240 u74 74) u89 89)⟩⟩,⟨⟨⟨(R Z321 u3 3),(R (R Z7430 u21 21) u85 85),(R Z321 u3 3),(R Z321 u3 3)⟩,(R (R (R Z1789 u3 3) u43 43) u51 51),Z3498,(R Z6904 u74 74)⟩,⟨⟨Z735,(R Z7557 u82 82),Z735,Z735⟩,(R u110 (R u105 Z2168 105) 110),Z3800,Z7067⟩,⟨⟨Z1167,(R (R Z7666 u21 21) u85 85),Z1167,Z1167⟩,Z2771,Z4454,(R Z7158 u116 116)⟩,⟨(R u96 Z1444 96),(R Z3152 u117 117),Z6732,(R Z7296 u89 89)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R (R Z7332 u21 21) u85 85) u89 89),Z160,Z160⟩,(R u32 Z1530 32),(R u48 (R u32 Z3284 32) 48),(R (R Z6781 u21 21) u85 85)⟩,⟨⟨(R u105 (R u65 Z447 65) 105),(R Z7462 u116 116),(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,Z1894,Z3591,(R (R (R Z6972 u21 21) u85 85) u98 98)⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z7591 u98 98) u116 116),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R u112 (R u110 Z2376 110) 112),Z3863,(R Z7096 u89 89)⟩,⟨⟨(R u96 Z1242 96),(R (R Z7694 u89 89) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2864,Z5116,(R Z7193 u74 74)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7352 u89 89),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1577 32),Z3352,(R (R Z6824 u21 21) u85 85)⟩,⟨⟨(R Z559 u67 67),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1977,Z3642,(R Z7025 u116 116)⟩,⟨⟨Z999,(R (R (R Z7634 u21 21) u85 85) u89 89),Z999,Z999⟩,(R u113 Z2519 113),Z3990,(R (R Z7115 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7755 u98 98) u116 116),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,(R (R Z2967 u50 50) u57 57),Z5633,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7405 u82 82) u116 116),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u96 Z1649 96),Z3430,(R Z6869 u116 116)⟩,⟨⟨(R Z644 u9 9),(R (R Z7528 u82 82) u98 98),(R Z644 u9 9),(R Z644 u9 9)⟩,(R u48 Z2044 48),Z3763,(R Z7052 u74 74)⟩,⟨⟨Z1112,(R (R Z7652 u21 21) u85 85),Z1112,Z1112⟩,Z2734,Z4326,(R Z7136 u98 98)⟩,⟨⟨Z1395,Z7845,Z1395,Z1395⟩,Z3054,(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z7260 u74 74)⟩⟩,⟨⟨⟨Z336,(R (R Z7434 u89 89) u98 98),Z336,Z336⟩,Z1818,Z3505,(R Z6915 u74 74)⟩,⟨⟨(R Z771 u80 80),(R Z7566 u82 82),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R (R u107 Z2240 107) u108 108) u111 111),Z3821,Z7073⟩,⟨⟨Z1184,(R (R (R Z7676 u21 21) u85 85) u116 116),Z1184,Z1184⟩,(R Z2781 u117 117),Z4478,(R Z7162 u116 116)⟩,⟨(R u96 Z1456 96),Z3158,Z6739,Z7302⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R (R Z7337 u21 21) u85 85) u116 116),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1547 96),Z3320,(R (R (R Z6794 u21 21) u82 82) u85 85)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z7482,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3615,(R (R Z6977 u21 21) u85 85)⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z7600,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R u112 (R u110 Z2386 110) 112),Z3870,Z7102⟩,⟨⟨(R Z1275 u9 9),(R (R Z7706 u89 89) u116 116),(R Z1275 u9 9),(R Z1275 u9 9)⟩,(R (R (R Z2891 u104 104) u116 116) u128 128),Z5240,(R Z7198 u74 74)⟩⟩,⟨⟨⟨Z257,(R Z7364 u116 116),Z257,Z257⟩,(R u96 Z1602 96),Z3378,(R (R Z6828 u21 21) u85 85)⟩,⟨⟨Z590,(R (R (R Z7510 u21 21) u82 82) u85 85),Z590,Z590⟩,Z1993,Z3651,(R (R Z7039 u74 74) u82 82)⟩,⟨⟨Z1004,(R (R (R Z7639 u21 21) u85 85) u89 89),Z1004,Z1004⟩,Z2647,Z4130,(R Z7120 u89 89)⟩,⟨⟨Z1360,(R Z7759 u98 98),Z1360,Z1360⟩,Z2983,(R (R Z5983 u21 21) u85 85),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7413 u98 98),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u49 (R u1 Z1675 1) 49),Z3452,Z6877⟩,⟨⟨(R Z666 u69 69),(R Z7534 u82 82),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u105 Z2116 105),Z3769,(R Z7057 u89 89)⟩,⟨⟨Z1141,(R (R Z7657 u21 21) u85 85),Z1141,Z1141⟩,Z2744,Z4367,Z7142⟩,⟨(R Z1410 u89 89),(R (R (R Z3104 u108 108) u116 116) u128 128),(R (R Z6461 u21 21) u85 85),(R Z7270 u74 74)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7439 u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1830,Z3528,Z6923⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7570 u21 21) u85 85),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z2295,Z3829,Z7078⟩,⟨⟨(R Z1197 u85 85),(R (R Z7680 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2789,Z4551,Z7169⟩,⟨Z1479,Z3189,(R Z6748 u74 74),(R (R Z7310 u82 82) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z7319 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1513 u85 85) u89 89),Z3248,(R (R Z6753 u74 74) u89 89)⟩,⟨⟨Z380,(R (R Z7447 u98 98) u116 116),Z380,Z380⟩,Z1871,Z3555,Z6942⟩,⟨⟨Z830,(R (R Z7576 u21 21) u85 85),Z830,Z830⟩,(R u110 Z2329 110),Z3849,(R (R Z7085 u82 82) u98 98)⟩,⟨⟨(R u32 Z1212 32),(R (R Z7685 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2833,Z4618,(R Z7175 u74 74)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R Z7342 u21 21) u85 85),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1558 96),Z3325,(R Z6807 u89 89)⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z7495 u82 82) u116 116),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,Z1934,Z3620,(R Z6984 u89 89)⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z7621 u116 116),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R u110 Z2399 110),Z3875,(R (R (R Z7107 u21 21) u85 85) u89 89)⟩,⟨⟨Z1309,(R (R Z7722 u89 89) u116 116),Z1309,Z1309⟩,(R u113 Z2930 113),Z5598,(R (R Z7206 u74 74) u82 82)⟩⟩,⟨⟨⟨(R Z268 u2 2),Z7396,(R Z268 u2 2),(R Z268 u2 2)⟩,(R u96 Z1607 96),Z3417,(R Z6835 u89 89)⟩,⟨⟨Z621,(R (R (R Z7516 u82 82) u89 89) u116 116),Z621,Z621⟩,Z2019,Z3670,(R Z7044 u74 74)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R (R Z2652 u50 50) u51 51),Z4186,(R Z7126 u89 89)⟩,⟨⟨Z1375,Z7794,Z1375,Z1375⟩,(R (R Z3021 u51 51) u57 57),(R (R Z6123 u21 21) u85 85),(R (R (R Z7237 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z315,(R (R Z7426 u21 21) u85 85),Z315,Z315⟩,(R (R Z1737 u2 2) u50 50),Z3493,(R Z6891 u98 98)⟩,⟨⟨(R Z695 u46 46),(R (R Z7552 u82 82) u116 116),(R Z695 u46 46),(R Z695 u46 46)⟩,Z2136,Z3794,Z7063⟩,⟨⟨Z1148,(R (R Z7663 u21 21) u85 85),Z1148,Z1148⟩,(R Z2756 u50 50),Z4434,Z7149⟩,⟨(R u32 Z1424 32),Z3120,(R (R Z6719 u21 21) u85 85),(R Z7288 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z7326 u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1520 32),(R (R Z3262 u111 111) u128 128),(R Z6760 u74 74)⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z7455 u116 116),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1881,Z3578,Z6962⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7585 u89 89),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u105 Z2340 105),Z3856,(R Z7092 u82 82)⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z7691 u89 89) u98 98) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2839 u115 115) u117 117),Z4731,(R Z7186 u74 74)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7348 u89 89),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u32 Z1573 32),Z3337,(R (R Z6820 u21 21) u85 85)⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u110 Z1959 110),Z3637,(R Z6990 u89 89)⟩,⟨⟨Z991,Z7631,Z991,Z991⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3881,(R (R (R Z7112 u21 21) u85 85) u116 116)⟩,⟨⟨Z1317,(R Z7738 u98 98),Z1317,Z1317⟩,Z2959,Z5603,(R (R Z7216 u74 74) u89 89)⟩⟩,⟨⟨⟨Z288,(R (R Z7401 u82 82) u98 98),Z288,Z288⟩,(R u96 Z1644 96),Z3424,Z6851⟩,⟨⟨Z632,(R (R (R Z7525 u82 82) u98 98) u116 116),Z632,Z632⟩,(R (R Z2028 u104 104) u111 111),Z3756,(R Z7049 u74 74)⟩,⟨⟨Z1095,(R (R (R Z7649 u21 21) u85 85) u98 98),Z1095,Z1095⟩,(R u49 Z2692 49),Z4251,(R Z7133 u98 98)⟩,⟨⟨Z1382,Z7817,Z1382,Z1382⟩,Z3032,(R (R Z6245 u21 21) u85 85),(R (R (R Z7242 u74 74) u89 89) u116 116)⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7431 u21 21) u85 85),(R Z322 u3 3),(R Z322 u3 3)⟩,(R (R (R Z1791 u3 3) u43 43) u51 51),Z3500,(R (R (R Z6905 u21 21) u74 74) u85 85)⟩,⟨⟨Z749,(R Z7560 u82 82),Z749,Z749⟩,(R u107 (R u105 Z2229 105) 107),Z3810,(R Z7068 u82 82)⟩,⟨⟨(R Z1172 u21 21),(R (R (R Z7673 u21 21) u85 85) u116 116),(R Z1172 u21 21),(R Z1172 u21 21)⟩,Z2773,Z4455,(R Z7159 u116 116)⟩,⟨(R u96 Z1450 96),(R Z3153 u117 117),(R Z6734 u82 82),(R Z7297 u98 98)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z7333 u21 21) u85 85) u98 98),Z161,Z161⟩,(R u32 Z1534 32),Z3317,(R Z6783 u98 98)⟩,⟨⟨(R u105 (R u65 Z450 65) 105),(R Z7474 u116 116),(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,Z1896,Z3594,(R (R Z6973 u21 21) u85 85)⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z7592 u98 98),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u112 (R u110 Z2377 110) 112),Z3864,Z7098⟩,⟨⟨(R u96 Z1244 96),(R (R Z7696 u89 89) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2870,Z5120,(R Z7194 u74 74)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7354 u98 98),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u96 Z1599 96),Z3357,(R (R Z6825 u21 21) u85 85)⟩,⟨⟨Z565,(R (R (R Z7507 u21 21) u82 82) u85 85),Z565,Z565⟩,Z1987,Z3644,Z7032⟩,⟨⟨Z1001,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1001,Z1001⟩,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),Z4014,(R (R Z7116 u21 21) u85 85)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7756 u98 98) u116 116),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R (R Z2968 u50 50) u57 57),Z5636,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7406 u82 82),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1652 96),Z3437,(R Z6870 u116 116)⟩,⟨⟨Z648,(R (R Z7529 u82 82) u98 98),Z648,Z648⟩,(R u48 Z2050 48),Z3764,(R Z7054 u82 82)⟩,⟨⟨Z1114,(R (R (R Z7654 u21 21) u85 85) u116 116),Z1114,Z1114⟩,Z2738,Z4334,(R Z7139 u116 116)⟩,⟨⟨Z1404,Z7849,Z1404,Z1404⟩,Z3077,(R (R (R Z6449 u21 21) u85 85) u89 89),(R Z7262 u74 74)⟩⟩,⟨⟨⟨Z346,(R Z7435 u89 89),Z346,Z346⟩,Z1821,Z3506,Z6919⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (R Z7567 u21 21) u85 85) u89 89),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R u48 Z2253 48),Z3823,Z7074⟩,⟨⟨Z1192,(R (R (R Z7677 u21 21) u85 85) u116 116),Z1192,Z1192⟩,(R Z2784 u117 117),Z4502,Z7164⟩,⟨Z1463,Z3163,Z6740,Z7304⟩⟩⟩,⟨⟨⟨⟨Z179,(R (R Z7338 u21 21) u85 85),Z179,Z179⟩,(R u96 Z1548 96),Z3321,(R (R Z6796 u82 82) u98 98)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z7484,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3616,(R (R Z6978 u21 21) u85 85)⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z7602,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R u112 (R u110 Z2387 110) 112),Z3871,Z7103⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R Z7707 u89 89),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,(R (R (R Z2892 u104 104) u116 116) u128 128),Z5242,(R Z7199 u74 74)⟩⟩,⟨⟨⟨Z261,Z7375,Z261,Z261⟩,(R u96 Z1603 96),Z3384,(R (R Z6829 u89 89) u98 98)⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,Z1996,Z3653,(R Z7040 u74 74)⟩,⟨⟨Z1005,(R (R (R Z7640 u21 21) u85 85) u89 89),Z1005,Z1005⟩,Z2648,Z4138,(R (R Z7122 u89 89) u116 116)⟩,⟨⟨Z1362,(R Z7763 u98 98),Z1362,Z1362⟩,Z2989,Z6049,(R (R (R Z7233 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z300,Z7414,Z300,Z300⟩,(R u49 (R u1 Z1678 1) 49),Z3456,Z6878⟩,⟨⟨(R Z669 u69 69),(R Z7535 u82 82),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u107 (R u105 Z2122 105) 107),Z3771,(R Z7058 u98 98)⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z7658 u21 21) u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,Z2748,Z4407,Z7143⟩,⟨(R Z1412 u89 89),Z3105,(R (R Z6463 u21 21) u85 85),(R Z7271 u74 74)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7440 u89 89),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1834,Z3534,Z6930⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z7572 u21 21) u85 85) u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2315,Z3830,Z7079⟩,⟨⟨(R Z1198 u85 85),(R (R Z7681 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R Z2809 u51 51),Z4587,Z7170⟩,⟨Z1485,(R u110 Z3192 110),(R Z6749 u74 74),(R (R Z7314 u82 82) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7320 u21 21) u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1514 u85 85) u89 89),Z3255,(R (R Z6754 u74 74) u98 98)⟩,⟨⟨Z382,(R Z7448 u98 98),Z382,Z382⟩,Z1873,Z3559,(R (R (R Z6947 u21 21) u82 82) u85 85)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7577 u21 21) u85 85),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u110 Z2330 110),Z3852,(R Z7087 u82 82)⟩,⟨⟨(R u32 Z1215 32),(R (R Z7686 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2834 u115 115) u117 117),Z4671,(R (R (R Z7176 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z7343 u89 89) u98 98),(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1559 96),Z3326,Z6814⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),(R Z7498 u82 82),(R (R (R Z534 u3 3) u9 9) u43 43),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,Z1943,Z3632,(R (R Z6986 u89 89) u116 116)⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7625,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R u48 Z2405 48),Z3877,(R (R (R Z7108 u21 21) u85 85) u98 98)⟩,⟨⟨Z1312,(R Z7726 u89 89),Z1312,Z1312⟩,(R u113 (R u105 Z2933 105) 113),Z5599,(R (R (R Z7209 u74 74) u82 82) u116 116)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z7397,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1608 96),Z3418,(R Z6836 u89 89)⟩,⟨⟨Z622,(R (R Z7517 u82 82) u89 89),Z622,Z622⟩,Z2022,Z3675,(R Z7045 u74 74)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u49 Z2682 49),Z4203,(R Z7127 u89 89)⟩,⟨⟨Z1376,Z7808,Z1376,Z1376⟩,(R (R (R Z3023 u43 43) u51 51) u57 57),Z6151,(R (R (R Z7238 u74 74) u89 89) u98 98)⟩⟩,⟨⟨⟨Z316,(R (R (R Z7428 u21 21) u85 85) u116 116),Z316,Z316⟩,Z1765,Z3495,(R Z6895 u116 116)⟩,⟨⟨(R u110 Z706 110),(R (R Z7554 u82 82) u116 116),(R u110 Z706 110),(R u110 Z706 110)⟩,Z2156,Z3797,Z7065⟩,⟨⟨Z1155,(R (R Z7664 u21 21) u85 85),Z1155,Z1155⟩,(R Z2757 u50 50),Z4442,Z7150⟩,⟨(R u32 Z1432 32),(R Z3130 u57 57),(R Z6720 u89 89),(R Z7293 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z7327,(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,(R u32 Z1521 32),(R u48 (R u32 Z3280 32) 48),(R (R Z6767 u21 21) u85 85)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z7456,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1886,Z3579,Z6969⟩,⟨⟨Z894,(R Z7587 u89 89),Z894,Z894⟩,Z2341,Z3859,(R Z7094 u82 82)⟩,⟨⟨(R u96 Z1236 96),(R (R Z7692 u89 89) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2840,Z4983,(R (R (R Z7190 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7349 u89 89),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u32 Z1574 32),Z3339,(R (R Z6821 u21 21) u85 85)⟩,⟨⟨Z550,(R (R (R Z7503 u21 21) u82 82) u85 85),Z550,Z550⟩,Z1960,Z3639,(R Z6993 u98 98)⟩,⟨⟨Z992,Z7632,Z992,Z992⟩,(R u113 Z2508 113),Z3978,(R (R Z7113 u21 21) u85 85)⟩,⟨⟨Z1325,(R Z7746 u98 98),Z1325,Z1325⟩,Z2962,Z5610,(R (R Z7221 u74 74) u116 116)⟩⟩,⟨⟨⟨Z289,(R Z7402 u82 82),Z289,Z289⟩,(R u96 Z1645 96),Z3427,Z6853⟩,⟨⟨Z634,(R (R Z7526 u82 82) u98 98),Z634,Z634⟩,(R Z2029 u111 111),Z3761,(R Z7050 u74 74)⟩,⟨⟨Z1107,(R (R (R Z7650 u21 21) u85 85) u98 98),Z1107,Z1107⟩,(R u49 Z2693 49),Z4311,(R Z7134 u98 98)⟩,⟨⟨Z1385,(R Z7836 u116 116),Z1385,Z1385⟩,(R u107 Z3044 107),(R (R Z6301 u21 21) u85 85),(R (R Z7246 u74 74) u89 89)⟩⟩,⟨⟨⟨(R Z323 u3 3),(R (R Z7432 u21 21) u85 85),(R Z323 u3 3),(R Z323 u3 3)⟩,(R u107 Z1796 107),Z3501,(R Z6908 u74 74)⟩,⟨⟨Z761,(R Z7563 u82 82),Z761,Z761⟩,(R u107 (R u105 Z2230 105) 107),Z3813,(R (R Z7070 u21 21) u85 85)⟩,⟨⟨Z1180,(R (R (R Z7674 u21 21) u85 85) u116 116),Z1180,Z1180⟩,Z2777,Z4462,(R Z7160 u116 116)⟩,⟨(R u96 Z1451 96),(R Z3156 u117 117),(R (R Z6736 u21 21) u85 85),Z7298⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),(R (R Z7334 u21 21) u85 85),(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R u32 Z1535 32),Z3318,Z6784⟩,⟨⟨Z475,(R Z7475 u116 116),Z475,Z475⟩,Z1897,Z3613,(R (R Z6974 u21 21) u85 85)⟩,⟨⟨Z936,(R Z7594 u98 98),Z936,Z936⟩,(R u112 (R u110 Z2378 110) 112),Z3866,Z7099⟩,⟨⟨(R u96 Z1245 96),(R Z7697 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R (R Z2887 u104 104) u116 116) u128 128),Z5236,(R (R Z7196 u74 74) u116 116)⟩⟩,⟨⟨⟨Z247,(R (R Z7356 u98 98) u116 116),Z247,Z247⟩,(R u96 Z1600 96),Z3359,(R (R Z6826 u21 21) u85 85)⟩,⟨⟨Z567,(R (R (R Z7508 u21 21) u82 82) u85 85),Z567,Z567⟩,Z1989,Z3647,(R Z7037 u74 74)⟩,⟨⟨Z1002,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z1002,Z1002⟩,(R u113 Z2553 113),Z4030,(R (R Z7117 u21 21) u85 85)⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z7757 u98 98) u116 116),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,(R (R Z2970 u50 50) u57 57),Z5684,(R (R (R Z7229 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7408 u82 82),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3445,(R Z6872 u116 116)⟩,⟨⟨Z657,(R (R Z7530 u82 82) u98 98),Z657,Z657⟩,(R u107 (R u105 Z2110 105) 107),Z3765,Z7055⟩,⟨⟨(R Z1119 u21 21),(R (R Z7655 u21 21) u85 85),(R Z1119 u21 21),(R Z1119 u21 21)⟩,Z2742,Z4354,Z7140⟩,⟨⟨Z1406,Z7851,Z1406,Z1406⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),(R (R (R Z6453 u21 21) u85 85) u98 98),(R Z7264 u74 74)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7436 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1822,Z3510,(R (R Z6920 u21 21) u85 85)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z7568 u21 21) u85 85) u98 98),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R u48 Z2255 48),Z3824,(R Z7076 u116 116)⟩,⟨⟨Z1193,(R (R Z7678 u21 21) u85 85),Z1193,Z1193⟩,(R Z2785 u117 117),Z4518,Z7166⟩,⟨Z1466,(R Z3182 u46 46),(R Z6742 u116 116),(R (R (R Z7308 u21 21) u82 82) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z183,(R (R Z7339 u21 21) u85 85),Z183,Z183⟩,(R u96 Z1549 96),Z3322,(R (R Z6800 u82 82) u116 116)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7485,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1924,Z3617,(R (R Z6979 u21 21) u85 85)⟩,⟨⟨Z967,Z7610,Z967,Z967⟩,(R u112 (R u110 Z2388 110) 112),Z3872,Z7104⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z7709 u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,(R u113 Z2921 113),Z5330,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85)⟩⟩,⟨⟨⟨Z262,(R Z7386 u116 116),Z262,Z262⟩,(R u96 Z1604 96),Z3385,(R Z6831 u89 89)⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z7512 u82 82) u89 89) u98 98),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,Z1997,Z3656,(R (R (R Z7041 u21 21) u74 74) u85 85)⟩,⟨⟨Z1014,(R (R (R Z7641 u21 21) u85 85) u89 89),Z1014,Z1014⟩,(R (R Z2649 u50 50) u51 51),Z4146,(R Z7123 u89 89)⟩,⟨⟨Z1371,(R Z7767 u98 98),Z1371,Z1371⟩,Z2993,Z6051,(R (R (R Z7234 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z304,(R (R (R Z7423 u21 21) u85 85) u89 89),Z304,Z304⟩,(R Z1734 u2 2),Z3462,Z6881⟩,⟨⟨(R Z670 u69 69),(R Z7536 u82 82),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u107 (R u105 Z2125 105) 107),Z3773,Z7059⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z7659 u21 21) u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2749,Z4419,Z7144⟩,⟨(R u32 Z1414 32),Z3109,(R (R (R Z6469 u21 21) u85 85) u116 116),(R (R Z7278 u74 74) u116 116)⟩⟩,⟨⟨⟨Z353,(R Z7441 u89 89),Z353,Z353⟩,Z1841,Z3536,Z6931⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7573 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u110 (R u105 Z2326 105) 110),Z3842,(R Z7082 u82 82)⟩,⟨⟨(R Z1200 u85 85),(R (R Z7682 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R Z2810 u51 51),Z4594,Z7171⟩,⟨(R Z1490 u21 21),(R u110 Z3201 110),(R (R Z6750 u74 74) u82 82),(R Z7315 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z7321 u89 89),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1517 u85 85) u89 89),(R (R Z3258 u111 111) u128 128),(R (R Z6758 u74 74) u116 116)⟩,⟨⟨Z391,(R Z7449 u98 98),Z391,Z391⟩,Z1874,Z3560,(R Z6954 u82 82)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7578 u89 89) u98 98),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u105 Z2338 105),Z3854,(R (R Z7089 u82 82) u116 116)⟩,⟨⟨(R u32 Z1216 32),(R (R Z7687 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2835 u115 115) u117 117),Z4707,(R (R Z7177 u74 74) u89 89)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z7345 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u96 Z1560 96),Z3327,(R (R (R Z6818 u21 21) u85 85) u89 89)⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),(R Z7500 u82 82),(R (R (R Z536 u3 3) u9 9) u43 43),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,(R Z1948 u46 46),Z3633,(R Z6987 u89 89)⟩,⟨⟨Z989,Z7626,Z989,Z989⟩,(R u48 Z2410 48),Z3878,(R (R Z7109 u21 21) u85 85)⟩,⟨⟨Z1315,(R Z7729 u89 89),Z1315,Z1315⟩,(R u113 (R u105 Z2936 105) 113),Z5600,(R (R Z7214 u74 74) u82 82)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u32 Z1642 32),Z3420,(R Z6843 u98 98)⟩,⟨⟨Z626,(R (R Z7519 u82 82) u89 89),Z626,Z626⟩,(R (R Z2024 u104 104) u111 111),Z3679,(R (R Z7047 u74 74) u116 116)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),(R (R (R Z7647 u21 21) u85 85) u98 98),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u49 Z2686 49),Z4211,(R Z7129 u98 98)⟩,⟨⟨Z1378,Z7811,Z1378,Z1378⟩,(R (R (R Z3025 u43 43) u51 51) u57 57),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R Z7239 u74 74) u89 89)⟩⟩,⟨⟨⟨Z320,(R (R Z7429 u21 21) u85 85),Z320,Z320⟩,(R (R Z1788 u3 3) u51 51),Z3496,(R Z6902 u74 74)⟩,⟨⟨Z724,(R (R Z7556 u82 82) u116 116),Z724,Z724⟩,(R (R Z2157 u41 41) u46 46),Z3799,Z7066⟩,⟨⟨Z1166,(R (R Z7665 u21 21) u85 85),Z1166,Z1166⟩,(R Z2759 u50 50),Z4450,Z7151⟩,⟨(R u96 Z1440 96),(R Z3131 u57 57),(R Z6731 u74 74),(R (R Z7295 u21 21) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z141,Z7331,Z141,Z141⟩,(R u32 Z1523 32),(R u48 (R u32 Z3283 32) 48),Z6777⟩,⟨⟨(R u65 Z443 65),Z7458,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1887,Z3589,(R (R (R Z6971 u21 21) u85 85) u89 89)⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z7589 u98 98),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R u112 (R u110 Z2375 110) 112),Z3861,(R (R Z7095 u21 21) u85 85)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7693 u89 89) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2841,Z4984,(R (R Z7191 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7350 u89 89),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1575 32),Z3351,(R (R (R Z6823 u21 21) u85 85) u116 116)⟩,⟨⟨(R u107 Z557 107),(R (R (R Z7504 u21 21) u82 82) u85 85),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u110 Z1970 110),Z3641,Z7007⟩,⟨⟨Z993,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z993,Z993⟩,(R u113 Z2510 113),Z3982,(R (R Z7114 u21 21) u85 85)⟩,⟨⟨Z1327,(R (R Z7754 u98 98) u116 116),Z1327,Z1327⟩,Z2965,Z5625,(R Z7225 u74 74)⟩⟩,⟨⟨⟨Z291,(R Z7403 u82 82),Z291,Z291⟩,(R u96 Z1648 96),Z3428,Z6861⟩,⟨⟨(R Z643 u9 9),(R (R Z7527 u82 82) u98 98),(R Z643 u9 9),(R Z643 u9 9)⟩,(R u48 Z2038 48),Z3762,(R Z7051 u74 74)⟩,⟨⟨Z1108,(R (R (R Z7651 u21 21) u85 85) u98 98),Z1108,Z1108⟩,(R u49 Z2698 49),Z4318,(R Z7135 u98 98)⟩,⟨⟨Z1394,(R Z7841 u116 116),Z1394,Z1394⟩,(R Z3047 u115 115),(R (R Z6303 u21 21) u85 85),(R (R (R Z7251 u74 74) u98 98) u116 116)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7433 u21 21) u85 85),(R Z326 u3 3),(R Z326 u3 3)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z3503,(R (R Z6911 u74 74) u116 116)⟩,⟨⟨Z764,(R Z7565 u82 82),Z764,Z764⟩,(R u107 (R u105 Z2231 105) 107),Z3820,(R Z7071 u89 89)⟩,⟨⟨Z1181,(R (R (R Z7675 u21 21) u85 85) u116 116),Z1181,Z1181⟩,Z2778,Z4471,(R Z7161 u116 116)⟩,⟨(R u96 Z1452 96),(R Z3157 u117 117),(R Z6738 u98 98),(R Z7301 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z7335 u21 21) u85 85),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1546 96),Z3319,(R Z6787 u116 116)⟩,⟨⟨Z478,(R Z7476 u116 116),Z478,Z478⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3614,(R (R (R Z6976 u21 21) u85 85) u116 116)⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z7595 u98 98),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,(R u112 (R u110 Z2385 110) 112),Z3868,(R Z7101 u116 116)⟩,⟨⟨(R u96 Z1247 96),(R Z7702 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2890 u104 104) u128 128),Z5239,(R Z7197 u74 74)⟩⟩,⟨⟨⟨Z256,Z7362,Z256,Z256⟩,(R u96 Z1601 96),Z3375,(R (R Z6827 u21 21) u85 85)⟩,⟨⟨Z580,(R (R (R Z7509 u21 21) u82 82) u85 85),Z580,Z580⟩,Z1990,Z3649,(R Z7038 u74 74)⟩,⟨⟨Z1003,(R (R (R Z7638 u21 21) u85 85) u89 89),Z1003,Z1003⟩,(R (R (R Z2574 u82 82) u98 98) u116 116),Z4047,(R (R Z7118 u89 89) u98 98)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R Z7758 u98 98) u116 116),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,(R (R Z2971 u50 50) u57 57),(R (R Z5981 u21 21) u85 85),(R (R (R Z7230 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7411 u21 21) u85 85),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u49 (R u1 Z1669 1) 49),Z3447,(R Z6873 u116 116)⟩,⟨⟨(R Z665 u69 69),(R Z7531 u82 82),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u107 (R u105 Z2113 105) 107),Z3767,(R (R Z7056 u21 21) u85 85)⟩,⟨⟨Z1137,(R (R Z7656 u21 21) u85 85),Z1137,Z1137⟩,Z2743,Z4362,Z7141⟩,⟨(R Z1409 u89 89),(R (R (R Z3103 u108 108) u116 116) u128 128),(R (R Z6457 u21 21) u85 85),(R Z7267 u74 74)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7438 u89 89) u116 116),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1828,Z3527,(R Z6921 u89 89)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7569 u21 21) u85 85),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R u48 Z2261 48),Z3827,Z7077⟩,⟨⟨(R Z1196 u85 85),(R (R Z7679 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2787,Z4546,Z7167⟩,⟨Z1473,(R Z3184 u46 46),Z6746,(R (R Z7309 u82 82) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z7340 u21 21) u85 85),Z186,Z186⟩,(R u96 Z1556 96),Z3323,(R Z6803 u82 82)⟩,⟨⟨Z512,(R (R (R Z7489 u21 21) u82 82) u85 85),Z512,Z512⟩,Z1930,Z3618,(R (R Z6980 u21 21) u85 85)⟩,⟨⟨(R Z984 u115 115),(R Z7618 u116 116),(R Z984 u115 115),(R Z984 u115 115)⟩,(R u112 (R u110 Z2389 110) 112),Z3873,Z7105⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z7718 u89 89) u116 116),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,(R u113 Z2924 113),Z5590,(R (R (R Z7204 u74 74) u82 82) u89 89)⟩⟩,⟨⟨⟨Z263,(R Z7387 u116 116),Z263,Z263⟩,(R u96 Z1605 96),Z3388,(R (R Z6833 u89 89) u116 116)⟩,⟨⟨Z618,(R (R Z7513 u82 82) u89 89),Z618,Z618⟩,Z2015,Z3665,(R (R Z7042 u74 74) u89 89)⟩,⟨⟨Z1021,(R (R (R Z7642 u21 21) u85 85) u89 89),Z1021,Z1021⟩,(R (R Z2650 u50 50) u51 51),Z4154,(R Z7124 u89 89)⟩,⟨⟨Z1372,Z7774,Z1372,Z1372⟩,Z2997,(R (R Z6053 u21 21) u85 85),(R (R (R Z7235 u21 21) u74 74) u85 85)⟩⟩,⟨⟨⟨Z308,(R (R (R Z7424 u21 21) u85 85) u98 98),Z308,Z308⟩,(R (R Z1735 u2 2) u50 50),Z3488,(R Z6884 u74 74)⟩,⟨⟨Z671,(R Z7542 u82 82),Z671,Z671⟩,(R u105 Z2128 105),Z3774,Z7060⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z7661 u21 21) u85 85) u116 116),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,Z2750,Z4426,(R Z7146 u116 116)⟩,⟨(R u32 Z1418 32),Z3114,Z6621,(R (R Z7280 u74 74) u116 116)⟩⟩,⟨⟨⟨Z354,(R Z7443 u89 89),Z354,Z354⟩,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z3540,(R (R Z6934 u21 21) u85 85)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7574 u21 21) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u110 (R u105 Z2327 105) 110),Z3847,(R (R (R Z7083 u21 21) u82 82) u85 85)⟩,⟨⟨(R u32 Z1203 32),(R (R Z7683 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2822,Z4606,Z7172⟩,⟨Z1502,Z3211,(R Z6751 u74 74),(R Z7317 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20652 ok20652)
