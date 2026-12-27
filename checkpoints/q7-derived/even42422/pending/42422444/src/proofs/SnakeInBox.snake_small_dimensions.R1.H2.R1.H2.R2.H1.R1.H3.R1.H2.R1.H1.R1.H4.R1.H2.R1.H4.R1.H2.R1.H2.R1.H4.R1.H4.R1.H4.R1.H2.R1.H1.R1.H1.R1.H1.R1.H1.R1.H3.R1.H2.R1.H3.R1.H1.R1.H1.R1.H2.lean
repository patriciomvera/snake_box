import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s23049 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9372080982320913285148) (lf 548875) (lf 548875)) (node (lf 1499191) (lf 141302814277668) (lf 1499191) (lf 1499191)) (node (lf 778321) (lf 134148204101646) (lf 778321) (lf 778321)) (lf 3260741)) (node (node (lf 44531361898505) (lf 9297996777246626889772) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058221) (lf 630578717978099720) (lf 12685058221) (lf 12685058221)) (node (lf 2007157) (lf 16509747270) (lf 2007157) (lf 2007157)) (lf 3219847)) (node (node (lf 981886983952621714) (lf 9372026971011221946454) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 179226167271490) (lf 82472767504396) (lf 179226167271490) (lf 179226167271490)) (node (lf 1144052860663513306) (lf 945840589646643226) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1135001672419401772)) (node (node (lf 1044936280432255142) (lf 17247862798) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 65426780905495) (lf 16509747214) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 127550597431346) (lf 3244303) (lf 3244303)) (lf 9372080975723843518480))) (node (node (node (lf 92919001325701) (lf 7527109338470707314718) (lf 92919001325701) (lf 92919001325701)) (node (lf 3825655833) (lf 141302814277682) (lf 3825655833) (lf 3825655833)) (node (lf 134155989721284) (lf 135249997512726) (lf 134155989721284) (lf 134155989721284)) (lf 3293523)) (node (node (lf 47830836387863) (lf 7896044232040197341236) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325087) (lf 91268592222216) (lf 12819325087) (lf 12819325087)) (node (lf 134705544077493) (lf 693636810684973078) (lf 134705544077493) (lf 134705544077493)) (lf 3506559)) (node (node (lf 52228882915343) (lf 882794046778015752) (lf 52228882915343) (lf 52228882915343)) (node (lf 1786060) (lf 7748308127873434304524) (lf 1786060) (lf 1786060)) (node (lf 139105067049149) (lf 4698030116) (lf 139105067049149) (lf 139105067049149)) (lf 1144014369366499382)) (node (node (lf 1342130966965354506) (lf 1318982) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 8120901657) (lf 945840589646282766) (lf 8120901657) (lf 8120901657)) (node (lf 3293467) (lf 9224471022924181962820) (lf 3293467) (lf 3293467)) (lf 8043618169236979400728))) (node (node (node (lf 122891) (lf 9372026940224896368670) (lf 122891) (lf 122891)) (node (lf 67624059232283) (lf 1157562556342026308) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117024664621449384) (lf 573476) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3539297)) (node (node (lf 963870386419859607) (lf 9298239977124063477814) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1548449) (lf 74774038741000) (lf 1548449) (lf 1548449)) (node (lf 140204444672215) (lf 945838390623223830) (lf 140204444672215) (lf 140204444672215)) (lf 810737553593761820)) (node (node (lf 1319065) (lf 725162012774154252) (lf 1319065) (lf 1319065)) (node (lf 7583965201) (lf 945832893065084940) (lf 7583965201) (lf 7583965201)) (node (lf 1056895) (lf 127550597431332) (lf 1056895) (lf 1056895)) (lf 981902377450422358)) (node (node (lf 11142112670088899641358) (lf 1157532866440626198) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14698569883) (lf 91266713174030) (lf 14698569883) (lf 14698569883)) (node (lf 3211559) (lf 9076897078030818508882) (lf 3211559) (lf 3211559)) (lf 8855148809891132719132))) (node (node (node (lf 774704907479523460) (lf 7822230229749414133804) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 137451705688218) (lf 1108000965712068690) (lf 137451705688218) (lf 137451705688218)) (node (lf 2089201) (lf 13153894450) (lf 2089201) (lf 2089201)) (lf 3539313)) (node (node (lf 50031738724379) (lf 9371927876426256826426) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857246274) (lf 1125974681821478920) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1153058410315284664) (lf 84667093254170) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981871586225709086)) (node (node (lf 95668787273890) (lf 2105358) (lf 95668787273890) (lf 95668787273890)) (node (lf 64327672045637) (lf 9076743917160580661260) (lf 64327672045637) (lf 64327672045637)) (node (lf 3293443) (lf 945847188461338662) (lf 3293443) (lf 3293443)) (lf 7379409277394614468624)) (node (node (lf 16174686377) (lf 88521021374490) (lf 16174686377) (lf 16174686377)) (node (lf 16980353243) (lf 1107993268392067086) (lf 16980353243) (lf 16980353243)) (lf 3326259) (lf 7379535384781250838556)))) (node (node (node (node (lf 1335443) (lf 7527046288075924013086) (lf 1335443) (lf 1335443)) (node (lf 65425170161715) (lf 137449758998564) (lf 65425170161715) (lf 65425170161715)) (node (lf 2105565) (lf 1126034055449444366) (lf 2105565) (lf 2105565)) (lf 3211591)) (node (node (lf 82209907429036952849055752) (lf 8855401020266358947884) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 693629111150690312) (lf 16980091053) (lf 16980091053)) (node (lf 68727329169461) (lf 134154512400466) (lf 68727329169461) (lf 68727329169461)) (lf 3375485)) (node (node (lf 10478164998020239958042) (lf 9372081016405773746266) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259987013) (lf 9395650572) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144052310303523002) (lf 945840591391571994) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 900818892459933748)) (node (node (lf 3154485259) (lf 137449758998542) (lf 3154485259) (lf 3154485259)) (node (lf 14430126230) (lf 82466727706638) (lf 14430126230) (lf 14430126230)) (node (lf 3457297) (lf 135247849947186) (lf 3457297) (lf 3457297)) (lf 8043483061248158040088))) (node (node (node (lf 110511187435657) (lf 8855274911780210950174) (lf 110511187435657) (lf 110511187435657)) (node (lf 8120639541) (lf 141304022384690) (lf 8120639541) (lf 8120639541)) (node (lf 62129453998121) (lf 10335174682) (lf 62129453998121) (lf 62129453998121)) (lf 3359063)) (node (node (lf 87421443301523) (lf 9371900851529957670964) (lf 87421443301523) (lf 87421443301523)) (node (lf 17114325151) (lf 127552476479496) (lf 17114325151) (lf 17114325151)) (node (lf 9150688575524852891828) (lf 747680004066017302) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 702640711203520528)) (node (node (lf 86441664369572614550798350) (lf 945844441561317384) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12249052440094493409292) (lf 7748326142271943819276) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1153060609606779068) (lf 107756837699620) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 963872585778118714)) (node (node (lf 3020201997) (lf 1319020) (lf 3020201997) (lf 3020201997)) (node (lf 67626341195859) (lf 1125984577425457166) (lf 67626341195859) (lf 67626341195859)) (node (lf 3473693) (lf 1108000964973576262) (lf 3473693) (lf 3473693)) (lf 9372026936926361485336))) (node (node (node (lf 42333143965709) (lf 7895981175048344272936) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959840795) (lf 141302814277702) (lf 3959840795) (lf 3959840795)) (node (lf 893035) (lf 16375513124) (lf 893035) (lf 893035)) (lf 3260771)) (node (node (lf 10330573028833030774806) (lf 7896107285733515526202) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1450145) (lf 945830694041829384) (lf 1450145) (lf 1450145)) (node (lf 140204310192311) (lf 1107967979624480790) (lf 140204310192311) (lf 140204310192311)) (lf 918823944650850332)) (node (node (lf 1315079681447624741) (lf 88520081571852) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1522266157712302146) (lf 882782497476739084) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 2105599) (lf 137447141638180) (lf 2105599) (lf 2105599)) (lf 1135039055815114819)) (node (node (lf 3288719401) (lf 88520753250326) (lf 3288719401) (lf 3288719401)) (node (lf 1810525) (lf 4698030094) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 1126034055449444460) (lf 3195179) (lf 3195179)) (lf 6862945485923151052828))) (node (node (node (lf 918828892453707908) (lf 9150395803058917769260) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094124061) (lf 1157559260223012968) (lf 4094124061) (lf 4094124061)) (node (lf 17047617710) (lf 884786) (lf 17047617710) (lf 17047617710)) (lf 3211639)) (node (node (lf 50031738707979) (lf 9372026963314640552008) (lf 50031738707979) (lf 50031738707979)) (node (lf 117111478853765) (lf 9395355660) (lf 117111478853765) (lf 117111478853765)) (node (lf 69827377979499) (lf 7231871359099246788634) (lf 69827377979499) (lf 69827377979499)) (lf 1134999473396146216)) (node (node (lf 26940786663461) (lf 17247272974) (lf 26940786663461) (lf 26940786663461)) (node (lf 134705007206597) (lf 1125976880844734476) (lf 134705007206597) (lf 134705007206597)) (node (lf 3416479) (lf 1044942872669356082) (lf 3416479) (lf 3416479)) (lf 7379454313390888255504)) (node (node (lf 168229171789875) (lf 141297579819034) (lf 168229171789875) (lf 168229171789875)) (node (lf 14832803997) (lf 7248330766) (lf 14832803997) (lf 14832803997)) (lf 3391803) (lf 8855274910680699322396)))) (node (node (node (node (lf 13221601413) (lf 8043564129339985739806) (lf 13221601413) (lf 13221601413)) (node (lf 65424633159703) (lf 1157552658723962918) (lf 65424633159703) (lf 65424633159703)) (node (lf 23757406274) (lf 91269531746326) (lf 23757406274) (lf 23757406274)) (lf 3342663)) (node (node (lf 96767761850504) (lf 9372026947921477763116) (lf 96767761850504) (lf 96767761850504)) (node (lf 4228341807) (lf 74771488423944) (lf 4228341807) (lf 4228341807)) (node (lf 139104933028083) (lf 135255500439656) (lf 139104933028083) (lf 139104933028083)) (lf 3473789)) (node (node (lf 990895282853224602) (lf 9372081032898448162936) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 99135754527527676485877768) (lf 127552744914956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727732019261) (lf 9224416956638909235226) (lf 68727732019261) (lf 68727732019261)) (lf 981883685752750132)) (node (node (lf 7181017099) (lf 17248239642) (lf 7181017099) (lf 7181017099)) (node (lf 5973401673) (lf 1044917583901540366) (lf 5973401673) (lf 5973401673)) (node (lf 3326231) (lf 1044942872669372484) (lf 3326231) (lf 3326231)) (lf 8043492068447412797464))) (node (node (node (lf 900803498022609028) (lf 8043681222930297585694) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12416639145) (lf 1044942876494856260) (lf 12416639145) (lf 12416639145)) (node (lf 136905372803301) (lf 127553684439066) (lf 136905372803301) (lf 136905372803301)) (lf 3391835)) (node (node (lf 118208171548823) (lf 7379535399074901999670) (lf 118208171548823) (lf 118208171548823)) (node (lf 1056831) (lf 693629114103578632) (lf 1056831) (lf 1056831)) (node (lf 69827109511255) (lf 82470620135446) (lf 69827109511255) (lf 69827109511255)) (lf 900799095143686160)) (node (node (lf 104464343359638) (lf 141296371859464) (lf 104464343359638) (lf 104464343359638)) (node (lf 14832738445) (lf 76970511859724) (lf 14832738445) (lf 14832738445)) (node (lf 14093889002893577470014) (lf 1107993268392067108) (lf 14093889002893577470014) (lf 14093889002893577470014)) (lf 1144016570873266234)) (node (node (lf 103365905588364) (lf 16510099574) (lf 103365905588364) (lf 103365905588364)) (node (lf 12765696389844770185242) (lf 4697915406) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3440927) (lf 134148204101702) (lf 3440927) (lf 3440927)) (lf 6420178592157042720796))) (node (node (node (lf 9887797121270329483274) (lf 9371846801737359360040) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 94905178124558541550665754) (lf 134151224066118) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68726792478797) (lf 107763280150566) (lf 68726792478797) (lf 68726792478797)) (lf 3342697)) (node (node (lf 828750302635278472) (lf 8043699252721969889338) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 565315) (lf 882780301003620360) (lf 565315) (lf 565315)) (node (lf 1144050661371592886) (lf 1098960780235685910) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 1134996726765027356)) (node (node (lf 1368103) (lf 882794047046451212) (lf 1368103) (lf 1368103)) (node (lf 120410953375891) (lf 9076680866765797359628) (lf 120410953375891) (lf 120410953375891)) (node (lf 3162371) (lf 91264163135526) (lf 3162371) (lf 3162371)) (lf 1144052852273938499)) (node (node (lf 3288670225) (lf 1125988427595989014) (lf 3288670225) (lf 3288670225)) (node (lf 6241869853) (lf 134148203626510) (lf 6241869853) (lf 6241869853)) (lf 3326251) (lf 8043555121041219354652))) (node (node (node (lf 25840603750411) (lf 9371765739143089799212) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107765) (lf 141303619682412) (lf 8389107765) (lf 8389107765)) (node (lf 13577380161131920359472) (lf 13153910852) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375481)) (node (node (lf 87421711769747) (lf 9372026965513663807564) (lf 87421711769747) (lf 87421711769747)) (node (lf 125908377182341) (lf 882782497342078988) (lf 125908377182341) (lf 125908377182341)) (node (lf 68727731871803) (lf 945840589646479386) (lf 68727731871803) (lf 68727731871803)) (lf 837764093187670060)) (node (node (lf 57727112241161) (lf 4697890830) (lf 57727112241161) (lf 57727112241161)) (node (lf 134155184283844) (lf 11140382734) (lf 134155184283844) (lf 134155184283844)) (node (lf 3547567) (lf 127550328717362) (lf 3547567) (lf 3547567)) (lf 7379517363785671557136)) (node (node (lf 64325524299813) (lf 1157562553523453978) (lf 64325524299813) (lf 64325524299813)) (node (lf 9298154428528259072156) (lf 115455969345550) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3440961) (lf 8043681221830785957916)))) (node (node (node (node (lf 40133852274697) (lf 6863008537417445982238) (lf 40133852274697) (lf 40133852274697)) (node (lf 855785096552431766) (lf 10805100594) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16242213026) (lf 115458787917846) (lf 16242213026) (lf 16242213026)) (lf 3162451)) (node (node (lf 14161240211) (lf 9297996778346138517550) (lf 14161240211) (lf 14161240211)) (node (lf 8523341879) (lf 1098953083653832712) (lf 8523341879) (lf 8523341879)) (node (lf 139104933028021) (lf 135256305746036) (lf 139104933028021) (lf 139104933028021)) (lf 3383707)) (node (node (lf 17044242358287) (lf 1157502079175065608) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490487432) (lf 5682272791614206427148) (lf 13490487432) (lf 13490487432)) (node (lf 114852675792889672658288700) (lf 9224470999834437779482) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1144013272338382900)) (node (node (lf 7181131787) (lf 17248337958) (lf 7181131787) (lf 7181131787)) (node (lf 8120901717) (lf 84664811470862) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 1044942872938086468) (lf 3522841) (lf 3522841)) (lf 7379508360984463310872))) (node (node (node (lf 1006739467) (lf 8855419026968287068190) (lf 1006739467) (lf 1006739467)) (node (lf 16711622837) (lf 1157559257807093828) (lf 16711622837) (lf 16711622837)) (node (lf 136905372803241) (lf 137449289236506) (lf 136905372803241) (lf 136905372803241)) (lf 3440993)) (node (node (lf 118209782210711) (lf 9371846809433940754486) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564833) (lf 9224065665972369047560) (lf 1564833) (lf 1564833)) (node (lf 1684412239320891446) (lf 9076545764274534137878) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734173611149213724)) (node (node (lf 270361) (lf 88520081391628) (lf 270361) (lf 270361)) (node (lf 7583965261) (lf 1125976880844144652) (lf 7583965261) (lf 7583965261)) (node (lf 17114816759) (lf 134148203790372) (lf 17114816759) (lf 17114816759)) (lf 1135019264605519939)) (node (node (lf 12617883788) (lf 725164212468531222) (lf 12617883788) (lf 12617883788)) (node (lf 16846135515) (lf 134148203511822) (lf 16846135515) (lf 16846135515)) (node (lf 3260709) (lf 1044950569519480914) (lf 3260709) (lf 3260709)) (lf 7526983236581629083676))) (node (node (node (lf 112711552868493) (lf 6641611587432091074604) (lf 112711552868493) (lf 112711552868493)) (node (lf 137451705696443) (lf 141304022384710) (lf 137451705696443) (lf 137451705696443)) (node (lf 62129722466349) (lf 11140956198) (lf 62129722466349) (lf 62129722466349)) (lf 3441009)) (node (node (lf 32437673631771) (lf 9371909862027747311674) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 8560235080896750436360) (lf 46734412161093) (lf 46734412161093)) (node (lf 113643749955258445950812216) (lf 1044917584170647574) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 837756396606275614)) (node (node (lf 161631833489447) (lf 141296640294924) (lf 161631833489447) (lf 161631833489447)) (node (lf 1089990970954113170) (lf 1098955282677547020) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3227907) (lf 91266713436198) (lf 3227907) (lf 3227907)) (lf 7379400270195359711248)) (node (node (lf 11879702673) (lf 88521021210650) (lf 11879702673) (lf 11879702673)) (node (lf 6241755165) (lf 945863679390810126) (lf 6241755165) (lf 6241755165)) (lf 3162419) (lf 8043591149838238384156))) (node (node (node (lf 1187857) (lf 7896044227642150830124) (lf 1187857) (lf 1187857)) (node (lf 12685107381) (lf 141304022384748) (lf 12685107381) (lf 12685107381)) (node (lf 16443662547) (lf 14093533254) (lf 16443662547) (lf 16443662547)) (lf 3473785)) (node (node (lf 837756402579759250) (lf 9298239993616737894484) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1026937276964839556) (lf 76973061816332) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13946297033705294348346) (lf 8560172040397571784730) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 981879287706239020)) (node (node (lf 97318121824393) (lf 141301337702414) (lf 97318121824393) (lf 97318121824393)) (node (lf 65426781003847) (lf 14093533198) (lf 65426781003847) (lf 65426781003847)) (node (lf 3178765) (lf 1044950569250865202) (lf 3178765) (lf 3178765)) (lf 7896107262643771342864)) (node (node (lf 134153036562613) (lf 10805100580) (lf 134153036562613) (lf 134153036562613)) (node (lf 8523604055) (lf 127550597431310) (lf 8523604055) (lf 8523604055)) (lf 3547567) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 17314627594) (lf 6862945487022662680606) (lf 17314627594) (lf 17314627594)) (node (lf 31339772796951) (lf 17247862820) (lf 31339772796951) (lf 31339772796951)) (node (lf 761945) (lf 135247849947150) (lf 761945) (lf 761945)) (lf 3293509)) (node (node (lf 44533509398537) (lf 7896125292435443646508) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685058205) (lf 630578721870413832) (lf 12685058205) (lf 12685058205)) (node (lf 68727597867093) (lf 16778215494) (lf 68727597867093) (lf 68727597867093)) (lf 3244411)) (node (node (lf 1286173) (lf 9298276023513268551766) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 84671790792716) (lf 1646665) (lf 1646665)) (node (lf 1144052860663513274) (lf 1044919782925189146) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 918829992434565166)) (node (node (lf 8560118009301034123400) (lf 134151224066062) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 103367511432038939215151126) (lf 16778215438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 1108013059601662002) (lf 3293455) (lf 3293455)) (lf 5829873772398985314328))) (node (node (node (lf 110511187370117) (lf 7822257243650597011486) (lf 110511187370117) (lf 110511187370117)) (node (lf 8120639543) (lf 17247862834) (lf 8120639543) (lf 8120639543)) (node (lf 1908841) (lf 137449020801046) (lf 1908841) (lf 1908841)) (lf 3342675)) (node (node (lf 47832447000599) (lf 8043618184630142189620) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 9127215112) (lf 12819292319) (lf 12819292319)) (node (lf 9298276040563618513108) (lf 693636813235109910) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3539327)) (node (node (lf 52231030431771) (lf 1157532865501102088) (lf 52231030431771) (lf 52231030431771)) (node (lf 1679437) (lf 693631310845132812) (lf 1679437) (lf 1679437)) (node (lf 139104664395965) (lf 115454224252964) (lf 139104664395965) (lf 139104664395965)) (lf 900822190994817082)) (node (node (lf 1342130966965370890) (lf 14094180434) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 1794139) (lf 1044919782924828686) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 1044950569250865222) (lf 3375389) (lf 3375389)) (lf 7822320290746845429784))) (node (node (node (lf 221195) (lf 9372080983420424912926) (lf 221195) (lf 221195)) (node (lf 34638576115739) (lf 115459526115398) (lf 34638576115739) (lf 34638576115739)) (node (lf 1117020815994978472) (lf 14093533220) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162467)) (node (node (lf 963870386419851410) (lf 9372026953419035902006) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2105533) (lf 1098953083654012936) (lf 2105533) (lf 2105533)) (node (lf 140204444672183) (lf 1044917583901769750) (lf 140204444672183) (lf 140204444672183)) (lf 837759151358033948)) (node (node (lf 1319057) (lf 1157507577001721868) (lf 1319057) (lf 1319057)) (node (lf 1728595) (lf 1044912086343630860) (lf 1728595) (lf 1728595)) (node (lf 1056893) (lf 1108013059601661988) (lf 1056893) (lf 1056893)) (lf 1135024764781297750)) (node (node (lf 11879702695) (lf 141297311072278) (lf 11879702695) (lf 11879702695)) (node (lf 138003407855771) (lf 1098969576328445966) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309863) (lf 9224471030620763357266) (lf 3309863) (lf 3309863)) (lf 9150296715071022415900))) (node (node (node (lf 918820095555379332) (lf 7896017206044386557996) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1548349) (lf 1157560358258262098) (lf 1548349) (lf 1548349)) (node (lf 17114734767) (lf 573490) (lf 17114734767) (lf 17114734767)) (lf 3277173)) (node (node (lf 32437673615371) (lf 9372026955618059157562) (lf 32437673615371) (lf 32437673615371)) (node (lf 117111747322053) (lf 9076897037348888281096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153058410315186360) (lf 84669643391002) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1134996726899245086)) (node (node (lf 100066833784994) (lf 141297310679054) (lf 100066833784994) (lf 100066833784994)) (node (lf 12544308438262711230532) (lf 9003056020057410568204) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 3318163) (lf 1107976775717978150) (lf 3318163) (lf 3318163)) (lf 7526983229984559317008)) (node (node (lf 16174686353) (lf 141297579507738) (lf 16174686353) (lf 16174686353)) (node (lf 14832853149) (lf 1126007667169984526) (lf 14832853149) (lf 14832853149)) (lf 3424565) (lf 7822257242551085383708)))) (node (node (node (node (lf 10872832132) (lf 7895981169550786134046) (lf 10872832132) (lf 10872832132)) (node (lf 30239992635415) (lf 141304022384676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810593) (lf 1126035154961088526) (lf 1810593) (lf 1810593)) (lf 3227975)) (node (node (lf 97316510998665) (lf 9150548925446248644652) (lf 97316510998665) (lf 97316510998665)) (node (lf 16980091037) (lf 74769206722568) (lf 16980091037) (lf 16980091037)) (node (lf 1675407239156768852) (lf 137453047332946) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3391869)) (node (node (lf 85837127663781805736280076) (lf 9298276037806919712880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 107761535320076) (lf 40136939708425) (lf 40136939708425)) (node (lf 2072701) (lf 9002956948562189631514) (lf 2072701) (lf 2072701)) (lf 918833290969448500)) (node (node (lf 7181033517) (lf 141304022384654) (lf 7181033517) (lf 7181033517)) (node (lf 135254360342678) (lf 882787994900283406) (lf 135254360342678) (lf 135254360342678)) (node (lf 3490065) (lf 137447141638194) (lf 3490065) (lf 3490065)) (lf 6862900447727854010392))) (node (node (node (lf 110512261177481) (lf 9150422816960100646942) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825541145) (lf 107762944622660) (lf 3825541145) (lf 3825541145)) (node (lf 66527500509225) (lf 107762474844186) (lf 66527500509225) (lf 66527500509225)) (lf 3424599)) (node (node (lf 100615582834835) (lf 9298239976024551850036) (lf 100615582834835) (lf 100615582834835)) (node (lf 516157) (lf 9127690248) (lf 516157) (lf 516157)) (node (lf 9298262528114529304756) (lf 82466727821334) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 774708755769425936)) (node (node (lf 86441664369572614550765582) (lf 1157540562082611208) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12249124504285802504204) (lf 693631315676971020) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1153060609204125884) (lf 945863679390810148) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 981886984287633466)) (node (node (lf 7315234853) (lf 2105452) (lf 7315234853) (lf 7315234853)) (node (lf 52232909905947) (lf 91262015537166) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490077) (lf 1126015363751493702) (lf 3490077) (lf 3490077)) (lf 9372080980121890029592))) (node (node (node (lf 42334217707533) (lf 9371765736944066543656) (lf 42334217707533) (lf 42334217707533)) (node (lf 8254873651) (lf 7248330785) (lf 8254873651) (lf 8254873651)) (node (lf 1007723) (lf 16509747236) (lf 1007723) (lf 1007723)) (lf 3309923)) (node (node (lf 84628054252200188107210760) (lf 8043681238323460374586) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105521) (lf 74774038855688) (lf 2105521) (lf 2105521)) (node (lf 1144050661371822294) (lf 882787995034877974) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 918820090991370268)) (node (node (lf 160531650773029) (lf 141296639705100) (lf 160531650773029) (lf 160531650773029)) (node (lf 1522266157846519874) (lf 7748515293456293724172) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2105597) (lf 1108019656671526948) (lf 2105597) (lf 2105597)) (lf 1144046257687216240)) (node (node (lf 3288719377) (lf 141297311383574) (lf 3288719377) (lf 3288719377)) (node (lf 6241869909) (lf 115454224252942) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 1126035154961088620) (lf 3244331) (lf 3244331)) (lf 8043537106642709839900))) (node (node (node (lf 7527046286980976582788) (lf 9371756731943835041836) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8389107771) (lf 1157560359734657128) (lf 8389107771) (lf 8389107771)) (node (lf 62129722695729) (lf 16375513138) (lf 62129722695729) (lf 62129722695729)) (lf 3252619)) (node (node (lf 10404224882845128286218) (lf 9298276015816687157320) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 125907571875973) (lf 693631310173945868) (lf 125907571875973) (lf 125907571875973)) (node (lf 69827377979483) (lf 747682207786909722) (lf 69827377979483) (lf 69827377979483)) (lf 783720897659125804)) (node (node (lf 31338833174565) (lf 3355713550) (lf 31338833174565) (lf 31338833174565)) (node (lf 1098999269653364932) (lf 9076897039547911536652) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3449251) (lf 107759387836466) (lf 3449251) (lf 3449251)) (lf 6641602564839673528336)) (node (node (lf 168229171806259) (lf 1107974029354909722) (lf 168229171806259) (lf 168229171806259)) (node (lf 16980353229) (lf 134148203790350) (lf 16980353229) (lf 16980353229)) (lf 3350935) (lf 9150422815860589019164)))) (node (node (node (node (lf 107761535877253) (lf 6862999530218191224862) (lf 107761535877253) (lf 107761535877253)) (node (lf 93696104730989123407757334) (lf 1157560355305472038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 10066739222) (lf 1990885) (lf 1990885)) (lf 3424585)) (node (node (lf 792721505079361672) (lf 9298276000423524368428) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228341791) (lf 945830694041534472) (lf 4228341791) (lf 4228341791)) (node (lf 139104664576213) (lf 16375513196) (lf 139104664576213) (lf 139104664576213)) (lf 3506557)) (node (node (lf 8117414157133615939724) (lf 1319041) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99135754527527676485861384) (lf 9396125708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68727329366109) (lf 1098962979259252762) (lf 68727329366109) (lf 68727329366109)) (lf 1080962877555081268)) (node (node (lf 3959808011) (lf 1318948) (lf 3959808011) (lf 3959808011)) (node (lf 8120901719) (lf 82470620020750) (lf 8120901719) (lf 8120901719)) (node (lf 3408153) (lf 107759387852868) (lf 3408153) (lf 3408153)) (lf 6641602569237720039448))) (node (node (node (lf 900812294115631236) (lf 8043699237328807100446) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12416639129) (lf 1157552660737228868) (lf 12416639129) (lf 12416639129)) (node (lf 136904835899561) (lf 10335649818) (lf 136904835899561) (lf 136904835899561)) (lf 3318163)) (node (node (lf 118209782161559) (lf 8043618185729653817398) (lf 118209782161559) (lf 118209782161559)) (node (lf 499769) (lf 8559982879317617229832) (lf 499769) (lf 499769)) (node (lf 69827109511223) (lf 1098960780235407382) (lf 69827109511223) (lf 69827109511223)) (lf 918813493921603600)) (node (node (lf 1318945) (lf 1157559253780561928) (lf 1318945) (lf 1318945)) (node (lf 121509793800333) (lf 945832893064970252) (lf 121509793800333) (lf 121509793800333)) (node (lf 115457138711704186634616894) (lf 115454224416804) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1080976071694614604)) (node (node (lf 12617908397) (lf 17248993398) (lf 12617908397) (lf 12617908397)) (node (lf 14832853203) (lf 115454224138254) (lf 14832853203) (lf 14832853203)) (node (lf 3178789) (lf 137447141638214) (lf 3178789) (lf 3178789)) (lf 6641539521041959993372))) (node (node (node (lf 9887797121271134789642) (lf 9298239969427482083368) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 138001394393243) (lf 141303619682374) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930564993069) (lf 11140644902) (lf 59930564993069) (lf 59930564993069)) (lf 3244397)) (node (node (lf 101165808427144) (lf 8043735281518988918842) (lf 101165808427144) (lf 101165808427144)) (node (lf 581699) (lf 945830694041993224) (lf 581699) (lf 581699)) (node (lf 1144050111280234678) (lf 945838392368316438) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 1144003926019784732)) (node (node (lf 30239724216359) (lf 88520081850380) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970954121427) (lf 945832893065248780) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 3187075) (lf 882796791127900198) (lf 3187075) (lf 3187075)) (lf 7379382255796850196496)) (node (node (lf 7583703081) (lf 1157562553255018518) (lf 7583703081) (lf 7583703081)) (node (lf 8389369941) (lf 135247849472014) (lf 8389369941) (lf 8389369941)) (lf 3359023) (lf 6862972507520915324956))) (node (node (node (lf 9961448981879765196810) (lf 7379535393577343860780) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 4094009373) (lf 135250735710316) (lf 4094009373) (lf 4094009373)) (node (lf 140753663492272) (lf 115461874925636) (lf 140753663492272) (lf 140753663492272)) (lf 3408249)) (node (node (lf 102814874558611) (lf 9372081008709192351820) (lf 102814874558611) (lf 102814874558611)) (node (lf 954875284611965060) (lf 76970511679500) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 69827243630651) (lf 84669643505690) (lf 69827243630651) (lf 69827243630651)) (lf 918828892922937388)) (node (node (lf 26940786647049) (lf 10805100558) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761367) (lf 409614) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 7248330802) (lf 3383707) (lf 3383707)) (lf 9371765723749927010320)) (node (node (lf 11363716799950966136868) (lf 17247387684) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6376087639) (lf 1098993765584617486) (lf 6376087639) (lf 6376087639)) (lf 3473729) (lf 8043699236229295472668)))) (node (node (node (node (lf 40134926016521) (lf 8043600158137004769310) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107989974287311014) (lf 17247551538) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443580645) (lf 127553416003606) (lf 16443580645) (lf 16443580645)) (lf 3195219)) (node (node (lf 115459056910483) (lf 9371783754641110941742) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228243487) (lf 1125974681820708872) (lf 4228243487) (lf 4228243487)) (node (lf 136905641074869) (lf 137455329034356) (lf 136905641074869) (lf 136905641074869)) (lf 3408255)) (node (node (lf 34636696870935) (lf 10805641224) (lf 34636696870935) (lf 34636696870935)) (node (lf 15570903176) (lf 6124994649384040972300) (lf 15570903176) (lf 15570903176)) (node (lf 114852675792889672121417788) (lf 882796790993436708) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 837769597188259894)) (node (node (lf 1342104577880981514) (lf 1318962) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 5973385241) (lf 84665750994958) (lf 5973385241) (lf 5973385241)) (node (lf 3195163) (lf 9076843027138708570180) (lf 3195163) (lf 3195163)) (lf 7822230218754297856024))) (node (node (node (lf 1812045835) (lf 9150566932148176764958) (lf 1812045835) (lf 1812045835)) (node (lf 12416524441) (lf 1107993271278157892) (lf 12416524441) (lf 12416524441)) (node (lf 132506789159081) (lf 11140382756) (lf 132506789159081) (lf 132506789159081)) (lf 3473761)) (node (node (lf 819742003801809042) (lf 9371864823832450269238) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 2105535) (lf 74770146426888) (lf 2105535) (lf 2105535)) (node (lf 1684415537855774774) (lf 9224119716864478986262) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 711654507528044572)) (node (node (lf 270353) (lf 141296639524876) (lf 270353) (lf 270353)) (node (lf 5436448785) (lf 747674511205515276) (lf 5436448785) (lf 5436448785)) (node (lf 17114816703) (lf 135247849635876) (lf 17114816703) (lf 17114816703)) (lf 1144026466477916236)) (node (node (lf 103365905588364) (lf 141297310793750) (lf 103365905588364) (lf 103365905588364)) (node (lf 14832853147) (lf 135247849357326) (lf 14832853147) (lf 14832853147)) (node (lf 3309861) (lf 1098993765584830546) (lf 3309861) (lf 3309861)) (lf 7822131141761518780444))) (node (node (node (lf 112710479093893) (lf 6862999537914772619308) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126004373065261210) (lf 1044950573076250706) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68726792233005) (lf 134151559610406) (lf 68726792233005) (lf 68726792233005)) (lf 3457393)) (node (node (lf 50029859676187) (lf 8855419042361449857082) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953868503918762827842) (lf 9002956938666584981512) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 113643749955258445145505848) (lf 1098960780235997206) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 900809546275553310)) (node (node (lf 161631833538599) (lf 1157559254048997388) (lf 161631833538599) (lf 161631833538599)) (node (lf 1744981) (lf 8560235083095773691916) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 1098969576328708134) (lf 3252619) (lf 3252619)) (lf 8043483056850111528976)) (node (node (lf 11879686313) (lf 84671052791834) (lf 11879686313) (lf 11879686313)) (node (lf 8389369885) (lf 1044942872669356046) (lf 8389369885) (lf 8389369885)) (lf 3195187) (lf 6863008536317934354460))) (node (node (node (lf 9346855575561) (lf 8043618180232095678508) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107373) (lf 1126034058066739316) (lf 12685107373) (lf 12685107373)) (node (lf 16846348531) (lf 15570108486) (lf 16846348531) (lf 16846348531)) (lf 3506553)) (node (node (lf 981871590655615122) (lf 9372026969911710318676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1468220762355195970) (lf 1098955282677088268) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13946306040904549089338) (lf 882790196608270362) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 1080958479508570156)) (node (node (lf 101716168335497) (lf 7248027662) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834326425623) (lf 15570108430) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 115455969345586) (lf 3244301) (lf 3244301)) (lf 8043681215233716191248)) (node (node (lf 16376070325) (lf 17247551524) (lf 16376070325) (lf 16376070325)) (node (lf 6376054815) (lf 1099005860212703246) (lf 6376054815) (lf 6376054815)) (lf 3178821) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 1204357) (lf 8043537107742221467678) (lf 1204357) (lf 1204357)) (node (lf 65424767508503) (lf 141303619682340) (lf 65424767508503) (lf 65424767508503)) (node (lf 1056857) (lf 137447141638158) (lf 1056857) (lf 1056857)) (lf 3342661)) (node (node (lf 82209907429036952849072140) (lf 9371864818334892130348) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091061) (lf 9076428662987640897544) (lf 16980091061) (lf 16980091061)) (node (lf 68727597867061) (lf 127557442535506) (lf 68727597867061) (lf 68727597867061)) (lf 3277179)) (node (node (lf 51129237069837) (lf 9372081014206750490710) (lf 51129237069837) (lf 51129237069837)) (node (lf 44535120453701) (lf 9395535884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144052860663316666) (lf 84669643669530) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 819754099167117364)) (node (node (lf 1044936280432255112) (lf 135250735710222) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 135804116164759) (lf 693636807732150286) (lf 135804116164759) (lf 135804116164759)) (node (lf 3408145) (lf 1126027458379579442) (lf 3408145) (lf 3408145)) (lf 6862891440528599253016))) (node (node (node (lf 110512261111941) (lf 7896044219945569435678) (lf 110512261111941) (lf 110512261111941)) (node (lf 3825639465) (lf 141303753916466) (lf 3825639465) (lf 3825639465)) (node (lf 66528037642313) (lf 10335059994) (lf 66528037642313) (lf 66528037642313)) (lf 3391829)) (node (node (lf 47832447049751) (lf 9150539922645040398388) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 107761266884616) (lf 17114325175) (lf 17114325175)) (node (lf 9298276040563618513076) (lf 9002704744784033169430) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 98966985793588)) (node (node (lf 52231030431767) (lf 88519813414920) (lf 52231030431767) (lf 52231030431767)) (node (lf 44535388872717) (lf 693631311784656908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153060609606975708) (lf 7248166948) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 918836589504331834)) (node (node (lf 1417261) (lf 17248698450) (lf 1417261) (lf 1417261)) (node (lf 51133398278171) (lf 84669643309070) (lf 51133398278171) (lf 51133398278171)) (node (lf 3391773) (lf 115455969345606) (lf 3391773) (lf 3391773)) (lf 8043681219631762702360))) (node (node (node (lf 1155085) (lf 6641602578033813061672) (lf 1155085) (lf 1155085)) (node (lf 4228341787) (lf 141301337702470) (lf 4228341787) (lf 4228341787)) (node (lf 1117024664621220008) (lf 15570108452) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3195235)) (node (node (lf 1253401) (lf 9372062982216054931510) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 1107960283042971656) (lf 1515681) (lf 1515681)) (node (lf 136905775308983) (lf 82470620250134) (lf 136905775308983) (lf 136905775308983)) (lf 837755297094647836)) (node (node (lf 1368227) (lf 725164211797442572) (lf 1368227) (lf 1368227)) (node (lf 50033618231379) (lf 76973062111244) (lf 50033618231379) (lf 50033618231379)) (node (lf 1056889) (lf 134148204101668) (lf 1056889) (lf 1056889)) (lf 1135026963804553306)) (node (node (lf 12819226791) (lf 1044923634303172630) (lf 12819226791) (lf 12819226791)) (node (lf 16846119067) (lf 1125991174495322126) (lf 16846119067) (lf 16846119067)) (node (lf 3326247) (lf 1126027458379612264) (lf 3326247) (lf 3326247)) (lf 9297870667660967264284))) (node (node (node (lf 918828891648401540) (lf 8043591158634331406380) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4094124085) (lf 1126015366369067090) (lf 4094124085) (lf 4094124085)) (node (lf 1974447) (lf 14093533234) (lf 1974447) (lf 1974447)) (lf 3309941)) (node (node (lf 50029859659787) (lf 9372080998813587701818) (lf 50029859659787) (lf 50029859659787)) (node (lf 112713432342661) (lf 9224470989938833129480) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153058410180968632) (lf 1125984577425539098) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 810740302842593320)) (node (node (lf 100067236438178) (lf 88521021014030) (lf 100067236438178) (lf 100067236438178)) (node (lf 121510330785989) (lf 9076842996352382992396) (lf 121510330785989) (lf 121510330785989)) (node (lf 3326211) (lf 107756837699634) (lf 3326211) (lf 3326211)) (lf 7895918111459421437968)) (node (node (lf 32439284441139) (lf 1157540563290570778) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804045) (lf 115454224416782) (lf 14832804045) (lf 14832804045)) (lf 3359031) (lf 7896044218846057807900)))) (node (node (node (node (lf 9463472261) (lf 8043555122140730982430) (lf 9463472261) (lf 9463472261)) (node (lf 65424633258023) (lf 91270270205990) (lf 65424633258023) (lf 65424633258023)) (node (lf 17181671584) (lf 84672461881366) (lf 17181671584) (lf 17181671584)) (lf 3260743)) (node (node (lf 87970662154376) (lf 9298122878036193493036) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564735) (lf 74770146246664) (lf 1564735) (lf 1564735)) (node (lf 1675405039931916340) (lf 15570141288) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3416479)) (node (node (lf 10478164998020239958028) (lf 9372063014101892137072) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259986953) (lf 9395814412) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727732084845) (lf 9224317877447106904090) (lf 68727732084845) (lf 68727732084845)) (lf 954862087988478004)) (node (node (lf 3959791627) (lf 10805755926) (lf 3959791627) (lf 3959791627)) (node (lf 16510541974) (lf 82468069883918) (lf 16510541974) (lf 16510541974)) (node (lf 3211543) (lf 1126035154961088562) (lf 3211543) (lf 3211543)) (lf 7379409281792660979736))) (node (node (node (lf 110512261243017) (lf 9297996769550045495326) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639529) (lf 141300398080068) (lf 8120639529) (lf 8120639529)) (node (lf 1621357445551554600) (lf 10335338522) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3539287)) (node (node (lf 118207768879251) (lf 9372026952319524274228) (lf 118207768879251) (lf 118207768879251)) (node (lf 516153) (lf 134149546344456) (lf 516153) (lf 516153)) (node (lf 9298276040562678857908) (lf 882787994900398102) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 774698305241579536)) (node (node (lf 855771900802187414) (lf 1044923633363648520) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14832738501) (lf 9224065668171392303116) (lf 14832738501) (lf 14832738501)) (node (lf 2089087) (lf 1044942872669356068) (lf 2089087) (lf 2089087)) (lf 981886979388497978)) (node (node (lf 7315234829) (lf 16375881844) (lf 7315234829) (lf 7315234829)) (node (lf 67626341195803) (lf 3355738126) (lf 67626341195803) (lf 67626341195803)) (node (lf 3359007) (lf 127550597431366) (lf 3359007) (lf 3359007)) (lf 6198817663272125448220))) (node (node (node (lf 42334217805837) (lf 8043618178033072422952) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924949019) (lf 10805411910) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727060930667) (lf 16778215460) (lf 68727060930667) (lf 68727060930667)) (lf 3342691)) (node (node (lf 10330573028833030774792) (lf 8855337977568157040698) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105505) (lf 882780298453483528) (lf 2105505) (lf 2105505)) (node (lf 1144050661371822262) (lf 882787997585014806) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 981874339434151964)) (node (node (lf 160532187643941) (lf 747686058225090572) (lf 160532187643941) (lf 160532187643941)) (node (lf 120410953392339) (lf 8560172032700990390284) (lf 120410953392339) (lf 120410953392339)) (node (lf 2105593) (lf 1126034055449444388) (lf 2105593) (lf 2105593)) (lf 1144046255204073539)) (node (node (lf 7583703087) (lf 1098966829831716886) (lf 7583703087) (lf 7583703087)) (node (lf 6241869901) (lf 127550328553486) (lf 6241869901) (lf 6241869901)) (lf 3260715) (lf 6641602571436743295004))) (node (node (node (lf 17043571204107) (lf 6863008545114027376684) (lf 17043571204107) (lf 17043571204107)) (node (lf 4094074925) (lf 1126027460996972648) (lf 4094074925) (lf 4094074925)) (node (lf 13577380161132188991536) (lf 16509747250) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3277175)) (node (node (lf 10404368998033204142090) (lf 9372081006510169096264) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 125908377247941) (lf 76968229978124) (lf 125908377247941) (lf 125908377247941)) (node (lf 69827377979451) (lf 882790193923768346) (lf 69827377979451) (lf 69827377979451)) (lf 810742501865848876)) (node (node (lf 22542605918217) (lf 8657453070) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960574963908) (lf 10066509838) (lf 120960574963908) (lf 120960574963908)) (node (lf 3482023) (lf 1126007667169984562) (lf 3482023) (lf 3482023)) (lf 6862963493724590800912)) (node (node (lf 1482805) (lf 1157560354500165658) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 137447141326862) (lf 14832738461) (lf 14832738461)) (lf 3375425) (lf 9297996768450533867548)))) (node (node (node (node (lf 1122313) (lf 7822230222052832739358) (lf 1122313) (lf 1122313)) (node (lf 135802505322647) (lf 1125991177113255974) (lf 135802505322647) (lf 135802505322647)) (node (lf 1876131) (lf 107762206408726) (lf 1876131) (lf 1876131)) (lf 3457353)) (node (node (lf 10403111059) (lf 9372080991117006307372) (lf 10403111059) (lf 10403111059)) (node (lf 8523341883) (lf 1044909887320080392) (lf 8523341883) (lf 8523341883)) (node (lf 139104664576181) (lf 16509747308) (lf 139104664576181) (lf 139104664576181)) (lf 3539325)) (node (node (lf 990895282853224588) (lf 17247862817) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128106595131529) (lf 134149814779916) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727329366077) (lf 1107970178648211482) (lf 68727329366077) (lf 68727329366077)) (lf 1116991674574110772)) (node (node (lf 7181131823) (lf 2105380) (lf 7181131823) (lf 7181131823)) (node (lf 5973401625) (lf 1098960780235292686) (lf 5973401625) (lf 5973401625)) (node (lf 3424537) (lf 1098986069003124804) (lf 3424537) (lf 3424537)) (lf 6862963498122637312024))) (node (node (node (lf 900812294652502148) (lf 8043735266125826129950) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16711622839) (lf 107762944933956) (lf 16711622839) (lf 16711622839)) (node (lf 128108474212521) (lf 134150754304026) (lf 128108474212521) (lf 128108474212521)) (lf 3375457)) (node (node (lf 100615985488019) (lf 9371783759039157452854) (lf 100615985488019) (lf 100615985488019)) (node (lf 96718788214909369626001440) (lf 693629116653715464) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 66528440148023) (lf 1107967979624366102) (lf 66528440148023) (lf 66528440148023)) (lf 810737553325326360)) (node (node (lf 270367) (lf 1157560353292206088) (lf 270367) (lf 270367)) (node (lf 120960037978252) (lf 76973061996556) (lf 120960037978252) (lf 120960037978252)) (node (lf 14093889002893577273406) (lf 127550328717348) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 1080976068271767619)) (node (node (lf 11812577420) (lf 16778535034) (lf 11812577420) (lf 11812577420)) (node (lf 138003542139091) (lf 127550328438798) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195173) (lf 1108019656671526982) (lf 3195173) (lf 3195173)) (lf 6862900449926877265948))) (node (node (node (lf 95118293082253) (lf 9372026945722454507560) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001528610971) (lf 141303753916486) (lf 138001528610971) (lf 138001528610971)) (node (lf 68727060930637) (lf 115459861659686) (lf 68727060930637) (lf 68727060930637)) (lf 3342701)) (node (node (lf 1269787) (lf 8043744288718243676218) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 74774039019528) (lf 680003) (lf 680003)) (node (lf 2039929) (lf 9002956946363166375958) (lf 2039929) (lf 2039929)) (lf 810737553727979550)) (node (node (lf 1324087980348211239) (lf 945844441829752844) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1089988771796639890) (lf 1044912086343794700) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 3195139) (lf 945847186716409894) (lf 3195139) (lf 3195139)) (lf 5829873768000938803216)) (node (node (lf 7583703057) (lf 747686059164614682) (lf 7583703057) (lf 7583703057)) (node (lf 6241820701) (lf 137447141163022) (lf 6241820701) (lf 6241820701)) (lf 3457327) (lf 8043564128240474112028))) (node (node (node (lf 1215997189231337482) (lf 7527109346167288709164) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 8389107757) (lf 141303753916524) (lf 8389107757) (lf 8389107757)) (node (lf 16577896691) (lf 13154222148) (lf 16577896691) (lf 16577896691)) (lf 3424633)) (node (node (lf 120407060603027) (lf 9298122900026426048596) (lf 120407060603027) (lf 120407060603027)) (node (lf 1026932878649892996) (lf 945832893064790028) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 69827243499579) (lf 1125984577425653786) (lf 69827243499579) (lf 69827243499579)) (lf 918828887084392492)) (node (node (lf 57727112224777) (lf 17247551502) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106587207) (lf 13153894414) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178761) (lf 134148203790386) (lf 3178761) (lf 3178761)) (lf 8043618164838932889616)) (node (node (lf 12617973941) (lf 107762944606244) (lf 12617973941) (lf 12617973941)) (node (lf 8523604059) (lf 1108000964973576206) (lf 8523604059) (lf 8523604059)) (lf 3506497) (lf 8043735265026314502172)))) (node (node (node (node (lf 40134926082057) (lf 9371765731446508404766) (lf 40134926082057) (lf 40134926082057)) (node (lf 1107989974287310998) (lf 115459526115378) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 15638241477) (lf 10067214358) (lf 15638241477) (lf 15638241477)) (lf 3227987)) (node (node (lf 1237015) (lf 9372026949020989390894) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 84671522357256) (lf 8523341871) (lf 8523341871)) (node (lf 139104664461525) (lf 137455463252086) (lf 139104664461525) (lf 139104664461525)) (lf 3441023)) (node (node (lf 52228882915351) (lf 17248092168) (lf 52228882915351) (lf 52228882915351)) (node (lf 127556839309448) (lf 675616913275142156) (lf 127556839309448) (lf 127556839309448)) (node (lf 114852675792886373586534460) (lf 91264163037220) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 981884785264377910)) (node (node (lf 1342130966965370924) (lf 2105394) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8120901705) (lf 882790193923571726) (lf 8120901705) (lf 8120901705)) (node (lf 3244315) (lf 1098986069003436100) (lf 3244315) (lf 3244315)) (lf 9371765728147973521432))) (node (node (node (lf 106507) (lf 9298140884738121613342) (lf 106507) (lf 106507)) (node (lf 16711622825) (lf 1157560357318737988) (lf 16711622825) (lf 16711622825)) (node (lf 136904835670185) (lf 409636) (lf 136904835670185) (lf 136904835670185)) (lf 3490145)) (node (node (lf 963857191877664914) (lf 9371900852629469298742) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548473) (lf 882780298319003656) (lf 1548473) (lf 1548473)) (node (lf 140204444672243) (lf 882787994900512790) (lf 140204444672243) (lf 140204444672243)) (lf 774708756574732316)) (node (node (lf 1319071) (lf 10805673996) (lf 1319071) (lf 1319071)) (node (lf 7583965257) (lf 882782497342373900) (lf 7583965257) (lf 7583965257)) (node (lf 1153061709118619838) (lf 137447141326884) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 981901277938794580)) (node (node (lf 1433647) (lf 1157516373765963798) (lf 1433647) (lf 1433647)) (node (lf 138003542139035) (lf 91262820859918) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326245) (lf 1108000964973789266) (lf 3326245) (lf 3326245)) (lf 7895918118056491204636))) (node (node (node (lf 112711552835717) (lf 7379508371979579588652) (lf 112711552835717) (lf 112711552835717)) (node (lf 1126004373065261210) (lf 115459526328402) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 13429734148749316948012) (lf 135251071254566) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3482023)) (node (node (lf 32437539397643) (lf 9150566947541339553850) (lf 32437539397643) (lf 32437539397643)) (node (lf 1459208065542299714) (lf 1098953083654602760) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 113643749955257345633878072) (lf 84665751076890) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 918823944785068062)) (node (node (lf 100617059377319) (lf 1125988426924900364) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933972369477) (lf 945832894810177548) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260675) (lf 1107976775717666854) (lf 3260675) (lf 3260675)) (lf 6346391609265000529936)) (node (node (lf 11879686289) (lf 141297579343898) (lf 11879686289) (lf 11879686289)) (node (lf 14832853205) (lf 107759387836430) (lf 14832853205) (lf 14832853205)) (lf 3277107) (lf 8043600157037493141532))) (node (node (node (lf 26939175854093) (lf 8855274919476792344620) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685107357) (lf 1157562559697469558) (lf 12685107357) (lf 12685107357)) (node (lf 16577880275) (lf 884806) (lf 16577880275) (lf 16577880275)) (lf 3539321)) (node (node (lf 981886983952629915) (lf 9298140915524447191126) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 179225227747394) (lf 1107962482066046988) (lf 179225227747394) (lf 179225227747394)) (node (lf 139105067032763) (lf 9002893898167406329882) (lf 139105067032763) (lf 139105067032763)) (lf 1080958476085649452)) (node (node (lf 128104447402121) (lf 10805411854) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426781003799) (lf 884750) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293453) (lf 1108000964973576242) (lf 3293453) (lf 3293453)) (lf 9371846788543219826704)) (node (node (lf 16376103093) (lf 115459526115364) (lf 16376103093) (lf 16376103093)) (node (lf 8523603999) (lf 1108013059601661966) (lf 8523603999) (lf 8523603999)) (lf 3195205) (lf 9371927859933582409756))))) (node (node (node (node (node (lf 1335429) (lf 6862963501421172195358) (lf 1335429) (lf 1335429)) (node (lf 34638307680295) (lf 141303753916452) (lf 34638307680295) (lf 34638307680295)) (node (lf 106390194915959185433296928) (lf 1108019656671526926) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162439)) (node (node (lf 82209907429036952849072136) (lf 8043744281021662281772) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12684992669) (lf 9126920200) (lf 12684992669) (lf 12684992669)) (node (lf 66528305913909) (lf 14093746258) (lf 66528305913909) (lf 66528305913909)) (lf 3342715)) (node (node (lf 10478164982626875817996) (lf 9372026973210245202010) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 48933166964805) (lf 91268860657676) (lf 48933166964805) (lf 48933166964805)) (node (lf 1135045111048782010) (lf 1098962979258941466) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 837768497676632116)) (node (node (lf 3959808045) (lf 141303753916430) (lf 3959808045) (lf 3959808045)) (node (lf 16510542034) (lf 82465788182542) (lf 16510542034) (lf 16510542034)) (node (lf 3440913) (lf 134148204101682) (lf 3440913) (lf 3440913)) (lf 7379400274593406222360))) (node (node (node (lf 92919001391241) (lf 8043618172535514284062) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825639449) (lf 137449758998578) (lf 3825639449) (lf 3825639449)) (node (lf 66528037642281) (lf 91269800181786) (lf 66528037642281) (lf 66528037642281)) (lf 3424597)) (node (node (lf 1252047979033116695) (lf 9298113875234985246772) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12819226783) (lf 9127378952) (lf 12819226783) (lf 12819226783)) (node (lf 9298276040563618382004) (lf 9224065673668950442006) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 102265520676922)) (node (node (lf 86441664369572614550798358) (lf 141296371548168) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 59928551661581) (lf 693631313126834188) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445872513900345000124) (lf 137447141163044) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 954865386523361338)) (node (node (lf 7315267629) (lf 17248878696) (lf 7315267629) (lf 7315267629)) (node (lf 67626206978075) (lf 1098962979258581006) (lf 67626206978075) (lf 67626206978075)) (node (lf 3440925) (lf 1098993765584617542) (lf 3440925) (lf 3440925)) (lf 9298059816646293913624))) (node (node (node (lf 24740957921293) (lf 6862963506918730334248) (lf 24740957921293) (lf 24740957921293)) (node (lf 67624193450011) (lf 127554154201158) (lf 67624193450011) (lf 67624193450011)) (node (lf 8255283307) (lf 884772) (lf 8255283307) (lf 8255283307)) (lf 3228003)) (node (node (lf 31337759301641) (lf 9372080996614564446262) (lf 31337759301641) (lf 31337759301641)) (node (lf 2105529) (lf 74771488718856) (lf 2105529) (lf 2105529)) (node (lf 135805995245751) (lf 1098960780235522070) (lf 135805995245751) (lf 135805995245751)) (lf 900809546141335580)) (node (node (lf 29140078370853) (lf 1157509776025010188) (lf 29140078370853) (lf 29140078370853)) (node (lf 1522263958689046594) (lf 1125976880844259340) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 1056881) (lf 135247849947172) (lf 1056881) (lf 1056881)) (lf 1144034163059310682)) (node (node (lf 104465417232550) (lf 1157552657650221078) (lf 104465417232550) (lf 104465417232550)) (node (lf 1126020867820241050) (lf 107756703334414) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162411) (lf 1108019656671527020) (lf 3162411) (lf 3162411)) (lf 9371657643955939688476))) (node (node (node (lf 918828892453732493) (lf 8855247897879028072492) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 4094124077) (lf 141302814310504) (lf 4094124077) (lf 4094124077)) (node (lf 2089135) (lf 15570108466) (lf 2089135) (lf 2089135)) (lf 3342709)) (node (node (lf 50031738740763) (lf 9298239987019668127816) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377215173) (lf 9224479997138087886856) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056315) (lf 747682203894595610) (lf 2056315) (lf 2056315)) (lf 900812295390167080)) (node (node (lf 1384489) (lf 141297579147278) (lf 1384489) (lf 1384489)) (node (lf 134704470319301) (lf 1107962482066817036) (lf 134704470319301) (lf 134704470319301)) (node (lf 3350935) (lf 945863679390810162) (lf 3350935) (lf 3350935)) (lf 8043492064049366286352)) (node (node (lf 168228903354419) (lf 88521021685786) (lf 168228903354419) (lf 168228903354419)) (node (lf 16980353237) (lf 127550328717326) (lf 16980353237) (lf 16980353237)) (lf 3522871) (lf 8043618171436002656284)))) (node (node (node (node (lf 13221568645) (lf 6862972508620426952734) (lf 13221568645) (lf 13221568645)) (node (lf 65424633258007) (lf 945847192018108454) (lf 65424633258007) (lf 65424633258007)) (node (lf 876611) (lf 10066624534) (lf 876611) (lf 876611)) (lf 3293511)) (node (node (lf 96767761850508) (lf 9371909854331165917228) (lf 96767761850508) (lf 96767761850508)) (node (lf 4228341815) (lf 882780298318823432) (lf 4228341815) (lf 4228341815)) (node (lf 1675407238955171892) (lf 134155988795496) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3441021)) (node (node (lf 121506572230797) (lf 9372081028500401651824) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259970569) (lf 115458116829196) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727732084797) (lf 1044919783193903130) (lf 68727732084797) (lf 68727732084797)) (lf 963869287243235380)) (node (node (lf 7181131821) (lf 10805788698) (lf 7181131821) (lf 7181131821)) (node (lf 5973401685) (lf 945838390622994446) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 945863679390826564) (lf 3277079) (lf 3277079)) (lf 7895918115857467949080))) (node (node (node (lf 756688309946753156) (lf 9371783745845017919518) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639513) (lf 945863684692525124) (lf 8120639513) (lf 8120639513)) (node (lf 1621361843598065704) (lf 115459056353306) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3359067)) (node (node (lf 100615985504407) (lf 9372080995515052818484) (lf 100615985504407) (lf 100615985504407)) (node (lf 516145) (lf 137448081276936) (lf 516145) (lf 516145)) (node (lf 2023543) (lf 82468069998614) (lf 2023543) (lf 2023543)) (lf 900809545336029200)) (node (node (lf 104464343359642) (lf 1157552656710696968) (lf 104464343359642) (lf 104464343359642)) (node (lf 13758931085) (lf 76969169682444) (lf 13758931085) (lf 13758931085)) (node (lf 14093889002893577470046) (lf 107759387836452) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 1135009371618508858)) (node (node (lf 59926403915789) (lf 17248977012) (lf 59926403915789) (lf 59926403915789)) (node (lf 67626072694811) (lf 107756703219726) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408159) (lf 1099005860212703302) (lf 3408159) (lf 3408159)) (lf 6346391615862070296604))) (node (node (node (lf 9887652997286160605194) (lf 9298059825442386935848) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8254873627) (lf 17247862854) (lf 8254873627) (lf 8254873627)) (node (lf 62129722712109) (lf 11140481062) (lf 62129722712109) (lf 62129722712109)) (lf 3211625)) (node (node (lf 101165808427158) (lf 9298059835337991585850) (lf 101165808427158) (lf 101165808427158)) (node (lf 9445588753034933305504) (lf 7748515291257270468616) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1117028513516011702) (lf 82470620413974) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 981870486714081308)) (node (node (lf 160532187676709) (lf 88520081686540) (lf 160532187676709) (lf 160532187676709)) (node (lf 120410819158163) (lf 9002893890470824935436) (lf 120410819158163) (lf 120410819158163)) (node (lf 2105585) (lf 882796790993535014) (lf 2105585) (lf 2105585)) (lf 1144052854756982908)) (node (node (lf 3288702993) (lf 1157560354231730198) (lf 3288702993) (lf 3288702993)) (node (lf 8389369947) (lf 7248166926) (lf 8389369947) (lf 8389369947)) (lf 3309867) (lf 6862963500321660567580))) (node (node (node (lf 25840603766799) (lf 7896026213243641315372) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094074909) (lf 1157562558757945448) (lf 4094074909) (lf 4094074909)) (node (lf 13577380161132188794928) (lf 16778215474) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3309943)) (node (node (lf 10404369013426501148682) (lf 9298113888429124780108) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 117111747289221) (lf 76969169502220) (lf 117111747289221) (lf 117111747289221)) (node (lf 68727732002875) (lf 84667093368858) (lf 68727732002875) (lf 68727732002875)) (lf 837764099630121004)) (node (node (lf 57727112241189) (lf 17247387662) (lf 57727112241189) (lf 57727112241189)) (node (lf 134155184283858) (lf 294926) (lf 134155184283858) (lf 134155184283858)) (node (lf 3514795) (lf 115454224416818) (lf 3514795) (lf 3514795)) (lf 7379481334988652527632)) (node (node (lf 64324987412517) (lf 1125988427864424474) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353181) (lf 1044950569250865166) (lf 16980353181) (lf 16980353181)) (lf 3408193) (lf 9371783744745506291740)))) (node (node (node (node (lf 22541666230281) (lf 8043591150937750011934) (lf 22541666230281) (lf 22541666230281)) (node (lf 135801968320663) (lf 107762944606258) (lf 135801968320663) (lf 135801968320663)) (node (lf 1990819) (lf 10066903062) (lf 1990819) (lf 1990819)) (lf 3391821)) (node (node (lf 14161207443) (lf 8043618181331607306286) (lf 14161207443) (lf 14161207443)) (node (lf 4228309023) (lf 74774038560776) (lf 4228309023) (lf 4228309023)) (node (lf 139104933028053) (lf 16778215532) (lf 139104933028053) (lf 139104933028053)) (lf 3359103)) (node (node (lf 1302559) (lf 137449759055994) (lf 1302559) (lf 1302559)) (node (lf 15570903236) (lf 137448349712396) (lf 15570903236) (lf 15570903236)) (node (lf 114852675792889672658419772) (lf 1125984577426128922) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1135006073083625524)) (node (node (lf 7181033483) (lf 11141390374) (lf 7181033483) (lf 7181033483)) (node (lf 5973385289) (lf 1107967979624251406) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 945863681135755332) (lf 3490073) (lf 3490073)) (lf 6862999526919656341528))) (node (node (node (lf 900812294652559497) (lf 8043744273325080887326) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622761) (lf 141300398391364) (lf 12416622761) (lf 12416622761)) (node (lf 136905372803273) (lf 135250265948186) (lf 136905372803273) (lf 136905372803273)) (lf 3408225)) (node (node (lf 118208171532435) (lf 9298059833138968330294) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 9002704737087451774984) (lf 1564861) (lf 1564861)) (node (lf 69826975031351) (lf 747680004871340054) (lf 69826975031351) (lf 69826975031351)) (lf 900809545872900120)) (node (node (lf 270365) (lf 1125988426656464904) (lf 270365) (lf 270365)) (node (lf 5436448841) (lf 1107962482066227212) (lf 5436448841) (lf 5436448841)) (node (lf 14093889002893308837950) (lf 7248330788) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 1135019267223158860)) (node (node (lf 103365905588364) (lf 17249026170) (lf 103365905588364) (lf 103365905588364)) (node (lf 121510733439131) (lf 7248052238) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227941) (lf 1126034055449444422) (lf 3227941) (lf 3227941)) (lf 7379409283991684235292))) (node (node (node (lf 112710479126669) (lf 9372080988917983051816) (lf 112710479126669) (lf 112710479126669)) (node (lf 104466222637210) (lf 137449758998598) (lf 104466222637210) (lf 104466222637210)) (node (lf 68727060930605) (lf 127554489745446) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 17044376608779) (lf 9298122885732774887482) (lf 17044376608779) (lf 17044376608779)) (node (lf 1613893) (lf 1098953083654291464) (lf 1613893) (lf 1613893)) (node (lf 66528440393833) (lf 9076743922658138800150) (lf 66528440393833) (lf 66528440393833)) (lf 837759151492251678)) (node (node (lf 161631296618535) (lf 1157540562351046668) (lf 161631296618535) (lf 161631296618535)) (node (lf 1089990970819895442) (lf 76973062275084) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 3219847) (lf 1044926379994955814) (lf 3219847) (lf 3219847)) (lf 6862891436130552741904)) (node (node (lf 11879702697) (lf 84665751052314) (lf 11879702697) (lf 11879702697)) (node (lf 8389369933) (lf 107756837699598) (lf 8389369933) (lf 8389369933)) (lf 3506479) (lf 6862999529118679597084))) (node (node (node (lf 1215997190170861578) (lf 7822257251347178405932) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8389107741) (lf 137449758998636) (lf 8389107741) (lf 8389107741)) (node (lf 16846332147) (lf 134153572876356) (lf 16846332147) (lf 16846332147)) (lf 3449251)) (node (node (lf 120407194820755) (lf 9298140914424935563348) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276696404100) (lf 1044912086343335948) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13946306041455445884986) (lf 882790194058133530) (lf 13946306041455445884986) (lf 13946306041455445884986)) (lf 954857689941966892)) (node (node (lf 57727649128457) (lf 115459526115342) (lf 57727649128457) (lf 57727649128457)) (node (lf 65426915254343) (lf 573454) (lf 65426915254343) (lf 65426915254343)) (node (lf 3211529) (lf 137447141326898) (lf 3211529) (lf 3211529)) (lf 7822320286348798918672)) (node (node (lf 134153036562613) (lf 141300398063652) (lf 134153036562613) (lf 134153036562613)) (node (lf 6376087583) (lf 1126015363751493646) (lf 6376087583) (lf 6376087583)) (lf 3522881) (lf 8855419025868775440412)))) (node (node (node (node (lf 1188989886728962057) (lf 7379535385880762466334) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655861) (lf 141301337702450) (lf 3825655861) (lf 3825655861)) (node (lf 16443547845) (lf 134150485868566) (lf 16443547845) (lf 16443547845)) (lf 3277139)) (node (node (lf 30238650343447) (lf 9371765743541136310324) (lf 30238650343447) (lf 30238650343447)) (node (lf 8523341855) (lf 9127100424) (lf 8523341855) (lf 8523341855)) (node (lf 139104664461493) (lf 693636809342795798) (lf 139104664461493) (lf 139104664461493)) (lf 3473791)) (node (node (lf 34636696870927) (lf 725164211529007112) (lf 34636696870927) (lf 34636696870927)) (node (lf 1794253) (lf 675616914617319436) (lf 1794253) (lf 1794253)) (node (lf 139105067245789) (lf 107756703334436) (lf 139105067245789) (lf 139105067245789)) (lf 1144014371850010678)) (node (node (lf 1342130966160048138) (lf 13154656324) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 5973286937) (lf 84667093172238) (lf 5973286937) (lf 5973286937)) (node (lf 3277083) (lf 1126007667170312260) (lf 3277083) (lf 3277083)) (lf 7379535382582227583000))) (node (node (node (lf 1812062219) (lf 9371927861033094037534) (lf 1812062219) (lf 1812062219)) (node (lf 1531963) (lf 1126007669787672644) (lf 1531963) (lf 1531963)) (node (lf 1117024664621449416) (lf 13153894436) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3514795)) (node (node (lf 963870386017198226) (lf 9371909859828724056118) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548465) (lf 74771488604168) (lf 1548465) (lf 1548465)) (node (lf 136905775538391) (lf 82468070113302) (lf 136905775538391) (lf 136905775538391)) (lf 774704902311346204)) (node (node (lf 1319069) (lf 9396297740) (lf 1319069) (lf 1319069)) (node (lf 5436416017) (lf 76970511974412) (lf 5436416017) (lf 5436416017)) (node (lf 2105473) (lf 115455969345572) (lf 2105473) (lf 2105473)) (lf 1135023665269669972)) (node (node (lf 3154436111) (lf 141297310908438) (lf 3154436111) (lf 3154436111)) (node (lf 16846119123) (lf 945847186716147726) (lf 16846119123) (lf 16846119123)) (node (lf 3162407) (lf 1126015363751706706) (lf 3162407) (lf 3162407)) (lf 8043492070646436053020))) (node (node (node (lf 112711552966797) (lf 7527082324569524437036) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451571470490) (lf 141301337915474) (lf 137451571470490) (lf 137451571470490)) (node (lf 13429788191944845393964) (lf 137450094542886) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3506545)) (node (node (lf 50029725442059) (lf 9298140900131284402234) (lf 50029725442059) (lf 50029725442059)) (node (lf 1459212463588810818) (lf 1107960283043561480) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 136905775554793) (lf 882790193923653658) (lf 136905775554793) (lf 136905775554793)) (lf 981874339568369694)) (node (node (lf 819750800968704162) (lf 1318926) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 64327135158341) (lf 9002956940865608237068) (lf 64327135158341) (lf 64327135158341)) (node (lf 3285391) (lf 1125991174495584294) (lf 3285391) (lf 3285391)) (lf 6862900443329807499280)) (node (node (lf 16174686381) (lf 882794047985975322) (lf 16174686381) (lf 16174686381)) (node (lf 14832853197) (lf 1098986069003108366) (lf 14832853197) (lf 14832853197)) (lf 3309875) (lf 9371765730346996776988))) (node (node (node (lf 26939175854089) (lf 9150422824656682041388) (lf 26939175854089) (lf 26939175854089)) (node (lf 16980091067) (lf 630578715562180616) (lf 16980091067) (lf 16980091067)) (node (lf 16846315731) (lf 16375513158) (lf 16846315731) (lf 16846315731)) (lf 3187075)) (node (node (lf 981886983818403986) (lf 9371927891819419615318) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1468220762355195970) (lf 1125976880843964428) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 140204578660539) (lf 9224254827052323602458) (lf 140204578660539) (lf 140204578660539)) (lf 1135001675037114412)) (node (node (lf 828759099802173576) (lf 8657928206) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 65427317907527) (lf 16375513102) (lf 65427317907527) (lf 65427317907527)) (node (lf 3211535) (lf 1126015363751493682) (lf 3211535) (lf 3211535)) (lf 9372026932528314974224)) (node (node (lf 134153036562613) (lf 141301337702436) (lf 134153036562613) (lf 134153036562613)) (node (lf 778329) (lf 1126027458379579406) (lf 778329) (lf 778329)) (lf 3227973) (lf 9372026939125384740892))))))
set_option maxRecDepth 524288 in
private def p23049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230c2a688c508da109c425802b0ee600b43ce80251d4a3a7c0798125036221c402385cb9cfe1f7a0d8c2cb058606ea092c54b0a92231c2a788c305960b0c4ac8457036221c2079c5490a9e230c1a0854d118a0e8409c854b118e1c7c29f8409059a0b0c02280890b0a161c2c485690ad615b42d2868b0b2a17cc31d80cb024a1f7c02f811110e2002c04c80f308ae09d42e58a23116a092c28b4125813a152c2a488c70a7e0b3415d83db04ee101c08582b5024a0354096881c88db15242a788c30a96231c204846d08ae115443888bb1d3224c474e8335008a016402f87730fbe04ec0ea83db04ee19642c285690b4a043274cc5490a9a231416682c7045e3a9474649318a92153446288bd0732152c46384830a9e230c23684551176115c438853f05960b0c26e86750ad6161c74c8e8b0ee607544984e998a92153446288bd0732152c46384830a7e137433a856b0b0e153c461846d08aa22ec22b887105960b0c74f89318376196602280590ee604ec74c446d8a921534462854f1186152c463853f12623a7c23686590ad619d47528ea3117a120c1cc84dc9d4715242a688c512623a945338315146e293c181872106b63a8c1c982ff05be3a9e6f986069d4b08b4117884b005a1e72751c93114ce0c542a4854f11863a7c23686590ad619d42a688c50a7e102426e8ea189020dc2236c5490a9e230c29f846c9d3f074c0ea884b00561dca74ec5490a9e230c2a588c705c622ec22a8931062a299a74dc1d51d330d040444e9784e214722e5c5490a9a23142a588c70812120424185ca9d2b09dc1ed84dd0a3a3a4e3398e918d1a1a2a747ce8b0ee6005c746c0d30f393a2e16682cb00b2024a2dec6051c4e053a0a4ca01146616f40a44e898b76180e31986029c2b07fc44f45bd8b7a385417045998ae21662743ce490ce53a1616e8e83882217ec740c67f0c85280e4ac81a9140539fe20482cd058604524adc95b0a920b2c1618a05036206a4438461f85860aec1c2825a8b8b0d2c2aec0030c3e195c2ae45758022003418e45518006007c2a8867f0ae9158e2e2856305fd39f604c800a9cf715242064e798872139273bc54908d139d615d812e9ce703cc0054e71827e0442737c541079613d4736c4070a661a5c31a4e6b827e03d408848c9827e0f8c20648b1916202944644e6988ee1062733c2e306313996730840c9cc711ec10e44738a9e11ca730c3dd07be0be272fc99513260b3a72ec5ef056937462088dd1033d27de4fb82b49cb705140bf4e598ae2190272bc56b0ce9395634686248c7b15bc31e8406896f087c25b82b50a6e27de2f686978d321a5a2c6c6810b191876077861d0b3b19ac2ce49f593ee27d41674e53883a0bda505c43d09c925264a58949059d28260ed82810361178e5048a0b059d07ce08681f30b4e19dc2f14e5188f610624ccc28103ed265e4cb8999059d393e1f5852a9c9b195c2e640d1828203422c0c66b0b01134e29c84d28a6f150429b4e4b8a860f6c15a810d0bde392634685a49c8f151c23882b50cb619742f94e458c3a390e33586828c531a643144e418b82055a322c6450821163e32b858e81ef102416682bb01ee0f1c04b812c9c7f1024005800f1c7b003419a4e3585960b0c00881ba8c1f18cc3074e31808206fc0d14e2f9c0a16fa2acc5590b39159e2b385d09c2b159c3024e0d8ac2173a52ac5670b8918262e283010ac7159c308438582a215342a585490ac611ec2808503070a132c26683a3047e0dcc1008a5503d6384c2ed8a450aaf155c16986090601295650f8a1b147b0b5471a45638a96152416182bb0ac6104c70a459b823203bc03b859b0aff1a042bf49a59c1a056a2b1c2bb0a96152416185631c5d24d630786330b85158e718854f0a9a0efc18f8a5505a6158c4f68987007e15542ab860905fa0c0c49a843f14d524d61818309061a28f449a800f05e9158e169854f0a92083423481bd02b6170c2b1860f06020de44d24a55948a29544f18975007e092416a8e090abf17742af8e3b8aba000a71cc00f001538de16a8e369c63152c2a482c3057638c450f847f1c2938c65128e3107460b5450d8e3786f238d6180834b1c671824340861a9c63152c2a482c3057638be12b85049c5b0b84715c5fb0aa638a62a880028b970dbc45e455b8b96052c2ad85b69c4f159c2de4e2580220cbc17c4e2385aa0d22710c14f0b8f38142e34e1f9be6186270ec2c7058607e26f3c0031bce053a70dc2d5090a120c0f48e110691188631986208c9319242084e1988220d24324c6491c2f195c30f45c18822170434086449c2b095c2814e1385aa0d2c0f58e118c4218cc2ef4dff882237fc0f54e0f8022002a1c2c54d0a920b1c15d84cb099a0e1410c4e0d8b82155c2ed81ea9c1737342ed4e09841a07aa703c649082117662ec8e058cfe16ca701ce011bfe1042700c1ef03d115e633f85789bff19246fec6570bb9156633585589bf706946fccdd3034137de2e485570b82055a6fac559000537ce33f85fa9be309240f54def82b6377e6ef85c09bdb104432585618ac615840014deb829a37a60018de78b6619fc2a84de58086068a6f1c3011bc318246efc5570aab15540014ddd8c8a376e34086089bb310446e881a29baf19ac2e54dd58c8e10426e9c4111ba3172c33586469b9f17246e6c6810b81) (ReplayFast.packedGroup 6 0x2274005809502ee210405a80b7004a240426884b513da284c51283850c3e29f412688e282ef152c2a4854f121e0b0c44e89bd0e96002c04a8409059a04443ff82770bce1ea445a8481013a1534486822f074204e429f82cb058e0aec70d85690b2617bc33980cb09ba136400a8423095e060c10d8855004a05dc4ad4e1b8a9615242a7890f058622744de874b0016025420482cd02221ffc13b83db0bce1ea445a8481012e04e4022853f0b4a1a2c085851901b6139c1e38906916b152c2a4854f121e153448682c7058622d270ac0a3120126f62a4854f0bce152c487854d121a0b2c16382c3001a05fc45e85750882106c45ac1ff116a22b244ec89d0a92153c2f387a9059a0b1c15d81311082027c10c8024913b26f42a7854905960aec4b181c7037e22726eec54f1ced298e09c80cd011229262ca86770b0d179e51c8ddd013a153c2a4854b121e1534486853f0152292405680ab012e025442087ff120200942688393096a088c14b89ed14c6289406d80d91c36238c26c861f0ae319f410985710bcd3776534854f0a921d2c0054a69859a0b1c00680d29493102416682c3147202540884a39859a0b1c0674a338cf628b631f8596926724cc1858a38803710a400d495b852e0ad2493c277021922fe2428e96894f22fc2538a2d061a28ca428c54f0a922144212892690a3153c2a4885111d116262ca86770c7115b62b6858892631a642d646698d0219a2497c9cb14460b1c15d821d14ea083c01248bf894e0c3c45f48c3949e297c1bc8a749177153c2a585491176230c48749278856215200ec857084a0072428c42710a1006e00d892e91e30e2426548c58a9a152c2a48911096a2412461c459112922ee2a78549117522fe1858a48917b153c2a684450a9224343d4885511d210ac00ec01d125d22ee22a845b112122e62a7854d063210fa45ac485135d22162a4854f11e2152c47989ab08ae0164442489f858e0b0c0fa4871862a0bd2425c2e1103b3a240a647df859615242a588f30a9e23c416181bb110a115c50142fb85f61e766ee84108ee715342a58409094a052423c836c83e704dc0f94721859a0b2c01580928e3f3a0c17046438c86104232dc5a50d1a164a32cc56d0cb5185616382c3090207fa2c2c00d037512b62a7854d088200b421f44a7924e248c184892e88db137418986790657197430a4149895a104c25340f3801a002a02ac00f030900962a4854f11861534462854b118e00944388457029229c42428e1d113d00962a481490a9a23142a588c7058e0b0c07985490a9a2314195879d045e05242a788c3004a22e4212839d067a152c463853f081229c426e84550cf222ec2b6861508da0c4c02a82d7066911b62a4832b0f3a009445c801500323a2c3b9432b8a920524195846d0e3e102416682c706e20dbc0678e35012e002a195c1490a92153c461854d118a152c46382c7058621c422b80f314e105262a7854d004a19640a4405985960b0c0d94055808a15242a788c30a9a231401288b9084a0e7419e853f045e137433a856b00b204e42c387df00aa1dcc0ea808880b301142a4854f118615344628025117210941ce854b118e14fc74a832b08aa1dcc02c88ba82931204236835b0a92153c461854d118a009445c8425073a152c46387210812299c22b845510e222ec2c28335008a016402f87730fbe0cac1168229029116162a4854f1186152c463854d118a009445c842514ce115445d832f0a92153c461854d118a009445c84250a96231c5338457036221c2236c5490a9e230c2a688c5004a22e4212854b118e22f4241846d0b0a004471a895b10e2207422b8a668b0b0bdc729841f14d111b62a58549118e153446288bd0906153c46180251172109420482c70586161445d8335008a212c40e8a7108ae21c402c805f0ee61f7c23682291c29212e20485490a96231c2a788c3004a22e42c288bb066a01142a688c5084a0b1c1618a6708ae21c402c805f0ee61f7c236822903ea227a40ec54f0a9a196620d843e8b0b115416c8a3681e7121470a40258a92153c461854b118e009445d84551355009601280150a9e153420480f30b0a0b8c18e844108360dc22c2c5490a9e230c079884b004a00542a588c7059a0b1c2c284571d1e21c22c2c54b0a92231c2a688c5117a120c2a788c301e6212c2138a6714e2106c2c240f381e626aa2e5c095001516162a4854d0a96128c23a847914ea297c527838706f222fa079c025002a15242a788c30a96231c20484571d3221c4745877301e60cd418e804500be108c3ef846d117a1614750832a8b0b009400a85490a9a231416682c707423a32195c54b0a92231c13b83db0a9e230c1a081d502761534462853f059a0caa236c54b0a92231c13b83db0a9e230c1a081d502761534462853f059a120c1cc832b89ba19cc33a85690ad616942c386390216021420380d5024239d440e40f38a92152c4638e990a9a231429f82d705c622f4241839907a603cc21184dd0ce615a4312836281e7009400a82cb058e0612012c5490a9a23142a788c305960b1c2368423084e212c0c285490a9e230c2a688c508da109c425854b118e3a7c016802b0f3a1dcc09c8341004a22ec1eb845501e601140448585024b15a430b832a81e715242a788c30a96231c22a89590092172a012c5490a9e)) (q (ReplayFast.packedGroup 6 0x189c00c842306c623a416b831c80fb15242a7874b00160d6c2a4854f05960b1c010809d01a21ea416680b501261dfc05680b1120e0f043a6820911d2006448c892b00920d243ef861900fa154c49185fb05c1082620482e906d902c62a785490162008404e82bb059a0fdc09888408163152c2a4854f121e02c447184f1041102c605882c305760962104c0ad01aa152c2a4854f121e09dc1ed854d121a14fc16382c3076218bc2b986890a32120424281f9115902c61d18021013a152c2a4854f059a0b1c15d850108f611fc10e838b004a240405180b6815b008404e854f0a96152416682c7057604b442080ad120e036c10487a9013e009405889f11cc61402058c54b0a92153c48782c30576139c2788384815b26442a4854f0576008404e82cd025a2104161811d01b2238c05888fb015a139c12e42098042027451c40b18a92153c010809d059a0b1c05880b7819e1ea2058c5490a9e0aec010809d059a04b4420854b121e1534486853f08120e8411780a112020d341c583c7095e139c0588485113e22b2058c27707b6146474984d8815b152c2a4854f121e09dc1ed8137016a1534486853f09060e6428c868b0d1e1a4c2b4856b0ade18dc31385ab080e0d8c4938325063e1f7a054c34d06d901f62a78549001e0b9403e88e880ff131c20c4021816a153c2a482cb058e0b0c15d81bb1122008403f81ab129101fe01085490a9e02d416182cb037601fa010c5490a9e00842b4868b0a96243c13b83db0a9a243429f88bf0a3a1854456407f835a224203ec5490a9e0b2c16680b501261dfc16380d3123a00643d440238a92153c16582cd016a024c3bf86250b4a152c48783db026e1534486840909060e64493836300920b5c19a87de804315242a78137016a153448682cd0596164c339807d115a00843d483a1045e032c00a80930efe005c42a853f05960b1c16181ff030a120421184dc80430b3416380cf016a15242a6854f121a0b3416580210efe024c10480270052084a010c5490a9a153c486807f1202008c116802110a9008e2a4854f00fa22b403f89010a92153c29f86730a9a24341c982cd058e0b0c06980a9004607fc24084dc81530b1c2a4854d0a9e24341c9874b0a7e0b0c00580ad03f2120426c4021859a0b1c06985490a9a153c48683930c6e152c48783db026e1d2c29f802d004223a419f840707f62104054800a80ff15242a785ef0a96243c13b81370a9a243429f80b1016621040128223052e0ad42a4854f00fa22b42a6890d059a0b1c069807f016e1dfc0138209042711144d340b7816a153c2a481d1039e2154504889080ff153c2a48029005a1dfc0e8885480fb17bc2d785930a9615242a7890f04ee04dc05a854d121a14fc16682cb045202dc3d4821307fe0e4c1ce890111d228e405880b31082009414b82b5011e1dfc03f854f0a920b1c15781d100fa2154095802d108202c4068407f8a92153c2a6890d04260e74474839312020ffc2c980b70f5208a42f785af0a96243c13b8137016a14fc4a180b1016621040128297056a04ac0e8807f10aa00b448c42138a92153c2a6890d0b2602dc3d482290a96243c24286730e9614fc16682c709b2137406980cf004602b40054209804e00a442840ad8a9215342a7890d015a02ac48084b50049008e011802110a102de11481370742032205ac54b0a92153c487854d121a01142f387a902720e8411782130412084c05b85490a9e02d442085e70f5204e43a58409059a0b0c08880d51ce617c400588e30d1203d41498573120e16b41fb81268be3152c2a4854f121e1534486889f115a121413880b70e9614fc739800b11c603d448383cf09e21462109c54b0a92153c487854d121a227c4568485016e02d442085e70f5208bc1d080450e9614fc16382bb013a028404f8901004a087425784c709b219cc2b485a50c3e1ffc2f8800b013222d4109841f0949187e09c83db124d17c620482cd058604422f2c54d0a960d9c23c84a282ef19dc2ca40b785960b1c161800d002222d405b8185083607d43b940b7801a179c2a7854d117a15d420d8440816b179c2a785490e96152c487854d121a0b2c16382c3057602dc0bb821d016a002c006801103ea22b424289af0ee6106c2ba8185117905de2a4854f0e96152c487854d121a0b1c16181770016383c00681f5115a121418c88e9094e22e420d893314a5084e2a6854b081222d41b6814882ef15242a782bb059a02dc0bb8217025a0354257854d121a179c3d4822f074204e4022854b121e14fc07887ff116a0f6c13b848102163a1c26c40b78a92153405b84cd08ea22d205bc025016e084a104c7ff07b6249c32d80c8816f02742a585490a9e243c161874b016e002c16381f5115a09c44d9800d0a9a24342f387a9045e0e8409c853f059a0b2c048877f019226744b0891d0b2a082403f856b09a317c415a4213859a0aec09840b78a9215342a7890d059a0aec10984b5120202dc1c580990259084e2a4854f0bce1ea410980950132273c1c58e1484270b3415d8213025903c620482cd058603c40884213813a05dc0a885490a9a153c48685e70f5208bc1d0854b121e14fc20482cd05860aec45a811109021ffc26c83db04ee19c433985730ad2179434582130a320a3c273838584b6238a0bbc54f0a921d2c2a6890d137a) (q (ReplayFast.packedGroup 6 0xad42fc85f68c1307ac0d185dd9c9a1772042c2d30109174e34c85d28bf7376c2da45f1899a085c47845ef862e003c18d45e7930e0e044b144c78176131c05e40f18a96152407845e5801a172a2e8c54b0a920f1423d85008b83122448142fd9bc20bf22c1c6330b050b9e17383168b670b4c16a8a448b5b0b341658091001a023a2d5c2fd088e1e722b5c54b0a9215aa2d2c6570cd9165e32b86848b2b374c71845939bb617222c5c2d305f916260a784111d0216ca24ec2d30939124e2a58549092611b446c84eb11ad15d633f85b3029503de20480f68927152c2a4849311a912b61d784ac8ae70dec279456b877e1402215c54f0a9a152c2154563840237fa2acc5d109f617ac34344f385a6378a277c4ef09e60072256c649069512862e08158893b18240ad449391fa13b447f44718c9a1042215c90b10a610ac473446d89ea13c400e446b83420b546e9444190ea1f3c024876c887f06fc6e843d9826e08ac06641cf8032073c0238a62879b124c24e8418873304c408043938a8e11c21c2c54b047212642704115827e04521a4c2770a350ce6007841d10e102ce0598233019d0ca609b826901c20422121c13b00920f640864213826e09cc023810c841307bc63141b1800615640754111845e0e842038589019103c623d8502810b158c0ac407d865e018a00ec01d0a96152416382c3135e07fc4ca88af03de2672035c40906e1009631f858a804307541a08084803b0094211801d0902152c2a4854d1222153c29f82cd08120b0c03e806b0222045440081b10f5608bc1d084dd0cea19dc2c380210e421102010c137002a00842a5854905960b0c3c081d5068203c20d8c02500fa00742564111804a01f403580150846152c2a480210a7e011408887ab00521e0409d81d5068202242c5863f0cbe11c2088c04500fa005401284230902152c2a4854d1222008429f8139045e0e8426e86750cee161c0888e9b0f0104462a6807d004a01ac00e854f00561102078c089008e06ec44a407d8a96152429f8481004a108c16682c701a61eac2a6891100fa02741a4407d80d6152c2a482cd058e034c3d58319070a0e242a6854900fa11d4265407d8a96152416382bb036101ae2a68025003a153c21f40258a9615242a689110042164c2a585490a9a244416682c700fa034c3d583a1045e0b0c204806b022a0114088801d09021d3c010853f063a15d416b8385001603c407a80951086242401284af08ea1364251867305c61a34479861706720f34194407d85861024166806b022a044406a84810a9615242a689110e9e14fc163800d001639cc04c80f101ea025447288431212033c0128293026a0fdc3d584af045e0e8426c86710d3216b409380a100f901ae2a5854900d6227c457407d87122412035c54b0a92200400e84810a9a2444010853f059a0b1c0f682290ee60b5c10487ab01a6005403e806b11d901f619e8425073a11b2035c01d0ee60b3416380d3001e152c2a681490a922004171802911e61e04024805900d601f2104c01d0a9a152c0f684a508ea11dc3b98385029209bc2a48911045204dc3a880210a7e0e844d3899d136e109447682e311e60f6410989ab013a11ac22380c90822165c2ca86470c7e19dc33585f50b4e1a0c15a8109048613da00ec54b0a92007402c889483630874104401d8a92152c1cc84a1115e106c0d8801d0ad6107c3a782cd08120b0c1c985731cfa04421c9c54b0a92153448882cb058e061418e885710a20e4a2b9c1b1083600740d280610a9615242a68911004215cc2c9c8ed084a269a2b9c41b0a9615242a68911004200ac1cc88570942109c4578393828e28020d8c41f0a9615241668409058606c41c98115112a23cc03e804d100100762a585490a9a244401082cb058e15d4534800d11da1eac0c2801c87330b0c163854b0a9a0e622b7ca010356299a2b5c41f0a96153420482c705860db41cc42098412231a2b4c475096b106c20c40258a9615242a68911058e0aec1c5821d120a009425a80a5139d154e1ed892705de147203ec07d11090e660fa81488727102419a4385883e1792104c54b0a9223141048904869304e411783a1019228cc26e42ef8d260ba631f85aa85cb11d420c42138042152c2a482cd058e0aec1c5892f019e087422a8025118a24143d582098146273a07bc2ef0669034620f8418816302c43fe87ef01ce1f1a058c0b1105e036c47040b785c60cd205ac0b5049e092451440b593e2092c4ee40b181c2036441f40ad849e068203fca1114d6083451040218a9e152420482cd058602d401081150ffd01f645d8958804704dc03f4021804202742a585490a9e243c13b83db0a9a243416682c7015a0354011801500fa23ec05b8399026e08bc03fc0cd0cb6042203ec023015a153c2a480b1120e0f04010840900fa0db42a785490e9638e203ec3c1078a02742a785490e96102416682c7057603dc067836d06de210403f87a8804702b42a785490162241c1e083c501aa008404e874b08120b1c15d80d10f52008c47d807d01ee22d41b6884100ff107c04f80a1004a240403f821c80fb153c2a480ad01aa008c03e88fa804715242a6854f121a0b2c1638021013a03443d4822f07420b3405a80930efe152c487827707b604dc29f8483004604242b485a70b2619cc2b580cd09ba) (ReplayFast.packedGroup 6 0xaec161825d003604b418f83230826102416582c7071a0d641a9800505da087405a80cf1ce20dc419a841b062e06cc030805d12c6015445889030926179c4ba405d871a0aec09682cb058e0b0c048803502ce01744e588e9138627044dd83090356224202ec2bb0586097402a88b10232240c4f189ed0702124a02ac8251032028c3c5401b812e1054005806b05860aec2b58259012e10542a7854b0a7e102400d8055069a0c8407b8e3f1cce017402d804501fe0dc405a84810836129c46688cf10e61f8422b82750aa5015600d82c3057615ac12c84130a9e15342a582cb058e0d5c1e0831f016a015420d81f7036601fc43b885b10fa21fc43a8881090e1154538407f85860b2c0d98409129639c42d6806680ab15342a582c7058607d40a4842080370b0c15d856b04b2104c2a782cb083a0bc400882eb00aa38d400783570126252c1e080b510e621f43b6801b108d01ae04b841508260d5400582f100d6104c04b841b082a0d642a4854d0996002c18f83c10ad6153c16582c705860aec2f7825d036602d40618181043602fc534894b10da21f44398847085201fa061c2c3059606cc20a800b0bde1024738854f057639dc09785ad0186019c0ae894b108e21f44398429134d01ae04b841300d60d524ccc1b300c10bee25882fa932b092c6ff44b9841e12e2483c54b0a9211c470385671c2e068c48381349323071c234496185960b1c16182bb14f206ac2f1494b940606ac0d6894a92b7003473e405585960b1c02a4959841a12724abc16f02ad252670688fe921f243c0f4493382de052c7178156925f0b546ea492b8c4a0c022e8c2cb0576071a078c2c3057603c42e882568ad711fc2b549278b7a0b722acc5590345248e19182dc923b16ec0a54919807e15822adc55b034111b62368dd892233a442f9468b80721a2a334c0390cd1243e7088e22921b377c0ac4909807a1582483c3a3120b08fc282490394b229041848a6e92030b2c16382c3057628044fa830913f523fe01e819e91fb0c2447948fb9d4e162a479c58b1082181a478c3091d090a9e153812e8ac706f40c3856291db0de418048e9938e271416748e78402058a2b1c56302c92396108815891c7083c0f540ed9c76167c07648e192ae255416748d986be123a46bc20d03cd231e1c380bc918b0d7c62d48bf973a0c2c54448bd978e0c2c54648bb86162aca45cc37905fd22d64fb8534915f0e8c71148ad86e60c023f7c3150fdd227e6f4814a913b1424280827f0a55225611a84e091230b74744814a910b0924704487186120b721bbc30706ee0bfa42bc20f1bfd2146428835690ab38143fe4851800a0be2421c47f06b121066f982dc907f38ac16e482f8c1e0c02400c60f05fd12d623b84b48b07160c2e747ff841e1dfa3fec16d02951fbe0078e528fbf163405347cf9cae1a723e3c1bf02b51eae1d181348f5307bc0a74781883a10623bfc1ef03cd1dce181835b05ed1d460df819e8e9b06ac0a7474b8baa14d2390c30d05fd185611f86148d330c3c55846478c8e1042312ce33068d0cae2b085df03cd0956118821c84a7094c12a43118c4a0cac188425584aa0b3a347c3ef05160452339c6731d221462346c33305f11a2e03d80508d0b06ac33b468383da07a2340c30b05fd19fe1af8c3e83c30784239467782ea052a33ac6210b7519b60b28163037a059c2ad819e8cd711dc28f85068cd301ec6fa857b00a1198e2b0865d8b76173c326465783de194e0f385d98bb2053a327c2490c2d19360a5819f0c97059c0de816081a311dc06844b98c8a19a425c464986be0d1a2eac63d0d410d2e0e085d50695191e31083468c8315546ed82fe8c7f0d1c70f82e08c770b546f6439981320e6225bc299096d073e14a8e6e82730cfc0e74111827204422a9c1370aa507ce13781f28c7304dc72543d987360f621a4c543069118de09b89268c67153473c45eb8a9a282a170c2d105c113762a284dc89b7151426d410b826e042a084c1370211041e09b8106821b04dc08645338a8214ca29ac5410a6914be2a0852e8a63150429842db85a20b6a16fc2d105bd0b7616882dc89b3151426c45178a86145a17fc2d305fd022609d8088819b04e406640c982720322065c139019514662a185188a3b150c28e451b8a86146a237c54708dd000e2f580028bc317ac2f045918bd616422d0c6330b4115f6319857c8bab19742ea462b8cee18aa309c6770c2518c634686308bd31a342f446358cae198a2cfc6570b3d18be33586528af719ac2bd46278d02193a2bbc6810aed10463258410880f190420346258c76101a2fac639080d17ce31b84068acb18d420342b58bea0ad21a5c5f30569000e2b28002868f0b541a3413585aa0d2a093c135024d04a609a8128810f04ec043430185a60c02095c135025501f6008807c804304ec010432987a20ca230fc54b1c9d08de11b89988127050c049408d82860232048c1430121023e0a1808e822704fc0894131827a04c2096c13d0259034e0a080d2819f0504067415f828a057a0b0c14502c114ae2a5852a89cb15342724163828a058a0b2c14502c9138e2a684e289c31534270412f827a04ba29ec5490a7914a62a585288a4f152c29345258a961492059c1410165185e0f585dd0341185628585068bef0ad42038e590bed17b62f682b48bf3)))) (q (q (ReplayFast.packedGroup 6 0x1bc03680810ab20ff42f9484f9c5238140a1813f107e053c1918849834a019a423c55f03d502a620580a89087004449e4833861e0c24492481d8466058a406cacf15b20c2456947f385a215823f0c3af026906e65b78119184906d60da82bf03711eae0ea834107251db611783a101962924043423180de0a6c09541d78462075c0ae81828de308bc26c4675875e388a336c35f068e387c16f466586f60d1a32dc2a9025d182e18588f283b3076404744ff89fe14f2304c5050be3142423b852a8bdf32dc04a8ce68bd7244428c411587da04522f3cd71061635a22e8c30b05b9170621e818485470efc42141318766097a05cc2a3017204c22d9c623068d16b602080028b370dec51e459184b203e22c1c16d02ae21542df456f814e0c042c886108ad7112c4ca45578a72132a0f0c46903c205822a7c4c51129153611e85ea843f0a3c10f8e5c815f02bc06742298452121426c454b889223fa2a4c47309df14a424ac4b50a55121e32d80c8881b125420c42cf877e0c82165c3df07ca0d5a129c06900c60774048401b8036094a15dc01b1cc9098600d88c884bf006c20641fd80360b3a0fdc24b049e30a2089c25f056e0982078c1fd057a07ea00dc1130ad603c41c382cb003611dc2a58549090e293c51188c314e20c0451e860d0746241415d44878892044c16582d501e219146ed848712ea23b44c3448785960b5408980f11baa375c2a7854908d206f42a58041034608fc28283a3090e286c71b8a24890f044c2a585490a9e11a40de82cb05aa03c46ea8dd7034608fc28283c50492241c4f6837913c50b2e089856b0a9e152c2a48a5f143e11241658dd51bae11a40de89790082068c11f82490a0a0f144f242cb822615ac2d942c39c560b7a15dc54d0a9637f470b81e9068e121c2e04113822626dc12582bb09de153c2a48469037a286c4b782d3008237546eb819f035627ca15dc9b70226092c5114113822626dc223854f0a9211a40de82bb1baa375c0ce81a3035601044b442bb85860b2c0d982bb05a627ec0d582590de1044e2a7854908d206f44db8a4f1302112c16981128aa704b441e453f81b61fb2259c0390ac1006e00d854f0a9211a420c81450ba112c644c889b09d6225a253c48f1c4618843324493829e19d4711446d903a0b7a220c32f067110ae1688dec88530ff414f8e6c88130a7c29a43c386be18fa1ccc7f310660364468435981320f0c07d42f18f5e2034070880685db05c40ab42eb9c86375c0d0845b09f10b9e12781a2859b06ac0a542c78416079a116c3030b1508762b381a083ef37a43fe41d3835619b2096c8df01b21fea089c0411bb103de72b85f4816b0d7c16f40599c0e37f40f3401b80b2006a00ec4290295006e07b801b0a9e15242348975008206f4527844905aa37546eb819f035627ea00dc54f0a9211a407b801b082617440fb801d0226230c1bc80b48227104c07b82d50a96152408983010c1a376c70b8645089629e43d585008227112407b82d50187155c322401d8036104c2e881f7070e06f400e80f70186230c1bc8449130e01040cf8dd7125e03da061c5490a9e17440de80f705aa104c2a58889111e044c224845511060c7c280888709d6030c4c541138a9a222c2a4888f0a9e22240de8915130229d402084b3060221bc305815d0b02375c424807500ee066c116842703a60d0414f826b1c8d007600d84130a9e152c2a4811308d2174400e81f708920e1c461888c803b152c089854d1126007407b82d50036104c0de85d103ee0e1c44684b10186261a089c1130a9e15242b7841d083611a4204801b06d603dc209854b0ba204b451b8a7106be07dc1c388c311e907de2a685490be104b60de840900360dac07b82d50826153c2a5854905960b1c16182bb089206ac50289f506be25a447c804108b223bc18f850111ee11b44b04113882a104c2a7854908120b0c09684690ba2252c089832f00220c840348e6b0015044e211831702260c2448081ab146d044e00e854d0a9615244758427109e05742668113116d04b62a7854908d2152c2a6854f1216108c20985d1025a05742158853062e0b9c20f88f91c3a22ac0a38487140905260208074825b152c2a6854f121600742a484cd1182044e25980b514e903de00d85490a9e25e452f844908d206f42d980c3035627fa061c0411ba102d60d58a0680ff0b4c6f6405b9c0a053a00dc01b00b6017416582c3036601fc20482c31ce201a203fc40905960b0c2d68e7100d706cc033401b80fe0e8c02d805d003615ac16182bb00d609746ee81bd016a0b2c16181b7011e1024089812d018627a407b8946825b0b2c16181b71396250c07bc1ad0881030e01f859a80d7016c02e801b0ad60b2c16182bb04ba06dc035896712ea26044c5893b071a093c2f381ad10f101ae2a4854f08d215342a48413099a08042b5805b00ba02d403540938892182203fc05b064101761e0832080b701742048413063e02641ab82ed066a006c20a82cd057604c41cc80fb00b639ca02ec01b0ad6104c2a7854d0a9201742668201016a01fc73b81bd0082024c53c89d313e2112408c8de50147160c03b40938082112c0498609137d024e020844b034617242bf8077023218244ee407f80ba15342a48413099a08046ee806b9302259c0de8449008618244b7405d8ad6) (q (ReplayFast.packedGroup 6 0x50c3ad813d04821fdc22a845707321f4412389370032005c3f8843d0f95091e0a1840b0282091c21e83151c7a00ba123c14305820b240a085850061090609f81430eb6050421c84370f9603de01b8017126d020e28582c50572020c29e84e108ee141a041c13d027e1efc27480550282130c26087dd0182027c29c89d080ab0ae427382fb0a7a03dc26184c100aa093c09e81410182102c16084e70a52050c099813f0592209c3ba88df0fce1e8446a88b30a860f6c13b80a5072a0fec1108297139214344e684df08e6236c0ea83410bed015627382b90a7a12bc20582c10a5204f40998141074e0ebc1d68241056214fc2a1808301b612c402a8825072a032e2fa862b0705020e2a1813d028203040a18133027e1ed43ab87db0fca027c1108297072a0e0c4e4862d0c5214442cc85ed0aca020c0654241827a04fc12340f785f6102c16084e70a5204f409f824101ee091e07380e109e21f1207bc4e7057214f42578143027e19e412380f70962036c3ab83410a1f11843f440f785620e84117840b0582139c294853f0a860eb41d38143026604fc16480f70c7a108c33d847309b2143c2fb85d501b61d5c0ea87e88bab050c09e875f03aa20a2123c40b0582139c294853f05620ae429e84af0baa091a33cc13d027e20ac06d87ea8a7f04f409f853e8bab050c09f84b101b60a6c3ab87d30682118c3f444b1828604f43af834108c220a2158c13d027e05043c280db0f15091e15782ad05620eb41d3813d026604fc16483a101ee18f4211867b0cbe11cc26c850d08de20a406d87e88483139c15c82fb0a7a12bc20582c10a52050c09e81330592050425884730e5a0904413877511be1e8446e88db0a8609dc11783a103aa0d042ea85990bf2046c0644241828604f40998241048e13a406c883b107a1d9c33c88388e5b050c099813f02821f9c3fd87f90eb61e243fb8241048e19e62a1822f074207541a085f90bab19f433084d90a1a11ba258c4e705720bec29e84af0846093c258455381b20f6c41e44e9827a04fc0a0879101b21e2207bc545045e0e8407b84da8963050c0a087750f42237411783a109b619e432c87ab08c2236a17dc40b0582139c2948143027a04fc05885530f1a1dd417d81d50396236c23284b085f704fc3f3840b0582139c29488df07b609dc09e882707fa0a7c0a087a102861dd42a081330592175415a85f90d4619f429b84af0f32236c239842305f6237421b88cb067e0e7c2fb42fb827e1f9c20582c109ce14a446f83db09d204f441383fd02821e840a187750e5a150409983a10c7a137419f850d05f629323ccc1330bf219840a087a102861dd416283410f5617dc21183a109c623722eac13d104e0ff414f81410f42050c3ba8541058a04cc1158221045e089c42688b311ba228c21c88db06821e642718779095e1314469853711aa0e3c2ea4799884610f41c988cb0cbe0e7c31e4439859210e42394553827a04fc27a84ed0aa51e3609e813f09d614fe29f882c8f0f0b0416481b28efb0cbc00882bb064119ae1ef866a837306e4607467f8cfe31223a8c1a9029504ee0208750809f04dc09d803d009d1dee25a853c8ef308e424d84e48eef00fc001436986d2097a3b8c1ab01511dbe02180028ed31f841d7861c8ec306d4379468d80221a323acc47f0596097a3a9ce231c8a13e238fc2d10e3d1ac616a8e188b6300140314559845a0bd20bfc17f063e01ae0a1813f05820b2403545278a4e00e401f89448a4f24e401d896489ff050c0a0800d00610d760a1813f05820b244cc4173828604fc16082c902e50b0e09f813d078a0ace07c82c1057209620bfc03d008224e20b9c0051331041e09e8141012a085c05d40d7926a162a063c303006102a62ec81e880e30c2c036c143027a01b43b081410ea604fc3ac893d001a210c00282c505820b2415c891b1226267c72f82c3018e02a40388777131a0f541cd80bb02fe0acc06b8127131e0ff407c835d0ef9035e0a186b1027a1d840a08753027e1d6409980d7020e213c115817304de13f6064848782ee1342159c5af0b6239240bb810d056603221aec4c909fd05fe15582ad090e0432063c143027a1d8409f875901f61dec06d898e80e30b1449e82c105720b2472f800d123601b4421899f00e205b44cb816702c206f40b98143027a1d840a08753018e001416189130d6204fc3ac813301521ddc1ea825d1bea213c6eb826f028e043417482b50526066a038c143027a1d840a08753013e1dc416082c505920ae472f8769020e05fc0ae876f00e2257a161c143027a1d840a08753017a1de4050898c80db24f4006891b00da005c16082c505920ae472f8843133e041c12ec04112bd041e1688143027e38a441f8e05064621240a5406d908604f409f81410f0e1e3403680d704ba0f54083425d933e0b4416141079086267c0368141027a1e3409f878701b603643cf87a506ba097427e81070f4e1a4c174863684bb050409f8787027a1e3403680d501b21e7c16082b904b90d7616282c108160504240835f03fe268c3cc83bf0912149c3d3406d827e001409e898f01f60f04036410789ce13f43d3808184ee1462036c141027e1e1c421893d08160db43d183d5020e39244d1899f06ba001409e898f01f208fc07d83a30f1a244c006891b02660f144da844b12be) (ReplayFast.packedGroup 6 0x46c14d829701621f4c3ed846306c61fa433c83410eda005c2b087c90b8605740aa8a150a720b8a010c13d027e020c413802111b6021c14f829b0162118c44b4087827e020c3f3813d104e1cac164802111b611cc082812d04ee05043d0808711ba08bc06e81430eea0154099846101620ff429a86a30bf2072c2328896823b0ff420441118ce61372082c2c1081613ba010c14101061e8404388dd074208bc06e813f0fce050c3ba813d104e04cc160840b059207541a08111025a14ac082802104e606cc43d41058e5605043d081430eea04f4413813f053e047c08d829b052e02c43b688971166090400a801703ae2132010c11d068207542fb82b5020a009451680210232032208ec1d5023904460ea83a1045e09dc088811d8246047427e411184ee0f6c1a081d5074208bc2fb811b0221021e06e80830e5605043d0813f0fce050c3ba813d104e015416281330582102c17d808704560884113884d1166228c21c836311b602c41a083fd04d214ac270854d025a12bc46583db073e10a2134c1410f4204fc3f3813d104e04cc240849b0932234c09683d5073617aa06ec0830e5604f44138055027e0b0420582c90a8e150c48b88db025a1254239408781060dac17d808702821e8409f87e702861dd409e882700aa0b1409982c108160b2415a8e5d004a28b41348e9111960b6c426801707b2234c06e852b09ca04b421b83db0692236c1a08457011221ec0ddc04503750b6e041836b05f6021c0a1877500aa10e416d834111b50dae395813d104e04fc14f829701620d8c45942fb827e020c3f3813d104e0b04205826f04ee228c1c2812c85b705043d0813f0fce050c3ba813d104e04cc15a8e5d145a3a4413488cb0a9a037446983d507360bec2fb4269945a0e7c10940dd8902125c09683db0a31021e0a1877503a20754426843911b5020e02a8143027a04cc09f84e90106036413487670dbe021c1ff840508060e6c1ca839f074220d441b88311076037415680b105b60dac2fc81d103aa2014123883886d704f41158227100a205c24d854c85b70b1409e86a30d2a14cc25784e10902125c16d42ad858a0ae4260812189c61dec27040dd827a1b7c09f828f052a206c1b180b0810f04f404180d902861d9c274813f010e201400b81d104560374058846110720d04531813d027e0b041648045008e06ec17840dd89d208ac0a1813d01b21d9c13481330a820a540904087827a020c06c86df02861d9c2748055026604fc160840b01ba021c1568221045e089c40d883b102e10e441c834106c602c41b584af098a20dc1fc85330d4218f42a98385893214aa1b5c13d01b2050c3b38269058a0e1427188950aa620f421184810a321a4432c87aa86c70b1415c84c309c61dec44a4087848a021a171c2c50572086a043c08301b2050c09e8767010e072c0ea881108ca20e216dc5191079021e099808301b2037413484d102ee13a404380cc8487090c41f836284cf115c0d982f0848f0b2421d84728427006406640dd827a151c2a28839087220ea043c13d0106036436f82c108160b2404385470a8620e42a4883c810f020c09e80d90dc213a40a1876701ba000c30280191062005436f826900aa04cc09f840b056a0ba41218399010e20d416d82e3147e0c7421a8419096a11fc1b5408784860f54109810d0cd2257a041c4e9058a050c09e8133027e0b0420582c90f7e1d6c14980830ff614ac0438499092e1f643fa8265044e0e6c48981210f9610e43fb81d509a205dc0668015003217043f84121802e074424380cc810f102c160813f01061fec295813d0f7e0a4c27482c90ff2091c23987f7075a021c13387870fa1021e09f81430eb60d040ea83a1045e151424081330bf217b415a867d0cc224c42e9802509ba1bc421284270fe211bc1e9813f02861d6c09e87bf0242021c18dc01506350f4e224813f0d9e11c409f81430eb6075409e87bf14aa0f4c23387d487a708c403788e503810eb609f80830ff6102c16085f10a51091e09f840b058214a429586cd0969090615c85690ef5020e09e813f0f7e0a4c0a1875b09d2142c13580830ff208bc1d082410a0a091c21183ad039607543ea84630fed0eb61d0822f0a8604fc1628133058217e433e84dd090212140fc87d8848f08bc1d082410a8604fc0a1875b02660b2423987f703aa0d042fc82b5145a391c34a850b00aa091c28b84d714e60e9e23d8506848f04fc16484730fee10943f881430eb60d041d0822f0a8604f43df813308aa0e64123840705f704740644247827e0f4c3fa82e3062d09062a1813f02861d6c09e87bf00aa04cc16482b914ee090429e80b107fa091c21184730fee075445a4247827a04fc3df83fd0a86050c3ad8133048e1fdc0ea83410bf217dc33e851309b9091e09e813f0f7e0ff42a181430eb604cc29a86a30bf2072c23287d48483150c09f81430eb6015409e8133095e090421184db0ce219f434b85f9039607543ea87f708c614c40584241895e015453b8543027e050c3ad8133059211cc53687f703aa109c22b85f90f961f4433e84d90452120411b87d8810709ac2a1850b027a04fc3df829302861d6c2748055058a04cc16480830a0a02c4120847309c613943fb84af09020754298869b0d463a442fc8519044e0f4c3ec849b0fe9090602a8a77027e))) (q (ReplayFast.packedGroup 6 0x1dbc2d941d786be2dfa0eac2d50c8d073e22482ea839b0b4441f41cb8a8212da0e0c3f5039d06ee132821e82bb0b446fa4139873e04e20aac2d1109504ce169800281bb0e8406e408187b60202096c3a10de102be11980ae824b06b42a5412388f6134a090c47b0aad047e11e863282370aa429e411186be22e41bc8624820b01bc17040fd8386059207bc21702c9037e0e6839281bb08bc26d40cd85c21dbc30240b7824a17ca058c13d0282001405e408788ce1412041cdd51bae04ea037c323064101561bc8958804b197c010c2e90651006609f813d003203f44c74019858a050c09e8133027e0b04205814100aa008401280e701c21e0c3aa80190f82151c0ea834100de020c058811b052a14a429a87c50d361a7c34b83cf04d63a4432c85650a320e4c1d08481084613943e1408380de04fc010802501ce050c09e80e10eaa00643e083410a8e1ae409982c10816020c05b87ab0cbe021c31e40b78042009407380e1010601bc09f8143027a1d5400c87c10682151c0748055058a04cc160840b084602dc25785390a5229dc3e283cf04d6115c2f985f505e23a4472b8519090213943e1842704521eb411b87b2816f108c041813f027a05043c186b9058a0b0420582b90a7a138c3e1822f084a1edc05b80cd010f0f3c1e587c5010e1eea066c083027e050c09e87550682151c0a08783026617d40bb80cc816f04fc0a1813d0eaa0d042a386b90d7604cc160840b002a0c742b080d10a561f141e7826b082217cc2268e910a35020e09f813d02821e0c35c839507421ef415687c280df04fc010802501c2039c09e86b90582102c037826b04ca1f143d9852b093e1032037c0250042039c070813d027e0fd405884670f620a440a087830d720fcc3de82ad0f8608bc0a1875500321f041a081d50d7603a402a81331c8e109406f864114ad0066010813d027e00641fa846101610066010802501ce0384041806f027a04fc35c82c908e604143e2826b079e150c21181430eaa05043c18055058a04cc31e85f50d26184c28c8481016e1edc00c831305ae03743e1843909c200dc1d3893681bb120409e813f0816120c1b887ba816f120409e813f0d720b2423981050f8a0b1416080dd0f8612140ff87b2810704f40a0813f0f060e7c1d087b701ba1f0a037c025027a008407380e1027e1ae41648473020a1f14135854302861d540a0878300aa04cc200833f0f6e118423280dd01621ec43e18295039608bc45a4025804201540a1813d026604fc160840b05920ac403787b50ebe1b5c05b80250cf208bc0418401068220a423084650a9202c4407853f053a072c13b88b48107008415880250cf20e8411780b7027a04fc03787b507a2050c3af8133010602c41fa84070b3203dc1098111103e005c123880281ef008415880250cf20e84099813d027e01bc3da83d1016e020c05883f50c7a197c34986a102861d7c02a82c1081620a43d5811b0a6a14bc29482ab09ae146429f4083816e008415880250cf20e8409e813f00de1ed41e8813301ee101c2cc822f02861d7c0418213103e0c6c088c599019903de010813d027e01bc36b80550582102c16483f3104a118441480df0a5229dc133853e81bf14e4160840b070e0e3423f80970a0e021c1ab4083884601bc09e80210562009433c83a1045e04fc3da83d10dae0154082853f04ee0444240848501ee204a012c0b7027a01bc36b8021027e037c012808307e60fd441282ad016102de09e806f0dae04fc160840b0592151c2a08543105202c44168473048214aa012c13d00de1b5c09f87b500420ac4162839b072a0e7c4118825103e0ab405880dd0baa02dc01284e309ca1de426284971026206429f8271044e0a6431c402581ba175409e882901be050c3af8423087a200c00b8089004a197c1c940b7827a050c3af813f0f6a102c0228049016e208206ec2c901b9037e09e81430ebe0b241a0833f1052207c06ec43708e5020e010813d027e01bc3da83d102861d7c1588133059218f42f984070d26392472a8599010620a42398439086e200c40f822b0425020e010813d027e01bc3da80df07a20ac402a82c10816020c240852b0a7e0d2422b80dd05e103de16282c103fd037609e813f0f6a0b0416481bb0c6d020e09e81430ebe04fc3da86d90582102c040882d0a56125c24c88231026089c1378213048501be0a1813f0042036c3ab80dd0fd20d040ea813d00de02c42a0808307ee0ac402a82c502660b0420585350d3e1a8432c83930846046c294853f079e18f41d0867901ee139208dc2c10816182207bc4810d363a443508133027e0f3c28c863d04e20e6c3eb849b0fc5037609e813f00de02c42a080830286008406d87570d860fdc1588055059205042398423020a14d429f85050d3a1a8c53b8e5701ba19e421c843701ee1f2206ec143027e1d5c099822f0742137428a85f9039611943e9406f827e008406d850f010604fc01080db0d860ac402a82c5027a0ae40a0846700de19e41b182ad0fb6030404f89d10a720482037c143027e036c3ab87d300de0d040ea85470d8a03941fb82b102660e8406e863d0aca175c32f893103820e4c1188427013e243206ec13f0d860b0420583cf07961fb43f18087879a14aa041c143027e008406d87570d8a1b0c07282b100aa04f4157829f023e) (q (ReplayFast.packedGroup 6 0x100a130c60b152903d647d85d08173107c05c8bae80af0014190805f0122094c15f80f500ad019610b8162804f103403280268173106c47e8bb480cb0c8c20f8b7505a6106c0328603082223f420d839880cb21c45bd4027881a107c5ba8027081a106c1698b79059e2dec5be8b83061216aa01ace330269009e206841b083e0c845b7805f05a6009c01a405f800a109c0328063050e017a013c14106860c84206841b000a009c130825f00d20eec1dc81a5013602e4055816316f605bc5b8403596de0b4c0028261062e01a427f8035034a097c0b383b90173052c70280b8884f001419080f500c510362068b76884317843434131865e04c4190440d85a601145b782e301662dd41978b7d06420cbc4af800504be09841dc80691706069422385888813010c5ce44078356364a202c1751bd5100e33b844f08590f36185835f07991006185858a87ff1e741eb43f99bd21a121f9c4491bd9007600e845c87af0dec18043d5889232321e9c35f18fd0ac61bd82b084530dec18482ff0452181c191884087a30dec19782b106410f3e2ae8664879b0b7c75382ff86f60bfa1d6c4490ede11c21d3c04302650e7e0ee81b280bf39c402f839e80af39c402b839f87c60c821ccc44917f10e5614081b2872706ac0218de6870b04fc0a1806086ff1054005437782de2dea1b8c6431c0a1d321b1c5fb0b150d567088346816703c405940dd861611b205bc5bd05c102ce05b80dd01650d0602182491bf10a4618581cc84530c841d181351c660bfa0fdc2010c2d0556124877081bb2dbc0fd82d708420d6c168841508260b8c5b980dd06aa0d5c1b983bf0522087c208860f0d0203cc54340dd96e60b8c0fd895f06b60b442098099012e03745c08155043e08a429d846704ab059412a816082ab381c02c8dfd041e0d040f440dd85a2104c0aa8353077e087c02c820101b905561a88267064102ce0aa80b3016d0d3629c85008143228440980a10f2d0d065c48249170902ce059834116dd0d2611980ce86830b8c16b834908260d4c1d98340816702cc5b78413071a025c1b182cb06d60d34190436b87660d5a1b1c2e305ae104c1b8834106ad02ce16b842108460b445b782e3016603721a0c3bf0682097c453898312fa14344c440dd8826058c0b38433029a133470285390173087c32140b385c60b5c05c80b301ba0d2616d837081bb132440a879b11520ff4257854f0992229445480dd053e1f3c29b42e385c62dfa1a0c3e10a490a7671385e106510a5e0f7832882ab2de40aa829d0425055616b842116ee02dc5b782e316e6084c0aa81630402079c2ef86030c4201be170806f1c4505560b3817d02aa11b414b830b152d0cfe2dd85df06530ca40a6405b80b60b843028e270e99016e19183210746388c253861908b6016a194c16711ce079a18ec17d006908f620982170a72058c2668433047a139218dc539044d0bee18582de85b70f741f28320816f02dc5bb41fb83f6075c5f941fb86be2de2062c3a3064102de5b781fb016e03145b8429d88923002062c1d717020d6c14e83730702104c062429d86b6075c5c082db12be104c5bc83010c1a169414e8b6d012e04c41ab42db85a2104c208860f06020dcc1c080c596f20d5404b8b6c803f031400f42b1874628f205bc2d1016e301c60082b117e60b6c178c44908210b6e301882f05be0e041858b951532025c17540b796e20b6c5c080b708922fc4178837307022e4c04b82a3043d0bc6417866f053a2e4c04b82eb152e0c2c16f8ea705fd0bae20a80f2853b104c10884bb0a5a08a410f40b785a2381c208871f0c6a183c301882f06ee0b7c1bf830505c60a74247897f12f60f5c05b42e383de2dca16dc2b117010b1e3ac82ce85630de449542af8316052a156c16f05a20aac156818b032e227a156c4711bda389c0c4814a855705bc4ab8e410b8616fc2b08e050322052a154c1ef058d0a761688e0708e21c7c31a8e27091e116c0a74299826611c214bc45308a2053c46c86350b7108c61b9812283f7104c11881fb17920a5c1158be4852f2ec45f581ef05232fb45f4827184961dc20fdc23105a2104c13881fb0a7208ac1138bf317662f2c1e28ba104df010c12482418abe38020fdc2d103f62f445dc8c09089611c47138567048206ac60042418896092c168814b033a054c2b541fb96de0b5c16884130842087c23884111c4e183c5b981ef029e09bc1ad8241115a0d5404c8b8303f6380a137c2d104dd09c6168841317562f0c5de8bbf04562f14125844b1c0509be2098e0708e2104431a8e270c1e12340a683010b1613540b383730606132c2308444846308c41388539044e0e8c1e28bb104de2f2471186230bc22fac5cf82491c0109c6118821f042609be1af8bea84630b44137853904e2089c1d183c504620d7c5e88ba7008609242b085c50bbe0dcc0f58201024508c629c82270746084c4958e2306e6186c31181231b9a04cc100823084e32eac5e18bbd06be07bc5e0822703560e8c249426f83ae087c10941058bbe0e8c3018104844f104c113832084d72f542238bce84d309341d78e1284cf0cc412f4247878e0062121c37b125509060d58bf0846f010c5d04231832e056a115c53904530efc167822786622272110c44917e1087e22584491809084e358871f00df0e8c03741ff86f6) (ReplayFast.packedGroup 6 0x2cca155c2a900660b4c1f98d3e845b06b422241cd85a6000c10a41c799aa0254685405f99a60254684403380ae0b4c019805f161200f426585610b76173c3a8816702de313c0b0849518d1017e0198057161200f463482d30ac216ec258403380ae0b4c01981ef00a2071c04c82d303de0144137805f1655071e0f782a900ae0b4c02f8b5c80a300f40d48de68067015c1698033013201440e3803d0ac216ec20882ab083e10320e3cb15083e2c2a028c2d3038e00f40018215038e0b4c01e856105e206a400186050c22173c019809900a209240d0844b045a10ec64d41c78066026402b81cd0612071c58141cd9622106c58a40338552015c1698033039a00f42b084110892365c20f8dba80670aa416984d3007a158400185bb09aa085401944d588363222269c2a900ae2c3a268ccc1012a33c2266cc19012a30ba265cc61083a319a25dc4bb169a107c5b144bb883610745a744b796b610745a541cd96be107c5a540519a1e106c689403385a638a46f98df50af60b5c0028db9064e06bc0e685d100a2052c1818033101908b620982cf077e0c8c170835b045a0c02258c2d31c5237cc6fa857b000a0c9c0d781cd0ba201440a5830300662a8a24fcb2501322d0224dc323059d0aa6154829980ae2c2401e82d318d2112414c4499865a227224bc16f0ea112560de8124892700ec00143cf85a60f3a247c2ff1c661992154c48f05520b4c01e8573007a303c2378249188e11240d68df8891f0aa402b8b04890f01041d34469811e00ba22ec35f19250e9e71680030646188c457832085530b4c1548909074d114604a8c26874f1144154844d00ae0b4c23883a71602025458142a980ae0b4c2dd84110552106c155c449055606a40a782af83de324a155c44916250aa616984110892177c2dd82a9055611743a8846902ce09240f5820102c63162155c2d3055605bc157446985a61044224803d0ae610b222ec2d308221146224805716250aa616983d5082105ce0d787a882630c9c43840618076158202bc06102e604c402b418d8552382c2284057804e015c020818c845703bc2d085de80c3009c03082d3008215842e785bb187a31a40d584490276052c0cf864b189d071e169876f038d06e6307858a831b0b4c1f98c8680f30104224807e80c301840134073831a000a030c0790456026404b82f305a601042b085df00c2309412481eb1876082c607406185a601046fa859d0ac2177c2e785550afe0014612824903d608040b281b9037a03ac0cd806100e50bce16981ef008215846f385df1c02063c208422b80f2025c04c82f305a6104c02085ad0ac2177c61a8c1f049211c4471844b0455111622481a080f3015c1798c8905a601e21e3c2d30082158203ccc4303de01046f381ab190d018603c8103034a0182115cc990456326a1ccc2d31d050dc6224844b1a910bce17980268067059c03c803285e70e6420d805705a60f1c04c8097088a0bcc68f8cdf1a5e32b401f8249089237fc238820b0ace0dc468d42f386120bca1b8c1a30ac60682179c2d305e60dc4671444586e235021e3c2d306e234fa1ccc05705a60e6422e83c7081a33b42228d6a88bb106c169845d007e37b421d84491b0110ee20d843a88bb0dc4687443b98620d0464643d1835619721ccc41b05a602641cc8c73078f0b4c21d43999b720dc62248353808237b2179c261038d08b61b98352842b0c240e3c6110b15022e2c0807680eb0b4c48c405f88920dc202bc3d1012a0d0c03a841f083a0cbc190805f074628f402b837306f2022c2398215188e31a464a8c93038e30cc0028c97078e093416d8e0105e608b42ed4215873201d20e3c23d0a72048c2348215038d01d603a83d1187e318404a840d98560b4c63a8341889206ac1a04399865e0c841d1844907310bc616982f087a3103419783d106420e8c1cc8453889230721ccc2d3000a19143588ddb06b60e62116cddb045911460b7845c889b183c1eb44338fbe176a206c075182a31d4158c37b0892030e16980c284c30b4c3bb4075886601d4226826106420e8c20686b080eb10cc01382d306420e8c22682b108a200fc2aa8ddb0b160c2400186231bea160471b805f00f201d419083a31c460d7c0df8057183e326462d8487191d1136158841b004e0b4c229803f0aaa376c2c58309089911b660980951851114e01382d308360ac4214843b861210ec2c5443584920682158c43305620c82219c0270866114c236826105a60c8c21a8484890f05f40324485981e11be04a8c2488db009c219845318920d7c121445d84160562229c43d06460b4c228803f00061814170835f05a600fc00186111bda0c041bc8c931932111c64d8539063e089a228c44f08a20254614805b1865114660e805b1825113e60f8095186910ce21983090836009c21e844d85a610a46468445807e0fca21ec2d307ae10ee2d68610887318441804435807e38b2219c32311e510b66198095183900d61bd803505fd10a660d80951861109e20d8c8c80b70d7c0f7805a881b11246234403889232c21ccc22d05e5098616b867e804f009c5bb40e3861e05d4448401d8822375432186030c5e381400e82dc8173186c709858d01c6029a013c40d083e2dd4206802700ae0c8c05c841b04c20b4c18488710bfa181430186271c4e10445be8a8702ea))))) (q (q (q (ReplayFast.packedGroup 6 0xd61d7803481d316ac57240e781ca051472880b306f60b440668201095209a40f985691811039607380b301ca0b44219804307e6358a072c2d101c9039e05982d1020a106c23a804303fe09242b0835b0bbe1a0c12940e586f6082c07380b901d2039426940e784160dec71d85c501ce1492113c04304270c2c1544105816604140f9c2d1039f0d7c0ff410585a214a462d40ef828a12d2059c2d1042602ca066c17d02c502ce64080b301dd024e1248092816702741a180b309be0e2409040b38a7204141d6835f039e34dc0218249019a0c9c5988227074607cc08c80b2875b041421182d10a2a0d0427f41058a7211ec04e8e51028a0eb41af809d075a041468e820b049207ac2ef86211c460e8c19085010a1209fc30f410583de041411f85090a060e8c28584a6875b0b442cb40cd85a20332082c1ef121e041470040ef81de0eb42b4814505a214a46af43ad9a7a36dc2668db283970514005415d82ba0eb40e5846c855b08343e3415d875a072c242815d075a072c00e8009055a11442ca841908ee113a156c3ad0396057400e8009055a10a4728851f0ac612d422743ad875a113463445578086157c442444d889a155c0ae859d003a00247288c4a8b3b11342ab815d003a00241688e510682325229dce05040214ec0a5455786f2155a2b1c35f03de158c2d9415f8402057a226c355188101be311860506be01ba1aac2d1068231f20e5c1cb06aa0574004824304520d7c63384b518d5072e2ce81cb06aa0dec0ae82d1048608a46f1844d06be177c2d2819911c516960048c91096a32622cec009003a39440ae41cb83960d522c7c20b0c8a37b46ff8dcd0326056a1aacc631882057400e80091cd2057400e856519020d5463f455785a2155a073c58f01ce029a2abc0431bc510ce1bd820f0b3a02e407480e50866238a05cc37b017204d2109c0430b3905762d2815d0aae057410982d106f6378c0208b8289ef376c1eb426d861205bc042421382ba320a0d3cce1012a32ba0aec44b05a216940ae82130822183c0d3826d11da147a136c44b05a2104430780090ad210a4184858a8427057422581cb85a20ffa0d3c5a50426113a0aec5a50896318c125815d003a00241688c7d083211d463f835f0a1a1d4c1d183a906420c8c31f82e10bfe18143178e430bc216b422f84f703d207ac4b8826d034e072a0aec5b918c6057464045b9985a025460b45a58b4a31bc2dc85a518990d1e1bc83468b7b112464b45b98b4a0b441a08c968b2b0d7c2ca85b38c0a188c037449385a2124a2cbccd10a52356a27ccdfd0b2e13e40f4453b82ce057a27cc53b09f102b602180ac8b570b44256c44b0959169602184fb889610aa210c42109f516860cc819713490df60fa823909450d561be835f06aa1ffa2cec37d041e38ec2e2858f1bfa029c07388e28b33002473445578aae308a282c249041a14120aec2d110ad03be12683af00860b440ae8e3b0b8a16746fe80ee8b2b07bc14e40739c4e17840a7807303d11616225824b0b2915960048e50848f0ae420582c104b6091a1cac5e1049607a20eec1dd07290b9e02182e68ac7178446b421386be084a254c03f023212a471d455d889206ac021864e8aaf025461c455383de09c226bc03f0232135c71d451f986e025461044a98b1e029a252c47504a7137c254410f821e094a1b6c4a9094a147c1b6454b87d60cd2101c4710ace080a2a4c47d083114ee285853a8a7f11fc20c453b83da12aa29bcdd702b914d61058dee803b00cc63e8033003a31046318095185a0b441a0401d8066007460b4533982e025c63c43a785a20e9a1d6c2d1075914c611f81ea8a5f0844636452980860924292c20b108d146e5e580991735007600e80268a3306ac0cf41cf85a209ba00ec1cf003a00cc5e441cf803a00cc6b98449039d145e1878922803b007428b803316ed145e0198c7d007e0b442b085cf09df112427745159b5a106c6d8401d803a00cc61645138646121a00ec01d013200cc63c4487878a0c8221fc35f090d007600e803318f9073e0d582d10066073c020843f1aa1007600e85118066318a287c24b03d503be07780a503d5135e2cf80ee8973135c1be84b883e71874711401d83e60072243c2d1090d07ce02d8026836304641248043089215846fa81b10b9e177c2ce843503d607a407781ad03e514160df89a48407092421a85631bc907ce10183a503e513fe69a841b1a7113be0d58434839f06ac0e7401d803a13ba0e7c2d10082198a00ec01d004f00cc620401d8686027404d82d1006613fc1d183c5190600741938b0d004e010412581cf1be913fe1908323003b0b4422481ab003913be277841b006631fa27ec1af0cd113be0198c7a89d30b441a944dd82de227a268c4d10132025c64f43c386f60f0a26cccad012a337a266c449099911462288c10838f071c04b8ca489ab31d420e8c8c89a710cc0f544cd8356132e12484350bba380221ac043086912c61698df8892b303c04b8c428877321c04b8c1c80bf017c04c80971945109e21384cd012e3032213c0d50132133217fc42719250aa61698de105fd0a6616988f080af14e4281403385320aa404c803300ae103601e804316450aae16983f31a490a6614c805700660aa404c82d30ac22c142e78c25049208b462342a980660aa402b82ab007a) (ReplayFast.packedGroup 6 0x41e0a1813d027e0134025875481db050c09e813f10121ebc024875c81430c2c0be409f823203b2036c18100da041a038c1a9099501b603882c10572096400c82c5013e02641a881f91336037409e814100da02844d681ef1325027e4cf815d134501c616082b904b20b14164813104da1144038809f11c205744a8409f803205fc04f81a5026a05745328a430496112c2584135947e28bc125844b08d5027e09a8a3f0496027a09ac15d14ca092c09a8a5c80e301c450b41318262041c0c0c2c1057209640c08183003205fc0a1813f00da086c4a289df13de019c168844b1bf5086e4cf8143027e086c4ae800d00c624dc01b8a568437037400c8143027e112c10d81a500ce09346f281bd0536177c2878201041605944a6429b82fe1fca126c2d1003205fc706421b85a200640bf83c283070b0415c8259003205fc0a1813f142e289c4a789d900ce06941f9418185820ae412c899b133e01b402282c1059206dc4d48135864e06b443a409f81ba00640bf813d028228d451f8447035a185c403809f0f2904c6098801d133d04c616082b904b2006404c84510746004c098813507aa24e209ac13105820ae412c899b00320d3c04c847902fe0e8c06e806d136a112c27c85cd034206b44be84d713cd04c6168899e801b00341ae4107827a04fc16180fa81bb004c4c640c7802626e41c089ea81830b4c05ecddf02ad01c60ae8a1c8027004c4cd4037863201c2009c0370026025c09e8141017608041ac89e1149a15744fc408587820212058c2d30c81021604280b10bbd00de01b8013012e04f416082b9028202ec10080850bbe0eb4058c2d302fe1582042c1eb047e00641df806d936a09344c7403786b2004e00989a2806305b46f5401786be0372009c0171342004c0048095006600be72882468027268400b813d028202ec0188247017a13241008373098e004c169840b005e05fc44e4031827a0504242402f832a15841d185df0a62006200bc013134204f40a083870162030410084ad012a00cc4d1815d1346102c1b7801703d608fc4cf8019063e0be200bc2c10572177c31082b3026a0de44d84013802602542568013012a09b409e81410026025405d8201020e11d44d082d3027e129c5078085125227f407d816d02fe2432009c2470026005c0a0813d005e02ec20f8564805f0b240178473002e004c20f82471342050c09f84df01a20db4181807d0a4e05f2017c017042e091c16482b90a72264200bc013043605140634013848e04c4256802f062e091c09882c5028604f416481410176085c00b8181006e060c1bf8143028200dc03680450025005e09e8141048e04c405d8217005e0c5c1628143027e0b0416482b91ca2001c12b81810062060c14d86b70e461b1c35786e7002e036448f402f848e04c409e81410176085c0a0813d048e04c405e83730176080426f841b08ee268416082b904ae394400c800707460db418c8085005e384c12489d486db001c1628143059205040188e5b088504c64d08033026203bc2b2821b858a04f415c8141070e086c0604131934200cc0028477058a050c09e8141062e00c40c183b1070e138c060836d040207b40f385db0bbe376c30184c502ba296c52e887102620c8c2288954898b28bc45c8a3a895b04f40a088c6894f04f40a08095090b02ec05e820106e604f409f8485027a04fc31185e103d608fc07c4485826a0e8c07d42b387460eb2136c247027a04fc15940c781a2091a042c2c5027a0b040a080bb017a080410b84c506e6283c52180c7145e27f40fa826d06da106c52d402f82860504017803102ce0c0c04240c782860504007802f00620c5406343b1801200cc728418383060ec45154183876228c41868920818f0b140a182c90282059c0c180c7010911b609d8dcf0f8d0d6609e813f05820ae404c83590b2111460a1813f0b6111360df8932886707940ad434d88f60d321f9c53701590f564a78941128a092426b43cf837e055a1e1ce0d0159067e224819e876320cc496830b148d0ebe1d1823f00310eb612b8018874f15c426d4355849e092c66e432d856e07d2119c631076102ae11980aa85371b6c00540cf8dae002a055c0ab019d0a0e14181f482530a6c09442fd85aa158217ac2db04bd08d662888c518a904860908e51024608d420e84e485cf0c3417e42a18226096415080fa84d309e40fa4253865a097a114c32f05e9089e0d5893283ff0fb419a41f396ee00e458641cf85a2024e10580930b42163a0d8c2d30ac1065616a85c482fb0b4c17e4105828a3942074c14505c902b622580ac81cf05144ad40e588960b9a062c23f020102e60df80410a69024e6f68525032a14d201ac09304520b443b7803507aa11c2059c2011be1024e021835505a20e9c1af8bb1036231f201ac0350166039404980ef0172010c168843306f617141d7821315cd02e6072809301de00d416880b308660dec066820104d23272049c0350166024c02182d108660dec00183cf0c220d7c3408ae2806b02cc1688035083602e40e782d1044e2b0c1a08adc8173106c049c0e5016605f40b080cd037a0804049835f07860f3c19180c50171024e0738d450086024a073c2d103fe0d0422e403581ca05140598e5101ce15a41bd82d1006a073c2568d4c806b07cc1bd80e906160b4401a83411b91)) (q (ReplayFast.packedGroup 6 0x3640c180f907be050c08684ed09d61caa086c0210256029206cc0a50012060c07c83df028603fc010813b0da21cbc3a280e101b21d3c27a80eb8352339206cc13b05b61cfc07c83df0e8a00240c1814301fe105c165872f0da2038407583450e86105407884a304721304196853c814b00240c180f907be050c07f8021082e0b2c09d82db082a03c425183c9014a1b4439f872f0e8a09cc070810b01d603642d183a9068a13d449887430e9e13041c5853d0236027414681270dc502960c180f907be050c16d810d014a1c9c39e80e109e20362086c009030603e41ef814301fe1b0c198811c81b300240c180f907be050c07f813f00410296010827501f20f7c20b813b05b6105407884a304720f24086812f03ea0adc09a84f109da1b7c3a3829301b214f408584c10986168c3a0871d12620fec0528126826b105c09d82db082a03c42518239021a04bc0fa82b7004209d40c180f907be050c1e4872b0dae13ac1fb80db0e62042c29e85a3095e130426186290e521c6c1a280a5071e0e0a097c009030603e41ef814301fe105c09d82db082a03c4251823903ea0adc097410d804209d4078848107920432010c0f907be060c0788481027604d437f817f0041050e004814282ff04ec07c841705b6105407884a304720556134866a8043002401086ef028709e415040218df21af4278808100421a4a07cc183027604d416d800707e201a40c680f90de61bfc35e86ef02860124355817f08aa1bec0f1815482ff0ee40bf8d8b049e0eec679417f849609241dd8d16828704d409d80f90dfe060c35e8277031a1bbc16d800700d20fc407884810792050c273810d81021a4c174810c82870eec08ec11d168e0924596411d849e092c59240f9831a04d409d8007030601a416d83f101f21b4439b872f009a04741dd83b90286093c0bf414382722c8a08ec143034a0ef40a040f9831a04d4003818300d2065439280f90302050c08e824b035234920c0c0f9031a06540c18007026a01a40d68725030205fa07cc18d032a1c940c186c9079207b416d813b01e21204003813500d20fc41d180f9077a06dc22b873308c6061a0dbc14101b2196c36e4187830e1c0a0d2c2491689065609d818305b60fc41dc83c901e2120422d81ed05b604ec0c18007026a01a41f883a3031a03e429681a5032a1b0c0268b4503d2112c21041958776093c0a040f984ea105c28180f9022e065422d851d0d260ba40d281b70da61cc40268142836f116c13a84ed0d8601340858b4503d2010c11541a5823a2da402686c2832b1c9439d84ed023a06b40bf411d823a050a095c1ad023b06a46a440f9801203e408e86c90e4a1cec36e84ed01b204fa08ec00901f209d422d81410a3a1a2434b893102561b4c35c86c309da0472095c145009a050c5a28b3b16d21a9c39886d70a520ff414f85850255063613c813b05b6105c20a837d01e1060e20b813b05b6105407884a304720a0a0c0c1ab04962cba0bfc1ab167105563798049011e1aaa0a1cb6904962d120a0c13919c504fe68b81ab19c904f60d58d1282770f841f58320827306a40d58b2a826b03c409c83eb07de04d209cc28105b6105c20a837c826b06d4003806303ba01a2098c00900661062090ce2506b624aa00cc17902f60062083caa303de2ab2076c2010a1d03ae686824b19e103a61dc802e801b003417a40dd801a39ea063c00d04a502ae00682c6810b0034133407d801a0da2038c00d0ef9015e00687588037003400d403b801a0aea017c00d04bd006600681fc80270334055831c801b003409f814300fa2684009835900ae08fc00c83a3078a00bc01d824b14c9015e00983591342097416985610b9e24f402b89a101ba09742b9406b883e03a202bc25d045a297201dc0dd06f609740ca402f84ba037450e837b032a2872009c02f0026278406382d3001a04fc0a1807d0a4e378a009c02f00260e34006813f028601f4293803b00ae268406e8119001a04fc0a1807d05a60e0403580b10952081409e81430eca05043c782c1059204e40db880a80af00bc4d8403b81ba003409f814300fa149c0178973130a0e04279402f805e00ec01989a080770214038803b001a015c04fc00f03950216006802f083e1054009824707120482038c2c108160034017841f0a560ae400c834d04b5015e01d800d005e107416282c9030a0b04205841f0a56104c15c899b04ae01c404280570bc50216006802f083e10744cd841300760b1416481850582102c29582b904ae01c4042805714f502160f7898f02aa26a2038c00d027e050c03e808513f229444f08953089601c2042c8e7010900ee15c82c104ae00640bf802f001a1074162841f09ca104c00982b90432133c1b980dd09e629444fc8a19141a0634523402f805e11f420c89a105820ae412b801902fe0b4c0018611000e003418f8558805f004c16282b9005e086412380130712048a017c1450a9200ba01bc35b091d003601d899f0f0e102c19a8045001a0e144d08037123501b60df8df7027501ae06e8e3b0b3e027a01dc0dd05820b240358045007601b408c81b701d501b60368487131d00ee036848712ca01b4167897701ba00ec1bd897280770c841d1806b00760652035c06b127903ae08380ec813f046407583af013d041e0a1813d027e041c3dc80470ec5) (q (ReplayFast.packedGroup 6 0x318208fcc43191207bc632411585aa0ffa085c2d30821033e20a80ce821307140f082a502c9040613281e5037617a41284013862a003c00981ca81c30ecc01740df807e04641bd876881a7040407d827d022902460f781a90ca5023e18683630ced019e03383091175019e34c8d02805b34cc0f78da680570f1424385390931003620983c1001a0d5a014c3bf06ad009620f847910a1005600a83c9005d00561448285057a005442e802910ce00ac017852307c213944328869084a0092015c02b07c200ba015c42305120a14432802585120a1400a885d0052219c19e802d05161f3413f885b04c60afc01783eb07ce217c4308397005621ac2338859004a037a014c289050a00a4230886a805300a4017402b826e03841fa808e80530a2413f828510b60a5400a885d005221a41ce802d05161f3409b83eb07c2217c432833709ea0fd43a54029857e00ac14482850dda106414482850dda00a4435801510ba0a2c3e6813704fe216c2488067095e12fc017886307d60f9c1f0839110be218443283370381019e15e84e0805b0a1414486ed0a8e15042a2886710d600a4434402b886211ca014c2bd056e00bc29085230a7a139425e843108310056017828b05120a143e6827f10b60af413182bf07d614841f383e110ca038408485a70b5239240bb856d005a00a43e688610f26024400a802b07b22112016c7cd10be216c43280e110c204dc033876b00920cec016879316062c5c49f839b0be60ea402e8b0e805b034c00a802d0112074442240298052034a047c3370be6392408580450092023c3b540d982720362089c0f91a6e06b459840f9835606a45ab40cf8066002a060c2d30f3a22e2052cc3b02e23112034c16f1541018e2f3830d061e3592011c20b041a3082010c16d018100260d48948800f0b6c09d80230042105c20a84ab189203e408f800706620fc2003c0210046002420b84150956047c34680db000e1c9c1dd83b9019d001e003811f01f20f7c05280688013018c011841700120d5c1db83b50226033c39784890e4d047e08f8023036a046c37b411f80c6008c24481b502361bfa07cc3e307da0c82031c13b0046008420b8009000e105403184ab0e1a03e41f683e305f20d5c06d40f98042018c3868417082a12ac011800701f2047c73083b501b5047e031802100121c3420b84150956008c1ab83f101b60ccc0da811b0dd9036606c8b228237311c0d68b0481f3008420b841509561c5c0118c4d004631242868c46819f0d5406740db8cfe310a067cd2704923392031c0230042105c00483dd07d2018c383812701fe141c124824b19c9018e010871700420fa436083e50e16008c00380a50dda01a422d804d1669008e16d802300c600840d586ed036a033c198870a819f10540118063004204ec0d586ed036a1a3438684170956011438b80f90792051419184550e26077c23981b30846098c143827b0d821c1c124824b0216169c17486130d2602042418715023e10dc372870905b20e5c19b831302da036c67440af85de0422031c0f903de008c0108417001210540d5844900c60b2c1f583e5019e12ac64482d501060b8a031c2db004602bc03180f903de008420b8007082a0be42558c7705a20c841dd8341186902be01181ab01f207bc0108417000e10543b080af05b60be42558b15064e31da07cc11b027603e208dc0230042046c0d586ed066206d208dc0230042046c03181b503561bb208dc0210e16008c20b8007082a1c5c22a845b0e261bb40ef81b503660a1c13d812707ba3984255870d18c231ac08d83b30a1a0d7c6bf41278e0e1b0438b841700121c4407f850701c213c467a4063800e0fbc034806305120e7a07cc021082e105416d84ab004631ac0d580f90a1a122407586f7036a046e042810d87720c8207cc021082e10542558c6b00121cfc37f81b50d1a31841af836b18c9008e011841707d2105401083ef095603c401183ed07c6105c1f4800906ae105400382f900420fbc25580f90e19008e0108007082a008c086813b02360b6c386812b03b606d40d9868d057a09ec72d812707be1c2c031802b0e120b6463a412b8042046c16d8009082e105409d84ab0e2e008c37681a902560b2c649870d000e105424187150a9a0bdc07c412b800e01a458941278e221c5c20b80090e0e141c07f80e109e2345a08dc0f10276008420b841505b612aa086c0210d8204ec16d8417082a12ac07840238276008a07ccc7508ba321a078c2af18d103ae63781ef193502be1f0832080470b6c01140a5800e09ec0da839f00c5008e01080eb00461c340f78c68804731a40758021082e105425580a5079207bc38b86a50d821b942a18277090605a40b5816d0e2a03c4382854f112a130c3878719071e09bc09b80210792042401182e90d6a0ad4057829f0da903c60b58169026e09dc2a18207056a0ba4137810881d7008420b84150956324a06dc021082e10542558007028a0be41f883b70469033e20b8415028a12ac62d40a5828a3162010c417082a0b6c09d80f1094608e407c8155021a033c12780f907be060c0528009028603fc01080d9808a036a067c18301f20f7c0108143014a036408d80eb008a002407f86c3019e036e0d68140819f1cac004800701b6196c06740eb801203fc36987470e62038427880ea8237) (ReplayFast.packedGroup 6 0x11ec12d81b3022607dc06a82d3059606dc09d42d397d60acc6d842d184a6044c0548c630cae083464040a99b6a35d40548db0859b35cc1598bc885972f5c1598d92836f0d7c24986230c0a199c3248e2305c202d40db83ab074a0c94193839114960c42115c1ef04550b26224800a858f06a413441b381aa06ca0fcc44903f10b161398d92858709cc56a42c184e62fa215fcd7105722f2215ec15d01b90aee6bc8b4100f62f2a15cc16f01790ade021800a80db35ec564816d00d90ad622481ab010509fe10681ef04fd0ace2248082855f012c63c40e38356038a153c365005d030e1bc80c2834b08242e74185834a0612131c2631a0504be0978266841f083c113405983de0162152c1ef0543082419f429f83de099a14dc2391c4e08dc6fe8296815f07944ed89d7015d0a66107827e852b06ac1334293883e09d20accdcd1bb6056410088ad02450a3e0a6828d9c4e08e2145c1ab051308e4143c56708890a162b38238840f000c30241f9846a38141664001800207e2003c007040d01c6000807083ef00040fb4283800215420fac00103e902f600080bc850300042024135800e04d2004c001001109fe000832a84830004120427d800e38e2030c00100c109ee00084b284f300042ab4277800214d205cc001017109d600382e48407000410140838002020a139c001068109be00084fc84db00041c9426980021372133c0011bcd0146000805084cb0004137426380020fe212fc0010edd0976000877684b7001c3c04259800e179212bc0010b59094e00384b484a3001c2e5424d80021552123c0011c5108f60008df48477000471d4239800211c211bc0011c0d08d60008642846700046ea422f80021042001c001000508b6000866881a3001c068422b80021622114c0071c1d089e0008dfe8447001c20c421b835606fc09c85c70ff900c60008030841300042b041fd8002380a0ecc1ef186902fe0b6812a81770a9c05d401f817e059c00f41d18002092c020824081830de406041b580020d4a0d7c3790d01024e000809282570004250411186160442079c0070ad10166000805881c300042b540dd800e03ca06bc54b0641023623f833506ce037444e407b83521132011c0230a5e04aa026c1ab03522d12024c30d01ae0bb2023c0470496092468b40479b16093c679400b9bda0006000800b0369000611182d305aa002c5a9804d008e1a3c11182d305aa00046d284650091011e1048046809b000400581d88003088c16982d51b4a088c16982d500162d4c0008d33035e06d4375400b84120c8411182d105a60b546c78011001600ea024c2090092013422b845b0e690136104873908b21d22024c2090e0207f437a4047808e1acc354804d0d59000602481d10446038416982d51b4a082469981ab15a60c8403d8e25083a368c33b85b71bae00046b7407b85a60b546d28d3303562b4c5f28b53036a023403d86ac81c30b5416980e106ce31e2070c20905aa0b4c0708487043634046d28da71ade0b5416984cd1a65038610482d505a6089c0708da6844f082407082d505a636946b78dab0aa634ca10dc209059d074610d81d10447082407041d185aa0b4c111841f1b4a369c113802f07c20ee46d5850d03a21ba2113c2090641088e007820900760c8210dc1bd02ce058410482d505a603846aa81bf17c9038607083208433001c29f400180020b54169840f088a10d41258d01078a36aa104c2d3018e0b4463841fd88aa1bf208dc11b16ba06a469f411b835a046a0e8c2d305aa34cc16982d51b4a07f46d5816705aa0b4c0e8824b1add081e0138e0e83a3000420781d080db06ac0364205837e089a0fec04b05a60b5463c41d5800a007417b404b800e02ac00e853e80930b441698c70804b031c01240478096011c02486f480971b2c02586be818307543b980c083f3390432181890ae907d66b08d7b1a12155c6de41e38892112c6df41e1808210220efc041046d07765e381bf1a9d076e0d4803d1c4e159c32641d18356156a005c415003a002a0e5cb43055a0f1c2e141c7813202aa08cc3790871029e08c837b014d01ce1688072838b001c72841c1861602d20ddc48d051e088c1d341b78a86151424540bd808206fc05e4071807a37b2013c071003b009c00e85108367010c01e8b26834b08ec40e4199838e025404c8cd4815308342ae4087800211c4019c199032202a200ec01d083e1074019812f18f631fc63e84cd089216e4616809918f2063464082710056320a00ec01d006631c200ac015010d05360f7814c832b2bd40d48bb2829b05d40a6402b88f600aa004c03d0011063616a84b8810309dc0404139889204e2012c367004900a623f8028830f0044114418388361292006c0990019060622483d082ff13dc30d4177835e1ff209fc13f035206ac57c417188920a62064c3a10191001e003802e825b04bc6ba82091a41032611780c90259046e0d58b328203046c0d481ab162502be1478100810302041ed80ae82d7335c1068cc082ab08cc2d7412f988207bc63f40a5808618ea034c069025e0292064ca33019105160d6868a8287176470041419002042a09fcaed035a2eda09dcb2716b22cfc5ab84cd166104e60208518826f0b4c1734135847a3942097c16d02ea315a095c023182501a65548069153d049e6328c6b06be)))) (q (q (ReplayFast.packedGroup 6 0xc10484f30b760de40ad849702ee2ff45ed842b00de071422482fe82ef056c0bb80d781ae0d320bbc0030c0a2f84170825303ad040e05c8031018b06a401e815b041216ec24b8ba304a60a7c5d340b980f602e41e28103007a082427985bb06f20dec24b80c51992330c086c41d038903160d4809503ca03140bb4103817201ec1e281a9007a13cc1bd8103171232f40ae80c4820706a401e8487064608f42bd8053020608242e783c5012a03fc11f844518d102e60188b9b015f00f410485cf0b8606a427381bf017a1f1c0cd8169015e014203dc0310172043403d81ad16ae044c1598af2835b044c0d681e5007a056c5c6820b04d2195c5f3825317d5079604a827c835b00f40ad81f71521056e01e81a904f606fc2e185cf02b6066c0f28266821b044c16640b9821a06b40fa8bd70172332a0fac231035a04340e7815d078a2e340fa8b1e846300c467b81ad021a00c40e78ca0835b06b46b283c502ba2f2459f81f58352031601e827b037e022c2e78117018a066a0d6c03119dd043601881ad19ee121c1e2809517ae022c08b80d280f72c9c5cf810d00f607bc68182531a0d06b60d68487078a05740698117011607d4579408b8082022a0fac03d16ee022e0df808b047906b60188c2c821b014459340e9835a0a22018c10d068600c40048043049209e412f82090bbe07ac10082c9087208c46a3408581d2021419041df838a03cc16341cb8396048c69881cd1a85072e0918d3104a601bc6a541b38c1e23b2086c009188100c60048bad021a00c40048d23036600bc68f41b3801200fc0ae80a101ba2aea086c0091a4100c6004803100122eb459781bf007e002417e810c82b3002c2248bb6810711240d6808280632ecc59981bf00c20024018410d8b9e049469240a597662ccc0df827b0063173c0928d3e80130294004803105aa05640868b790412173c05e84ef02de36e20acc04b021a08240ac81b3058607120d9c26504f2094c6e0415983ea03cc162410d81aa077a044c089070618ac2c340a5801200c4632808d88fe04c40554069972a03cc5cb4009801201a4017c32f021a00ba034c159001200c404680a5008600c40a8825f04f2093403481cb017a08545ba40a5811a0924021825f04f20bf421c85df06e607ac10082bd02460ae2046c42304ca09e4052844905fe0714046413b827606cc666413b999a04ec5c541598012056401d8043049a37341688b728573366c15c8be082b30b0401882bf18da010c1268dcd02b20ddc168c1bf12ae319a160c009058200c2163c0e906350b0621182bf04be31b40e2801d05822dd426a803f05d606ac0fb8aa4858303cc0378c6a857f097c08c42858892321a0e5c15100d20564648413386160d8c3fe408d84a63262011c60f0c4204ca004c023011a00240e58ae9008608242dd8497179a0b04132829317f5072e0218bdb058e2bc2004c08d0086008c01880090572072c5a181c51626133425d4009837e01ec0d4827b0012173c224819b049236020e5c1cb16c904ce1a3877311710236011808d026610740e2828515de2bf4106855d15f10a16011808d026610740e2804303520a140fa83bf004a0b8c13342858062008c0468133083a071402182fd04be16ec1298623050a05dc13c8265180d05de5468177179d0a163f7835b068e2e02099cbc704f209945f080f317bd02360218031050a04cc15f841d038a06fc01082d305a20ce404687ee85a72d842828b40857f010c0d481bf04f600242e78449033609246344133850a10740e2804302660afa168ca810a0a2a1215fc2bf0a0a0ad45b342bf85922d12099c031037e010c14281a904f600242e784490336092420e81c502663622142c04300460a1459e850516a203cc5a784cd16250a160df81a904f600242e78449033609246b5408d87ca0efc04641b388920a12099c133023106560ca81f71525008e018804303660b4401182bf05b2096a15fc0430576099410485bb0b86173c15f82d285b300740e242d588fe010c098825a85a72fbc24b8af485a306cc0218031004611ec07981c50262096c162820905850b165e5826517e50b0e2e785c3037e081409c82651af5008e0d980430062008c0fa82af84b60a8e00e821883eb2f2c13c8bf48047010c01881f50412096c2e1809700461f1a0fac1b3037e010c0a880d50412173c09c81f484b70a8c1b984f28367010c17e85bb0b9e177c12d82af058605bc0d942c3979a2bdc1248751035207ac0a9819a85832f3413c8bfc855f00c402181330c460bf42e785c3055e1f1c100812306e6192415fc20503890abe12d804305fa173c2e183cf037e05bc09c82af0a0a3602157cd8316ca09240d4819a84b7096c0218253085611245e782651801096e01880430266094c12d81330c460bf42e781bf02720abc132835f068e3622157cd870a0a371a12dc1c500860bf42e785c300de08160df813912ae0bfa0d9c04305fa16ec09f814a827706fc09c40a997ae36441028d92806300c415f82c1057209cc6d640318276094c15780a908f6096c0e2801d01ba06cc16180430062000c0f7806f1ac90b0e1618ac6836f36c40d582d2815304ec12982af0152010c0db82cb058a00ee008832f0642107401d42cb9ae606ac16641b7800601ba0d9cdb115ae06ac02181f68277094c21182af05a2) (q (ReplayFast.packedGroup 6 0x36440a68d94829313bc60e406380c6162a0a1c249022d04ee23c841b044504ce07581e8825306ac22f40f781ee3312093c1d70ced03b609683d301d9041e1258106824700f4133411783560a1c0fa411380860b22083c1ab03ea159c0ce81bd020d043e125844b01f900e60218038814b092c0524107846a14ec11340fd807a03f2081c379035e1c846cc40a5807a029207ec1a9011503ee1198dd7035607e40b38161037a23fc08e819c81db0a742d940e981c2322a071cb03024a30ca033c06705b90366243832f022502ee10b80f700ca03f40c280ba816f0c2c05b40b1837a057a00fc24d016215dc1b98217003e0192065c449017903162e7824b034608ec0de8dfd01da059205ec03d01d102e61ca8238806f061c7128303006d02de0dc822e80230044199810e815f041c0f44081835208b2029c1a9007a076c0c083270caa15f422f808100a502a61048180814b06a40d040a383de014204ec1a9012308242dd86768117087411c40898496112c0fe40878896002a042cdfd046d01de225805680db0b5c0934069803a166202dc1ef067d015e0ed823880ab05bc0008191032e24ca010c021009f05b400081970322160a024c2c91ad501160398086804300840054039834a10d2010c1f703160082018c1ef0285002600482a301560022017c0c7059d00260428009005e0292004c04b00620024017804900722e842438323065e2f645f2860b1526096402d4039805e00240188039090e0cbc639802f006201240228055009e01040df8277017a022c104823d02fa13cc0b485c30b020c1c18283fb055a02240a44055856a3692027c30b02da06e42e183ce80932f2c15a8d7a807301040df823d1bae04e46844031805e00c401c8487009e012402a8bd900ae079402dc093171d015e57a803d03290156017803100720124243804f037e01545ae81390b9237344ab82ad096e07145b04055805e00c401c815b0093121c0278d6705762f2c5a0841d038a06a46bd8d7d089201b423681e5042205aa01cc031001200bc01c8055005e00240188039018a02e201cc049077e11fc01c851b173a0a9c1ab4039815e127c0554031805e00c401c84870646013c02b805b11fa01a457a8b8f17de082c129809117e501a6243804f037e010413b815b1641016e017803900ae121c0278be5090e013c0ad8b5280af121c632804f8132015a01cc031001200bc01c804f00ab0314575404f837e010413b815b163100e601c8049009e146c575803d04b5013e02080af093e096a024cb29015e2e8201cc04b1a0100c601780310072121c04a832300ae23f46328c8516f201040df84870646025402b809d05ae06b41298049035232240f78927029e02dc18383050b6a16ec1b08ddb0afe37342be830100ee0ab402783fb14c2032a024cb6104fe2d7a01cc009005e012401c8097015500e601c8ba080930274004802f09a203640558ba105663422018c2d7005e00c424383c5012a015c08d833507da03fc07d823f022e2f940df80410146066a01cc15b165100c60048c2c805f016c0188039005e121c1978069175e347c0df805502ee34c46568259157a01240ef8d2c80d300c403480a9039e2e1c20181b4815300c4034805b175a10f46554069807200bc02d8031090e0c8c12c80690892182c11c8257151501a65db8ac10082028202dc0311a6e112411c8257176100c601c802f006202a4243832f0646139c0a880e300b601a409d837b0416166c12181770ade0fdc1e581bf02aa04a2034cbc7197a07746b583d70b2604e202dc8fd0206073c0918b931722112402d822f036601a2091c04104ae0b240378cd904a6336a081c10317120ac45e74103808215cc15a8cc481c7121c197825901c6040c0b680bd17ba112400082c882072a3c15a8ad081c7121c191860b11fa038c0818a97152a016c1298a98820706fc020825700aa0b2403782ff038a2b7a071c60b151a0ad456540a9807200bc243832f015231c416581cf171a0ad466740a9807200bc243832f024602a40918259090e0c8c081816d017a2fa40718be682470964243832f02462f5c566821b1b25048e129810302da0b2c05e81b700b62fa2081ca9115aa034e02082c8805f00c46128039005e00c406981e1173a08240df85cf027233ea069c0310072034c0ae810301ba22fc54481b902da04cc05085c30312055a081c15d0082095c050821500de03745598253156d034e6778cf7173e01040df8257049a08240378dcd0b9e0ab409c8205038a3452041c44900e101ee2248ce2807308c403d80310072020c5768b23037e2cbc02a8103166d020e03d803d02b208c403d81bf007a020c02a84f303620dcc2e185cf0f8e049410081231a8d020e0418d24807301ec0188039090e0f14069803d00f608c401c84f306e60de40e581ad1775072e11882090b86000c03d87c70402072a01cc07b00622e6403d8031037e2c8c01c82310362173c0928ce2846301ec5d88d3702260aca069caed165e01040df808b04ee045c069815d09b107d6224823883af389c10a41ad878a035a081c293005501ee03d810300822ba20bbc20b06f61272081c2c9162502e602081bf0412173c09c8b2a80f701ec05c810302ee00f410484f30b760de40ad849705922fe46018253005505de0818487078a02e403d803d0646) (ReplayFast.packedGroup 6 0x2066498041089206ac0458267049603aa037c041041216ec12b848702320c8c197808100de07bc0a781ab00562d9a037c487065e00ac5b5403b8076019c54c806d952e154c54d4067808206c42dd85df00ce07bc700814f049606ac570406795ca2b74023c44b013900ee243832f00762a6409f8a7f03de048a01dc487065e010401d8adb02360a7a01dc041090e0cbc0018119007607bc028826703562a0a01dc02b15c50096012803b1736010400181f519e500ee0128047007600b40338a8d0086091c11e82091c0a375c0368bc705220c8c16780f917a901b605e8bcf027e1a140568bcd01de2f52033ca8d00862f2c17e80030b7618443028067117a2f1c45c82df17a60d6c5e7826d0d0a07b40c18bcc80cf010c5e580030c46107c03680d117aa093c33a80fd06b63894577404780ce011a031c479083e088a023c03b004a00b403a85bb0b9e01bc0488063014203246c580471af6039406f81bd01ed03260d58685015a03cc6c240b5889611246c540a1805a09843088043010e35b46bf81af1b19018e01680250076024403782610c2203bc0314091856e01b6225844901a2362a01dc02502a200ec5e8896b12da010c123823d1c0a375c048403b8076019e012802d00ce01d4025c04b01f2362a033c02d035601d42dd85cf014100ee0218025005a00ec0338bd1179622f40368bc680cf009401d802d016a359c0338ac8816b0984302806f016a35ac0e08d8681770c2c03640b580860bf42e785bb0356028609c864b029500ee021802502a200ec4b6896b17a22f2c17e85bb0b9e02465e78043035609b4222819f029608940f8824503920d2a01dc025007600b413081f51af500ee016806f0226010c17e85cf04c204646c48091009a00ec09b8d808123010c04880ad1b0204346c5406f82262b2a036c2070169019e03382610c09019e03682fa804b019c0128a8900de2e9c0508ba9174a112c08340a181de2e8c0ba81f9174901be0f780ed006608ac0d58ba4804b019c016806f014202ec1df802516ea010c11e8dd709de2a5c24d8290814301bc033802d014202ee021823d0412375c27781211809028607780a105ae010c12f823d0c22375c2778a9717e2040c01a815d180602ec5c940a1808608f46eb84ef01a22f72037c0670086099411e8dd709de3002033c06f014203240208257048e181470280f100ce13ec55c813b1a2e1a14688406781de126c03340f1808203c41df802518550326050806f005a0324020823b041237f408e81ef1c02099c0c7842a823b010455b829106460b3c68c80f98896042a064c041019203e467e81ef04ce06ac67d40f98082091c702802901f207bc0e88241029a0144688803b023903e668c844b049604f404540ed83de0904133818f0015032655b81ef04ce06ac55a40a180de00b407680a104ba02c63088400814301d42e784ef014211e4111841f18e9028603a85cf09de092413285df02423674099802988fe04c4014406f814201bc02080a91a1101be01680b101422a7402082471c0a08ec6fe82570c220824037830b02ba06bc0c0832903b20aa465180bb186d029622580a480df010412b86510c220a9467e806f19f20c340ba88b9019101be03780ef19fd028601680b101f200fc0a180a118e90486225822e81f300b4076c0750b9e13bc55540c9861a10bc14182a9019102c601680b101da010406880f1810e30e2076c0b103b2010415040b181da01d4058822f0896034464540b1883e01d401f8143049202c40358c9506f2048458940ed80ea177c01f8143049203c40f440a385fe085405140bb81e602ea051cd99026e2b42016c0a31a4200b469e806f1761028e051802d1aee112c0da8bc88147028c5bb40c5814a06a471040a3805a028a05ec41f06ce389205cc44b0171028e641844b014631f2055c32f00b9004620e8e2500220dba051c041013b092c145407780ee2bba037c44b00820824062402d805a318a034c1ef052900b60168b76805f01cc037402d813a00b41518d3302ba34a4013802f01a234e2017cb31003a041469d80a3005e34d469b8d33089202f40c68249034d00b60168069013900b604e80ab004e0364020802c81b30574638402d803a041410c802d1b520a6429940ab81f20104097409d813a3102051cb3100262afc05580a319c102ae5988249019634da051c48701b2055a04ec09d015631e2014c2a70051027602084e7013a120405180dd01a203e404f8159047e03fc682844901d9056663e844903f6074a076ccf7164e014c68240a381de11dc240804101a2088c04f8aa70412095c2dd86050146341417f8d930a2e121a051c68518f5027e1398c7c813b027404f80ed03de037414e80a300de2d22051c0a301db03b46ca409f813e02720aac1a9053d02c60d485bb0b9e177c3a8819b03d6059c058409d808202740aa825702b207bc037840704cd05660ac8d9482af0c8c1164155808200ec07c8155053e341c289815682ab09240ad80311b610276020809d0412095c2dd815502b30f4c2d9409d808205640ad809d065e121c1318ab0813b06ac020829f0139056e020814282b3056456a815b065e121c682415b808202740f7828100a22d520acc041049209046d8409d808236bc56b809d16b103fe1e2848703fe03fa0abcb5915ae09bc6d84155959a))) (q (ReplayFast.packedGroup 6 0x309a00ac1b516e5004e22585bc8023307c1288c34801f11f4111400796de001c006c0031875001e0048006800700b40068003175a01041554003801a2dbc0068007005a000c02082ae800700b40068003001e004462180ef002a004c023843f1a95005600a807b09d10056077803f006a01d412e85df0032005405980cc802b005400b401981de04d4201842a802f2b1405d8d4a802b188c30881af06f21924561401181de34ac0088cdf002634c41bc80db1255004e1e281c50636035a008c07505e234ba007c1b5005a00340018041089234bc0e68d40800f0dc40da4003800e000c01d800f005a003420681b106e2042a007c003005200b2001c0070006010400683710015000e020800d188600b4006800301a22c140078c25023200ac625400f8492032c623400d801a004c00a8011001e2f5400b8b9b01ce01da00bc043049e045c5e74013802a0034007802d043e005c04c813108f2004a00bc011002a003406e821f0472076c5744015801e0234016400f801a2dcc007800d002200545bc815d01ba005a00ac011001a003c00a8b7909ce03540ae859501ba2ba45be844900a5005e5c1810f15d10056007800d002a2e6c021842b08922f3a00ac011001a003c00a8ba10442080a00ac15d01ba005c00a805715d5005e00a8449174900561398b7c801f003c5ba800d801a00540168079008206c4025400d808200b4008800f002a003416481b1000616ec2ef8605052e324c09d8c8d10e2048419182cf192d00360208019036216ec2ef82971b3a11e400680168033006407380168033020c58540158032003c008802d003600540da401b808201240ae80dd0362000c12685bb0b9e18442c680a9168a01340388751016a059c0b08163037a08040cd823f01fe33cc0538cc500ca23b46c4401980320104142800a803300440168019008206c4001800b0b9e046421c837b08a60964019816702c201940de8139192900660168011001e01040d885df0b9e005c0ae80dd003e00ca00bcc2b04e631d2007c017001e2f3c00881f503f2159c0b38161037a04940288aee802f003c00b4015889235ea009c29b04062e9a007c031004a0044009800f005a079402880cf027e00bc084816702f605e400c814b1c4e005410f8238802b03441e281c500360b8c00a825480630044028802500622bac5d28449007a03ec0aa80d1174d00c609f824904e6080c018821f01a23002012c011004a014601380dc804b0094016801103ca00bc0b38041006706c4080891c805f003c0b1816103860d242344025805a01040d885bb0b9e177c080814b003f059c0b08163037a08046f880e2802300b40088033151a009400f803b117a00bc5e3401f802200cc012802d151a014445e8bc7003e016c5ea401f803e2f1a028c01100662f2c012802d00a200b4135805d022a2e2202ec095045201c4577405181a200ac5e78bd30892030a00fc01f090d00be47d802e808f095c08c403b8782031c19040338022005e0698c688023004401d801700220094016804700662a4c5ec805117ee016e22580b680a303bc5f88bef0356049a019c033150e087c05b8bdd020e2f8a019c0ef078a121c191805100b611240d580c3011e2f6c5fe85d1069a17fc285862f0065016e5fc88fd17b901465478a9502e22a5a023c01716f2004400b802d01a2087c03580c31816041c60140178022005c01dc02508f200360068222802f00b40088025002e00ec0208257059208e42258ae10162367a01dc04104ae11dc32a848101de0f1424383230446028c22481ab006618540454033889204a200bc02d0022005c068825703c608e200bc04104ae0b24068841f04ea04640438dca802300940168011002e071c01d804703de00cc036802f00e61812023c1c7153230245ef802f08960e6201dc0410076010402381c704ae019c302802e808f071c6d080471b3900ee0d8805a805f0c2c16e832300b9007e19180f4802f0044012802d003e00bc0a880910066005c0448bf6802f005c036403397c6154c5ee402f890e0c8c01981ef007600bc549830b00e6181416e402f83de00ba01dc3c517b201445788bdd007611240618be08067121c19183c515322fcc5ef830b05220b7401e85fd15f6376c45c803b180d007e01682f3003d005e18581ef002e07041af83cd022219b40ba86050c020dd42f086351c0206ec3bf401f808200cc016801104ae06c430885df00d201bc00f8dc30496047c0f4401f861605740d78213183e007c64c406f808206c42ef8ae5049602ba034c0871b4100ce01682f3006500ee18d8104806700942438323002200b402080331b3a0a4456e403380f200b2008c0250022071c0558033043e0b8c01d8069180a031457c40698aa62bfc01e8068807730041388c088067009400881c70066010403481d1192d00ce0e38080802301bc0168025007600cc10f809103de0a3c028809d04e22be40088bf8813b2ffc0088afe8123300460482e304e100ce243832f027e02440f78267029e00cc14640919802020c57d406f805a009401d804100de02440f1809d03de0a3c0348dbf1b7203140088b5c813b00b4012803b00de0204048c041090e0c8c197811b053e36ec5af8449028a15e411a406f808200b4012803b041216ec037808103de07440a68051029e06ac6e2801116d1) (q (ReplayFast.packedGroup 5 0x1cc0c98432800b001413e400d81ba00160028017002200340018d56801b005c0088015003a0064001800d1abe092c00f8d5d001e09d462d400f802a154c009400d8022005c007815d0006354c00a800d003a0714068801a803f0054029800c8037316c0248d5c8033005c008801a802f005c00a800d041600d200bc011000a004c0b78c7a8027004462040058026007c0018017001e006400e800500a9004e16c8012803f005c0018c528027004c00b8003001e003468e817f001a003c00c801d000a19941ad80c705f1004e00b800318a6007c00b8003004200541258013160d008600c800f006e003200fc0170006317a00cc00f02ba000c6288017802e004406c800e802f007c00c801718810066007800d06f600e200bc01706b61fbc0068015041601445534017807e003400c8017002a082c287401f801a0054105830303aa0d6c00c801f03ce01f4096401f860607541ad8019003a061c2ef81f3041100660068243001d005e0048c8280230034019800f802a003c049800c801f000c0078099184e010c0128c52801f0054007800d04160024074400f80063152006c00d001e025404b8c2f001a1254014843a801b0044001800f012a0064006801f0bde005c675401f801a004400c800318b2000c00c8273189d0036008800d0033007c0118015001e0254237800918720064125842900262c0c22080211539008e0ae800f012a007c61540118b72005404f8c40801f30740018011001e015c00e80050046332465f8cc700c6013466040238022015c013802318b62c6c654803d01a2159c0528cba8047003c6108057005a018c60b802b00ae00740028023183100b602b8011004e32cc02d8058802312040258003002200b47028057004e01741068041181d017658d8173195100460078cb9001232d402d8010809732fc0258057004e2c7465f800f19920074002802300c21342007c00f000d004604d80d5007a1784611800504963804008405b80ae00241a18063013200f42b381490332017c2a98ca6801f015c00e8275001e009c6098059807a389c04d80d5085a113c0b98b0080af305400f815d084d01560268c5c806f007401b4013802603f2029c013041d014600980be8003004c000404d80260302025c01302150126009818c808f004c0ce40418026016201fc013010900f6009823880772dc4020800a8073004c0a04035802604aa019c013022900c6009842a805f00f4005402d802608d2015c013045d005600980148053004c0d5803900290096009807e803f010c005c0130015006e0018d588027006c00480128037000c2248c5880330154043401784e6) (ReplayFast.packedGroup 2 0x2c00a80070006004c00380030012000400680048013001c0018009009e2aba002c015000e000c017803d0ace17840058005001e011400881ea800b00145854013849600f400080b901c2159c008c147002100260048003800600ea008c153008d003e01e803114aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23049 : (runProg 6 (evenMask 217) (s23049,get4 s23049 0) p23049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h103 h108 h115 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u119 (R u103 (R u101 Z2006 101) 103) 119)
  have u99 := (R u119 (R u103 (R u101 Z2015 101) 103) 119)
  have u111 := (R u119 (R u103 (R u101 Z2017 101) 103) 119)
  have u71 := (R u119 (R u103 (R u101 Z2019 101) 103) 119)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s23049 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z5192,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1360,(R Z6380 u82 82),Z1360,Z1360⟩,⟨(R u48 Z2458 48),(R (R Z7164 u71 71) u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3637⟩,⟨⟨Z360,Z5462,Z360,Z360⟩,⟨(R u96 Z1556 96),(R Z6720 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2946,(R (R (R Z7263 u10 10) u74 74) u99 99),Z2946,Z2946⟩,Z3868⟩,⟨⟨(R Z670 u69 69),Z5859,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R Z6901 u10 10) u74 74),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨(R Z3152 u117 117),(R Z7454 u99 99),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4363⟩,⟨⟨(R Z1037 u82 82),(R (R Z6152 u71 71) u118 118),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2209,(R (R (R Z7051 u10 10) u71 71) u74 74),Z2209,Z2209⟩,⟨Z3385,(R (R Z7718 u89 89) u118 118),Z3385,Z3385⟩,Z4903⟩⟩,⟨⟨⟨Z181,Z5259,Z181,Z181⟩,⟨(R u32 Z1419 32),(R Z6512 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2574 u82 82) u118 118),(R (R Z7186 u10 10) u74 74),(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,Z3704⟩,⟨⟨Z519,Z5602,Z519,Z519⟩,⟨(R u96 Z1601 96),(R (R Z6751 u10 10) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2992,(R Z7298 u99 99),Z2992,Z2992⟩,Z3885⟩,⟨⟨Z739,Z5990,Z739,Z739⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6925,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z3194,(R (R (R Z7513 u82 82) u89 89) u99 99),Z3194,Z3194⟩,Z4511⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),(R (R (R Z6198 u10 10) u74 74) u99 99),(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2261 48),(R Z7075 u71 71),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3447,Z7767,Z3447,Z3447⟩,Z5007⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5309,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1476,Z6568,Z1476,Z1476⟩,⟨(R Z2676 u115 115),(R (R (R (R Z7206 u10 10) u74 74) u82 82) u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3764⟩,⟨⟨(R Z563 u67 67),Z5703,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1650 96),(R (R Z6801 u82 82) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z3031,(R Z7346 u89 89),Z3031,Z3031⟩,Z4138⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6038,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2050 48),(R Z6985 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7552 u82 82) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4674⟩,⟨⟨(R Z1173 u55 55),Z6256,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z2339 101),(R (R Z7102 u71 71) u118 118),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3500,Z7830,Z3500,Z3500⟩,Z5069⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5436,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),Z6647,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u119 (R u103 Z2821 103) 119),(R (R (R Z7238 u10 10) u74 74) u89 89),(R u119 (R u103 Z2821 103) 119),(R u119 (R u103 Z2821 103) 119)⟩,Z3832⟩,⟨⟨Z628,Z5746,Z628,Z628⟩,⟨(R (R Z1737 u2 2) u50 50),(R Z6877 u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R Z3101 u108 108),(R (R Z7402 u82 82) u99 99),(R Z3101 u108 108),(R Z3101 u108 108)⟩,Z4235⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R (R (R Z6104 u10 10) u71 71) u74 74),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z2153,Z7020,Z2153,Z2153⟩,⟨Z3325,(R Z7613 u118 118),Z3325,Z3325⟩,Z4774⟩,⟨⟨(R u96 Z1245 96),(R Z6314 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2377 112),(R Z7135 u71 71),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3561,Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5213,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1373,(R Z6398 u82 82),Z1373,Z1373⟩,⟨(R u112 Z2479 112),(R Z7171 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3644⟩,⟨⟨Z379,Z5495,Z379,Z379⟩,⟨(R u96 Z1560 96),(R Z6733 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2965,(R (R Z7275 u10 10) u74 74),Z2965,Z2965⟩,Z3873⟩,⟨⟨(R Z694 u10 10),Z5868,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1821,(R (R (R Z6906 u10 10) u74 74) u89 89),Z1821,Z1821⟩,⟨(R Z3157 u117 117),(R Z7469 u118 118),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4430⟩,⟨⟨(R u21 Z1045 21),(R Z6166 u71 71),(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R Z7057 u71 71) u89 89),(R (R (R Z2237 u99 99) u108 108) u111 111),(R (R (R Z2237 u99 99) u108 108) u111 111)⟩,⟨Z3395,(R (R Z7725 u89 89) u118 118),Z3395,Z3395⟩,Z4916⟩⟩,⟨⟨⟨Z185,Z5264,Z185,Z185⟩,⟨(R u32 Z1426 32),(R Z6532 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2647,(R (R (R Z7191 u10 10) u74 74) u89 89),Z2647,Z2647⟩,Z3716⟩,⟨⟨Z539,Z5637,Z539,Z539⟩,⟨(R u96 Z1608 96),(R (R Z6758 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2996,(R Z7307 u82 82),Z2996,Z2996⟩,Z3979⟩,⟨⟨Z748,Z6002,Z748,Z748⟩,⟨(R Z1946 u37 37),Z6939,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z3208 u118 118),(R (R Z7522 u82 82) u99 99),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z4530⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z6214 u10 10) u74 74) u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2307,(R Z7081 u71 71),Z2307,Z2307⟩,⟨Z3455,(R Z7780 u99 99),Z3455,Z3455⟩,Z5053⟩⟩,⟨⟨⟨Z262,Z5321,Z262,Z262⟩,⟨(R u21 Z1483 21),(R Z6580 u99 99),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R (R (R Z7212 u10 10) u74 74) u82 82),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,Z3771⟩,⟨⟨(R Z588 u10 10),Z5711,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1655 96),(R Z6832 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z3044,(R Z7351 u89 89),Z3044,Z3044⟩,Z4154⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z6046 u82 82),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6992 u99 99),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7560 u82 82) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4715⟩,⟨⟨(R u32 Z1206 32),(R Z6274 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2348,(R (R (R Z7119 u71 71) u89 89) u99 99),Z2348,Z2348⟩,⟨Z3519,(R Z7847 u118 118),Z3519,Z3519⟩,Z5077⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5440,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1522 32),Z6664,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R (R (R (R Z7243 u10 10) u74 74) u89 89) u118 118),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩,Z3852⟩,⟨⟨Z638,Z5785,Z638,Z638⟩,⟨Z1753,(R (R (R Z6884 u10 10) u71 71) u74 74),Z1753,Z1753⟩,⟨Z3107,Z7413,Z3107,Z3107⟩,Z4307⟩,⟨⟨Z990,(R (R Z6116 u71 71) u82 82),Z990,Z990⟩,⟨Z2179,(R Z7030 u118 118),Z2179,Z2179⟩,⟨Z3331,(R Z7691 u89 89),Z3331,Z3331⟩,Z4789⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6332 u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2387 112),(R (R (R Z7140 u71 71) u99 99) u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3591,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5230,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1380,Z6428,Z1380,Z1380⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7175 u10 10) u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3651⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z5505,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u32 Z1574 32),(R (R Z6739 u71 71) u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2973,(R (R Z7281 u10 10) u74 74),Z2973,Z2973⟩,Z3877⟩,⟨⟨(R Z720 u74 74),Z5872,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1843,(R (R Z6911 u10 10) u74 74),Z1843,Z1843⟩,⟨Z3167,Z7478,Z3167,Z3167⟩,Z4450⟩,⟨⟨(R u21 Z1052 21),(R (R Z6176 u10 10) u74 74),(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R u48 Z2247 48),(R Z7062 u71 71),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3430,(R Z7735 u99 99),Z3430,Z3430⟩,Z4932⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5272,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1444 96),Z6546,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2665,(R (R Z7196 u10 10) u74 74),Z2665,Z2665⟩,Z3735⟩,⟨⟨Z545,Z5653,Z545,Z545⟩,⟨(R u32 Z1631 32),(R Z6784 u99 99),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z3005,(R (R Z7315 u82 82) u118 118),Z3005,Z3005⟩,Z4011⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R Z6012 u118 118),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,⟨(R u101 Z1959 101),(R (R Z6950 u82 82) u99 99),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R Z3233 u55 55),(R Z7529 u82 82),(R Z3233 u55 55),(R Z3233 u55 55)⟩,Z4550⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6226 u10 10) u74 74),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z2319 u37 37),(R (R (R Z7086 u71 71) u82 82) u99 99),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3463,(R (R Z7788 u99 99) u118 118),Z3463,Z3463⟩,Z5059⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5381,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1489,(R Z6590 u99 99),Z1489,Z1489⟩,⟨Z2742,(R (R Z7217 u10 10) u74 74),Z2742,Z2742⟩,Z3800⟩,⟨⟨(R Z616 u108 108),Z5720,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6843 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3050 u115 115),(R Z7367 u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4182⟩,⟨⟨Z936,Z6062,Z936,Z936⟩,⟨Z2122,Z6999,Z2122,Z2122⟩,⟨Z3317,(R (R Z7579 u89 89) u99 99),Z3317,Z3317⟩,Z4731⟩,⟨⟨(R u32 Z1218 32),Z6290,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2352 48),(R (R Z7125 u71 71) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3525,Z5097⟩⟩,⟨⟨⟨Z314,Z5453,Z314,Z314⟩,⟨(R u32 Z1532 32),(R Z6680 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2865 u55 55),(R (R (R Z7248 u10 10) u74 74) u99 99),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3858⟩,⟨⟨Z645,Z5813,Z645,Z645⟩,⟨Z1758,(R Z6891 u71 71),Z1758,Z1758⟩,⟨Z3115,(R Z7437 u89 89),Z3115,Z3115⟩,Z4327⟩,⟨⟨Z999,(R (R Z6133 u71 71) u99 99),Z999,Z999⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z7040 u10 10) u71 71) u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3339,(R (R Z7699 u89 89) u99 99),Z3339,Z3339⟩,Z4839⟩,⟨⟨Z1325,Z6348,Z1325,Z1325⟩,⟨Z2399,(R (R Z7153 u71 71) u118 118),Z2399,Z2399⟩,Z3616,Z5152⟩⟩⟩,⟨⟨⟨⟨Z159,Z5247,Z159,Z159⟩,⟨(R Z1407 u89 89),(R (R Z6498 u89 89) u99 99),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R Z7181 u10 10) u74 74),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,Z3697⟩,⟨⟨(R u65 Z450 65),Z5540,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1579 32),(R Z6745 u71 71),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2985,(R (R Z7290 u10 10) u74 74),Z2985,Z2985⟩,Z3881⟩,⟨⟨Z735,Z5956,Z735,Z735⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),Z6917,(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z3181,Z7487,Z3181,Z3181⟩,Z4466⟩,⟨⟨(R u21 Z1062 21),(R (R Z6184 u10 10) u74 74),(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2254 48),(R (R Z7068 u71 71) u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3439,(R Z7754 u118 118),Z3439,Z3439⟩,Z4981⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5303,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1452 96),Z6560,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2672,(R (R Z7201 u10 10) u74 74),Z2672,Z2672⟩,Z3760⟩,⟨⟨Z557,Z5671,Z557,Z557⟩,⟨(R u96 Z1646 96),Z6792,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7330,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4122⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6030 u71 71),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2044 48),(R Z6958 u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z3248 119),(R (R Z7536 u82 82) u99 99),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z4615⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6234,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2329 101),(R (R Z7092 u71 71) u82 82),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3493,(R Z7818 u118 118),Z3493,Z3493⟩,Z5064⟩⟩,⟨⟨⟨Z289,Z5418,Z289,Z289⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6600 u99 99),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2750,(R (R (R Z7222 u10 10) u74 74) u118 118),Z2750,Z2750⟩,Z3828⟩,⟨⟨Z621,Z5742,Z621,Z621⟩,⟨Z1723,Z6863,Z1723,Z1723⟩,⟨Z3075,(R Z7383 u118 118),Z3075,Z3075⟩,Z4211⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6084 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z2135 u97 97),(R Z7006 u99 99),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3321,(R (R Z7600 u99 99) u118 118),Z3321,Z3321⟩,Z4758⟩,⟨⟨(R u96 Z1235 96),(R Z6306 u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2363 48),(R Z7130 u71 71),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3553,Z5122⟩⟩,⟨⟨⟨Z353,Z5458,Z353,Z353⟩,⟨(R u96 Z1546 96),(R Z6688 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2927 113),(R (R (R Z7258 u10 10) u74 74) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3862⟩,⟨⟨(R Z665 u69 69),Z5848,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1763 u97 97),(R (R Z6896 u71 71) u118 118),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z3130 u57 57),Z7447,(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4350⟩,⟨⟨Z1021,(R Z6144 u71 71),Z1021,Z1021⟩,⟨Z2203,(R (R (R Z7046 u10 10) u71 71) u74 74),Z2203,Z2203⟩,⟨Z3372,(R Z7712 u89 89),Z3372,Z3372⟩,Z4862⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R (R Z6366 u82 82) u99 99),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u48 Z2407 48),(R (R Z7158 u71 71) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3620,Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z5197,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1363,(R (R Z6384 u82 82) u118 118),Z1363,Z1363⟩,⟨(R u48 Z2461 48),(R (R Z7165 u71 71) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3639⟩,⟨⟨Z372,Z5475,Z372,Z372⟩,⟨(R u96 Z1557 96),(R Z6726 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2958,(R (R (R Z7264 u10 10) u74 74) u99 99),Z2958,Z2958⟩,Z3869⟩,⟨⟨Z671,Z5860,Z671,Z671⟩,⟨Z1818,(R (R Z6902 u10 10) u74 74),Z1818,Z1818⟩,⟨(R Z3153 u117 117),(R Z7455 u99 99),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4386⟩,⟨⟨Z1040,(R Z6158 u71 71),Z1040,Z1040⟩,⟨Z2212,(R (R (R Z7052 u10 10) u71 71) u74 74),Z2212,Z2212⟩,⟨Z3388,(R Z7721 u89 89),Z3388,Z3388⟩,Z4904⟩⟩,⟨⟨⟨Z182,Z5261,Z182,Z182⟩,⟨(R u32 Z1420 32),(R (R Z6516 u89 89) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2628,(R (R Z7187 u10 10) u74 74),Z2628,Z2628⟩,Z3706⟩,⟨⟨Z522,Z5603,Z522,Z522⟩,⟨(R u96 Z1604 96),(R (R (R Z6753 u10 10) u74 74) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2993,(R Z7302 u118 118),Z2993,Z2993⟩,Z3886⟩,⟨⟨Z740,Z5992,Z740,Z740⟩,⟨Z1924,(R Z6932 u82 82),Z1924,Z1924⟩,⟨Z3203,(R (R Z7515 u82 82) u89 89),Z3203,Z3203⟩,Z4514⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),(R (R Z6206 u10 10) u74 74),(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2295,(R Z7076 u71 71),Z2295,Z2295⟩,⟨Z3451,(R Z7776 u99 99),Z3451,Z3451⟩,Z5014⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5312,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1478,(R Z6574 u99 99),Z1478,Z1478⟩,⟨(R Z2678 u115 115),(R (R (R Z7208 u10 10) u74 74) u82 82),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3765⟩,⟨⟨(R Z564 u67 67),Z5704,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1651 96),(R Z6803 u82 82),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z3032,(R Z7347 u89 89),Z3032,Z3032⟩,Z4146⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6040,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2083,(R Z6986 u89 89),Z2083,Z2083⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7555 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4686⟩,⟨⟨(R u119 Z1181 119),(R Z6260 u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2340,(R Z7104 u71 71),Z2340,Z2340⟩,⟨Z3505,Z7831,Z3505,Z3505⟩,Z5070⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5437,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1519,Z6648,Z1519,Z1519⟩,⟨(R u119 Z2822 119),(R (R (R (R Z7239 u10 10) u74 74) u89 89) u99 99),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3847⟩,⟨⟨Z632,Z5749,Z632,Z632⟩,⟨Z1749,Z6881,Z1749,Z1749⟩,⟨(R Z3103 u108 108),(R (R Z7406 u82 82) u118 118),(R Z3103 u108 108),(R Z3103 u108 108)⟩,Z4246⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z6108 u71 71),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z2162 u10 10),Z7024,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3326,(R Z7625 u118 118),Z3326,Z3326⟩,Z4775⟩,⟨⟨(R u96 Z1247 96),(R Z6316 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2378 112),(R Z7136 u71 71),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3566,Z5141⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z5216,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z1374,(R Z6400 u82 82),Z1374,Z1374⟩,⟨(R u112 Z2480 112),(R Z7172 u71 71),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3645⟩,⟨⟨Z391,Z5496,Z391,Z391⟩,⟨(R u96 Z1561 96),(R (R Z6734 u71 71) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z7277 u10 10) u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3874⟩,⟨⟨Z695,Z5869,Z695,Z695⟩,⟨Z1822,(R (R Z6907 u10 10) u74 74),Z1822,Z1822⟩,⟨Z3158,Z7471,Z3158,Z3158⟩,Z4434⟩,⟨⟨(R u21 Z1046 21),(R Z6168 u71 71),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z7058 u71 71),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3397,(R (R Z7726 u89 89) u118 118),Z3397,Z3397⟩,Z4926⟩⟩,⟨⟨⟨Z186,Z5265,Z186,Z186⟩,⟨(R u32 Z1430 32),(R Z6534 u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2648,(R (R Z7192 u10 10) u74 74),Z2648,Z2648⟩,Z3719⟩,⟨⟨Z541,Z5648,Z541,Z541⟩,⟨(R u32 Z1627 32),(R (R (R Z6759 u10 10) u74 74) u118 118),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2997,(R (R Z7309 u82 82) u89 89),Z2997,Z2997⟩,Z3990⟩,⟨⟨Z749,Z6004,Z749,Z749⟩,⟨(R Z1948 u37 37),(R Z6941 u118 118),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R Z3210 u118 118),(R Z7524 u82 82),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z4534⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z6216 u10 10) u74 74) u118 118),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2308,(R (R Z7082 u71 71) u82 82),Z2308,Z2308⟩,⟨Z3456,(R Z7781 u99 99),Z3456,Z3456⟩,Z5056⟩⟩,⟨⟨⟨Z263,Z5362,Z263,Z263⟩,⟨(R u21 Z1484 21),(R (R Z6581 u99 99) u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R (R Z7213 u10 10) u74 74) u82 82),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3773⟩,⟨⟨Z590,Z5712,Z590,Z590⟩,⟨(R u96 Z1656 96),(R (R Z6834 u89 89) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z3046 u115 115),(R Z7353 u99 99),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4155⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z6048 u82 82),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6994,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7564 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4718⟩,⟨⟨(R u32 Z1209 32),(R Z6276 u118 118),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2349 48),(R (R Z7121 u71 71) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3521,(R Z7848 u118 118),Z3521,Z3521⟩,Z5083⟩⟩,⟨⟨⟨Z299,Z5442,Z299,Z299⟩,⟨(R u32 Z1523 32),Z6668,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2853,(R (R (R Z7245 u10 10) u74 74) u89 89),Z2853,Z2853⟩,Z3854⟩,⟨⟨(R Z639 u9 9),Z5786,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1754,(R Z6886 u71 71),Z1754,Z1754⟩,⟨Z3108,(R Z7418 u118 118),Z3108,Z3108⟩,Z4315⟩,⟨⟨Z991,(R (R Z6125 u71 71) u89 89),Z991,Z991⟩,⟨(R Z2183 u108 108),Z7034,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3333,(R (R Z7692 u89 89) u118 118),Z3333,Z3333⟩,Z4800⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6342,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2388 112),(R (R Z7142 u71 71) u99 99),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3613,Z5145⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u74 74) u82 82),Z5236,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1385,Z6444,Z1385,Z1385⟩,⟨(R u113 Z2508 113),(R (R (R Z7177 u10 10) u74 74) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3654⟩,⟨⟨(R Z405 u104 104),Z5506,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u32 Z1575 32),(R Z6741 u71 71),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2978,(R (R (R Z7284 u10 10) u74 74) u118 118),Z2978,Z2978⟩,Z3878⟩,⟨⟨Z721,(R (R Z5887 u10 10) u74 74),Z721,Z721⟩,⟨Z1844,(R (R (R Z6912 u10 10) u74 74) u118 118),Z1844,Z1844⟩,⟨Z3175,(R Z7480 u118 118),Z3175,Z3175⟩,Z4454⟩,⟨⟨(R u21 Z1056 21),(R (R (R Z6178 u10 10) u74 74) u82 82),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2248 48),(R (R Z7063 u71 71) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3433,(R (R Z7736 u99 99) u118 118),Z3433,Z3433⟩,Z4953⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5280,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u96 Z1445 96),Z6548,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2669,(R (R (R Z7197 u10 10) u74 74) u118 118),Z2669,Z2669⟩,Z3756⟩,⟨⟨Z548,Z5658,Z548,Z548⟩,⟨(R u32 Z1632 32),Z6787,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z3006,(R Z7317 u82 82),Z3006,Z3006⟩,Z4015⟩,⟨⟨Z777,Z6020,Z777,Z777⟩,⟨Z1968,(R Z6952 u82 82),Z1968,Z1968⟩,⟨Z3234,(R (R Z7532 u82 82) u99 99),Z3234,Z3234⟩,Z4606⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R Z6228 u10 10) u74 74),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨(R u101 Z2326 101),(R (R Z7088 u71 71) u82 82),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3488,(R (R Z7790 u99 99) u118 118),Z3488,Z3488⟩,Z5060⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5413,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1502,(R Z6592 u99 99),Z1502,Z1502⟩,⟨Z2744,(R (R (R Z7218 u10 10) u74 74) u99 99),Z2744,Z2744⟩,Z3813⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5733,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6849 u99 99),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z3051 u115 115),(R Z7378 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4186⟩,⟨⟨Z941,(R Z6066 u99 99),Z941,Z941⟩,⟨(R Z2130 u97 97),(R Z7002 u99 99),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3318,(R Z7588 u99 99),Z3318,Z3318⟩,Z4741⟩,⟨⟨(R u32 Z1219 32),Z6292,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2360 48),(R (R Z7126 u71 71) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3536,Z5104⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5454,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u32 Z1533 32),(R Z6682 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2892 u104 104) u118 118),(R (R Z7250 u10 10) u74 74),(R (R Z2892 u104 104) u118 118),(R (R Z2892 u104 104) u118 118)⟩,Z3859⟩,⟨⟨Z650,Z5816,Z650,Z650⟩,⟨(R Z1760 u97 97),(R (R Z6892 u71 71) u99 99),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z3120,(R (R Z7439 u89 89) u118 118),Z3120,Z3120⟩,Z4334⟩,⟨⟨Z1001,(R (R Z6134 u71 71) u99 99),Z1001,Z1001⟩,⟨Z2189,(R (R (R (R Z7042 u10 10) u71 71) u74 74) u89 89),Z2189,Z2189⟩,⟨Z3341,(R (R (R Z7700 u89 89) u99 99) u118 118),Z3341,Z3341⟩,Z4848⟩,⟨⟨(R Z1333 u10 10),(R (R Z6360 u82 82) u89 89),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2402 48),(R Z7155 u71 71),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3617,Z5160⟩⟩⟩,⟨⟨⟨⟨Z160,Z5253,Z160,Z160⟩,⟨(R Z1408 u89 89),(R (R Z6500 u89 89) u99 99),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u113 Z2550 113),(R (R Z7182 u10 10) u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3699⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5541,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1580 32),(R Z6747 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2988,(R (R Z7291 u10 10) u74 74),Z2988,Z2988⟩,Z3882⟩,⟨⟨Z736,(R (R Z5962 u10 10) u74 74),Z736,Z736⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z6919,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z3182,(R Z7491 u82 82),Z3182,Z3182⟩,Z4470⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2255 48),(R (R Z7071 u71 71) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3443,Z7757,Z3443,Z3443⟩,Z4984⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5304,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1456 96),Z6562,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2673,(R (R (R Z7202 u10 10) u74 74) u82 82),Z2673,Z2673⟩,Z3761⟩,⟨⟨(R Z559 u67 67),Z5679,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1647 96),(R (R Z6795 u82 82) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7331,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4123⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6032 u71 71),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2045 48),(R Z6966 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z3252 119),(R (R Z7537 u82 82) u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z4618⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6240 u82 82),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨(R u101 Z2330 101),(R (R Z7093 u71 71) u82 82),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3495,(R Z7824 u118 118),Z3495,Z3495⟩,Z5066⟩⟩,⟨⟨⟨Z291,Z5432,Z291,Z291⟩,⟨(R Z1515 u89 89),Z6630,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2754,(R (R Z7224 u10 10) u74 74),Z2754,Z2754⟩,Z3829⟩,⟨⟨Z622,Z5743,Z622,Z622⟩,⟨(R Z1734 u2 2),Z6866,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z3077,(R Z7389 u118 118),Z3077,Z3077⟩,Z4214⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6092,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2136,Z7016,Z2136,Z2136⟩,⟨Z3322,(R Z7602 u99 99),Z3322,Z3322⟩,Z4763⟩,⟨⟨(R u96 Z1238 96),(R Z6307 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2364 48),(R Z7131 u71 71),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3555,Z5127⟩⟩,⟨⟨⟨Z354,Z5459,Z354,Z354⟩,⟨(R u96 Z1547 96),Z6706,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u113 Z2930 113),(R (R (R Z7259 u10 10) u74 74) u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3863⟩,⟨⟨(R Z666 u69 69),Z5849,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R (R Z1786 u39 39) u51 51),(R Z6898 u71 71),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,⟨(R Z3131 u57 57),(R Z7448 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4354⟩,⟨⟨Z1023,(R (R Z6149 u71 71) u118 118),Z1023,Z1023⟩,⟨Z2204,(R (R (R Z7047 u10 10) u71 71) u74 74),Z2204,Z2204⟩,⟨Z3375,(R (R Z7713 u89 89) u118 118),Z3375,Z3375⟩,Z4863⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6368 u82 82) u99 99),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2408 48),(R Z7160 u71 71),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3632,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5203,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,(R Z6392 u82 82),Z1370,Z1370⟩,⟨(R u48 Z2466 48),(R (R Z7166 u71 71) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3641⟩,⟨⟨Z377,Z5480,Z377,Z377⟩,⟨(R u96 Z1558 96),Z6729,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2959,(R (R Z7272 u10 10) u74 74),Z2959,Z2959⟩,Z3870⟩,⟨⟨Z680,Z5862,Z680,Z680⟩,⟨Z1819,(R (R (R Z6903 u10 10) u74 74) u82 82),Z1819,Z1819⟩,⟨(R Z3155 u117 117),(R (R Z7456 u99 99) u118 118),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4422⟩,⟨⟨(R Z1041 u82 82),(R Z6162 u71 71),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2231,(R Z7053 u71 71),Z2231,Z2231⟩,⟨Z3393,(R Z7722 u89 89),Z3393,Z3393⟩,Z4910⟩⟩,⟨⟨⟨Z183,Z5262,Z183,Z183⟩,⟨(R u32 Z1424 32),(R Z6528 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2645,(R (R (R Z7188 u10 10) u74 74) u82 82),Z2645,Z2645⟩,Z3708⟩,⟨⟨Z531,Z5635,Z531,Z531⟩,⟨(R u96 Z1605 96),(R (R Z6754 u10 10) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2994,Z7304,Z2994,Z2994⟩,Z3923⟩,⟨⟨Z743,(R Z5994 u99 99),Z743,Z743⟩,⟨Z1937,(R Z6935 u89 89),Z1937,Z1937⟩,⟨(R Z3205 u118 118),(R (R (R Z7517 u82 82) u89 89) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩,Z4518⟩,⟨⟨Z1095,(R (R Z6208 u10 10) u74 74),Z1095,Z1095⟩,⟨Z2302,(R (R Z7077 u71 71) u118 118),Z2302,Z2302⟩,⟨Z3452,(R (R Z7777 u99 99) u118 118),Z3452,Z3452⟩,Z5016⟩⟩,⟨⟨⟨Z247,Z5314,Z247,Z247⟩,⟨(R u21 Z1480 21),(R Z6576 u99 99),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2679 u115 115),(R (R (R Z7209 u10 10) u74 74) u82 82),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3767⟩,⟨⟨Z565,Z5706,Z565,Z565⟩,⟨(R u96 Z1653 96),(R Z6804 u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z3035,(R (R Z7348 u89 89) u118 118),Z3035,Z3035⟩,Z4147⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2084,(R (R Z6987 u89 89) u118 118),Z2084,Z2084⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7558 u82 82) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4702⟩,⟨⟨(R u119 Z1192 119),Z6270,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u101 Z2341 101),(R Z7106 u71 71),(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3506,(R Z7836 u118 118),Z3506,Z3506⟩,Z5071⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5438,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1520 32),Z6650,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u119 (R u103 Z2823 103) 119),(R (R (R Z7241 u10 10) u74 74) u89 89),(R u119 (R u103 Z2823 103) 119),(R u119 (R u103 Z2823 103) 119)⟩,Z3848⟩,⟨⟨Z633,Z5752,Z633,Z633⟩,⟨Z1751,Z6882,Z1751,Z1751⟩,⟨(R Z3104 u108 108),(R Z7410 u82 82),(R Z3104 u108 108),(R Z3104 u108 108)⟩,Z4262⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6110 u71 71),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z2167,Z7025,Z2167,Z2167⟩,⟨Z3327,(R (R Z7688 u89 89) u99 99),Z3327,Z3327⟩,Z4778⟩,⟨⟨Z1255,Z6324,Z1255,Z1255⟩,⟨(R u112 Z2385 112),(R (R Z7138 u71 71) u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3572,Z5142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5217,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,(R Z6414 u99 99),Z1375,Z1375⟩,⟨(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112),(R (R Z7173 u10 10) u74 74),(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2487 u104 104) u108 108) u111 111) 112)⟩,Z3647⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z5497,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1572,(R (R Z6737 u71 71) u89 89),Z1572,Z1572⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7278 u10 10) u74 74) u118 118),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3875⟩,⟨⟨(R Z697 u10 10),Z5870,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1828,(R (R (R Z6908 u10 10) u74 74) u99 99),Z1828,Z1828⟩,⟨Z3163,Z7473,Z3163,Z3163⟩,Z4442⟩,⟨⟨(R u21 Z1050 21),(R (R Z6170 u10 10) u74 74),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R Z7059 u71 71) u99 99),(R (R (R Z2240 u99 99) u108 108) u111 111),(R (R (R Z2240 u99 99) u108 108) u111 111)⟩,⟨Z3424,(R Z7732 u89 89),Z3424,Z3424⟩,Z4927⟩⟩,⟨⟨⟨Z187,Z5266,Z187,Z187⟩,⟨(R u32 Z1431 32),(R Z6536 u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7193 u10 10) u74 74) u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3724⟩,⟨⟨Z542,Z5649,Z542,Z542⟩,⟨(R u32 Z1628 32),(R (R Z6761 u10 10) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2998,(R Z7310 u82 82),Z2998,Z2998⟩,Z3991⟩,⟨⟨(R Z773 u111 111),Z6006,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u101 Z1955 101),Z6945,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z3211,(R Z7525 u82 82),Z3211,Z3211⟩,Z4535⟩,⟨⟨(R u21 Z1105 21),(R (R Z6222 u10 10) u74 74),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2311,(R (R (R Z7084 u71 71) u82 82) u89 89),Z2311,Z2311⟩,⟨Z3460,(R (R Z7782 u99 99) u118 118),Z3460,Z3460⟩,Z5057⟩⟩,⟨⟨⟨Z267,Z5368,Z267,Z267⟩,⟨Z1485,(R (R Z6582 u99 99) u118 118),Z1485,Z1485⟩,⟨Z2736,(R (R (R Z7214 u10 10) u74 74) u82 82),Z2736,Z2736⟩,Z3774⟩,⟨⟨(R Z591 u10 10),Z5713,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1657 96),(R Z6839 u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z3047 u115 115),(R Z7357 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4170⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6050,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2110,Z6995,Z2110,Z2110⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7565 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4719⟩,⟨⟨(R u32 Z1210 32),Z6282,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2350 48),(R (R Z7122 u71 71) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3522,Z5089⟩⟩,⟨⟨⟨Z302,Z5443,Z302,Z302⟩,⟨(R u32 Z1530 32),Z6670,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2862 u55 55),(R (R (R Z7246 u10 10) u74 74) u89 89),(R Z2862 u55 55),(R Z2862 u55 55)⟩,Z3855⟩,⟨⟨(R Z640 u9 9),Z5788,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1755,(R (R Z6887 u71 71) u82 82),Z1755,Z1755⟩,⟨Z3109,(R Z7434 u89 89),Z3109,Z3109⟩,Z4318⟩,⟨⟨Z992,(R (R Z6127 u71 71) u89 89),Z992,Z992⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R (R Z7037 u10 10) u71 71) u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3335,(R Z7696 u89 89),Z3335,Z3335⟩,Z4802⟩,⟨⟨Z1307,Z6344,Z1307,Z1307⟩,⟨(R u112 Z2389 112),(R (R Z7144 u71 71) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3614,Z5146⟩⟩⟩,⟨⟨⟨⟨Z141,Z5240,Z141,Z141⟩,⟨Z1405,Z6446,Z1405,Z1405⟩,⟨(R u113 Z2510 113),(R (R Z7178 u10 10) u74 74),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩,⟨⟨(R u65 Z443 65),Z5508,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1576 32),(R Z6742 u71 71),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2979,(R (R (R Z7285 u10 10) u74 74) u118 118),Z2979,Z2979⟩,Z3879⟩,⟨⟨(R Z723 u74 74),(R Z5934 u118 118),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1860,(R (R Z6914 u10 10) u74 74),Z1860,Z1860⟩,⟨Z3176,(R Z7481 u118 118),Z3176,Z3176⟩,Z4458⟩,⟨⟨(R u21 Z1057 21),(R (R (R Z6180 u10 10) u74 74) u82 82),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2249 48),(R Z7065 u71 71),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3434,(R Z7738 u99 99),Z3434,Z3434⟩,Z4955⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5293,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u96 Z1446 96),(R Z6550 u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2670,(R (R Z7199 u10 10) u74 74),Z2670,Z2670⟩,Z3758⟩,⟨⟨Z550,Z5662,Z550,Z550⟩,⟨(R u32 Z1642 32),(R Z6788 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3009,(R Z7318 u82 82),Z3009,Z3009⟩,Z4070⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6024,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6954 u82 82) u118 118),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3235 u55 55),(R (R Z7533 u82 82) u99 99),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z4607⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R Z6230 u10 10) u74 74),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2327,(R (R Z7089 u71 71) u82 82),Z2327,Z2327⟩,⟨Z3489,(R Z7794 u99 99),Z3489,Z3489⟩,Z5062⟩⟩,⟨⟨⟨Z287,Z5414,Z287,Z287⟩,⟨Z1508,(R Z6596 u99 99),Z1508,Z1508⟩,⟨Z2748,(R (R Z7220 u10 10) u74 74),Z2748,Z2748⟩,Z3817⟩,⟨⟨Z618,Z5738,Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6851 u99 99) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3052,Z7380,Z3052,Z3052⟩,Z4202⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6074,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z2133 u97 97),(R Z7003 u99 99),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3319,(R Z7598 u99 99),Z3319,Z3319⟩,Z4751⟩,⟨⟨(R u32 Z1221 32),Z6298,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2361 48),(R (R Z7127 u71 71) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3540,Z5110⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),Z5455,(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨(R u32 Z1534 32),(R Z6684 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2921 113),(R (R (R Z7252 u10 10) u74 74) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩,⟨⟨Z651,Z5841,Z651,Z651⟩,⟨(R Z1761 u97 97),(R Z6894 u71 71),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z3121,(R Z7443 u89 89),Z3121,Z3121⟩,Z4335⟩,⟨⟨Z1005,(R (R Z6136 u71 71) u99 99),Z1005,Z1005⟩,⟨Z2191,(R (R (R Z7043 u10 10) u71 71) u74 74),Z2191,Z2191⟩,⟨Z3351,(R (R Z7702 u89 89) u99 99),Z3351,Z3351⟩,Z4854⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6362 u82 82),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2404 48),(R Z7156 u71 71),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3618,Z5173⟩⟩⟩,⟨⟨⟨⟨Z161,Z5257,Z161,Z161⟩,⟨(R Z1409 u89 89),(R Z6506 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u113 Z2551 113),(R (R (R Z7183 u10 10) u74 74) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3701⟩,⟨⟨Z512,Z5583,Z512,Z512⟩,⟨(R u32 Z1581 32),(R (R Z6749 u10 10) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2989,(R (R Z7292 u10 10) u74 74),Z2989,Z2989⟩,Z3883⟩,⟨⟨Z737,(R (R Z5964 u10 10) u74 74),Z737,Z737⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6921 u89 89),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z3184,(R (R Z7492 u82 82) u99 99),Z3184,Z3184⟩,Z4494⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2259 48),(R Z7072 u71 71),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3445,(R Z7760 u118 118),Z3445,Z3445⟩,Z5001⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5305,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1457 96),Z6564,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2674,(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),Z2674,Z2674⟩,Z3762⟩,⟨⟨(R Z560 u67 67),Z5692,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1648 96),(R Z6796 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z3026,(R Z7343 u89 89),Z3026,Z3026⟩,Z4130⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6034 u10 10) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2047 48),(R Z6982 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3260 u111 111),(R (R Z7538 u82 82) u99 99),(R Z3260 u111 111),(R Z3260 u111 111)⟩,Z4654⟩,⟨⟨Z1148,Z6244,Z1148,Z1148⟩,⟨Z2331,(R (R Z7096 u71 71) u89 89),Z2331,Z2331⟩,⟨Z3496,(R Z7825 u118 118),Z3496,Z3496⟩,Z5067⟩⟩,⟨⟨⟨Z292,Z5433,Z292,Z292⟩,⟨(R Z1516 u85 85),(R Z6634 u118 118),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R Z2757 u50 50),(R (R Z7225 u10 10) u74 74),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3830⟩,⟨⟨Z626,Z5744,Z626,Z626⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6875 u118 118),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z3078,(R (R Z7400 u82 82) u89 89),Z3078,Z3078⟩,Z4218⟩,⟨⟨Z967,Z6098,Z967,Z967⟩,⟨Z2138,(R Z7017 u118 118),Z2138,Z2138⟩,⟨Z3323,(R Z7603 u99 99),Z3323,Z3323⟩,Z4769⟩,⟨⟨(R u96 Z1241 96),(R Z6308 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2375 112),(R (R Z7132 u71 71) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3559,Z5133⟩⟩,⟨⟨⟨Z356,Z5460,Z356,Z356⟩,⟨(R u96 Z1548 96),Z6712,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7260 u10 10) u74 74) u99 99) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3864⟩,⟨⟨(R Z668 u69 69),Z5855,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R Z6899 u71 71),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨Z3141,Z7450,Z3141,Z3141⟩,Z4355⟩,⟨⟨Z1025,(R (R Z6150 u71 71) u118 118),Z1025,Z1025⟩,⟨Z2205,(R (R (R (R Z7048 u10 10) u71 71) u74 74) u118 118),Z2205,Z2205⟩,⟨Z3378,(R Z7716 u89 89),Z3378,Z3378⟩,Z4867⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6374 u82 82),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u48 Z2411 48),(R Z7161 u71 71),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3633,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1371,(R Z6396 u82 82),Z1371,Z1371⟩,⟨(R u48 Z2471 48),(R Z7170 u71 71),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3642⟩,⟨⟨Z378,Z5494,Z378,Z378⟩,⟨(R u96 Z1559 96),(R (R (R Z6731 u10 10) u71 71) u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2962,(R (R (R Z7273 u10 10) u74 74) u118 118),Z2962,Z2962⟩,Z3872⟩,⟨⟨(R Z693 u10 10),Z5865,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1820,(R (R Z6904 u10 10) u74 74),Z1820,Z1820⟩,⟨(R Z3156 u117 117),(R Z7458 u99 99),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4426⟩,⟨⟨(R u21 Z1044 21),(R Z6164 u71 71),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R Z7054 u71 71) u82 82),(R (R (R Z2236 u99 99) u108 108) u111 111),(R (R (R Z2236 u99 99) u108 108) u111 111)⟩,⟨Z3394,(R (R Z7724 u89 89) u118 118),Z3394,Z3394⟩,Z4911⟩⟩,⟨⟨⟨Z184,Z5263,Z184,Z184⟩,⟨(R u32 Z1425 32),(R Z6530 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2646,(R (R Z7189 u10 10) u74 74),Z2646,Z2646⟩,Z3710⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5636,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2995,Z7306,Z2995,Z2995⟩,Z3931⟩,⟨⟨Z747,(R Z5996 u99 99),Z747,Z747⟩,⟨Z1943,(R Z6937 u99 99),Z1943,Z1943⟩,⟨Z3207,(R (R Z7521 u82 82) u89 89),Z3207,Z3207⟩,Z4526⟩,⟨⟨(R u21 Z1099 21),(R (R Z6212 u10 10) u74 74),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2305,(R Z7079 u71 71),Z2305,Z2305⟩,⟨Z3454,(R Z7779 u99 99),Z3454,Z3454⟩,Z5019⟩⟩,⟨⟨⟨Z261,Z5316,Z261,Z261⟩,⟨Z1482,(R Z6578 u99 99),Z1482,Z1482⟩,⟨(R u49 Z2686 49),(R (R (R (R Z7210 u10 10) u74 74) u82 82) u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3769⟩,⟨⟨Z573,Z5707,Z573,Z573⟩,⟨(R u96 Z1654 96),(R (R Z6830 u89 89) u99 99),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z3041,(R Z7350 u89 89),Z3041,Z3041⟩,Z4150⟩,⟨⟨Z894,Z6044,Z894,Z894⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6991 u89 89),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7559 u82 82) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4706⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z6272,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R Z2344 u111 111),(R (R Z7118 u71 71) u89 89),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3517,(R Z7846 u118 118),Z3517,Z3517⟩,Z5072⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5439,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1521 32),(R Z6656 u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u119 (R u103 Z2833 103) 119),(R (R (R Z7242 u10 10) u74 74) u89 89),(R u119 (R u103 Z2833 103) 119),(R u119 (R u103 Z2833 103) 119)⟩,Z3849⟩,⟨⟨Z634,Z5784,Z634,Z634⟩,⟨Z1752,Z6883,Z1752,Z1752⟩,⟨Z3105,(R Z7412 u89 89),Z3105,Z3105⟩,Z4274⟩,⟨⟨Z989,(R Z6112 u71 71),Z989,Z989⟩,⟨Z2170,(R Z7029 u118 118),Z2170,Z2170⟩,⟨Z3328,(R Z7690 u89 89),Z3328,Z3328⟩,Z4779⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6330 u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2386 112),(R (R Z7139 u71 71) u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3579,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5224,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1376,Z6422,Z1376,Z1376⟩,⟨(R u49 Z2500 49),(R (R (R Z7174 u10 10) u74 74) u82 82),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3649⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z5498,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u32 Z1573 32),(R Z6738 u71 71),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7280 u10 10) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3876⟩,⟨⟨Z706,Z5871,Z706,Z706⟩,⟨Z1834,(R (R Z6910 u10 10) u74 74),Z1834,Z1834⟩,⟨Z3165,(R Z7474 u118 118),Z3165,Z3165⟩,Z4446⟩,⟨⟨(R u21 Z1051 21),(R (R Z6174 u10 10) u74 74),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u48 Z2243 48),(R Z7061 u71 71),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3427,(R Z7734 u99 99),Z3427,Z3427⟩,Z4931⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5267,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1432 32),Z6542,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7195 u10 10) u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3733⟩,⟨⟨Z544,Z5652,Z544,Z544⟩,⟨(R u32 Z1629 32),(R (R Z6763 u10 10) u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2999,(R (R Z7311 u82 82) u99 99),Z2999,Z2999⟩,Z4010⟩,⟨⟨(R (R Z774 u71 71) u111 111),Z6008,(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,⟨(R u101 Z1957 101),(R (R Z6948 u82 82) u89 89),(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R Z3232 u55 55),(R (R Z7526 u82 82) u118 118),(R Z3232 u55 55),(R Z3232 u55 55)⟩,Z4546⟩,⟨⟨Z1114,(R (R Z6224 u10 10) u74 74),Z1114,Z1114⟩,⟨Z2314,(R (R Z7085 u71 71) u82 82),Z2314,Z2314⟩,⟨Z3462,(R Z7784 u99 99),Z3462,Z3462⟩,Z5058⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5380,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u21 Z1486 21),(R (R Z6584 u99 99) u118 118),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2738,(R (R (R Z7216 u10 10) u74 74) u89 89),Z2738,Z2738⟩,Z3794⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5715,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u96 Z1658 96),Z6841,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z3049 u115 115),(R (R Z7365 u99 99) u118 118),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4171⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6058 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z2116,Z6998,Z2116,Z2116⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7578 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4730⟩,⟨⟨(R u32 Z1215 32),Z6288,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z7123 u71 71) u89 89) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3524,Z5091⟩⟩,⟨⟨⟨Z308,Z5448,Z308,Z308⟩,⟨(R u32 Z1531 32),Z6672,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2864 u55 55),(R (R (R Z7247 u10 10) u74 74) u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3856⟩,⟨⟨(R Z644 u9 9),Z5800,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1756,(R (R Z6890 u71 71) u89 89),Z1756,Z1756⟩,⟨Z3114,(R (R Z7435 u89 89) u99 99),Z3114,Z3114⟩,Z4326⟩,⟨⟨Z993,(R (R Z6128 u71 71) u89 89),Z993,Z993⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R (R Z7039 u10 10) u71 71) u74 74) u82 82),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z3337,(R (R Z7698 u89 89) u99 99),Z3337,Z3337⟩,Z4816⟩,⟨⟨Z1316,Z6346,Z1316,Z1316⟩,⟨(R u112 Z2390 112),(R Z7152 u71 71),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3615,Z5147⟩⟩⟩,⟨⟨⟨⟨Z158,Z5242,Z158,Z158⟩,⟨Z1406,(R Z6494 u89 89),Z1406,Z1406⟩,⟨(R u113 Z2519 113),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩,⟨⟨(R u65 Z447 65),Z5537,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1578 32),(R (R Z6743 u71 71) u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2984,(R (R (R Z7286 u10 10) u74 74) u118 118),Z2984,Z2984⟩,Z3880⟩,⟨⟨Z724,Z5951,Z724,Z724⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z6916 u10 10) u74 74),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z3180,(R Z7482 u118 118),Z3180,Z3180⟩,Z4462⟩,⟨⟨(R u21 Z1058 21),(R (R Z6182 u10 10) u74 74),(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2253 48),(R Z7066 u71 71),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3437,(R Z7749 u118 118),Z3437,Z3437⟩,Z4980⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5298,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1450 96),(R Z6552 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2671,(R (R Z7200 u10 10) u74 74),Z2671,Z2671⟩,Z3759⟩,⟨⟨Z551,Z5670,Z551,Z551⟩,⟨(R u96 Z1643 96),Z6790,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3018,(R Z7321 u89 89),Z3018,Z3018⟩,Z4082⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6026,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2041 48),(R Z6957 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3236 u55 55),(R (R (R Z7534 u82 82) u99 99) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z4614⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z6232 u10 10) u74 74),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2328,(R (R (R Z7090 u71 71) u82 82) u118 118),Z2328,Z2328⟩,⟨Z3491,(R Z7795 u99 99),Z3491,Z3491⟩,Z5063⟩⟩,⟨⟨⟨Z288,Z5417,Z288,Z288⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6598 u99 99),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2749,(R (R Z7221 u10 10) u74 74),Z2749,Z2749⟩,Z3823⟩,⟨⟨Z620,Z5741,Z620,Z620⟩,⟨Z1712,(R Z6853 u99 99),Z1712,Z1712⟩,⟨Z3054,Z7381,Z3054,Z3054⟩,Z4210⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6076,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z2134 u97 97),(R (R Z7004 u99 99) u118 118),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3320,(R Z7599 u99 99),Z3320,Z3320⟩,Z4757⟩,⟨⟨(R u96 Z1232 96),(R Z6305 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2362 48),(R (R Z7128 u71 71) u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3542,Z5116⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z5457,(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u32 Z1535 32),(R Z6686 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u113 Z2924 113),(R (R Z7254 u10 10) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3861⟩,⟨⟨Z657,Z5845,Z657,Z657⟩,⟨(R Z1762 u97 97),(R Z6895 u71 71),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z3127 u57 57),(R Z7444 u99 99),(R Z3127 u57 57),(R Z3127 u57 57)⟩,Z4342⟩,⟨⟨Z1008,(R Z6142 u71 71),Z1008,Z1008⟩,⟨Z2197,(R (R (R (R Z7044 u10 10) u71 71) u74 74) u99 99),Z2197,Z2197⟩,⟨Z3352,(R (R Z7704 u89 89) u99 99),Z3352,Z3352⟩,Z4861⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z6364 u82 82),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2405 48),(R Z7157 u71 71),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3619,Z5183⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5258,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),(R Z6508 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u113 Z2556 113),(R (R Z7185 u10 10) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3703⟩,⟨⟨Z518,Z5597,Z518,Z518⟩,⟨(R u32 Z1582 32),(R (R (R Z6750 u10 10) u74 74) u82 82),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2990,(R Z7296 u89 89),Z2990,Z2990⟩,Z3884⟩,⟨⟨Z738,Z5970,Z738,Z738⟩,⟨(R u103 (R u101 Z1899 101) 103),(R Z6923 u99 99),(R u103 (R u101 Z1899 101) 103),(R u103 (R u101 Z1899 101) 103)⟩,⟨Z3190,(R (R Z7512 u82 82) u89 89),Z3190,Z3190⟩,Z4510⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),(R (R Z6194 u10 10) u74 74),(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2260 48),(R (R Z7073 u71 71) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3446,(R Z7762 u118 118),Z3446,Z3446⟩,Z5002⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5306,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1466,Z6566,Z1466,Z1466⟩,⟨(R Z2675 u115 115),(R (R (R Z7205 u10 10) u74 74) u82 82),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3763⟩,⟨⟨(R Z562 u67 67),Z5697,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1649 96),(R (R Z6797 u82 82) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z3028,(R (R Z7344 u89 89) u99 99),Z3028,Z3028⟩,Z4131⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6035 u10 10) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2048 48),(R (R Z6983 u89 89) u99 99),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3264,(R (R Z7547 u82 82) u118 118),Z3264,Z3264⟩,Z4666⟩,⟨⟨(R u21 Z1160 21),(R Z6252 u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z2338 101),(R Z7100 u71 71),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3498,(R Z7826 u118 118),Z3498,Z3498⟩,Z5068⟩⟩,⟨⟨⟨Z293,Z5434,Z293,Z293⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6636 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2759 u50 50),(R (R Z7226 u10 10) u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3831⟩,⟨⟨Z627,Z5745,Z627,Z627⟩,⟨(R (R Z1736 u2 2) u50 50),(R Z6876 u118 118),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z3080,(R Z7401 u82 82),Z3080,Z3080⟩,Z4234⟩,⟨⟨(R Z983 u67 67),(R (R (R Z6102 u10 10) u71 71) u74 74),(R Z983 u67 67),(R Z983 u67 67)⟩,⟨Z2144,Z7019,Z2144,Z2144⟩,⟨Z3324,(R Z7604 u99 99),Z3324,Z3324⟩,Z4773⟩,⟨⟨(R u96 Z1242 96),Z6310,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2376 112),(R Z7134 u71 71),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3560,Z5137⟩⟩,⟨⟨⟨Z359,Z5461,Z359,Z359⟩,⟨(R u96 Z1549 96),(R Z6713 u71 71),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2936 113),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3866⟩,⟨⟨(R Z669 u69 69),Z5856,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z6900 u71 71),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3147,Z7452,Z3147,Z3147⟩,Z4362⟩,⟨⟨(R Z1036 u82 82),(R (R Z6151 u71 71) u118 118),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z2206,(R (R (R Z7050 u10 10) u71 71) u74 74),Z2206,Z2206⟩,⟨Z3384,(R Z7717 u89 89),Z3384,Z3384⟩,Z4900⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6376 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u48 Z2457 48),(R Z7162 u71 71),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3635,Z5189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23049 ok23049)
