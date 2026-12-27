import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16157 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 945830694041829384) (lf 1204363) (lf 1204363)) (lf 2105505) (lf 68727060930605) (lf 9372026936926361485336)) (node (node (lf 115459056910483) (lf 344100) (lf 115459056910483) (lf 115459056910483)) (lf 100344827939109294114947084) (lf 1144050661371822294) (lf 1144016571611463726)) (node (node (lf 270365) (lf 8187691044) (lf 270365) (lf 270365)) (lf 118761551708356) (lf 3473689) (lf 1157533965012746248)) (node (lf 65424633258007) (lf 6241755165) (lf 3408225) (lf 17247977508))) (node (node (node (lf 110512261243017) (lf 129751768203276) (lf 110512261243017) (lf 110512261243017)) (lf 1468220762757857351) (lf 17114734767) (lf 1135009371148746780)) (node (node (lf 963870386017198226) (lf 999466) (lf 963870386017198226) (lf 963870386017198226)) (lf 52232104534031) (lf 1702429936701104218) (lf 1080981570796257366)) (node (node (lf 15637815465) (lf 1108013059601661988) (lf 15637815465) (lf 15637815465)) (lf 118211661586583) (lf 3326251) (lf 1157540562351046668)) (node (lf 12416524441) (lf 17114587351) (lf 3457393) (lf 1157540566109143108))) (node (node (node (lf 112709673787531) (lf 1062926485121548300) (lf 112709673787531) (lf 112709673787531)) (lf 99135754527527676485861384) (lf 16175145169) (lf 963872585442574366)) (node (node (lf 102814874558611) (lf 13556990026) (lf 102814874558611) (lf 102814874558611)) (lf 5436465169) (lf 2089087) (lf 9298140907827865796680)) (node (node (lf 129754989985965) (lf 1107996566926999594) (lf 129754989985965) (lf 129754989985965)) (lf 14564384969) (lf 3506497) (lf 2105386)) (node (lf 4228309023) (lf 2105553) (lf 3244411) (lf 1157559258209747018))) (node (node (node (lf 927837191354318991) (lf 111060204470286) (lf 927837191354318991) (lf 927837191354318991)) (lf 1486246157188956235) (lf 1135043461982863540) (lf 981886984891613228)) (node (node (lf 34636696870935) (lf 107756703268900) (lf 34636696870935) (lf 34636696870935)) (lf 185823237144659) (lf 3252619) (lf 9150666044325327929434)) (node (node (lf 16174686383) (lf 9076897070334237114436) (lf 16174686383) (lf 16174686383)) (lf 67626072629275) (lf 3391821) (lf 141297579278362)) (node (lf 499761) (lf 136904835670185) (lf 3539327) (lf 76974940848136)))) (node (node (node (node (lf 303113) (lf 1098953084057321480) (lf 303113) (lf 303113)) (lf 1663171) (lf 139104127639725) (lf 9371720694350722990108)) (node (node (lf 47832447000599) (lf 13556596772) (lf 47832447000599) (lf 47832447000599)) (lf 130305886871749) (lf 66528306077785) (lf 981886985562701878)) (node (node (lf 1319069) (lf 1098986069003108388) (lf 1319069) (lf 1319069)) (lf 52232641470535) (lf 3277083) (lf 88519813840904)) (node (lf 16577388695) (lf 8523604059) (lf 3514795) (lf 141300800765994))) (node (node (node (lf 9597722763) (lf 76969169682444) (lf 9597722763) (lf 9597722763)) (lf 118211393167559) (lf 17114456239) (lf 9372026939125384740892)) (node (node (lf 10330573028833030774806) (lf 14093533234) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 114912858300559) (lf 68727732084829) (lf 1117012566838542426)) (node (node (lf 1044936280432255112) (lf 1108019656671526948) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 8191327264458147414166) (lf 3227955) (lf 88520082276364)) (node (lf 104466222637210) (lf 17114587295) (lf 3178869) (lf 1157560357318737988))) (node (node (node (lf 918828891648401546) (lf 8560172032700990390284) (lf 918828891648401546) (lf 918828891648401546)) (lf 110514274869385) (lf 16577880275) (lf 1135009371282964510)) (node (node (lf 8043618172539944263826) (lf 909809593067274262) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 5436416017) (lf 14093889002893577273406) (lf 8855401037858544992332)) (node (node (lf 26941189349391) (lf 909834881834975282) (lf 26941189349391) (lf 26941189349391)) (lf 14564368537) (lf 3211591) (lf 17248878696)) (node (lf 8523341855) (lf 1990891) (lf 3391869) (lf 1157560358258262098))) (node (node (node (lf 44531361882121) (lf 10066673686) (lf 44531361882121) (lf 44531361882121)) (lf 129207314800843) (lf 66528440148023) (lf 7600977387255553949740)) (node (node (lf 52231030431771) (lf 129749620178980) (lf 52231030431771) (lf 52231030431771)) (lf 118211795902611) (lf 3449251) (lf 9372063014101892137072)) (node (node (lf 20535738419) (lf 1062960570922008650) (lf 20535738419) (lf 20535738419)) (lf 122060489244874) (lf 3195219) (lf 1157554856941944858)) (node (lf 1564861) (lf 1925227) (lf 1144046259834699888) (lf 9127149576)))) (node (node (node (node (lf 565285) (lf 84671790792716) (lf 565285) (lf 565285)) (lf 1459212463857270853) (lf 132507057627309) (lf 900822190525055004)) (node (node (lf 118208171548823) (lf 16509747236) (lf 118208171548823) (lf 118208171548823)) (lf 130305886822541) (lf 113643749955257345633878072) (lf 1117004870257147980)) (node (node (lf 3020234789) (lf 1062958370958917668) (lf 3020234789) (lf 3020234789)) (lf 65426781003799) (lf 3440925) (lf 1157507577001721868)) (node (lf 3825639449) (lf 8523604047) (lf 3228003) (lf 141303619682346))) (node (node (node (lf 13624270987) (lf 882782497342308364) (lf 13624270987) (lf 13624270987)) (lf 117661570228418) (lf 139654084542638) (lf 837765198806106142)) (node (node (lf 7969822190145161576584) (lf 111063828348996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 113813078204559) (lf 68727329366077) (lf 1135039059975962736)) (node (node (lf 1417261) (lf 8187691050) (lf 1417261) (lf 1417261)) (lf 8120901719) (lf 3424565) (lf 1157552657113350158)) (node (lf 4094074909) (lf 761945) (lf 3408249) (lf 1062958374515998790))) (node (node (node (lf 43432789811215) (lf 882782500966400012) (lf 43432789811215) (lf 43432789811215)) (lf 128106595131529) (lf 68727329169461) (lf 981886984623177768)) (node (node (lf 51129237069837) (lf 909809596288811030) (lf 51129237069837) (lf 51129237069837)) (lf 16174948559) (lf 1056895) (lf 9372026965513663807564)) (node (node (lf 1564847) (lf 945866977925742642) (lf 1564847) (lf 1564847)) (lf 67626206978075) (lf 3408201) (lf 2105466)) (node (lf 17114325175) (lf 66528037642313) (lf 3506557) (lf 141302814425192))) (node (node (node (lf 82209907429036952849055752) (lf 129752439291926) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8634058123378647646346) (lf 136905775538391) (lf 9298086849239174463532)) (node (node (lf 105014032031887) (lf 107756703334436) (lf 105014032031887) (lf 105014032031887)) (lf 8929188018558074372242) (lf 3440913) (lf 141300398063649)) (node (lf 64325524299827) (lf 120410617757850) (lf 3342675) (lf 141300532297764)) (node (lf 2105535) (lf 8255266891) (lf 837756401773428752) (lf 115457848393736)))) (node (node (node (node (lf 40133852274697) (lf 107761535320076) (lf 40133852274697) (lf 40133852274697)) (lf 116561924366530) (lf 1080994218401956012) (lf 963872585308356636)) (node (node (lf 118209782145171) (lf 13288128554) (lf 118209782145171) (lf 118209782145171)) (lf 1062963875027648652) (lf 9445854497302006923448) (lf 1144027567533047886)) (node (node (lf 1491112) (lf 1107996566926999588) (lf 1491112) (lf 1491112)) (lf 119311441748167) (lf 3408159) (lf 141296639754252)) (node (lf 12416639145) (lf 14967070927) (lf 3211625) (lf 141302814277682))) (node (node (node (lf 24740957921293) (lf 1107962482066276364) (lf 24740957921293) (lf 24740957921293)) (lf 57729259986953) (lf 111225898279994892218925104) (lf 900822190659272734)) (node (node (lf 155037179543579) (lf 111063962566726) (lf 155037179543579) (lf 155037179543579)) (lf 14966972615) (lf 114852675792886373586534460) (lf 7600977402648716738632)) (node (node (lf 59926403964965) (lf 107760327360554) (lf 59926403964965) (lf 59926403964965)) (lf 8120901705) (lf 3375425) (lf 141296774627342)) (node (lf 8389107741) (lf 2105567) (lf 3506553) (lf 1157540566511796298))) (node (node (node (lf 113811198828687) (lf 9529753614) (lf 113811198828687) (lf 113811198828687)) (lf 8560262142083443753096) (lf 139104933028053) (lf 9298059825442386935848)) (node (node (lf 103364831715482) (lf 945840589646364698) (lf 103364831715482) (lf 103364831715482)) (lf 16174948553) (lf 2105599) (lf 9372026969911710318676)) (node (node (lf 7583703085) (lf 7748542345840383574084) (lf 7583703085) (lf 7583703085)) (lf 67626341195803) (lf 3244363) (lf 1098966829831716886)) (node (lf 516153) (lf 1621361843598065704) (lf 3408255) (lf 141303082860652))) (node (node (node (lf 7674638256168252833928) (lf 10335174682) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 59928551710789) (lf 136905775308983) (lf 9372062976718496792620)) (node (node (lf 8191210140627843104910) (lf 127550328553508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12544308438262711230546) (lf 3211543) (lf 10805583994)) (node (lf 134153036562613) (lf 6241869853) (lf 3424599) (lf 141303082745892)) (node (lf 1515681) (lf 15906726091) (lf 9372026932528314974224) (lf 74770146426888))))) (node (node (node (node (node (lf 1597587) (lf 74774978379784) (lf 1597587) (lf 1597587)) (lf 9445588753034933305504) (lf 62129722466349) (lf 837756402578735132)) (node (node (lf 1237015) (lf 409636) (lf 1237015) (lf 1237015)) (lf 100344827939109294114897932) (lf 1144050661371822262) (lf 981886985428484148)) (node (node (lf 270361) (lf 909834881834975268) (lf 270361) (lf 270361)) (lf 134154915848402) (lf 3490073) (lf 1157540562082611208)) (node (lf 11437512784544570728470) (lf 8389369885) (lf 3440993) (lf 17247387690))) (node (node (node (lf 109962438246537) (lf 135249326424076) (lf 109962438246537) (lf 109962438246537)) (lf 179225630408775) (lf 16174932143) (lf 1144016570403504156)) (node (node (lf 963870386419859607) (lf 13153894450) (lf 963870386419859607) (lf 963870386419859607)) (lf 12322848423588720590862) (lf 1702428837122228314) (lf 1135024766324801622)) (node (node (lf 12416524425) (lf 127551536955428) (lf 12416524425) (lf 12416524425)) (lf 135804653068487) (lf 3457327) (lf 1157554856002420748)) (node (lf 16711622825) (lf 14967038111) (lf 3482023) (lf 1157552660737228868))) (node (node (node (lf 112711552966797) (lf 76974001635340) (lf 112711552966797) (lf 112711552966797)) (lf 114912455614661) (lf 9445818463007429755056) (lf 981886983952089118)) (node (node (lf 102814874558603) (lf 14093860946) (lf 102814874558603) (lf 102814874558603)) (lf 5436448841) (lf 69827243728991) (lf 9298239987019668127816)) (node (node (lf 1062952877965025420) (lf 111058862293034) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16711885015) (lf 3522881) (lf 13154656324)) (node (lf 8523341879) (lf 1712289) (lf 3277179) (lf 1157560357721391178))) (node (node (node (lf 927837191354310794) (lf 78068144439310) (lf 927837191354310794) (lf 927837191354310794)) (lf 1486246157188972619) (lf 1135043461982617780) (lf 1135009372222488620)) (node (node (lf 52228882915351) (lf 108856349114404) (lf 52228882915351) (lf 52228882915351)) (lf 185823505580115) (lf 3285391) (lf 9372026973210245202010)) (node (node (lf 11879653521) (lf 1107993268660912196) (lf 11879653521) (lf 11879653521)) (lf 122610245066955) (lf 3457357) (lf 1157532866709061658)) (node (lf 466993) (lf 136355549880520) (lf 107214867234844) (lf 630578717978099720)))) (node (node (node (node (lf 565257) (lf 1107960283312078856) (lf 565257) (lf 565257)) (lf 1728707) (lf 130307900154029) (lf 837765198671888412)) (node (node (lf 47832447049751) (lf 14093533220) (lf 47832447049751) (lf 47832447049751)) (lf 112713566560397) (lf 66528306077753) (lf 1144016572148334646)) (node (node (lf 1319065) (lf 1107993268392067108) (lf 1319065) (lf 1319065)) (lf 65427317907539) (lf 3293467) (lf 141296371974152)) (node (lf 1107989974287310998) (lf 6376087583) (lf 3539297) (lf 141301337702442))) (node (node (node (lf 10403029131) (lf 882782497342259212) (lf 10403029131) (lf 10403029131)) (lf 963883583378350274) (lf 139654084772046) (lf 9372062967922403770396)) (node (node (lf 84628054252200188107210760) (lf 16509747250) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 14027448519) (lf 68727732084797) (lf 1135026965348057178)) (node (node (lf 1342130966160048171) (lf 134148606820388) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 9076798002144061571222) (lf 3277107) (lf 141296640409612)) (node (lf 12617998490) (lf 778333) (lf 3277173) (lf 141300398506052))) (node (node (node (lf 918828892453732493) (lf 8707745985290935238668) (lf 918828892453732493) (lf 918828892453732493)) (lf 119310502125705) (lf 135256306770130) (lf 1144016570537721886)) (node (node (lf 8043618172539944263818) (lf 945838390623109142) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 7583965201) (lf 14093889002893308837950) (lf 9298122895628379537484)) (node (node (lf 1360121175547961358) (lf 945863679390810162) (lf 1360121175547961358) (lf 1360121175547961358)) (lf 16711885001) (lf 3227975) (lf 17248911468)) (node (lf 12819325111) (lf 1925315) (lf 3416479) (lf 115459526443090))) (node (node (node (lf 44533509398537) (lf 10066739222) (lf 44533509398537) (lf 44533509398537)) (lf 8634058124478226456770) (lf 69826975031351) (lf 9298077842039919706156)) (node (node (lf 86441664369572614550798358) (lf 134148203560996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 133605361361107) (lf 3482023) (lf 9372081028500401651824)) (node (lf 20535754803) (lf 999919527894007962) (lf 3227987) (lf 17247322148)) (node (lf 1564857) (lf 8255283307) (lf 1135043458626453624) (lf 9127215112)))) (node (node (node (node (lf 1122313) (lf 9395535884) (lf 1122313) (lf 1122313)) (lf 117111747322053) (lf 139104127393965) (lf 918836589034569756)) (node (node (lf 118209782161559) (lf 999460) (lf 118209782161559) (lf 118209782161559)) (lf 1062963875027697860) (lf 136905775554793) (lf 1135019268766662732)) (node (node (lf 3557138469) (lf 108859839004708) (lf 3557138469) (lf 3557138469)) (lf 65427317907479) (lf 3473693) (lf 1157509776025010188)) (node (lf 8120639541) (lf 6375989279) (lf 3260771) (lf 141303753916458))) (node (node (node (lf 13624369291) (lf 945832893065019404) (lf 13624369291) (lf 13624369291)) (lf 1646665) (lf 139653681889454) (lf 837768497341038622)) (node (node (lf 972878685320454280) (lf 115461874925636) (lf 972878685320454280) (lf 972878685320454280)) (lf 14966972619) (lf 114852675792889672658419804) (lf 1144046259230720112)) (node (node (lf 26941055131685) (lf 909834881834975274) (lf 26941055131685) (lf 26941055131685)) (lf 5973401625) (lf 3424567) (lf 1157554856136638478)) (node (lf 8389107765) (lf 761937) (lf 3424633) (lf 1157554859894734918))) (node (node (node (lf 43433863553039) (lf 909804098730672140) (lf 43433863553039) (lf 43433863553039)) (lf 8560262142083443769540) (lf 1675407239156768852) (lf 1135009371954053160)) (node (node (lf 10478164998020239958042) (lf 84665214205978) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 14027448465) (lf 1056893) (lf 9298276018015710412876)) (node (node (lf 1433743) (lf 1107996566926999602) (lf 1433743) (lf 1433743)) (lf 67626341195859) (lf 3424585) (lf 82465788272662)) (node (lf 12819226783) (lf 66528037642281) (lf 3539325) (lf 1157559260491448428))) (node (node (node (lf 79724190736521) (lf 10067329046) (lf 79724190736521) (lf 79724190736521)) (lf 8634058124478159274122) (lf 136905775538359) (lf 9371873825534146887724)) (node (node (lf 122606218043535) (lf 108856349179940) (lf 122606218043535) (lf 122606218043535)) (lf 8929206034056095482002) (lf 3457297) (lf 141300800765985)) (node (lf 64324987412517) (lf 6241869909) (lf 3391829) (lf 141300800765988)) (node (lf 1548473) (lf 8255266859) (lf 9371720687753653223440) (lf 129751499767816)))) (node (node (node (node (lf 92919001391241) (lf 108861046964236) (lf 92919001391241) (lf 92919001391241)) (lf 1630279) (lf 1135037413930401964) (lf 981886983817871388)) (node (node (lf 118209782210711) (lf 13556596778) (lf 118209782210711) (lf 118209782210711)) (lf 1695823) (lf 9445854496202495295672) (lf 981901279482298452)) (node (node (lf 1491118) (lf 111058862293028) (lf 1491118) (lf 1491118)) (lf 135804250415303) (lf 3244331) (lf 882794047046451212)) (node (lf 12416639129) (lf 17114587355) (lf 3178861) (lf 17247977522))) (node (node (node (lf 42333143965709) (lf 76974001569804) (lf 42333143965709) (lf 42333143965709)) (lf 57730333745221) (lf 16175177961) (lf 918836589168787486)) (node (node (lf 155037179559963) (lf 13288554566) (lf 155037179559963) (lf 155037179559963)) (lf 13893165199) (lf 1153060609204256956) (lf 8855355999663247949896)) (node (node (lf 59926403964941) (lf 909835981346619434) (lf 59926403964941) (lf 59926403964941)) (lf 5973286937) (lf 3408193) (lf 10805788698)) (node (lf 12685107357) (lf 1826977) (lf 3539321) (lf 1044946175029739594))) (node (node (node (lf 783713206245908618) (lf 9529802766) (lf 783713206245908618) (lf 783713206245908618)) (lf 1663051) (lf 139104933028021) (lf 9371846801737359360040)) (node (node (lf 103364831715468) (lf 84670582915098) (lf 103364831715468) (lf 103364831715468)) (lf 14027399313) (lf 2105597) (lf 8855419057754612645974)) (node (node (lf 3288670225) (lf 909834885056249924) (lf 3288670225) (lf 3288670225)) (lf 67626072694859) (lf 3260747) (lf 1157560354231730198)) (node (lf 516145) (lf 136905372803273) (lf 3441023) (lf 1157560360539963508))) (node (node (node (lf 10403111059) (lf 107762474844186) (lf 10403111059) (lf 10403111059)) (lf 42336231399437) (lf 140204310421719) (lf 9372080991117006307372)) (node (node (lf 8191210140627843072142) (lf 129749620244516) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 119311307530437) (lf 3293463) (lf 1157502079175065608)) (node (lf 134153036562613) (lf 6241820749) (lf 3539287) (lf 135247849357345)) (node (lf 2105529) (lf 1925323) (lf 837755302798655512) (lf 74774978314248))))) (node (node (node (node (node (lf 13020315786) (lf 882780301943144456) (lf 13020315786) (lf 13020315786)) (lf 1614019) (lf 68726792233005) (lf 837761900136955932)) (node (node (lf 30238650343447) (lf 13153894436) (lf 30238650343447) (lf 30238650343447)) (lf 114912724082885) (lf 1144050111280234678) (lf 8855337974269622157364)) (node (node (lf 270353) (lf 1044942872669356068) (lf 270353) (lf 270353)) (lf 134154915848388) (lf 3522841) (lf 1157552656710696968)) (node (lf 12819292311) (lf 6376087639) (lf 3473761) (lf 141300398063658))) (node (node (node (lf 109962438312073) (lf 9396240396) (lf 109962438312073) (lf 109962438312073)) (lf 179226167279687) (lf 17114685647) (lf 8855401011470265925660)) (node (node (lf 963870386419851410) (lf 13288128562) (lf 963870386419851410) (lf 963870386419851410)) (lf 114912858300615) (lf 1702429936633856090) (lf 1144031965579558998)) (node (node (lf 15637881001) (lf 1108015258624950308) (lf 15637881001) (lf 15637881001)) (lf 135804116066455) (lf 3522863) (lf 1098966829160628236)) (node (lf 104466222637210) (lf 17114587343) (lf 3506545) (lf 1157554859760517188))) (node (node (node (lf 774704907479523466) (lf 7453367388276404027404) (lf 774704907479523466) (lf 774704907479523466)) (lf 119310502125765) (lf 16577896691) (lf 1080966175754420254)) (node (node (lf 120407194820755) (lf 82466190950422) (lf 120407194820755) (lf 120407194820755)) (lf 5436448785) (lf 69827243728959) (lf 9372026963314640552008)) (node (node (lf 1062952877965025420) (lf 115456908869674) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 14564368585) (lf 3547567) (lf 13557309514)) (node (lf 4228243487) (lf 1153043564894748832) (lf 3309947) (lf 141300801159242))) (node (node (node (lf 26939175854093) (lf 78073513148430) (lf 26939175854093) (lf 26939175854093)) (lf 120410416455883) (lf 2023543) (lf 1144016571477245996)) (node (node (lf 34636696870927) (lf 111055640805412) (lf 34636696870927) (lf 34636696870927)) (lf 185823505596499) (lf 3350935) (lf 9298276025712291807322)) (node (node (lf 16174686377) (lf 909835984567877702) (lf 16174686377) (lf 16174686377)) (lf 122610245001371) (lf 3490125) (lf 1157536165243994138)) (node (lf 1056825) (lf 136355549880488) (lf 107214867251230) (lf 78074452492296)))) (node (node (node (node (lf 303117) (lf 78074720927756) (lf 303117) (lf 303117)) (lf 1613893) (lf 139104396091597) (lf 837768497206820892)) (node (node (lf 1252047979033116695) (lf 15838576676) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 130305886871693) (lf 113643749955258445950812216) (lf 981894682412531784)) (node (node (lf 1319057) (lf 107760327360548) (lf 1319057) (lf 1319057)) (lf 65426781003847) (lf 3326235) (lf 10805673996)) (node (lf 3825655861) (lf 8523604055) (lf 3162467) (lf 141302814277674))) (node (node (node (lf 13624254603) (lf 76974001520652) (lf 13624254603) (lf 13624254603)) (lf 113263121064130) (lf 139654084772014) (lf 837761900271173662)) (node (node (lf 10330573028833030774792) (lf 999474) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 122609439695047) (lf 68727732019293) (lf 1144034164602814554)) (node (node (lf 163834346438699) (lf 135248118464548) (lf 163834346438699) (lf 163834346438699)) (lf 5973401685) (lf 3309875) (lf 141296773922830)) (node (lf 12752216218) (lf 778329) (lf 3211639) (lf 1157536168196784198))) (node (node (node (lf 1171471) (lf 9002893890470824935436) (lf 1171471) (lf 1171471)) (lf 128106595147913) (lf 2007157) (lf 8855419026968287068190)) (node (node (lf 8043618172539877081226) (lf 82471559659542) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 14027448525) (lf 1153061708849987774) (lf 8855419052257054507084)) (node (node (lf 11879702671) (lf 1107993268392067122) (lf 11879702671) (lf 11879702671)) (lf 14564270233) (lf 3293511) (lf 17248977012)) (node (lf 12819325103) (lf 16242262210) (lf 3441021) (lf 141301338030162))) (node (node (node (lf 82209907429036952849072140) (lf 107762206408726) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8043708269824413548682) (lf 1684412239320891446) (lf 9371864818334892130348)) (node (node (lf 86441664369572614550765582) (lf 135247849406500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 133605361377491) (lf 3514795) (lf 9372081032898448162936)) (node (lf 1482805) (lf 122060489244826) (lf 3277139) (lf 17247387684)) (node (lf 1564849) (lf 7315742795) (lf 837755302261784592) (lf 107761266884616)))) (node (node (node (node (lf 1677860873) (lf 9395585036) (lf 1677860873) (lf 1677860873)) (lf 112163609419970) (lf 1135039063399416012) (lf 927843788289327132)) (node (node (lf 100615985488019) (lf 409642) (lf 100615985488019) (lf 100615985488019)) (lf 936861435992506508) (lf 9445854497302812360888) (lf 981897980947415118)) (node (node (lf 12282355881) (lf 945866977925742628) (lf 12282355881) (lf 12282355881)) (lf 65426780905495) (lf 3490077) (lf 88520081571852)) (node (lf 3825541145) (lf 8523603999) (lf 3309923) (lf 17247977514))) (node (node (node (lf 1155085) (lf 1062926485121482764) (lf 1155085) (lf 1155085)) (lf 57729259987013) (lf 13577380161132188794928) (lf 837769596852682782)) (node (node (lf 1269787) (lf 135253084520516) (lf 1269787) (lf 1269787)) (lf 122609439694991) (lf 114852675792889672658288700) (lf 1135043458022473848)) (node (node (lf 33538124898341) (lf 945863679390810154) (lf 33538124898341) (lf 33538124898341)) (lf 8120901717) (lf 3506487) (lf 1157559254183215118)) (node (lf 4094009373) (lf 106390194915959185433296928) (lf 3449251) (lf 1157559257941311558))) (node (node (node (lf 96216999387275) (lf 8707809035685718540300) (lf 96216999387275) (lf 96216999387275)) (lf 7969930299079227113608) (lf 1675407239156768820) (lf 1144016571208810536)) (node (node (lf 85837127663781805736280076) (lf 84665751076890) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 14027432137) (lf 1056889) (lf 9372081008709192351820)) (node (node (lf 3288719377) (lf 111058862293042) (lf 3288719377) (lf 3288719377)) (lf 67626341195851) (lf 3490121) (lf 141297310842902)) (node (lf 17114325167) (lf 66527500509225) (lf 3359103) (lf 1157560360003092588))) (node (node (node (lf 7674638256168252850316) (lf 10335059994) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1679437) (lf 140204444672215) (lf 9372026947921477763116)) (node (node (lf 8191075032088930599054) (lf 111055640870948) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1744981) (lf 3490065) (lf 141303082745889)) (node (lf 11363716799950966136868) (lf 6241869901) (lf 3539285) (lf 141301337702436)) (node (lf 1548449) (lf 7181262891) (lf 981886983012565008) (lf 9127804936)))) (node (node (node (node (lf 110511187435657) (lf 111060070252556) (lf 110511187435657) (lf 110511187435657)) (lf 47834058006599) (lf 1135039063399170220) (lf 1080966175620202524)) (node (node (lf 819742003801809042) (lf 14093533226) (lf 819742003801809042) (lf 819742003801809042)) (lf 44535523139599) (lf 69827377979499) (lf 1080980471284629588)) (node (node (lf 1384489) (lf 1108000964973576228) (lf 1384489) (lf 1384489)) (lf 122609976631495) (lf 3260715) (lf 1157532865769537548)) (node (lf 16711622839) (lf 14967070879) (lf 3285391) (lf 1157533969039278148))) (node (node (node (lf 42334217707533) (lf 882782497342373900) (lf 42334217707533) (lf 42334217707533)) (lf 57729259970569) (lf 16175177937) (lf 927843788423544862)) (node (node (lf 87421711769747) (lf 115462277578826) (lf 87421711769747) (lf 87421711769747)) (lf 14966972559) (lf 140754468896956) (lf 9298077857433082495048)) (node (node (lf 59926403915789) (lf 108859839004714) (lf 59926403915789) (lf 59926403915789)) (lf 8120901657) (lf 3440961) (lf 1318948)) (node (lf 12684992669) (lf 2105561) (lf 3187075) (lf 1157552661139882058))) (node (node (node (lf 927828394321764490) (lf 9529868302) (lf 927828394321764490) (lf 927828394321764490)) (lf 12175328519692063703115) (lf 136905641074869) (lf 9372026945722454507560)) (node (node (lf 1302559) (lf 84670582964250) (lf 1302559) (lf 1302559)) (lf 1728595) (lf 2105593) (lf 9298239994716249522262)) (node (node (lf 7583703057) (lf 945863682075279428) (lf 7583703057) (lf 7583703057)) (lf 50033349713947) (lf 3293515) (lf 88520753365014)) (node (lf 1056831) (lf 136905372803241) (lf 3473791) (lf 141303619731572))) (node (node (node (lf 14161207443) (lf 111061009776666) (lf 14161207443) (lf 14161207443)) (lf 59928551710733) (lf 135805995245751) (lf 981886985025830958)) (node (node (lf 1318945) (lf 134148203626532) (lf 1318945) (lf 1318945)) (lf 134704470319301) (lf 3408153) (lf 1157503178686709768)) (node (lf 1499191) (lf 6241820701) (lf 3318163) (lf 141303753916452)) (node (lf 1450145) (lf 1941613) (lf 837756402310299672) (lf 882780298319118344))))) (node (node (node (node (node (lf 106505) (lf 909801899707416584) (lf 106505) (lf 106505)) (lf 1630403) (lf 13429788191944845393964) (lf 837764099160244252)) (node (node (lf 47830836387863) (lf 13288128548) (lf 47830836387863) (lf 47830836387863)) (lf 114912724082829) (lf 66528440393833) (lf 9372026952319524274228)) (node (node (lf 1319071) (lf 1062957271447273508) (lf 1319071) (lf 1319071)) (lf 1761367) (lf 3244315) (lf 1098966828892192776)) (node (lf 16577454263) (lf 6376087631) (lf 3490145) (lf 141300532297770))) (node (node (node (lf 900812294652559497) (lf 693631311247785996) (lf 900812294652559497) (lf 900812294652559497)) (lf 179226167328839) (lf 17114685615) (lf 8855419025868775440412)) (node (node (lf 10330428900450345598984) (lf 13556596786) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 14027448523) (lf 68727732084845) (lf 1080983769819512922)) (node (node (lf 15637749897) (lf 129750560243748) (lf 15637749897) (lf 15637749897)) (lf 9076798002144061571270) (lf 3195187) (lf 1157559254048997388)) (node (lf 12752224443) (lf 14966972575) (lf 3539313) (lf 1157559257807093828))) (node (node (node (lf 918820095555379338) (lf 7748515293456293724172) (lf 918820095555379338) (lf 918820095555379338)) (lf 128106595147973) (lf 16443662547) (lf 1116994972773449758)) (node (node (lf 8043492070650799079562) (lf 82466727821334) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 7583965257) (lf 115457138711704186634616894) (lf 9298276015816687157320)) (node (node (lf 1433647) (lf 135248118464554) (lf 1433647) (lf 1433647)) (lf 16711885013) (lf 3178821) (lf 17248698450)) (node (lf 8523341871) (lf 2900074) (lf 3375485) (lf 1157554860700041298))) (node (node (node (lf 26939175854089) (lf 10066624534) (lf 26939175854089) (lf 26939175854089)) (lf 129207314784459) (lf 69827109511255) (lf 7527172396562072010796)) (node (node (lf 52228882915343) (lf 115454224187428) (lf 52228882915343) (lf 52228882915343)) (lf 120410953392339) (lf 3416479) (lf 9372063002007264231514)) (node (node (lf 168228903354419) (lf 945866980610162762) (lf 168228903354419) (lf 168228903354419)) (lf 120410684874907) (lf 3359055) (lf 1157540563290570778)) (node (lf 96718788214909369626001440) (lf 131957033337000) (lf 119859855179866) (lf 9127100424)))) (node (node (node (node (lf 565261) (lf 82472767504396) (lf 565261) (lf 565261)) (lf 46734412161093) (lf 139104396091565) (lf 837769596718465052)) (node (node (lf 100615582834835) (lf 16375513124) (lf 100615582834835) (lf 100615582834835)) (lf 130306155323589) (lf 113643749955258445145505848) (lf 981896881435787340)) (node (node (lf 29140078370853) (lf 909835981346619428) (lf 29140078370853) (lf 29140078370853)) (lf 47834326425623) (lf 3391773) (lf 17248124940)) (node (lf 3825655833) (lf 6376054815) (lf 3195235) (lf 141303082745898))) (node (node (node (lf 10403045515) (lf 76969169731596) (lf 10403045515) (lf 10403045515)) (lf 117661167575234) (lf 131957100495022) (lf 837764099294461982)) (node (node (lf 972878685320454294) (lf 108864805060676) (lf 972878685320454294) (lf 972878685320454294)) (lf 13893198023) (lf 68727732019261) (lf 1117024661466447984)) (node (node (lf 163834346455083) (lf 111055640870954) (lf 163834346455083) (lf 163834346455083)) (lf 5973401673) (lf 3326259) (lf 141296773971982)) (node (lf 4094074925) (lf 778321) (lf 3252619) (lf 1157552660871446598))) (node (node (node (lf 25840603766799) (lf 9076680866765797359628) (lf 25840603766799) (lf 25840603766799)) (lf 114912455598217) (lf 68727597867061) (lf 9372026940224896368670)) (node (node (lf 33537051025421) (lf 909809593067323414) (lf 33537051025421) (lf 33537051025421)) (lf 14027448521) (lf 2105473) (lf 9150666036628746534988)) (node (node (lf 12819226767) (lf 107760327360562) (lf 12819226767) (lf 12819226767)) (lf 1794139) (lf 3342663) (lf 1319034)) (node (lf 12819292319) (lf 1908841) (lf 3473789) (lf 1157554862176436328))) (node (node (node (lf 82209907429036952849072136) (lf 111060741341206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8634004080183119200394) (lf 140204444672243) (lf 8855364991469339918380)) (node (node (lf 87421577519247) (lf 8187625508) (lf 87421577519247) (lf 87421577519247)) (lf 8929206034056162730178) (lf 3547567) (lf 88519813898248)) (node (lf 64325255864371) (lf 122060489179290) (lf 3293523) (lf 141300398063652)) (node (lf 1564833) (lf 7315742763) (lf 9371648630159615164432) (lf 111059801817096)))) (node (node (node (node (lf 22541666230281) (lf 9395650572) (lf 22541666230281) (lf 22541666230281)) (lf 116561655931074) (lf 1135039063399415980) (lf 954865386053599260)) (node (node (lf 118208171532435) (lf 13153894442) (lf 118208171532435) (lf 118208171532435)) (lf 1062963875027697804) (lf 9445854497302812229816) (lf 1135020368278290510)) (node (node (lf 1425576) (lf 1062960569982205988) (lf 1425576) (lf 1425576)) (lf 103367511432038939215151126) (lf 3359007) (lf 141296639705100)) (node (lf 8120639513) (lf 14967070935) (lf 3342691) (lf 141300800766002))) (node (node (node (lf 3020038157) (lf 1098955282677317644) (lf 3020038157) (lf 3020038157)) (lf 40136939708425) (lf 13577380161131920359472) (lf 7896026205547059920926)) (node (node (lf 50029859676187) (lf 13154336836) (lf 50029859676187) (lf 50029859676187)) (lf 13893197967) (lf 114852675792889672121417788) (lf 1144050657277231224)) (node (node (lf 24741897609229) (lf 1062957271447273514) (lf 24741897609229) (lf 24741897609229)) (lf 5973385241) (lf 3350935) (lf 88520216494094)) (node (lf 8389107757) (lf 1827025) (lf 3473785) (lf 141300532723782))) (node (node (node (lf 113811198713999) (lf 1062926486061547532) (lf 113811198713999) (lf 113811198713999)) (lf 8560262142083443769480) (lf 139104664576213) (lf 8855337967672552390696)) (node (node (lf 10478164998020239958028) (lf 909811792090529818) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14027432081) (lf 1056881) (lf 9372026966613175435342)) (node (node (lf 3288702993) (lf 115456908869682) (lf 3288702993) (lf 3288702993)) (lf 52232909840411) (lf 3195211) (lf 1062938032812687382)) (node (lf 17114325151) (lf 1621357445551554600) (lf 3383707) (lf 129753177604204))) (node (node (node (lf 7674638256168252850312) (lf 10335109146) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 51132458688581) (lf 140204444672183) (lf 9298276000423524368428)) (node (node (lf 8191210140627843104918) (lf 115454224252964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 64327135158341) (lf 3522833) (lf 134151224172660)) (node (lf 12617973941) (lf 8389369947) (lf 3359063) (lf 141302814277668)) (node (lf 2105533) (lf 1941739) (lf 1135009370343440400) (lf 675614713715015688)))) (node (node (node (node (lf 110512261177481) (lf 115458116829196) (lf 110512261177481) (lf 110512261177481)) (lf 1468220762757857351) (lf 17114734799) (lf 1116994972639232028)) (node (node (lf 963857191877664914) (lf 16509747242) (lf 963857191877664914) (lf 963857191877664914)) (lf 43435743043599) (lf 69827377979483) (lf 981902378993926230)) (node (node (lf 11879653513) (lf 115456908869668) (lf 11879653513) (lf 11879653513)) (lf 135804116164807) (lf 3309867) (lf 1157533965281181708)) (node (lf 16711622837) (lf 14967038159) (lf 3408241) (lf 1157536168062566468))) (node (node (node (lf 42334217805837) (lf 891789696731332620) (lf 42334217805837) (lf 42334217805837)) (lf 99135164195684672269221896) (lf 16175177905) (lf 954865386187816990)) (node (node (lf 102815008792731) (lf 135253487173706) (lf 102815008792731) (lf 102815008792731)) (lf 8191291231262545068174) (lf 140754468831420) (lf 9298122893429356281928)) (node (node (lf 103365905588364) (lf 945866977925742634) (lf 103365905588364) (lf 103365905588364)) (lf 14564384981) (lf 3473729) (lf 1318954)) (node (lf 16980091053) (lf 1777825) (lf 3219847) (lf 1157554860163170378))) (node (node (node (lf 927837190414786698) (lf 107761669537806) (lf 927837190414786698) (lf 927837190414786698)) (lf 1486246156383649867) (lf 1135043461982863572) (lf 918836590108311596)) (node (node (lf 17044242358287) (lf 3355787300) (lf 17044242358287) (lf 17044242358287)) (lf 1522266157846528083) (lf 2105585) (lf 9372026971011221946454)) (node (node (lf 11879702673) (lf 1062957272387125316) (lf 11879702673) (lf 11879702673)) (lf 67626072694811) (lf 3342667) (lf 141297579229210)) (node (lf 499769) (lf 132506789159081) (lf 3506559) (lf 141303753949302))) (node (node (node (lf 14161240211) (lf 129752707727386) (lf 14161240211) (lf 14161240211)) (lf 59928551661581) (lf 140204310192311) (lf 1135009372356706350)) (node (node (lf 270367) (lf 135247849472036) (lf 270367) (lf 270367)) (lf 134704738771141) (lf 3424537) (lf 1157532865501102088)) (node (lf 34638307680279) (lf 8389369933) (lf 3375457) (lf 10805526564)) (node (lf 2105521) (lf 68727060930637) (lf 981886983549435928) (lf 909801896485994504))))))
set_option maxRecDepth 524288 in
private def p16157 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x3b4010864f012202c2033c4d909be1374374801d06721b1419886df075a13f40608601032614ec28c84db0dd606e40808097099e1c4404880930c9e1a2c0e081e701da056c033865d00421bea00ec4d909ba137c374819309b61bac22784cf0b62123424884fd018218040b680d90e9a136c26e8463040207ec1de80b3002611942c0855109b2137c375838302021ba426783b91406083417e8747003a084c36283d5003617e416483b5047e0c2c10d83270dbd007626c84df0bd219b410a803b003a17e206cc0970e1d03060c98101067a02a204bc4db09b2137c37584dd0dd200d40d2860102060cf40cb80970a7a08040fb80d909b2137c2f480c10d65025e26d84d909be13744fb80970c9e069430081fb03e2020c04380850dbe1a2c0c5847d08c21d6a509c1030706196a4cbc103132d282626e84db05fa27a6223845e89ff01ec11ec02b000902f62da84fe812f08f426f84d90bd207ec0f88097017a062c04a8004817b08f426c84df0bd2001426c84df03e20ee41008097031203dc05a846509ba1ba40d28601032e0cf4081803509b61bac26780bd0c521d6c1c181b9089a03544f4848c812f136426e8097090611143adc4db09b2137c37584dd0dd207ec0fb81791411025e345823d09b2137c2f48097000914f631483830cb6280405444698a7a079a04bc4d909ba137c37483bd077208040f8875b08d21b7c04b832b00fe03da11ec201005208f23adc4d909be069430083bd0772282c03d807f0eb60cac50940bd840207dc05e80d89427022436f4a0994121a1a2d9c4df09b20f042d984309423040c0568071141f13fc2da84f0834b27b450784df09b201ec0d24a0f89be13642f480050056282a506c36f0dc5282e26c84df034b07dc0f881a50d65281e22781790d0d27b610081fb077a02ba281c5890a051e7601880048e0b137c26c81530859196e0dc80d68473113c4f64237846e1c143ce82390f450f5626f84d90cb60f441ea465b89be136432d86c493ab145c2bf45d7876a13ce27f85b50b0513ae27584f28a2f175c28b4997815a280406b45ad8b7e16b2368c4dd09b61364222848109061184183817d02da0b844cb8166847b00ac4ea42378e0a08f411b467b89be136c26c86d10cf61baa4fdc0790bf10f561ea865c93c71ea413c87c28cb70f4c32d46d58652120233dc4030cf51b4626f84d90da108de11b87ae8da30ffc202867484ab137c26e83c1077a09541f1466d93c6136426f86d109b61b54503840113f619b2504c44f0e99281e4f1874a940b094410a44f789be137409383e489df13bc27b421f843e25d41e34a0389ba136c1de846108c6111c1804175820205d22c6c58d078d25ae1e3896b04bd280628785cb09f9168627585a093ff07ec0fb89fd889a05ea4fdc1ff03ee0502382c7010dfe08d438249f98482083418249f783f607dc0bb49f580f600124f9c033000927c61b087b893df0574165843893db06cc25c49eb8b961722345c4d903ee07c4345450589de1412345c1a70d1527a64df85b08a8f0f1c2a385bd0b191de63c78723026e1de24f3c07f0009279601780cc93c7137c26d83f708291c7638e876893c30c844eb49df80fe2776017800493b704c44b649d987ba126a0dbc607036e18824ebc207046116ce1dc84d90b6527560f883b901f1030606180c100091c76015804884070ed426385d50afd032e08481bb0396080a064c0cb00020322132c205059e0e644e683c504ca0d1410c444389be0b64221471b8e361c7410149d389be110a4e8c265057d26be29d81e692db0f1c4b6812a8a4314844d78222939b0b3c4e683c4939f081410b49c99392079a4e6c245057d16ce15f83fb0859161e277858a89d313a42d945738b9615ca276c4ed0b0e0ed24e5c10901b115962c4856488d7063423581e70996272629c85d58bae175227cc5bf09f11e0648f835d123516be05d856b0a0f16bc283477f87c2126a38ac7170e2a080a298c77f0f02080a288c10b01620ef4101417581ae05d428885b50a61269617289a509f11d06284851d8b3a147239fc73f0e82080a4c3c987025902c608580b0938f08141e649c58ab215aa4e1c0bb0946142c2e2c57d0b89132e26884ca9383134c1c181e701ae14ec4dfc5cb0a1d26f60f385a10b4614fa271c0bb0a12138c2ad8262937715ac4dcc5af0b8108ae1028247045515de2eb85768acf175c2b3459b8b7a166a2c7c58f078d26de1dc820103e203141b6807d01ed15362be854c936b04bc272c4e50a4126ce1fa89b184c6261c09745578aae088a4d7c4e50a9d26b619080a49357137c26c842a93530c344d3c22705ca15262a489a58b7e15a22acc5af0ab1268e104828b0431268618382e4933f05a44cb82e28adf15f42b745938b260f1a4cec3c705c6164e2c9856d8b3a15b24cdc24707c52666172816b132f15bc2be852c931b0f1c4c6816a932b164c1e34993931a0f1a4c8c17302d125ae4b58558931f0f1c0b4898d8b26262e2ce852a92df25bc096498984ea260a4c0c98104c5261e28f89858afa15724c1c261130313842ac497f844e155e4b9855692fb137426c831f090125ee014807300bd0f2e1e58979805200124bbc3c7044e25d62c789738b7e15224b8c3c712da04ba28dc5af0a35138627085918b220f1a4b7c3c712db146c4b5c5af0b21) (q (ReplayFast.packedGroup 6 0x40c18540c1820203020bac1b102e9118608089c086f70cdc230431386f60c4a19ac4d3066908e626a82388afb040432d455589ba27622a2c4dd0efd124626a8490891f135424740d58202035206bc10101ad131e26884c689931344264448d89aa1232038c10500e101b6082806c8873135c21c40ad820602b2054c1030151029e08180a68157040c05544b589a612d225cc4d3097112ce26984b2896f134c25b443589ae10d2292c5450a4914de2c485548a5f14dc297450d8a6e1432285c57d0a1513ee2be84fa8ac7168c2b145238b46148a2bcc5b50af1154e2da85528a6716d429945618b9615822cac59d0b5514262ce85088b1716fc2cc45858b7a16a21e3c595078d0ed62c583b48b0716141da45818b060ed22bfc581076915062bf83b483cf15040f3453f8a7e079a07fc20512f103ae07f80ea80df041403743d587320f5214ac209052905b6082816c8d67135c4f74079821a01e203bc10d00ed0856102821480eb043403a426f841209ba07bc10701ed0866102821885e3082c17842ef84160bba352c3f504c108be103822e845b081c11642f384160bca135c20904d509ce10482728167042c05940af821602ba136c20904d909c610482708937137424d449989ba126224bc4dd092d125626e849481eb041c07a40f9820e03e2266c4d9099912fe26d84be897b136c25e44bb89b612ea2c3c205140914760b5851d0259150e0f383b50b0e150a351c35d04c514e629c81e68d33079c2a285428a5705ac097851d8a3a14aa34bc02900e60122118c20704611a2e03d80ef13c908c615d82308cf70c3433d425589ee0952343c48303121b5233dc35b134d19d618789768b8b0d3c4c0455d894a17142ae466386be0b9232ec7870f1a08d43c2465987a619622e1c59d0b85195632a87928c9f1edc32787de8cab1e2c18687868c9f0c343e646298c5227c43b3462986be0d6c3b2462387720dbc03f83688c13137c3534601869e0b922fcc70b001214c22f9c4db09b21a7c352849f0d4517be1f889808b830fc41b0826289c313842e045e986be1542180c30108bd17260a389708b6312944dd82e48b2f05f44c645518b260b9229ec49f136114ee3ed87c914121ea228cc597078d14564ed84168a23136c26c86950d32127c34b450f89b619b4349849f0d1d13f613c876289eb127c331409384b6024c1b084e689e7105413a896a8127024c3b444e78e5609f43ec447d87e2260a231c3c712ea088a230c101032a02b221bc45707990f5616689d0875b0b541e2436789ae10da06dc10901b50cd60dc84b686630fdc2194313841e0b0c14140ed876a2754076430b832e0cf41da84f301510a56016826c84cf137c26e899a847f11244be4201851600b402341a580fe08f20c9c58909e905b60ae82cb00d903ee222848081b304e43bb40c18706196c06084b881a7081c124821481831744058c5890a29025e22283cc8123188c32580b70d59021e1098298807f137c26d866d083a19ec01f4067937a10e2032c01d09ba136435b83d30ca900fe26c81ff03ee1c8c0a180650bde00fc2f94065807600f4304401d89be136410081f7012e007406d8628803b025c26c84df078208040ff806700f217e400e866d00761c3a00ec4d909ba137c37481f703f6136c375801d140e1d3400ec3c1012e019414a829707fa136426e84df0dd207fc0f881f703f6007404180670a2218040cb833d040201e42fc84db0dd606e41c18101099e0ef41dc844d141212e42e484e70b0216c4246846506561b7c18883130e421c0c03483b480cf136426f801300ce180426d86eb070606e404384dd0dd20cf404840938eca09f4389408780ca007404184df09b20ee410081f1016a03dc32780b71419019600e808309b6136426f86eb03720e0c26e86e9077a08040fd8a0b016a02c400980870db2019419a80918202065c0568a0101a5021e0588a0b09be136404886e30066007404384df09b2024a043c3670106137c26c85e9077a0ee410081fb03e226dc05783010c9e180404280870d161b7c0c5832908fa0f341248267042902c650584df09b202443718033003a020c04b85e9078208040ff81fb03ee07c403c85110bf2180405889b70c9e0214043868b0dbe062c23e83cd07f209a413381430dae0174336867b00a21cca058c4d909be282c01980938bd20012048ca0b0066007404184d909be17a41de83b9040207c4048838707160e1436b864f0dbe03ec15889e70651024650580b5003a020c04b84df09b20ef410081fb015e1c3c30084d909ba137c3748197067a136c37581b90706040404b84cf078208040ff80d30a1e139c27e8581015a0ed4009806913f5019e00e808313d901960578600803b136c26c84df0dd606e41c184dd0dd2133c0fd81f7003a139c2e4806507fa08e425c89fd0d0d019604b84df09b207fc0fd81f703e2051433a806500ce1c5409c871880cf019426c84df012e07dc0ff81450cea04ec09e876a80cb136426f801d09ce172426d86eb03720e0c26e86e9099e08e425c89ff0d0d007626c84df003a27dc343401d8a76146427e84db09b2137c37581b90202025c26e86e9099e0f0410081ff03260304300801d075a0cc419c86df0d8a27b404880930c9e1a2c0e081e701da013403a85f900ce137c26c83bd03f6076c0ad80650cba) (ReplayFast.packedGroup 6 0xf041dc86e10d9e188c1b782970cb60a4a05fc04309be137405f8a170d5d02fe13b8043003a127c1dc81f703e202fc05a836f0352182205fc233008609d413b823b042a0fac00e80bf0722030c00e89fb0f3d030e11d83cf0466010c13a8277042a007405f84c313c6129c26e84db077a09e43de87c1047e111418040bf847608cc13a8277042a03540758339058612b4267857f017e26fc06140eb8de209e437940d589fa1d92061c3b90466010c11d801d04ee127c25684af01860da425383cf09ba136c06a82790f7a1f04223845f05ce08ba06ac3b906d2007426f84dd09b613643cf87a704fa111c22f80d505ce1204312846713c5030e13a84df0c4e085406a827f04fa1e7a05fc23b04ee12b419c84cf0586150428b84ed04ea129c021801d093e08cc26f83bd07720b1c06183690c12085405f89e30c9a131423380eb0db6020c19540c3841601fc10780c30009083e13a823b04ee129c021801d093e08cc26f84dd09b6182410a89e308ce1a8417682e708be1a7410787a6858f16e42ef801d08ca12340ec84ca84ef136c26f804304ed08ee02184df09b608ec13bca170d6108ee20b87bf008600743c7823587e2137c26c89fb02b3146414d84e50625010e021823304ee105c229878f0dea0fc416384cf078e26142c2827506fe0cbc0ac84350b4a08d43d982150f4a08ec27683550d8908d61198417046a101a2c2c3f10acb0f1c4c2851909ca151a229c3d10802129c1ff8453093e0d4c0fb81f1034e105c26e83c107721a4450c829314120da2229c1f703e2069c35b4353865e1e4213bc04307e20f44119841709ba136c1e083b906a609dc20186d30526273c22983690dca0d6c28c859109ca15642a3878a88a70bd41e0841709b61374369829307e2282428c858d0b221614272855908a61e442a3c3f109be136412f83cb85360c4e4e0843084ef137426d83d10bd6010c1f88233082e13642a3859b04ee1f5411f84490f660f342408235060e1e944e782e9042a0f2c13a87470e6509de11983d10086166c01a854706a6056426e84db09b21bb41f882c7082e0f042618995086a16542d282770da60a4c4e78a0905ea114c3e942778aca105c37a84cf0626114c3e98a090f4a08ec13b84ec8b37105c26e84db07820a5c391859b0da5101e10a87a486a70d4c203459b842a09ec3d24547882e137426d83b90f8e0da41ad86e4880f105c197878e86a70fc41a98977080d0d4e13a8279042a1e14197c3f112dd010e50684170f7e0fac37983d1058e08cc26e84d9099e0f041dc859b080212b425784a707fe151c3e086790cda28244ca89cf052e1ee41b4856d05ea00d402186e70c560d7c1a980d505c226fc197857e8b37105c3df83eb046616342cd821504ea101c20b87bf0ee604e43c44547882e1efc1f5849f094e1f0450487b9132a15b43e489ce8a2b0fd429542e787720b9c1b444f38f9a1b443cd441d89ba136c222845f05ea1e2c36887828423151c10843d387ea0f4a20bc4f3082e27c40a384df09b61e541fa85910a3604ac098841d04ea25ac14d84df09b227ba20bc4f3082e1f12279c4f307e627c40a384df09b60fdc28a43d38f52097a032c06509be137426d8a1b093e1ac435a83d30ca5286e3048a1907a6194250cc4dd0d511ade26e84d90d6d285e0fb81f1034d13ce26f84d907ee10ac14d84170f120fc426f84db09e528561118786941b1e7c008877294170fdc1e64a078e2a089a502c4df09b20abc2154095812a03da501c29b12f528064f5857e8f2f26343cb499386b626623b7c35b05c915461ad855082cf264c0b346ff8ede002437f476d82d61db24ffc20d002226f24fec58f0b160f622abc55704bd27ee24f89808f7b1ef43d682350f3d27de1fc802d051a09ba20bc3f909be136c0ff81f7082e1054146813e93e3137c26c83f7085927be1fb842a93db0fe41374105820a160c2c084eb017a01bc0f180ac83a7074c07c41a18042068405949e7828e1baa2cbc1470b2d27964f589ae93bf04ec4b745978b2e046a4edc18102d5069610581a493b3082c4ef4455890e11524b6c13b12d927562c883c70ab215342d542d185a208b24e4c9c909911ba61ae8591078e15642b786e893a308cc183822e8f531ea42af46c58d8a098a4e0c147025d26f63f3800b11090aae155877e804b049c01249bb833a125a2d5c29f0b5526de00888b28b5716ac11149b1830226324bfc1a3092d25f613a821892ef166c2c6497585fa0862092c125022d1f7e13189c505c5048609081168dbf0d7436f47db84a2273a3e4c2f505c51ea6272812a8eff090c1164777848e08b23b3c23304411d8e14d80dd00c51d6e4e7833f07891d3613a82f5043116fe2df83c68e8f0a7c4bf825e8e430bd411287158a920b82389c0ef00b51c4608d811701e21c3e0cc818a8e170a6c4b546fb85a21bea381c2f711091bee0b289d28dd705f408d46e98b12098c371c3070536275a36fc263138a162236cc35d0b12271435246d782a6045a36ac35d0b1215ac4cc851b02fa04bc0a3811a8d8b0a6c116465b805616b6102800488db121c2c785ad08d9172e27685de8b7f15bc17045bd8b2616222dac02f13e916ae12f82330b5309d410a45a3840e13fa2cec35d04c616660b5852f0abd16261ae82e488d710d4185c5a10b05040e0e1846a8203))) (q (q (ReplayFast.packedGroup 6 0x45606c804306260fc407585910ab2098c14d89d705ce25f207dc29b1342275a06cc4d9142e036435640eb88fa0c4a06cc31307e2164411a89b90945024e4dc851b025a1014251404381d6036402183c10772045415f841703fe07dc12a8141040a03fc4ee841707820a5c18983b903ee07c40d4836f0cbe024c33040eb808607fc0fd81f703e213dc2fc8a170c4607dc0ff84170282036426d84d90cc213d433240d98086045406c825501d607fc0fd81f703e21cfa075c41701d60f041dc82bf0e0a054c08d80fb142e08dc0be83c907d20a6c18984dd09b207ec0f8818b090209fc174821904ea097c2ad874b131604e43b642378c46000c26e84d909fe01f404c81890c5217cc11d86ad08ce1aa206cc04307820ee408a82bf082e095407f80ea8087045406c804307820ee415f83130f1a0fd40a9811b02fa1e3428e8798822b045406c8277046e0b0c02187d10c46285c2884237882e010c3e7878d06260f041de81ff03ee0a4c12987a304f219a41e986b90286051c11b897b0b650b0e13b80d9082e010c3e7878d0626137c26d83c103fe07dc0a086710cde0ffc33483d3052e051c07f85b284ef010c3d7831309be136414f843102a61cc206cc04301b21e3208ac4df09ba0f8c11983e50626136427b84311356051c0a9811507d20f2424182770f0e0b0c3974277878207fc03b81f7082e050418982df01d603ec11d832702721ecc399829f04ee0bb413a871c864f0c4c3b883270cf60bb43ba81a50ebd0b7e0fb81ff082e050418982df06521bf414f870085bf105c26f84db09b20f4c33786730ce20ffc16f432986260024193c771053e1cb211dc41704750c4e189811b02fa105c3df878907de1e5a189c789028e105c3df83ef12e10c0625384e109450bb61b089b285d71da40d287c684f707fc0fd81f703e209ec13e871b04f209ee20b87a504f61c8a16fc53d0fb10b1e274858084ff137426c83bd07721a1a06cc41701b21f3a11dc7d502721df2044c6410c6a02242fe421f893e192a107c02d00090566016828b04dd04ae20184010d2502fe1f9898c809305040224043803a0f3c26f84d9017e05dc1f681590086083c10f8431028e08ec13a804904fe1e5439c829f0446152c28d80fb025509fe1f6827f05870a7c231427f8e5e0cbc09c872c8477136426f8431028e0fb411d827712e21cba13bc29f0aad08ee26c84df02a610c210fc20f0086056405f817707da00741e783c107720a6c15f804904ea155a024c029082e0f041de81ff03ee085412b807302820122107c177017e1e1c3db832f02721dc2021c04302ee02fc00e841707820a5c10f829b041e0fb42ab827d0e5609f438c84170475087e20b84df09b210c40a3821f04fa139c38c823b81d60cba10fc3ed043e25c438c421f87da087c253896d0f29087e0ff81f7082e050c26d80eb0cd5083e0ff81f7082e050c26d87870e3e1edc09d827d094e19aa021c0bf02ee0fb4021820f079e0f041de821f04ae02fc021815902ee0fb413a827d0e4e1ed42c8858f0ab225cc2d58735005201cc024813106a61f7210fc04302b202fc0bb83ed0b52083e3c885910a3615642a387dc82b302fc0bb801d0782105c14983bd079e094c0ac8279041e1e141f6896e841f137c26d820e82b3105c0ff81f702b208ea0bbc4170e95010e20b874b017e00741e7841707820ef40ff81f7008605dc10f82930f0a094c13c823b8282199a10fc78709ba136c504878b043e107422f86550e4105de02183cf09ba136c1e083bd077205dc1298a09043e117c109841d064e195411d840108061b2a11dc4df09ba136c26c84810caa1b7420286c8843f0ef41dc81f703e2111419386550f2a0da40d385f282ef010c05f83ed003a105c1e0821f1412085414b8177023a08ec1eb858b0b1d08ee10f8205080208ec27f878b0f0e136c1de83b90eaa0ca418786be84771e2c26d83b906d61d841ae86c082ef137426d81770802196436341778ed6137c0fd81f70cae043c0bb8684843f105c1e082930f0a09e40ac420f88061014361415989be136c35d84010d79010e05f804307da137c26c815907da137c26d81f703e2069c4b58403080a1ac2061c4df09b20f242c8851b138210b2021c0bf07da137c26c80430792164428d812b028e10b2021c0bf018628241f685910a3604ac0a383ed09be1364197843100861c2a061c4dd09b6117c17a80bf07da007426f84d90b22163c197851b12e604ac0a3843105361edc4b582210086030c32740bf882e1efc3c483ef017e0a6c26f84d90862164428d81470f12105c3df83ef025d02fe00e80be827b119c10f40bf8f12105c3df83ef08c61eb200ec01d04661f1405f8795082e1f641f684df09b216444b5851b079502fe20b80bf0fb103ee20b81ff03f607dc0f887d90a6204e43ca40eb8ef203ac3b5813b0e2d03ae09c813d0e31030e50484f2817f09d410a80438f8a09e43d5401d8466105c26f84dd09b60f041dc8043003a08ec1f58277093e129c05f80c301d60a4c366836901f6260c4f487c081f7137c1e0841705260ee43668369003a137426c82eb05ce1204364846713061f0a075c9cf041e03ac4ca856d05ea083450480fb060e0b7c4c187b881f7007426f84dd09b21b6c23380fb05c614ea107c3b906d22824075c9830f81030e20b84df09ba) (ReplayFast.packedGroup 6 0x42c05181f5097e043407e8109078607f432185f50d56186c2ff869f0d12134c1c181b901160ccc1c7818f03821d5c25387590926274c353815d0596150a035c3bb03de133423281f5097e041c07e810b06a20d7c1ac82c701aa134c03580b705a2022432083330b0215e418b406b89a6041c08580a3021a03f408486030bda183c30c8085031e070419983170eae15ec2bb84af0a0a14e42a0806b015504160328105077607bc2668465021a04241bf81dd027a0b4405b85ed05960b0430e841f0c2904f6163833d032e07d425f80d509a60d641a8810d01fa04241e181fd027a13b41e785b913a612342558543065a02dc2f6815d0c390cb608681070be2057432241dd83ea12fc06a82c7077607bc2668465065a07721bfc1070212191c05b861e81ab041c08480d4865b043408482d1016e07142f6860b0596108430e42d1821a041c2f882cb0582191420f863c858f041c084810b0bf602dc2fe41dd83b607640ee835906a2041c07e8109078607f419e813d09da0f3c2dc85a513a6123425384350c8a02dc30e4105877607bc03284cd08ca07d425f810d020e03f41e181fd021604144e982d10c8617d435585ff0d521a9c26981b9032e0cf40ae82cb058e141434c80e101510b46084861a858f16ec2d3848d094e10d2082c3bb03de0194266846503ea12fc1e78104827b13540cb833d058e123a082c10d020e03f4084810b0c8617d4355861b0bfe1aa42698383032e0cf424785b70b72168416886a7083e1a541c982c109d901960fa84bf021a041c08483c303fa042c04884d106aa190c2fa86ab0c3617fc1ca8383027a05740ad81550d4e194403289d307ba0f7c21186a90d1a1a5419e801905920144082413d8212186c0fa84bf0d560e0c0dc81070c860e540e4810b0bfe04342fa84d101fa0f0c0fe832d03ce1a642f085bb099611941bf86a713a60f3c09e86a907b61a34164833b0a8504f6084861b03ea12fc3558383093a041c3218395021617fc08685f509a203f4233833d0d3e13b424882c90582129c346813d0d2a08a43d8437f81fa1a642d3810b0bfe04342fa83bf03f20b2c1688543079e0cf424c86a8865b041c32183950392042c2ff810d0bea13441df81f901fa06540c781970322194434486a90d060dac35382cb06fe12640cf846508f21a6c265869f065a172a1bfc3cf07c20d9c34685a5067613b21b5c3c303fa0f744e94355820e042424f80d581aa1922149c28b02b209c414980eb042901260fe81f50212043402443538e06223a04dc09b074603da0cfc19f08ba126a17fc2ff01b10d3614482708673062411d432f845e0b3c4eb432b8cc60d7c2d7427d827609f41734329849208ba193c3a90999085e4e782d5042d09b6145826c86270fec13942eb82820e6413842e9848e0f9a173c6a507ea261a172c0a9017a11a2170c1b909690b7e126822c85a3057416583668587065c19e80ab141e01ba15fc35f05c50ac61a2833f045d0a5e1b8836f07320c744eb429380620ac4137427f93ae050c218427b88860b444e94185830a046a13bc30f05c1099e1d281d109990586215843302c2274a10bc39701b20d0419f8216842308b44eb8397042109961d181d284bf0d6c3ef4255940212d211fc50d0abd08ee0a9811a84070d6c10141a1869a068211bc30d0dbd08d61b782f28447049c08b4211868203ea101c263138a0b920ffc24501b107ee1d383a9086507de18789a683e30e8c07a41bd885a10cc37d8116835b00a40398697008e06f44e541ab88f226ea0d1c1a30a89050e1d0814282ef018402f83a30136073c01780f68287074423f84cc82830a244f6412b864a275a08ac2910429043e21d842e803b00743ad40fb803a0eb2075c01d04c9032e00e80ca81b700744e640d9803a0f12069c1ab03d206b2061c0df030218da00ec0d30792137c26c842d028e00744d5829b140a1d4420b84dd01860f8c11980d90f1e1ecc1f98521025d03663a883eb09be137406183e30466034c1e484d9085a051c2c7859112e6146c097801d01a60f244d5829b140a2852061c01d01a60f244d5829b140a1d440bb83eb01861dac3c3858f12e6088c119865d042a0a2c0068718818705dc3a883eb0186034a06ac0b70c41034e00e807984120fec1e640658cfe1a0424f867c80870e540e48202807f1754264401d8ea2137426f801d07c6010c12682670dfe007426e84df07c6010c12689fe803b105c01f878f00f200fc0328749003a0c4c1f884dd09b61e44504844708be1e1417a8279042101e601f804300ca08fc3a4801d06260fc42538793090e163c4ca858b0b2a0f6422a841709ba136c0ff81f702821dac087867680cb00fc20b878f007e0c4c1f8878b06b6010c189899d05ea019413a827904321e12032c5910ab226542b680fb04b900fe3a4831301b20d6c1a78361003a0fc406a85910b1e146c2ac858b025a00fc50b8065023a0f5c03c84030a8d01e620b82ea807f036420b83c1052e010c06980eb03fe01e40fb8143022a036c01f411583ee105c1e0829703e2127c0d3841709be136c2fb86b1007a04ac39140eb83ee0d3c0f881a70a1d035618983f101aa09ec2b240d58782105c14980d9069e0c4c1b0835b142e143c07581a501aa1da2075c4170f8e09e43d040d986260ee406c836f06d203ac08a81a504f5)) (q (ReplayFast.packedGroup 6 0x1aac20786a7058604342fa82cb021617fc02183fd077e01c45088193066e0cf42d2869b0d5210e41e7819e858704342fa810b002a17fa146c4b9058a2802033c15d0596019a140c40d06a902b6165830b0d65021e162803b0afe15841404069820e04240358043007e02dc2f281fd01220e24268810d0be20de4163844d01fa116422d863f00d218ca01fc06b058e010c22683fd021a041c07e81090bc617b430181fd07160244268803f08b2116c30b860d06e601a619b81910e9e0d841af874505f20fe404385750ae61c34282857f00d202b201fc1070212180c0e4838b01aa0d541bb84b3007e171a10fc1dd043d08a600b819500e2033c34c421f877e07e424c843b008507f61dd81ef099a07761fb8096838701ac08381090d1218d405b860e836700b4138414587ee10ec2164101856e0c4a076c15d086903962d0843481c70574165846a81930fe4043c02d051a09c2035c1070212032439d40438212041c06480430e7501961ad898280c3087c321404380860194086810701fa04240fa82c700c2180c2f883a900d60dfc0cb8087075e0b2c16086450c7a107c21184bf012218c406a81c702aa06e44e4408780860b1c035837f067a03f4083810900c2180c1bc83a9010e02441c480e2810f0ea402182c700d60dfc19e810702120184301837901fa021c071c3b5032e04342f880150117141405640878086041c03085e5077607bc1c283870c8218f421284cd08f60f32042c10704520abc31c83d10f7501ae1d4810700c2010c084808b010a01ac1c283890c820e8c0484085820e0184084860300860b1c1df81f9066e0ccc19d863f0c8218e41d18091010a0cb404380e30932126c0cf847908b218cc31a80d5036606440e1846081c7021419681070c8a022c08685f1079e0f84316801700e2064c2d28366810f041c08685f10212180c1e180350076021c31d4085878607f4042408b820e04342f883c303fa0b2c16486450c7202161ed89d280d7010c083810900c2180c1bc810d0be20b1c07e83c303fa13b42bf83b50ba226fc282806b0c8a274c1b583db0c5a18e40ca813c80d7010c083810900c2180c1bc82c700ca07d4035844d0976035419a84010c5e041c084860303ea07f40a2857c80d7041c08685f10212180c0fa82e10c9212ec22d863303220772030c10d0212010c05b85ed00d61874165815d020e018404884d101c60e2c1638065077e07e407e81f5099217742ef85a106ce0f3c25f80d506ee13b419e837f093611342ec89eb0bbe03f40848377096a13b40d983370c1a117430b406b820e0424030809109a2038c0868043016e17b41c582c700ca0f0c0fe810b13a60f3c08084c901aa176c2ef85e106ee1f5c274806b06fe0dac1ed808b0c0901ae08681090bda03f40cb833d092213b425882c10d3218540aa84230c1501860868109008602dc2f68065020e01ac30e8421083e182c030804f0e6d01ae0848043016e0b1c032810702160214072837f062e0e8c035860e81cb043408480b70bda182c02782cb02ba135c1c582c701fa0cf407283b509de005403740e5821207d41bb84bf0c4102160718043021a042405b85ed0596135c1c582c701fa109c214861500a20b0c072837f062e0e8c3078619010a0ccc07640e5867a0392161c1090bc607d41bb83730c42185c21b84ba81cb043408485ed0596057426b83bf01fa0f0c2768541076a16942b384ef06ce0a8c03783cf07a2086c00982570c21038e0868109008602dc2f682c7020e076c0e480e501c207140e080910c16183c21083170c3a0dfc16580150585010e08381090c86038c353804302db07240e28091084219f2021c1090c36041c32180e30d4e040435581b90706042c2ff80430d520cf40cb83a9021a17d403280fd02da02441ca84c90bbe178427686990582055412ac695084619f20b6c10d0bea041c32180fd0842107c33e869502aa0e4c1608542820307d425f40e3821617fc02186a90752042430d810d0bea041c32180fd03ea03a425f86aa8153038c165815d0a86079c06881930a0605b406f80a881c7057407140e982ba0cf40cb81b90202038e07480e305c904060dc83830596057419e81970a86038408040438752042c2ff81090c3604342fa81070c8601941df81f901fa07d41c783a5032a063c0c886510d121a0c1b583170d4e0244165839504aa12ec24b81a30d56119434683830676010a12ac10b0bfe042430d80fd089a117422d869b0d560df419b82548753019437c43a5877a0e3c1d2810b0bfe042430d810d0bea01941df81f901fa07d40fe81e7135e064c28183ad13d61a341dc8651002e0dec34d83a90976126c35583db07060cd435382cb080201c43308145806a05121dcc3bd071e0e9408685f500ca0dac1dc82cb0d4d0ef60838643021207240e08091062e1a221c7c1090c3607d40d881b90d060e3c35543b9821617fc084861b021a17d40838643077e03f40f389af0a0627ac1d6868d03460ea434d837d066e150c07180a8875b140c19d813c8753113422c86ab070612d21d2c10d0bea056c0ae865106d61a9a1d1c3bb03de11d42664391862e02421c7c45b09750c5e1dd81ef08ee13320eec015015904f600c80ac820b004c12b408b804e005c384406b814602143ae4065877607bc03284cd020a11dc23a806b020e) (ReplayFast.packedGroup 6 0x184a044c01702b6021603683b509de01ba029c10d021217b41fe80fd07660b143098411081a06dc06a86990ba612da01fc107021a17c40218053065a055c0aa862f0c62104431d82c5084200fa029c051020e04243018379021a17c4013806b058e065c26a804307fa03f4029809100d200fc16282cb058218ec322863d08221034211862f01aa18c40da84b7038e279201fc06b00a2041c084809100d20e243018379004e0b1c19e84d500860ff407e81f509da174401f406983ea12f41aa406181160ed2029c051020e04243018379021a17c4013806b058e065c19e84d500860ff407e806100a60f3c21d80ad0c89014e083810d0be20efc07e83c300d2191420f82d1084218f42a083b50c62159c282808b00a60a8c09e80130436095c31c406987fa03f40714061820e01ac02882c7004e010c1fe83af06ae0e1c1c2863d0c82018420f8645020e04342f88197067a0efc1e1808501da16942d383ad0116041431c4061820e0ebc1fe83cf00c210e421d864480c3041c1ac81090c060de41fe81f50b3e27ac01fc335097a0352013c05100d6010c1fe83bf03f2043408380fd0212042c01380b706f217c42fe864700c201a40d1849b0aaa18e41e7803f0c8a0cec26b86b30b4a0eb4276818f07120e440e1406980a201ac01380b7020e191c2f2837900860ff4084844d03fa01a404880d507120d540dc84b90b8e175404481db09910226226802700d6014405b81070c8e01a406a81b906f2010c1fe84b90b9e16842e385d5021217940fe809106aa0e24030810d0be20efc0fc808903b2131c2328499079e0f7401f84390c890226226802700d6014405b81070c8e01a406a81b906f2010c1fe84b90ba2018408385e5021617f408685f1077e07e41d6863907c202a2030c05100d6009c05b81070c8e179402181090c5a01840fe806901220d543a7406180d60144013810b020e02dc2fe810d0be2005c0ad86470bca010c1fe83bf03f2125c24d803f014e01c401c803b0c5e18ec209840b079a0354237847308e2018404480a30eb9029e083810d0be207e41df849b007e0f3c08585fd002e056c2788193017a154c2d2837b087218fc32283db0c720cec4fc403f85960b2432283db0c71009e028806b00860ff41df81f9021a04241bf803f0936030416385ed014e009c16582c90c3a0f6c3084027821a04242f68605002e056c013806e814f043408485ed0c0a005c0ca81070c0607e41df849b079e0ff406f843b0c3a1acc2d28503014d033e0bd860c804f043408485ed0c0a005c0ad81070c060e2c0fc83bf09360f3c07e810b09e2064c27785530b4a10e430e83db004e1844377833b04820ed41068373060a185a060c06b00a20dfc0fc83bf007e126c1e7804307fa03040d1810d02120b1c2f6861d0c22057416586b3067600642d281930a6e01c40078240818301441df81f90212187c01f855480a30424028861a8153077424c406d81be039c2eb80aa80cf107c048405180d6010c086810701fa042408585e70c8617fc2fa80cf0182019c35484d5067a03940fe8091039202a435380510d2a108c33e8155009e14fc291814a80a303f403581070c8604342fa810b0bfe019c35484d5067a03040678109008603942f381fd0122072405486a7072a05e41fe82c100a201b40ab8661081e1aac1c184ed0ba212e2036c53f0a8613ac068806c81cb042c2ff80670d52135408685f5020e190c03580fd03ea039435380e903bd0396083864300d604240b680670d5213540608179019e04342fa804307fa03f408480e50d3206c42e9866100721c94025840d0d560e0c25c40e5821617fc03386a9067a13540bc80cf021a17d4083864300d6010c1fe80fd0212055c0aa86610cfa039420884210d561a3c048838309720b141ca8a0080cf03040bc80cf021a17d408585ff00d6010c1fe83bf03f203f41de81910dee126c1e780670d4e15541ed8651004e005c383419180d60ef40608179019e04342fa810b0bfe041c32185e700860ff407e810903fa024426881910d4e0574054869907620cdc2e9869b0972116435541918086179c10f40c182f2033c08685f5021617fc083864300d6010c1fe80fd021207940c781970322070c3548683062e02441ca819f08b61174355869b07060cdc25c80c10ba200e401d84ed0cc21a3c16584110d4d067e08585ff032e1aa40ca865103c60efc0fc81f50aaa1a9c25e819f0d5505e60fa844d02f2077e25e86aa82f3077c0bc86a883bf113408685f503be19840ab819f0d4e134c067810b0bfe01ac1df81f901fa126c1de855507b619443468195075a079a0bcc44d03f207d40bc41df889a04342fa83bf03f207d407286ab0362056c0ae86510d4e15543548179889e05e20d8c0e50d5604342fa81070c86010c0cf86a708221a3c162803b036213ac036804f00a209520d8c10d0bea010c07286ab033e1a9c208868f0076042c2ff8513142505e60bc8682833f0e0c26980cf021a17d408585ff020e190c035804307fa0efc0fc80fd021203a416586a909360ef41e786b30b4a169c2d081930d3208a40c786510386068c18b868d01220cec1ca858281cb033c08685f50086103c20986a70d1e00ec1c080e50a26035a072c10d0bea0b2c0ae804307fa0392067c06b0086077c0f081b5019e06c40dc86610d06)))) (q (q (ReplayFast.packedGroup 6 0x3ee1f886e881d30fc4450406f817e224a001c06f00060044074401f803e10ec09540e991220c440c0821f1326224a037c06f0022085a037c06f03c2084c0db4039807224fc1f8894480730fcc1fa8966800700e404181d70005024e06f80ba8007000c02cc0110385000e02c80030022024c00880b191260fc4444400380220164001809393fe079c39e80b08007000c00880930536224c12f81e08127024c4eb40038022000c02c83cd088a03a2058c001016208b44eb826f064603ea058c2a5055a036202cc01107ee05dc4464039802207240078011000601641e68445007101be008810680731194083888f05ee224c1af806f057e07940b8816f0ad615c428389b90a5e02e40b581c1030614d429980b10bb6035c01c83ab0996128202cc05903ae05dc1fb810284730d6c4d9405980f601620bbc01102ed05ce0c4808082cf05cc0b3423187de08a609c851c844f0b7c1268127022e108c1f341c3838623620f1c36104c105de0f183eb02ee00043a780a8843f000439e80a91111085e000873d0151078e44181d381222202095c2bb02a609fc11d40918a3213940f140598122005402c812b074e074a054c3fb01510166095809100b20052109c3f506ba1b5418389d7053601844f389b2814700440e4409183120c9404881190342028a108c00f102907fe18f823083fb0fd444041f98d4a08fc05d416d82da05aa0bbc3ed03f1042e2918512803f08c415d815304761b5c00f810b02ed007e11882bb02a608ec36b8177003e08b20fcc3ef1135079e18d824b045d07962d782e283c7165c09741e1802222220efc31b045d0776008886c83b7067424d41d990da01f445941d7816a02020e6c1470ec50726433807d1115070e03f888a837321f403d886e836f004444041b5801e20420d8c00f103905ee008817a8357003c40f415b81be056a07bc3a701ed068e0068816833f003440c4199801a20f20cbc00d110906560088866832703542a482768323209400788b6831f0d7c1f5830082f7003c4094179901e01ec408416d8176142c296415d8022220a0adc3150119055e008888a82ab0fbc1f98926827b004445140c3862a030a094c3ef027225ba087c11b0332045a085c16301d9041e433807b10e904162a785710135040e43f807b10e103f6187899881db045c08d8199025103a6106835281cf00243f840e5802222c2071c0090fdd038600480110fd90356187822481a3004442f406d80da217a067c321045d03061cb836c817b0a1c06c40b782361c3c08b40af839a046a056c19b015d02ae0af807681530abc139821104dd029e01682a7050e09ba04dc227053618041394093860e16fa048c325045d022e1ad83f1133902260b584a502fa13042424087861e02161af899880e305cc037c35f133d01b6008885880d70fbc049406989a2040a033c1cb031501861fa859c80a700b41494051840a085a025c24303fd010e14482ea807f0fe41a6403d805a09b201dc3f7021d00e61c1857c806f073c04d402783ae0c9a00cc3430355005e1868714802b062408d401380a2041c084806b0086004c00b80b70bca07f40488389021a17c41bc844d004e0b1c19e84d507fa03f400a8275058a00ec04384ed06c20d742e887290f9612cc025844701aa10241e6401580a201ac00b80b7020e042402180130bca07f40488389021a17c41bc8027058e065c19e84d50c76005400c84110c5e06d401c89968033041c08685f101fa19141658060802b041c08680150be1005e0358051058e043408485ed002a041c084806b0086004c2f181fd01220144301838b021a17b42268027058e065c19e84d507fa03f400b80190c3a00dc0f081570c0e10442078613051a035201bc10901fa0b1c08685ed020e180c1c580190c3a072404282c500a60a04309401982ba0b2c042401780d601441a8874e8027009c0358051058e065c19e84d50086043407e8109007e0e2c05b85ed002618740ae82cb002e181c00c808506ee0dd406a84130c250066084805100d600fc05b810d0bda0054163401780a201ac01f80b7058e00f4021806b00a2005c01f80b702120dd430983730c2e04342f680130c3a0b2c0ae8027058e065c19e83fd0032037c055850109d600dc038403d8212043400a85ec8033043408485ed059605741df806f0326169435983d1060a084c3084017821a0424028806b007e02dc2f680130c3a0b2c0ae838b004e0b1c0cb833d09aa03f41da84ef002a01b40374013821a0424028806b007e02dc2f6838b004e0b1c0cb833d09aa010c1fe810701fa022c00b860500ce0ed42c184ed09de158c2e880190c0e055c0098613081a01a406a81b7093e150c04881c50842182a00cc08b02120ff40fc81f5081e035411c80ce8027043408485ed077e0f0c0ab803d00e20a0c0098019041a18441ef825880d3022c1fe8109082210340db84b701a9019e028806b007e02dc084810d0bda009c163819709aa010c08382c50582184c30a84110c0e107c0ab8091039201a40294017808601ac02880b70116043408485ed0716009c1638197067a135408380fd01120b1416086130c2a103406a8017093e019a00bc0b7021204342f680fd058e0e2c0458089058a184c20680d5082206dc00b815b07fa014c25b80e10b9a02f4055408b82120ddc1ba80d5081a) (q (ReplayFast.packedGroup 6 0x742128c0090fd1090e103800481b7036c10b4007800e204a04dc3c70ade1534186809a846b0034406419f8022067a116c00d00121f8210ac00d1029084e008800d10910846006881a841f0024400420d801a207a0f2c011001a20c20b2c2330b520972079c0f3046902860b2887710f221f405081d083b70c3c2a8416591a6235446d887d07ea053605f89e712e104860a681208257094409581650dad07560e186e30edd074628c84e5041e04b20b0c3f10aba04220a2c1451339022e1ad808b028b0bd44c4821880cb01943a6808a815b0ba44cd816112fd02a61fb89c6811f023c02a403b8076099c0a240a187e20fd446e409d813a09940504055815225d4122805513ad023e18e831905fa023c0564075889201d20e0c137042506b614881ac836b12040ed848481670c8403e80b283570fec13582a70509066e1548286832301f44d6402d805a00fa059c0b30149030617d814081530bf422382ee80af0c7418c805703a2090c10a408f8486273a03bc1870e82024a028c397073e09aa020c4471415004e0cd8077042202a4047804103ca004c02840a9912e01de0cd8077055e0fec0c880a9062600cc0f28307008222dc05e887a80830abc0f2822d07f609ac144804081530794054807705ba0302003c00d000e1f9a0c8c191015300cc0544191836a0abc1fd807703ca0c1c0c880bd86be02f20c8c20d032102f61f986630b6215ac260851b038210ca03bc077017a02a401681aa82cb0f7c0b241d1863a07420a0c363015901de03b80bd02820a2415789f7051905060a080bd855e0fec11681e506820c7c18e81d5015901de03b80bd055e08b402081e4817b0abc1fd80bd04de09ac0168363045a07941a0831f04da075616c81d4817b0794157822d063a0c6405e82d5053101de157822d03ca22cc020c04100960e8403b4141855e0fec135826f03ca0e5c0a0428d832e211a136c0ad05320e5c135419d832e205209dc9350022239a09cc13b027220aa020c2af0eed00c614481f9043200c4181401980320674020822e84d309044e8846c841f044c4c74209861a17a20a1c14304ce275a082c30d020907ae187808c826300bc03140478412083a022c045008e04c413640538516268c10b8053052a0ac412182ad0159014e029826903d50a1e15a80ac848b091418c822e850b0acc05641f1801200343f141df848a077a07ac1f101ea0e9c4eb42838506255c1b0895085070d741af895483db046c08780ed03da062a13cc3f307ea256a124c29b049d071e375816a812b073c04a401d86520924155801d0459057e0e3815e80cb0fc4032423f87ee08fa0e4c07b0391094615d822c807b031401e424f8002054c0314247849e0a3c10a41f9851209ec1a2821880ef0edc1fd807680bf00a4039805e83970d9401e4161848e0f8c1a38272828300cc1b640af839602ba03bc2b302c1015e14280ac808701dc02b8163022d00c6021803101d60aa40a041d7863a02b202ec2cf05b601720e1c3f10385015e169805683a30c6405641198232075c08b41bd84f207e20a8c151037a074408d4127824e003c00587e0824f1fb400388188047049c01141eb93ae1dfc0f54075863e0bcc17889d7065e0e6415880ac80ab0e6416680ac80830d2c24b401d873e0072012c247063e08ba011c117040a09443ed8587004a008c16b800500aa010403a40ab81be0c3c195405780ae02aa120c48713f9075621781d50855087e1ea821882bf132c120814a80eb057c03a41d583aa1332100c3610bdd07d64c5856d0b8605a41718451094500fe0a0803f01b609ea0f7c2fb015907ae4d18013007904be252812f0982051c19841a783e607ac0d340bb8176142c1e341c981de027a0b8c9a302b20bd40b841c386b62602009c013043d02f600980bc8337004c0e140a9802602a2075c01305fd014e009805280a3004c028404b8026012a00ec0130039036e00980ea81b3004c06d40ad80260362047c243050a0852012c1c9004a023c056410180620402021c031008502ce04f819b0165043612480ce812f081404b410987ea098a024c28907f21052009c10d050607bc084820103ea0a4400980010091004e14181ef02120434100820500260012141c73d001a1c320fac10d021207d2101c3f104050a061f983c684ff0fe420d427b85120852139c247139d09b613a82e683eb011c009c02b002507be0f7874280270eec1b7801283df004439e4013802607d40f781a684bf00c4031411f823e053408b40ad869202b2129c21904a5096610489f2830b05440c2425583120462126c24d06ba0d7c4ad424d92ba0d844ac424b8496236c46c835b11ad092e3c0836106be245207bc9a50119017e02d80f700bd090629285e0847f10ec0dfc419082a06fc25e421f867e0e5c06c421785160852034c38d00d1084e1f9851c80a3014410c41e787e604b20cbc00f032d010e1fc8042814f0fec053416582ca09ea0f2c2af13ad07861fa86d483af051c0be85148393049c08c41c3805a02a20e0c147030f0fcc097418384121e720bbc30d11d905c614d8a06829f061c0a7811a81ab08cc06a410b821605be008889282170574081c1b701af0fcc04840a38216035a041c08312ca0fd449e408387e60fc449d4059861a198c1f885928007028c04181d700060162051c0030145) (ReplayFast.packedGroup 6 0x240448d88cd061e0782025c04b113a060c002804b01420dc444588bd0476039c0378361008a0832037c17d0262255a022c979005201cc2f38045015e049a025c0050306012c050889b113e016602c88a08097060c002806f009503360068822811b0fd4136406f847602840be806f07ea097413688aa80df01bc059895304122552037c16b0a5a15bc45f830d0cc62302025c005030608ec0be80a1003207f400d88ff0412240200dc1e1061a224200cc8f5123624641868084800b0064017823b000a16b408f801b067226dc008807511460c3c025401b800a054c11181830035012e0be899902d60d3c29384f9011a037406381a70199001601780048033222c44081830032006c19c804b11ea2404059806783b6231a025c23b02fa01ba00dc153021e1b5c11d80ed023e006c07b8067057a012a00dc02f01de031c02d812b00360722076c6d702a600bc07681ed02c61c4a00cc153005e088c002c005040a0062098c8c3017e227207bc7110261032e18780f6818f033406580c6828701ac2b5402b80562452025c3690095014e00c800700a6221a09cc18102b504ae1cb8368824f06ec0d44123829a247a08dc14d1199046610285b50359005e1868289002d045e019824282230ad40e5410d800200c401f40fb8412234a00bc27b043208cc17a8017044903e62b781d481a325f413040578012096c068825d0fd1012e017868b009500ae007888b0012096c068800f0fe1007e00f812a803b0074001810b1145000e00e805701a221f400780f91206000c01540f981ca034600e80d081eb04dc09640d180ae0344050800f0006081c11e817a804b00940c340d1912e0fd40a688b680af00740688057114d034607a805701a2004447283f312350346068893281eb03d402b809111c903d6008805703a224ca02bc01d00ae03d407d816e81eb003c0ab405780ae2212078c00d10a1015e02b81850dd1015e007894b001e25741f881d11269003e00781ff00ad037e1b0827c81a3004c13c40b387ea0fcc4aa4057801e0aec11d812b02a6050c198404b831603c40664025828e071a007c0df0096004c068800f004a2462025c0d10166015c02540b381be034400780b3123623d44648181017e239206fc01301bd012e11789d7055a012a06fc0d1001e007407140d9801a214a047c3f303a100ae015808e81a3003c068801311110346007801301c902ee0068842815b00440cc409f802222da049c009100d023e0d88845001a240a044c1b7112d01de3f580091105001e116800680eb06544364055916a0044448400f840e003c18f8449004a01d44eb83cd05360fa403f844904b6028402a88a3011222da02ac01102ba0224449402588920c7c103802500aa077c4eb83cd084a06d200cc0e11379003e00c800f0642043403e825b043608bc4eb829b00ee168c05080f9013e068408b8147011e0bb408c89010022253a047c1b704cd01de086817b032e206200cc00f04b602cc12d800f024e168c050832113fe228c4eb80f90536064400c817d0455006614a890c801f006400e800f10b2003c0684019801e1f940048858801f003c4358019119a0fc40a688c4803321cc1f881dd051e0534122400f801e023c056801900ee240447f88f911fa0fc408d85c911bd01de004828f0fd50066007801903fa01dc4d8892c80ef224412d818103de02840d2828f000d0066007808f00120064147880b03021fec40483f502cd00660068009001e096c00c8823034a028406980f501be0d8414b86428033096c0c081ef014201fc32d801d0fc1003e12d800f02ba253c47883f1001a20f40d280a101be0d8405d400f840e003c00c8447141601dc0c088b480ef061412d8093121a2384483816b0a3a14b403b81388127061412d8093034a028406f816d06c222da049c00d033a08a4425401984b60064485896312c200344c8884f0a5a01de0d2850b01420d840494019830200640d2819d00ee02fc48640198302096c05080d301ea037c4ed86350a4e050c00c84f90c96191c233808c80ef061409381e5044e01dc088851c80ef0364486890500ee242206cc00d04262144426807787e209a2007c25b0022003c13983f500ee010406c81a50142037c4d8892d124a0d840de40d9829a20b203bc9ff044e0fd4008825b054a028406980f50232037c09184950c8e1354153877b125a24a449080d906c2270c2458489053a0a840b68077095212ac0bf81490a850a9e0c0816d06c224ac2438922854b06940bd42738022096c0ce88ef11da06940c080a103df037c0ebc36102d906161fa83f11271033e1f683f1124d02ce4f080b3019d02b60568273030a11040eb4185815a11040f740f9874e061407c411b8236045c0be811d04d102261b085c10ab6262c2e1808885470fd41f8893085330a6c2e0404385a6010a0ebc2fb03ad09fe144827e8083082c02041e387e2078a097c3f3025d08ae2cc85c083df08ac15c81ef04e50a560048804848b00243fb40d98b820bb42ad81471316071a059c10d048a02cc1d380d885270d844c0428f8652091415581d6851b25e440c41cd92f220fa030c35d0a2a01840e6816c850f003441742858022097444b426f805e16b2136c30d0b7909ae008800d114603fc40b4243840a27d2015c02b0485099e44b810d1131099642d825d87ea))) (q (q (ReplayFast.packedGroup 6 0x86c014802d83a20852014c023001a0fa40128097048e09ec0fc8289001e094c17a802907e602f2014c833107620dc038882680170044001800b033e00a4015c1d1011100a601480c913ee0d3c14d889707e625744d48962805300a41f983ef12bd00a649b83eb1271002e0018001001a002c01480b504b205e400d881e80530744419883910760824413400b801a0fa401283fd019a002c40f4025804a20d41f5883a804b0fcc1f78856803f07e414481410355007603f825880270fc44ea400f806600fa004c077001e0944004825d0fdd003e128800902520384003802d0fe5002e00b830d02e22082001c003001623cc48988e307e60244471400b8016004c018400b8016000c00e801f001e00ac44480f90a3e14b40128880803f000c029401d8006224a005c0130039000e001800b1149005600a81890139002e001800b0106074400188988017002c00180590003011c1fd800080330fcc295400b8422000e001800f0026007410780110012002c0018013003a1ffc03287fc8017000c009801d0089000e005801301ae000c02b80928017004c00540018002056414580db04e1002e0018250800b002c002801900fa01fc00f814f0052054c01b802f034500de002807f02a601f4005814f105200be02f80768053007c0068882803300640178005003e082c0568035005100be00f80ff0346220a014c0110519009e00880f0801700f412d8005001601fc050807d0002007c0258019004e054c11d80b7039e093c02d829b00e60a4c05e4027803e01da00cc01f1105002e00f8005001e082c00588f3001a0732005c03d04b6007c02580050416002c02680a112f20a1c05d89950a320f1c00681290b8613944c2805d1081002e005803d04b6007c02580050416240447f88df11f208ec36b804d02fa0474050836112f220a44ef88fb008223f44c0846d043a0902005c03d04b6007c025800502a608ec01d822300160064050804506c207c401489810536018c01381cf006e10cc05b83c901e5006611d8153024a048401e825b003e012c00c400b803e00f412d88fb1202237c3fc800b11e203fc137882901be028200fc01f047605f401e80e91319007e01e83f5012100660178019003e018a02ec361016501364ec8004807b00f4453803d047605f444d898d07e6230201ec095030500c600e807680370c3c1e385bf0a9a006a00fc29b0b8a031a00cc15301de1c42002c031003204ec00280310032007c01e823b02fa02fc09e403d812a00e40488956806300644548005003200c402e80a1047605f40268945007a24fa026c05d003200e4048403d82d6075c29680dd130a0a641274031803222a400c8031118600e40a6889c8063007c0028019006200f444e8129001a215200fc88b0033007c00c40458012200a00cc05d008a00640268059821622ba026c10b112e0014085804d016a09341b880d302a608ec33e817d00b2252405a810b02e602344a6405984ba028c4ad404d800a042c11d80a100f6228c0be88b1116e264c1878074808b017402280831172022c45d404580ba0014022804d00b2012c1418145125d0166002804d047605f402c835f010a0c34187816b0a5a26142b782e305ea086413a81e3119e0ce44a04059847600144a180b502e601644a3404d8142228411d817d11360fc41ad804d061e032c3b780dd0ad215ac12789730ab20a6c0b28220809b01ec43440458476006402e8005008a02d41b880d3009a012c1418145010205cc04c8953061a1a7a026c23b02fa01340b585290a3626e403083f306be02140f38187094a0c34184813302bd018611d817d02d6149c4b984f90a5a15bc037800100c208c4057896911a204640714045814201ec022804b115a022c4534045847605f40a9806707e6021c1ad851d02260112043c23b02fa05ac293897309f214b42b781b900df08ec0be830f03d609dc06e82f5049e273c14d876680cf23041fa887300121fd433a8a03017901160b4899f0a5a0bd44c280d080370bd406a89ce8033017411d817d11260064479808311c6243c1ad80448033001402e823b02fa224c033801911be021c0bb8084803302d402e835f047605f400281730032006c03788fe80cf08ec0be80a100f6019c47288c506b6032c06e824903ed019e050807b00ce0314083406787e6019c47a40c5861e264c444405d812a001201ec21713460d141818111042e268c1a2800101d6066c01e805c817b0034412409582a608ec08082b707f6097c06281fb012902ce14c812e81470fcc1af804d078e05b428e81c10a1615bc0e28135026602e415f814b06fa028a057c16b0a52146c05783f501b102be07a825d10a501be1f98237061a0a6c2c486d90286078405e83f711f5006600c890e805700ac47b406b91de26cc48d404b854602cc4974005803e001444c8183000a020c45d814d114901160b5852d0a52261428d89b904c61a9414d806b025e2442002c04b113a060c0258039000a02841b8888b047605f446188bd06c222a4004851d0fe204dc022881e809700140c1804b014201bc11d833902fa21a418788a1010a2252043c8ef11be08ec19c817d010e2312037c04b000a060c050806f04760ce40be80af01ce097413540e786be229c07e886e815f230412e88ac80df028419c806f07e622240ed886680df) (ReplayFast.packedGroup 4 0x1c0088291022a01041fb821905f608fc0df843d04ad004600480110026000c4ea88888027033c48d83eb122d0046005800304360fec003828b014e05640d980c1043d00360aa88ef07d623a2005c0091116001c01a82050006002400580b1001a13fc050837101a6092c008829f0d46138c34a855b008614244c5856d0bea02e40b5816905c6013c1be818d00d607d40ba401180160042006c009001602c40018011053e00344668753118a080c1ad8239021205840a4855b0abe262c272816b02d204b40d7806880230024444400d853e0c3c10188928017000400340098016002442e400b801201b4005800904c9002e004823500022182004c0110012228c001800900160a8c4ea400b8012003440b8001114d0026004800b050a0392005c003001600740048013034a028414f825d04022282009c00b0006004c05e401d8012000c00e89b701ca0a7c0e1809e803b0024001801d004a00e44ea402592ce00e40a6893e803b000c005829f038627541fa88a08017002400588c107e6226a005c8c1029a226a004c0110012000c00582dd003a0094013804703b2225c43d88b7050213ec03c813908920152013c027011e0672012c01f0002009200fc247003d009600680250059002e008800b116e00ac1f988968017000400180090016)) (q (ReplayFast.packedGroup 3 0x64c08d401787e6064c4664013800600241fd8001012e00340098117012223bc47388e911d6063c4694013801a2204091814d003621ca008c8ef11ce234c05588c48003000c004800b00020fec0088247015207e4144800f021a086422580eb08ae0144159827f009206ac21f839b073a04fc21981e903e6051c00b80a502fa22040098019123d005e0c58013123a232c06188d88027005c44840118012000c0068013022e0042009c0090006002c00683fb0046054405b8147002600cc00e889102460fec4da8104803b00341fd88e7013623b2009c009001a000c008c091001a23bc47380fb11d9001e001821b0016) (ReplayFast.packedGroup 2 0xa0004004888280030024000886301ae2192000c0090002224c08180d711c1000600480010162000c4ea80b1000e0534472400793aa246a000c0090002001c00f800d03a50006001800900160004009827b0512003c086821904660bd4008825500420052008c011002e035c48f4017802e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16157 : (runProg 6 (evenMask 217) (s16157,get4 s16157 0) p16157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h29 h50 h51 h57 h67 h74 h82 h83 h85 h89 h110 h114 h115 h119 h125
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s16157 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6832 u89 89),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1657 96),Z2749,Z5053⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R (R (R Z7203 u10 10) u74 74) u82 82) u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1948,(R Z3046 u115 115),(R Z5541 u29 29)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7521 u82 82) u89 89) u125 125),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2184 u74 74) u110 110),Z3436,Z5996⟩,⟨Z1376,(R u48 Z2363 48),Z3759,(R (R Z6400 u82 82) u125 125)⟩⟩,⟨⟨⟨Z187,(R (R Z6912 u10 10) u74 74),Z187,Z187⟩,(R (R Z1787 u3 3) u33 33),(R u119 Z2822 119),(R Z5146 u29 29)⟩,⟨⟨(R Z562 u67 67),(R (R (R (R Z7237 u10 10) u74 74) u85 85) u125 125),(R Z562 u67 67),(R Z562 u67 67)⟩,Z1992,(R (R Z3128 u29 29) u57 57),(R Z5739 u29 29)⟩,⟨⟨(R u83 Z1022 83),(R Z7555 u82 82),(R u83 Z1022 83),(R u83 Z1022 83)⟩,Z2230,Z3525,Z6076⟩,⟨(R u96 Z1456 96),(R u112 Z2433 112),Z3829,Z6544⟩⟩,⟨⟨⟨Z277,(R Z6987 u89 89),Z277,Z277⟩,Z1844,(R u119 Z2872 119),(R Z5262 u29 29)⟩,⟨⟨Z650,(R (R (R Z7271 u10 10) u74 74) u125 125),Z650,Z650⟩,(R u48 Z2039 48),Z3211,Z5781⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z7665 u85 85),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u112 Z2273 112),Z3618,(R (R (R Z6188 u10 10) u74 74) u85 85)⟩,⟨(R u32 Z1578 32),(R u112 Z2484 112),Z3869,Z6620⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z7045 u10 10) u74 74),(R Z351 u67 67),(R Z351 u67 67)⟩,(R (R Z1896 u5 5) u33 33),(R Z2994 u114 114),(R Z5459 u29 29)⟩,⟨⟨Z736,(R (R Z7502 u82 82) u85 85),Z736,Z736⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3322,Z5863⟩,⟨⟨(R u96 Z1236 96),Z7766,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2315,Z3672,(R Z6304 u85 85)⟩,⟨(R u32 Z1633 32),Z2674,Z3886,(R (R Z6714 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R Z6882 u125 125),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,(R u113 (R u65 Z1704 65) 113),Z2769,Z5101⟩,⟨⟨Z522,(R (R (R Z7207 u10 10) u74 74) u82 82),Z522,Z522⟩,Z1956,Z3066,(R Z5658 u29 29)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7528 u82 82),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2200,Z3446,(R Z6026 u125 125)⟩,⟨(R u83 Z1406 83),(R u48 Z2404 48),Z3763,(R Z6464 u85 85)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6948 u82 82) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1796,(R u119 Z2833 119),Z5189⟩,⟨⟨(R Z588 u10 10),(R (R (R Z7241 u10 10) u74 74) u89 89),(R Z588 u10 10),(R Z588 u10 10)⟩,Z2007,Z3164,(R Z5744 u29 29)⟩,⟨⟨(R Z1041 u82 82),(R Z7564 u82 82),(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2237,Z3557,(R Z6098 u125 125)⟩,⟨(R (R Z1516 u85 85) u125 125),(R u112 Z2437 112),Z3842,Z6564⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6995,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1848,(R u113 Z2933 113),(R Z5266 u29 29)⟩,⟨⟨Z667,(R Z7312 u82 82),Z667,Z667⟩,(R u48 Z2048 48),(R Z3235 u55 55),Z5803⟩,⟨⟨Z1151,(R Z7689 u89 89),Z1151,Z1151⟩,(R u112 Z2281 112),Z3644,(R (R Z6212 u10 10) u74 74)⟩,⟨(R u32 Z1582 32),(R u113 Z2515 113),Z3874,Z6648⟩⟩,⟨⟨⟨Z366,(R (R (R Z7176 u10 10) u74 74) u85 85),Z366,Z366⟩,Z1911,Z3009,Z5473⟩,⟨⟨Z740,(R (R Z7507 u82 82) u85 85),Z740,Z740⟩,Z2113,Z3333,Z5870⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z7811 u125 125),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,(R (R Z2342 u110 110) u125 125),Z3699,Z6332⟩,⟨(R u96 Z1643 96),Z2681,Z4720,(R (R (R Z6752 u10 10) u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R (R Z6902 u10 10) u74 74),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,(R (R Z1733 u33 33) u50 50),Z2776,(R Z5138 u29 29)⟩,⟨⟨Z545,(R (R (R Z7213 u10 10) u74 74) u82 82),Z545,Z545⟩,Z1969,Z3078,(R Z5722 u29 29)⟩,⟨⟨(R u2 Z895 2),(R Z7534 u82 82),(R u2 Z895 2),(R u2 Z895 2)⟩,Z2205,Z3454,Z6040⟩,⟨(R u32 Z1425 32),(R u48 Z2409 48),Z3769,(R Z6484 u85 85)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6972 u85 85),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1817 u67 67) u115 115),(R u119 (R Z2838 u115 115) 119),(R Z5224 u29 29)⟩,⟨⟨Z616,(R (R Z7249 u10 10) u74 74),Z616,Z616⟩,Z2016,Z3176,(R Z5748 u29 29)⟩,⟨⟨Z1095,(R (R (R Z7642 u85 85) u89 89) u125 125),Z1095,Z1095⟩,(R u48 Z2248 48),Z3566,Z6148⟩,⟨(R u32 Z1531 32),(R u48 Z2461 48),Z3859,Z6582⟩⟩,⟨⟨⟨Z309,(R Z7000 u125 125),Z309,Z309⟩,Z1860,Z2965,(R Z5368 u29 29)⟩,⟨⟨Z680,(R Z7376 u125 125),Z680,Z680⟩,(R u112 Z2064 112),(R u48 (R u32 Z3274 32) 48),Z5813⟩,⟨⟨(R u119 (R u83 Z1192 83) 119),(R Z7705 u89 89),(R u119 (R u83 Z1192 83) 119),(R u119 (R u83 Z1192 83) 119)⟩,Z2305,Z3653,(R (R (R Z6232 u10 10) u74 74) u125 125)⟩,⟨(R u96 Z1605 96),Z2645,Z3878,(R Z6672 u125 125)⟩⟩,⟨⟨⟨Z379,(R (R Z7183 u10 10) u74 74),Z379,Z379⟩,Z1922,Z3028,Z5486⟩,⟨⟨Z764,(R (R Z7512 u82 82) u89 89),Z764,Z764⟩,Z2133,Z3394,Z5914⟩,⟨Z1314,(R (R Z2346 u110 110) u125 125),Z3706,(R Z6368 u82 82)⟩,⟨(R u96 Z1647 96),(R u49 Z2698 49),(R Z4773 u29 29),(R (R Z6757 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6907 u10 10) u74 74),Z159,Z159⟩,(R (R Z1763 u66 66) u114 114),(R Z2783 u114 114),(R Z5142 u29 29)⟩,⟨⟨Z554,(R (R (R Z7229 u10 10) u74 74) u85 85),Z554,Z554⟩,(R Z1976 u110 110),Z3103,(R Z5731 u29 29)⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z7544 u82 82),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,Z2217,Z3462,(R Z6056 u85 85)⟩,⟨(R u96 Z1444 96),(R u112 Z2429 112),Z3794,(R Z6512 u89 89)⟩⟩,⟨⟨⟨Z261,(R Z6980 u85 85),Z261,Z261⟩,Z1828,Z2866,(R Z5258 u29 29)⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u29 29),(R (R Z7257 u10 10) u74 74),(R (R (R Z643 u5 5) u9 9) u29 29),(R (R (R Z643 u5 5) u9 9) u29 29)⟩,(R u119 Z2020 119),Z3184,Z5753⟩,⟨⟨Z1102,(R (R Z7651 u85 85) u125 125),Z1102,Z1102⟩,(R u48 Z2259 48),Z3614,(R Z6168 u125 125)⟩,⟨(R u32 Z1535 32),(R u112 Z2475 112),Z3863,Z6604⟩⟩,⟨⟨⟨Z346,(R (R (R Z7039 u10 10) u74 74) u82 82),Z346,Z346⟩,Z1870,Z2984,Z5380⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z7404 u82 82),(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,(R u112 Z2073 112),(R u112 (R u96 Z3300 96) 112),Z5849⟩,⟨⟨(R u32 Z1216 32),Z7741,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2311,Z3665,Z6282⟩,⟨(R u32 Z1628 32),(R (R Z2652 u50 50) u51 51),Z3882,(R Z6688 u125 125)⟩⟩,⟨⟨⟨Z405,(R (R (R Z7191 u10 10) u74 74) u89 89),Z405,Z405⟩,Z1930,Z3035,Z5507⟩,⟨⟨Z774,(R (R Z7516 u82 82) u89 89),Z774,Z774⟩,(R Z2159 u10 10),Z3424,(R Z5951 u125 125)⟩,⟨(R (R Z1356 u74 74) u89 89),(R u48 Z2352 48),Z3719,(R Z6384 u82 82)⟩,⟨(R u96 Z1653 96),(R u113 Z2713 113),Z4900,(R (R Z6795 u82 82) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6838 u89 89) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u96 Z1658 96),Z2750,(R Z5062 u29 29)⟩,⟨⟨Z512,(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),Z512,Z512⟩,Z1950,(R Z3047 u115 115),(R Z5603 u29 29)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7523 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2185 u74 74) u110 110),Z3437,Z6004⟩,⟨(R Z1385 u19 19),(R u48 Z2364 48),Z3760,(R (R Z6452 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6915 u10 10) u74 74),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u119 Z2823 119),(R Z5147 u29 29)⟩,⟨⟨(R Z563 u67 67),(R (R (R Z7238 u10 10) u74 74) u89 89),(R Z563 u67 67),(R Z563 u67 67)⟩,(R Z2002 u55 55),(R (R Z3130 u29 29) u57 57),(R Z5741 u29 29)⟩,⟨⟨(R u83 Z1023 83),(R (R Z7556 u82 82) u125 125),(R u83 Z1023 83),(R u83 Z1023 83)⟩,Z2232,Z3540,Z6084⟩,⟨(R u96 Z1457 96),(R u112 Z2434 112),Z3830,Z6548⟩⟩,⟨⟨⟨Z293,(R (R Z6991 u89 89) u125 125),Z293,Z293⟩,Z1845,Z2892,(R Z5263 u29 29)⟩,⟨⟨Z652,(R (R (R Z7277 u10 10) u74 74) u125 125),Z652,Z652⟩,(R u48 Z2041 48),Z3223,Z5784⟩,⟨⟨(R Z1145 u85 85),(R (R Z7666 u85 85) u125 125),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u112 Z2274 112),Z3619,(R (R Z6194 u10 10) u74 74)⟩,⟨(R u32 Z1579 32),(R u112 Z2485 112),Z3870,Z6624⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7083 u82 82) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,(R (R Z1897 u5 5) u33 33),(R Z2998 u114 114),(R Z5462 u29 29)⟩,⟨⟨Z737,(R (R Z7503 u82 82) u85 85),Z737,Z737⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3324,Z5865⟩,⟨⟨(R u96 Z1244 96),(R Z7768 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2332,Z3675,Z6312⟩,⟨(R u32 Z1636 32),(R (R Z2675 u114 114) u115 115),(R Z4148 u29 29),(R Z6720 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6883 u125 125),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,(R u113 (R u65 Z1705 65) 113),Z2770,(R Z5104 u29 29)⟩,⟨⟨Z531,(R (R (R Z7208 u10 10) u74 74) u82 82),Z531,Z531⟩,Z1957,Z3067,(R Z5662 u29 29)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7529 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2201,Z3447,(R Z6028 u125 125)⟩,⟨(R Z1409 u89 89),(R u48 Z2405 48),Z3764,(R Z6468 u85 85)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6949 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1812 u115 115),(R u119 (R Z2834 u115 115) 119),Z5191⟩,⟨⟨Z590,(R (R (R Z7246 u10 10) u74 74) u89 89),Z590,Z590⟩,(R u119 Z2009 119),Z3165,(R Z5745 u29 29)⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z7565 u82 82) u125 125),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2238,Z3559,(R Z6100 u125 125)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),(R u48 Z2456 48),Z3847,(R Z6568 u125 125)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6996,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1853,(R (R Z2942 u89 89) u125 125),(R Z5267 u29 29)⟩,⟨⟨Z668,(R Z7313 u82 82),Z668,Z668⟩,(R u48 Z2050 48),(R Z3236 u55 55),Z5805⟩,⟨⟨(R (R Z1173 u19 19) u55 55),(R Z7690 u89 89),(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,(R u112 Z2285 112),Z3645,(R (R Z6216 u10 10) u74 74)⟩,⟨(R u96 Z1599 96),(R u113 Z2516 113),Z3875,(R Z6650 u125 125)⟩⟩,⟨⟨⟨Z372,(R (R (R Z7177 u10 10) u74 74) u89 89),Z372,Z372⟩,Z1918,Z3018,Z5479⟩,⟨⟨Z747,(R (R Z7509 u82 82) u85 85),Z747,Z747⟩,Z2115,Z3335,Z5871⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z2343 u110 110),Z3701,(R (R Z6356 u82 82) u85 85)⟩,⟨(R u96 Z1644 96),(R u49 Z2686 49),Z4724,(R (R (R Z6753 u10 10) u74 74) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z6903 u10 10) u74 74) u82 82),Z141,Z141⟩,Z1749,Z2780,(R Z5139 u29 29)⟩,⟨⟨Z548,(R (R (R (R Z7214 u10 10) u74 74) u82 82) u125 125),Z548,Z548⟩,(R Z1971 u110 110),Z3080,(R Z5723 u29 29)⟩,⟨⟨(R u2 Z900 2),(R (R Z7538 u82 82) u125 125),(R u2 Z900 2),(R u2 Z900 2)⟩,Z2208,Z3455,Z6044⟩,⟨(R u32 Z1426 32),(R u48 Z2410 48),Z3771,(R Z6488 u85 85)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6975 u85 85),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1818,(R u119 (R Z2839 u115 115) 119),(R Z5236 u29 29)⟩,⟨⟨(R Z617 u74 74),(R (R Z7250 u10 10) u74 74),(R Z617 u74 74),(R Z617 u74 74)⟩,(R u119 Z2017 119),Z3179,(R Z5749 u29 29)⟩,⟨⟨Z1096,(R Z7644 u85 85),Z1096,Z1096⟩,(R u48 Z2249 48),Z3575,Z6152⟩,⟨(R u32 Z1532 32),(R u48 Z2462 48),Z3860,Z6584⟩⟩,⟨⟨⟨Z310,(R Z7015 u125 125),Z310,Z310⟩,Z1865,(R (R Z2967 u50 50) u57 57),(R Z5371 u29 29)⟩,⟨⟨(R Z694 u10 10),(R (R Z7399 u82 82) u85 85),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3280 32) 48),Z5814⟩,⟨⟨(R u119 (R u83 Z1193 83) 119),(R Z7710 u89 89),(R u119 (R u83 Z1193 83) 119),(R u119 (R u83 Z1193 83) 119)⟩,Z2307,Z3654,(R Z6237 u82 82)⟩,⟨(R u96 Z1606 96),Z2646,Z3879,Z6680⟩⟩,⟨⟨⟨Z380,(R (R (R Z7187 u10 10) u74 74) u125 125),Z380,Z380⟩,Z1923,Z3029,Z5487⟩,⟨⟨Z768,(R (R Z7513 u82 82) u89 89),Z768,Z768⟩,Z2135,Z3395,Z5922⟩,⟨Z1316,(R u48 Z2349 48),Z3708,(R Z6372 u82 82)⟩,⟨(R u96 Z1648 96),(R u49 Z2699 49),Z4812,(R (R Z6759 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z184,(R (R Z6908 u10 10) u74 74),Z184,Z184⟩,Z1765,(R Z2785 u114 114),(R Z5143 u29 29)⟩,⟨⟨Z557,(R (R (R Z7230 u10 10) u74 74) u85 85),Z557,Z557⟩,Z1977,Z3104,(R Z5733 u29 29)⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R Z7545 u82 82) u125 125),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,Z2223,Z3521,Z6062⟩,⟨(R u96 Z1445 96),(R u112 Z2430 112),Z3810,(R (R Z6532 u89 89) u125 125)⟩⟩,⟨⟨⟨Z262,(R (R Z6981 u85 85) u125 125),Z262,Z262⟩,Z1832,(R u119 Z2867 119),(R Z5259 u29 29)⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z7264 u10 10) u74 74) u125 125),(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,(R u119 Z2022 119),(R Z3206 u125 125),Z5757⟩,⟨⟨Z1105,(R Z7652 u85 85),Z1105,Z1105⟩,(R u48 Z2260 48),Z3615,(R (R Z6174 u10 10) u74 74)⟩,⟨(R u96 Z1548 96),(R u112 Z2476 112),Z3864,Z6606⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R (R Z7041 u10 10) u74 74) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,Z1871,Z2985,Z5381⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z7410 u82 82) u125 125),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,(R u112 Z2074 112),(R u112 (R u96 Z3306 96) 112),Z5853⟩,⟨⟨(R u32 Z1218 32),(R Z7747 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2312,Z3666,Z6288⟩,⟨(R u32 Z1629 32),Z2671,Z3883,Z6704⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7192 u10 10) u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1931,Z3037,Z5508⟩,⟨⟨Z775,(R (R Z7517 u82 82) u89 89),Z775,Z775⟩,Z2164,Z3428,Z5956⟩,⟨(R (R Z1359 u74 74) u82 82),(R u48 Z2359 48),Z3724,(R Z6393 u82 82)⟩,⟨(R u96 Z1654 96),(R u119 (R u113 Z2719 113) 119),(R Z4910 u29 29),(R (R Z6828 u85 85) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R Z6847 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,(R u113 (R u65 Z1695 65) 113),Z2754,(R Z5077 u29 29)⟩,⟨⟨Z518,(R (R (R Z7205 u10 10) u74 74) u82 82),Z518,Z518⟩,Z1951,(R Z3051 u115 115),Z5613⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7525 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2188 u74 74) u110 110),Z3439,Z6008⟩,⟨(R u83 Z1403 83),(R u48 Z2402 48),Z3761,(R Z6456 u85 85)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z6916 u10 10) u74 74) u125 125),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R u119 Z2827 119),Z5179⟩,⟨⟨(R Z564 u67 67),(R (R (R Z7239 u10 10) u74 74) u89 89),(R Z564 u67 67),(R Z564 u67 67)⟩,Z2004,(R (R Z3131 u29 29) u57 57),(R Z5742 u29 29)⟩,⟨⟨(R u83 Z1024 83),(R Z7559 u82 82),(R u83 Z1024 83),(R u83 Z1024 83)⟩,Z2235,Z3543,Z6090⟩,⟨(R (R Z1513 u85 85) u89 89),(R u112 Z2435 112),Z3831,Z6552⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6993,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1846,(R u113 Z2921 113),(R Z5264 u29 29)⟩,⟨⟨Z657,(R (R Z7308 u82 82) u85 85),Z657,Z657⟩,(R u48 Z2045 48),Z3224,Z5785⟩,⟨⟨(R Z1147 u82 82),(R (R Z7672 u85 85) u125 125),(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u112 Z2279 112),Z3620,(R (R Z6202 u10 10) u74 74)⟩,⟨(R u32 Z1580 32),(R u112 (R Z2487 u110 110) 112),Z3871,(R Z6628 u125 125)⟩⟩,⟨⟨⟨Z356,(R (R Z7094 u82 82) u125 125),Z356,Z356⟩,Z1899,Z2999,(R Z5463 u29 29)⟩,⟨⟨Z738,(R (R Z7504 u82 82) u85 85),Z738,Z738⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3328,Z5866⟩,⟨⟨(R u96 Z1245 96),(R Z7775 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2336,Z3677,Z6320⟩,⟨(R u32 Z1638 32),(R (R Z2676 u114 114) u115 115),(R Z4212 u29 29),(R (R Z6731 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R (R Z6884 u10 10) u74 74),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,Z1712,Z2774,(R Z5116 u29 29)⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R Z7210 u10 10) u74 74) u82 82),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1960,Z3075,(R Z5712 u29 29)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7530 u82 82) u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2203,Z3449,(R (R Z6034 u10 10) u74 74)⟩,⟨(R u32 Z1414 32),(R u48 Z2407 48),Z3765,(R Z6472 u85 85)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z6958 u82 82) u125 125),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1814 u67 67) u115 115),(R u119 (R Z2835 u115 115) 119),(R Z5197 u29 29)⟩,⟨⟨(R Z591 u10 10),(R (R (R (R Z7247 u10 10) u74 74) u89 89) u125 125),(R Z591 u10 10),(R Z591 u10 10)⟩,Z2014,Z3166,(R Z5746 u29 29)⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u29 29),(R (R Z7566 u82 82) u125 125),(R (R (R Z1067 u5 5) u17 17) u29 29),(R (R (R Z1067 u5 5) u17 17) u29 29)⟩,(R u48 Z2243 48),Z3560,(R Z6116 u82 82)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),(R u48 Z2457 48),Z3852,Z6572⟩⟩,⟨⟨⟨Z300,Z6998,Z300,Z300⟩,Z1854,Z2946,Z5303⟩,⟨⟨Z670,(R (R Z7319 u82 82) u125 125),Z670,Z670⟩,(R u112 Z2058 112),(R Z3260 u125 125),Z5807⟩,⟨⟨(R u83 Z1180 83),(R Z7695 u89 89),(R u83 Z1180 83),(R u83 Z1180 83)⟩,(R u112 Z2286 112),Z3649,(R (R Z6224 u10 10) u74 74)⟩,⟨(R u96 Z1600 96),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3876,(R Z6652 u125 125)⟩⟩,⟨⟨⟨Z377,(R (R Z7178 u10 10) u74 74),Z377,Z377⟩,Z1919,(R (R Z3023 u51 51) u57 57),Z5480⟩,⟨⟨Z749,(R (R Z7510 u82 82) u85 85),Z749,Z749⟩,Z2121,Z3337,Z5872⟩,⟨Z1307,(R (R Z2344 u110 110) u125 125),Z3703,(R (R Z6360 u82 82) u89 89)⟩,⟨(R u96 Z1645 96),(R u49 Z2687 49),(R Z4757 u29 29),(R (R Z6754 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),(R (R (R Z6905 u10 10) u74 74) u85 85),(R u2 Z152 2),(R u2 Z152 2)⟩,(R (R Z1761 u66 66) u114 114),(R Z2781 u114 114),(R Z5140 u29 29)⟩,⟨⟨Z550,(R (R (R (R Z7227 u10 10) u74 74) u85 85) u89 89),Z550,Z550⟩,(R Z1972 u110 110),Z3100,(R Z5727 u29 29)⟩,⟨⟨(R u83 Z967 83),(R Z7539 u82 82),(R u83 Z967 83),(R u83 Z967 83)⟩,Z2209,Z3456,(R Z6046 u82 82)⟩,⟨(R u32 Z1430 32),(R u48 Z2411 48),Z3773,(R (R Z6492 u85 85) u125 125)⟩⟩,⟨⟨⟨Z247,(R Z6977 u85 85),Z247,Z247⟩,Z1821,(R Z2864 u55 55),(R Z5247 u29 29)⟩,⟨⟨Z618,(R (R Z7255 u10 10) u74 74),Z618,Z618⟩,Z2018,Z3181,(R Z5750 u29 29)⟩,⟨⟨Z1100,(R Z7645 u85 85),Z1100,Z1100⟩,(R u48 Z2254 48),Z3578,Z6160⟩,⟨(R u32 Z1533 32),(R u48 Z2471 48),Z3861,Z6592⟩⟩,⟨⟨⟨Z329,Z7017,Z329,Z329⟩,Z1866,(R (R Z2968 u50 50) u57 57),(R Z5372 u29 29)⟩,⟨⟨Z695,(R (R Z7400 u82 82) u89 89),Z695,Z695⟩,(R u112 Z2067 112),(R u48 (R u32 Z3283 32) 48),Z5816⟩,⟨⟨(R u32 Z1209 32),(R (R Z7711 u89 89) u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2309,Z3658,(R Z6248 u85 85)⟩,⟨(R u96 Z1607 96),Z2648,Z3880,Z6684⟩⟩,⟨⟨⟨Z403,(R (R (R Z7188 u10 10) u74 74) u82 82),Z403,Z403⟩,Z1924,Z3031,Z5505⟩,⟨⟨Z772,(R (R Z7514 u82 82) u89 89),Z772,Z772⟩,Z2136,Z3397,Z5934⟩,⟨(R Z1333 u10 10),(R u48 Z2350 48),Z3715,(R Z6376 u82 82)⟩,⟨(R u96 Z1650 96),(R u49 Z2700 49),(R Z4854 u29 29),(R (R (R Z6763 u10 10) u74 74) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z185,(R (R Z6909 u10 10) u74 74),Z185,Z185⟩,Z1770,(R Z2786 u114 114),(R Z5144 u29 29)⟩,⟨⟨(R Z559 u67 67),(R (R (R Z7231 u10 10) u74 74) u85 85),(R Z559 u67 67),(R Z559 u67 67)⟩,Z1981,Z3107,(R Z5734 u29 29)⟩,⟨⟨Z989,(R Z7550 u82 82),Z989,Z989⟩,Z2226,Z3522,Z6064⟩,⟨(R u96 Z1446 96),(R u112 Z2431 112),Z3823,Z6536⟩⟩,⟨⟨⟨Z263,(R Z6982 u89 89),Z263,Z263⟩,Z1834,(R u119 Z2869 119),(R Z5260 u29 29)⟩,⟨⟨Z645,(R (R Z7265 u10 10) u74 74),Z645,Z645⟩,(R u119 Z2023 119),(R (R Z3207 u110 110) u125 125),Z5759⟩,⟨⟨Z1114,(R (R Z7659 u85 85) u125 125),Z1114,Z1114⟩,(R u48 Z2261 48),Z3616,(R (R (R Z6178 u10 10) u74 74) u82 82)⟩,⟨(R u96 Z1559 96),(R u112 Z2482 112),Z3866,Z6608⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z7042 u10 10) u74 74) u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,(R Z1892 u33 33),Z2988,Z5414⟩,⟨⟨Z724,(R (R Z7433 u85 85) u125 125),Z724,Z724⟩,Z2083,(R u112 (R u96 Z3309 96) 112),Z5858⟩,⟨⟨(R u32 Z1221 32),(R Z7753 u125 125),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2313,Z3668,(R Z6290 u125 125)⟩,⟨(R u32 Z1631 32),Z2672,Z3884,(R Z6708 u125 125)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7194 u10 10) u74 74),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1934,Z3041,(R Z5537 u29 29)⟩,⟨⟨Z777,(R (R Z7519 u82 82) u89 89),Z777,Z777⟩,Z2170,Z3433,Z5960⟩,⟨Z1360,(R u48 Z2361 48),Z3756,(R Z6396 u82 82)⟩,⟨(R u96 Z1655 96),Z2734,(R Z4926 u29 29),(R Z6829 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6862 u125 125),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2759 u50 50),(R Z5091 u29 29)⟩,⟨⟨Z519,(R (R (R Z7206 u10 10) u74 74) u82 82),Z519,Z519⟩,Z1954,Z3054,Z5649⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7526 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2189,Z3445,Z6018⟩,⟨(R u83 Z1404 83),(R u48 Z2403 48),Z3762,(R Z6460 u85 85)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6934 u85 85),(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R u119 Z2828 119),Z5183⟩,⟨⟨(R Z586 u10 10),(R (R (R Z7240 u10 10) u74 74) u89 89),(R Z586 u10 10),(R Z586 u10 10)⟩,(R u119 Z2006 119),Z3163,(R Z5743 u29 29)⟩,⟨⟨(R u83 Z1025 83),(R (R Z7560 u82 82) u125 125),(R u83 Z1025 83),(R u83 Z1025 83)⟩,Z2236,Z3555,Z6092⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R u112 Z2436 112),Z3832,Z6560⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6994,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1847,(R u113 Z2927 113),(R Z5265 u29 29)⟩,⟨⟨Z666,(R (R Z7309 u82 82) u89 89),Z666,Z666⟩,(R u48 Z2047 48),Z3234,Z5786⟩,⟨⟨Z1148,(R (R Z7687 u85 85) u125 125),Z1148,Z1148⟩,(R u112 Z2280 112),Z3632,(R (R Z6208 u10 10) u74 74)⟩,⟨(R u32 Z1581 32),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3873,Z6636⟩⟩,⟨⟨⟨Z359,(R (R (R Z7174 u10 10) u74 74) u82 82),Z359,Z359⟩,Z1905,Z3005,Z5464⟩,⟨⟨Z739,(R (R Z7505 u82 82) u85 85),Z739,Z739⟩,Z2110,Z3331,Z5867⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7802 u125 125),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2339,Z3680,Z6324⟩,⟨(R u32 Z1642 32),(R (R Z2677 u114 114) u115 115),(R Z4536 u29 29),(R (R (R Z6750 u10 10) u74 74) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R (R Z6901 u10 10) u74 74),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,Z1723,Z2775,(R Z5127 u29 29)⟩,⟨⟨Z541,(R (R (R Z7212 u10 10) u74 74) u82 82),Z541,Z541⟩,Z1962,Z3077,(R Z5720 u29 29)⟩,⟨⟨Z894,(R Z7531 u82 82),Z894,Z894⟩,Z2204,Z3452,(R (R Z6036 u10 10) u74 74)⟩,⟨(R u32 Z1419 32),(R u48 Z2408 48),Z3767,(R Z6476 u85 85)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z6971 u85 85) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1815 u67 67) u115 115),(R u119 (R Z2836 u115 115) 119),(R Z5211 u29 29)⟩,⟨⟨(R Z614 u74 74),(R (R Z7248 u10 10) u74 74),(R Z614 u74 74),(R Z614 u74 74)⟩,(R u119 Z2015 119),Z3167,(R Z5747 u29 29)⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u29 29),(R (R Z7635 u85 85) u89 89),(R (R (R Z1068 u5 5) u17 17) u29 29),(R (R (R Z1068 u5 5) u17 17) u29 29)⟩,(R u48 Z2247 48),Z3561,(R Z6124 u85 85)⟩,⟨(R u32 Z1530 32),(R u48 Z2458 48),Z3854,Z6580⟩⟩,⟨⟨⟨Z308,Z6999,Z308,Z308⟩,Z1857,Z2959,Z5309⟩,⟨⟨Z679,(R Z7335 u85 85),Z679,Z679⟩,(R u112 Z2061 112),Z3264,Z5811⟩,⟨⟨(R u83 Z1191 83),(R (R Z7696 u89 89) u125 125),(R u83 Z1191 83),(R u83 Z1191 83)⟩,Z2295,Z3651,(R (R (R Z6230 u10 10) u74 74) u125 125)⟩,⟨(R u96 Z1604 96),Z2628,Z3877,Z6656⟩⟩,⟨⟨⟨Z378,(R (R Z7180 u10 10) u74 74),Z378,Z378⟩,Z1920,Z3026,Z5484⟩,⟨⟨Z761,(R (R (R Z7511 u82 82) u85 85) u125 125),Z761,Z761⟩,Z2130,Z3339,Z5875⟩,⟨Z1311,(R (R Z2345 u110 110) u125 125),Z3704,(R Z6364 u82 82)⟩,⟨(R u96 Z1646 96),(R u49 Z2688 49),Z4767,(R (R Z6756 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R (R Z6906 u10 10) u74 74) u89 89),Z158,Z158⟩,(R (R Z1762 u66 66) u114 114),(R Z2782 u114 114),(R Z5141 u29 29)⟩,⟨⟨Z551,(R (R (R Z7228 u10 10) u74 74) u85 85),Z551,Z551⟩,(R Z1974 u110 110),Z3101,(R Z5730 u29 29)⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R Z7541 u82 82),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,Z2212,Z3460,(R Z6048 u82 82)⟩,⟨(R u32 Z1432 32),(R u112 Z2428 112),Z3774,(R Z6504 u89 89)⟩⟩,⟨⟨⟨(R u2 Z259 2),(R Z6979 u85 85),(R u2 Z259 2),(R u2 Z259 2)⟩,Z1822,(R Z2865 u55 55),Z5252⟩,⟨⟨Z622,(R (R (R Z7256 u10 10) u74 74) u125 125),Z622,Z622⟩,(R u119 Z2019 119),Z3182,(R Z5751 u29 29)⟩,⟨⟨Z1101,(R Z7647 u85 85),Z1101,Z1101⟩,(R u48 Z2255 48),Z3613,(R Z6166 u125 125)⟩,⟨(R u32 Z1534 32),(R u112 Z2474 112),Z3862,(R Z6600 u125 125)⟩⟩,⟨⟨⟨Z336,(R Z7030 u125 125),Z336,Z336⟩,Z1869,Z2978,Z5378⟩,⟨⟨(R Z697 u10 10),(R Z7403 u82 82),(R Z697 u10 10),(R Z697 u10 10)⟩,(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48),Z5834⟩,⟨⟨(R u32 Z1215 32),(R (R Z7717 u89 89) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2310,Z3663,Z6274⟩,⟨(R u96 Z1608 96),(R (R Z2651 u50 50) u51 51),Z3881,(R Z6686 u125 125)⟩⟩,⟨⟨⟨Z404,(R (R (R Z7190 u10 10) u74 74) u85 85),Z404,Z404⟩,Z1929,Z3032,Z5506⟩,⟨⟨Z773,(R (R Z7515 u82 82) u89 89),Z773,Z773⟩,Z2144,Z3399,Z5943⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R u48 Z2351 48),Z3716,(R Z6380 u82 82)⟩,⟨(R u96 Z1651 96),(R u119 (R u113 Z2708 113) 119),(R Z4857 u29 29),(R Z6767 u85 85)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z6910 u10 10) u74 74),Z186,Z186⟩,(R (R Z1786 u33 33) u51 51),(R u119 Z2821 119),(R Z5145 u29 29)⟩,⟨⟨(R Z560 u67 67),(R (R (R Z7236 u10 10) u74 74) u85 85),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1990,Z3108,(R Z5738 u29 29)⟩,⟨⟨(R u83 Z1021 83),(R (R Z7551 u82 82) u125 125),(R u83 Z1021 83),(R u83 Z1021 83)⟩,Z2229,Z3524,Z6068⟩,⟨(R u96 Z1452 96),(R u112 Z2432 112),Z3827,Z6540⟩⟩,⟨⟨⟨Z267,(R Z6983 u89 89),Z267,Z267⟩,Z1840,(R u119 Z2870 119),(R Z5261 u29 29)⟩,⟨⟨Z647,(R (R Z7270 u10 10) u74 74),Z647,Z647⟩,Z2025,(R (R Z3208 u110 110) u125 125),Z5777⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7660 u85 85),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u112 Z2269 112),Z3617,(R (R (R Z6186 u10 10) u74 74) u85 85)⟩,⟨(R u96 Z1560 96),(R u112 Z2483 112),Z3868,Z6612⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7043 u10 10) u74 74),(R Z349 u67 67),(R Z349 u67 67)⟩,(R (R Z1894 u5 5) u33 33),(R Z2993 u114 114),(R Z5455 u29 29)⟩,⟨⟨Z735,(R (R (R Z7501 u82 82) u85 85) u89 89),Z735,Z735⟩,(R (R Z2105 u9 9) u33 33),(R u112 (R u96 Z3310 96) 112),Z5859⟩,⟨⟨(R u96 Z1235 96),(R Z7762 u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2314,Z3670,(R Z6296 u82 82)⟩,⟨(R u32 Z1632 32),Z2673,Z3885,(R Z6712 u125 125)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z7197 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1943,Z3044,(R Z5540 u29 29)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7520 u82 82) u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2176,Z3434,Z5992⟩,⟨Z1372,(R u48 Z2362 48),Z3758,(R (R Z6398 u82 82) u125 125)⟩,⟨(R u96 Z1656 96),Z2748,(R Z5007 u29 29),(R Z6831 u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16157 ok16157)
