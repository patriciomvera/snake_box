import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s32893 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3473785) (lf 548875) (lf 548875)) (node (lf 1342130966965354506) (lf 1135017068199903304) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 12322848423588720590862) (lf 9127075848) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69827109511255) (lf 9529769998) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 25840603766799) (lf 774708756306296856) (lf 25840603766799) (lf 25840603766799)) (node (lf 134153036562613) (lf 981870486713761808) (lf 134153036562613) (lf 134153036562613)) (node (lf 134155184283858) (lf 1107967979624341526) (lf 134155184283858) (lf 134155184283858)) (node (lf 14093889002893308969054) (lf 945838390623109142) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 48929945329673) (lf 918823944785068062) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685058221) (lf 8043600157037493141532) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 16510099574) (lf 14832804045) (lf 14832804045)) (node (lf 3490073) (lf 1108000964973576228) (lf 3490073) (lf 3490073))) (node (node (lf 34636696838159) (lf 963865988708352046) (lf 34636696838159) (lf 34636696838159)) (node (lf 1459212463857246274) (lf 9372080991117006307372) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16913105068) (lf 127552476479496) (lf 16913105068) (lf 16913105068)) (lf 3457357))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449468943) (lf 1080977171206242382) (lf 7449468943) (lf 7449468943)) (node (lf 5436465169) (lf 725164211797442572) (lf 5436465169) (lf 5436465169)) (node (lf 140204310192311) (lf 9076842997451894620174) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113261375774858) (lf 954846689523949592) (lf 113261375774858) (lf 113261375774858)) (node (lf 135252682399894) (lf 7600770210677578252312) (lf 135252682399894) (lf 135252682399894)) (node (lf 103367511432038939215052822) (lf 115459526115364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105597) (lf 127553416003606) (lf 2105597) (lf 2105597))) (node (node (lf 50029859659787) (lf 810740302842593320) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325111) (lf 8855419025868775440412) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 8781280757807751200776) (lf 8523603999) (lf 8523603999)) (node (lf 3195173) (lf 16509747238) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 918833290969448500) (lf 1318945) (lf 1318945)) (node (lf 113263121064130) (lf 9372026952319524274228) (lf 113263121064130) (lf 113263121064130)) (node (lf 140203773255855) (lf 1071933684510261260) (lf 140203773255855) (lf 140203773255855)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 92369915805712) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 1080981569252753494) (lf 3288703017) (lf 3288703017)) (node (lf 1522263958689046594) (lf 78073982910478) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 136905775456441) (lf 294932) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 878296495806578716) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 8043735262827291246616) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 141302814277670) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 7748515301152875118618) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1080956280485314600) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499745) (lf 7527109338470707314718) (lf 499745) (lf 499745)) (node (lf 140752254009504) (lf 1098953083653881864) (lf 140752254009504) (lf 140752254009504)) (node (lf 3359023) (lf 127556637229126) (lf 3359023) (lf 3359023))) (node (node (lf 161631833538599) (lf 900819991971561526) (lf 161631833538599) (lf 161631833538599)) (node (lf 110514274869385) (lf 9298140900131284402234) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145169) (lf 108861046964236) (lf 16175145169) (lf 16175145169)) (lf 3309923))) (node (node (node (lf 9887797112474236461066) (lf 117653516083216) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 20535787574) (lf 1144046255204073539) (lf 20535787574) (lf 20535787574)) (node (lf 48933972369477) (lf 10804838420) (lf 48933972369477) (lf 48933972369477)) (node (lf 139654218858682) (lf 15972810772) (lf 139654218858682) (lf 139654218858682))) (node (node (lf 1252047979033116695) (lf 963859940924637212) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 104466222637210) (lf 9150296715071022415900) (lf 104466222637210) (lf 104466222637210)) (node (lf 120960977617050) (lf 1157552660871446598) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440913) (lf 13153894436) (lf 3440913) (lf 3440913))) (node (node (lf 85837127663781805736230924) (lf 954870334929666092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 7379481348182792060968) (lf 2105529) (lf 2105529)) (node (lf 136905372803241) (lf 1044909887320260616) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195205) (lf 9003056058540317540434) (lf 3195205) (lf 3195205))) (node (node (lf 127555161366664) (lf 963872585778118714) (lf 127555161366664) (lf 127555161366664)) (node (lf 1495245659191222340) (lf 9372081016405773746266) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 1675407239156768820) (lf 675618011981463566) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 4094009381) (lf 954875284275494988) (lf 4094009381) (lf 4094009381)) (node (lf 114912858267791) (lf 1157540562082611208) (lf 114912858267791) (lf 114912858267791)) (node (lf 1684415537923154006) (lf 107761669537806) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 43432789794827) (lf 810737553325326360) (lf 43432789794827) (lf 43432789794827)) (node (lf 4228309015) (lf 918821190502694928) (lf 4228309015) (lf 4228309015)) (node (lf 48934106587207) (lf 84671052677146) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711701987074490430) (lf 891795194289373206) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 84628054252200188107194376) (lf 963859941058854942) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091053) (lf 7600896313666168111132) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 1098993768604794962) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 13153894438) (lf 3375389) (lf 3375389))) (node (node (lf 86441664369572614550798358) (lf 1080959579020197934) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747289221) (lf 8043618181331607306286) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 8560235080896750436360) (lf 62129856929871) (lf 62129856929871)) (lf 3162451))) (node (node (node (lf 1188989886728896521) (lf 98966985793588) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131404458745999) (lf 1144027565989544014) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 945844441829752844) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371592886) (lf 82465922400276) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 26939175854093) (lf 1080953530968047640) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825655833) (lf 6715371531134182948888) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 134151224066084) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 9076743922658138800150) (lf 3187075) (lf 3187075))) (node (node (lf 10404368998033204142090) (lf 900812295390167080) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292335) (lf 9372026939125384740892) (lf 12819292335) (lf 12819292335)) (node (lf 1056863) (lf 639585916427550728) (lf 1056863) (lf 1056863)) (node (lf 3162407) (lf 1108013059601661990) (lf 3162407) (lf 3162407))) (node (node (lf 270353) (lf 954862087988478004) (lf 270353) (lf 270353)) (node (lf 44535120453701) (lf 7896134305132256542774) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788145326) (lf 82472767504396) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3318163))) (node (node (node (lf 122891) (lf 107214061027344) (lf 122891) (lf 122891)) (node (lf 7583703081) (lf 1135024764781297750) (lf 7583703081) (lf 7583703081)) (node (lf 133605092925651) (lf 9529729038) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153058410315186360) (lf 107756703236116) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 46732801155093) (lf 810737553593761820) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 6346391615862070296604) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 13153894433) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3211529) (lf 115459056353306) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 1144006675268616232) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788214909369626001440) (lf 8855274911780210950174) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990819) (lf 7231799291609604079624) (lf 1990819) (lf 1990819)) (node (lf 3309875) (lf 8560235114981610897478) (lf 3309875) (lf 3309875))) (node (node (lf 22542605918217) (lf 963870386754863158) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 8855365006862502707272) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445818464106941382832) (lf 130851279847436) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3228009))) (node (node (node (lf 112711552835723) (lf 131952334995472) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094074901) (lf 1144050653250650179) (lf 4094074901) (lf 4094074901)) (node (lf 64327135158293) (lf 141301337702420) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025498824769596) (lf 1098993765584617492) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 100615985504407) (lf 1116982328255512604) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124061) (lf 6862945485923151052828) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 14094180434) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 13288128548) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 1116987276527599660) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445588753034933305504) (lf 7822230227550390878248) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136355549880488) (lf 882780298319020040) (lf 136355549880488) (lf 136355549880488)) (lf 3211591)) (node (node (lf 3959808045) (lf 1080966176089964602) (lf 3959808045) (lf 3959808045)) (node (lf 12249052440094493409292) (lf 88519813898248) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 139104664576213) (lf 8781325797102559870990) (lf 139104664576213) (lf 139104664576213)) (lf 3277173)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 103365905588364) (lf 1117004868713644108) (lf 103365905588364) (lf 103365905588364)) (node (lf 114363102445710) (lf 1071945231127920648) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204444672243) (lf 9076689875064563744782) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9961593097067841052682) (lf 837753098071392280) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7986405399) (lf 1144052852273938448) (lf 7986405399) (lf 7986405399)) (node (lf 65426781003847) (lf 10805788698) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310388927) (lf 1071939182068547606) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828750302635278472) (lf 1116982328389730334) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341791) (lf 9150422815860589019164) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 1108013059601661985) (lf 6376087631) (lf 6376087631)) (node (lf 3490077) (lf 1107993268392067110) (lf 3490077) (lf 3490077))) (node (node (lf 105014032031895) (lf 1135002774548742190) (lf 105014032031895) (lf 105014032031895)) (node (lf 954875284410613892) (lf 9371846805035894243374) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324303) (lf 639588115316588556) (lf 69826438324303) (lf 69826438324303)) (lf 3342675))) (node (node (node (lf 110512261111941) (lf 117658683621443) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176731410574) (lf 1080980469741125716) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448521) (lf 1157559254048997388) (lf 14027448521) (lf 14027448521)) (node (lf 66528440393817) (lf 1098960780235292692) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 44531361882121) (lf 1134996726496591896) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120639541) (lf 8043555118842196099096) (lf 8120639541) (lf 8120639541)) (node (lf 135254360244374) (lf 141300398063654) (lf 135254360244374) (lf 135254360244374)) (node (lf 3260675) (lf 882790193923653658) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 918841537642201128) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 7895963155152276619294) (lf 17114325167) (lf 17114325167)) (node (lf 1056857) (lf 8781289765007005958152) (lf 1056857) (lf 1056857)) (node (lf 3326247) (lf 8560181070686570725444) (lf 3326247) (lf 3326247))) (node (node (lf 29140078370853) (lf 981883685752750132) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 9372062982216054931510) (lf 57729259986953) (lf 57729259986953)) (node (lf 111225898279995991730552880) (lf 9395535884) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3473761))) (node (node (node (lf 10403045515) (lf 109962102112272) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 1117012565295038554) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 1157552657113350158) (lf 133605361377491) (lf 133605361377491)) (node (lf 17114833083) (lf 134148203528212) (lf 17114833083) (lf 17114833083))) (node (node (lf 1243039680132513813) (lf 837755297094647836) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 499771) (lf 6862900449926877265948) (lf 499771) (lf 499771)) (node (lf 1558297154291458130) (lf 1157559257807093828) (lf 1558297154291458130) (lf 1558297154291458130)) (node (lf 3178765) (lf 135250265948186) (lf 3178765) (lf 3178765))) (node (node (lf 33537051025429) (lf 819749701120606252) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564833) (lf 8043699237328807100446) (lf 1564833) (lf 1564833)) (node (lf 66528037642313) (lf 8781325793804024987656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 134154512400466) (lf 3375425) (lf 3375425))) (node (node (lf 26940786647049) (lf 1116992774085738550) (lf 26940786647049) (lf 26940786647049)) (node (lf 1044949476249747652) (lf 9372081008709192351820) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2023667) (lf 8781695091172493295628) (lf 2023667) (lf 2023667)) (lf 3244399))) (node (node (node (lf 112711552966797) (lf 138546787147792) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661720085) (lf 774702701744422928) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632852) (lf 141303619682324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549853) (lf 693636808537489430) (lf 16980549853) (lf 16980549853))) (node (node (lf 819742003801809042) (lf 774708756708950046) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107765) (lf 8043555121041219354652) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 15570313320) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 1107994367903711268) (lf 3326229) (lf 3326229))) (node (node (lf 990895282853224588) (lf 819750800632234030) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 680003) (lf 9371846801737359360040) (lf 680003) (lf 680003)) (node (lf 909419) (lf 1071931485487153160) (lf 909419) (lf 909419)) (lf 3408201)) (node (node (lf 7181131821) (lf 918844286085726280) (lf 7181131821) (lf 7181131821)) (node (lf 14832738501) (lf 630578723279699976) (lf 14832738501) (lf 14832738501)) (node (lf 136905641074869) (lf 84671925010446) (lf 136905641074869) (lf 136905641074869)) (lf 3252619)))) (node (node (node (node (lf 9463472261) (lf 3359103) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 954876381639639118) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1157503178955145228) (lf 1712209) (lf 1712209)) (node (lf 140204444672183) (lf 134149948997646) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198697611) (lf 918817891968114712) (lf 113811198697611) (lf 113811198697611)) (node (lf 135252682408119) (lf 8043483061248158040088) (lf 135252682408119) (lf 135252682408119)) (node (lf 65427317907479) (lf 10804838436) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056893) (lf 108861718052886) (lf 1056893) (lf 1056893))) (node (node (lf 32437673631771) (lf 774711505823563816) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 8043699236229295472668) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 630578717038575624) (lf 8523604055) (lf 8523604055)) (node (lf 3473695) (lf 14093533222) (lf 3473695) (lf 3473695))) (node (node (lf 720663361889681550) (lf 819754092724666420) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1468220762355195970) (lf 9372062977818008420398) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13503584177088541343790) (lf 76968230027276) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3424599))) (node (node (node (lf 109962438189188) (lf 83567380201488) (lf 109962438189188) (lf 109962438189188)) (node (lf 3288719405) (lf 1135023665269669972) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 725162012908371982) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445145505848) (lf 1098962979258581012) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 82209907429036952849072136) (lf 878288799225069596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 7600878297068635340824) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 2105382) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 10335076378) (lf 3326211) (lf 3326211))) (node (node (lf 102815008776331) (lf 954870334661230632) (lf 102815008776331) (lf 102815008776331)) (node (lf 516145) (lf 6862972508620426952734) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 74769206771720) (lf 2105565) (lf 2105565)) (node (lf 3195179) (lf 134153572876356) (lf 3195179) (lf 3195179))) (node (node (lf 160532187676709) (lf 1116991671687995444) (lf 160532187676709) (lf 160532187676709)) (node (lf 99135754527527676485877768) (lf 8043708259921224646714) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175194289) (lf 1098955282677284876) (lf 16175194289) (lf 16175194289)) (lf 3162467))) (node (node (node (lf 24740957921293) (lf 116559171977232) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959873589) (lf 1117024659922944112) (lf 3959873589) (lf 3959873589)) (node (lf 8929188018558074372242) (lf 1098966829294845966) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139654890143962) (lf 13288128532) (lf 139654890143962) (lf 139654890143962))) (node (node (lf 47832447000599) (lf 927831143905607708) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341787) (lf 7822131141761518780444) (lf 4228341787) (lf 4228341787)) (node (lf 14832853203) (lf 13288611910) (lf 14832853203) (lf 14832853203)) (node (lf 3211535) (lf 130849265991716) (lf 3211535) (lf 3211535))) (node (node (lf 51131384569877) (lf 918828892922937388) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548449) (lf 9298140884738121613342) (lf 1548449) (lf 1548449)) (node (lf 1621361844068098088) (lf 882780298319003656) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506497) (lf 135255500439656) (lf 3506497) (lf 3506497))) (node (node (lf 128104984289417) (lf 900822190994817082) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044949476249731208) (lf 9372081013107238862932) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867093) (lf 1071934784021889038) (lf 68727597867093) (lf 68727597867093)) (lf 3375473))) (node (node (node (lf 918828892453707914) (lf 734173610880778264) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134153036562613) (lf 981868287690473488) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319301) (lf 10805755926) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980353213) (lf 82465922514966) (lf 16980353213) (lf 16980353213))) (node (node (lf 963870386419851410) (lf 819744752982736926) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685107381) (lf 6862999529118679597084) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 15972966510) (lf 14832853205) (lf 14832853205)) (node (lf 3375385) (lf 16375513124) (lf 3375385) (lf 3375385))) (node (node (lf 52228882915351) (lf 927837191689322542) (lf 52228882915351) (lf 52228882915351)) (node (lf 1613893) (lf 9372080988917983051816) (lf 1613893) (lf 1613893)) (node (lf 16980222125) (lf 108860778528776) (lf 16980222125) (lf 16980222125)) (lf 3539273)) (node (node (lf 7181033483) (lf 963880282359513160) (lf 7181033483) (lf 7181033483)) (node (lf 990906280989720716) (lf 88519813136392) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117027414004367540) (lf 9529753614) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3375481))))) (node (node (node (node (node (lf 17314627594) (lf 3506553) (lf 17314627594) (lf 17314627594)) (node (lf 1342130966965370890) (lf 1144024267454660680) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 12322920488879407095822) (lf 10805641224) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69827109511223) (lf 1044913185855160334) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43432789811215) (lf 878296495538143256) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 756691601501437968) (lf 1499191) (lf 1499191)) (node (lf 134154714497220) (lf 1107967980363235350) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093889002893308969022) (lf 1044917583901655062) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 84626873552489231146975240) (lf 927831144039825438) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12685058205) (lf 9371765730346996776988) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 17248993398) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 1071984262045827108) (lf 3522841) (lf 3522841))) (node (node (lf 52228882882575) (lf 963877534318641198) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 7822239238048180518958) (lf 117111747322053) (lf 117111747322053)) (node (lf 138554572898476) (lf 130851011411976) (lf 138554572898476) (lf 138554572898476)) (lf 3490125))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026049777679) (lf 1117005968225271886) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 88520081588236) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371822294) (lf 9003083042754686468110) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 113261375897743) (lf 963859940656201752) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515577) (lf 7822131139562495524888) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 127554154201124) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105593) (lf 130851950936086) (lf 2105593) (lf 2105593))) (node (node (lf 50031738740763) (lf 810740296400142376) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 9150566931048665137180) (lf 12819325103) (lf 12819325103)) (node (lf 778333) (lf 5534662808028219293704) (lf 778333) (lf 778333)) (node (lf 3260709) (lf 1098993765584617510) (lf 3260709) (lf 3260709))) (node (node (lf 270367) (lf 918833285130903604) (lf 270367) (lf 270367)) (node (lf 117661167575234) (lf 9372080995515052818484) (lf 117661167575234) (lf 117661167575234)) (node (lf 139654084813006) (lf 1098955282677137420) (lf 139654084813006) (lf 139654084813006)) (lf 3440987))) (node (node (node (lf 1812045835) (lf 92363473354768) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 1080981571400237142) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157712302146) (lf 88520215805966) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 136905641238713) (lf 115454224138260) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 115459056910483) (lf 783715955829489692) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416622745) (lf 9372026936926361485336) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 130849265991713) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 8781532969282489057306) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 1080956277062393896) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 466993) (lf 7600896314765679738910) (lf 466993) (lf 466993)) (node (lf 876611) (lf 1107960283042840584) (lf 876611) (lf 876611)) (node (lf 3162419) (lf 130855172161606) (lf 3162419) (lf 3162419))) (node (node (lf 1384489) (lf 918834390481076278) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 9371927876426256826426) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145137) (lf 8781541968785162420236) (lf 16175145137) (lf 16175145137)) (lf 3342691))) (node (node (node (lf 9887797121270329483274) (lf 117660831105040) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1482805) (lf 1144046259834699888) (lf 1482805) (lf 1482805)) (node (lf 51132995625029) (lf 108862456250388) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 16375513108) (lf 2072701) (lf 2072701))) (node (node (lf 87421443301523) (lf 981874339434151964) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 9297870667660967264284) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1098987171535028294) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 945863679390810148) (lf 3457297) (lf 3457297))) (node (node (lf 103914386186381) (lf 963864889196724268) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450145) (lf 8855220874082240544808) (lf 1450145) (lf 1450145)) (node (lf 132506789159081) (lf 1071931485487136776) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293509) (lf 9003083092232709718120) (lf 3293509) (lf 3293509))) (node (node (lf 127555698237576) (lf 981886984287633466) (lf 127555698237576) (lf 127555698237576)) (node (lf 12249052440094493409292) (lf 9372063014101892137072) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1675405039931916340) (lf 7305586271203111387150) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3506545)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 3020201997) (lf 963882481382768716) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967695) (lf 1044909887320236040) (lf 131405666967695) (lf 131405666967695)) (node (lf 1684415537923153974) (lf 108861181181966) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 43433863536651) (lf 810731500307120152) (lf 43433863536651) (lf 43433863536651)) (node (lf 7986470967) (lf 954862082686615568) (lf 7986470967) (lf 7986470967)) (node (lf 48934106587159) (lf 88521021112346) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114783983) (lf 10066640918) (lf 17114783983) (lf 17114783983))) (node (node (lf 101715094462601) (lf 963877533244899358) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091037) (lf 7822257242551085383708) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1157559258746617938) (lf 16980353181) (lf 16980353181)) (node (lf 3391773) (lf 945863679390810150) (lf 3391773) (lf 3391773))) (node (node (lf 86441664369572614550798350) (lf 1080971124630487086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 954875284611965122) (lf 7600959373956556062766) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 69826572574799) (lf 8781695088973470040072) (lf 69826572574799) (lf 69826572574799)) (lf 3195219))) (node (node (node (lf 1188989886728962057) (lf 100066497421366) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 104465417232526) (lf 963886879429279828) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436416017) (lf 1157540562351046668) (lf 5436416017) (lf 5436416017)) (node (lf 1144050111280234678) (lf 891795194289242132) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 44531361898509) (lf 1080947480969371672) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120639543) (lf 7822176175558769311768) (lf 8120639543) (lf 8120639543)) (node (lf 135254360342726) (lf 141303619682340) (lf 135254360342726) (lf 135254360342726)) (node (lf 3195139) (lf 9076843001849941131286) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 900827139132686376) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 9372080982320913285148) (lf 12819292319) (lf 12819292319)) (node (lf 778273) (lf 7305550239107557474312) (lf 778273) (lf 778273)) (node (lf 3211559) (lf 1099009158747635750) (lf 3211559) (lf 3211559))) (node (node (lf 1319071) (lf 954870335466537012) (lf 1319071) (lf 1319071)) (node (lf 48933166964805) (lf 8855392018564662329398) (lf 48933166964805) (lf 48933166964805)) (node (lf 139654017433774) (lf 8559964867118130970636) (lf 139654017433774) (lf 139654017433774)) (lf 3375457))) (node (node (node (lf 221195) (lf 98966985670672) (lf 221195) (lf 221195)) (node (lf 7583703057) (lf 1144031964036055126) (lf 7583703057) (lf 7583703057)) (node (lf 118211795902611) (lf 10805690382) (lf 118211795902611) (lf 118211795902611)) (node (lf 1153058410180968632) (lf 311316) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 46732801187861) (lf 878300893853155356) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 6420178592157042720796) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 13154656324) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 127553684439066) (lf 3227913) (lf 3227913))) (node (node (lf 8043618172539877081226) (lf 783720904101576748) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564861) (lf 9150422816960100646942) (lf 1564861) (lf 1564861)) (node (lf 1597603) (lf 7305586267904576503816) (lf 1597603) (lf 1597603)) (node (lf 3326259) (lf 9076843028238220197958) (lf 3326259) (lf 3326259))) (node (node (lf 57727112241189) (lf 963877534855512118) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 9371873840927309676616) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577896691) (lf 134149814779916) (lf 16577896691) (lf 16577896691)) (lf 3309929))) (node (node (node (lf 95118293049477) (lf 131948912074768) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557072917) (lf 1144052854756982908) (lf 3557072917) (lf 3557072917)) (node (lf 64327135043605) (lf 141302814277652) (lf 64327135043605) (lf 64327135043605)) (node (lf 1711438235534327868) (lf 1108000964973576212) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 118208171548823) (lf 1134996726765027356) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107771) (lf 8043537106642709839900) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 14093918290) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 945864778902454308) (lf 3195157) (lf 3195157))) (node (node (lf 990879889489084556) (lf 1135001675037114412) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 7896026211044618059816) (lf 1597507) (lf 1597507)) (node (lf 131957033337000) (lf 891787497707978760) (lf 131957033337000) (lf 131957033337000)) (lf 3227975)) (node (node (lf 3154485259) (lf 1116994973108994106) (lf 3154485259) (lf 3154485259)) (node (lf 14027432133) (lf 1319041) (lf 14027432133) (lf 14027432133)) (node (lf 139104664576181) (lf 9076473702282449567758) (lf 139104664576181) (lf 139104664576181)) (lf 3309941)))) (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1117004865827602499) (lf 1433647) (lf 1433647)) (node (lf 130855844044942) (lf 1098966828892192776) (lf 130855844044942) (lf 130855844044942)) (node (lf 136905775538391) (lf 115458251046926) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9961593105863934074890) (lf 878304192119652376) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 65424633159703) (lf 5829873772398985314328) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 945844442769276954) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118846) (lf 1098960780235423766) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 101165808427144) (lf 1116979577060089886) (lf 101165808427144) (lf 101165808427144)) (node (lf 8523341883) (lf 9297996768450533867548) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 1157560359734657128) (lf 8523604059) (lf 8523604059)) (node (lf 3359007) (lf 13288128550) (lf 3359007) (lf 3359007))) (node (node (lf 105014032031887) (lf 1135014320159031342) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 9371900848231422787630) (lf 1630279) (lf 1630279)) (node (lf 61030076637231) (lf 7305550241306580729868) (lf 61030076637231) (lf 61030076637231)) (lf 3391829))) (node (node (node (lf 110512261243017) (lf 131952334995523) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 1080980471888609364) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948559) (lf 1107974028415385612) (lf 16174948559) (lf 16174948559)) (node (lf 66528306077785) (lf 1107967979624251412) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 82208726765350394861289480) (lf 1144003925751349272) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 7600842268271616311320) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 311329) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3285391) (lf 10335059994) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603027) (lf 927833893154439208) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 6862963501421172195358) (lf 17114325151) (lf 17114325151)) (node (lf 1056849) (lf 9002650693891923230728) (lf 1056849) (lf 1056849)) (node (lf 3506473) (lf 115461874925636) (lf 3506473) (lf 3506473))) (node (node (lf 1315079681447624741) (lf 981883680853614644) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 9372080996614564446262) (lf 57729259970569) (lf 57729259970569)) (node (lf 13577380161131920359472) (lf 1098955282677268492) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3490145))) (node (node (node (lf 1155085) (lf 112161125400592) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 1117012562409111619) (lf 11879686313) (lf 11879686313)) (node (lf 133605092909203) (lf 1071934784021995534) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980336827) (lf 135247849373716) (lf 16980336827) (lf 16980336827))) (node (node (lf 1237015) (lf 878304192388087836) (lf 1237015) (lf 1237015)) (node (lf 4094124059) (lf 7379409283991684235292) (lf 4094124059) (lf 4094124059)) (node (lf 12765570287955625000986) (lf 1157560357318737988) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195149) (lf 107756703236132) (lf 3195149) (lf 3195149))) (node (node (lf 51129237069845) (lf 837764099630121004) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 7896134291938117009438) (lf 2105535) (lf 2105535)) (node (lf 66528037642281) (lf 84671522357256) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 135254024044626) (lf 3408193) (lf 3408193))) (node (node (lf 57727112224777) (lf 1135007172595253302) (lf 57727112224777) (lf 57727112224777)) (node (lf 936859236700815496) (lf 9372026966613175435342) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577880275) (lf 9076842996352382992396) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 774704907278172292) (lf 139648916504592) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64324987297813) (lf 783709901133381648) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 135250735710228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549821) (lf 84672461881366) (lf 16980549821) (lf 16980549821))) (node (node (lf 963857191877664914) (lf 783715955963707422) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094009373) (lf 9297933718055750565916) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 17248878696) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 14093533220) (lf 3162391) (lf 3162391))) (node (node (lf 1302559) (lf 837765199141748782) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9371873823335123632168) (lf 1614019) (lf 1614019)) (node (lf 16980517069) (lf 1107960283042988040) (lf 16980517069) (lf 16980517069)) (lf 3424585)) (node (node (lf 7181017099) (lf 918844288233209928) (lf 7181017099) (lf 7181017099)) (node (lf 121509793800333) (lf 1157502079175065608) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664330421) (lf 8559982882616152113166) (lf 139104664330421) (lf 139104664330421)) (lf 3277175)))) (node (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 963883580894396494) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 76974471151628) (lf 5436465229) (lf 5436465229)) (node (lf 136905775308983) (lf 135249460641806) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198828687) (lf 927831143637172248) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287310998) (lf 6198817661073102192664) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426780905495) (lf 17247289380) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056889) (lf 7748524306153106620438) (lf 1056889) (lf 1056889))) (node (node (lf 50029859676187) (lf 878296496611885096) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 8043708243428550230044) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 630578717172793352) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 15570108454) (lf 3490079) (lf 3490079))) (node (node (lf 855771900802187414) (lf 837768497676632116) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1468220762757849154) (lf 9371765743541136310324) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 140203907735759) (lf 76968364245004) (lf 140203907735759) (lf 140203907735759)) (lf 3211609))) (node (node (node (lf 900812294652502148) (lf 89620666875920) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3288719401) (lf 1144030864524427348) (lf 3288719401) (lf 3288719401)) (node (lf 1080978823360118984) (lf 1157507577135939598) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 113643749955257345633878072) (lf 2550431764) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 82209907429036952849055752) (lf 756694358065217564) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 9371765728147973521432) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 115459526115366) (lf 5973401625) (lf 5973401625)) (node (lf 3350935) (lf 1098962979258679322) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820747) (lf 963862690173468712) (lf 120407194820747) (lf 120407194820747)) (node (lf 1056831) (lf 6863008537417445982238) (lf 1056831) (lf 1056831)) (node (lf 1810593) (lf 74769340989448) (lf 1810593) (lf 1810593)) (node (lf 3244331) (lf 135253084520516) (lf 3244331) (lf 3244331))) (node (node (lf 30239724216359) (lf 1135006073083625524) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 8043735281518988918842) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507192074449) (lf 107761535320076) (lf 132507192074449) (lf 132507192074449)) (lf 3195235))) (node (node (node (lf 42333143965709) (lf 116553870237712) (lf 42333143965709) (lf 42333143965709)) (node (lf 168229171806260) (lf 1117024657037197379) (lf 168229171806260) (lf 168229171806260)) (node (lf 8929206032956583854226) (lf 1098956383061966862) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139654890143930) (lf 1098987168514752532) (lf 139654890143930) (lf 139654890143930))) (node (node (lf 47832447049751) (lf 927827290380328988) (lf 47832447049751) (lf 47832447049751)) (node (lf 483355) (lf 7895918118056491204636) (lf 483355) (lf 483355)) (node (lf 121510733439131) (lf 17248600134) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244303) (lf 134148203528228) (lf 3244303) (lf 3244303))) (node (node (lf 85835946946058649289785356) (lf 918841537910636588) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2105533) (lf 9371927861033094037534) (lf 2105533) (lf 2105533)) (node (lf 1621357445551554600) (lf 891787497707962376) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522881) (lf 134156391448686) (lf 3522881) (lf 3522881))) (node (node (lf 128105521160329) (lf 918836589504331834) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 9372026971011221946454) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 1098956382188765198) (lf 68727597867061) (lf 68727597867061)) (lf 3408241))) (node (node (node (lf 7527046286980775231620) (lf 711652308504789016) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134153036562613) (lf 711654505045000208) (lf 134153036562613) (lf 134153036562613)) (node (lf 134705007206597) (lf 1044917583901630486) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549853) (lf 882787994900398102) (lf 16980549853) (lf 16980549853))) (node (node (lf 1253401) (lf 837759151492251678) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 7822230220953321111580) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 17248927854) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 16509747236) (lf 3408153) (lf 3408153))) (node (node (lf 34636696870927) (lf 927848737299611694) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 9371765739143089799212) (lf 46734412161093) (lf 46734412161093)) (node (lf 16913400012) (lf 8560181037701221892104) (lf 16913400012) (lf 16913400012)) (lf 3375437)) (node (node (lf 7181131787) (lf 981894680869027912) (lf 7181131787) (lf 7181131787)) (node (lf 1695823) (lf 74769341095944) (lf 1695823) (lf 1695823)) (node (lf 1135041812513849524) (lf 1044913185855143950) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3408249))))) (node (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 927853684363739212) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 9127862280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440148023) (lf 1071934784022036494) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863553039) (lf 783715955561054232) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655847) (lf 774706000279355408) (lf 3825655847) (lf 3825655847)) (node (lf 134155184283844) (lf 1157560354231730198) (lf 134155184283844) (lf 134155184283844)) (node (lf 14093889002893308837950) (lf 1071939182068531222) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 84628054252200188107210772) (lf 954852741804097566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091061) (lf 7379535384781250838556) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 1044950569250865185) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 1108013059601661988) (lf 3244315) (lf 3244315))) (node (node (lf 86440483642843358226989070) (lf 981880387217866798) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 112713432342661) (lf 9150404811357684154414) (lf 112713432342661) (lf 112713432342661)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999)) (lf 3359055))) (node (node (node (lf 40134926016521) (lf 89620398759960) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943850287122137102) (lf 1117005965339246659) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965261) (lf 10805673996) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371822262) (lf 9076870019049658892302) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 927837191354310794) (lf 981874339165716504) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825655861) (lf 7895918115857467949080) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 141302814277668) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105585) (lf 134150485868566) (lf 2105585) (lf 2105585))) (node (node (lf 50031738707979) (lf 819747502097350696) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325087) (lf 9298140883638609985564) (lf 12819325087) (lf 12819325087)) (node (lf 778329) (lf 5682236760618164142088) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 1108000964973576230) (lf 3309861) (lf 3309861))) (node (node (lf 270365) (lf 918841538447507508) (lf 270365) (lf 270365)) (node (lf 117661570228418) (lf 8043618185729653817398) (lf 117661570228418) (lf 117661570228418)) (node (lf 139654084812974) (lf 1107962482066096140) (lf 139654084812974) (lf 139654084812974)) (lf 3490139))) (node (node (node (lf 106507) (lf 94568939094032) (lf 106507) (lf 106507)) (node (lf 7583703085) (lf 1117010366271782998) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846519874) (lf 78073982926862) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 1153058410315284712) (lf 127550328438804) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29139004497941) (lf 783712101566103580) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 9372080980121890029592) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 134151224066086) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 9076680874462378754074) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263826) (lf 1116985077504344104) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1056825) (lf 7896044219945569435678) (lf 1056825) (lf 1056825)) (node (lf 23757406274) (lf 675614713312362504) (lf 23757406274) (lf 23757406274)) (node (lf 3195187) (lf 134153707094086) (lf 3195187) (lf 3195187))) (node (node (lf 26940786663461) (lf 927841589735833654) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 9372026955618059157562) (lf 114912455614601) (lf 114912455614601)) (node (lf 16174948529) (lf 115458116829196) (lf 16174948529) (lf 16174948529)) (lf 3178857))) (node (node (node (lf 9887797121271134789642) (lf 119857706909712) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825639461) (lf 1135043456478969976) (lf 3825639461) (lf 3825639461)) (node (lf 64327135158341) (lf 1318932) (lf 64327135158341) (lf 64327135158341)) (node (lf 1711438235534524508) (lf 16509747220) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 100615582834835) (lf 981891931620196380) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094124085) (lf 9371657643955939688476) (lf 4094124085) (lf 4094124085)) (node (lf 6241869909) (lf 1157559257941311558) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 1044942872669356068) (lf 3490065) (lf 3490065))) (node (node (lf 121506572230797) (lf 981879287706239020) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 9150368779262130241576) (lf 2105521) (lf 2105521)) (node (lf 136904835670185) (lf 1098953083654012936) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342661) (lf 9076870068527682142312) (lf 3342661) (lf 3342661))) (node (node (lf 1044936280432255112) (lf 981886979388497978) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1495239061920055308) (lf 9372081028500401651824) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1675407238955171892) (lf 82472901722126) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 11879686285) (lf 981896879892283468) (lf 11879686285) (lf 11879686285)) (node (lf 131405532684431) (lf 1044923633363648520) (lf 131405532684431) (lf 131405532684431)) (node (lf 1684412239320891446) (lf 8560181040999756775438) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 43433863667727) (lf 819744752580083736) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691307031) (lf 981886979388424208) (lf 3691307031) (lf 3691307031)) (node (lf 65426915254295) (lf 891797397272313882) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783935) (lf 945838390623125526) (lf 17114783935) (lf 17114783935))) (node (node (lf 87971199107208) (lf 981874339568369694) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564735) (lf 8043618171436002656284) (lf 1564735) (lf 1564735)) (node (lf 9298154428528259072156) (lf 1108000967859552338) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3440925) (lf 1044942872669356070) (lf 3440925) (lf 3440925))) (node (node (lf 86441664369572614550765582) (lf 1116988376039227438) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 918844288368394372) (lf 8855337970971087274030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69826572574767) (lf 9003056017858387312648) (lf 69826572574767) (lf 69826572574767)) (lf 3277139))) (node (node (node (lf 92919001325701) (lf 102265520676922) (lf 92919001325701) (lf 92919001325701)) (node (lf 130854635831471) (lf 963886881576763476) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965201) (lf 1157552656979132428) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 10066509844) (lf 2039929) (lf 2039929))) (node (node (lf 26939175854089) (lf 1116982327987077144) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639465) (lf 7895963151853741735960) (lf 3825639465) (lf 3825639465)) (node (lf 118211594469526) (lf 135247849357345) (lf 118211594469526) (lf 118211594469526)) (node (lf 3219847) (lf 9003083047152732979222) (lf 3219847) (lf 3219847))) (node (node (lf 102815008792731) (lf 918826693899681832) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 6715371534432717832222) (lf 17114325175) (lf 17114325175)) (node (lf 761945) (lf 78074452492296) (lf 761945) (lf 761945)) (node (lf 3260711) (lf 1108019656671526950) (lf 3260711) (lf 3260711))) (node (node (lf 1319069) (lf 963869287243235380) (lf 1319069) (lf 1319069)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 1974385) (lf 8781325796003048243212) (lf 1974385) (lf 1974385)) (lf 3408225))) (node (node (node (lf 9597722763) (lf 100066497314832) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 1144031966183538774) (lf 11879702701) (lf 11879702701)) (node (lf 120410819158163) (lf 9530515470) (lf 120410819158163) (lf 120410819158163)) (node (lf 17114833139) (lf 115454224154644) (lf 17114833139) (lf 17114833139))) (node (node (lf 1243039678521868309) (lf 819744752848519196) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 9150418326558640242840) (lf 6641539521041959993372) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 51133398278171) (lf 17248583748) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293449) (lf 130852219371546) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 9297996769550045495326) (lf 1564857) (lf 1564857)) (node (lf 16241934498) (lf 82472499068936) (lf 16241934498) (lf 16241934498)) (node (lf 3424565) (lf 127557442535506) (lf 3424565) (lf 3424565))) (node (node (lf 26940786663433) (lf 981884785264377910) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9372026963314640552008) (lf 128106595131529) (lf 128106595131529)) (node (lf 2007283) (lf 135249326424076) (lf 2007283) (lf 2007283)) (lf 3342697))) (node (node (node (lf 112710479093893) (lf 136350381572112) (lf 112710479093893) (lf 112710479093893)) (node (lf 7852171301) (lf 1144052856904466556) (lf 7852171301) (lf 7852171301)) (node (lf 102762974726248130400632900) (lf 134148203487252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 14020102025498824769596) (lf 1099005860212703252) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 118209782161559) (lf 1144003926019784732) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 6862963500321660567580) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 15570108449) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 1044943972181000228) (lf 3277077) (lf 3277077))) (node (node (lf 990895282853224602) (lf 1144008874291871788) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 9371765736944066543656) (lf 565315) (lf 565315)) (node (lf 136355079848104) (lf 9127116808) (lf 136355079848104) (lf 136355079848104)) (lf 3293511)) (node (node (lf 7181033517) (lf 1135009371618508858) (lf 7181033517) (lf 7181033517)) (node (lf 114912724033677) (lf 141302814277665) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028053) (lf 693632410356760590) (lf 139104933028053) (lf 139104933028053)) (lf 3342709)))) (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 1135019267223158860) (lf 3288719399) (lf 3288719399)) (node (lf 1071971074416623758) (lf 1157559253780561928) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 136905775538359) (lf 127552879132686) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 9961593105864873598986) (lf 900809545872900120) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802102669463) (lf 6862891440528599253016) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003799) (lf 1157552657918656538) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105473) (lf 1107967979624382486) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 1134996726899245086) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 9371783744745506291740) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 1108019659557224564) (lf 6376087583) (lf 6376087583)) (node (lf 3408159) (lf 945864778902454310) (lf 3408159) (lf 3408159))) (node (node (lf 105014031999119) (lf 1144009973803499566) (lf 105014031999119) (lf 105014031999119)) (node (lf 47834058006599) (lf 9150666020136072118318) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826438094895) (lf 78074720927756) (lf 69826438094895) (lf 69826438094895)) (lf 3424597))) (node (node (node (lf 92369178402948) (lf 139648916504643) (lf 92369178402948) (lf 92369178402948)) (node (lf 130854635823246) (lf 1117009266760155220) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027432137) (lf 88520215658510) (lf 14027432137) (lf 14027432137)) (node (lf 66528306077753) (lf 10334978068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 82209907356971112272592904) (lf 734173611149213724) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 6862999526919656341528) (lf 8120639529) (lf 8120639529)) (node (lf 5973401685) (lf 1318950) (lf 5973401685) (lf 5973401685)) (node (lf 3293443) (lf 945840589646364698) (lf 3293443) (lf 3293443))) (node (node (lf 102814874558603) (lf 927833887450095656) (lf 102814874558603) (lf 102814874558603)) (node (lf 9371806279240076607646) (lf 7527046288075924013086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106390194915959185433296928) (lf 9076437670186895654920) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 127556503011396) (lf 3522857) (lf 3522857))) (node (node (lf 160531650773029) (lf 1080962877555081268) (lf 160531650773029) (lf 160531650773029)) (node (lf 57729796874249) (lf 8043681238323460374586) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194345) (lf 9395552268) (lf 16175194345) (lf 16175194345)) (lf 3514795))) (node (node (node (lf 42332338626571) (lf 112155286855696) (lf 42332338626571) (lf 42332338626571)) (node (lf 16174686381) (lf 1135026963804553306) (lf 16174686381) (lf 16174686381)) (node (lf 8929206034056162730178) (lf 1071945231530573838) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17114554555) (lf 13153894420) (lf 17114554555) (lf 17114554555))) (node (node (lf 30238650343447) (lf 900809546141335580) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124059) (lf 7526983236581629083676) (lf 4094124059) (lf 4094124059)) (node (lf 12765570287955625000986) (lf 13288128545) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 311332) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025421) (lf 900814494413422636) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 8855419026968287068190) (lf 1548473) (lf 1548473)) (node (lf 62129453998121) (lf 8559982879317617229832) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 130857453863016) (lf 3440961) (lf 3440961))) (node (node (lf 89464347826477860678582280) (lf 1144014371850010678) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1044945627757707400) (lf 9372081009808703979598) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1990867) (lf 9076897039547911536652) (lf 1990867) (lf 1990867)) (lf 3309935))) (node (node (node (lf 918820095354028164) (lf 734172511369134104) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593222676) (lf 927825091356721168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785989) (lf 141297310810134) (lf 121510330785989) (lf 121510330785989)) (node (lf 2072797) (lf 8781343815899115896854) (lf 2072797) (lf 2072797))) (node (node (lf 963870386017198226) (lf 810737553727979550) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107757) (lf 6862972507520915324956) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 15972810785) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 15570108452) (lf 3211543) (lf 3211543))) (node (node (lf 17044242358287) (lf 900815593925050414) (lf 17044242358287) (lf 17044242358287)) (node (lf 1630403) (lf 9372026945722454507560) (lf 1630403) (lf 1630403)) (node (lf 16980517037) (lf 107761266884616) (lf 16980517037) (lf 16980517037)) (lf 3457353)) (node (node (lf 3959808011) (lf 927851485340483656) (lf 3959808011) (lf 3959808011)) (node (lf 13758931085) (lf 141296371138568) (lf 13758931085) (lf 13758931085)) (node (lf 1135043461982863572) (lf 8781343811501069385742) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3309943)))) (node (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 963883583041880142) (lf 7449468967) (lf 7449468967)) (node (lf 5436465225) (lf 141296639574028) (lf 5436465225) (lf 5436465225)) (node (lf 140204310421719) (lf 8781596013080202592270) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95668115988618) (lf 927825091357073432) (lf 95668115988618) (lf 95668115988618)) (node (lf 135252279746710) (lf 6420178589958019465240) (lf 135252279746710) (lf 135252279746710)) (node (lf 103366625961301253300994070) (lf 1318948) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056881) (lf 9076689879462610255894) (lf 1056881) (lf 1056881))) (node (node (lf 50031738724379) (lf 783718705078321192) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 8043735265026314502172) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 76974940848136) (lf 8523604047) (lf 8523604047)) (node (lf 3522847) (lf 15972810790) (lf 3522847) (lf 3522847))) (node (node (lf 855771900802187406) (lf 900818892459933748) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118211393167559) (lf 7822257255745224917044) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203907735727) (lf 882782497342128140) (lf 140203907735727) (lf 140203907735727)) (lf 3293529))) (node (node (node (lf 109962438312073) (lf 85766403489808) (lf 109962438312073) (lf 109962438312073)) (node (lf 3288719377) (lf 1144030866671910996) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 725164211931660302) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 107756703219732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10403111059) (lf 878294296783290396) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 8043618169236979400728) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 127550328455201) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 1107970178647638042) (lf 3416479) (lf 3416479))) (node (node (lf 120409073901723) (lf 963862685005930536) (lf 120409073901723) (lf 120409073901723)) (node (lf 499769) (lf 7600878300367170224158) (lf 499769) (lf 499769)) (node (lf 2105553) (lf 9126969352) (lf 2105553) (lf 2105553)) (node (lf 3260715) (lf 9003083072441500418116) (lf 3260715) (lf 3260715))) (node (node (lf 161631296618535) (lf 1144013272338382900) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455614661) (lf 8855419042361449857082) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192074417) (lf 7748515293456293724172) (lf 132507192074417) (lf 132507192074417)) (lf 3228003))) (node (node (node (lf 42334217707533) (lf 116561319460880) (lf 42334217707533) (lf 42334217707533)) (node (lf 20535754804) (lf 1135039058432458864) (lf 20535754804) (lf 20535754804)) (node (lf 8929206034056095482002) (lf 141297310679060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139654889947322) (lf 14093533204) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1252047977422454807) (lf 954852741669879836) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12685107355) (lf 8043492070646436053020) (lf 12685107355) (lf 12685107355)) (node (lf 14832853147) (lf 945864784204152902) (lf 14832853147) (lf 14832853147)) (node (lf 3375377) (lf 135247849373732) (lf 3375377) (lf 3375377))) (node (node (lf 85837127663781805736280084) (lf 927836092177694764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 9372026940224896368670) (lf 1515697) (lf 1515697)) (node (lf 1621361843598065704) (lf 9127100424) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3547567) (lf 135255903092846) (lf 3547567) (lf 3547567))) (node (node (lf 101166882300040) (lf 927843788759089210) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528305913909) (lf 5682272792713718054926) (lf 66528305913909) (lf 66528305913909)) (lf 3441009))) (node (node (node (lf 918828892453707908) (lf 756694357796782104) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16376070325) (lf 837755296490422288) (lf 16376070325) (lf 16376070325)) (node (lf 1098999269653364932) (lf 1157555956185153558) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980353213) (lf 891795194289356822) (lf 16980353213) (lf 16980353213))) (node (node (lf 13745439023113) (lf 878304192522305566) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 8043591149838238384156) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 16375881844) (lf 16980353243) (lf 16980353243)) (node (lf 3424537) (lf 1044950569250865188) (lf 3424537) (lf 3424537))) (node (node (lf 52228882915343) (lf 954858789453594670) (lf 52228882915343) (lf 52228882915343)) (node (lf 1459208065542299714) (lf 8043618180232095678508) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16913399980) (lf 8781541966586139164680) (lf 16913399980) (lf 16913399980)) (lf 3391821)) (node (node (lf 1342104577880981514) (lf 1080973872671359048) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 61028197523471) (lf 88519813152776) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982617780) (lf 1071934784022020110) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 3288703013) (lf 954875282128011340) (lf 3288703013) (lf 3288703013)) (node (lf 131405666967751) (lf 945844441561317384) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826975031351) (lf 1098956382188912654) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 25840603750411) (lf 878297595049787416) (lf 25840603750411) (lf 25840603750411)) (node (lf 4228309031) (lf 837756396002066448) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 88521021095962) (lf 1761367) (lf 1761367)) (node (lf 14093889002892771967038) (lf 1107967979624366102) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 84628054252200188107210760) (lf 954870333990141982) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12684992669) (lf 7527109337371195686940) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 1044950573076250706) (lf 16980353229) (lf 16980353229)) (node (lf 3277083) (lf 1108019656671526948) (lf 3277083) (lf 3277083))) (node (node (lf 86441664234464075638292494) (lf 981891932828155950) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111478853765) (lf 9297978763947629002798) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826572574827) (lf 135249057988616) (lf 69826572574827) (lf 69826572574827)) (lf 3457359))) (node (node (node (lf 40134926082057) (lf 92369916026920) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221903) (lf 1135020366734786638) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448785) (lf 17248124940) (lf 5436448785) (lf 5436448785)) (node (lf 1117028513516011702) (lf 693636807732150292) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 9346855575561) (lf 981868287690825752) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 6641584554839210524696) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 141303216980004) (lf 135804116164759) (lf 135804116164759)) (node (lf 3162371) (lf 135249997512726) (lf 3162371) (lf 3162371))) (node (node (lf 10404224882845128286218) (lf 837761900606865448) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325179) (lf 9371927859933582409756) (lf 17114325179) (lf 17114325179)) (node (lf 778321) (lf 639585916293333000) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 1071984262045827110) (lf 3326245) (lf 3326245))) (node (node (lf 270361) (lf 927840490224205876) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 9371846809433940754486) (lf 1646665) (lf 1646665)) (node (lf 131957436039342) (lf 7231799293808627335180) (lf 131957436039342) (lf 131957436039342)) (lf 3539291))) (node (node (node (lf 1812062219) (lf 95668450738192) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 1117010363385823299) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 141296773939214) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153058410315284664) (lf 134148203511828) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 6198817663272125448220) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 141303619682342) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 108861986488346) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539944263818) (lf 1134999476013858856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 401441) (lf 8043618172535514284062) (lf 401441) (lf 401441)) (node (lf 1990851) (lf 675614713446580232) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 135253218738246) (lf 3277107) (lf 3277107))) (node (node (lf 31338833174565) (lf 954863187500105782) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 9372080998813587701818) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789224625) (lf 127552744914956) (lf 132506789224625) (lf 132506789224625)) (lf 3211625))) (node (node (node (lf 112710479093899) (lf 119852807774224) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094074917) (lf 1144050655733727352) (lf 4094074917) (lf 4094074917)) (node (lf 46734814781461) (lf 115459526115348) (lf 46734814781461) (lf 46734814781461)) (node (lf 1711438235534524476) (lf 1044950569250865172) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 118207768879251) (lf 1080953531236483100) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094124077) (lf 6641584557038233780252) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 14093533217) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 1098986069003108388) (lf 3522833) (lf 3522833))) (node (node (lf 121508719730843) (lf 1080958479508570156) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105505) (lf 9371729708147047514152) (lf 2105505) (lf 2105505)) (node (lf 136355549880520) (lf 1107960283042971656) (lf 136355549880520) (lf 136355549880520)) (lf 3162439)) (node (node (lf 1044936280432255112) (lf 981891933633462330) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1495245659191222284) (lf 9372081032898448162936) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 139104933028083) (lf 7748308128972945932302) (lf 139104933028083) (lf 139104933028083)) (lf 3178869)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 12684992653) (lf 1080976071694614604) (lf 12684992653) (lf 12684992653)) (node (lf 130855844044998) (lf 1157552656710696968) (lf 130855844044998) (lf 130855844044998)) (node (lf 1684415537855774774) (lf 8781541969884674048014) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 9961448981879765196810) (lf 837759151089598488) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7986405415) (lf 1144046255204073488) (lf 7986405415) (lf 7986405415)) (node (lf 65427317907539) (lf 10335035418) (lf 65427317907539) (lf 65427317907539)) (node (lf 17114718399) (lf 1044917583901671446) (lf 17114718399) (lf 17114718399))) (node (node (lf 101165808427158) (lf 1080953531370700830) (lf 101165808427158) (lf 101165808427158)) (node (lf 4228341815) (lf 8855274910680699322396) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1157559260223012968) (lf 6376087639) (lf 6376087639)) (node (lf 3473693) (lf 1098986069003108390) (lf 3473693) (lf 3473693))) (node (node (lf 87421577519247) (lf 1116988373153112110) (lf 87421577519247) (lf 87421577519247)) (node (lf 954873085387358340) (lf 9150485876150976970798) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129856700463) (lf 9076842994153359736840) (lf 62129856700463) (lf 62129856700463)) (lf 3293523))) (node (node (node (lf 110511187370117) (lf 113260637044803) (lf 110511187370117) (lf 110511187370117)) (node (lf 130853696299150) (lf 981901277938794580) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027448525) (lf 1098966829160628236) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393833) (lf 945838390622994452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361898505) (lf 1116976278525206552) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639449) (lf 7895981166252251250712) (lf 3825639449) (lf 3825639449)) (node (lf 135254360342678) (lf 135250735710244) (lf 135254360342678) (lf 135254360342678)) (node (lf 3227907) (lf 9076897045045469675542) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 918826688061136936) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 6862945487022662680606) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 8559928836122088685576) (lf 761937) (lf 761937)) (node (lf 3309863) (lf 108864805060676) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 963877534721294388) (lf 1319065) (lf 1319065)) (node (lf 40136939708425) (lf 9372026953419035902006) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323012656) (lf 84671790792716) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3440993))) (node (node (node (lf 10403029131) (lf 102265520603152) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 1080983768276009050) (lf 11879702697) (lf 11879702697)) (node (lf 133604958691475) (lf 17248141326) (lf 133604958691475) (lf 133604958691475)) (node (lf 17114833115) (lf 127550328455188) (lf 17114833115) (lf 17114833115))) (node (node (lf 1243039680132481045) (lf 837759151358033948) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1531963) (lf 6715326497336932417564) (lf 1531963) (lf 1531963)) (node (lf 52232909905947) (lf 945863684692525124) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 134150754304026) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 878300894926897196) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 9371783745845017919518) (lf 1564849) (lf 1564849)) (node (lf 1908841) (lf 8559964864919107715080) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 130855977467986) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241161) (lf 1080963977066709046) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 9372081006510169096264) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443662547) (lf 9076743917160580661260) (lf 16443662547) (lf 16443662547)) (lf 3211631))) (node (node (node (lf 112711552835717) (lf 138549404860432) (lf 112711552835717) (lf 112711552835717)) (node (lf 7852171285) (lf 711652306021711888) (lf 7852171285) (lf 7852171285)) (node (lf 102762089264516544363790356) (lf 134149076582420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072821) (lf 693636808403271702) (lf 2072821) (lf 2072821))) (node (node (lf 118209782210711) (lf 756694358199435294) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 7822194192156302082076) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 15570575464) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 1098987168514752548) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939724) (lf 810743601377476654) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 8043618178033072422952) (lf 581699) (lf 581699)) (node (lf 1117024664621220008) (lf 1044909887320277000) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3342663)) (node (node (lf 3959791627) (lf 1144016570873266234) (lf 3959791627) (lf 3959791627)) (node (lf 14027432077) (lf 134151224172660) (lf 14027432077) (lf 14027432077)) (node (lf 139104933028021) (lf 693632410490978318) (lf 139104933028021) (lf 139104933028021)) (lf 3211639)))) (node (node (node (node (lf 873787397950750852) (lf 3539325) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719375) (lf 1144026466477916236) (lf 3288719375) (lf 3288719375)) (node (lf 130855776862350) (lf 725157614727577612) (lf 130855776862350) (lf 130855776862350)) (node (lf 140204444672215) (lf 130851414065166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938911371) (lf 918823944382414872) (lf 96217938911371) (lf 96217938911371)) (node (lf 104465954168982) (lf 7895909108658213191704) (lf 104465954168982) (lf 104465954168982)) (node (lf 65427317907527) (lf 1157560354500165658) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056895) (lf 107762206408726) (lf 1056895) (lf 1056895))) (node (node (lf 17044376608779) (lf 1144003926154002462) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228309023) (lf 8043681221830785957916) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 630578715964833800) (lf 6376054863) (lf 6376054863)) (node (lf 3440927) (lf 1107994367903711270) (lf 3440927) (lf 3440927))) (node (node (lf 7010483411371519295630) (lf 819754099167117364) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1468216364308684866) (lf 9372026949020989390894) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 13503521126143666798638) (lf 8559928838321111941132) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3359063))) (node (node (node (lf 109961364447364) (lf 89620398407696) (lf 109961364447364) (lf 109961364447364)) (node (lf 1450033) (lf 1117009263874179139) (lf 1450033) (lf 1450033)) (node (lf 16174948557) (lf 141296773791758) (lf 16174948557) (lf 16174948557)) (node (lf 113643749955258445950812216) (lf 945840589646282772) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 82209907429036952849072140) (lf 711654507528044572) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 7822230218754297856024) (lf 8120639513) (lf 8120639513)) (node (lf 5973401673) (lf 1056806) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 1098962979258662938) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 954855490918711336) (lf 120409073885339) (lf 120409073885339)) (node (lf 516157) (lf 8043555122140730982430) (lf 516157) (lf 516157)) (node (lf 1810641) (lf 693629111150739464) (lf 1810641) (lf 1810641)) (node (lf 3162411) (lf 130855037943876) (lf 3162411) (lf 3162411))) (node (node (lf 160532187643941) (lf 1116991674574110772) (lf 160532187643941) (lf 160532187643941)) (node (lf 99135164195684672269221896) (lf 8043699252721969889338) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175194321) (lf 1071933684510408716) (lf 16175194321) (lf 16175194321)) (lf 3539297))) (node (node (node (lf 42334217674763) (lf 113260637044752) (lf 42334217674763) (lf 42334217674763)) (node (lf 16174686377) (lf 1144034163059310682) (lf 16174686377) (lf 16174686377)) (node (lf 8043744303020015894674) (lf 1071934785297694734) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309248187) (lf 1098986069003108372) (lf 16309248187) (lf 16309248187))) (node (node (lf 47830836387863) (lf 918823944650850332) (lf 47830836387863) (lf 47830836387863)) (node (lf 516155) (lf 7600770212876601507868) (lf 516155) (lf 516155)) (node (lf 1558297154291458074) (lf 13288874054) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3162383) (lf 127550328455204) (lf 3162383) (lf 3162383))) (node (node (lf 51129237069837) (lf 900827139401121836) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 9150566932148176764958) (lf 1548465) (lf 1548465)) (node (lf 66527500509225) (lf 74769341120520) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 134155988795496) (lf 3473729) (lf 3473729))) (node (node (lf 89464347826477860678565896) (lf 1144021519950659638) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1044949476249747592) (lf 9372026969911710318676) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2007157) (lf 9529622542) (lf 2007157) (lf 2007157)) (lf 3342703))) (node (node (node (lf 918828891447050372) (lf 702645109250031640) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12617973941) (lf 963853888912556048) (lf 12617973941) (lf 12617973941)) (node (lf 134705007206611) (lf 1157533965952270358) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072765) (lf 9076491721079005593622) (lf 2072765) (lf 2072765))) (node (node (lf 963870386419859607) (lf 810734798842003486) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 8043564128240474112028) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 15973228654) (lf 8389369885) (lf 8389369885)) (node (lf 3277079) (lf 15972810788) (lf 3277079) (lf 3277079))) (node (node (lf 34636696870935) (lf 918829992434565166) (lf 34636696870935) (lf 34636696870935)) (node (lf 1728707) (lf 9372062974519473537064) (lf 1728707) (lf 1728707)) (node (lf 16174915757) (lf 8560172030501967134728) (lf 16174915757) (lf 16174915757)) (lf 3490121)) (node (node (lf 7181131823) (lf 954873083104755784) (lf 7181131823) (lf 7181131823)) (node (lf 14832738445) (lf 725162012505718792) (lf 14832738445) (lf 14832738445)) (node (lf 1135043461982863540) (lf 78067876003854) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3342711)))) (node (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 981897979403911246) (lf 7449600047) (lf 7449600047)) (node (lf 7583965263) (lf 1157507577001721868) (lf 7583965263) (lf 7583965263)) (node (lf 135805995245751) (lf 8781695092272004923406) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 113260302033034) (lf 954852741401444376) (lf 113260302033034) (lf 113260302033034)) (node (lf 1107989974287310998) (lf 6862900447727854010392) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151126) (lf 2105380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105599) (lf 115458787917846) (lf 2105599) (lf 2105599))) (node (node (lf 32437673615371) (lf 783718698635870248) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341855) (lf 8043744272225569259548) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 8559919828922833928200) (lf 6375989279) (lf 6375989279)) (node (lf 3178789) (lf 16375513126) (lf 3178789) (lf 3178789))) (node (node (lf 855771900802154638) (lf 900827139937992756) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 963883583378350274) (lf 8043618184630142189620) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 132507191861423) (lf 9395404812) (lf 132507191861423) (lf 132507191861423)) (lf 3359067))) (node (node (node (lf 1138699) (lf 89620801110032) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 981902377450422358) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 693632416597884942) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 108856349065236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 7896134288639582126104) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 127554154201126) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 107762474844186) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 981877088682983464) (lf 120409073868947) (lf 120409073868947)) (node (lf 499761) (lf 7379535385880762466334) (lf 499761) (lf 499761)) (node (lf 1712289) (lf 1044909887320129544) (lf 1712289) (lf 1712289)) (node (lf 3309867) (lf 115462009143366) (lf 3309867) (lf 3309867))) (node (node (lf 161631833489447) (lf 837769597188259894) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147973) (lf 9150566947541339553850) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507191877809) (lf 8781532961585907662860) (lf 132507191877809) (lf 132507191877809)) (lf 3260771))) (node (node (node (lf 42334217805837) (lf 117658683621392) (lf 42334217805837) (lf 42334217805837)) (node (lf 20535787572) (lf 1144046257687216240) (lf 20535787572) (lf 20535787572)) (node (lf 1744981) (lf 17247272980) (lf 1744981) (lf 1744981)) (node (lf 138554707230906) (lf 15570108436) (lf 138554707230906) (lf 138554707230906))) (node (node (lf 1252047979033067543) (lf 954870333855924252) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325083) (lf 8855148809891132719132) (lf 12819325083) (lf 12819325083)) (node (lf 14698569883) (lf 1044943972181000225) (lf 14698569883) (lf 14698569883)) (node (lf 3408145) (lf 891820483057057828) (lf 3408145) (lf 3408145))) (node (node (lf 85837127663781805736280076) (lf 954857689941966892) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 9372080983420424912926) (lf 1515681) (lf 1515681)) (node (lf 136905372803273) (lf 945830694041714696) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178821) (lf 135256305746036) (lf 3178821) (lf 3178821))) (node (node (lf 127555698294953) (lf 954865386523361338) (lf 127555698294953) (lf 127555698294953)) (node (lf 51132458639373) (lf 9372026973210245202010) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727329169461) (lf 675618011847245838) (lf 68727329169461) (lf 68727329169461)) (lf 3457393))) (node (node (node (lf 1171471) (lf 756688304778575896) (lf 1171471) (lf 1171471)) (node (lf 16376103093) (lf 954848888546885648) (lf 16376103093) (lf 16376103093)) (node (lf 120960574963908) (lf 1157559254720086038) (lf 120960574963908) (lf 120960574963908)) (node (lf 2089087) (lf 10066624534) (lf 2089087) (lf 2089087))) (node (node (lf 31337759301653) (lf 900809546275553310) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091067) (lf 6863008536317934354460) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 17248977012) (lf 14832853149) (lf 14832853149)) (node (lf 3473689) (lf 1098993765584617508) (lf 3473689) (lf 3473689))) (node (node (lf 52231030431771) (lf 954870335063883822) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463588810818) (lf 9372026947921477763116) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 16107798700) (lf 115457848393736) (lf 16107798700) (lf 16107798700)) (lf 3440973)) (node (node (lf 1342130966160048138) (lf 1117002669690388552) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 12322920488879407095878) (lf 141296371286024) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 2023543) (lf 1107963581577854990) (lf 2023543) (lf 2023543)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p32893 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x425629c83f8a127200c848c7b50e01423e11f85b2a11b30541d78cd0a0f303b4088507185ee0582581c5db1605331e663836106a631fc14b907096e31a9434f8b710aa241e25b8c6a50d3e2dc45e6508ba1061eaa844c535210f1bf43ff87ae8d831b0437150858fb2420e40d8712a10304243858160a0ff1d143f7c8090fdd41f67dd825ca0f71a8c35085490bed41e62ab8b7496e3154c5b850778d461a8434f8be70c0a2f722b7c6a50d4615bc34f8be315862dd45e68557004e303a83ac3cd071941ce82a81b6a0e30a344eb506f8d8a1b9a836cf7d0a8941ae35186a10a7217dc2fe85cf08fd41a6027816ca0cf0a1c7f95065851e275a3dcc7b90a89418e1b0835b04ed1c2e385880f0df5418636087dea0bf0d841ad85d705013f4e35286a30ad200cc2b34bb18d461a7c3124baf8c760eec3bac8010fc21dd25d6c6c50e692e9e05e801696f70e0c2424abb9f2a1d9a4ebc69f0d462ec435286a10a7215ec4eb8abb097e130c5d68ba7070611fa5b6c24b085a16ca581c2f10cd92aee4eb86a50d4215ec2be869f0a720d9c1ad8fd315762c0c038817095772dec34f86a317621a945d786a117661a541b3836109ee0bdc336905d101a0d0c15a82b70d7a2db455d87db022616cc0198429174d3f4e34f86a317621a845d985390bae17647e9505d85ee13dc31d866d20b71fec82cc80f1019415639287638f521d8a5bdcb7b13af1a7c4ea89d71a1717542a64b9b8b0a08c25bdc69f0d4a2ebc3518bb10aa22e9c35090550af62e6c1fa83830d421a7c5d986a316f62ec25cdc36106b60a045cd47038d8a1c0a5cdc69f0d462ec43508bb31736176c685853908fa33445d6846718e1415682a853908fe415e35186a106c20d6c82950558d4a1a842bd869f175e1a8c5d88551174e0d841ad838320a709dc2fe4cab87ea01d23afc5450ebe30c640387b896f72eb42ec8c310d3e0d941ad8cab0422082c5bd47698baa1da2828c0510295413e35286a10af51e3622286b180061e343e986b0a09b063c0a1504b8a7a007400c83d8a0931ca4363c8070d8d1da6350869f0cb2137c7cc47318e621da41cc5047894a0e92822c2730371410e34f854082730c9409c819ca0831584325503f84a60772579d03f05d60b9c579503f95da0bd4589503d8d3612e42878534a0770d2431c9039a0261d521d2c3750749051e21a8146a06f3ffc0b0413586a60672098c1350262005a81ac04f00ed40ce0d6816ca06314d4342900b0f5540be1bb84ac9033206440d880aa05b4074270502b86ba0d341154a9d810a020c54e50298b9a15320a3c38307a505160a3800d0289409e1b99023203d40961c1850107f1408e27c84fb07212ace5508081156540863a983489eeb15147ba81fea03f10c42a0501d8baa11621c7c373071d40368068348a0370a347295019809e01ca80bc5d10c45405636287b696ef1a5c34d8b76a0271afc3fe4fff8a6a1c2c40787ac82b73ffc0ad5011835a1424038816e8f27203c3c947b38d861ecc29a4ef19de2124c78047838f6a1e0a807c3491fee40363a8900b9036206237ac8090de91c163f88704a01310f406150078aca192a802c253060208423a6c7ff0e99400e2e8854ca0030c0413c41978356065a7ffc71106921b0c3ac4a9b835606bc54d4fd786420b8239ec7d30e7904460d781108e573f5c3954ffd86e636ea7fdc7f10db53fe6345862a873f0dd41cf46898d2e14743444ff78d2e1a227fac80f0e153fce34e85b11fe30d243ef87e10ead1e5e40d87969fdf1f643c2c81b0f093fb67df81bc8f771eec2a24feb8e5a1bde3e986f69fd31ea43b64fe78092086c1014fe59f4a1ca27dbc04d1f6d3f8e35a873e8d771aec3984fe18e620e6c3b4c6bb0edd1ab6356836f0ed20e6a36cc8090db13ed67da81c09f630a3c7d88faa9fbf0dbc35286a30ace15a41d381c3072e06f47eec76d0f521cba359c7470d663f6e35880029fb31da47ebc8090f153e66350869f06b60d4c7cc82e10cb93f561c086a98ebe1aa4353c6a700053f4e2408bac8e4f1aec3934fd18ae23de27b6c3711ed93f3e108857c88870dc42214fcd9f4a1cda7e5c5711ed93f267ca87889f0f010c7c34fc786c20d6c13d4f8980063e240dc46e9900e1ba23c7c7a90f1d1efe2a284430f7e3f163e9878c9f333e6429c84e09f870efc2b34fc1843a07fa7dfc5450e5620243dd4fbd86e211141308fbb8f1e1ea43a44fb9844607027ccc6a10d3e17547cc865a9f3f15147cf82609f6f007400b4fb58e561ab43a282609f67053c068425b84b63ec60e08f710e893ebe3a28fad8d5a1cac0df4fab851e09827d4c7bf0a893e9e3a18fa5900e1c7a7d1cfa11f3e15127d0c26d04bd1b4640386d09f3f1efc7cec7d30e8d1abe3f886ae9f3701340504f9986b60d4c1704f978d5e000a7cac8070ebd3e4e351869f0946188a7c8c1c11eff3dfc3954f8f8a8a1f0435ac6b70d6a000a7c6c1b71f17000c7c4c71f100e1a9a7c3c14f00c93e1602680169f070e6c7c0c7691eff1ab4355c6ab00053df63dd8f7b90121da27bcc5451eea080a39dc7f10e751ef63de85449eef129422e4f6d9eda15147bac73b0fe21ef27b9c1c10e731ce47b8c8090e5531f610e8c7c9edf012c10e857104053db6025821d04053dae1b78cda9ed30d941a9822a9ecf10a412485550b61) (ReplayFast.packedGroup 6 0x2640888ac3056e131c54786a117ca0bdc27b81a50d2a175c61d866d101a1af43d687fb0c6e17fc2578bdb092a12646158c09016214d204cc69f0d4a1a845f284f705ee02b456186a317c6131c15b80990bae00b4069869506c20d4c336880d0d7a1fec31b85ff05360a444eb40998d421a7c3528be509ee0bdc00f80ab17ae02640568ac30d462f8c26382b701c603147e38ba081c706940714099805a034c352869f06ce0d841a9811503362d7408d809917bd02ae01680d30d421a7c3528be505ee13dc3518be30d2a14e41b3836106a6176425f80e5022a066c5ae811b17be138421e866910221afc3ca8471018e02aa072c69f0d461a945f186a117ca00b406982f709ee0d9c1b080ab097e069415b80c701c70424385815c815b00b4069909a81330264055c10f1585026634f86a506a600b4069836703362d7452f8a6301ae03545ed89d7088e12bc30f854c812f1a943508582805b00b435e880d0d421a7c3528be509ee1a8c5f186950132025a054c051174d026682f86a50d3e00b435e880d0d422f9417b84f70d2a19b204bcb03174100b634f86a5034a1a8c5f186fb0ff602a45d0802d1586131c15b8107003e2a3c0108b750d2a0d941b0835b0502079c2eb854f0c7500b61b38361021e1a7c3528a8f0d3e1a8c3528be3015a2f6c0548ba10156025c15a802d16e9025e34f86a501522e840568bdb0ea60694350869f0d4a2f9417b86950ff61a8c5f184b901560d243d6836706c20d6c089802d012e1dc414085d70c75025e1b3836102261a7c35186a517c612e452f8a630d2a0d6c01c8097002e039413d85d70c6d025e34f86a30d4a2f8c25c86a117ca13dc0d2829f0d2a14f404b8b5d0a360c6c29a8b970842413c5e9909701320f0420840978d4a1a7c1b380e913ae0c3c18a8bc5172e025c09c402d86ce0d84089801f0d3e1a8c3528be309721eb436f86a117ca13dc0d28a5f14c61a54019802d179a10ac29a903d0172146c5ef807f16ba038c09a813b002d02b634f86a50ea61a845f282f7034a1a8c5f1869501d603b45ae89d705560c5c1a4869f0d4a02a45d08a8f01570a7c352869f048e090c5ba900516fd02a63a987150df61a8434f86a517ca0bdc0d286a317c61a541588c7d158602ac29284b909862f6c5e6909b01d603b45ae89d7062e0d2454780ad0d4a1a7c1b08339048e02a45ba818d00662d740758110815b1a7c35286a317c602ac2618bcd09722f6c29286fb18fa2b0c15887530e2a1a845f282f7034a0a7c34a8c1f01d603b45ae89d7062e0d240c68247015a2dd40198bf281571a7c35286a317c61bec63e8ac30dbe06941b3836101ce032c0898bd7003e02ac547848f030a02ea247c29f0d4a1a7c215904f179a0e0c84b4185803e1a9434f836506a6091c11e8b75172e00cc5e6842b016a01fc11540ab86ce0d8434f86a50d462f8c37d8c7d1586039c08782b10d422f942ed86950ff618dc3a9871505ee06940a780ab17b603ac0768b5d13ae0c5c0c2834901522a3a055c7ad0e2a1a8434f86a517ca13dc0d286a317c61a5430289d701d22d7428d8535030e02ac54740e58d3e1a8c35280e517c5039e34f86a30d4a2f8c15886a117ca176c34a87fb0c6e1bec63e8ac304c6123c63840e581ce03945ed860513ad1dc6017802d16e1123e35086a30bfa0d9c1b08113003e17fc3d687710d3e1a945f284f7034a1a54835837908f231a48278383179a2a3c2158535076e123c1c984ab17b531f615881a5098e03140824c77834e13dc062907098eb069c8404c3b8d461a8423c85cf0be92ec605e876d809e005a3aac349020e1d5437ec7ff0df91ade13b906a8c53423467245a98eaa0d222b7cc1501fa31c2095c53906ce0d6c095816c853f1a9434f8a5f14c615bc14f86b7002e02f47cc429f8ade1a7c35286291586297c531836106b616a435b80170eda09ec35286a30d421a7c1b08353053e0a5c2fa89d701b22f6c2258bb1095d1db635286a30d421a7c5d0876d0d421a7c3528be50d462f8c2ed8cc68edb17dc14fc6a50d3e0d841a985cb0b9e0a7c2578c968adf1a9431486a306ca0d8400c81dd0ade15a482546b7809e3e622d4c6b718ea1a9434f876d187631dc5cb8c7d081a16a263bcc750eda30ec34f86a506ca0d4c530c22d081a168a3b6c6a50d3e0d941a9807f21491ade63a86a50d3e0d941a986b7214a30ea35bcc7518ee18a48538213213a01fc34f86a30d4a2f8c3148ac3056e131c0d3805314c2007c00c8107151e00d401b86fd03860e9c35f81bd0dc21cbc05a86b708421db41cb509d86a60d94116821318ea31dc352869f213a3f7c1fd85a2a14f31d434f86a5172e169463e5039a0720d22852c22b04362e5a851c1a7021202ec84fc6fd0ffe1b8284ec53d06ca0d840f283d70add325e5ed80d913ad18a684d909f0d4a1a7c3518be301c6427407380e5017a2d745948bdb13ae18a430290a7192d427e84f80530d4a1a7c52f8a6306ce0d6c1a98017009a013c834813516522d7485190a50d421a7c3528be505ee13dc0d2869502be1b0e38886c3102a19a2853c35b06a6429608c82e11789428e34f86a50d422f943518be306c20d6c2eb90a18bb609ec5d0509f86ce0d8400c8112a13b14e41b3835b213602f40b650698a720d9c1ad9068a1370d9c1b0810ea1333ffc0af50978a7a)) (q (ReplayFast.packedGroup 6 0x1a8c5f3802d179e154404b877980ce343c65286a10d3e0d841ad87fc8e6b0d841ad818287c72f640c1c5dd030101b62e98f9280631a8434f83670a720d841ad8031152201b40898171158a2cac0c180c717b20f8c0a3904e87c701b434f86a100622a443518be7005a2f3c2a8809718a2303c0538c2c830730745fa80a7186d01b601886a10d3e29ac536836706a601b45af819f033a0f8c5d8406d8d421a7c036853d06ce00c4548836102262b140c18c3701061cd2314c6e70eba1de21f1c0670d421a7c29e801d07a61c043148bce80db1a8434f8a6b14da0f8c834801700da01ac5318b8087c71a8434f83e3179e00c4548800700ce1a8434f8a6b14da0d9c29c836106b6044c0b68ac5176203040998023090212b45f08c0917b210fc5ee43e3806214f41e9801d02b21a7c350836714d629b429c836106b60d4c089816d158a2ec40cf8c5d16be035414b8bb282b3019c350869f14d629b41b3853906c20d6c089816d158a013c00b80c1090209ec5ec80c9174500c6350869f0d462f9c5358a6d005a0d9c29c835b06a6007c1f185510aa62f3c5bc8771006600c45628a91034e0adc263842d0fbe02ec85186e50dce1b8c3da875d0fc21d643db86ff020e034c0cf8b5f01ae2f742568159030605b4361c0c10ed9060e03386a10d3e0d841ad86c283030a045d141598d421a7c1a9836701a6067c5af86950a720d6c60c81710302060c595834902b214d23efc053005a1a7c35086a317ce0f8c2a88bcf0aa62de40198ac50e161c7603386a10d3e0d841ad8c710502317c1368ba28e17019c350869f06ce14e41b0835b02e21b0e1408b2b018a2e8a1f1c6a10d3e1a8c5f386c30e161b0c3b883e3079a1c7434f86a115861f7c3f088010d462f9c34a8a8f16f200cc56284c70e0218ea561c02d0d2a16ca547c1c30671298e35086a5040a160a406c0c709e231d238ec6a10d3e00b42168a9087c71dc401686a10d3e1a5429e8c5119c21c741f185b1083e1cd62088bd487c71b0c0338d0f0ee2007c350869f0d462f9c1b0835b0fbe1f943f0875d0e6a0f8c562803316f20ad40eb87fd98d60a041398ba287c71bfc4008bed19c21a8434f86a317ce1a5415b84c70c72041c2ff849b01a60f8a3b8c02d0d421a7c3b846c3803e019c350869f0d462f9c0168695179e10a426180971a1e31446708c6b0d860eec3bb87b50fc61c742d8877184962a4238ec6a10d3e14f42c283fd082a2f52361c0670d421a7c29c837908d61b0a380c0670d421a7c3518be70a720d841ad8281090a1b165d185dd17b11b0e2428bd88d7b1f8c35bc7b50dc917f6125842d016d019e2fe854f0bae1a8434f86a317ce1a540338ac5056e131c31d87fd0ffe1f742a7802d0d421a7c34a8b6d1521019e2fe8fd300cd0f8e2588bdc812f1a8c361406786c20d6c35b86a10d3e1a8c5f3836706c2044c56284c7056e175c2fe854f0d2a18ec40187b50e02069c38e80d3020e1b143fd880f0efa14e41ad83790ee2019c1c18bd107c605c45958a9118fa00845d18b79200a025a1f1c02d084a1a8434f8a6b14da0d9c29c835b00a62ec40b68b2b09ea0f8a033c6a10d3e29b436287710d2a175c2fe854f06ce0d840898ac50d462f9c38e80d30c3e14e41ad8bd90722031c595816d02e2019c05e86bc8ee30e1c82b471d8d8a17f438e83bf20c641aa38ec6c50d421a7c1b3836102262b1429e83d318761c723a9c6a30d3e188a38ec4ad0d461a7c14f85cb0c450a7e350869f06c20d4c14f46c58d4617f4361c6a50acd17f6350869f0d462f9c016836706c21b140898ac50bfa2f3c2a88c0f00462a422fec6a10d3e1a8c5f3836706c21b140898ac5098e0adc1ad85390bfa05c4029816d009e175c5358a6d005a1a5429e83d920960de461d8017025604cc05e8b5f17c21b0c2ff85cb0c6e17d43fd8383101e2f443be84250e23139c1f146c586b614e41b385fd02e205b402781150bae1a8434f86a317ce29ac536802d0d2a0d8400f8019002e04c4060812b026602f45e38b5f17c2043c36183110346145456285ff0b960adc26386370bea1fe423f881b06f21c4c3888189179e035c1e086c48bfb1a8434f85fd20c62e8a385c2b5056e2de40198ac48d8b12b45ee45fd8d421a7c59585d70d462f9c016869506ce0d8413182b120d617f41bc870b158a044c00f86c50e2310a42a884c3175d1c2e35186a104c641ac2fe869f17ce00b40628c6b0aa21b165e78383209d0a7e14d829f17651b0e350869f0d462f9c1b08353095e0a6c5ee89d70c0a036c64246bf89ee1b0c83846bd8d461a841b0835b0d7a005c1c490528d7b0d841ad827720f519a61ba801b07820e3214fc6a10d3e41dc14f8bdc8c3f069c15b84c7020a424c31d456f89ee0bdc336815d0a4b2054247c7b50e2111c62e5854c86731a943518568853f036464240ad815a2c9c58a812315c902b60568b4f02362f0a0c2c375017e173c7bb413b8d421a7c32e41398d421a7c29c84e10baa196a09ac6c50e39039e2a982b501cb3fc42d940b1878200e2056c11d02322d6a055ccc1051e344a016c6a50d3e14e41b3835b053e00b40b88b2881330f0401b402da09e1a7c35186a517c60d6c1b086a117ca02ac85080ab0d3e1a941b0802d01a60264088856f158502ae29e829f0a720fe434f86a30d4a2f8c1b0802d01a6) (ReplayFast.packedGroup 6 0x1d3c3a546f18e9e1bc2367c74f0d9d13263d484c88ddf1ea437746cd8f521b323c3c7e10f0d1e063f087808f331ffc3cc47958ffe1e523b9c7ff0ee51e8640787a08efb203c3be479f90361e7a3dbc7d30fd11c1e3e987068ddb1f4c37646d58fe21b523abc8090ead1ec640487c68d93202436447af900e1f9a3d6c8070f8915163e085448a6b1edc29a47ab8f6214d23cec7af0a691e6e3d685348eb31eac29a44c98f3a13223abc79b09910d263ac83488d731d5c1a440038d72000a220c371088111161b884448dcb0dcc7db41878346061a0c4c1a30311062e0d1818a817306a405c439b86de0e6a0c6c1a303191b8e21486e280d701ac372412b85e204aa2fec1a90bf92db634e8b6c96e30dcc8114b65858240fa5b1c43520492d861609000871b0dcc1c6416b835a05aa0b7c1ad02dd067e0d5819e833706ac0cd45c98d4a17221c8c373072111661bb845888af0ddc22b445586ee11523aec69d1ecd0e2e1b9838a87470dd41d143a186ea0e8222dc37708b511761bb845c822706bc089410d835e0432087c1af021d192e351864a8d271a7c34946498d461922323c6a30c8d19163518644833306ac0cc419d835606721f1c37307c50ede0d783b68e7b0c1c808420184c21cf4100475b869214d480a875a8ea31d441a4474786921d743ad420384c2080c39ec73d0e8d2d7e0c7809e96bb10341d24b5b809a01da3b8c0bd031e414211ac0510ee108be117834f04691abe11183fd0d5d0a7e1b7829e8e83206c3a04b4f9ef61c82595c01b07ad298e5318c4e965300645d843979f020e5a593c26d03652c5614184870e692b9624d839a8d5f011c3574ac58c5e1832561c5d917251fce3e987f293af1a8c4eb4a63958633ea4ebc9d714c62d942a88b6095870ff466d47d186de0e5a38fc1b90a8a30c438f476b86de0e6c2cb87d10ed51cd61b787348db71a9434f86da8fa31fc43e84a91900e1c7c0da4a8f9ee21d824ebc6a50d46275a536c47f0be9298e2a98555171d275e5ca8b630aae2e323e7c0bd031e03e23e1c36f1f051de67df81be8ee3063c052475390121f3a055c36106a60a6405589d68e6b3f840e047318f86151238ec5950b1e00b2389c5451efa0e5a385c3f50af51b6e5c58bcb0b1a2f22357c175012a000c35786da8e03069406382b302111b9e011824300b2428a2f4c5e90a991b9618381708dc71a7412485550b651b1621784108d2b10d427d85408b631a742d8444f847e16ba226c6a1058a17bc3234171835a05c2225c2f70cd50f8e00d9074876f03b415e810e86cf157c2b0803883070dec21183e88303068c20d808d02db14d4845818c82b312f41bd83b6827712ec06b8104826706a402d84f502c104c60d282f300b20582095c69909de177c3364067856e131c29a9087020900c60ac83e30062013403f86a10d3e29ac536802d06ce14e41ad8067003e005c54881810352092c21680b916561b740b68131025604cc40d8115178e2d7c5f08713062214540c5406780ce0d841ad869f0d4204ec29c848517b21a8c5f381830d3e1a841b3836102262b14033813b0a7212145ec83e314d629b41ad8c1518e2031c07e8b2b18fe2ec40b643e38276006438041818276019c350869f0a720d841ad848517b21c74065818082b3413c29e9095027700c403f86a10d3e00b435286a30d2a0d9c29c836106b604ec2a787fd07c60564026805102de2cac0d2844d1522092c2168b6d0fc61ed437280b90bfa016c5e8844b02262b1401180c7179e051c5ec444d879a159a225c03107c605640268c1d00ce31c4350869f0a7201441ad836702de2cac09d87fd0d462f9c1b0811317ea2a4456280210046016c02c8b79179e2f445c08147200a1b121f1c0670d421a7c3518be706ce14e41b0835b003600740b8828102262cac5488ba3158a03146388bf50bba008c5ec8387179d0566350869f14d629b40ac8016853f1cc40df415982b204ec03386a10d3e1a8c5f3836706c20d6c2268c71079a044c562829f07c5056609d86a10d3e0d9c29c836106b611341e68113158a0a7c5ec80c7165605640b8429f80ce14e4240844f089602fc3a9829e889b025c09dc03100fe019c350869f0d462f9c016853d06c20d6c09d844d17b212fc37385510aa62f3c5bc83d70066007c3b88a91158a06a421680b9056e1b8c3f086ff021203240c046e78d3e1a842268bd90d462f9c03387351a1d11363bc870b027600c403f80670d421a7c3518be714d629b4016853d0a7215445e783d707060e1c00f877117a2005c5488425035202e4373875d0f6e1204225844d17ba2f84273903c8e1704ec018807f0d421a7c3518be7005a0d9c29e853906b60134028816f1656069454785510aa62f3c5bc83d7003e1dc40198a91158a10b415b84c701721b8c3f086ff0e16042209dc02d0d421a7c3518be702762f3c2a8877882770f045314139827204ea547c0310d421a7c1ad835300a20b8464a82db178d298e350869f0d462f9c016836506c2079c5bc85530ef11ff635286a31f851f7e10883f90b0500c601887df14c60f1c1df870180ce1a8434f83670a720d841ad828102261c042428ba3158a1ff46384a638fbe00c403386a10d3e1a8c5f3802d0a720d941b0835b05021de45d1855316f2079c1e080330e3a121456287fd81922f623efc6a10d3e))) (q (q (ReplayFast.packedGroup 6 0x2ffc2a686a50d3e0d6e4a089490b1a247209cc69f0d4200b432d86590a721da4270813d19361c7402787df0db60dd485886a50a7a006409c809d08261f9c4bc813f932a162c4c44139827e1db2055c21d037901b682c879a80d32db435e85fc806308740e0402d99721f7c10e80690db61a8c34f8539027200c45cc80ab00da172c22986db0ffa33cc3fe86a30d3e2e64016836506c22b0a055c6a30d3e04e45cc802d00d21b6c1b283610156334c3fe8ac31a2502ae351869f02722e6401680690db60d941b0835b0ffa02ac561c5530aa22d9c8348b9088a7334423e8ac286b732c41b083530532419209cc0690fbe1a9435186a10a720d841a985cd0baa174414c835b1962334c23e8cd1051e04e45c285d9170d0d6e36d87fd0ba2173467f836106a60a6465c86a31a0633cc147862f170904e65d5858d170501a62e886db06f21a84352857b0a7a14e41fc857d00de01a41ba8549002e0d6c1a98453017a0b8409c4453a1621b6c35086a50af614f429c83f90afa01bc034845306ca0d8425783a3188e077c1ec86c3821e00d2229c3750a92005c29e83530d86114c05f819b074a02742094ca79f76110a627cfad0e41311e1b2836106720f1c0ee46dba1621b6c67d4c279efe06fa3f3c221043a311a36dc53d2162103c1b2835b184e084436d82211f36313a36dc35b0db60d94613821119b614f4858840f19723f7c7cd87e6984f1a94350857c8db73dac85886a50d4233ec2b886db184e01142be820519721c2e10e8f748db71b6c35286a10e15326e35286a10e16326a652d061103d326e35286a106ca0d6c7e746db8a7a42c420783d10fbe1b6c5c6ccf319b60eb466647dfa16233ea38ec6a50d4214f429c836506b61f7a36dc6a50d3e1b6c38e8b8d0b162e42607c04503fd275e64d8ca5194e08744eb4bff9982303c0e58bfe998307240e98cc0a1631a9434f85a4a15f006401c50ad8b421a4a855c2bf0c9142a6197819ca14f00cc1638112a14b175426f80c108b515663178558a1430e9c2b54f739ee63dba84ec32921370af414c509789220e6a63fc2db18fd42561d383a2a0434164810508f851e06fa846c32505c1422e243845f08b1421e243908189be03047c1507d85c2198283dc35706ba09ea383c29104c11b0e1bb86c282533f6c3838128a0ef137c3305075880a3fbc2d8507188ca1792836c28f04b941ae31785e0a0d30f040f25063895603ca82fc4651ca141763f9872c9dcf1254773505789220e62829c433074140368068686a0a3132c221504f88820e9c24383a2a08f121c1cd4cc7879a331a03ec4a5208e0e8c2188fbf1f0501e603e800500f1412e2038d0ea0833e2c0da503d89ca0e0281bc2bf0c8d409620383c30741408e1be901da0aa06d2150c3c107450a76150834d0539405616d8faaa02311e41c75007839e06fa7f0c3bf07193f6623c83909fa7076c3234fc79f26116a68fc1cb1a3d3efe26c85409f6f00741c64fa79f4a33827ccc47908b23e4e00383909f07175422e4f818d520df27bec143035a05942a04f7788d211027b3c29118593b9e14980e09a1f0ef41d04ce5877e0e82670c1c90369331e00d838e992f086c64ac2930381321637a80e098ff0a3c1014c718e360d22531ca630fe931ae809881c98d3086c0e047878f0e1eaa62fc3bf07453176836839898a300741c7838d0a02150261dc56b0ace30de164864698630dcc2a64c2d84da0972615c2bd01e5307e1d3845f071d30763068557037d2f6e1d38bdb071d306610d81fe982b0eb41cc4c0996061a1a5fac62f0bc52fce531854497db0e341c883a708be2f9e1cc8be59fb211025f1c0df0dee3f6a5f0c6b517bf1d2412e4bdd831e02725edc45f08812f4e16e8bd297b31734330865f0d1e19cc1b44bd784ba03242204bd584de09725e9c2df06d11936326854c97a3142c1858170979f1fec5e6d0590cd92f2e2f18bc98f5e1d0a1f9c3f307212f1e131825e978b0ebc1cc4bc388ca11a471e4bb39dce119c7234bb183a606d25d7c78f0e492e9e1358b8e974711a41378ba1a0fa11025cbc5cd0ce2197a5cac2130b5a169a5c9c26d171f09745c5cfa703712e06027801d06e6005a5bfc37320512de63f7860c96eb1194220418186360602581c7b310412ace31784690bc52a761b8800294c71e3c220481b8d563dec1cc480f8cfe1822406c3711f1d202683087aa900f183c222867f09961982073c24901cd1ffe0d2903682b706940ad46e788561b9a033c1a700cd1afe0d286be8fe31a6482e47e986ee40723f3c58514c51f86260880c8adf06942b747d3953a2aca380c4c10e01113e34e844e8c3f1a6c30f415988460562058c01b016104ee0d3813a830713b40c1444b8d32112a3e3c69b16051f1634e908e8f83069483847b58d4641023d4c2bb052d1e96351900687030db41c0463b8d3618ea31cc69b0c71057e0d2815e82bb06940ae4161834a0582342c6970d091a1e34b86868d031a5c34046838d2e1a0a059c1a9016502d60d480b486ff0db41bf437d86da0df231bc69b0c6d199e34c866687330dbc1cc40bb835202ea05bc1a9016d16ce34e85b28213069c0844105834e0412081c1a70205041e0d381068cdb1a6433646658d321992335c6990cd516be34e85ae8eef1ed43d2474f8f6a1dda38dc7b50e35000e3a780028e97) (ReplayFast.packedGroup 6 0x5fa8adc24b098e0adc17b917902ff05fc0be817906921adc848915aa2f30bdc27b842d0496131c15b875b0a6a05ec0bb906f0bfa053c033517793c6279c0d58b47035a0c7c18b80ad22e22e928bad0910d6e13148b6517386be185c8148646a2e318648149036a2df0d8c1a8822ca2db008c215916b8212053c05d516980a602ea8b3c01f07ad45962f88b1ca2c71e748b0c799093d457e0d58a8704962d228aec1ab035a2d2c08d8b10962706ac0d68b12953f06ac543842d08422d242cd8b42952b06ac0d681af152a046c54f515b8bfa053c0824b578e8e1f942d74b23964604645ab4b918d360adc2638b910c71456636086b8969b03541548c7103192c4e5898b4ca2af087463f515589223dda8a9c4fb172d454627f903297672f0c5d9514f89fe42628a6c6b10885452e10581b4a1bb44e486e4c198092306265ec1a70346124c06e4c5d86de0eb462e4c0b8586044a5fdccbd1816072c5fd4cbd8392074c65e5149844215c42cb4cad84da32b28a3c12f228b13fc0b7514381de066a8a0c2c50be2192a89fc047000544f623d8368a277012c0015139874610c41d25137860209da89ac309049a0842899c5d10cc144c62e6866f0cbd44be3d88720a25b3f6c3768f9d01a244ae08e825ea09b001c002904ca25315c42a243f3803a0fca888c46708853dd600c8f848f7f0dc43df4cab899614ec888843d09c244246558f74a2470efc2b54cab803a00fc0d68caa9eeb06ac0d6803f1eea01cc0038141059e3274665912318c93dd61028c9d19963dd46325127800e01d2356c6ad0f1544962b283d09eeb119c1358f74a24709ac23386a497570d7c0d58351035e03c45d580f2a2431a2c2d1511f803200da550c1ab035e2a8406c8b52a23b124c1468ba2a2370e9c0e1856ca2330e9c01b51178392408a88ac0491895444e5c5825ea21f06ac8875111807e06ac886910f835a2cdc674510d80963242885c63d0bed44260228c248e1305740c490830e11441e290831f03151aa61b686a8a20b0bdc33651038d660982880cf951f4a0dfc06481b6a1ff0fec04f4cd189f2334287ec3c7074143ee008824f014143e6125842d0b6142e61ba859b217143de197859d0d25427e15b84c7020e427c05c50f586e60dd429b83d0a1e70ddc1ba84aaa1e30dd42188410a1df109c276879ca1db0adc31b50eb86da3cba874c32503393f262208fc906fd439e19690e58c421a4a829d0d120a61722871d0d1007143862498440a1bf1bc43b250dd87b20e8a86dc333033942b619890aca1b31a541d050d78a1205c286ac76106fd0df61d9837ca1a70fd41ec50d188721722867c50106d1433625480f4a19710bc20950c98c961892863c2fd00e51b5e01486c70dad42d607e802aa15742d42ae46158c2a42aa862c2fd026e40ca861c32b01de067a860c25305f609fa85fc39d0821322e645814f18c142f63c88440a1770f6c1c04fa78092000a55fc1c9037a3e9c3944aa5835606bc55f8a7701062a9285cc433081d42de219859f04a2172285acfe90f951b4e345862280c7018c01486c90da542ce026801916b642c603a9099860e40ca839d0370c2b18542a650698c3640da832c447095d40c605f84a70ba611623d2c2c90f49409e06284bb0209407e27b805f02be1494335501d81d2043a7f2c2b10bb618da5b4c2cb02251a7e0e7855d0d3e06fa573c10f02260f8c2418485017e129c2e984f908b92a9e5538b69018e2b9a7dbc3f51f6d3f8e2da8fe30662168a7f1c5b50b4d3f7e27d850108b501f62da857e805b00b403e4bd9805a2f62628c02d18a13df60168f7c9f7f00b47df4bd3805a2f4a34ac02d0d293f3e01690268a8300b480f4369805a150213fc02d06d109f613f835504f91aa6354837e96b3007403b4b25964a2d62589c11b1625010602086b49f5b1e3c3f54f7583722ebc2214f6b994a16c27b4c74b04bd344e839837e9a070db47c74cff8a420c7c8184cfb863e1a1a679c26f170d338656d80d5152d336e14184871745334e805868696a32c645a88119176d2cde06084df02852cce5648b37023a2cca668c44709c133362a48659027a196a660c15f0bfa32e6360870e99630adc26386390b6241844004b6b839e06f2596c5b10d7a02e2554cb2d16d6035c5544ca7851a097264fd03300e9326e7c58ce0988f00fc35a4c0f80a22d7a5ffc36d0e612eae2548298964b2f0408c8b249733129422e4b5b80322d6a314c62907712e46809879c971b11941bf4b879f522e167ce825c970740741bf4b678092024a561c36f1f1d29865a28b3b01b22a7a4ebc45f06fd1ff617a875a8fcf1fe4805868486cb0694179805f21310d4e0c481350a69025e1478734805b326c04b8365005a0d4c5c647df839606f23b4c1df0071025e1b283a7012d1d7e7f18c0e8e3b09cc0db46a5994e097a351c1cb036a1a867f281bc8d3f1aec3e64365993633341b68c9f0d461d943b187270e961a8434f854506ca0b3c0f8865b037217341368cfe8d471a94350837d07b615ea1b2c6a30d42097c7d0826319fe17342fb43538d4a1a7c1b2835314c23da2389cbe507351b6e1d687128c1318bc304453d8ae2303a29cc3db06f9114e0f6872503690d8611181bc8673011c35a41398ebe0dfa016c02d0db60dd4858853d06ca0d8464d87df0272077419c83d913ae)) (q (ReplayFast.packedGroup 6 0x20457b8083163606cc056869702fa05d45868311035e2a641af81a102f208c459183450ea216a480586fd0d0a041c2ff84c10c8e17b458e4231898e0adc3aa41b386c60d442d0823082f306b408b81ab15ba2a040a8808115ee45f40be807f028e2c3418881af1532238c47281a10042008c5758b17067a2c8c34d82b70ea2402c0d9836306a22e6c3434151835a045c586917d05aa06bc0d681171532051c540815100422bac0118b17067a2c8c15b869b161a06ac56e831111c623940d083490e3619340d68117161a06ac56e8311035e2a648be835f03420d4405691330a4206345a680d302f10cf689887a482a30d7c0a8833d164611368988646867b06b408b8a81067a06ac56e81af15320d7c1a8909f01a603540bcc29b160105460d6811715020cf405c86dd20161adc58681ab15ba0c440d78a9922fa17fc0a88b23213e035406b817916022c7c3428621015905460a381ad022e2c340d58add0622238c47281a1068a14b41a482e515fa11340a8452d835a045c47188e522fa06ac34b81b2868b06bc0d681171532238c47282a9055e2c0457e917102a1051e32e81ad0356045c56e8a810a5a2c6c0a3808115ee16848b74147822e06b42968b1b164a0d142778b1d035645f42798b510a462c341758699067a2b7418881af15322a0447188e503422d34580917116460adc35c83490d821c6c05c818d003e008c06b8b17163e0e740a3452d835a045c592834509de2c740d5917d09e62d442918b0d05d61a6419e8add062206bc54c8a8111c623940d08083169a2c048b88b23056e1ae436080b9016e008c0298b63162d0d161a28b24889b18442a64345835a045c58682eb0d320cf40d58add062206bc54c88e311ca45f41af81a10cd6202c40a881720161d1c15482b7055e2c045918afd22e202b429086850f6617fc26091650c8d0cf60d68117161a06ac56e8311035e2a6454088e311ca45f40d085330a5e109c2168b51164215dc2b98b2515e619ac40b874705660aa415b8aeb16022c8c2b0861482a7174432f4117a2fa0b6c08b4151a266113208bd131035e2af41a28b23098e1a6c19e8117151a06ac5a389e313ce45f40d081ad02a22ef48ad815317820c7c0d9c64d015905460d58b4713c6279c8be81ad06a2054418f831b015a2e242ce8155a0061a4a0a8c1af157a0d1459184c70d360cf40d98117151a06840d6853f06c614b42a785c902a21d1c0aa881716fa016461780790ae62c9427b866c82a306bc55e83451646131c34d81b3022e2a340d58b4722fa06840d68243047a2df45c481510aee16745928bb7015a13dc33684270a4201b2296c69b0fe218ec5e088050aea1d1c1218b7c868b0cf40d98117151a06bc55e917d06be06848bb913117de192c2a780e5177a1ed42af8b6f007a0084609433d8366045c54681af157a06ac5a389e313ce45f40d081ad068a0aa415b82af15fe2c8c5cf9171015a148419e85ef0be22c945dd84f70982031c33686bf102a016402d87b316fa2d44216857717790cf60d78abd056e2c8c1548aff13c6279c83941b3835e2af44f189e70bae06cc15482b715fe41cc59141b38a76175c0d78abd13c6279c0d980c71776342c24041b3951a06cc5be8243022e06bc55e917d03420cf4298852d098e04c4591848f22ee0d2219ec53b0bae2a340d98b7d035e2af44f189e722fa06ac0d686e7176a0cf427a84f116a22eec1c18d0b08f90cf654681af157a06cc5be86e7176a016412185d7022e06ac5a3917d034204c463a870d091e008437e8b6f020a1e940bb8b230d360d220d9c5d7151a0d7c1ac8151164a0554123824b16de2ef43da8b230bb606ca0aac151164a2a340d58b470a7e05545de8577176e109c02d833d0d8202dc03f808101062e245dc859f08250cf65468151164a05545de8577176e016c0d78abd06be0d643878c77036709ec5cf415589ee1a6408b8a8d035e2af40d58b4713c6279c8be835f034206b48ad842d1646192c8bb854f16da1f8c3f290610d6e1d1c5df82a916de2bfc3d29171176a02b426285210f55054608b8a8d035e2af42ba8579177a2edc02d84f502a21c3c0b08155018a2e7a0aac35f06b209ea0a8ca8d085a1e041f34117a2fa06ac5a38117151a06bc55e833d067e0bcc0aa82ef02a20bdc5be8b9f178215d45de85eb004206cc5b785d716c117ae546842d035e2af405d90a30d6e130426387e317762c8c2d9854f228106ce5cf8a8d035e2af44f189e713ca008435a8725036615342f58ca881cb092c21680e496ab06b45408b0d22fa090c1258af10aea2c82404c42d10122db2590c1ab035a2c8408c8b54977f008415980bb02aa1d1a591d17d16462efa592d17d035606b45924c1986261a125d2c35f06b214ec06380c504f612045ce4b3b9f661ba43534b23835606b45914affa2fa06ac0d68ba51676046c57f470b8ae21c2a3dec7bd0e7630628c3c5b50b4946162e984a308b9460e0d5800f013d460612585aea2ff14940af517d835606b40a28c90997332e405d517b8c7a159a8bcc63d0ad1025e2488096a0770adc263903aa2d706b40d588b9035e2a4c45a84bb098e2b6c8b98ae099f71c0c837916a8eb706ac1ce8b3f0aa233ba0bfc53f081e128c67441578a4233ea0a9c17f085a092c3ad834902a6055c35b90910bfa05d4082417f8496) (ReplayFast.packedGroup 6 0x12ac1ce8ad70b223e3a0a3c1ad035629ec213842d15aa15cc56f410380ce0c4c08b851300ca45f408e81ab035e06b40918a93056e131c53d869b06be06841a8802308561d6429a900b0e061a1408385ff0c06034c14d8ace80cf44c40d6811722fa019c08d8121152a051c27384e5099a2c2c0aa917d022e051c033811b035a139c58384e5161629f40818b0f085a092c468812100ca2a5415b84c70356054403f81750102020c0838af516121bfc0d99061015a16bc2c38f8e82ab06b458388d3119e234453e8023160a3e042a683830baa333a0a8c1ad14fa10b4125853b01721adc3f18b6d0aa212141c18b04828f06b408b917d00ce046c53e8103161e10b4125851500ca2a5415b84c70d3606840a388090a6a2ba42a7906f02a205e405c415186be0d8c0bd4103835a045c8be8067023614540328a95098e1a6c0d0815502ee2ba408185350f561ecc8378781102a05fc576817d02a22c1a0bfc155035a0d7c1ac857516261f1c140417d835a29f429f824300ba02ec1f4801f00460de4582856307b105460aa81ad0aee15cc579866b1625040e08b917d00ce046c0d6817715d229f40328a95056e1a6c0d58427084210ac5838b09160a15dc2b18aed02a2090c056831f020505de8be811700ca2a5415b84c70d36046c0d68a7d03422a5428a8155028e109c5838573162615dc5798021048e040c335817710221bf40834155835a13a42738b130ae62c1a0a3c021048e05e429a906f0171040e0d68a7d034214bc2138b070aee15cc5798b130e8e205c335406783562a1c0818067084e10b45a08b490ae61972081c1ab028e2cbc5438065022e45f41a88103084e10b454f8b4116921a4c2b9815282072a540d58a870042091c0d68ad109d623f447d82b7098e33ec40b8102828f06ac47e88fb150e45f40d6853f06c6051c8af8243047a2ccc59c85771682109c03381550b3a17220a3c117035606b456884eb150e01948be8a95056e131c34d81a1028e02b4289817d167e05fc0338427085a10845a08b49168615dc2b990b716662c4c59c82f30cd60c748104067a2fa045c0d581ad015a144c56884eb00ca2a5434d835f06a206bc89986610baa2e9403380d3053612bc530417f83562a1c0d0854f0ac605fa0bec023085633ec29a4147822e06ac0d68ad109d623f447d8a8700ca45f454a82b7098e1a6c0d0814702fa153c0aa817f90122d220aac3510b6a05520bec1ab035a2b4454381a10a7e0d8c0be8b490b9205442c28a9f0b3a2d0c3ac853516721e14837870319f60214202916d003e0e4c1eb8b3e82fb0d7c0d08363085a14d467d817b803e079a0a3c1ab22fa045c54a806506a2149c26785110a1e2d0c5a2814702a22d240bd817f0d2505ee0d581ad15a22a1c15b84c70a7e16143ad91810fc61f948ba8cfb22ce2cfa0a8c53f06c6166c2e441478356143c5a2852711fa23ec1a8854f028e16cc5a485b50d2618742a64147835606b456884eb11fa23ec3ed90590207112c3268b1280cb44c48be811700ca04740d5811b169623f447d835f2006191a032c11722fa0d7c0d6817d22620544325814700ca2a5453e810302f610b42158b0f0abe2c120bdc1ad14fa2ba40108247046602e2081c1ad14fa2ba40108247056606ac568835f0c96153c0d0835900fe05d4041817b16120b54587869d16da03943f187e521222eb408181d704e20a061408af885ab14fc0d7855f0b6a00f420a8bf705a712a41d14233835a29f45748021048e06ac568851506be192c2a781a10a7606bc37086b720de1dcc3f185b3161e157c01e8b0517d213141dd853506f213942428b0a80cb0d7c08b91310c96153c0a885ff22fa06ac0d68359035e048c53d88b511722a4c1698ac70566091c010806515be157c2da803d15a6304460984c508560b5439981d703aa08cc05c86e10dfa04241398281159908ce0d581ad06c60d4403f822304662b2a16ac1ad035629ec21581af1526131429f86b70e9e02e41dc807f07260ff420a8ad680cb06ac0d781ad22fa045c0918a9314f6008412382b3116e04940d0869d085a2db43ec87e30fca402c35b8bad0176075c7ed8f970dda1b54032916b183202b2032d09105661ecc08484e709ca3ecc0d88064828f45f408b817d06be44c4325854f035606b40a387a5067a048c45a88b905a90cf60d581a1035a2a5453e88d115a22c3c58281210a2a1a742168b6d098a008c3f1874f0f660eec27384e51fa90b561af81172262192c2a7917d035606840d681af024a048c53d88b715262b7c569869d085a2db426280230fc641843a783bb00061d9416987ab09ce40f2169c11722fa06ac0d685130a1e02b48b98ada82fb06ac0d6915d02462b820a8c35f0899051e1af81ad02a2051c5884151822e45f41af81ab035a048c5708147a2621ed208bd17d06be06b408b88e511c62c345408147048e092c5758b2102a22c8c3da856108e219220a8c117028e45f40d68b0d1502092c5908151048e2bac1a181ab15ba06bc54c8351098e05f408380d301aa1ea4580417d822e051c5aa8b25035a2a041218af122fa2c341258b210aee2c64279833f0df64164335417982ea05f4844810682a306b4540824715d606bc54c835f06c6007c0118b170ac607920a3c1ad022e2c348be82d3035606b48be8117028e054403f8add1502)))) (q (q (q (ReplayFast.packedGroup 6 0x3ad675a80bd1d013ac61ed8b5a9cf739ec05e8eb0a07739fc05e8eb2a04f1e1420150238f021eaa5f2cbe50e61407e5cd8260a01304540699008a03b07ec12f413988ce04e27fccf4d01823b2a3a0cef301823aca112c74104493ef623387a89f773eec06080bf1ce53eee76480bd1d3d3eb60339093020d3e0672e80bf1c593df672e80c11c693da60dc81f104bd389e1d68b189bb73da46ed80bf1c4d3da608a80c11bb538de71a80bd1c5938c62358fd49bbb01141058f889bb738bc05e8e3699ff0fec8234cfb9722072c3948ca99f4a2f62653c68b0cc132160e5914a98ff082c8224b3b808609cc59d4b1d86de2c723bbc777102931de381881698bb09ac6d14c4f8eba30be0ea8bad0fc9306602186b498271e7c26b4c118e92097a5fbc26f15c92fce0f7800297df09bc6534be9989e2f62357c36f0d5d2f963938bd984d606da5e4c28d1783072462781b6977f0ae413b4bbd808e3e3a5ddc0491f1d1dae1fe876a97733fec04a4bb78e922b925dac2db1ed12d360258b4c86730dbc19c4ba5839606da5c8c1cb17212e7e7dd8444973732143a24b9986de44fa5c8c28d037d2e262658fbc970b38c405e8e3896fb037407082a902111f8617487e096df03ec0674b61875a35825aac037006a0e9c0e19022823f1e2c7de86f5023e03825a8c26f019d2d36001912d0f22110a5a5c1d31f192aee2338aba96930ebc3e84b4788d245325a2c4651687119c7314b41867a00e259fc537081d2ce6139846b019e437c1c04b338ae23e3a597cb0b0e392c96249839a836715c40d946ad89261ab48704b238cc61962590c32f03352c7e3c79128963b1ac48704b1b88ce0eb455dc37f15762c662498398962f01cc03b850920652c4e1fb83689623413c1bf4b0f84aa01da586c1ad00e52c2e366872496130be413c4b0786da04e2582c49120da2c067dd844095ff0ebc6894afd87de01da57bc5710e612bd683f8ac495e744ec3b74af1864209fa576cae30e212bae17e903295d315c470b4ae585b6097a571c53709092b86345865895bf1acc12f4add85b6377256bc45915ae117256dc26d1c452b66136826b1bb52b5e27c848495a706dc568cb850e452b3e88381351009083e107820d04fd2b365e485e495971a2c3124ac7a16201da55ec3af06fd29f61d38a7d07452a7e39281b6952b072c14981bf152741745624a8d84da41b23e6c36d22751b3e36787cc950f0dfc55d905694c30db42a2876314fa29821a2c3ad06892a06316853294fb121c3d44a61a12a0dfa4f3c3c7074527962498c5c91cb1edc39148e380960b6c469c6b31f4123460e583ad1a2522e624382830c5a189a404c2db1f411fc61d781c91a251f067d685e28f6b124c89d90bc8f530dc45f9475b86da3e02118c1a7046103960d480e48eab069c81d474f834633fa1b2c4f506c91cce0258c7e8e23013c7be40e78d36039a0a8c30f02a105560d481548e1f069c5c846fb8096455a373c1a921dd1b4e0328bd88d7f1314373465d85ee1afa16ac42f05a90a062e7828083af092c0eb4147847e051a326c36f0005187615790268c2b0bd480f456f8d3215ba308c41b0e2117ae1b78ae480cf131c03345c9885a46020f1c4f7220907860f1835d03c116a626390ec8b3702fc5cc4591857a40722c3c5d11ff114ce2e886d2889713dc225453189ee1f02297c2c90f6914b6195914289a30ccc0cf444d86de43aa20ac2cb0c950eee165810e80d71414035434588ca0d0e82b849117c90cfe1d9837e867b0b1c08742d98b6a15a216ac43107190a0623c845904e3001c1c74233869e0d7414b41d7885a02dc35e9180836711a43df417f89360e620bec35506ae077a0bdc4c30aa218e20bcc2c50c9505de126822a82a708fc2d8415185ca0a9435c41478b1e16c208bc24f02070ca411540ad86ba0d5c13b4067856e18e2032c1ab035a0d448be811700ce04740918103015a019429185270a222b5c0a38ae305d619ac409906102a2054c3494151835a06ac53d85850b36460456f4147835606b48be8103015a045c0338123023a22d445c864c80cb45f403382d9035606b48be8103015a019408b8067023a06bc0918a93098e22d445c869b02a205e459982e7028e13a40bb4147902e06ac0d081ad0a6a19ac0a38ae282f306b40d58a7b034205e429a8427085a2b542bb8ade82f306ac0d6817882a301948be811700ce04740d581af035a048c54982b714f61a6c0d08155166605440bcc4e909ce2b8c2bc8ad482a345f40d681ab022e019c091811d020602b445a88b902a205de3268ae282ab0b9c121874682a301948be811700ce04740d581af035a048c54982b7098e29ec34d81a105d619ac3a388150496090c3d98adf1666109c2bb8ad4820701948be811700ce04740d581af035a048c54982b7098e29ec34d81a10a260c4c0818ae309d20bac3358815102e1ecc3a38427085a090c56a8adf0aee2cca081c0670626045c289806522fa04740d581af035a048c54982b714f61a6c0d0853f0206139c2728ad515b215cc2bc8adf1666092c17380e50e8e153c2a8882315a61a1c34283830b1618041e88ad7073a2b6a081d17d022e019c08e8123028e0c4c2898065035606bc0d68a93098e049434d81a102062b4c3ac900b0f3e1a1c34285ff0c022b6c0a8843d09a105460d581ad116e) (ReplayFast.packedGroup 6 0x19720a3c41f028d026600d80989637173c7cc4af3858609e2531c21b00923e423dacf8f023f440c0fb8f9081170db408f8a63023e022c1b687cd0f69298e5798e2691730dd47c2411f823e22e23e6c4671cbd047e045836d023e2c6c8a18f21092a0a4453182db169a46242e687cc823f0db408f913f2286455c725411f86da047c8d4804b1c0232d42e8836d022a43bc5a6866f16663c74345840d0cb619642d590d904522e6e2c08b7d85f60b8258dd1431e351f3622f907e8e0f19bc32c412588ca422208fd1431da9022e09287cd023e0db4383804b0f6a0b6c35a845f08ca1d24796808b04bd047e1b6811e824b1f341b68b1b0b96012c3da82db0d6a117c3a48bc722ed047e249828d16fa047c0928121203d2df614684931fb61e345cd910296371f3458d836d08ca1ed258dc36d1e0e119c8a18e508f9b1f341b691c923523c823e6c8b906da1f34837845f08ca2c6c5a6c04b22823c7a45cd1a91e25178e232826d0bc6110445c825c964b18f42994b1b8cde3df237bc5cb2215021e59280870dee2c6c8cd846701fe46d424884410f221d2c81d906c964b1bdc0438e368b2f165c2314b1b8dee021c8cf4adf8cde1602567c28f18d12aee2da85668e0719bc2be46f78e061bdc02582db15be4712381c6f704d6119c1b68b4c8def392c7b3836d0d67012c35990148d5b0fec38944639ef63dc43e88c19037911862328be6867708142c0408b84c602262e691bc810f021c249900923360cec2338b1b15761ab48708b1d07561e2c3c8808b0dea1fbc3a58f2105222e8c044433b9c96021c19d919b09260a34230845f08ca399473185cd20fd11861468c9516390cee04384931f7a0cea044c2910c1e183412e80e105620224567863a8677021c249900906da1ea47d485451f1e118c23086f71f8a3fa465e8445164a2c64288841d075e135c3d3879f0e0604d43ac8b7d067602240c54ee7851a1eec7c78f9f1ee207d40e04087a2ea4284233919b20123b9c1b680871e8d470e39287491ed12e6e37b812301c11c1e24982912386047c092812117361c1a08fc493023e111283fc66f20fd2c7e58f8440a393012c8e1507f8bf617d4131862d04ba41fc30651a18c5a15b281dc26b2075467e7739167a2ce3a62045c46721c21e443a5878b1ee21bd47bd8493000e00341468399038206fc06f825d01c21ab41d383af0426022c0e180fb04d605cc1fd803b014a349a8bacee71e2544ce0e1856aa1433b9c72c4fbb892211027bec5cb0c7a17d2783c36d0f693b9e21e80c2976b19bc2bd42698b6a15aa061cbb50186466c8cb826906da3b9c1358ba704ba1d243a586b503e61cc2773c0c31de532560fd81f91f6930660e190a0976b09a40618fbb0096470416d919e96030db460c42699ece09a40618f7d00960b6c899870684d3030c7c040ff9d4e02f476840c39602119c5da919b06da4684069828d0186045404391af1e0d021e146849508821e2c3c886f51ee21fbc3a580031dce037c64a81bf0c1e41b438381a3062203fc043823b0d2e441c1348c709e0f46848ba91c11e0d46861b691a11df640ec8ab874b2029471e13b82c50be946a61b69142a3230aec14c4b8586661a4a580ce41170a3d9c58091c11cc52e167208bb51ece0a3c5c280150026153416d91a923212e161b691c1170a09b48d48b9303e22e1a7b3d19b1cc92c0624a846516023d9a8e1c49505223f6c3c686f71f3a03840918706976b466c5da91c306da468476e8291092a2e8c8e08edaa38b470477c51c3976a466c71d8e532386470472851c388ca469c7b345978b5a165a8e0c015002640a209cc57102712ed672591b5176a3b528dfc2050afd46f633785fa8df715c437d4fb9851e3ee28ddcf7f1f7146e62b88f5ca36f15c478e51b59d7202f474551b389c201928cac5cb232946c614691af84d609743a59156a35b011c70951ab89fa15ea8d4c4651f42469e3a5906e9623119458851a588d63d425dac26b1769468e3cb84a0a34309ac8ab8bf38e4e1d2c0dc8bf304bd467e56f8f50976b2ed48ab519d8a0a11fa8cdc013002a400a8ccd0390c6d465e14682911e49465631e916f22ed464e003803495a32b445ec4e6b9cd602fc719518d808e05d48c68fdaa3231734731518f8bea0c1413b518d8dee0382531c46514c5462e75080bd1d95462624a8b010e0d46062e591769fef3fdc0c6917d826a208a8bbc63d0bf145d614691570e962f528b9c63d0c4545c62fc916f8bee19c423f516d881a43f28b5c5fb0bea0b143244539874e14e27b9c2db051a08747b94f91851a3e428b3c0bd1d8d3bbe1378eeea2cb1d0c3d78bf4a2bf12a45ae4a9d88ce0cfc54e8764a1bf072c86f515da2ae1d2c12f8727037207c409c4adf84de0db456f515b859e09828abc46720dd45361468be0a287012c8a0c2db22070a34881513386da1aca896c5711a05441631c87758eea0ee2589c3ef16253ac61028eb0a1df0db447150ed81fa033a875c3b3216932a60e18ca8a1bf3dfc1b050bd88120da2844c36d211142c60a680d08b3319fc2cc5089800641ba839c36d1fa9298e24a829114c62b127b7c2db1edd41be3c88765162129f63b1878f162104e6233836d14fa04e282ec21b1f69413e2708660a08f095c01c5041857e192a81ec32503353ad60e590409cdf3ad406080bf1cdd)) (q (ReplayFast.packedGroup 6 0x104c63c81af15422d4c06d80d7157104860228c2080df31941ee848b195606846018ccb0a7604a403785d7090a0f6c63c81ab035e11ac07e8b3915822a8c0908c868917332c037812907b638c4632406f99fa14fc29d8129199601bc1fc8c93194240a21efc36d07b63f521eec53f0a7604a41fc8019035e332c57d8037074e00fc665875b0251068609481ab035a14fc29d83f9001a1c4400390188253332c6338a7f150a0db463c81a10a7604a41ee83df17d63244632800d14f62b7c001848519fa1e44852846b19d21104888851b09161e82542c053221129ee53d8a848253003456f913e824f010c63c8c651896053c0ba8127220204a253dc1ab035a29ec56a8059151129ee0d581ad00be017453d4a7f801a2b7c0068c670a76121402181ad18ca33f489f814f08d62bbc53f4a85835606b459a8ac900b62a12545c1ad1515319e0d6800d00f23092094c17502512c06580873e97b72f6c82b4afb8032319c57d4ca1801e00245864c938022002c5864c7984f631e2645c00d16192bbe02e8aee98cf01bc5864c63801a4062623c5d10c4d30a66458c22984f07240db4c0786de2e267bf81bc95f706b400c807495a32b448858cbe95a307240e78ca2956b32d47f34aa784d62f82545c00d00f1206e1358ad0888b0dbc40d427b84f602fc1af81ab06a206bc22280f28caf0d641a88cee888b03c4253829884f72bec32b8d0918ce09bc1ac835f04f614ec2408445197606ac0d78aa7156a02f407980f1090e0a0c88c8a8a956b195c29d8afb09020d641af827b15692a9e6508c0706be06b41b181af039207745534aff83923e3255bc46515fd195e32b8b89156e31925d5c78d0d6a132c3a4915b00c92e2657d8cfc956b342455a8c6695f711141c98c39017a2eac0d581af187202f407880f30c36121c14185cb088a0e4c1b781ad15f632ec66e8c071a0e0dcc801800f1942050c0e48cab184d2bee0d581af017a03c407984870506172c57d800f00221532222c44523822e225d5c1ab035e418a5c4cbab19ad2bee0d581ad0282050c1678b88888b11146318afb18712e761df838e95f702f45d54445987202f4222826f1756338a57cc065099632ac3c64445817a33a41b881ab035a06bc07880f30506121c12e87490f1e11142658c4702852ade0d581af01e2336c0794ab584de324c0d6835906a206bc17082db156a2e740638af89517333c1af81ad06b214ec0d78d0908fa319c13d8bd504de11ac3a48afb15162adc3b1838106fe016c1d380231852447c6034cdd86be06ac1ac81af01e203cc141861b090e12a465d8cdd223209dc8b85119835e006c01a8037079a4462683ccdd003e14fc1e98ccf075e0a7c0e181cf0ada341a8bbc14109c144fe67e8c651c62332a895c5b522413436249849b1a192ea660180fd18c92d4e29f8411035633dc5528ba901aa2d4a893c5d30a991a7e317869ea2330d7c1b181af0386079488c829e99ef335c1fe8cf6996b1ce46344c3d86da1ef261cc3590a760d448954b3d988630f47b98c388caf0d6429d8351017a44aa006c35906c6084489f800d0cad2a860d58aa1167900360d6800d224d195e89f836306b208440d6865700ea003c008804f0a9a14ec2ea8cb48caf0024005836306b2084400286570a9945d60ee856a996b138465a514186e233a289fc06f06b20d8c10883f5199544ae17091b2a22f0dbc66b4e3186da38c2570c5d115c1442e0e981cf193101be1bc853f0a7601bc1fc475b87b61d6a5aac21b037901be03783db0aee2d52880c4cb059e019232bccb50baa06ac0d6853b09c2195c0a04cb583560d6429f835100ca1c441704b55840a32745aa8cb499df0b840324b55835e2d5265acc03193a0d7c1b181dd196a445c1d383b30ad633ba877c501090143ae1e883d700360e4286cc19d069640ca867c50306d142861a6834b04ed422619580f50331403e28e86970496162c807507f81ea066a83cc2c3021d417e1c6847e8c53130c01285570c5202e282dc4e70f431e6c3d084d687730e541dc4ca5872a10125d6cca50d0d221e074819e9107224c4418887002d07560ea8bad1009221e44081e91109220e44181e9110d224e4478893002d412618382108eef1ddc336490783d223ca3a6c907120a005a13ac8110e9a09d247ec8fb11fa005a682c2fd05c1337e82d863a98f7337c63d84931a0940ee1818276a03f0c1c13f8253006911de23b8f7ca0130af483c4fe98636062a791c0450d552bc615c8af0983b0dc435a41cda26213e4270411f8fde3dc47bd8491051e307482b408f843601241b880a70f7a1ad47cb811f0e5e1cfc7fd8c69037a07f45b3808f050a0a1c0e682db05a2147c1a4871b03113c2e80381cf209243aa350c1c90d4206da01ec1d9079e00f2726d12b088539267268f0b1e1e11a47244e4d9e46417c7264f2388d6119c7914fbd833602727cfc2e5055a1d427ccc35720653e1636381c9220200aa7bec5cf08b53d9e194825104fd3c1e08980f09dcf13e41b44cbd997a0e3a71bc4390af52efe2fb862706062efa713c2f904ed32f61c8869508b530664ce89a7072a26b2472c38f219e0e322f0c8e50bc11ed614687b5192a3b9a5a6c3af03920a7a0c0c51f03012cce1b786b48f1b0dc43c640e58d3a03921cbc36f072d1d3e34b874e95fb006457e465d8d32) (ReplayFast.packedGroup 6 0x1d2380caa30a9217ec0e48d41039639b46638e57038e07146378c6d09c62b444dd8a390362099c4b58aef02ba1c3424786fd06921c04186828704320b5c45889d3132227b415e824d05f6083c1084aef822a0b6c4f682fb05c23f5c19189d303762642568cc6f18da15bc32e82f700960b6c105866d102e1d1c10c8b0103f92b064a388bb15a2197408a82db00a6082c493891915530bec170834f04210fce5518e4b07e609cc4dd88c915de13e456089b1022a0474554899a95df175c55189a90bb2031c4db888907762da416584150c8e331c8188e489583152427c865f0a022a8c4648aa90c2b2a8c4d089bb05ee138c16e86150896253440a8aa5091e014c0af43f39c960fcc560850109f209ac55184e30a9226ec46482f70cda2054247815f00a6082c4a68aa515ab0bec32f4ac19546152400985fb1d7609ac4d48ac11fbe0fc47244ac1954615242fd80090722143426d8e4887e7392c5518549022a09ac16d88c91336053c55485fb135236e414d83f30a1a13647244aa98a92140427c8659064e2e6a54ccaa305b609b454c899b00a62aa2558c26d13352a6655184e304da26ec46482f715320582554c2fb15492a8e2a48aa3156209f42fa82c515822aa2568c9470ade22ea2dcc5b90b4d2b2629281e29583389c8a94aa995622aa42c04ab985b63afa4efc9ed13d617644ef4ab18cf609f2557c03303b92ab602c805b12b12aa613e867b06022a8c2a491c68eff1e543bf4aa58af609541084aa38a0a140c280800f001216042bd830104aa2a8603a82109537004c004800f114a22c417b866d102a123c0af8115023a0b84449453194ca14c454cc48f102a112a54bc5110836416a4afc1e1123222044b4895f0a9225342fc85dd01921db472381d31cd92a2e6b7828f1b1d2a2615a85530c712a1612580b894ff44e4093406581e6019407c4a7b831e03ca53cc0451b6929de14680e183823fac0704a718e8a1e2c5eb49f38922001c3a287491ef61e3c5ed48e58a160c2c819476d8eb635941378d388eb709b41358d408e0b36341368d608d2b17446534657885e0f241c6400d8b9e11e400645eb86ee342a0d7c3ed035d15060de8fdd073514fe2188439224114ee4f889f30a99122e004800b0a9900360068cbc87bb00344724369801a433a1b1c00d1ecd0d7e0068ee686b300345784351801a407a14dc00d162509fe00690bc841f0034107427b801a44f20f2c00d218100b6006802c835f003462841ad801a3efa0d5c00d17a50686006869482ff00347e74145801a410a094c00d0a81049e00683688243003413f40a384aa434204cc0190ed901be0c787cf01e6019615e8112801b019403781ad03ca01940938051001a30940378c79035e312c0518cd7013204a460140a3824e01bc007837320060194093805101460dbc001876f0a7e0e4c208800d000a31e413d81af1a0212c424d817f02420e9c01b8ba8824f049c0a281a1059e09ec1c9843d095a31e424980a306de1ad43a481ab035a06bc58e8bab04be33840658c648343049c63c814509262be20a2d10f00c9049e09380a300ca06ac0d684cb028603048a086b50e9205141678c792206097c64c826b18c1028e88a80a32211049e09381a119ad079600e8c628343121c0d08c5f00dd06861af81af00de02641b181e504f60d4424582970341049e03281ab035a049c051805122122cdc14d412799ae06bc0378099222a0034032829b0182137c63c8ba9024d0a6e3c68ce882532ea40538a7104163272093c065035606b429f81af0e222a6453c8ab100b23092090c1ad035e2a5c53b8aaf154a016460b406580de01941fa8a8a814701bc00e804d19150196648812100ca445c037829b18f20d643558f7b0d6a1cbc09484790baa028c29d81271a2a33141ee8c9718b114ee0518c79184630cc64b83dd182d049e051835900ca445c14d81210d563dec7cb87050baa04a422f853b07ba049a29dcc73167632ba1eecc7900de17ac1fd918318610d660328cd685370484094845f00ca0a6c66b41218096048214dc0a318f2343403291171fb63f142208ce8825304a432b41e78baa1152094c0a304f60194258853b00de0dcc81684e10026175453d4065814601bc13d835906a204a400482e100ca079c62f84af08a230c20f3c1af00de02641af812906c6079c1ac835105c20194004827b01460a6c24581a1095e114453d412986b20d4467780a30eb604a20d0c1a107b904a629d84e10baa29ec037835104f6028c1af829b035e026463c8363001e04a40ee800d161a122c614828d124929ee618806e8eb701bc13d8c5f20ca2e720d0c1a118f1122e5688c0d17f2072c5fe43dd98f206ac0d78aa88343068406d80d91535068663c81ab035e2ab406a8b30825331e40d581ad035e233443a80d51169028e61c827b06be0d4414b806f06e60d6429d85d305c201941ee81a1071e0e9c05184a3205a122c0098b7e8147443488b80030ede028c243839919ad028e13d835f06a20a5c0d5853f06c6161c116840f014604a459e8c5483430d641a882e100ca174c13d835f052e01bc0d5853f06c611e46688587045a122c20780a30341122e037835f0c4e317c32543dd80de0dcc0049002834309ec0378cab222e1ad43a4835f06a20a5c63c847919a204a46218c3517de3162094ccf70a7e))) (q (q (ReplayFast.packedGroup 6 0x2fe60e58d3a96c3356c5b08d588eef0b1415f89c1133a1ddc12c89d88eef0b141aa834d05c219bc08a899d0bae038c2a485fb140211fc178843d09be27ec274877709a92fbe010802710a11f86490899d119226a401387e097d700248084bdb84b2249a5ebc91d0362252a5e9c28d051e38ca5e6c925004e27025d9c92501b224ea5d5c95d072a258a5d4cba9139203544844ba981ae036447c4b9d91aa23841ca88d891bb032406288dc973700245b8c2c9059600d25a9ce891d2a12447464b4381c6049a59ec87d037622123f0c8890fc2266a59ac2d70a422cd259dc433024d2cd616d8b31831245f43424b1d8d3a09243a84b138a3614845254b0d8bba0ac431b4b018642426a57dc28d12e12be605690a104592bc615e832d05312b56327857a954706b40d085b70af6193c2d1440781c60e84203812695370fd41c84a99802603cc84e80f893e30724603475f84161d7a36fc01f004600844ce89210aca0782213c42709e602dc33590590dbd25ae10d821d03ad20a60dc905506fd20460718009001e0b1c0ef812704a61c3621780768e03032c06488748cfb152413e82c3231d19c621a84370acd197671d8e3d1a7239141d981cf125118564a089450aa224a2298c009006e22b444a887d0aae3584297c025106d141e511839513fd0866844819c81c7038c28085030432160400780e30a0a140c280800915e1086607185031051038e33a8549154617ec10c80e31df209bc72042198432038c55185490026002428384fd0a060e4422d89a90a1b19c427c421981c62a8c2a48013001208642fd89a90a1a142427f839108b613e2286caa3043226a42a485fb01c6002429782191546004c4d485490bf6038c22d850d07e213e2297cb7109b213e65d98ee31dfe11ac72142198a9213e432f8aa30a0a232428084f90a621602071caa30a92004c00480e30a0a142427f850b0bf60e4422d8219135214bc7a88b431e7114be07185091546138c28284ff0a1615242fd85810af60954824805304322684425842700120e44009845b135239244dd85d9136e14bc49081c50392072c05d86df0efa060c1f4899d08ca11ac2af8e66843309b40b0c26b1cc5038e071867d0cea058428084f90b020864298c54905f619641938614843319d441481618cea2a8c07189bb043215242fd8701135214c4129816104221fec1a5835503be19742bd89a10a5e158c2da89b7133a08b42ec837b12de3c3c10e8f3c8cbb13ec386416185360582298caa301c626a42a4867d0cea17ec4dd82190afa2534298852f041622244db80c70bb219723fdc253026514c655180e30432429c4ce82c70226212c215801f1352152433e86750bf626ec17b84e30afa2534297820b040e26dc05d85d9179a1b7a099c2fb0421038e33a821901c604ca0b0c009001e01d2099c5490af615f427d829b04a62b54108410984a615f2071c67d0cea086412b816101c60b1c55781df1402153c2b08a65098609ac158886f05de138c136863b0ff63fd40998131142a15dc4b540e38cfa19d40b0821904ae0bbc27188b1055e031429881dd03be007c2a7856114ca131c071810918ea4244105880312d618ec2bb8a988a6319f40b08675116203141578aa30432152415d82c913a629942fb84c704da3944146828f18fa424c31b41618432095c33e867502c2153c0ef834d06aa0b2416389f11536176c2ef8a350a0216044088530953719742b780530416045416d821105c2254a4f8c4e304e60314065889f0a0213e42c08a9b1023014c55241618432095c33a8aa30a9205840ef82c90bee1f1e135826d1cd9058610c867d05de138c2b085630f8e27fc2258813102a1e0424788111422140451a8577019625a410581609023138c21183e700b621b23e3c2ef09c61f1c5508815098612fc24789f70a0227c4428826b026519f610c8aa309c6232433e867511d620442a785610ac623a446a84c31541204610c867d0cea2a8c46488eb05e2095c27181df03c20a8c15d82c9058e007c46688e910ea19ac263881120261bf47f28291020d2a8615887c70bb6337a33ecaa3119208642a48013001e19f4475857b0afa140427d829b04a617ec46e82110bbe0bec0a488cf05b63b3a33ec2190012141c007867d0afe094c55042198cea0862577c4250b65185617081150c29086657782190a021604004800f15e30bec03a8aa495df0864414c4f90e1b152432f43f38836100a10ccaa304320fcc13689a88e0300241f8839087e71c0410c8aa30a9217ec1f984e304da26ec41488c912421a6417b85d9038a071c0e489b70e1a265c83490370c3226b44de84b511c6069455184e302ba038c24788890692164418f88f48e1b071c0e281a505ee1a641438349091e238c0ae470184322a8c2a485fb04e626ec41488c913521764063846908d626dc4448b69082a0eec1658cc70c8e40c438090450e461c9c7ce8731203a3e22380c2050416160414d8dbc84330fcc55187010432248445d80cb126d086655181c5038e1c3410c825b9376032c51c4219834a138c34c82f70cda205c3a3821904d60a1c16b825a95a325bc065897c95830934116470d954609ac4644701954600242a485fb07e6003c6368c6f158207140e38701119223ac46e81b104ce04ac45f88170e8e086416b88c3119e093417d82110536) (ReplayFast.packedGroup 6 0x9b47b14bdb84da3caa59ec979144216345144883802600240078882965b27140dd89788dbf2cf4446428985122d0a344c59d04591136842818c85130b141658289089a222436f884a85130b2c16282c910662f6c4448c4b133a13144d382bf132e106429483d905460d741a6884b165a091c815822d00fe161441780b90c8a1b7437086b70bfe402c37e87e3020e1d7414489b50d1216744de4c4b85960b14164883317b6222415f8997083214a41ec801306ba0d3421c884b136a091c596822d1126168c2a786450c2e03d44d680d90eed2cb642589a7001e25bc05081bb010a34a2449c35d069a40ac116807f0b0a2cb2419c0090069113629482bf059630d42268833086a10e42d18259112600846254893801e004c0048c331125312e4278c338ca215ea419c2cb0a5e14a2417c5bb0ad5113616582bf059214a461a83d906ba0d341168c33089a0964417852f97de14bc44a482f988615c40078439014230a411088331bee381c4178fa2985330a444248338ae208842c78df71c0e20cc7d14c439e4e074c76c444d85960b24294835d069a08b415f8c3518660f6400786410d26310c1e483c301421134625885710e6211c700859504b2012479588d31db1312e010889b18722212621c00f17de028444d8885106e30e60428e00986b2234010884c98672cf40dd8c298042211a612c9cf00d22132611c5bb0b4d308601d876c97b70f643b64529859214a4162892107b2002416580350ed92b6e4208009006a24cc43e89250026003c07888ef013e03540418d228a530b24165887d034e0b1449082bf124a0f641aa835d069a2d0c32189330a522e6c21a8439125a250434e8adb0c2e24ec25d8bdb17670b8432a8115152e24fa56dc941108224cc00789490b46162c116891d0142021456d8dfc973718fc43e452985920b2c43e8b430c8624cc1628921057e24941ec835d069a1914294822d0d2624744a48595123a24cc007884101420214702828f1c4914a6294854f10fa069c492801306aa0d342c290250b76169c2588941205603c434e818f10820b8412590f9124e41840a845298a9e24cc20c887d124a004c1a680f512762ecc28b83e90c0e252434985850b76169c4a0902b00fe210487c90270fb10fa6743826d1d5d0f6607182c905960f641f4887d0a52049c321c4310c7f210401189288a530b2416583e910fa0f640718127083214a421884c5125114a61f482c910820b1449082cb10fa0f64151835506ba10cc2178941049615fc108857b00a617b485180c9126d0fa61ec8b9b0c7e190c16282bf05960a8c1aa835d0a522d0c20c843108660fa45f78beb17de21344e089cf048e13142aa8d61036209ac4a890a300a6084244bc291051a35ca3bbc7771a9d14ae2958a8b0eef35140e58d468a5714ac73c86ff83a63a3a295c1c916c514a607189971112049c218843317de26744da855515150fa61ec842f08320b2c1f4889687b318fc071854905920b141ec81270a5224cc28e85170a22252449d893f0c9e17ec22384ab1a1e11fa294c3d90a5614a429185d7058a0afc15186ff132e269c28e8511137a26c432a864f133626ec18782eb0cda205c3a3824710951bfe16582bf058a18fc5cd83d90eee3084611851d0dfd308e5f589c48dff0afc1ec82cb058a1ddc61086ff07b2144428b82bf0c7e0b2c1628b9b0eee30841d08beb0a9227344ea89c90956193c22385fa9843008442b851d0a222134439886504b219544274b63839e0a3c782477780260024007888d1112226c28e85111166229432a877687b30b2416583d910fa0b14444889b106e10841f48897057e22345cd863f17d6038c0128bfd11291ffe71d81cf1c890fa616582c910fa0b1444482bf111a175c33783e88eef096444943e9906e091c0d482a306aa0d74458869905e213cc1f488810422014c3368813102e1b043a380b7062a01fc815888487d30f6c19d43d99736190c2eb82c9058a0d541ae877707d22484499884108422d8c108891905da3034496805d0ffe17b41ec47ff9242038c49b81710982032427688bb18361ffa606c0e317fb10d40934b6385920fa4499884108421ddc5cd864316c630344964b6380a60b2416289211736190c2eb866f07b30f6c2bd83d9128d0fa65fe87771736190c2eb82c506aa0d74010884b10ae2d8c0298c0d10a6106c61085ed10de15ec1ecc2f109e610e433683d910260de43c083e8984315248de4c0d886a434a5b1c549042230344298b63237930361ed8ade97fb1bfc3bb4a71939a26c412c89e28dff2e6c31f864305920b1415f82a306aa2ff42f686ff124a2fac49046ff8dfe2fac53889c7019234fc0e58d388dff038c4cb884b134e30344d48421048e35cc69d84c10522031c08388c90dfe05c4360916897fb2d0c21a8e3697d729c41478c171acd29c66ab826b1a751dde5cd863f0c860b2416282bf07421ddc5f58bfd12522fbc5384bfd97fa009c011884097fb0e84538cbfd181a29c460b826b124a072c69f4a719a72356c6b38d611abe0a3c248811f14e130364cb892115160a3c0e58d6697fb0e846b58d571a7609ac2558c188eef0e845cd863f0c860b2416282bf0eee30345fe89251082008c5b0826b1a76305e135828f1a8530364cb892117de2d845458c03839635a41d68d6a97fb2fbc5b0826b1a7e)) (q (ReplayFast.packedGroup 6 0x13dc25b8395167b468c3ac4b319202285c50dcb13063e2cc209fcb3d027e16542c78a5e8e9f286c4818a29096e1d3a17dd0170512152432d862b06420bec2c04fbd907e21cc66288569f270f3c5b44db3929228ec4b68db313793dfe205812685f70bec1078aa49efb21a42a8886c9ecf1a7434d8a589e1b34fc7b381d303923c327b3cb611aed060e1088a83125a24cc49b89291292014c0c14f6386620c8c32d4b6198062d82795c325027a06722d9c2490b6537662c780851bb1107e20f85b2880b0e542024a83834606a45414f0b86420a6277fc51720b20b1275bc52f0eed2fe609b873c925738240438e128fff2fe449587fe9ceb020470f4a7582e6121c5d480db111929ce47688c3198a2362460c5211fed199682c8664858b06a425b88c0811319bc2e685f501120b1489b8e3294df19bc2e682550356048432f865b0d1a137409385c10c910a4e24a829313911f4e3e98a7514de02345394e6d95be19bc736857c9c9f13ec2704e3395be19bc2be84370b9a17d40448e3309f6049a719c2c50e0e44c419382f9015a0482717c68b1ce9019e03384c7212604125c5cb8b1f4138ae00c88b89c530b6c566c26d159a3e82627cc5d04de09b46cc4c47800e0f72590c129074528263b1878f162126962e9845c933f0f047db49618aaa313a4adc04d1f79255e1468f0a8e73093c194822c8a7b12a462340ab81561ce429e494f877e38a2051c66f071a2b7c051857a9273027c59080a092630ddc893492b8392074c727491b84de3bfa40cce2b103238ca46fc1d30f8d232e40e8799094103de07b80f5017a0672460c42b0f3522f61ca80831c2120662488e2e8bcf2064335456f8bbe032c2b7450d85ba196a285c1a90f65002e2f380110aea0dcc2b9800b024e142c03d83771e7a3c3c75b837507a22304286892b127224c448d8f2b117a032c02f8d9c91830044005807b133e26ac4d2894f11960dec02f8ffc8a1b179c1b983771e7a049c285837507a215cc2ba850d12c2255c4ad88c101963952286c5e7002215d41b985730016049c285807b06ee3cf40d8850d1412237c02f8db08a1b049c2f3837703620dcc2864f3d8bda140c23e495b92c20dec4ad4f2b92720dec4984eb784ae3ada787c3050bdd3b9e4de89a711ea33144b74bd797ae06c4478896d12ba331618d8cc49dcb031406389a895b703ec31f8ada8bcf2d0c2f34ed384ae077a0c1c41d0d2e14740c14d3f9a7e2d841d983af1dd934fe6ac8ee5039e3b4a5fccd3f17f234e2771c69720192dce28b851916e52aae25e84c515553aee2f686449d6f0b240ef418389da12f43d58781030535261d68d489d1f39a46218d709cd307240e58d8a8bcf400c2f34e439c8609b47344db3836213e262ecc5d1b65179e2a685e70c89334e34b831319a63e7a2f7c2c50bde09e2744c31f0d092b265648cbc835f06840d74e6d886e049a383c5cd0e0d399e23c8f7c9c8f11d40934131848604c2722c075229e01da71ec0ad06b138de218809e9c630e3c8bd843704f538a61d0865707b900b605f802c9b7b319c3b882fd02e136e628481269ad7038c53f4d69a24216ac12881029abf0dd46bc4d4780f2160481a88e49a8708d467f87ce9a830ddc2a64d2382e6121c07c4d158946117422c913906bd0d2612082ed0691343615480d90209342e19181e486b30be41ac4275885e049a095c5df0256032c13a4d098036331c33490fd0a02195c0934d0786ea1532358c6b108813406137916520d933f61fa83e299ef0d2c1ab822a99df052c0a182fd21ad2e3e136820b171d14f610e853c99d30ae414c834b04f1335e66b81bc99c70a3c8034ce185120a543134cdfa25e157234fc28f0d3d337666d8ea7094a3d1a66dc4a3094e3a6266bc0850051321e199819a98c3146464346f98a32318209dc13b0622146c06b86f92106062265cc25705760482098c13100b232e2667c68b0b49332e2158c7898b3107462c4c938bba324a1ebc39d07ad07562a981d5151130be37180250aaa30ba662c521011a16547fb444d828e023418d844c997f107c83a4405883e163c0a38fef080931ae28983190c061a146358638997b13dc17b815e99770c5c28f818c98a3008c15484c5020d2f4e5e98c511c5132d6135826f1d6d32be23a85d51f8d32ae2bd91350afd329e1478be8994b3e4c22b4c379f8630dc8914b2b87222cac1c54ca386420792650c27308d626aa64ec42b098a008c15780c52145326687c86bd15092d7e0088b5e992f069427b806d08951dd62a8877502f5324e158863a992317b43254c8b8622062a643c6010d0931f62f6864698f3020411e80b8961b12fc5864c73834610840418c7298eb10fc287916298e7147c0b646e7859604420acc6e70ee60562637c325033d31b6074819a98cf41340544bfd8a022ff2632c019009a2d6c183807498c70b2c3234c618c0e1a12212c4250b5d316628b8ca49843069c26387b2979b185c3234a85885a2a12294c2f9064604821ecc5b50b450f5e21883d6857f09b44d642898512038c16482bf059614a44468129179a0b1415f8529132e0b2c1ec800905923082294c2890a520f6407182c9058a0b2c0938419086210cc419856b0a5e1db442589b518b215544ce4c59848e35bc44981bb12dd315644488a9112a15543824c518522406a625cbdb0396) (q (ReplayFast.packedGroup 6 0x404c37e8b0d11ea04ac0798879053a2ea42d482b71d5211a4082412b88be19f2065cf0f11ea004c00780090ca623f4065825911f1032e009800b053a03cc3378c62801715240098009001e17fc3159017051204ac065800b1212245c28c869703ea241425a82e90ca623f418986851042038c13a812712021064276850b107d0ba625a89170a321524330890d05fe0c8417084e5087e0a5c08a84d501a645843d141f5819604ac80b85ed01c6002413a8129024e0e34571400b819604ac80b82890a9218ac2ff80e30a96004c0058329052e034c1a481f505d209d41b18a3b205a045450d4363802603cc14485ed15ce3242174c5ff0a9218ac80b82890256002c0098329052e0d240fa80d301c619844d282ff05c2045450d82e88693038c20c812683eb152431590170512002c194829701a6068c09585ff03ea198417f82e106c6045450d8a4b14ae297c25a84e50d3a31d20fac0130a92117c22c90170c560a240058329052e034c58981a3019604ac2ff80e30ca609d4093843309c2045450d8b31149627bc52f84ed096a0c4434e83528017032c0078349202e04ac005809d03e9002e66784330b6a002a1a4c0cb01c62c82174ca3b0bda12020fac4170195057e004838d142e280c51d815386f63c32065d01702563c3c14485490c5617fc071800f0196198417f832105c20a5c08a80d3024e057c05281531dce068c5898a1b1452265418d808d0312420c38d81f512920ab4174857512da2f5c620834885d30ab45148995011a0c6c2d5813f083e099c6fe41f58b560c840908237194632e44b6813f05da315c2398dfc82a7003c05285ab064204844868909122e240c47a850f11e6054c18e859511de328c65c88f1121e20fc17681a9010a403c1328dfc82bf003c1b1809f224208ba0a9c903122e106411b800f0b560294479831d0b2a1a1440f86c1107e021405c8dfd028f072470240cba02e04ac78785490c5617fc0098009001e194c065830d069e0ca42d580a502a623f44848917120623d447985190d0a165440f9061028e23bc11d8cd318a6086c66141478512077c2a78561028e243a0a9c2891626057c0ee81df003e153c2b28561027e07d4744881d103e20843b990610e360ba44bc89f5144210a40a942e985d226044ba84b7083a0ee2174c2e9028e27a20facb13149628a44ca8a0314be0234202415f9626068c2d58f0f02be20d44f78a29137a25244ca823b011a07d47cf90831916045408c88e511d907d66208c4518ae06c40fa870a82bf068c34b8e891042402c38d815f05f602342ca82e91bfa38144cd892704ce0714239c2650ea10bee4b7891d08e6092412089890aea252a174c08d05b6322a0afc9dd134e24cc4bc823b1f3d032e0958653202e3c3c14485490c5617fc14b80d30196057c0d18b1305d20bec34b831f1d122084805871b031a01fc6b4822f14e63b9c1858121046e11cc66289dd1f3e24ca239c9731f3e247217dc9ef137a23b44a4831105ca0c2c156841f0aea0d8c17d441f9452068c8908a5f163a420c0c6807f011a08bc4ca42e982be04ac80b828905d227bc476830b0242094c12782fb92da07a44ca42e9962615243158289052e034c2ff8a1b063e3a2408a88210e36063403f811711ca29ca0afd01702563c3c14485ff0026002400788fd1212245c45a88f50626146418586850242402c0af88ef04a6093c48388f082bf08dc34b83131f3e06a441f40cb80261524315901705120a5c07980d30256194c2ff8009001e0bec065874f0a320ba40af85ff063e3a2408c882113ba1c6c662818d12e601fc6b4822e85d317fc069874f0a320bec00980f3202e15243158009001e286c0afc8fd06261a1440f86c11206003c5b490a7003e23bc41f809f0842091c6b4822f0172021447940cb8bfe04ac32985490c56405c144829701a60bec009800f029a050407983a501c6292c48b8a29019612d451d85ed19222da41e684848197194c4f7811906220ba42a4862b202e0a2414b80d31496146c0c487150e3241843c98ff5210620d40d282830196285c27a841b0e12057c3ac8045154e3222065d0170512152421a8677024217bc11b89bd083e175c8b985ed07a228ec1bc80cb09e211ca20fc2890c96153c2af841f14bd0bee17d8a4b122e27bc5148a030a360c4408c8395096e062425087990e2d0bee291874f05f627642f388fe8e9f24244f085e78232286a17dc0130012003c25b82fb11fa240c189839511961a1217dc4b714363a2408c881d13ba1e641ca84a08257405c14485490c5617fc071865b0cb20c8414b80d305f609d409585270342148c3a785e71402292448a8a27096e0e544658e888e9f22d44708523173a235474484b71195149e09b8d048a47148c29345e78256038c2a4865905f609d42ff84f70342179c293c5270a3214743a789f88bcf405c2a4865b0cb218ac1908289052e0bec0718275034213dc17b81a502561a5c06985ff155e179c7444aaf9212240c59e88fe8257038c2a48659202e004c31582890cb60c8414b80f305f609d41d280d30bfe292c48b8a6b1452146c0d186991f7e0b845be835705c60be417e896d137a23b427b8b3d140610d455781ad12920ab40d8812b14760e0c23e917307a12cf625b8395083a2cf27dfc69901c609d451481370342049c4768a030832) (ReplayFast.packedGroup 6 0xc9c0d1883105d20414142821504fa26b41f482f10d160c7c13685df1d022c7c742431f8d3219b47568817043a1d1c4c082370459085628a8a4909d2175c10a89ad05f20b8408a81890cca1c5210ac5d714921a640d1854904c60bc42fb866d0512202c40b90830e8e063411b821500fe0afe0908cf71301041600985490caa117432882cf1d2a3a34313868b05123a442b882bf020a098c2fd845f0f510afe73c8e9316120afa174c28f1d15041612f87490f1e1104065c45f0111002e2a480130016041420e8a4b01960a744e4828f0522180c522828905d226b4787865b0cb20b3c58484cb0be211647468b9f04bd0ba614e89c905220a3c17440cb81961074525831f1626002c2a4801301a62a6407c80f313020af4785865b13c20b6c0f4818912c61c6c2ba882114821634343441f932a18044c6441d820a032c005841d053a0ee41898473083e19bc14e83b906261354303850b083e175c14480e30a9219644e9810f218a29d444688cd03c631dc30e450b8c0e0ee418982891c4e265a26ac29d07720c4c144854900262754147829105d226f458485f108b235ac5a942e985d239e2239c1050016107414e83b90626152432d8f0f08e627544f78259137911ce082800b083a0a741dc83130a9235ac32d8f0f0196004c303841f0bda11641dd829d138e265c53a888d0192206220fc2890c8d10760058549002603e407982bd1e16196c33781050016004c0798c6301f233a420f82bd0a923c2c3308d6b083a11cc24884a1894209ac1368e5a89433bbc71f44739c8610fe48d826b1c85107e4de8601136d10760d685490026002456b8065079610161f5838c8773180430289d48627299c30389d085eb043c45141f5801e027209bc0e315d50416065800b0026041417a83b903ea0b3c009854908b22c4c14e813713aa272474488210e360c4c8838405092635ac82e8f16880b4174792431396260a744ea831f026e0b3c009854908b2068c071854b022a10147928f011ee63ed410a8313132e40b417c9033139a046c466440580960b3c1308c1d0e910ee60058013050603e47538363851a3c821a4c04b10190bd60058013020a032c17a828301f20d244f080db1d4d0d2612c8ea701aa036c45189ad077619f217ac5490cb6198c082800b00120bd477d834904ba1d0c3d7866f1ebe2e3c8388dcd15363cea1a4c00b1df60bee1358e6485eb004c2a484591ea504160658b130a92004c08282f50cb60d2407c89d513923a24410882320161c6c4df8b3514ea41e44cb82e5063e1a5c0d182db220e01fc08782a3058e40ac3a3821705f50d262a482f50cc2132c32d810508be032c0058013053a034c54c80f3057a0a6463e830d06920d8c16d89ef12e6087410d88c086c7198c76e8e290cde3cb21a4cb130346286c0c48a4b132a27bc533871721061a6c25c90130f32127c22187910e96097417282b10ea218dc10a826d1db90bd6005801305ea07d60fa80f885eb0b3c08280cb1626068c005829d13aa272434b831f1d122084411871b026e29d483c899705ea441c82e807f1dba3af4132826705be1d1c11b8217045625c217ac10500160a7406589c914ea41e44cb82f51dba09ac72942f58016012c17a431d835a3e0a189c26504ce3b8a17ac29d1056440a09bcb13053a275474488210e360c7c74a8a1b031a045403f821b062625c2082c0cb0346002c0098283062e03e418e8a4b01b63a541428349026e04541b1896d05ea0fa408289bc85eb3a1c1038c830bae19bc53582f52042199a1b1ce95001e2df41918995043602746f54137859e292c22f8b131cee062484087150e2e3aa482c90130772175c09b85ed06c6299a09bc5490cb229ac09b81e311d90ee674385491d5e0fa43528acd09962c8a1a4c5490cb627bc12c812b13790c7622f8b130a923a2440e901306923a547438a1b063a0a1459a865b13c2198c7148eaf0bda27ac1b1c4b90c6d0d2606a80db051a228c76e907905d226b218ecb131d12208438d83171d2a3a1c50d818d022a01fc10d810506260ba44b74313864633dc170410585f20b841a682768197002c4848917020a0a7447c83190c0e1be440e86fd01960c4c43c8ba909760aa468681071d2a3a1c0e4826b11de23d41608e268627002c48b81050196242414e88f906321be441186070d2e41e447a8313053a23e41528c811d2a3a1c1338747042a081c0e288f311e223bc1638d0a8627242414e88f90c0e0a3476e82e984d62f4a065c00b020a032c48285490cb6004c007800911fa0a7447c825911ea04ae2f9827c820b032c48289170d2e242428c800b0a92004c004800f01a62a6407c80f311e60a0c15e831d1e16196c33088fd18fa132c48886010972318440e882320261e6424f84430f221d2c12e82b105ca18dc656826d0e8e085476e40cb922e242400585490026117c22c810501961984486843f02560a740facc2b1e1504ae484801301f223e43038f25051a3aa2082c9171212002c2a480130cb6245408282891e1603e447c86070256175c2ef8b0911e904ae22f85490256389c2fd4105922a117c4848549002617d448885d90c0204140958b0101f104ae796829d1d5e0a3447c4105802603cc43c829d17523aba065c0130a92117c22c8909096a245c0058009001e194c47e8313019624443008c61103a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d419b90010b010cde246833703460d04488890511ea3f942ec8bce8a9712e425a8a348933146c28b8902866f1a6424685350f3a1ecc09a9013102a0cdc4888fe511e90cde0c483370622277c336448d89de13cc50342e981c61524009800f09c205045df848080cb002c32a864f002603e419680f3057a0a6430c868b01a606345a180d5087a4204818806505d2123445a88eb0346146c474869b0832002424f87970ff23f943ac88c909e6302c05688d7034219c43b4448d81c61524004800f177e05ac57183ed1c890ba60718009001e12e425b88e913fe10d4722816a80cb034c89c841900260ba4246851b02320c440c487150e2e41643cc849f097212dc53289ff03c601942eb83cb15c512360d284191222245434d84b909ee458c28b8903085e10cc21884171202243c47f883f00fe154402d806885d3069447d89eb13da146c34d84b909ee458a0c6c00b002617fc0c680f915e203ca0c6c5ff1686106406a800b00260a742a5843d21023e0c3278655031a090424c848d05d20a444e98699192e2332174d15106aa043a0c6c5ff05d2063224ec42f086615ea0c6c29d001e23e44df818d138a42b44b8884d013a020456e418d91f20c440c685c715b9063647c851b001e01fc71b818d13821c5c25b83950f3212722a5c5ff053a2d0c89c80d50016003c291828f11f216542a584910b52271404f8de30b8f020c42645a9853a003c8568971013a086c6f1454b8a460a740078e9b0a9627041ca89c5215a25c404e821b1bcd152e47c800f1c6e10c42a58de68b2b20ac3da454b909a020c4e2452396a6148c24a849b1e29148e2918f528a57124c7a3452389263c5a285cb53051e3a9a26ac21d1bd111ce007841d813e08ba1f4c009006d085e3bb83e9042d090653a8ba910f1087e1208e8f043e1ddc1f4c1c90dfd087e5fd8f67057e08ec10f83e901ae244447a890f0aa6099c3aa43e99ece222445688a9151220141338746857f23cc06b88848483085c15f80d7122223cc120890e857f22b445488850483154c781821d1dad085e3bb8e79039e3a0a10ac5490bf200241c7821509f234fc4fb42158ffe15242fc8009071e08544ce88df0ed908562a485f91e1a09ac4d489b708d6119c2ab8f6081ab038c093800b0026035407c832d01e60af414c868b042a242419682990bfe1864522821713020c6c20c869b0346003c15f812103ba0b8c49d82b505fa1ae43a386c1100a0b4420e8a41048205ec1f48e3713f11076868885f13f2009463c42d18ada10e42b442bf93020afc168893b03ea0fa42e3856887d30bd410d822118850bd617a81cf03a637da18fc21b04423c9a17acdfb0392380a168c3571972094c0f086710afd0afe1ab898122720a0c484800f057e070c65c81e110be02742b38081074e34a414f8d2a857f26042e282419276291452085690aa6362c118c21d1add085e20c8283001e084c1178739045a094403f8e37013e24ec11b885f148227e41fd82b50c52130c012873503a90856484800b0026035407c832d01e60af414c868b020a260418d8619148a08c44f086510caa38f45248a3f135a13a417885db0a2a085415882168463007c20c8a450d3624240d182cf06220b6c16881e912c644dc4d682b10462048411b86b910be1b0463c4231935a29142a48013001e0c241838a490bee05042ed8cb51c71041615f822c81ab242400585490462090434682971392189c06a8104857f0024007822f049e38dc01c4105848208c4005868d052e272408289e1121209644d682bf023240ec47042bf820a2784120823100161a3414b89c904b226b43458013001e3a2c81d81411c5e087457c898081ab03541f44241820a0afc14e89c913c20904484829d1392035483c88a2857f08c4082829d139227844848013001e09644d6903b0282238408c8e71051e39da118c909020a278418881a300161524004834d06ba0a8c1448a45057e228c17a89ad05720b044e48ba90c4e24ec17e823105ce0bac4b18a490aea00d42b4852a85fb08ec12489810d122902118c4c70d361d1c1188805003e14ac2a7827d0bae18ea17ac2bf11460a24522869b06ba0d34484810513c20c4400582e505ea0a7415d85ff0d1624ec116898104761d542a785530aae290486889f885eb04144f0825913910afe08289e1057a0b0c4e4824184b226b2082c00b0ca229240828241063e2ea445182bf05120b0c17e42bf820a002c3288a4904820c7c5d482f48483242400583270caa28fc10a85150ca229242748241148a0a2414b89c9062e389c4d682f1054a085a120c1051212002c1938655147e085428a8651149213a420e89c917520c5c15588a30482085c17182f104ee26b210bc699034619b4405881721061d1c0c5823700fe085c15f42418d32068c16182c7135a24ec178866d1016205c8418747031608ec120807f130205dc4b1441d8ca2292434c832703460a741198297057617fc3458359045a0a8c15e893b135a260445182f1063608ec81c85a887d30eec451431f853a08cc30c835905fb29142ed89ac842b045408d82e105fa2382082c00b1212085408289c8842b195451f8651149213a419381a30a920a7411982970c321a2c1ac822d054629144d685f71302176c178831b063e3a4a082c3170506195451f8651149213a4009854908ba) (ReplayFast.packedGroup 6 0x4ec0c080db12e2273c01c8431109a2714040858f1932061e70081cb1bf9060647c88f303760604218883f1872240a0c0c90f11fe15ac2aa831f1c0504ee0048135887200e2073c065031a2d0c89c80d50016152409a813b01ce1a343458627045e0a5c15d82a305720af416882bf1066060406b84bb11de087c2198439120614bc41f88ff072a0214695418190660b44004887d115a12e410f8433086e10e444d838d0a5e14c444a8395180635ea073c13b026a01940c68b4322720354005829d0482039c1638111003e00cc0c080db138221340c38433117a27120c3c9c113a2159c4e781df0aa2093c7948e21043625c20c0c4cd11f2244447f82ab0302159c4878551051a3ca20c0c41908663b4c481854f072a4412073c29d05a205b40c0801f01ce23e448882ab0972061c47981bb04760754794890f0aae10e447f418785560cc4117822b0b3a08dc487828d03a9039e00f82d101b6274425c80e7030e25c411790ad0b0a16744e289cf109a154c0418c98830f0ad400f8009042608ec0c382e303121a4c1a790e3139e154c0ea821b1c410626004868f024216fc2d384310071061e11d831b056a1a6c0d184190d721b0463c884c81cf068c1a6835d06aa0b0c8158693132e039c4b84181853a05b41688111069a0d741aa82c320561a4c0c081a301b625c44e8899701cf0c6c073895103623b7410d8dfe81cf106410883ef0b6e15ec4e7865101ce0b944df418191f223cc44b81bb1dba074c794413b80ca2d0c005800f027505b649280db11dd04d60328b430016003c09a813b83ea0cc40c0840b013d04d6032818d1686002c09a8331045e08ac29985a1049e3a1c74a8deb05a23aac0e588ef1266020c4204135826a01940c68b432272035409d829d1d0e3a7474a8deb05d201244b8897311e6263418b82ab04b20b6c28d84b913e225bc0c4871720f21bf40838884827704d40328b4301aa002c2a4868d0c4e0a5c15d82a305720af41688833042e23bc43e89271242247441381f703d20b6c09d826b1cf21ef46ef413580ca06345a1800b0a920c9c0c3813502da26341748627052e0aec15e82d1128a20cc10b42e99d2a086c6f5416d830e01940c6816c830f002c1938065031a07d417481818a921a4c11682330c4d04d6032818d026a05b6174822e826b035425c81350a1e2d0c0058549064e1944032818d227210640c0816d085e10d421b86710b4e165434984e90c4e08cc14b82bb06b20a8c15e8833043e21f430a870e82db12e434d850f142a2404753897709d2068c345831b082e05b40468a048303035425c869b026a2d0c0058549064e01940c6913909ce3a9c3458627082e0a5c15d82bd05a220cc10b88ef1266060448e4135801619541938651031a2d0c20c80d50026003c4868a5114aa068c28d869b09720cdc50684f30a6a1e7409a90131fca26c417c82e1022a050c0c4818720760c6c18b807f057240ac4b8433781aa002c32a890d0a3629445a18065031a10bc21a8437066e11cc174c5331d4d01960c68b432272106406a800b01c6152400980d301f203cc19682bd05321a2c30c806508ba0d4c32f82e91c4e1a642fb844d121a29444d881a30a3612e47f288030f6613bc2408a2e889b1064274844d093212e425a848c8933068c274850f0d32038c3ce8c75202612347f284811351123607184811469113648888f509720bc47f285db179d0d4e007832d0ca212341a98433082e0274560857e86a712340078013029610640048473014a113421c857500ee0d4c4868a1f13f621945068965072a020c02e8d9286a7003c052849906a6244448088ff120620fc34d84e703522cf21a9c4cd06a61a6c4f5850702463232226c499001e004c0a58419089a12e4528891113d626345118a590246163c766444d9ece003c05280130296113448689e3143e293c4328985141a0c442c7808318e6387457484ed0f7d113600780a506a6240c487883f11e6163c0428e1686a7068c22689dd140a048c18884e706a511360d1844d12e625dc091905a891b10642178435086e19c4239848d099b12e425b89fe891b3d9c00780a50932004c0a584cd14a224442468a22899b003c05284990026052c19b84cd11fe240c487883f11e615441ca80851c19133624689dd10ae25e451089f5024602042a88df2891b11344b988470246020c6f8444d83460c6c046816d1be213347094337921a287c4fd8a4f091a2612174c4190a92197c52a8a651c4e143c34d84b90bee0ba42178435086e11cc2ca42e9922a068c0718a1509ce31d42408a3880cb002c00980f9065a03cc15e82990c321a2c069818d16860354071800f0c9e195403282e9089a0cdc0a69176889b152c20c81a1085e10dc23984991ece16542ec81a30b8e113451a85a914451766482883f09de06a4557444d8346171c2268a310b5228822e3c9f712ea27d442884ef063631ca226c1a30aa211344be89790b5313bc59e444d83460c6c2268a1910ae13bc040816c8b2b24545328a01144e29744c8848d8aa2113219bc54b002603e407982bd08320cdc48a8a3911d6299450a81a30a3613b481d869b0f3a26ec8098b0c866f152c00980f901e60af424683370a36126448888b5086610c481d890f11fe23d42a88aa0866f004c07c80f3057a034c20c80e3066e045427043378a92)) (q (ReplayFast.packedGroup 6 0x2114108829b0af6214c32788650a1e139c07387e3084a113c1a38847205642b442b807f063d039e144886d09723d9c20c87b318420d0441b82bd058e0b441dd884081b321a42c28419040a09142bf85af085e10d43ec85a710ae21443c2902b00fe3162032c00b170a16dc33780330512002c5c28585066644e42a480130bee0ae416182c101ea20cc83f82d109a2420403f806501b22724149893b1146008444b40d9802603d40368945124a21f430280d91d4d01b62918217031a0a344e88353139d019600980f510be2134420883701b2085a019c00b170a16141998013053200cc2dd83370bae019486d907f00fe102c0fb812101ce19cc226854f083210d42b581dd003e01b439e857c80db062415f8869107621bc42b88510d3a069427b81e30a2e12dc03642bf9932239c52e8a2113fa13dc0f186991dfd01960058b8500660ccc2dd82bf085e10d433885a70ad6093c115818f00c90afe0058b8500660cdc19985bb057e123409086730af512361268253184610c4417444d9f2610ea1b2c9c313b609644d042bf80162e1415f8032866f16ec3238c3b0ad2039c218824f0b4d0afe2dd857e81b727144ee8259134d00ce00583330532004c00480db09a203d401984391da608ee01c811282ab24ec499892d1176246428b83648067004c00583330532036c26880f521b6420408a8649170a44e420c8f67006605544e78a5910d20aac30284b9035208ec856822b02ee288412789670a2e250415f89fd086a283c54b8365149e04bc47342bf89720e540128557220908ee3248a590b4e262421889fd047625040dd85571e5108ee2178a0f001210c41c68a5901c615240ef881104a602b482f917112ce26d4518805d0bba31720aac649053216140aa89d110da0afc2d3898d085e10c42bf89ff0476251412981de8477092c0dd82a704750afe4368009215a08ac0bb824f128a15fc21a89ff0a0e00e42aa80251af5055632481550aa60afc30a81df04a6093c17ec5a705af10bc2bf42bf886210d42d382b182ee15fa0aac6491ece0a642c284190012055442681a921f21f748309013057e169c2178431071a270c4e082d705620ad44cb8925015a077a16bc4b901c618ec31c85d708fa271c276837b0f56125c79842bf897208ac67b8177049e254449282b5151218ec2eb8279132e06c477e84911dd9055625c82ab0c0a388479486390436200483090f90b62211c11b822a80673d9c009800b09a203d42c289c9148a29041558155127607840ef8253006608dc1278963015a27e442f8981135a15440d490f9062a0bb47f84155855629042c284190aa609242d881550b4e260421881bb13f2217c11dc02512c105563ed90590fca002c86d833302ee258c42f823b13c20c3c0aa423b801619440968a490896238206dc64901b6002c1998299170a161489c841900fe102c0fb81df02420b8c12090f7057e08ec4e48a451276290442f82ab05fa154c1a981a9091908ee7b382d70476274452c886d089a0cda246c28b1fe511360d48249054e0fcc14586b887e741842e44337866e3c840d48249054e073c5428363850e456211dc419077608ec4e2836314410eee15a884d10d218142a982491a22419c794423b883208ec21a83bb13820d8c4fe43bb848e0e54314423b8476270c1b18a0e847706a428b84b90832038c18f83bb0c9e138421e83f30c0a273c11d89d287e712e48b1849f09e61e5c52e87f915110eee4e68a4f06c718141a9c553066f3ca478281c919310b5e7b38419124a25144998941108212e4302851703520b5c21a892d0476251c18f864f127d0c7e1f984e70f0d0b5e4948615072a3d2a15fc07f0c9244e40059081031e0a4c15f850b12490afe10b810f10650a4e522893b1482217c10b8553003e3262120c40b001e02820fbc40b001e090206dc00b170a0ccc89c800f01a6066c268840b01b619240fb81210483089c05041f780164204199829906ae0b8c16e81df03ee2724148836283ef034c291818d1de20a344e889bf124a1a6c25c82b505ae072c0e2863918f640e20c6c29309360a3c7758f490396249206dc40b1846089c09080db01cd0626520885f149243e447087db20b2078a073c5bb0ad2159c1e781dc81b7034c2dd86470ce6019406ac4350af50196004856b03ba0eec01b400b81aa063403280e700160a7475383bb0481002e0328b432272002c346868b01b606240fb82bf05d3093c11642bf83ea105a11dc4f30d3a01b433541f788e607d40fb890312f2215c040821f89aa37820fbc47303ea3794046c08d11e6021441f408d811a020c423418980ca039c5a1913900161a2c30c80db03ee06241dd883283131b9c00781891c6e10c4117821f04760afc6a680211852215c2c78868857f1b7c3e98de084773a4474281c91aa1087e11788ef10822504499891d0b1e020c6f44189801215ac75b887d108224a40c48023085e353c6a5838d1a9107de2198439020a1b9c0b681890a5e35320c4cadb10f905b61448188820b0a24004813b06ce3b4a06dc00b01ce1864345868d051201945a1913901aa0904373801f020a07d40b6803301b606262b08ed281b7036c47988ff107e243c20b89030b1e0e540428e0e81b7036c4b889cf138221340408ccb0dba1e140c48417138906262c78c5882db07d400f800902da) (ReplayFast.packedGroup 6 0x2842188bef017221444238f7d046102e615982470172427c3708a450dfa133408340a38012228c45688a9113612e4218809b0ace00dc41b888503c2092c43e85310a5e0ad4747821d03a9019607b803301aa0364345800b066644e48408189014601fc0c782970466039c15e82bb106618642b482b9025a04bc34580e300124124029913100ca0b5423e8431042a21044a0861500d1039e18580e30012003c032842f00ee05c2051c0f700160624185908101b200cc06a86190d160ccc89c80e300121344443841701ce048422e857906a2094c21d856907aa0e4424080090ad2028a1a9c945108221f4496893f098e0d4a247c22f0ffe21044a0891d1bb224ca22ec00908ba0a6c81a445d81ee002c0c4830b01c605c207bc03301aa186406c80f70ce20b442b383cf057640fc2bf444d8026003c22640f781b200cc345800b0666004c004800f01ee117456083eb0af60e3432786510862052405090da88bb03dc06c83eb0afd1136327865102910d1e45f894d018a220207bc03301aa0364345800b066644e407b8431086a0f54032829701d220cc0ef82530afd017e084805f117d03de01980d50c3203640058549002603dc8408f83190e193c07383470bee44dc2be43478a92004c56b40f78066035430c800b2272038c07b847d04fa0b8e0048591006e078410bc215108224a4490887d00461db207bc03301aa18642a491710066035430c82b904ee038c2a4867314d9035600583330026003c06a864f0ca20b8c0a4907f21b6152401986271e1e0a2406c868b0012085c1a38ac106120284090843101ed0d1e2bf842f01b5085e00583330026003c06a864f0ca20b8c0a4907f21b6152422e80330c4e0a2406c868b00120fec050822d1582093c10b811300720f3c1a34109889a0164084444d9076017446b43bb909a096442743958a2202ec1b286dd09ce304a1a9c1a9152d0d1e719864a8683273c4f4825913690b8e2a480330c4e0a24005833301aa0c2c07182bf02e10b164a08925124e248434e8150857f00241f7820f1a8d085e144800919223cf432b83c907d610ea0a9c0090722214c428815310b10356019868b00160ccc06a818921b6085c0718009001e0a4c03b816a8527038c007842f0483028411dcf990459085e005818901c642620c4c549025e085a084c85300bf2ab402f884481ef094c11d40d581b2035424e80f6820b2114011888081ef002c19980330d160364082800f0142436c08a800b001e0ccc019868b01b2041405090db2102152431382890832038c00480f7003e00e4084812103be0b8c2a7863d04fa12040c4824084b702ec125823d1311090641d88d911ce230c042858f1931062600780a1031229744378a271322096c6ec41898d32112c27b8813102a4164830848f02ba2b443e28a4110d228840c489fc8213002408480388313145c1624105958215f207bc5490066189c144800b0666003c05084d1022603da06cc0330d16002c19991390a92003c219806d0142436c84084d10b8a039c06c862701ee041408940d9801e10cc199868b00da028486d8619110e0362073c54919c103660048439006e045421b838d01c6152409081dd05a219dc2c08301060e17dc23e8215126e251c45d856f124101b6128822c80cb0ccc007835d052a08b405084d08067002c5c285b700160ccc5c2806500660a241ae913901c60024073806d00fe436c11590810b4e10bc2188567071a069423e8039128a09f410a406d80660a240738a5901b20d541ae800b170a161403689690422014c0eb406d80660a240738a5901b2002c5c285850312284403684350ce243e44ff81a50eba18520c4c05d03ad039e0058b8500260a4c1ed82bf081610ec0738aa31f05039e01980d901ce1f8c35b8293057e01fc1a3800b170a090420583db03520a247b380650b0a10641a0835300a617f451081890a2e0c7a1a9c3db19550d1e1aa835d148217f4029805d0422258a1a0c0e3097212fc2408a2a857f0a4c1ed80e70fba404c0058333170a0194019828906ba44e4071800921b608ac84085a70862159c1c681a508fa00e413e82bf042a12e449d42bf8ace09f410a89210c2a324c49b429381ce1f8c06c81a900660a247b3800b170a019420c80e30a92004c0368293141612e42bd864f08ba283428787b309ca120450342938fc61adc3ec87850512161420c842f086a19c42d3902b00fe0afc0d282931275069600481a4857f0d541ae8247016e02e4029802504222552036c7e30d6e1f643c280d900162e14019828906aa161489c841901c615240098205048646fc21784350ce2169c815807f016e02e40298059003e07842be864f08ba0afc036818f02de22ec01288d4857f27e4012893a80db0a740f0806d052724cc62c8928842f04b432f40e781b2002c5c2858501ce172452040e781b2002c5c2803306aa0d742c284b901ce085c149821105361724507429392ce256487c84350aa2255210bc5850486172414484190012283c21784350ce2169c51089fd20560e5403f862912820696163818d806e0782073c0d900660a247b3800b170a0d541ae858501ce0f6c2e4818995aa293a073c3db0352106428784e70f561e048df84e7083217244b3821100a60f9a06cc03305123d9c0058b8506aa0d742c2841910be21a443684b901b2))) (q (q (ReplayFast.packedGroup 6 0x38c0938435087204a42a48009001e14fc1f980a1033213440cf8c6f046204fc1a5866100ea137c10884ad00be0ef41e283c31b5a36846e88d211b6e255c6df43f3865e08b2077c00b01c6003c07790c3065608cc14e83f30252049c29f822d01410fce005852d01de0a7419582970572038c30d90c3024e0fcc25690a500ca107e004840515c50fce20483a087ab07740f082570acd0ee6011884a86a325340f4899a86271a2c14c42e9a26e17da098c23b0b49031e46689511382271c426842b018e13c40118130835321d44408059106d069e0d481a7106d0b8e044827c85630c2c0c44293801e0934050423b8a9215d412a81ab0cb506ce0198ee51111063609d81558a5e2e6a09dc56d0eda26dc490899d1336155c16d8d54822300cc3ff8945126e210445d85dd00b2368a073c56901ce24dc51a897d1462154c3e38ed7043637ea073c4f91c921f1c56c81cb0436247206ac56d001200ec43e89211252185442080230e0901962a4866f0bed002e0058b4280671c0446e889e8043346c68f8d1880170024010843708720e340078433006644e420c800b01c615242e085c50b6e02ac2ba866f0cee01dc03284150c4606340738af302220d34163822d027602840ce8f59022a4204118847d1b66017c06a82150d2e37543198154822300cc01085c1001610cc2db80ab0cde019420a85490c4606340738009086e003c2ba80770cee1714769812102760c9408886610322451402f8dcc80cb002c0198021086616dc05586770cde1714009800f00ca09e41a682b9045a03d4050819e8157152432d83250155019601085c1001210e401b81e10b6e171421b838d086644e400580e30026003c3378065069a0a2411682cd01420864840847d05c501960048021086e003c2ba80770cee19bc2e085b70b8a10cc019800b0a92004c32581210c460cac192832f01ce03d433080a11eba066426591472102017c6ea8dcf0366369201ece8f03aa3b640e78f028043002c0198021051200f42a780650c95042611888e481571524007865b0cb204f4795908d01420d5c1164065976a0aac381403d801600cc01080ab051244e420c8549001e0424217843507de08ec155857d1e1e19bc33b86470c9617fc315856b06560a5c07480b9024200f409f80a1046e0a4c158887310d2019442b42b1856235f46e180a71c1d0ac660c8b9d00b2313a149c29310890aae2a485790cb61964192813d16f908ee21780330016038c00782310476028486c423b801600cc11880ab01c60cbc11d4293827e25b44b1896712ba25544a5851904962eac0428cbe821300cc01082890a920a4c3158bb50c8d017e084805f12b10a4e010828900160024195829701d215fc1498431006e40fc2b58bb50c950a4e0058033004202ac195857f158208141448009001e10ec09f80a1033a420411880750af619bc32583cf19ea023e67c8e171e9e3c746e4808f1b05019628e80648493236442b805b140908c62a4812f025a1982010c03300160084055c5a50b46102c197842f05610086019800b0a92188c010818d01ce3d74118813f065e2b0405584350afd03665118553144102ae00580330a92188c010818d01ce3d74118813f017215a4197822d06ba2b041178009001e10ec01c81110f9e0a4c03982490156185406c8a670b162962055cf291e0a363c6e981c9041602aa124c00f001201cc46c885713ea288c510895d00b215446e942318a92188c0c680e71eba44e421784310462026c11742318ace00241c680e70a92188c1188f291e223c5c1d68a0313fa09062c689748463039c10e8995130226344c4897112ea146415582870fce05ea0c6c32b2135039e0c683131489035652289b70a0e1282010c5490066188c00580130012008406a80f5046200dc1e784310b4602e4073819f069a0d3c0ef423183c2159c21885a30172039c0cf834d069e07720c6c3b91496180c4e440d58656464205cc32f05d101967b58680804300cc4198065086202e401089491082250449d89330a3218042c5868101470fcc40f4021806620cc0328431017215a42a4862301aa297c52088691152180412380210146359c0e58d7281ab00cc4198065086202e42d185690a92188c12485530462028c45980d5031a226a051c021014508c6439885f10ae18040c6c58b1ec902e62d1856914ce296443688ad128a288c010858b03a90196419803300ca02e407bc0d914b215544ff40d98aa6155c4fe40b9806620cc032852f0ad215243118d8f0172035645188b30c0222b205ccd611ade071489c8d7b0a9200cc3118d8f1516106400580a314b2291443689d109360cac14c80b91126086c20f40a39b1e00cc05188730c02217a051cd6f1b1e2a2c20c800b014629044e4832b053a0a640698893213e086c4c040a3a27235ec019841900160ee424d84910656427c6c4807f21020672032c5690a92188c4a48945108224ec43e8615125218040118d8e8067002c071800f066600cc2ff868b01b2035430c80f700ca321c86d8c6d01a6063405183fb0481019e15b806683ab358c7348d70831b1ce4073c009001e028421885670319028e051807f0832003c2b4883303aa0284073894510822504321824b213d0756071823a81cf01fc20c800f014210c45f780b910da21a44288f7d049232c403f8419001e) (ReplayFast.packedGroup 6 0x41c0ad4105821209f4082410981c639b2082c955020a002401b8347129a056c3ff8d3b1a72019431e8c16815b009c011808f001200dc005854900ce0844099834b06aa19dc0ee865b0cbe02b45e6813b0a5e18fa056c00b00ca022430b83c306be20bc32440278046023c0048037034e03bc4468895106e21d4013888100ce222415282ef015a084409983550cee223c0ee88b1061e21f434c844b048e4082056c23704a6093412a887d0dbe30bc4544067860202b41084027912a20dc2158875001200dc0d3805900ce041c43e852f054e009a083c2c1015a0772033c83710ea01641218205112a10ac0048037034e2224095852f10fa019c0ee834d06aa0a240ce908d115a01fc447869b016e1b040a8406786ae093c84688828047023c004803701de019c14481070046223441b887511120a94177810900b204ac297887d02da07740f0824f1152153c442831501c90426004808f00ce041c01b8108804700240478067020e002c01b80ef004604260848ccd0cde05761448009006e192c0ad8575207e15aa0adc009006e25544a681050ed9042600580e3024e0a24047861706660f0c2268649105e16ec81f857c820f002c144827d1e1e09dc2f88ccd06964294062c6170786101c255402381c6049c20c8009006e069c011899d132e232442583b905520164013cbf1033d008e1448115001200dc013802311aa0164428402381c6049c102805f085e10dc17682af0832069c15b84c5018a008c02c82ab17d623644738287051e185c80788ec818b0bb408a883b10d2215c062869d077604f443284eb0a223ffc0ae402785da0abc004803702120adc09580270046210441d81dd018a08dc083412b9a3209ac68b410985da0abc4e088d510a2031412181079836366c143815a80cf04540478009006e03bc083810902f60f540f0825706aa0b042a78211036604ac4ff889513822354428899d00b203140338d9a825703bc0478115020e04240bd8009006e0f5416081e10a9e095c1aa8211036606a4456886d11d204ac4db8243193906a6077808f001200dc08a8107021205ec1ea82a3058207842a7825706aa08440d982b709860ac418f81a911120964447813d114a31ac459844d092e176c458431f804620ec42580c500ce366c1058e3a80cf0a341478066856f223442688cd132e031435f42b18556130c34d81a703aa20dc43a842b033d0aae6ab820b1a350756146828f1f5906ce004803712a225a44aa8347129a22040828d391a7609b4146861e82f7002401b81a7128a2494494887d108222ec34d82b7004610ac0cf817b1231067e179824300b202ec1b18d1a82f715d42bb8947125a13cc17b844b00b645fa084c107011e002401b8549038614bc2b68021021204ac2ab88d510a2016c02c853b0aee2552095c86d11d2016c02c8a110aee25a2084c08f001200dc0e1856d0a5e008408385ad01de35841058109109a23344a8805b0aee270a084c08f001200dc0e1856d0a5e35bc077800b090e1524545828d037618943458eb703aa14f40c785711af61dac6974107811e002401b80ef001605cc24385670172042429780f7004235bc6b081c7041606cc09586e3020e1f74456888d20260a3c0bd412b9ade03bc4e08955151606ec155868b033e25d2083c4c50dc604ac3f1884d21220a3408341b39ade03bc4e78967151606ec155868b1312067e1998ac08257131437187e30d6e42445428107043629da084c009006e159c0f08925125221f442086151282008c5b68d6f0fc60a348488c508173002401b856703c215ec5da857f0cee084483d80d50ffe00cc055c41f06d1023e077800b01c615240098009001e04a40938439086a04ac075808f1ece02e40558109033e04540a4857b0afe32ac32887fb0b4e189409f803505a20d4c0ea8e8f18862d8c61a419f815602e407181270872003c09484350a9206cc8468661033e436a0d9c0e3024e10d421c8129001e0d2c0ce819f99560282084c0b901cf038c0b582b102e102ae0718127086a10e456a80e3024e10d421c857f01c6002c09481270872168c05580b9011e067c09580eb086a00241848211226a01948a3834f04a60a4c01a82d1033a123c26f84810722039c0d940b9801e038c09384350872002403a857b02120024007800b01c6049c21a8077041a10e42bd8075060e014c0478f67033e04ac07581a7083204a407783330ca2193c09082cd06ca067403f80a1017216141f3845d03ae29644548a21063e283a22ec1a710da20dc42b8853063f131c288831e87cf21940eb8a4e86cb04541b28a70847f08fc125884686cb0d9406d84e70a220f9c26b879f0ef5023e095800f01c6049c21a84390012023c03b82890016038c2a48bb5041e191c5e683250322129c827408f8512002c09580eb034e003c0718129024e10d421c8bb50afe32ac3238bcd0c9608142d380a1027e129c1e7808e833f038c093843508722ed413e412b81c6049c21a812b02520d3c0cf829307e710e42bf4033806606ce0d988c88787185c349412b8016038c0938435087204a4007845d096212bc1e283c308fa028449c832f07e6168c619812a86a70d4c499449791622b2443a412b801612bc85284df03c203bc2a48013001e197c0a48ebb05620484086812b059911f62a4819909a231bc83b445d8016)) (q (ReplayFast.packedGroup 6 0x3c09380a3086e2c3c219843900ea027c18385b70b8208bc06380ef069a069406290e302222a0c4a3892d128a24a449981190d32130c5d94111801e027c117803d02220bd40508d27039634a208cc8ef108224744a3892d124e08f404082eb084d03be051800900ca003c0718127086e01d418380c7004610cc04f8b0f0b6e08bc2e084390742014c0058549041e40ec0ef90e302320c9c346865f0956137c07788ef108224744a3892d124208f404082f1084d03be007809f045e03ba08cc00900ca003c58781df21c6083c011809f045e002c2a486590cb608ec1908cd10c4a0464077c03d02220bd40778d350df634a208cc00900ca003c03a83070046060a063c0e3024e17040058549051219243258617011229bc66886588147028c03240c58a921964293865a811f15a4071808f0252031a051c29b0af5019601180e30a92003c05185770af20194093849d013e169c7b1817680cb01940518c0d01c6002408c842f0189019605185790a921fec80280650cbd04660078023013e08bc0518579181a15dc00585490ad6043c144864b0c92022430b85f100ca1962087c08f020f002401c8569001e027408880d5123a25042c78932818b0f741fc40658016028c03280c520920d3c34986210786008c007824d013a094c2bb8bf90342432c0478009007215a4007809d01b60d04046858f123a035607b80a0818b028c2bc85490cb22fe432d406580ca028c2bc8c0d0012031401c80d502660d7408940d58046002c2a48013001e197c32d81411c9e044c086834d094e1a4a062c0a30af215dc0058549058e1fec129865b0422077c1a583c30acd01960518c0d001200dc0518579181a15dc011800b01c615240098065051240fc2b5864b0c9209d4044861b0c2e0e840788659088e12b2032c0650043159c0f080d502aa03dc62a876d004236346b08d6f056626744db8b8f098a0752051c0a30aea0954552813320920d2c1aa83010a92196c32f8023001e004c0a0800b01c613846688089179a031434980d98b6e049a062c00901c6129c093810f0872170401b803307aa055408340b9811a240c42b808112f1028e0718127176a15ec184821120f6094c1ae8237069e008c655800f013a081400580e30832028c5be816f018a036408c812b017220fc42388691096068c18882210d3a04c205cc023011a038c05c83110102230c4b7898912f20bbc156812901ca15544ba40b98046002c07188f5120604a405c8259201223e2098c2ad05ca2d5a095c8fb109e02044b941198af60c24071816f069e2df465580ef0232364416d88cf109e016c4ed4119a0f6094c1ae80e302320bd40e482d10ad612347028bcd025204fa08ccd3305b62ac2077cdef1a4a07246f640d991de210448e892d1282248449388bb01020b9408c84f500b63302062c023001e02740718009007204a41e7864b018a23bc4208933124e22ec04181191be103162d3800f0046027400580c50c9e1a4c3108181068229c407780d902230234110897881b3044406c82491b2d04462c78df10236230a077c5a7001e027407740c58b4e008c007809d027e03ba051cbb50af60c24108907b04a60d740118cab001e027400580e3001201b409880ab025204fc05180c5006a0f3c20a80ef818e039e04681871c3d031e4d380d918963c0a062c0e30252003c04e803d05a23bdc83480c5011a269c5968bda818b051c69840a3827e23bc42089491282028c0ab40ab801e027400480390ad6192c047835b01ee0284110896f12ea211c012870481430bd4697408f8ad6002401c808f01ee3a3c781408f8ad6003c04e88ef1082247430a8e7480db008c009800f0ca2193c0a540238016023c01180eb067a002401c810c804f212c03489b48047008c013806d0606038c819827d0be60622036c2e3004f008c04780ef0016038c013830b00da08c419980ab01ce42940628127001200dc15f80a1059a159c0d240c586660312055c027011e0da4055841e814317142e080a1024102ae337802680db008c47280278046023c00480370016038c2a48189004e049c03685f7051204dc32d833321b60f0c30b81f70c920774417406d8312038c2a4800902d62bac242865f035e0e32013c009006e002c07185490bf640cc575835706aa196c0ee8bcd0319008e0078009004601d407183ef024d008e011802704f9008e04780ef0156008c03680330112002401b80670ace02b4050c1e10599019e144806680db002404780e3024e009c202848480cf45d4325402780ce081408440238012008c047800b01c615240078027024e10cc21b838d20be3344242806d0bee19cc8468661190e436c25390f7014101b6005800f01c6049c2198cd10a9217b432f8659064a43a41e1859d0141009e044802700ce0814077808f018e0aa400480ab006e1524036834d064a0ccc0ee865b0ae6017c62787e080db008c071800f033a049c21980a10b6e01b2082c111124102ae01180e3001e0d3c0ce80ab04a22cec05040ab80460d5c846834f03360d740338205011e04242be857f0156002c2a48033015a2f343238661094e393a056c009006e0f542b687ff01a9019e011808f020a019c056834f04aa067414980b981c6049c217849d01722ed40ae41079a6e1ffc16d8926820b023c0778951001200dc08481051232) (ReplayFast.packedGroup 6 0xf602c800b0046038c2a48013001e0d2c14b8299094e00f417f830b22ee198201ec05906960a64005829701c6049c25380ed00ca41a40628481006600f421a843701590196005854920f60ae4674835904f21884182865a80bf09f402f8009071a368c6d08d991b3a15c4627836d1f522534425899d119226843db82f3040e0dec21385e480b3019402c802501c62cec2bf406580b2038c13a40598046003c20e8058804f1ffc32e80270f8e248202cc0250046003c0528067022a01b4032894b11e625e44b8884703460c5c28f84210486062c38c90830d8202dc02c88c30102028c4b782ed054a1d4462d826d1881020600980f104160202032c06d00ce04540078023014a00940328071011a0b740478af3134e23d44a6884b0a3e08e42108fe90e321b0410580b6811f003c052806500e22ba400980f1011d023600780a500ca01c4009814101420d4405180f10119028e1818af2814325440f489be811f02344158b86811b003c052821f051a3802040cdf700ca2bec6ef407184da01c2032c0651bf901c60388e2280cf008c05c8067001e008c052802501020234047894b11e625e44b8851f062e068c17382db1bde37b461f818b050a081c638408f85b608746f7408d905a25cc4ee8593043a381c7d18df6810337d46fe8e2305b609b412f882d12a625cc7ce81ed1f5101b601180b880cf008c0128067001e0294004813700f602e402f8d9480cf019c011800b01c6049c21a8437027e0c9c1e182e10ce205f40834067801e008c05280b91c2d00f60128580804f03dc30a4025840a008c005848701c6003c05186630aea009401380c7007a084c0bb8fe30cde0fec09484070ad6159c0e1862d010201b42a080671e8901b60338f1e807b038c2d385a5199e04a40a28c3b085e2ed2013c023001e01b4013803d0426088404e8065843a37da01ec0270016028c2ba802501c600f409485670ad60a2481f801f024e10bc20c81c307f6153c0328053090e0234117827f01033ba42a08ed4804f01b400580a30aea0094071803d0252159c2b5866f20d20a24032820f061a40fc00f8127085e1064787862d0386153c3318053040a008c0338081011a342c117807f004e3094132825904ce0eec07289e8811b26244238977047e2bbc35e825a8103003c1098221013a01c610e8e0680db002c0518575004a038c01e81290ace19bc8348289179a0024032800f024e10bc03a820f1e1e153c029806d00fe009c77b826d1eb501b601180e3045e0cd416f8aea80cf09b42f08b26807b008c007809f045e02e40518575007a04fc6fe80250a9e0194029866f1c4609b413e8026807b028c2ba80e3024e00f42bc843a807b003c071800b0146049c3288023013e08bc05c80250aea019402983cf086a019c1a690e50079019e005903f0ad22ed45e6403d879e153c14482d116ca0d0403480a0804b028c2ba806500a6008c00580e30a92004c007802504a607840ef82bb003e0d3414481a5058e0b043378579025203c404f8177017200f431286510c9e049c20c8341014229c411f81d701b6163c1ca88f3024625ca01ec5a7090e00f4349813e807b387c6fe8e051c4637a454a8e24804b028c184857500ca014c00580e30a9200240338081004a0d3433785790c9640040368129007203dc01e8323065208bc1988661219201fc13f8027184a12ac223815304b201a44f4403d801200e401e834d0c96008c007809d01560354328832d044204ac4b8825912dd01b60118009001e027c088822f007201b409f80e7011d0096040806701460c242ba8065040a008c2a480130012003c5608025022200e4036808d00e206840a1907c811b020456080a30aea081403380250046044407181270012019456080a30aea0c2401c806d0046014c00583cb011a04645da8ae282330024007854900264294722845a81430eec425408d801200e41e28419027e00d400f800f013a12b425583b701a617fc0c0808d0dba096c7de8846811b402c841815713aa28a40468cba80db038c004800f00da049c21a8c9e804b008c007809d01c600240948039024e00f4217811901420bd41108847004a25d2050c009071a003c04e80a101ee0a246488131121e21a450789fd14be28c42908b610d2e12f41c98158826315541208a02814302846b78d770ae230f208cc0e30016049c20c803d0252008c007809d0d260f0c2ff80d5082e08841c98989108e25d44c68025056a130c3ba408181460c242ba80650046038c004800f0102031c0bb85a70b4a01b40a280ef885e327a063cf7f013d02062c28067014615d403280530046002c071854900120c341a6868f0b4a168c337857906460ca4094864b0cc2189401c840701ee049c2558419088e054c0af82470102207c3609061017616cc01289fc8103055c34189110c0623e2033c0a30aea01940298023150621044a0824b01020934337857900ce24b42c2842503ae418403f81772056040c1919001058902064a0842d0496008c477891d010202dc36e900b2106031c328864f124e24fc28a81231fd1031e1ad81571291019e05185751282210401188ef00ca014c071800f041a19bc033891d158208bc1a6807f013e192c03481290c29019e4a0884101c60024040806903ae163c49981290072019c30a40a380ca014c01180e30012)))) (q (q (q (ReplayFast.packedGroup 6 0x3ba437686ef1366266449188f71372268c39187eb0516074428a863109ce41143fe85e4823b0db41b78f2f1c8e008c1b7836d1e5e04745958cc71dd204346bc80d319ba075478984a1021104761b6836f1e5e02de1f8812680470dbc72c836d06de3cbc0d4802306da0dbc7978f45023a02dc0cfc19f024d02de1b6836f1e5e0fac06e838b1af20e9c1e48ee901fa3d040e98273016e33740e6c62f19bd04761b7802306da3cbc23a8447024e10641f580dd1af203f40808cdd19b604741e485c1187504761b78f4519aa33641b68f410c5e19145298a1309ce0f843c1877d0fc61e6c28985150a2229a44898a25215a2cec5c2898f14b6161422740dd87d60f2c00d838c819b2bd45ea402386de39641b6836f1e5e008c02dc3f100570fac093402381ba18b4412836d06de3cbc1b58899004622841c5839109da0e9c00d8ee91af2016c44e841b07c21e0c3f180cd1e82074c2ae86cf005503362a785650abe21fc2d988aa80b704a465784510a99008e44c80dd0c5a0dbc66a8cd906da3cbc23a8023113a04a402d838d1f6e049c0ed887680d701ac5e885828047106c1b6837106de121c22f8475088e229c273851107c21dec3be87850f3e1e6c20084d300fe045408e80cd10ee1bac0b580230ead047608a811b023a21ec874889081bb0dbc66a8cd906da3cbc45781d51e8a073422f8475088e229c0eb889903ba016c44e80dd0de61ba45a8405b86da0dbc79781291f6e370402d883883bb226422388a708ea117c06688770dd61bd406e889d02520e347db812703b701ac5e884330b050376273836d06e20dbc243851108360f843bd877d0f0a1e7c3cd840109a618c466e817501b9075e45781d5039a0dbc1b68f2f07120fac1c183dc839b0dbc7a281cd114107561b6836f03523cba0e6c5dd036709f444541af84fe33920d4c4790111069e2ea81a586e6068e005854c833f17541f8847509b23f1a0cecfed0f7207ac548418d96d62e540c6419b9f9a2ec20c6c1cf0ab5062e1358ddc831319040ed82d8830f0efc04741838896149465e4181871e43bc1c6417d9632307c870417b86e23cca0b8c7ef0e4105be23287c116e905b60e083fb042608d20afc3a705a505767bd8c1482b7121c3e74159892211a4032415789be46120aac36d17e5054e005900282a3082c64d414781d6066a0a0c375205d04fe16085288277012410d8b88826f0dc45a341338e3a2ebc7bb413185420432095c51120461842091c0010e6204660fd81f32225043e147810e8223072c7c58bd8821f3ebc6164109851e2f02083ce4d01a101661468058820b132c34a40f780160dd481440ed975a1722073cbfd0fd2393a06fc24d162d036e06f8feb03810356093847f07d616dc2bd40c58c7a45e42b6843907a502e600d83c107ba0b5468740b783a606da056c0450ebd02ae0e68088814b11a4680406f817a01ba051c5cb22e5028605e8a7a811f10341d0408d89f609d2040c5cd22e101c61b78ac517ea18bc2ac906b0c12157421484ef063212f41cd87b90b12147460440678c7a172c2fa8305230101961b886b080bf001c4a7405985223c42013c04b1d950096256862a80470e9c7db402184ee17e2009c66f1ec5003e16d8f788017002c012810880170094071802700420164009800b024e095c17e400b8042009c011800b01c61a3c345800e80b3008412780270046002c071805900261a3c007c00f024d0166013868b0027038c0338126801f46440718013001e017c16380f100b2101c258405f866e077a010c27d004101660948127013e10e411585a6804300840718025024e10d41f9402180be0d740108023002601c4783805880bf017c0328355022601c6004803880cb038c0328121024e009c347806680db10cc2d540658042009c005840701c60a2403281270956107c0098027004a152422d80670c9e16dc2be4067804e00942db82d70b4501962a48aca80bf008401e8013004603c402cc0270016038c2a48407024e12c4417868b219100f614482cc806715cc32c4021804e1614011800b0a920024834856d080e00841a5868f06520c842d285ab0cc210cc1af83b7007a00ec8a890a5042d0086005906901c600241db803b006612141c68127086e0fb401040338012002c1db803b004e101c834856d0506121c1c780331242251443e89370eda03242ee865d1ca2396c5a68e568067002c1db840701c61ffc10a8033214a239481980c506aa0c4a01ec009071e00ec2b680330ffe1974490892911de25245bb893711761d6c3e383b51556068c290815709e22c0a013cb43004e0d741a6822d00b20af415d8065001641a4012802310660b440fa803d00be15fc21c843302aa02e40888d27124201c448e405f8ae610d4217810e807b008c013834d0016016483482bb05a20af4419835521ce019401280e30a92002400780c50cb601cc1708b37090200cc4af87ff0209009e005805921ce41a4012802301c6009c11980ed024e00242e2857f086a19c401b842f03c211cc0874027807a038c2a4805902420c8432d8661065201940059069004a008c004802702e2351c00781a10ae60fbc2b3809d03be104c0874027876e41a40098009001e0504668803300be06842b9838f0ace077c1f4802680bf0edc0718033024e15fc004800f00f610cc21c80b900bd) (ReplayFast.packedGroup 6 0x4340ea80930e6e3e945d882050b0640d447280788127018401580010a8646fc0ff408d80c21b5c5b3406180c20232031c4310289018604980630012018401580e3077a039c1c88475016e09fc1d240e7800e0c72071c02b00c60024030838b08ea0e7c13f80b784420874700409382020182046c06106de0874789406386da018410e8f0880c30db40318f3700c2382410d8f0880c30db41b780611e5d018e031837106de01ae01e8f3e80c7018c0f1806b077a391c0158009194a46ac093406b80c607a4035800900562c6c7ad8f5520a60a8412b8d831dee074c83d826d124501ae0f1904b078207741eb812708ea06b2031c3711e9e01841b88e1304363c62030c00916b900ae1b8836f00d63cfc01581e9011900ae004837100d60dbc79f808d054202341fa837100d635fc7a6800906de3cfc01581d500c6070c03085ad212a02462ad86cf0051018e1b8806b016d0186015800900d60754430808d01c60e0c42d84b5070a0e9c43583711b8a35fc7a68e1319d6339c1b78f3f07b60db400081c30052018c36586cd048a1b547fd87cb00c2157427882f3074a0fec0bf80910126219c28a831b0236134c3d387a30e8e1e5431a846c81c701ac06bc37100120dbc1d18f3e816f04ac421406b801201aa042d0b1029101ae840808d010a0e0c0358009035902160358009011a02140f381b2810b0234004806b06d613ec0f38271205901ae05b836f011a0fb46e0842f0a6e3b1c0158e0b1cb205ac0a788db107a020c042806b2152231205bc009011a0e9405b80d709f62c8206bc5d3085e461422a8383188d02de0468c5f011a02dc098808d016e035c1d182a10342073432280e281af023415083a50056023405b83a3074e0e0c1c2817f08ae06640e686450252047406b8ea71d42353434f8e8a81af061406b862f01cd035e06b8a46830b360407e8e5e82530dc4457887b025205d47688ff90c5e3b3a094cea71d4218bc75240e79b0e03f473240e38056375c6968e151c3637940718e18816f02fc25283a30706039c22b408d86da0dbc79783711e6600240eb80b71d2e0e8c04680bf03b606145bd8456816f0db4004802b1c123c24146836d06e23ccc2a18ab521022ae2015c00903c200ac05f836d016e07841b78f2f03b629fa015c1e1005607d40e881db025107461b680b703c200ac1b78f2f1d2e3c242068f37018207420fac36d06de02dc1d18f2e83d3002462f40b7805610bc05b41e78a02049a0f1c0090745035e06b891283c30dc4015836f1e7e0db40bd83f104fd00ae1b8836f0056077479f402b83ae00ac0ee81e107ea0dbc23c8f451d3237041b781e3051a3c4a0f1c36f171e3ba20f0c02b06de077474c800903ae0784138828108b23d1477485d3071e3d1c00e8291171e37020d6c1ad03cd07860eb8435016d077600483a48057075c00480bf0056076e27d850108ad075e004836d06de0e9479741d19ee63afa0e6c4790b9e11520d9c27108ad05e621a83d08257073c78c411d9d4a361407e8e62821b0db40bd801d00360752080c371043a3c62035c36f1d8e39646e0816b029e22da02ec00b2051016e0e58ca6801300241b6817b007b002c2f54023803200d2004c05b004619a4004803d07160efc1de806b094a128c093805d0b9e19ec8b5405d89c604341b683710c8a01747318e651cbe18bc5128a13146e22bc20d84c107c21dfc237405d871619140868391003a0e9c02e8101023a074c7ab8ea104e603f40d941019aba361c6c28d8104e618bc13e89b880bb01746ae8d871b0a04046c0405d80ba047677c8ef51cfe3bec071c62f01fa22ba02ec0e300ba3a947508101839a1c7202ec0fd216a22643648721107206d438e805d1b95038e1b78cdd1ebe2cbc85a406b80460dc43348d7f007a0e2c1df8f4d1de6074c1c8801d1b8a39741d3806b00460dc42548e9f216a2c2c8a5406b9ea60dc47798ca71e3100f6011806b071a0ef4723827b01c6014c011806b071a0ef41af83bf00120dac1b884871ea20474080841520d219140bc864b0f4a184c01e854c82030dc41df8f4d0cd235fc6758ce700a60e9c22f836d14a6289450984e70a22106c308877d0f363bcc0e9855d0f9613240808e5c823b008c035838d077e0dc47a686691afe33ac67383bd06be00241b686330c5e3d4c2548e9f024e138c72e810d01fa227444c88a7083604aa071c02300d60e341de83bf074e19a422f836b06e2049c07184751b8a3bcc6bf8e5d1e9a3d440e982730e3a1c8439286c90dde00a485a8fb303aa3a7c0548ec880d70024011838707410026011839d071a3edc1c5811d086601ac20c853706da076c42a883d09ea0f843c18815001207440eb848083b7008c1ce838d1f6e0e2c08e84090cd207540ebc449091507561b88dc51afe029c70941d18bae0dac0f185e910e10476011839d0716117c7db838d07f619a41b8835f04f6049c23a85051b8a3bcc6bf8e5d1ea209cc63f8007000a00041b887210e4a1b6437790ed1f663a7c7648143209a05cc70980a70121008e1b8836f1e7e0db41b78f2f0046047420c83eb01ba35e480481d107160e4408684310792429c002801d1dd203ac7a0809f1b82074c70580a7108507461b78d7901f6335466c836d1e5e117c2238479021a302c0898f451cb22da406980eb05460b1c66e8b5104de)) (q (ReplayFast.packedGroup 6 0x4ec1068243021a082418b87d7038e1b648a480e516cd0bbe0438e7a85db0a34249873480830114105804104361cbc39f81c103fa096411c42eb8092086c5dc81fe81173b7c0458e7c817702ec24f87990dc108fe2b8823e85cf2a042ae42e587f6084c2a042e384d609ee147827a815b087405642df8ab625ac01441bb85b606ea16ec1c916920ebc66b426185b6452c10581bb84c206ec0fe4181851e0602056c57101590b5e13681cc812708742b880928477082c11d42d5842e092a168cc1d043d0b36023810c858b072c09d42bf851e2e3a15cc1c9054e0d820d6c571041606b40dc414f8782053a15bc9d701110ad61d78b491f0a1d9a159c20b01c50ac600d8016851716d42be41d383a60a2a157c019002d0ab61fd83a701610aae5bc81e0837b3dc47bd868b037e06f414182130b0e33fc2d542a9831a3042153c18d0e5d0a960018764850307440f0419d843a0a02000c0010339062e000818a8547000436d42a18002326a088c001022104ee000813a852700047c6428b80022f92144c001169505460008150801f0004007400b801638aa143c00b12610a160058dbc850300047e840ad800202b213fc00b18cd09ee0008be084f300047bc409980160262139c00111a509c60008f2280830004020426780021aca132c00b1171096e0008f9084af00048a642558002298a125c00115ed09260009142848f00047e5424580021ef2121c00121bd0906000918c847f00045de423b80023ad211cc0011f1108de0008ddc846b00044714233800244ea118c00b1ee908860058470843f0004894421980162ca210bc0011f4d08560008be28423002c5c040a9801602a2106c0010d55081e00086a683ff00047cb41f780023f6a0fac0010e6107a60008fa883cf00043dc41e3800215120f0c0010f75000e000800283bb002c5bf41db80021c7a0ebc00b0dc9005e005801683ab02243838cd1014507463a98596839b000457f41b384d23f4c55d41ad9f9a3f0203ec2690a7201f20c6c0010d6906160008fa2830307040df82130386461c16c867f0c5a182a0b7c3a7215d05ae00e83f517d904c6232826d14fa2a7a079c0011775015e0008eb91d66015c76581cb1c6a09ac5f28bd90e4a046435a40e789260a345d040578262039c0798057079a10f40a7c01b030104c60798057029e0f341f1801b1c6104ae1368bc8823b002c1b9847081e700047598e3504d6354c75c81c917ca3e340fc86a0811b0efc1694071836e1c843918fa51ef61ec43f787b700e1015e75c808d02de039c75f843d1d66061476381311d9e38d4241811d090e04ac000800b01ce38d476784651d66021c141827d051a328473980f501f62d4459c86ed0e463f6c02b80f2823b039c232827311a23b2c08e84608263039c2e58e3504d6119c098816b05063b2c31e8627090e2f9c22083a70f1232a42b641859d7e039c0438e3504d6119c8d891af22ae39cc14186f116de433208ec3a7023905be759816f1d7e3b4475c828f01ce3b1c24881851c6904c60008130830b09ac2338ba082df3afc7598ed11d720a3c07391af1c6904760738273026605bc0e191a0820318b408e408d81ce06146a98ebf1d723acc0e4808d1d9e11941368ab71792344c763815f1ce502360008ebf1d663ae46a981c9030a0634765808d200e066c3978c950d6902366a98ebf031a3b2c07385ff191e0a3414382851ce606b476380cb076607243f8833f02023f245c18761091208e43d8808d0ab906b625490dc831b354c0e4818d15a6098c8c0845f035a3b1c0df8a8f157906b62e5817a833700043bc418d8c7a172c0738283051a189c739848709523b1c1d7811b1f92098c22f9180830b3b4475c8d531d6600040e4828f211e1cbc7b886b5192a1eea0bdc00b1a0d03ce01f801681cf3b2407380bf01e505ae4688eb881cf002c764814f0ba605ec76480e7029e05ac2e9837915ad05fe00087b482f730c475f416b80160ddc238414f9da23acc75c828f000238d4135813184ba2f843a28f71038209743a18fa503d606e202bc0191c6a36bc1358057037104a60008b8680cf019c13b918081cf3ae40738ecf02523acc095c00104da38d46798ba703e62f82094cec9051e0a3476884a71ce504767bd8f710732446c0df411b978a2d3c61340e78016039c764410d800246ea080c33f151e2daa079ceb900021ed473940e78b9e3502071c0010e15035e00585eb0ba219bc31e917b01561bdc2b685c306b20be416086250d1a0482058cabb07b218b4407400988c2121c00440af87f60632053c28f051a3a9a049c0011fd902465a08036811b1a6c1368267233101e610c80f280c315c4015cf8f000300f400040098c464104315400186e20db40bd836f1e7e00ac03c80090542317c6bf8f4d1de60004102820b1b8a01345ac400180c200042a1819b03fd01e61b8836d02f60dbc79f8079016235fc709802b0012317c7a6812b125e24f4421810d015e029c1c683e5077a1dec3c187850fc6023420983a4811b018448f836f0b0a17244a190b70b3a24d45b983fe80f30dc41b6817b06de3cfc030802b0002150c0e1800901ae0a8462f83a71afe3d3403c85ad0122156c08681d50f921cec0ff82051a8d01e61b8802b06de3cfc1b6817b0012317c7a682a11afe035c1d381c31c263bcc1d283fb011a) (ReplayFast.packedGroup 6 0x12441d3878b0e261fbc1fd80b0805b011c02b802d017a010417e8041008e015c01680c11c2601040238057005a0304003892b129e04047054041808200b4024808c808301040238057005a0054003806b129e01240c6872f159e096c0e2406b80d602ea020c049008e015c016807d017a0634397821b008209543ef8daa811b005409d407d808e015c046825b00f902360238057005a030404680411b89023605e808704aa01046d3407185d60912027cf2f1b76013c6ba402d808e015c0168157011a05640958c49189a384c70a84df2102072c733848705fa2b6470c8071094e386a095ce15039604ac0cdc28f023e066c64a820c82b302340ab802d020200f4709410186e6067c1478159192a124414781e102020aaa046c08d005a055c095c2eb1c3502360ab82f1005a055c1b982b905ba342470d8d2d011a04746f2812b1c310b760a98e108573055c01682b91a120a3c69681c917d2375a15cce0b02af00b4023805704b6055a153c28f15262b3a12dc0490436096c1b98041166627c43978acf05d607067538dcd0432361a0abc02d008e015c03e821b009201040c6872f159e1f7c17582111ba5046e1538ace80fb01240c6872f159e06343a4837305720712016c04700ae01f4704802d1c160b7470983772102121c0ab8d951bae09ac08d8d2d0432070216ecc4d1892375c158c26b08ce055415791c317fd055e0c58dd6805b055c709802d038305fc6f241579c12375c135915c81cb0abc392407d808e015c03e80e50177086c024818d0e5e2b3c3ef8f3b1e6a17440bd81a31e5e02ec6038f3703860c2413440e5843601240e0806b01ca096c4f88c0703963d347508d8106ee0862072c06b0382086c024818d0e5e2b3c3ef82f51eb2055c7a640bb872616141fe822f082e25ea035c1c10092014c001818d040e1dbc39786c7159e0ac403580e505ba02ec1fd803d06173d4c8958f4e85630dd412cc03d03fb054c7a941c1809206343a4873f0e5e1c9410d82b116aa07047b481b104b207f2183ce651cc216d42e8868b0bc6041c73142af8ec61e3c1c0837f08820c1c22141a19a7a0abc72c407d834209ac0248041042e09ec0c68dbb0eca37343928ba5037206dc2e88dc7040a070c03e817b1b9203946e043078a1e139c25b84230f410ac6024880c834301046cf41078cde1c1c8bd81a10af502561b982b080271734009404f809e0aba023c095020e011a180c0151cbe054c0e58e652382043c7314047802a011c70a81cb02a6386c8e0810f1c31011e00a80470277054c1714107807a0254083813b1256384c00a8dd704d604340cfc1531c3504364f9906c820f0254003819f020e38244a78e0a820f067c00a8007008e041c0e4818d0e5e04344a7908f038b054c7a3410d802a054c8478f3a820f067c0238007031a000c10387490f221ba4086894f1e7e35e4663845f020e3962086c047031a1fd43a4872f1e6635d47978cc913ce121c3c6810d099e3a5c0e284a91e75067e04380c31e7d037606e819e85ff422c60a42fd9bae379467d8e1480db1a2c0368cce85f73a8c5c88f5485c708347b882e30396423c0888e6485c7397c1718f58812b00f404a42cd85b60612162c63d01462c54312422384463f8468483f51a39088e6e08cfd1af1035e6e38f411e6a267c6c04095858a384c06b82c5235a0b347a681cb05f63d4c1068095037a088a17dc2cd1e9a46b40e5820d1ee2423a166d1ad04ce3d4c2e8820d060e3d3c18485b5226606f2162c0d7058a0b3470a804b0222375a166c2671c36012c2e881a51c1204543268c1d0f221fb43a485e31c3202ac33782fc82b31244032845f011238640ac8dd6858b035c18582c505f5090e08e82430b0e0a0c12e826b1cbd090e79a84870f9a1102111cf550222398204ac047041a1b641fe82230d5e090c16687c3012a0c0475042c586721d2439f8047041a039416282ff03790b161628f5485f70ce43a482f3022a02ac04482cf05f50c2e09d80d686130e9c1cb844507f6121c890855f0a650c1e19c87d5008e08341fe8223059a1f0c2318283090e16b42cc862a83031fd4397818086030a0c69142fb97321e4422f8fbb06721d2417d825e85ff06ec16d82fe82770ce43a4873f0e5e011c08a821b01ca04ec63481c305060c0417983030b6a09a42c391210a7e42fa181c2351eb50c0605582cf03fa0bfe0d8825e85fb0b3c5e386f685f319bc7ad40d781ae3cfc1ba814f80ba08d47a840d781ae382c1ba804b00ba054c0a78e191c36382423291a715190abe1ba82ae81af035c17a8047183a1cbc10d87df046a03dc7ab42f5858a3d0206bc0d706ea054c02e8047183a1d24179d015048308d47af40d7808e307406b83730481035e02382071f2a30743a48f2f01960e9c08a9015046a3d1c06b8f4481972e341bf80cb1e89082668e81c902a608220a7c1dd1c3209b40e6814f1a590bc670a805b1bad0bae2e881a485730dcc684805d02a630dc2da824505723d745468f5a848b36145468d8684831d2408a81531e8e2a347d58f45059e02aa104d08f1b9907161478fb9211e3eac836860f038a334a0ffc18b1cb9071e8888d9e820f09ac083410d851a090205dc0490436096c09d82eb031a07fc1cb87c3038a1cbc7fd83ab0752146c56780bb16cd03961fe8571043a012412282eb042e))) (q (q (ReplayFast.packedGroup 6 0x121c027404789be011c852400b8016005c038817f03960054180826b194e2f643918f9d04be0b6c0a980fe80e3002c0438007002e3cd4038828d1cbe09ac12b825d008a1d246e386ef07ea0e4422f80e721da035a038d18b1cbe012c16d826b0551002e038800b039600040c68c0708a600aa005c0710016005c04780d11b01023e1b98017005a007c04a8133007e01440c680570e4a1cfc3a480ba80e3002c01681d70016023c04983730002033c64280c50e4635e407b8f9d00e1024e1b9802d012a08c401f81110262367a047c00b002e00b47a081d71b8e0114047407da0a22b82005c17f027600b408981cb0002002c6dd80cb00fa066c049820d1e7606f479b40cb803235d472a826b0399002e00081cb00162034603818d08a500060e5800103e607e4351400b8396005c016800b019603ec54e809305c638b48af8e6081f7353469e826b08ce329c689815f01f5033e0c6872f0411032e6bc83b3040e3e54065400b805a033c0058da91b3e072c1358467194e344c0af8dcc819f007c0e58dc1009a033c1358467029d044e09d8017005a3cd46e38cf119da3a840a68f4101a204cc089804b0562397a089c0171e8203446c0802d031a08340fb8d030e4a1d2410f8f7b1f8a3da47aa811304da3d641218f56829b0dd40998e5f039209ac2338ca71a26057c7ac413b8262005c0c58e5e8267371c1188d808263011411d412b80321b0a089c49120ae0e6c1d383fb223e42bc08590fb03bd043e025805680fb01f4797408f818a0acc6c08f550782023a086c45f08d2022479c410994fa1c9207dcf471b0e002c6e640ad802a054c7354017802e005407d825901f6005c1338057018202f405640fb81f6005c00a80870212043402f810f0226054c7af80ff223a3992087c01505b6012c0a982731ebd04360a98f3a821303ec00b810900be043c08989f3021a2a340b0411382fe459a087c05f051e001c08789f32029043e7a2804b171e0b5c1114109851e17fc0438f3904da043c0848129038635d42b891931e6e318c16c40fba382005a078c1d7008d005e01e801681c7038c13d404f80a2063c04e82e5013d011e13f85050509005e016804700a2013c04a801701a234f40c581d71a39005e023802d002e072406280f102fe024c74c81871d4503c60eb80e51b81005e02880951a7a005c135801d046e3472072c211077e0dcc028818f035e1374677827f0a0a0e2a068c0fb02ad03160228150809f013c0628f3301a235fc72e826b056a042435083fb043a0c2a068cd7f1cba3cfc1358375021207f2062c04f01a2011c0168d751caa07240728be905060a341478e971e76063c3e780f1090e04cc0898f39058e0312072c26b0392329c40d8bc91e760a0c74b84a90f9d0346027804701a2045407280fb0256203207dc1c9000207e40f98abe81cb34f46028c01056103460278047022a03441ba805d02a62d1483787270e9609140e48c2702620582068cd791cb2336466a81c908ce03945ec40179abe005a056c17f1d3d013e0168047009e03440568f331cba371413580e31cba09ac00c8f33052603ec13d813b038611ac7a983fb006a3d448ca8c0f20f102b6023802d009e03440568dbb1caa0264135805102fe3a5c0c78b5f013a0fec109813b023207840e884630b3e3cda09dc29302760e5a056c047005a013c056826b0287038c6818123831a08e40f88c1081f708e47589072815b03440288d9f015a02640bf8e2d031e2d7c04e83fb0426025c73280e304c609b48ca8e6281c7055409140d183fe03440c58e5481a301140c580ad901a15c4326818d1cc21e443f6874903020c1a027c01f00a202b4067826b009e3cfc0058dc4819f06846cf404f803e013c028811501c60344067816e81a3119c068800b19b23a6466a828d055e2f7a068cdc1236236a2067c46700a2063c0ce81b910521c941d386ef0f1e0344067814d01f6050c88f84cb038d067608a81ef03d606740058cd919aa097c1578748833b034c00f8dc106ea0f1c1698fb1038105be2338239000641cc10283db16b6455c6e040ad846e02b41358e5922da39820a7c1b71a261c941d386ef16de447a071c01f034239646cf916d008a06b47304047807a038c1b98047029e015a0acc08915be117c1ef40e3807a038a0abc12b005504ee0e1816e81c7015c0238f33009608d40c68f510e7e3dbc7a785b5011219bc22f83df0af502ae5ae8cdd1d3e457c7a94047808e0dcc02b81dd02a6099c120404780ae011c02582db069208cc13382d1046a307410687910fda1cfc3a4825f04c609ac05580e305e606f40d881ba81c70c1c0718f3a82570a840f689f081c71a2c0ea40bb80960982055c30305f21bdc8dc404780ae00b416d8249008e091c05580bb06ea017411a8ea522be099c7af40bb809635e415085b5046a08143818f448157012c05d837500ba0c0a023c05704920b6c025802d008e3cbc8b680e2808f015c12482db009610f401680e322da16d40558dc1008e3d142328fa11c521d243318763217615ea023c43d008d02ae02b82db00a6082c0558f45020309b45c540ab81562aa438140e3833a02ec1e3800b1b920dd410580e31d4601741698f5b057e3d7205dc19d1e850236113812080fb09946dd406b9caa075c6cf4047811219bc2da847f07ee15ea020c3431f76) (ReplayFast.packedGroup 6 0x3448aa8e4a81a33c8478c87890f5e034472541559e3e0d140a7c0171e25044678f8f211e32005c0a78f131e12119408881b2809b01340c78c0f02a3031c20580970e21053e1e681b2829b002c030411f823e083206ac08908f619bc06a413b80163bd209cc00b1dd104de1ae824f0255044e0618e8a812702b412e405b81123c7a018c0311df10116026805b031e031a000c099008a00046e340279ef6044c0138bc48087010c0498f86800b09bc0024133809a01ca028c1f503ce078435d87ad00a104461d3834280ab0134114809d03262c5a028cf7b00a10036060800c800f0b6c088400585520b3c0038005040e1ba409b846900a904160c6874904de2fdc154827b1d823b0c1678ec5020a04da08ec03d16ba046c257408d8452023208dc40d181d00a60e7802882273dec7b8816d1691044602582a8821b14fc1e84109875a1a2c08482830b0e1894243862d21563052084c1bf053e1ca424387ad05cd03f6022864c81c701b420840c9851a3a1a061c1e103d23f147bd817c815f0d5405740a1817a030a04bc0190141023e0c88120801337e476a80091dd2012408d8efb06ea054a004c03d1de63b5400485cd011e3bec1478acf20ba1cbc39682cf0f1e1fcc04b408f8012086c2e6800f0d16032477a863d058a18941fd808e8193002408e8ee1007a0322004c03d1de63b54071821b00923be4770846500123bec7dd872b159d0026007868b001216d41ec83fb01f90026007868b0ba23be477a83ad0011038e0718107807a3bca071ced5001e3be41758efb09222b3c15386bb01c63bd207ec4630419038e3b787f701c5032677980c9075a044c1bf40fb84d60552078c2a5157903962da810681c7124484b82ad20ad03861528b8c810b12b4313405589960212014c3b30d9a1d8c014805506f9036e00e8a9a81a309bc55940c586ee173c0d140c386ee429426f818f007e03c457640af89ba06ac06840a78cee1432052c45f01122d1408640978922201a040c00f1dd500b677b8585007a018400b802d05aa37e2016c571005a015c77982db010100b603080971aba018417580a71dea3b54071802d1ee20292053c05f18be03942438e411daa029c73f80fd043a036a04bcef31c8204e4770400d80360032040cf6d1da901860078ee8808f08140ac400f807a003a01fc377008d003e77b8ef3001e018401f80491cfe124c76a8df9043a0a3407082ed02e643fa007c081021e003c8968ee0810302042b8912d007e01246fc818f013e02741fd821305463bd41408ed48103003c770403188ca2c1a013c28302b5003e77b8027087a3b540078e7f051a3dcc01880570e821cb426f8f9d1c82399c5ea8ef8801f0e4c0138ed5001e37e40628df907fa0202007c21d0ae202fc0eb800e8103012484387c2801f003c02b84df015d009e7798ed5004e39fc1468493006205ac3978db1008a0632013c21d06e6020404b8026814b075c1388db0810308742b883fb07fa37e404082db181e015a040c373014a02a404040af86e60a1459f8c0e814b007413c8099808a36c2040c10f04f101461d880af0fa1005e05c811100ae029407d81091dc204cc6fc80171df600bc0bf8e7e802f0424770811100ae029407d803d01860dd404c8db1026637e47208467008a17fc14780171cfe0144243844117422e8c3c582631df21fbc306862d010104ce1ba82170f221d9402e8b111df1042600580a481f700f407d40a58262044402b803d06ea3c2476a80c3013236d41058e4b014a119c08481b8821b043472a4131807a3c62088c0b90266032c0a6813b0262044209dc13b02f5053600581339e1204cc76a413f9796097a098ca090e9204c209dc5cd1df104ce088813306ea068c2e68f1e826728243a4880882632fdc720411388ce3902088c03d01ff3c6407dc00b1de5028602684fb09fe01d2028c18f00a202843e7810b05320ca404e40e78416076a071cefb1dea338c6ae40df86ba08b206bca79005503460b38148819f15c477b40cb80163b82052c0ad1da9025604a826b0149032610b8764818b08fc02b40bb831a1d2412f80ad84d6392a055ce7f00163a2a052c26f1db5025671d826d1ca1024e3688206811f1a2c6b4407186ae037a037c2ef1cdd01ae127813e801f012c00740658b6a30da02dc0c109b611da017c375015212a416980a1005e01ba027c1cf07660b7c5b5402d80163bcc72080150016054c8e08efb014a3be2013c1531df5005e24a828d04ae085406480648017002c00b804f1e9a0ddc0168e5f04d6009c26f9081214a030402d8ea1094e03c47ac80e31e69016e1468be90392062c099402784d6013c00b8057004e06345db404f8156025404985d500b6023c0e5802d009e072c02582331586301c098876f03da01c403540ab80b605fc716409582fe023c02d80931c5a00b42ea8e590b36129468a84df16ba399402b86fb1cc1024e049805b82fe00b400b800b0396016c5ec8721015a02ac04a8f711ef62fa408887df0506012c10980571a86337484040ab9ee23a9c17d81bd01563a6204ace9f1ea602547a740ad8e4e092a04ac1bd22be3cfa047c17f0016023c6ed82670159023e0bf81cb04d62f643918f9d011e03045728056811f002c74f80bd00ae4054047409380163972047c01503f901c60e583ad05fe2e0a027c0572102)) (q (ReplayFast.packedGroup 6 0x104401c8037012214dc163824f022e03e423f812103be43cc18680671c921d3442e8a33147a1484076404b8096004c00a801102a1012e009859f0022006402583f700ea23942bd404b802600640088375018e33dc208853701dd004e1ba80b10022004c57e840e80270dd4058841706e60ddc05b804b00fe009400c8053049a083c2078007002610cc21884830072217451981df0a9e01a205bc375082e2cfc0088019081e10bc21890b317ba0242058c02506ea02dc0588e00816f004400c8f9b013e0cbc1168071181e04da058c22f016225ec05b8f1c81633c4c1fe8f1c812b02544d5406f86ee0dcc1ba806e80b70ddc1b9854706ea17e402d408182160ddc00a8375095603d2036c547052a2dc4565404d8a46242a025c34d01bd0096025800b0162009400a8375009a0182025c00b06ea0184000804b01020a0c02b80b10032043c16d8201040608141098b5b026601b46dc40818016012c058802506ea004400c8081029a02fc08580eb013a031c1148071012e048433c8ae0817f008c88f83730a8e0dd4345853f224a1892040c58700c1012e058802506ee0dd4051810b009612ac00580ff1dd2020477d40bd86ee00541ba80bb895603e2051c015004643cc07a80b90097012c14c40218a8e028c010407b86ee0dcc2a380110906467423f85010a060ba403d40b9802a042c15d80f48163002400081f506e603cc70480fb1bad028e2a385f9060a17d202ac37306ea004400c824d007205e403b40258032009402a8b710a8e028c0a0862681470264012408586ee151c1ba808b01320212045c2c90596008a02ac17f00aa0ddc14e808b00163a02045c00106ee0dd425980811cfa0a3c4e5812904d6206202acea706ee0a741ba84b3051a01544e5408189220a3c4e5405586ee3a9c7a983750a5500960008025000a002c02a80570102256c109810f05b6080c39980c88103015402b800b000a0ddc1b983750146003c045808081470ddc2a3801104521a3c04e903d0cc2025c2704055800a002c1ba801100aa064c04e822900c10156002800b041e0dd400c8b5b026614240b1812b00c201540908f7f21f500961bb854706ea004405180b1001600247cd809d03260a5c012868b081e083c57e40b181460014054c3770a8e0dd4008895b013a012c64380248147028c1178019015208ac12786c281530ddc2a3837506521a4401240a386ee151c1ba800b0146003c3458229052e0092051c3751dd10286345802481330af415d8022810f0b0c160802280970044194832b0139011e232800114c101160008d02808700040f040278002078a002c00b0011000e015800180860014000805705b602ec76a4001822a00140008ed500061d9401380f70112011402e845f1e322af40d48f08804f00140138f1f03e209ca022c00503ba01140238f088087001476a804b03f607cc098804501610016005817f000a39fa003c45f01123922002c007000a015c02580a10132010c02e803d01ee03fc04381251e3d021e00581251df1010e00083af010e028c22f80890085026604c8e4a814700041d78087088a117c24387e8810f03c400040438d52119c8d24007814602fc2c28043000a015c0038e552382012c79c81051e11001e05f800500ae034c0438f81000e470421f40a18086032c784405d82723c4a021c0430142392a021c0a100ba0fd41ed800500ae3b546da820b008502660058e4080bb0dcc0a9805d0112001402b8391003a043c05480991da902a60058e4b040e3e946da8c7f1e3d028e8db800b019d0176002805706e60174050845f1daa3c7c71482db0cc60cec08040a186e6068c00280570016174404cc2671df501168db8cb71966000404481dd08be3c24157872517623c6c02280f71e2501160ee8f090112117c00083af1f922a1c2438b251e41009e78f80b104da07ec11c4005800a3b540518e4a800b002c00485711dee00fc77980bd1c82009c1b981d701aa02a404c80051df1009e0058009000215c477b803f1de6046c7748ee1014a0ebc01390d4807f00fc02280a08163040478f407d8baa01f4571845a80fb17541b4845a80df120c02dc4b31c92148c516400180b6002c0008d5d007a3bcc037845f01123be46638bc280df002c2b88ef7007a3bcc00b8ee9001216d40208efb02a64484667801107f6084c04d80c708c619d43c5807c8003016c00580011dd2005c6ae400180b6002c09d8d5d00023b841b981531df60a3c64a811f01ba3bca000c00b001e00241bc80b11df605fc13380ab00de015c026803f00023bca058c00b06f204ec2e8800f050e3bcc08481c30726000408690ae800304ec1d6800b1b62000407e80e10eca0adc77c40a384d60464091405ba36e35b401e805b0161024e34580e480b735b478c85d1034a3c2402d8093014617440d28f0900b6024c22080170f16057478940a39e3217440d28f0900b61a2c6b68f1b002e0f643568f1280b7117c232805a8127121c2c382830d1614cc31680931e36028c78f8ed504da2e4c0f8813e812717442c380170506069476a8f091e260eb41bf87650e96024a058cf191e4202c4248814e81633c8478c80b903ba03dc044866f1e123c4c22f8343074e0eb478d85b5051609a45da82050386140413a8ed5016205c40da40b99e423c6478f81111e36055478480b91e26) (q (ReplayFast.packedGroup 6 0x16d4667912104260fec2318042800b002c7748005001a002c00780111df50036005801300c2002c000800d01ee005c0238d648027004c2ff800b1dd2047400240138016001c00c800f014a0102008c0070b6a17443458ccf0312029c04640018002003600c80ca8003002c003800d1dd201841d780010112024c22f80411df5003600580f7008e3be2003c00900163bd4003803d001203fc008800b002e00640098d59001a05fc7ce8fc51a8a00bc6b38fab059e1dc426591111a71004e00c800900163b8400480450086009c01486c91ee21ec40274011800a0022003c009000e002c0028ee9001e00fc84080c109be0064062807d15c212c2003c05d0012006407f80cb0016003c09d80150026004407e80ab1b62001c6ae401980120064175800b000a3ba4720802d1df62d740ee8065051e121c77c80cd1de9006617581a70012002c0ee80ff1c823be477d846904de2c12000c001006100560008050802700044f2400d800207a2004c00d1e12392c76a80091e3e00040c281e700563e940f79044801b004c76a40098012006478c800d1daa036c22f8fb7074e0dcc056801500363c4c1a182211e41006e76a8fb7003a35b41df82651e3638040248288802b0004725800d1daa35b400a805f03a63c6a00cc47901b50056789800103ea007400a8f19018608cc8da400d829e003476a40159fb20fd4004400d8032003400a40199c9600041358f190032039c6da40198002000c00d83730432044a00ac01908f2036c00a40198002015c1668f1e802b36d40568236800f001c10c4013815a050a008c00103e9000e08780028013000406b40078a8e004c003801500fe00242d585a304a208ac19186611ec613f406c40098022004c00380090b4e0064823808f007216d40ef40118026001c00485a706e60dd421c85b507a1002600980090d22005403f8011003208ac127824d007201cc03b84351b7100560048013004a380434580150026001c7cd82270022027c00c85a3003e02640748023006a077a00fc013000e168c00a8c0f1f3608a4008809f0012151c00c862b0c4a051c04583671da6008a00ac013000e3e6c114800906ee151c1ba8085052e0282004c00700261614012837706e60dd4029801f001201fc7cd80151d1612cc14e8523143a272c4318421016a1b743c28021149a16745218c9900660a4478b40338002465c4f280588043147420140158012004c0038f9b0452089c051810b024231946078025003200843238015024e05a48a98b7d026500561148227024219cc632837706e6151c29b843509c211fc85786d300d617ea004c377002a0dd40048033006e0ccc19680ba806f012c01b804d000e004c00c822b0b4e04d401d404b806600dc02681df0576020201dc009006600dc026801906ee0dcc1ba84ab00960f4405c810b0075013600380130b72093c02a4037800e004c0088019006e07642de80390b4e0f3c038824d00e6059409340378012001c00980370b4e0cc4115404b86ee0dd4255801500220a6409080f921b602bc09340378b6a004a01ac0370ac600d2019c009004a0ddc700800706ea12cc29184d1143a242c04188628013009400380130b56168c67b8251020608ac1a6837700120dd413b80330966148c05689ae80670cbc05e4007800e016c026800700c600cc0258013004a004400c840b013a065409380970042191c5cb8b7d218e0b82010c37706e601ec0108e4904fa0252031c04d000e012c00985470022018c205809d032a1a2c2d28067028e14b40938023223e18942b090f480cf004404e83730a8e0dd400c85a50c56188c074836707a2447a031c00700b70dd40088019082214dc2178ac6809b00cc003804b00260134054805b0282161a02dc375052e0cb4031404d800e015c02580130b0a00941bb837500a6007c259829d0a46260c026807f00cd01361ba83770a4612cc7458e0102ea06644854033800e015c0258013004a0ddc1ba834d00663a2c4ad8e01032e05d402d84b30099016e1ba80e28067001c0098019021601b400a80a321e601e2003c0070096004c2c2802506ee151c1ba801100a6007c019807f013a2f740c9805b052e0284033c37706ea12cc2918863139608f40598315044a1b7202dc37706e6151c043808b010a016c8b7806e8067012c00980330d1e0dd4031c0b10b4900ce1ba804b00260ddc1b98011003200cc033806900ea05948ce808f0862018c8c390ea811f00e4163803680d310bc1fb8577028a1692033c3750022019a019c019041e0a6c6a34007802a0dd400880190066001c0a5814902c601a420890f1085e00e401b809100ee0b1c129808e80d300540198011000e05240b28f7f0025016e043808b010a016a003c1150096004400c8053000e027409788c700e601d42bc81831325001e025802506ee0dcc1ba801100321b1403a919d000e25fa019c04b0032004c0198011013a026c0b2806900ee02dc2d2832700c600e401b82c703c902de1ba80b188661042034c375002201a2019c11506ea0044029813d025a212403a8987118e10bc275841100fe00cc2d2898b0ca2330417b89928067151c85c803281370dd4008807500d30274362404b8032012c1ba8011065e026c0bb80678e1a1042025c0130b3e16842c2802506ee00541b983750022006402590f119ee) (ReplayFast.packedGroup 1 0x60024005810700160004006800506ea005c0a98d66800b0034000800b000e00146ad8d67001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32893 : (runProg 6 (evenMask 217) (s32893,get4 s32893 0) p32893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 54] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h25 h37 h50 h51 h57 h67 h72 h74 h82 h83 h85 h89 h101 h108 h111 h114 h115 h118 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s32893 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u21 (R Z1067 u17 17) 21),Z4582,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R Z1999 u37 37),(R (R Z5997 u37 37) u101 101),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3005,(R (R (R Z7099 u37 37) u83 83) u101 101),Z3005,Z3005⟩⟩,⟨⟨Z308,Z4062,Z308,Z308⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z4763 u72 72),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6285,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z3232 u61 61),(R Z7313 u82 82),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨Z580,Z4218,Z580,Z580⟩,⟨(R u96 Z1556 96),Z5133,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R (R Z6622 u37 37) u101 101),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3437,(R Z7550 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z741,Z4398,Z741,Z741⟩,⟨(R (R Z1737 u2 2) u50 50),Z5508,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z6857 u37 37) u101 101),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3675⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,⟨(R u21 Z1164 21),Z4634,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2039 48),Z6042,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3044,Z7161,Z3044,Z3044⟩⟩,⟨⟨(R (R Z349 u67 67) u72 72),Z4095,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R (R Z1412 u83 83) u89 89),Z4929,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2214,(R Z6374 u82 82),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7371 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z633,Z4262,Z633,Z633⟩,⟨(R u96 Z1599 96),Z5183,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),Z6727,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3489,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3489,Z3489⟩⟩,⟨⟨Z777,Z4434,Z777,Z777⟩,⟨(R (R Z1814 u67 67) u115 115),Z5649,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨Z2833,(R Z6913 u74 74),Z2833,Z2833⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3986 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z4678,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6115 u82 82),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3087,(R (R (R (R Z7207 u37 37) u74 74) u82 82) u101 101),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z450 65),Z4132,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z5037,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R Z6428 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,Z7446,Z3335,Z3335⟩⟩,⟨⟨Z665,Z4298,Z665,Z665⟩,⟨(R u32 Z1634 32),Z5259,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 (R (R Z2487 u108 108) u111 111) 112),(R Z6761 u74 74),(R u112 (R (R Z2487 u108 108) u111 111) 112),(R u112 (R (R Z2487 u108 108) u111 111) 112)⟩,⟨Z3536,(R (R Z7770 u37 37) u101 101),Z3536,Z3536⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4474,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1848,Z5745,Z1848,Z1848⟩,⟨(R u118 Z2878 118),(R (R Z7001 u37 37) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3773⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4027 u72 72),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z4719,(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2138,(R (R Z6182 u74 74) u83 83),Z2138,Z2138⟩,⟨(R u125 (R Z3157 u117 117) 125),(R (R (R Z7268 u37 37) u74 74) u101 101),(R u125 (R Z3157 u117 117) 125),(R u125 (R Z3157 u117 117) 125)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4166,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5070,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2343 u101 101) u111 111),Z6580,(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3394,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3394,Z3394⟩⟩,⟨⟨Z697,Z4344,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5330,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2672,(R Z6800 u82 82),Z2672,Z2672⟩,⟨Z3633,Z7820,Z3633,Z3633⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),Z4530,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z1945 u37 37) u54 54),Z5868,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7055 u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1100 21),Z4596,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2010,Z6004,Z2010,Z2010⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7129 u37 37) u101 101),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z315,Z4070,Z315,Z315⟩,⟨(R u25 Z1372 25),(R Z4775 u72 72),(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2191,(R Z6295 u82 82),Z2191,Z2191⟩,⟨Z3236,(R Z7323 u83 83),Z3236,Z3236⟩⟩,⟨⟨Z591,Z4230,Z591,Z591⟩,⟨(R u96 Z1560 96),Z5140,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z6642,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3451,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3451,Z3451⟩⟩,⟨⟨Z747,Z4406,Z747,Z747⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨Z2790,Z6863,Z2790,Z2790⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3923,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1194,Z4646,Z1194,Z1194⟩,⟨(R u48 Z2047 48),Z6074,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3050 u115 115),(R (R Z7175 u74 74) u83 83),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z356,Z4106,Z356,Z356⟩,⟨(R u32 Z1419 32),Z4940,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,(R Z6390 u82 82),Z2235,Z2235⟩,⟨Z3318,Z7381,Z3318,Z3318⟩⟩,⟨⟨(R Z640 u9 9),Z4274,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1603 96),Z5189,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2459 48),(R Z6735 u83 83),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3498,(R Z7621 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4442,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1819,Z5681,Z1819,Z1819⟩,⟨(R Z2838 u115 115),(R (R Z6924 u37 37) u101 101),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3756⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z3996 u72 72),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1219 32),Z4686,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2112,(R (R Z6137 u37 37) u101 101),Z2112,Z2112⟩,⟨(R Z3103 u108 108),(R (R Z7217 u74 74) u83 83),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z475,Z4138,Z475,Z475⟩,⟨(R u96 Z1457 96),Z5058,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2266,(R (R Z6537 u37 37) u101 101),Z2266,Z2266⟩,⟨Z3352,(R (R Z7461 u37 37) u101 101),Z3352,Z3352⟩⟩,⟨⟨Z669,Z4310,Z669,Z669⟩,⟨(R u32 Z1642 32),Z5264,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2519 113),Z6769,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3560,Z7776,Z3560,Z3560⟩⟩,⟨⟨Z992,Z4490,Z992,Z992⟩,⟨Z1856,Z5764,Z1856,Z1856⟩,⟨Z2891,(R (R Z7012 u37 37) u101 101),Z2891,Z2891⟩,Z3795⟩⟩,⟨⟨⟨Z283,(R Z4034 u72 72),Z283,Z283⟩,⟨(R u25 Z1313 25),Z4727,(R u25 Z1313 25),(R u25 Z1313 25)⟩,⟨Z2146,(R Z6208 u74 74),Z2146,Z2146⟩,⟨(R Z3181 u61 61),(R Z7275 u74 74),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z544,Z4178,Z544,Z544⟩,⟨(R u32 Z1522 32),Z5077,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3412,Z3412⟩⟩,⟨⟨Z717,Z4358,Z717,Z717⟩,⟨(R u96 Z1658 96),Z5345,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6808 u83 83),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3644⟩,⟨⟨(R u21 Z1044 21),Z4538,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1950 u54 54),Z5875,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2978,Z7064,Z2978,Z2978⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4610,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2025 u101 101) u111 111),Z6014,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨Z3026,Z7143,Z3026,Z3026⟩⟩,⟨⟨(R Z322 u3 3),Z4079,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u25 Z1376 25),(R Z4903 u72 72),(R u25 Z1376 25),(R u25 Z1376 25)⟩,⟨Z2203,(R (R Z6318 u37 37) u101 101),Z2203,Z2203⟩,⟨Z3255,(R Z7328 u83 83),Z3255,Z3255⟩⟩,⟨⟨(R Z616 u108 108),Z4242,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1575 32),Z5145,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),Z6665,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3456,(R Z7595 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z762,Z4414,Z762,Z762⟩,⟨(R Z1763 u114 114),Z5550,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2801,(R Z6887 u82 82),Z2801,Z2801⟩,Z3706⟩⟩,⟨⟨⟨Z183,Z3951,Z183,Z183⟩,⟨(R Z1198 u85 85),Z4658,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2061 112),Z6092,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3055,(R Z7185 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z366,Z4114,Z366,Z366⟩,⟨(R u32 Z1426 32),Z4961,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z6412 u83 83),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3323,(R Z7401 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z650,Z4280,Z650,Z650⟩,⟨(R u96 Z1607 96),Z5202,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2466 48),Z6744,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3506,Z7735,Z3506,Z3506⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨Z1828,Z5706,Z1828,Z1828⟩,⟨Z2865,(R (R (R Z6951 u37 37) u82 82) u101 101),Z2865,Z2865⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4010 u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),Z4698,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨(R u125 Z3135 125),(R (R Z7224 u74 74) u83 83),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4147,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u25 (R u21 Z1471 21) 25),Z5062,(R u25 (R u21 Z1471 21) 25),(R u25 (R u21 Z1471 21) 25)⟩,⟨(R (R Z2316 u37 37) u61 61),Z6560,(R (R Z2316 u37 37) u61 61),(R (R Z2316 u37 37) u61 61)⟩,⟨Z3372,(R (R Z7466 u37 37) u101 101),Z3372,Z3372⟩⟩,⟨⟨Z677,Z4322,Z677,Z677⟩,⟨(R u96 Z1646 96),Z5280,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,Z6775,Z2645,Z2645⟩,⟨Z3614,(R (R Z7800 u37 37) u101 101),Z3614,Z3614⟩⟩,⟨⟨Z1001,Z4502,Z1001,Z1001⟩,⟨(R Z1865 u108 108),Z5816,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u125 (R u113 Z2930 113) 125),Z7023,(R u125 (R u113 Z2930 113) 125),(R u125 (R u113 Z2930 113) 125)⟩,Z3821⟩⟩,⟨⟨⟨Z293,(R Z4043 u72 72),Z293,Z293⟩,⟨Z1324,(R Z4736 u72 72),Z1324,Z1324⟩,⟨Z2159,(R Z6224 u74 74),Z2159,Z2159⟩,⟨(R u125 Z3190 125),(R Z7294 u83 83),(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨(R Z559 u67 67),Z4194,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1532 32),Z5097,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R (R Z6607 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,(R Z7537 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R Z723 u74 74),Z4374,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5381,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6814 u83 83),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3653⟩,⟨⟨(R u21 Z1051 21),Z4554,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u118 Z1967 118),Z5955,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2988,(R (R Z7074 u37 37) u101 101),Z2988,Z2988⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3880,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1159 21),Z4622,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2030,Z6032,Z2030,Z2030⟩,⟨Z3032,(R (R Z7149 u37 37) u101 101),Z3032,Z3032⟩⟩,⟨⟨Z342,Z4087,Z342,Z342⟩,⟨(R (R Z1408 u83 83) u89 89),Z4916,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2208,(R (R Z6350 u82 82) u83 83),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7362 u37 37) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z621,Z4254,Z621,Z621⟩,⟨(R u32 Z1579 32),Z5160,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z6717 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3464,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R Z772 u111 111),Z4423,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5585,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2812 u51 51),(R (R Z6903 u74 74) u82 82),(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),(R Z3975 u72 72),(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨(R u32 Z1203 32),Z4666,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),Z6106,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3077,(R Z7199 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z378,Z4124,Z378,Z378⟩,⟨(R u96 Z1440 96),Z4994,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6420 u37 37) u83 83) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3327,(R (R (R Z7415 u37 37) u83 83) u101 101),Z3327,Z3327⟩⟩,⟨⟨Z658,Z4288,Z658,Z658⟩,⟨(R u32 Z1629 32),Z5224,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),(R (R Z6750 u74 74) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3519,(R (R Z7745 u37 37) u101 101),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4459,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1843,Z5727,Z1843,Z1843⟩,⟨(R u118 Z2870 118),(R Z6968 u83 83),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3765⟩⟩,⟨⟨⟨Z261,(R Z4022 u72 72),Z261,Z261⟩,⟨(R u25 Z1255 25),Z4710,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2133,Z6158,Z2133,Z2133⟩,⟨(R u125 (R Z3152 u117 117) 125),(R (R (R Z7257 u37 37) u74 74) u101 101),(R u125 (R Z3152 u117 117) 125),(R u125 (R Z3152 u117 117) 125)⟩⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,⟨(R u21 Z1480 21),Z5066,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u125 Z2327 125),(R (R Z6571 u37 37) u101 101),(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨Z3384,(R (R Z7497 u82 82) u83 83),Z3384,Z3384⟩⟩,⟨⟨Z690,Z4334,Z690,Z690⟩,⟨(R u96 Z1650 96),Z5305,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6796 u82 82),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3618,(R (R Z7806 u37 37) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z1034,Z4514,Z1034,Z1034⟩,⟨(R Z1870 u108 108),Z5852,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2958,(R Z7049 u74 74),Z2958,Z2958⟩,Z3826⟩⟩,⟨⟨⟨(R Z297 u72 72),Z4054,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4746 u72 72),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2170,(R (R Z6262 u37 37) u101 101),Z2170,Z2170⟩,⟨(R u125 Z3194 125),(R (R Z7307 u82 82) u83 83),(R u125 Z3194 125),(R u125 Z3194 125)⟩⟩,⟨⟨(R Z564 u67 67),Z4206,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1546 96),Z5116,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R (R Z6615 u37 37) u101 101),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3432,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3432,Z3432⟩⟩,⟨⟨Z737,Z4390,Z737,Z737⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u118 Z2780 118),(R (R Z6848 u37 37) u101 101),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3660⟩,⟨⟨(R u21 Z1058 21),Z4566,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R Z1972 u101 101),(R Z5974 u82 82),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2996 u114 114),(R (R (R Z7087 u37 37) u82 82) u101 101),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3863,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 (R Z1068 u17 17) 21),Z4586,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R Z2001 u37 37),(R (R Z5998 u37 37) u101 101),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z3006,(R Z7101 u83 83),Z3006,Z3006⟩⟩,⟨⟨Z309,Z4064,Z309,Z309⟩,⟨Z1360,(R Z4768 u72 72),Z1360,Z1360⟩,⟨(R (R Z2186 u74 74) u108 108),Z6287,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R Z3233 u61 61),(R Z7314 u82 82),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z586,Z4222,Z586,Z586⟩,⟨(R u96 Z1557 96),Z5137,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R (R Z6624 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,(R Z7553 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z742,Z4400,Z742,Z742⟩,⟨Z1749,Z5525,Z1749,Z1749⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6859 u37 37) u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3677⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1167,Z4638,Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R Z6050 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3046 u115 115),Z7167,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z351 u67 67) u72 72),Z4098,(R (R Z351 u67 67) u72 72),(R (R Z351 u67 67) u72 72)⟩,⟨Z1413,Z4930,Z1413,Z1413⟩,⟨Z2229,(R Z6378 u82 82),Z2229,Z2229⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7373 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z634,Z4263,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5184,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2456 48),Z6732,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3493,(R Z7615 u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4435,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5652,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6914 u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3987 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z4680,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6118 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3093,(R (R Z7208 u74 74) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4134,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1451 96),Z5053,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R Z6433 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,Z7449,Z3337,Z3337⟩⟩,⟨⟨Z666,Z4299,Z666,Z666⟩,⟨(R u32 Z1636 32),Z5260,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2500 49),(R Z6762 u74 74),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3553,(R (R Z7772 u37 37) u101 101),Z3553,Z3553⟩⟩,⟨⟨Z989,Z4478,Z989,Z989⟩,⟨Z1850,Z5746,Z1850,Z1850⟩,⟨(R u118 Z2879 118),Z7005,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3774⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4028 u72 72),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1307,Z4720,Z1307,Z1307⟩,⟨Z2141,(R Z6198 u74 74),Z2141,Z2141⟩,⟨Z3158,(R (R (R Z7269 u37 37) u74 74) u101 101),Z3158,Z3158⟩⟩,⟨⟨Z539,Z4170,Z539,Z539⟩,⟨Z1519,Z5071,Z1519,Z1519⟩,⟨Z2348,Z6590,Z2348,Z2348⟩,⟨Z3395,(R Z7524 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z705,Z4346,Z705,Z705⟩,⟨(R u96 Z1655 96),Z5336,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2673,(R Z6802 u82 82),Z2673,Z2673⟩,⟨Z3639,Z7837,Z3639,Z3639⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),Z4534,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R Z1946 u37 37),Z5870,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7059,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1101 21),Z4598,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2013,Z6005,Z2013,Z2013⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7137 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z316,Z4071,Z316,Z316⟩,⟨(R u25 Z1373 25),(R Z4831 u72 72),(R u25 Z1373 25),(R u25 Z1373 25)⟩,⟨Z2193,(R Z6298 u83 83),Z2193,Z2193⟩,⟨(R u125 Z3248 125),(R (R (R Z7324 u37 37) u83 83) u101 101),(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩,⟨⟨Z599,Z4232,Z599,Z599⟩,⟨(R u96 Z1561 96),Z5141,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),Z6644,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3452,(R Z7590 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z748,Z4408,Z748,Z748⟩,⟨(R Z1759 u114 114),Z5543,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2795,Z6870,Z2795,Z2795⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3927,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4650,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z6076,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3051 u115 115),(R Z7179 u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z357,Z4107,Z357,Z357⟩,⟨(R u32 Z1420 32),Z4945,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z6392 u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3319,Z7386,Z3319,Z3319⟩⟩,⟨⟨Z645,Z4276,Z645,Z645⟩,⟨(R u96 Z1604 96),Z5192,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2460 48),Z6739,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3500,(R Z7627 u83 83),Z3500,Z3500⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4444,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1820,Z5689,Z1820,Z1820⟩,⟨(R (R Z2839 u115 115) u117 117),Z6926,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z3998 u72 72),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u32 Z1221 32),Z4690,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2113,(R (R Z6138 u37 37) u101 101),Z2113,Z2113⟩,⟨(R Z3104 u108 108),(R (R (R (R Z7219 u37 37) u74 74) u83 83) u101 101),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,⟨(R u96 Z1458 96),Z5059,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R (R Z6538 u37 37) u101 101),Z2295,Z2295⟩,⟨Z3353,(R (R Z7462 u37 37) u101 101),Z3353,Z3353⟩⟩,⟨⟨Z670,Z4314,Z670,Z670⟩,⟨(R u96 Z1643 96),Z5265,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2520 113),Z6770,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3561,Z7785,Z3561,Z3561⟩⟩,⟨⟨Z993,Z4492,Z993,Z993⟩,⟨Z1857,Z5767,Z1857,Z1857⟩,⟨(R u113 Z2921 113),(R (R Z7013 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3799⟩⟩,⟨⟨⟨Z290,(R Z4035 u72 72),Z290,Z290⟩,⟨(R u25 Z1315 25),Z4730,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨Z2156,(R Z6212 u74 74),Z2156,Z2156⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7276 u74 74),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z545,Z4182,Z545,Z545⟩,⟨(R u32 Z1523 32),Z5083,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3413,(R Z7532 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R Z719 u74 74),Z4362,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1659,Z5357,Z1659,Z1659⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6809 u83 83),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3645⟩,⟨⟨(R u21 Z1045 21),Z4542,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R u118 Z1962 118),(R (R Z5923 u37 37) u101 101),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2979,Z7066,Z2979,Z2979⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z4611,Z1148,Z1148⟩,⟨(R (R Z2027 u101 101) u111 111),Z6018,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z3028,(R (R Z7145 u37 37) u101 101),Z3028,Z3028⟩⟩,⟨⟨(R Z323 u3 3),Z4080,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1380,Z4904,Z1380,Z1380⟩,⟨Z2204,Z6322,Z2204,Z2204⟩,⟨(R Z3262 u111 111),(R Z7329 u83 83),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4243,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u32 Z1576 32),Z5146,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z6668,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3460,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3460,Z3460⟩⟩,⟨⟨Z764,Z4416,Z764,Z764⟩,⟨Z1765,Z5571,Z1765,Z1765⟩,⟨Z2803,Z6892,Z2803,Z2803⟩,Z3708⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,⟨(R Z1199 u83 83),Z4660,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨(R u112 Z2064 112),Z6094,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3066,(R Z7186 u74 74),Z3066,Z3066⟩⟩,⟨⟨Z374,Z4118,Z374,Z374⟩,⟨(R u32 Z1430 32),Z4971,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u111 111),(R (R (R Z6417 u37 37) u83 83) u101 101),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3324,(R (R (R Z7403 u37 37) u82 82) u101 101),Z3324,Z3324⟩⟩,⟨⟨Z651,Z4282,Z651,Z651⟩,⟨(R u96 Z1608 96),Z5211,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2468 48),Z6745,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3514,(R (R Z7741 u37 37) u101 101),Z3514,Z3514⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4451,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,Z5707,Z1834,Z1834⟩,⟨(R Z2866 u54 54),(R Z6956 u82 82),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3762⟩⟩,⟨⟨⟨Z247,(R Z4014 u72 72),Z247,Z247⟩,⟨(R u96 Z1238 96),Z4699,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2125,Z6153,Z2125,Z2125⟩,⟨(R u125 Z3141 125),(R (R Z7225 u74 74) u83 83),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨(R u25 Z1472 25),Z5063,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨(R Z2317 u37 37),Z6564,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3373,(R (R Z7491 u82 82) u83 83),Z3373,Z3373⟩⟩,⟨⟨Z678,Z4326,Z678,Z678⟩,⟨(R u96 Z1647 96),Z5286,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2646,(R (R Z6785 u37 37) u101 101),Z2646,Z2646⟩,⟨Z3615,(R (R Z7801 u37 37) u101 101),Z3615,Z3615⟩⟩,⟨⟨Z1005,Z4506,Z1005,Z1005⟩,⟨(R Z1866 u108 108),Z5834,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2933 113),Z7025,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3823⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4046 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1327,(R Z4737 u72 72),Z1327,Z1327⟩,⟨Z2162,(R Z6226 u74 74),Z2162,Z2162⟩,⟨(R u125 Z3191 125),(R (R Z7299 u37 37) u101 101),(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩,⟨⟨(R Z560 u67 67),Z4198,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1533 32),Z5100,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R (R Z6608 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3422,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3422,Z3422⟩⟩,⟨⟨Z724,Z4378,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5396,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 Z2774 118),(R Z6816 u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3654⟩,⟨⟨(R u21 Z1052 21),Z4556,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨Z1968,Z5956,Z1968,Z1968⟩,⟨Z2991,Z7076,Z2991,Z2991⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1160 21),Z4626,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2032 48),(R Z6035 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3035,(R (R Z7150 u37 37) u101 101),Z3035,Z3035⟩⟩,⟨⟨Z346,Z4090,Z346,Z346⟩,⟨(R Z1409 u89 89),Z4921,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2209,(R (R Z6352 u82 82) u83 83),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7363,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z622,Z4256,Z622,Z622⟩,⟨(R u32 Z1580 32),Z5167,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R Z6718 u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3465,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3465,Z3465⟩⟩,⟨⟨(R Z773 u111 111),Z4426,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5597,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2821,(R (R Z6904 u74 74) u83 83),Z2821,Z2821⟩,Z3726⟩⟩,⟨⟨⟨(R Z191 u67 67),(R Z3978 u72 72),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1206 32),Z4670,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2079 u72 72),Z6108,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨Z3078,(R (R (R Z7202 u74 74) u82 82) u83 83),Z3078,Z3078⟩⟩,⟨⟨Z379,Z4126,Z379,Z379⟩,⟨(R u96 Z1444 96),Z5001,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),(R Z6422 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3328,(R Z7420 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z659,Z4290,Z659,Z659⟩,⟨(R u32 Z1631 32),Z5247,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2480 112),(R (R Z6751 u74 74) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3521,(R (R Z7746 u37 37) u101 101),Z3521,Z3521⟩⟩,⟨⟨Z941,Z4462,Z941,Z941⟩,⟨Z1844,Z5733,Z1844,Z1844⟩,⟨Z2872,(R (R Z6993 u37 37) u101 101),Z2872,Z2872⟩,Z3767⟩⟩,⟨⟨⟨Z262,(R Z4023 u72 72),Z262,Z262⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z4711,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨Z2134,Z6159,Z2134,Z2134⟩,⟨(R u125 (R Z3153 u117 117) 125),(R Z7262 u74 74),(R u125 (R Z3153 u117 117) 125),(R u125 (R Z3153 u117 117) 125)⟩⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,⟨(R u25 (R u21 Z1483 21) 25),Z5067,(R u25 (R u21 Z1483 21) 25),(R u25 (R u21 Z1483 21) 25)⟩,⟨Z2328,(R (R Z6572 u37 37) u101 101),Z2328,Z2328⟩,⟨Z3385,(R (R Z7498 u82 82) u83 83),Z3385,Z3385⟩⟩,⟨⟨Z692,Z4336,Z692,Z692⟩,⟨(R u96 Z1651 96),Z5306,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6797 u82 82),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3619,(R (R Z7812 u37 37) u101 101),Z3619,Z3619⟩⟩,⟨⟨Z1035,Z4518,Z1035,Z1035⟩,⟨Z1924,Z5859,Z1924,Z1924⟩,⟨Z2959,(R Z7050 u74 74),Z2959,Z2959⟩,Z3827⟩⟩,⟨⟨⟨Z298,Z4055,Z298,Z298⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z4751 u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2179,Z6269,Z2179,Z2179⟩,⟨(R u118 Z3201 118),(R Z7310 u82 82),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z565,Z4210,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5120,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R (R Z6616 u37 37) u101 101),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3433,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3433,Z3433⟩⟩,⟨⟨Z738,Z4392,Z738,Z738⟩,⟨Z1723,Z5453,Z1723,Z1723⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z6850,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3671⟩,⟨⟨(R u21 Z1062 21),Z4570,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z1977,(R Z5977 u83 83),Z1977,Z1977⟩,⟨(R Z2997 u114 114),(R Z7089 u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z4590,Z1095,Z1095⟩,⟨Z2002,(R (R Z5999 u37 37) u101 101),Z2002,Z2002⟩,⟨Z3009,(R Z7103 u83 83),Z3009,Z3009⟩⟩,⟨⟨Z310,Z4066,Z310,Z310⟩,⟨(R u25 Z1362 25),(R Z4769 u72 72),(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6288,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z3234 u61 61),(R Z7316 u82 82),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z588,Z4226,Z588,Z588⟩,⟨(R u96 Z1558 96),Z5138,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z6629,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,(R Z7555 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z745,Z4402,Z745,Z745⟩,⟨Z1751,Z5529,Z1751,Z1751⟩,⟨Z2787,(R (R Z6860 u37 37) u101 101),Z2787,Z2787⟩,Z3680⟩⟩,⟨⟨⟨Z160,Z3899,Z160,Z160⟩,⟨Z1173,Z4639,Z1173,Z1173⟩,⟨(R u48 Z2044 48),(R (R Z6070 u37 37) u101 101),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3047 u115 115),Z7168,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),Z4102,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1414 32),Z4931,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R Z6380 u82 82),Z2230,Z2230⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7374 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z638,Z4266,Z638,Z638⟩,⟨(R u96 Z1601 96),Z5185,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2457 48),Z6733,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,(R Z7616 u83 83),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4436,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5658,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6915 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z3990 u72 72),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1216 32),Z4682,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z6119 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨(R Z3099 u108 108),(R (R Z7209 u74 74) u82 82),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z471,Z4135,Z471,Z471⟩,⟨(R u96 Z1452 96),Z5056,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R Z6438 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,Z7451,Z3339,Z3339⟩⟩,⟨⟨Z667,Z4302,Z667,Z667⟩,⟨(R u32 Z1638 32),Z5262,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6765 u82 82),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3555,(R (R Z7773 u37 37) u101 101),Z3555,Z3555⟩⟩,⟨⟨Z990,Z4482,Z990,Z990⟩,⟨Z1851,Z5749,Z1851,Z1851⟩,⟨(R u118 Z2882 118),(R (R Z7009 u37 37) u101 101),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3793⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4030 u72 72),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u25 Z1309 25),Z4722,(R u25 Z1309 25),(R u25 Z1309 25)⟩,⟨Z2144,(R (R (R Z6202 u37 37) u74 74) u101 101),Z2144,Z2144⟩,⟨(R (R Z3179 u54 54) u61 61),(R (R (R Z7270 u37 37) u74 74) u101 101),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z541,Z4172,Z541,Z541⟩,⟨(R u32 Z1520 32),Z5072,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2349 48),Z6592,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,(R Z7525 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z706,Z4350,Z706,Z706⟩,⟨(R u96 Z1656 96),Z5337,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2674,(R Z6803 u82 82),Z2674,Z2674⟩,⟨Z3641,Z7838,Z3641,Z3641⟩⟩,⟨⟨(R Z1040 u83 83),Z4535,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R (R Z1947 u37 37) u54 54),Z5871,(R (R Z1947 u37 37) u54 54),(R (R Z1947 u37 37) u54 54)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7060 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 Z1137 118),Z4602,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨(R (R Z3023 u51 51) u57 57),Z7139,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z320,Z4074,Z320,Z320⟩,⟨(R u25 Z1374 25),(R Z4854 u72 72),(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2199,Z6315,Z2199,Z2199⟩,⟨(R u125 Z3250 125),(R Z7325 u83 83),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4234,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1572,Z5143,Z1572,Z1572⟩,⟨Z2399,Z6646,Z2399,Z2399⟩,⟨Z3454,(R Z7591 u83 83),Z3454,Z3454⟩⟩,⟨⟨Z749,Z4410,Z749,Z749⟩,⟨(R Z1761 u114 114),Z5547,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2796,Z6871,Z2796,Z2796⟩,Z3703⟩⟩,⟨⟨⟨Z181,Z3931,Z181,Z181⟩,⟨(R (R Z1196 u83 83) u85 85),Z4652,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2050 48),Z6080,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R (R (R Z7180 u37 37) u74 74) u101 101),Z3052,Z3052⟩⟩,⟨⟨Z359,Z4110,Z359,Z359⟩,⟨(R u32 Z1424 32),Z4946,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z6393 u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3320,Z7392,Z3320,Z3320⟩⟩,⟨⟨Z647,Z4278,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5196,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2461 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3503,(R Z7630 u83 83),Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4446,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1821,Z5692,Z1821,Z1821⟩,⟨Z2840,Z6928,Z2840,Z2840⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4002 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z4692,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2116,(R (R Z6139 u37 37) u101 101),Z2116,Z2116⟩,⟨(R u125 Z3132 125),(R (R Z7220 u74 74) u83 83),(R u125 Z3132 125),(R u125 Z3132 125)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4142,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1463,Z5060,Z1463,Z1463⟩,⟨Z2302,(R (R Z6540 u37 37) u101 101),Z2302,Z2302⟩,⟨Z3357,(R (R Z7464 u37 37) u101 101),Z3357,Z3357⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5266,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R Z6771 u37 37) u101 101),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3566,(R (R Z7797 u37 37) u101 101),Z3566,Z3566⟩⟩,⟨⟨Z995,Z4494,Z995,Z995⟩,⟨Z1860,Z5785,Z1860,Z1860⟩,⟨(R u125 (R u113 Z2924 113) 125),(R (R Z7014 u37 37) u101 101),(R u125 (R u113 Z2924 113) 125),(R u125 (R u113 Z2924 113) 125)⟩,Z3800⟩⟩,⟨⟨⟨Z291,(R Z4038 u72 72),Z291,Z291⟩,⟨(R u25 Z1316 25),Z4732,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2157,(R Z6221 u74 74),Z2157,Z2157⟩,⟨(R Z3184 u54 54),(R Z7280 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z548,Z4186,Z548,Z548⟩,⟨(R u32 Z1530 32),Z5091,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2359 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R Z7533 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z720 u74 74),Z4366,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5362,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z6810 u37 37) u83 83) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3649⟩,⟨⟨(R u21 Z1046 21),Z4546,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1963,Z5930,Z1963,Z1963⟩,⟨Z2984,(R Z7068 u82 82),Z2984,Z2984⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1149 21),Z4614,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R Z2028 u111 111),Z6020,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3029,(R (R Z7146 u37 37) u101 101),Z3029,Z3029⟩⟩,⟨⟨(R Z326 u3 3),Z4082,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1396,Z4910,Z1396,Z1396⟩,⟨Z2205,Z6328,Z2205,Z2205⟩,⟨Z3264,(R Z7330 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z618,Z4246,Z618,Z618⟩,⟨(R u32 Z1577 32),Z5147,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),Z6702,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3462,(R Z7598 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z767,Z4418,Z767,Z767⟩,⟨Z1770,Z5581,Z1770,Z1770⟩,⟨Z2807,(R (R Z6893 u37 37) u101 101),Z2807,Z2807⟩,Z3710⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),Z3971,(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4662,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2067 112),(R Z6102 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3067,(R (R (R Z7194 u37 37) u74 74) u101 101),Z3067,Z3067⟩⟩,⟨⟨Z375,Z4122,Z375,Z375⟩,⟨(R u32 Z1431 32),Z4980,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2243 48),(R (R (R Z6418 u37 37) u83 83) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3325,(R Z7404 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z652,Z4283,Z652,Z652⟩,⟨Z1624,Z5213,Z1624,Z1624⟩,⟨(R u48 Z2471 48),Z6746,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,(R (R Z7742 u37 37) u101 101),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4454,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1837,Z5712,Z1837,Z1837⟩,⟨(R u118 Z2867 118),(R (R (R Z6963 u37 37) u83 83) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3763⟩⟩,⟨⟨⟨Z251,(R Z4015 u72 72),Z251,Z251⟩,⟨(R u96 Z1242 96),Z4702,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2130,Z6154,Z2130,Z2130⟩,⟨(R u125 Z3147 125),(R (R (R Z7249 u37 37) u74 74) u101 101),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z518,Z4150,Z518,Z518⟩,⟨(R u21 Z1474 21),Z5064,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2318 u61 61),(R (R Z6569 u37 37) u101 101),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3375,Z3375⟩⟩,⟨⟨Z679,Z4330,Z679,Z679⟩,⟨(R u96 Z1648 96),Z5303,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2647,Z6787,Z2647,Z2647⟩,⟨Z3616,(R (R Z7804 u37 37) u101 101),Z3616,Z3616⟩⟩,⟨⟨Z1014,Z4510,Z1014,Z1014⟩,⟨(R Z1868 u108 108),Z5837,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u125 (R u113 Z2936 113) 125),Z7034,(R u125 (R u113 Z2936 113) 125),(R u125 (R u113 Z2936 113) 125)⟩,Z3824⟩⟩,⟨⟨⟨(R Z295 u72 72),Z4050,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1333,(R Z4743 u72 72),Z1333,Z1333⟩,⟨Z2167,(R Z6244 u83 83),Z2167,Z2167⟩,⟨(R u125 (R u118 Z3192 118) 125),Z7303,(R u125 (R u118 Z3192 118) 125),(R u125 (R u118 Z3192 118) 125)⟩⟩,⟨⟨(R Z562 u67 67),Z4202,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1534 32),Z5104,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R (R Z6613 u37 37) u101 101),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3424,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3424,Z3424⟩⟩,⟨⟨Z735,Z4382,Z735,Z735⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5414,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 Z2775 118),(R (R Z6840 u37 37) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3656⟩,⟨⟨(R u21 Z1056 21),Z4558,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u118 Z1969 118),(R Z5964 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2993 u114 114),Z7078,(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1161 21),Z4628,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2035 48),(R Z6036 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3037,Z7154,Z3037,Z3037⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z4091,(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨(R (R Z1410 u83 83) u89 89),Z4923,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2211,(R (R (R Z6370 u37 37) u82 82) u101 101),Z2211,Z2211⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7368,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z628,Z4258,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5173,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R (R Z6723 u37 37) u101 101),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3467,(R (R (R Z7608 u37 37) u83 83) u101 101),Z3467,Z3467⟩⟩,⟨⟨(R Z774 u111 111),Z4430,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1796,Z5601,Z1796,Z1796⟩,⟨Z2822,(R Z6907 u74 74),Z2822,Z2822⟩,Z3730⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u72 72),(R Z3979 u72 72),(R (R Z192 u67 67) u72 72),(R (R Z192 u67 67) u72 72)⟩,⟨(R u32 Z1209 32),Z4672,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨Z3080,(R (R Z7205 u74 74) u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1445 96),Z5007,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),(R Z6425 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,(R Z7421 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z660,Z4291,Z660,Z660⟩,⟨(R u32 Z1632 32),Z5250,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2484 112),(R (R (R Z6756 u37 37) u74 74) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3522,Z7763,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4466,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z5743,Z1845,Z1845⟩,⟨Z2873,Z6994,Z2873,Z2873⟩,Z3769⟩⟩,⟨⟨⟨Z263,(R Z4024 u72 72),Z263,Z263⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z4714,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2135,(R Z6172 u74 74),Z2135,Z2135⟩,⟨(R u125 (R Z3155 u117 117) 125),(R (R (R Z7265 u37 37) u74 74) u101 101),(R u125 (R Z3155 u117 117) 125),(R u125 (R Z3155 u117 117) 125)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4162,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u125 Z1502 125),Z5068,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R u125 Z2331 125),Z6574,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3392,(R (R Z7499 u82 82) u83 83),Z3392,Z3392⟩⟩,⟨⟨Z694,Z4338,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5309,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z6798 u37 37) u82 82) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3620,(R (R Z7813 u37 37) u101 101),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4522,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1937,Z5862,Z1937,Z1937⟩,⟨Z2962,Z7053,Z2962,Z2962⟩,Z3828⟩⟩,⟨⟨⟨(R Z299 u72 72),Z4058,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z4757 u72 72),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R Z2183 u108 108),Z6280,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u118 Z3204 118),(R Z7311 u82 82),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z567,Z4212,Z567,Z567⟩,⟨(R u96 Z1548 96),Z5122,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R (R Z6618 u37 37) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3434,(R Z7546 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z739,Z4394,Z739,Z739⟩,⟨(R (R Z1735 u2 2) u50 50),Z5459,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z6852,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3672⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4574,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1996,(R Z5978 u83 83),Z1996,Z1996⟩,⟨(R Z2998 u114 114),(R Z7091 u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1096 21),Z4594,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2009,Z6002,Z2009,Z2009⟩,⟨Z3018,(R Z7104 u83 83),Z3018,Z3018⟩⟩,⟨⟨Z314,Z4068,Z314,Z314⟩,⟨(R u25 Z1371 25),(R Z4773 u72 72),(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2189,(R Z6294 u82 82),Z2189,Z2189⟩,⟨(R Z3235 u61 61),(R Z7318 u82 82),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z590,Z4228,Z590,Z590⟩,⟨(R u96 Z1559 96),Z5139,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z6630,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3446,(R Z7564 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z746,Z4404,Z746,Z746⟩,⟨Z1753,Z5530,Z1753,Z1753⟩,⟨Z2789,(R (R Z6861 u37 37) u101 101),Z2789,Z2789⟩,Z3684⟩⟩,⟨⟨⟨Z161,Z3911,Z161,Z161⟩,⟨Z1184,Z4642,Z1184,Z1184⟩,⟨(R u48 Z2045 48),(R (R Z6072 u37 37) u101 101),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3049 u115 115),(R Z7173 u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z354,Z4103,Z354,Z354⟩,⟨(R u32 Z1418 32),Z4939,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,(R Z6388 u82 82),Z2231,Z2231⟩,⟨Z3317,(R (R Z7375 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R Z639 u9 9),Z4270,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1602 96),Z5186,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2458 48),(R Z6734 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,(R Z7619 u83 83),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4438,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R (R Z2836 u115 115) u117 117),Z6922,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3994 u72 72),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z4683,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R Z6120 u83 83),Z2110,Z2110⟩,⟨(R Z3101 u108 108),(R (R Z7212 u74 74) u82 82),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z472,Z4136,Z472,Z472⟩,⟨(R u96 Z1456 96),Z5057,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z6440 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R (R Z7453 u37 37) u101 101),Z3351,Z3351⟩⟩,⟨⟨Z668,Z4306,Z668,Z668⟩,⟨(R u32 Z1639 32),Z5263,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2518 113),(R Z6766 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3559,(R (R Z7774 u37 37) u101 101),Z3559,Z3559⟩⟩,⟨⟨Z991,Z4486,Z991,Z991⟩,⟨Z1854,Z5752,Z1854,Z1854⟩,⟨Z2885,(R (R Z7010 u37 37) u101 101),Z2885,Z2885⟩,Z3794⟩⟩,⟨⟨⟨Z282,(R Z4031 u72 72),Z282,Z282⟩,⟨(R u25 Z1312 25),Z4726,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2145,(R Z6206 u74 74),Z2145,Z2145⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7272 u74 74),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z542,Z4174,Z542,Z542⟩,⟨(R u32 Z1521 32),Z5075,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,(R Z7528 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z707,Z4354,Z707,Z707⟩,⟨(R u96 Z1657 96),Z5339,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6804 u82 82),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3642⟩,⟨⟨(R Z1041 u82 82),Z4536,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5872,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2973,Z7061,Z2973,Z2973⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1141 118),Z4606,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2024 u101 101) u111 111),Z6008,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7141,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z321 u3 3),Z4078,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u25 Z1375 25),(R Z4900 u72 72),(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2201,(R (R Z6317 u37 37) u101 101),Z2201,Z2201⟩,⟨(R u125 Z3252 125),(R Z7326 u83 83),(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4238,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u32 Z1573 32),Z5144,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z6664,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3455,(R Z7594 u83 83),Z3455,Z3455⟩⟩,⟨⟨Z761,Z4411,Z761,Z761⟩,⟨(R Z1762 u114 114),Z5548,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2797,Z6872,Z2797,Z2797⟩,Z3704⟩⟩,⟨⟨⟨Z182,Z3943,Z182,Z182⟩,⟨(R (R Z1197 u83 83) u85 85),Z4654,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2058 112),Z6090,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3054,(R Z7181 u74 74),Z3054,Z3054⟩⟩,⟨⟨Z360,Z4111,Z360,Z360⟩,⟨(R u32 Z1425 32),Z4960,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z6394 u82 82),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3321,Z7395,Z3321,Z3321⟩⟩,⟨⟨Z648,Z4279,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5197,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2462 48),Z6742,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3505,(R (R Z7733 u37 37) u101 101),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4448,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1822,Z5704,Z1822,Z1822⟩,⟨(R Z2864 u54 54),(R (R Z6938 u37 37) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4006 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),Z4694,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2119,(R (R Z6140 u37 37) u101 101),Z2119,Z2119⟩,⟨(R u125 Z3134 125),(R (R Z7221 u74 74) u83 83),(R u125 Z3134 125),(R u125 Z3134 125)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4146,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1466,Z5061,Z1466,Z1466⟩,⟨Z2308,Z6542,Z2308,Z2308⟩,⟨Z3359,(R (R Z7465 u37 37) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z676,Z4320,Z676,Z676⟩,⟨(R u96 Z1645 96),Z5267,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2628,Z6773,Z2628,Z2628⟩,⟨Z3613,(R (R Z7799 u37 37) u101 101),Z3613,Z3613⟩⟩,⟨⟨Z999,Z4498,Z999,Z999⟩,⟨Z1863,Z5788,Z1863,Z1863⟩,⟨(R u113 Z2927 113),Z7020,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3820⟩⟩,⟨⟨⟨Z292,(R Z4042 u72 72),Z292,Z292⟩,⟨(R u25 Z1317 25),(R Z4734 u72 72),(R u25 Z1317 25),(R u25 Z1317 25)⟩,⟨Z2158,(R Z6223 u74 74),Z2158,Z2158⟩,⟨(R u125 (R u118 Z3189 118) 125),(R Z7293 u82 82),(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩⟩,⟨⟨Z557,Z4190,Z557,Z557⟩,⟨(R u32 Z1531 32),Z5095,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R Z7536 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z721,Z4370,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5368,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2679 u115 115),(R Z6812 u83 83),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3651⟩,⟨⟨(R u21 Z1050 21),Z4550,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u118 Z1966 118),Z5943,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2985,(R Z7069 u83 83),Z2985,Z2985⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3879,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u21 Z1151 21),Z4618,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6030,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z3031,(R (R Z7148 u37 37) u101 101),Z3031,Z3031⟩⟩,⟨⟨Z340,Z4086,Z340,Z340⟩,⟨(R (R Z1407 u83 83) u89 89),Z4915,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2206,Z6344,Z2206,Z2206⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7354 u37 37) u101 101),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z620,Z4250,Z620,Z620⟩,⟨(R u32 Z1578 32),Z5152,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R Z6714 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3463,(R Z7603 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z771,Z4422,Z771,Z771⟩,⟨(R (R Z1788 u3 3) u51 51),Z5583,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R Z2810 u51 51),Z6895,(R Z2810 u51 51),(R Z2810 u51 51)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z3974 u72 72),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1201,Z4663,Z1201,Z1201⟩,⟨(R u112 Z2070 112),(R Z6104 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3075,(R Z7195 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z377,Z4123,Z377,Z377⟩,⟨(R u32 Z1432 32),Z4984,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z6419 u37 37) u83 83) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3326,(R Z7408 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z654,Z4286,Z654,Z654⟩,⟨(R u32 Z1627 32),Z5217,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2478 112),(R Z6749 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3517,(R (R Z7744 u37 37) u101 101),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4458,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1840,Z5720,Z1840,Z1840⟩,⟨(R u118 Z2869 118),(R Z6967 u83 83),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3764⟩⟩,⟨⟨⟨Z257,(R Z4018 u72 72),Z257,Z257⟩,⟨(R u96 Z1245 96),Z4706,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2131,Z6155,Z2131,Z2131⟩,⟨(R u125 Z3150 125),(R Z7254 u74 74),(R u125 Z3150 125),(R u125 Z3150 125)⟩⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,⟨(R u25 (R u21 Z1477 21) 25),Z5065,(R u25 (R u21 Z1477 21) 25),(R u25 (R u21 Z1477 21) 25)⟩,⟨(R (R Z2319 u37 37) u61 61),(R (R Z6570 u37 37) u101 101),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3382,(R (R Z7495 u82 82) u83 83),Z3382,Z3382⟩⟩,⟨⟨Z680,Z4332,Z680,Z680⟩,⟨(R u96 Z1649 96),Z5304,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2648,(R (R Z6793 u82 82) u83 83),Z2648,Z2648⟩,⟨Z3617,(R (R Z7805 u37 37) u101 101),Z3617,Z3617⟩⟩,⟨⟨Z1015,Z4512,Z1015,Z1015⟩,⟨(R Z1869 u108 108),Z5849,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2946,(R (R (R Z7045 u37 37) u74 74) u101 101),Z2946,Z2946⟩,Z3825⟩⟩,⟨⟨⟨(R Z296 u72 72),Z4051,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z4745 u72 72),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2168,Z6260,Z2168,Z2168⟩,⟨(R u125 (R u118 Z3193 118) 125),Z7305,(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨(R Z563 u67 67),Z4203,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1535 32),Z5110,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R (R Z6614 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3427,(R (R (R Z7542 u37 37) u82 82) u101 101),Z3427,Z3427⟩⟩,⟨⟨Z736,Z4386,Z736,Z736⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 Z2776 118),Z6842,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3658⟩,⟨⟨(R u21 Z1057 21),Z4562,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u118 Z1970 118),Z5966,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2994 u114 114),(R (R Z7082 u82 82) u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨(R u21 Z1163 21),Z4630,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2038 48),Z6040,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3041,Z7159,Z3041,Z3041⟩⟩,⟨⟨(R (R Z348 u67 67) u72 72),Z4094,(R (R Z348 u67 67) u72 72),(R (R Z348 u67 67) u72 72)⟩,⟨(R Z1411 u83 83),Z4926,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2212,(R (R (R Z6372 u37 37) u82 82) u101 101),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7370 u37 37) u101 101),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z632,Z4259,Z632,Z632⟩,⟨(R u32 Z1582 32),Z5178,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),Z6725,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3488,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3488,Z3488⟩⟩,⟨⟨(R Z775 u111 111),Z4432,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R Z1812 u115 115),Z5603,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2823,(R (R (R Z6909 u37 37) u74 74) u101 101),Z2823,Z2823⟩,Z3733⟩⟩,⟨⟨⟨Z194,(R Z3982 u72 72),Z194,Z194⟩,⟨(R u32 Z1210 32),Z4674,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,Z6111,Z2084,Z2084⟩,⟨Z3082,(R (R Z7206 u74 74) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1446 96),Z5030,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R Z6426 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R (R Z7445 u37 37) u101 101),Z3333,Z3333⟩⟩,⟨⟨Z663,Z4294,Z663,Z663⟩,⟨(R u32 Z1633 32),Z5258,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2485 112),(R Z6758 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3524,(R (R Z7769 u37 37) u101 101),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4470,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1847,Z5744,Z1847,Z1847⟩,⟨Z2876,Z6997,Z2876,Z2876⟩,Z3771⟩⟩,⟨⟨⟨Z267,(R Z4026 u72 72),Z267,Z267⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z4718,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨Z2136,(R (R Z6180 u74 74) u82 82),Z2136,Z2136⟩,⟨(R u125 (R Z3156 u117 117) 125),(R (R (R Z7266 u37 37) u74 74) u101 101),(R u125 (R Z3156 u117 117) 125),(R u125 (R Z3156 u117 117) 125)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4164,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u125 Z1508 125),Z5069,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u125 Z2340 125),Z6577,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3393,(R Z7522 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z695,Z4342,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5312,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2671,(R Z6799 u82 82),Z2671,Z2671⟩,⟨Z3632,(R (R Z7815 u37 37) u101 101),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4526,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1942,Z5865,Z1942,Z1942⟩,⟨Z2965,(R Z7054 u82 82),Z2965,Z2965⟩,Z3829⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z4761 u72 72),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R (R Z2184 u74 74) u108 108),Z6284,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3211,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z568,Z4214,Z568,Z568⟩,⟨(R u96 Z1549 96),Z5127,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R Z6620 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3436,(R Z7549 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z740,Z4396,Z740,Z740⟩,⟨(R (R Z1736 u2 2) u50 50),Z5505,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6856 u37 37) u101 101),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3674⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4578,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R Z1998 u37 37),(R Z5980 u83 83),(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2999,(R Z7093 u82 82),Z2999,Z2999⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32893 ok32893)
