import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34523 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3285391) (lf 108862791794726) (lf 1204363)) (node (lf 11142112670088899641358) (lf 1117005968225271886) (lf 135248118464554) (lf 11142112670088899641358)) (node (lf 1695823) (lf 8855247897879028072492) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 1157533969039278148) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 734173610880778264) (lf 945838390623109142) (lf 113810124972175)) (node (lf 135801968320663) (lf 819734305474789392) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 9298122893429356281928) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117028513516011702) (lf 111059801817096) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 119309428007063) (lf 963859941058854942) (lf 1044919782924959770) (lf 119309428007063)) (node (lf 4228309039) (lf 8043492070646436053020) (lf 4228309039) (lf 4228309039)) (node (lf 14564368585) (lf 882794047046451212) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 891787501197901832) (lf 3514795) (lf 3514795))) (node (node (lf 1319069) (lf 95668451393582) (lf 1108000964973576228) (lf 1319069)) (node (lf 40136939708425) (lf 7527055295275178770462) (lf 40136939708425) (lf 40136939708425)) (node (lf 761889) (lf 141297579278362) (lf 761889) (lf 761889)) (node (lf 3350935) (lf 9529868302) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 13153894450) (lf 40134926016521)) (node (lf 7583703081) (lf 1080981569252753494) (lf 111058862293042) (lf 7583703081)) (node (lf 122609439694991) (lf 8855364991469339918380) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 1157559257941311558) (lf 1974385) (lf 1974385))) (node (node (lf 82209907356971112272592904) (lf 927831143637172248) (lf 909809593067323414) (lf 82209907356971112272592904)) (node (lf 8120639529) (lf 6346391613663047041048) (lf 8120639529) (lf 8120639529)) (node (lf 52232641470535) (lf 981897976920883278) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641238713) (lf 675614719083724808) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 120407194820755) (lf 900827139132686376) (lf 8560181047596826542106) (lf 120407194820755)) (node (lf 466977) (lf 7379508363183486566428) (lf 466977) (lf 466977)) (node (lf 67626072694811) (lf 882794047180668942) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326231) (lf 84671790792716) (lf 3326231) (lf 3326231))) (node (node (lf 100066833784994) (lf 1116999922052169780) (lf 1044926379994791974) (lf 100066833784994)) (node (lf 128107132035269) (lf 8043681222930297585694) (lf 128107132035269) (lf 128107132035269)) (node (lf 2900074) (lf 141300398063652) (lf 2900074) (lf 2900074)) (node (lf 3424585) (lf 693632416128122894) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13624369291) (lf 3383707) (lf 13154336836) (lf 13624369291)) (node (lf 64325255864371) (lf 138549404876924) (lf 1044942873877610564) (lf 64325255864371)) (node (lf 5436416017) (lf 7822239241346715402292) (lf 5436416017) (lf 5436416017)) (node (lf 135256306770130) (lf 141302814425192) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 115459056910483) (lf 774708756574732316) (lf 882787998524538902) (lf 115459056910483)) (node (lf 8254890011) (lf 7822194189957278826520) (lf 8254890011) (lf 8254890011)) (node (lf 135804250415255) (lf 1117024657439916144) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 1044909887320260616) (lf 2072701) (lf 2072701))) (node (node (lf 846764701413228684) (lf 810742501865848876) (lf 91267652698148) (lf 846764701413228684)) (node (lf 2105521) (lf 918820094346887196) (lf 2105521) (lf 2105521)) (node (lf 8389369947) (lf 344097) (lf 8389369947) (lf 8389369947)) (node (lf 3473695) (lf 76969169682444) (lf 3473695) (lf 3473695))) (node (node (lf 128104447402121) (lf 1116992774085738550) (lf 9076843010646034153510) (lf 128104447402121)) (node (lf 120410416455883) (lf 7895981175048344272936) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 1044926379994693665) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539279) (lf 10066673686) (lf 3539279) (lf 3539279)))) (node (node (node (lf 918828891648401546) (lf 878297594512916496) (lf 15838691436) (lf 918828891648401546)) (node (lf 65424767508519) (lf 8043483056850111528976) (lf 65424767508519) (lf 65424767508519)) (node (lf 185823237144659) (lf 900819989488533558) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117027414004367540) (lf 639585916293333000) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 100615985488019) (lf 756694358199435294) (lf 84665214205978) (lf 100615985488019)) (node (lf 8389107765) (lf 7600977376260437671960) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 1157540562082611208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138711704186634616894) (lf 882780298319052808) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076303) (lf 1116987276527599660) (lf 135247849472036) (lf 122606218076303)) (node (lf 116561655931074) (lf 7822176178857304195102) (lf 116561655931074) (lf 116561655931074)) (node (lf 8523604047) (lf 2105466) (lf 8523604047) (lf 8523604047)) (node (lf 3326251) (lf 882782497342373900) (lf 3326251) (lf 3326251))) (node (node (lf 33538124849165) (lf 109962102554696) (lf 107760327360554) (lf 33538124849165)) (node (lf 100344827939109294114947140) (lf 9298140890235679752232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941739) (lf 17247977514) (lf 1941739) (lf 1941739)) (node (lf 3375457) (lf 10335764506) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 134151559610406) (lf 1597587)) (node (lf 11745419407) (lf 963886881576763476) (lf 1044942872669356082) (lf 11745419407)) (node (lf 12322848423588720623630) (lf 7527091331768779194412) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1135039063399415980) (lf 1157552660737228868) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 747680004334469142) (lf 113811198828687)) (node (lf 1107986675685179542) (lf 5829873772398985314328) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 119311307530437) (lf 1080973870188331080) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393833) (lf 135249057988616) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7969822190145161576584) (lf 1116982328389730334) (lf 882790193923768346) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 711654511487467548) (lf 8523341871) (lf 8523341871)) (node (lf 14564270233) (lf 1157540562351046668) (lf 14564270233) (lf 14564270233)) (node (lf 3244303) (lf 8560235080896750436360) (lf 3244303) (lf 3244303))) (node (node (lf 29140078370853) (lf 900827139937992756) (lf 129750560243748) (lf 29140078370853)) (node (lf 99135164195684672269221896) (lf 6715425577628246376478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 663585) (lf 909811792090505242) (lf 663585) (lf 663585)) (node (lf 3473729) (lf 129751902421006) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110512261177481) (lf 3539321) (lf 15570108466) (lf 110512261177481)) (node (lf 11879702673) (lf 1080983768276009050) (lf 129750560243762) (lf 11879702673)) (node (lf 13893165199) (lf 954857687458938924) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 1157540566511796298) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 79724190736521) (lf 963859940656201752) (lf 1107967979624415254) (lf 79724190736521)) (node (lf 12416639129) (lf 7600770210677578252312) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 1080980467258097748) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812360888) (lf 7231817306008113594376) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 981871590655615122) (lf 954855490918711336) (lf 909811795312066586) (lf 981871590655615122)) (node (lf 1564857) (lf 8043591149838238384156) (lf 1564857) (lf 1564857)) (node (lf 104576584825608357357895706) (lf 1044913185855119374) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473689) (lf 9395650572) (lf 3473689) (lf 3473689))) (node (node (lf 57727112241189) (lf 107214464335924) (lf 7453367402570055188518) (lf 57727112241189)) (node (lf 128106595131529) (lf 8043735266125826129950) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 115454224138273) (lf 1990851) (lf 1990851)) (node (lf 3195211) (lf 78073513148430) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217707533) (lf 3506559) (lf 134153707094086) (lf 42334217707533)) (node (lf 11363464596172608782372) (lf 6198790635077291409424) (lf 9076743949046417866822) (lf 11363464596172608782372)) (node (lf 16174948559) (lf 7896107282434980642868) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 141303082860652) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832447000599) (lf 900809546141335580) (lf 9002902903167637831702) (lf 47832447000599)) (node (lf 8254906411) (lf 7379508360984463310872) (lf 8254906411) (lf 8254906411)) (node (lf 135804116164807) (lf 141300800765985) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 747672307753074696) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915351) (lf 900814494413422636) (lf 111055640805412) (lf 52228882915351)) (node (lf 1630403) (lf 9298113862040845713436) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 13154656324) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 1062926485121433612) (lf 3162407) (lf 3162407))) (node (node (lf 1044936280432255142) (lf 918844286085726280) (lf 108856349179946) (lf 1044936280432255142)) (node (lf 8043708269824413548682) (lf 7896026211044618059816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835670185) (lf 1157559255793827878) (lf 136904835670185) (lf 136904835670185)) (node (lf 3293523) (lf 111060741341206) (lf 3293523) (lf 3293523)))) (node (node (node (lf 25840603766799) (lf 900827137522073616) (lf 6125012669280108625942) (lf 25840603766799)) (node (lf 65424633258023) (lf 6420178585559972954128) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211795902611) (lf 918834387998048310) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827109511255) (lf 7305550239107557474312) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 819742003801809042) (lf 783715955963707422) (lf 84670582915098) (lf 819742003801809042)) (node (lf 12685058221) (lf 954846692342661144) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 88519813840904) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 882780298319118344) (lf 1056895) (lf 1056895))) (node (node (lf 122608365592727) (lf 819750800632234030) (lf 1062957271447273508) (lf 122608365592727)) (node (lf 1468220762757857351) (lf 6420241643651337650206) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070927) (lf 882787994900373526) (lf 14967070927) (lf 14967070927)) (node (lf 3522861) (lf 76974001635340) (lf 3522861) (lf 3522861))) (node (node (lf 130304007577741) (lf 954875284275494988) (lf 108859839004714) (lf 130304007577741)) (node (lf 130306155323595) (lf 1116985075021316136) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722712141) (lf 108856349179937) (lf 62129722712141) (lf 62129722712141)) (node (lf 3490145) (lf 13153894436) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 565257) (lf 3178869) (lf 13153894442) (lf 565257)) (node (lf 3288719405) (lf 1080980471888609364) (lf 909835981346619442) (lf 3288719405)) (node (lf 114912858300559) (lf 7527172396562072010796) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175161551) (lf 1157560357318737988) (lf 16175161551) (lf 16175161551))) (node (node (lf 927837191354318991) (lf 810737553325326360) (lf 7748380190965030502422) (lf 927837191354318991)) (node (lf 3825655861) (lf 7379400274593406222360) (lf 3825655861) (lf 3825655861)) (node (lf 1098997070630109380) (lf 9298113888429124780108) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643749955257345633878072) (lf 6124994647185017716744) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50029859676187) (lf 878296496611885096) (lf 1107970178647736346) (lf 50029859676187)) (node (lf 12819226783) (lf 8043537106642709839900) (lf 12819226783) (lf 12819226783)) (node (lf 51133398278219) (lf 1157559254048997388) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408145) (lf 1044909888528777224) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 954862087988478004) (lf 882796790993469478) (lf 1368103)) (node (lf 119310502125765) (lf 7896017198347805163550) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105567) (lf 88521021800474) (lf 2105567) (lf 2105567)) (node (lf 3178821) (lf 675618012786769934) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109962438246537) (lf 3375485) (lf 999474) (lf 109962438246537)) (node (lf 16174686381) (lf 1117024659922944112) (lf 7748524331441874059332) (lf 16174686381)) (node (lf 5436465229) (lf 9298276000423524368428) (lf 5436465229) (lf 5436465229)) (node (lf 16175177937) (lf 1157559258209747018) (lf 16175177937) (lf 16175177937))) (node (node (lf 114908697043081) (lf 1080953530968047640) (lf 909809593067388950) (lf 114908697043081)) (node (lf 16711622837) (lf 711652312464211992) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151174) (lf 1080981566769725526) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827377979483) (lf 9076491713382424199176) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478020867438799962124) (lf 981877088682983464) (lf 1044919784133427226) (lf 10478020867438799962124)) (node (lf 1548473) (lf 7822239228152575868956) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 1157559254183215118) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 129751768203276) (lf 3391773) (lf 3391773))) (node (node (lf 57727112241161) (lf 927841589735833654) (lf 882796794617561126) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 9298140884738121613342) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 141303082745892) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 1098956382189010958) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112709673787531) (lf 734172510832263184) (lf 13556990026) (lf 112709673787531)) (node (lf 12617973941) (lf 8043465042451602014224) (lf 1107994368172539974) (lf 12617973941)) (node (lf 14027432081) (lf 7896125296833490157620) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028083) (lf 630578717038575624) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256777044239291973655) (lf 954852741669879836) (lf 9002920917566147346454) (lf 10256777044239291973655)) (node (lf 8254742555) (lf 810731504266543128) (lf 8254742555) (lf 8254742555)) (node (lf 122609976533143) (lf 1157503178686709768) (lf 122609976533143) (lf 122609976533143)) (node (lf 114852675792886373586534460) (lf 7453232278088559411208) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86441664234464075638292494) (lf 927836092177694764) (lf 135247849406500) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 9298140883638609985564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 17248698450) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 8707610877302113878028) (lf 3326247) (lf 3326247))) (node (node (lf 1044936280432255112) (lf 954873085252239432) (lf 129749620244522) (lf 1044936280432255112)) (node (lf 1679437) (lf 8855337967672552390696) (lf 1679437) (lf 1679437)) (node (lf 136355079848104) (lf 141300532297770) (lf 136355079848104) (lf 136355079848104)) (node (lf 3359063) (lf 135249997512726) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1215997190170869775) (lf 954870333050617872) (lf 9002704744784033169430) (lf 1215997190170869775)) (node (lf 65424633159703) (lf 7822131135164449013776) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361344659) (lf 9298239977124063477814) (lf 133605361344659) (lf 133605361344659)) (node (lf 1684415537923153974) (lf 82472499068936) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1253401) (lf 819744752982736926) (lf 7748380193164053757978) (lf 1253401)) (node (lf 16980091053) (lf 6346391615862070296604) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 9396297740) (lf 5973385241) (lf 5973385241)) (node (lf 2105597) (lf 1044909887320375304) (lf 2105597) (lf 2105597))) (node (node (lf 8191210140627843104910) (lf 927837191689322542) (lf 1062958370958917668) (lf 8191210140627843104910)) (node (lf 118211393167559) (lf 7600833264370896437278) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 1157540563022135318) (lf 14966972575) (lf 14966972575)) (node (lf 3522863) (lf 882782500966400012) (lf 3522863) (lf 3522863))) (node (node (lf 129754184654988) (lf 981896882039767116) (lf 111058862293034) (lf 129754184654988)) (node (lf 130305886871693) (lf 9297942734051098345516) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 141301337702450) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195235) (lf 15570108452) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1122313) (lf 3252619) (lf 15838576682) (lf 1122313)) (node (lf 3288703017) (lf 1135023667417153620) (lf 1107994367903711282) (lf 3288703017)) (node (lf 122609439695047) (lf 8855355984270085161004) (lf 122609439695047) (lf 122609439695047)) (node (lf 16108044462) (lf 1157540566243360838) (lf 16108044462) (lf 16108044462))) (node (node (lf 26939175854089) (lf 900809545872900120) (lf 747680009703178262) (lf 26939175854089)) (node (lf 3825639465) (lf 7895909108658213191704) (lf 3825639465) (lf 3825639465)) (node (lf 134154915848388) (lf 1080976069211586636) (lf 134154915848388) (lf 134154915848388)) (node (lf 136905775456473) (lf 7305586267904576503816) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421711769739) (lf 878300894658461736) (lf 9076680874462378754074) (lf 87421711769739)) (node (lf 516129) (lf 8043555121041219354652) (lf 516129) (lf 516129)) (node (lf 67626341195859) (lf 78073982910478) (lf 67626341195859) (lf 67626341195859)) (node (lf 3522833) (lf 639588115316588556) (lf 3522833) (lf 3522833))) (node (node (lf 161631833489447) (lf 981883685752750132) (lf 1107976775717437478) (lf 161631833489447)) (node (lf 114912455614601) (lf 7822239229252087496734) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777825) (lf 17247322148) (lf 1777825) (lf 1777825)) (node (lf 3260743) (lf 9076473702282449567758) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10403029131) (lf 3473789) (lf 127556503011396) (lf 10403029131)) (node (lf 3691421747) (lf 131954482593904) (lf 909834885056249924) (lf 3691421747)) (node (lf 5436448841) (lf 9298077843139431333934) (lf 5436448841) (lf 5436448841)) (node (lf 9445818463007429755056) (lf 1157560358258262098) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7674638256168252833928) (lf 89620399243288) (lf 82471559774230) (lf 7674638256168252833928)) (node (lf 4094058539) (lf 6641602569237720039448) (lf 4094058539) (lf 4094058539)) (node (lf 135804250415315) (lf 9298276025712291807322) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523833451) (lf 74770146426888) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478164998020239958028) (lf 1134999476013858856) (lf 91262283989028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 900805695837372444) (lf 1515697) (lf 1515697)) (node (lf 122060489179290) (lf 17248239642) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522845) (lf 693631311247785996) (lf 3522845) (lf 3522845))) (node (node (lf 89464347826477860678582308) (lf 963877534855512118) (lf 7748542329347709157414) (lf 89464347826477860678582308)) (node (lf 12175328519692063703115) (lf 1134993975972691998) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 66527500509225) (lf 10805526564) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539277) (lf 9076842997451894620174) (lf 3539277) (lf 3539277)))) (node (node (node (lf 112711552868493) (lf 756694357259911184) (lf 134155988795496) (lf 112711552868493)) (node (lf 16376103093) (lf 7379400270195359711248) (lf 1108000965242306642) (lf 16376103093)) (node (lf 8855378520966094717072) (lf 1080962875072053300) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641074869) (lf 8559919828922833928200) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118207768879251) (lf 981891931620196380) (lf 945838393307840534) (lf 118207768879251)) (node (lf 499741) (lf 819738703521300504) (lf 499741) (lf 499741)) (node (lf 8191327264458147414166) (lf 747672307484598280) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468896956) (lf 9002758780282980319240) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 87421577519247) (lf 963877534184423468) (lf 111055640870948) (lf 87421577519247)) (node (lf 1459212463857270853) (lf 1134992876461064220) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 17248977012) (lf 6376087583) (lf 6376087583)) (node (lf 3522857) (lf 909804095509184524) (lf 3522857) (lf 3522857))) (node (node (lf 24741897609229) (lf 981894683016511560) (lf 945863679390810154) (lf 24741897609229)) (node (lf 42336231399437) (lf 7896125290236420390952) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742763) (lf 141303082745898) (lf 7315742763) (lf 7315742763)) (node (lf 3359067) (lf 10335174682) (lf 3359067) (lf 3359067)))) (node (node (node (lf 87420906365067) (lf 1134996725959720976) (lf 82466190950422) (lf 87420906365067)) (node (lf 135802102669479) (lf 6641602564839673528336) (lf 135802102669479) (lf 135802102669479)) (node (lf 8929206032956583854226) (lf 7600977402648716738632) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905775308983) (lf 9127149576) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210760) (lf 918841536971112478) (lf 882790193923702810) (lf 84628054252200188107210760)) (node (lf 516151) (lf 7526983236581629083676) (lf 516151) (lf 516151)) (node (lf 14564384981) (lf 76968230133772) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 8707745983091911983112) (lf 3350935) (lf 3350935))) (node (node (lf 270365) (lf 981891932828155950) (lf 1044946171204288548) (lf 270365)) (node (lf 117661570228418) (lf 8855211861385427648542) (lf 117661570228418) (lf 117661570228418)) (node (lf 778273) (lf 1157560354231730198) (lf 778273) (lf 778273)) (node (lf 3391797) (lf 82472901722126) (lf 3391797) (lf 3391797))) (node (node (lf 1433647) (lf 954876381639639118) (lf 1108013059601661994) (lf 1433647)) (node (lf 936861435992506508) (lf 7600869300864496861228) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104396091627) (lf 10805526578) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342691) (lf 999460) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 1335435) (lf 3375473) (lf 111061815083046) (lf 1335435)) (node (lf 11879702671) (lf 1135020366734786638) (lf 891820483057057842) (lf 11879702671)) (node (lf 52232104534087) (lf 9150395803058917769260) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057627309) (lf 1157536168062566468) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198713999) (lf 878288798956634136) (lf 1044917583901655062) (lf 113811198713999)) (node (lf 855785096552431766) (lf 9298239956233342550032) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12544200349672429731908) (lf 9298140907827865796680) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136356019486902) (lf 115457848393736) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 828750302635278472) (lf 981874339568369694) (lf 1062934181702877210) (lf 828750302635278472)) (node (lf 4228309023) (lf 8855148809891132719132) (lf 4228309023) (lf 4228309023)) (node (lf 16711885013) (lf 1157532865769537548) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 8560199052099731406856) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 819754099167117364) (lf 115456908869668) (lf 1319065)) (node (lf 57729259986953) (lf 7822203200455068467230) (lf 57729259986953) (lf 57729259986953)) (node (lf 1056857) (lf 88521021210650) (lf 1056857) (lf 1056857)) (node (lf 3375425) (lf 107761669537806) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 13288128562) (lf 40134926082057)) (node (lf 7583703057) (lf 1117010366271782998) (lf 1108000964973576242) (lf 7583703057)) (node (lf 13893197967) (lf 9298086849239174463532) (lf 13893197967) (lf 13893197967)) (node (lf 62129722695729) (lf 1157560357452955718) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072140) (lf 927848735823216664) (lf 945838390623158294) (lf 82209907429036952849072140)) (node (lf 8120639513) (lf 6420178589958019465240) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907539) (lf 1080977168723214414) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641107641) (lf 693629111821877256) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120407194820747) (lf 918826693899681832) (lf 9076689881661633511450) (lf 120407194820747)) (node (lf 401441) (lf 7527082315773431414812) (lf 401441) (lf 401441)) (node (lf 67626072629275) (lf 1157532865903755278) (lf 67626072629275) (lf 67626072629275)) (node (lf 3375385) (lf 9395535884) (lf 3375385) (lf 3375385))) (node (node (lf 100067236438178) (lf 1135006073083625524) (lf 1098969576328544294) (lf 100067236438178)) (node (lf 114912455598217) (lf 8043699237328807100446) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 108856349065249) (lf 1990891) (lf 1990891)) (node (lf 3457353) (lf 78068144439310) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1155085) (lf 3408255) (lf 111063962566726) (lf 1155085)) (node (lf 33538661834789) (lf 138551552360572) (lf 1107993268660912196) (lf 33538661834789)) (node (lf 7583965201) (lf 7896026217641687826484) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 1157559260491448428) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 783715955829489692) (lf 7748524306153106620438) (lf 1237015)) (node (lf 4228276267) (lf 8855211858086892765208) (lf 4228276267) (lf 4228276267)) (node (lf 122609976631495) (lf 1135039055949430896) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084845) (lf 1062924286098178056) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103364831715468) (lf 878300894926897196) (lf 3355787300) (lf 103364831715468)) (node (lf 2105505) (lf 8043708243428550230044) (lf 2105505) (lf 2105505)) (node (lf 6241869853) (lf 1318962) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 882782497342259212) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289417) (lf 1135007172595253302) (lf 9076897053841562697766) (lf 128104984289417)) (node (lf 129207314784459) (lf 774711503340535848) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803273) (lf 1157552658723962918) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195219) (lf 10066739222) (lf 3195219) (lf 3195219)))) (node (node (node (lf 918828892453707914) (lf 810737552788455440) (lf 135256305746036) (lf 918828892453707914)) (node (lf 34638307680295) (lf 702640715162943504) (lf 34638307680295) (lf 34638307680295)) (node (lf 185823505580115) (lf 7600977392753112088630) (lf 185823505580115) (lf 185823505580115)) (node (lf 1135041812513849524) (lf 6124958618387998687240) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118208171532435) (lf 878294296917508126) (lf 84665751076890) (lf 118208171532435)) (node (lf 4094009373) (lf 7822338305145354944536) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 1044909887320236040) (lf 1777753) (lf 1777753)) (node (lf 14093889002893577273406) (lf 1044909887320309768) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 122608365592731) (lf 1135001675037114412) (lf 8187691044) (lf 122608365592731)) (node (lf 116561924366530) (lf 7895963155152276619294) (lf 116561924366530) (lf 116561924366530)) (node (lf 6375989279) (lf 141297310793750) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 909804095509250060) (lf 3391789) (lf 3391789))) (node (node (lf 59926403915789) (lf 109964250038344) (lf 909835981346619434) (lf 59926403915789)) (node (lf 100344237589254090412032012) (lf 981877086199955496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 107756703334433) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 11140382756) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 106663500726410) (lf 3482023) (lf 135251071254566) (lf 106663500726410)) (node (lf 12819226767) (lf 981901277938794580) (lf 1098986069003108402) (lf 12819226767)) (node (lf 12322848423588720590862) (lf 7822239236948668891180) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1080994218401956012) (lf 1157554859760517188) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 783713206245908618) (lf 878296495538143256) (lf 747680004871340054) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 6198808653873847435288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771155) (lf 9298276015816687157320) (lf 134704738771155) (lf 134704738771155)) (node (lf 113643749955258445950943320) (lf 9127804936) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 972878685320454280) (lf 1134996726899245086) (lf 891797393312727066) (lf 972878685320454280)) (node (lf 8523341855) (lf 7379454319987958022172) (lf 8523341855) (lf 8523341855)) (node (lf 16711884953) (lf 1157552656979132428) (lf 16711884953) (lf 16711884953)) (node (lf 3260687) (lf 8707908112678497615880) (lf 3260687) (lf 3260687))) (node (node (lf 3020234789) (lf 918833290969448500) (lf 134148606820388) (lf 3020234789)) (node (lf 99135754527527676485877768) (lf 7379508364282998194206) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 106390194915959185433296928) (lf 1157536165243994138) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506497) (lf 9530458126) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 15838576690) (lf 110512261243017)) (node (lf 16174686383) (lf 1135026963804553306) (lf 1108019656671526962) (lf 16174686383)) (node (lf 14966972559) (lf 8855401020266358947884) (lf 14966972559) (lf 14966972559)) (node (lf 13577380161131920359472) (lf 1157552661139882058) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 114908697059469) (lf 963877532842246168) (lf 82471559708694) (lf 114908697059469)) (node (lf 16711622839) (lf 8043492068447412797464) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 9298140915524447191126) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445854497302812229816) (lf 7305604282303086018568) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981871590655615114) (lf 954870334661230632) (lf 9076743924857162055706) (lf 981871590655615114)) (node (lf 1564849) (lf 810733703289798684) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 1157552657113350158) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490073) (lf 107761535320076) (lf 3490073) (lf 3490073))) (node (node (lf 26940786663433) (lf 900819991971561526) (lf 7748515307749944885286) (lf 26940786663433)) (node (lf 128107668906121) (lf 8043744273325080887326) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990819) (lf 141301337702436) (lf 1990819) (lf 1990819)) (node (lf 3244363) (lf 1062927584633110542) (lf 3244363) (lf 3244363)))) (node (node (node (lf 42334217805837) (lf 3539327) (lf 135253218738246) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 6346364587667236257808) (lf 945864781586907206) (lf 93091568025198314593337380)) (node (lf 14027448465) (lf 8855337974269622157364) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 141303619731572) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 918823944650850332) (lf 9076689879462610255894) (lf 47832447049751)) (node (lf 3422904347) (lf 7527082313574408159256) (lf 3422904347) (lf 3422904347)) (node (lf 118211661586583) (lf 141303082745889) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672658419772) (lf 747672308289945608) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915343) (lf 900827139401121836) (lf 115454224187428) (lf 52228882915343)) (node (lf 1663171) (lf 954848891365916700) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 17248600134) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 76974001520652) (lf 3211559) (lf 3211559))) (node (node (lf 1044931881915957384) (lf 918844288233209928) (lf 111055640870954) (lf 1044931881915957384)) (node (lf 8634004080183119200394) (lf 819747499614322728) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136355549880520) (lf 141298385240102) (lf 136355549880520) (lf 136355549880520)) (node (lf 3342675) (lf 115458787917846) (lf 3342675) (lf 3342675)))) (node (node (node (lf 43432789811215) (lf 918823943845543952) (lf 693636808805924886) (lf 43432789811215)) (node (lf 65424633258007) (lf 6641539514444890226704) (lf 65424633258007) (lf 65424633258007)) (node (lf 133605361361107) (lf 7896161326730020814902) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827109511223) (lf 8559928836122088685576) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963857191877664914) (lf 878297595452440606) (lf 747682203357724698) (lf 963857191877664914)) (node (lf 12685058205) (lf 1080947481909264408) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 141296371974152) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 891787497708077064) (lf 1056893) (lf 1056893))) (node (node (lf 7010483411371519295630) (lf 900815593925050414) (lf 107760327360548) (lf 7010483411371519295630)) (node (lf 179225630408775) (lf 6641602572536254922782) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967070879) (lf 891795194289332246) (lf 14967070879) (lf 14967070879)) (node (lf 3359023) (lf 7748515293456293724172) (lf 3359023) (lf 3359023))) (node (node (lf 130304812884109) (lf 963882481382768716) (lf 945866977925742634) (lf 130304812884109)) (node (lf 114912724082829) (lf 6641611587432091074604) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 141300532297778) (lf 68727060930637) (lf 68727060930637)) (node (lf 3514795) (lf 13288128548) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 303117) (lf 3277173) (lf 13288128554) (lf 303117)) (node (lf 3288719401) (lf 1117009266760155220) (lf 945864778902454322) (lf 3288719401)) (node (lf 14027448519) (lf 900814491930394668) (lf 14027448519) (lf 14027448519)) (node (lf 16174932143) (lf 141300398506052) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837191354310794) (lf 878300893584719896) (lf 8560036930209727168534) (lf 927837191354310794)) (node (lf 3825655849) (lf 7526974227183351070744) (lf 3825655849) (lf 3825655849)) (node (lf 118761551708356) (lf 954875279644983372) (lf 118761551708356) (lf 118761551708356)) (node (lf 136905775554793) (lf 675614713715015688) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 783718705078321192) (lf 84670583029786) (lf 6107144219)) (node (lf 105015575691422) (lf 756690507761254428) (lf 105015575691422) (lf 105015575691422)) (node (lf 67626206978131) (lf 1157560353560641548) (lf 67626206978131) (lf 67626206978131)) (node (lf 3440913) (lf 1098953084057321480) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 954870335466537012) (lf 909818389160345638) (lf 30239724216359)) (node (lf 128106595147973) (lf 8043591150937750011934) (lf 128106595147973) (lf 128106595147973)) (node (lf 1826977) (lf 141297579933722) (lf 1826977) (lf 1826977)) (node (lf 3293509) (lf 7748308128972945932302) (lf 3293509) (lf 3293509)))) (node (node (node (lf 109962438312073) (lf 3391869) (lf 108864805060676) (lf 109962438312073)) (node (lf 11879653521) (lf 1135039058432458864) (lf 8560181070686570725444) (lf 11879653521)) (node (lf 5436465225) (lf 1116987274044571692) (lf 5436465225) (lf 5436465225)) (node (lf 16175177905) (lf 1157560357721391178) (lf 16175177905) (lf 16175177905))) (node (node (lf 7674566190327676371080) (lf 1116982327987077144) (lf 945838390623223830) (lf 7674566190327676371080)) (node (lf 12416524441) (lf 6346436649659320827928) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038939215151126) (lf 1135024762298269782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523849851) (lf 693629117593239560) (lf 8523849851) (lf 8523849851))) (node (node (lf 10478164982626875817996) (lf 981891932425502760) (lf 1062934182642941978) (lf 10478164982626875817996)) (node (lf 1548465) (lf 8043600157037493141532) (lf 1548465) (lf 1548465)) (node (lf 122060489244874) (lf 1157560353694859278) (lf 122060489244874) (lf 122060489244874)) (node (lf 3440925) (lf 9396240396) (lf 3440925) (lf 3440925))) (node (node (lf 57727112224777) (lf 927848737836482614) (lf 7748524314949199642662) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 981871588641816606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 135247849357345) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440973) (lf 1107963581577969678) (lf 3440973) (lf 3440973)))) (node (node (node (lf 112710479093899) (lf 878287698908119056) (lf 129756465823826) (lf 112710479093899)) (node (lf 134153036562613) (lf 9297843639466133225488) (lf 945866980610162762) (lf 134153036562613)) (node (lf 16174948553) (lf 918833288486420532) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576213) (lf 6124949611188743929864) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1252047979033116695) (lf 954870333855924252) (lf 9076707893861119770646) (lf 1252047979033116695)) (node (lf 1548349) (lf 7527091320773662916632) (lf 1548349) (lf 1548349)) (node (lf 135804653068439) (lf 10805641224) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664527037) (lf 7748380183268449107976) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798358) (lf 954857689941966892) (lf 8187625508) (lf 86441664369572614550798358)) (node (lf 5167980613) (lf 981870489130188828) (lf 5167980613) (lf 5167980613)) (node (lf 6376087639) (lf 17248878696) (lf 6376087639) (lf 6376087639)) (node (lf 3375401) (lf 76969169731596) (lf 3375401) (lf 3375401))) (node (node (lf 3154485291) (lf 963880282359513160) (lf 134148203626538) (lf 3154485291)) (node (lf 44535388921925) (lf 9298059825442386935848) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 141300800765994) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 10067329046) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1216014782356914191) (lf 963859940119330832) (lf 9076491721079005593622) (lf 1216014782356914191)) (node (lf 93696104730989123407855638) (lf 7895918111459421437968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929206034056162730178) (lf 1080963974583681078) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1684412239320891446) (lf 84671522357256) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10330428900450345598984) (lf 900809546275553310) (lf 9076545766473557393434) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 6420178592157042720796) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 17248124940) (lf 8120901705) (lf 8120901705)) (node (lf 2105593) (lf 1107960283043086344) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843072142) (lf 954858789453594670) (lf 1107994367903711268) (lf 8191210140627843072142)) (node (lf 963883583378350274) (lf 7822194193255813709854) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778333) (lf 1157552657650221078) (lf 778333) (lf 778333)) (node (lf 3195187) (lf 8707754992490189996044) (lf 3195187) (lf 3195187))) (node (node (lf 1062952877965025420) (lf 1080976071694614604) (lf 1098993765584617514) (lf 1062952877965025420)) (node (lf 130306155323533) (lf 6715425585324827770924) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788193594314408012) (lf 141303082745906) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3228003) (lf 15838576676) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1677860873) (lf 3277175) (lf 16375513130) (lf 1677860873)) (node (lf 3288702993) (lf 116559172321364) (lf 108859839004722) (lf 3288702993)) (node (lf 13893198023) (lf 9150503889449974857772) (lf 13893198023) (lf 13893198023)) (node (lf 131957100495022) (lf 1157552660871446598) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 26939175837705) (lf 900827138058944536) (lf 82466727870486) (lf 26939175837705)) (node (lf 3825639449) (lf 8043483061248158040088) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 9298276018015710412876) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 8559964864919107715080) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 120407194837147) (lf 819747502097350696) (lf 882790197547794458) (lf 120407194837147)) (node (lf 499761) (lf 9297933718055750565916) (lf 499761) (lf 499761)) (node (lf 67626341195851) (lf 141296773922830) (lf 67626341195851) (lf 67626341195851)) (node (lf 3211543) (lf 639588115719241740) (lf 3211543) (lf 3211543))) (node (node (lf 161631833538599) (lf 981891933230809140) (lf 91267652730918) (lf 161631833538599)) (node (lf 128107668906183) (lf 8043600158137004769310) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105553) (lf 3355738145) (lf 2105553) (lf 2105553)) (node (lf 3293511) (lf 675618017618608142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13624254603) (lf 3506557) (lf 129755526299716) (lf 13624254603)) (node (lf 168228903354419) (lf 1135043456478969976) (lf 9076743947946906239044) (lf 168228903354419)) (node (lf 7583965261) (lf 9298239972726016966702) (lf 7583965261) (lf 7583965261)) (node (lf 16577896691) (lf 115456908869665) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403111059) (lf 734173611149213724) (lf 7305793441184017317910) (lf 10403111059)) (node (lf 4094058523) (lf 6715389545532692463640) (lf 4094058523) (lf 4094058523)) (node (lf 119311441748119) (lf 1117012562812010586) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523833435) (lf 882780298319003656) (lf 8523833435) (lf 8523833435))) (node (node (lf 103914386186381) (lf 92369916510248) (lf 91262820859940) (lf 103914386186381)) (node (lf 1515681) (lf 7822338307344378200092) (lf 1515681) (lf 1515681)) (node (lf 120410617757850) (lf 1318948) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359007) (lf 693631311784656908) (lf 3359007) (lf 3359007))) (node (node (lf 89464347826477860678582280) (lf 981884785264377910) (lf 909818392381833254) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 6641602578033813061672) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361844068098120) (lf 17247977508) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3408207) (lf 1107963581846962190) (lf 3408207) (lf 3408207)))) (node (node (node (lf 112711552966797) (lf 774708755769425936) (lf 135255500439656) (lf 112711552966797)) (node (lf 134153036562613) (lf 7600761199080276983824) (lf 1108019656939978868) (lf 134153036562613)) (node (lf 1728595) (lf 1135006070600597556) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 8707493781512778776584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100615985504407) (lf 1080953531236483100) (lf 9076843001849941131286) (lf 100615985504407)) (node (lf 1024061) (lf 7527172385566955733016) (lf 1024061) (lf 1024061)) (node (lf 9076798002144061571222) (lf 74775448141832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754468831420) (lf 9076545756577952743432) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 105014032031895) (lf 981879287706239020) (lf 115454224252964) (lf 105014032031895)) (node (lf 117111747322053) (lf 6420223629252828135454) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 16509747233) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 945832893065019404) (lf 3195179) (lf 3195179))) (node (node (lf 59926403964965) (lf 1080973872671359048) (lf 1044942872669356074) (lf 59926403964965)) (node (lf 59929625469003) (lf 918826691416653864) (lf 59929625469003) (lf 59929625469003)) (node (lf 8255266891) (lf 141303619682346) (lf 8255266891) (lf 8255266891)) (node (lf 3391835) (lf 108861986488346) (lf 3391835) (lf 3391835)))) (node (node (node (lf 96216999387275) (lf 89619862372368) (lf 82466727821334) (lf 96216999387275)) (node (lf 135802102669463) (lf 7527046280379342618640) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929206034056095482002) (lf 8855355999663247949896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 135805995245751) (lf 9127215112) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028833030774792) (lf 927831144039825438) (lf 891797393312661530) (lf 10330573028833030774792)) (node (lf 516143) (lf 7600770212876601507868) (lf 516143) (lf 516143)) (node (lf 14564384969) (lf 88520081571852) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 9076680864566774104072) (lf 3416479) (lf 3416479))) (node (node (lf 270361) (lf 1080959579020197934) (lf 1062960569982205988) (lf 270361)) (node (lf 1646665) (lf 9297933719155262193694) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 84664811528218) (lf 761945) (lf 761945)) (node (lf 3424565) (lf 9529753614) (lf 3424565) (lf 3424565))) (node (node (lf 34637770743847) (lf 963883580894396494) (lf 127551536955434) (lf 34637770743847)) (node (lf 1062963875027697804) (lf 7822230229749414133804) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057873101) (lf 17247977522) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178857) (lf 11140415526) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 1597579) (lf 3408241) (lf 115459861659686) (lf 1597579)) (node (lf 105015105872015) (lf 113260637438030) (lf 909834881834975282) (lf 105015105872015)) (node (lf 43435743043599) (lf 810742499382820908) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127393965) (lf 945863679390810145) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 96217938911371) (lf 756694357796782104) (lf 1107967979624366102) (lf 96217938911371)) (node (lf 1107989974287311014) (lf 1080943083862753296) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230546) (lf 981894678385999944) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 135805928128694) (lf 127552476479496) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 972865490711134344) (lf 981891931754414110) (lf 1107970178647670810) (lf 972865490711134344)) (node (lf 8523341879) (lf 9150296715071022415900) (lf 8523341879) (lf 8523341879)) (node (lf 14564368537) (lf 891789696731193356) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 8707773004689676255240) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 878301994975412276) (lf 1108013059601661988) (lf 1319057)) (node (lf 57730333745221) (lf 8043564129339985739806) (lf 57730333745221) (lf 57730333745221)) (node (lf 729121) (lf 141297579343898) (lf 729121) (lf 729121)) (node (lf 3408193) (lf 111060204470286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 13556596786) (lf 92919001391241)) (node (lf 11879702701) (lf 1135024764781297750) (lf 115456908869682) (lf 11879702701)) (node (lf 14966972615) (lf 927836089694666796) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132188991568) (lf 141300532723782) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 82209907429036952849072136) (lf 954852741401444376) (lf 1044917583901704214) (lf 82209907429036952849072136)) (node (lf 12416639157) (lf 6641539518842936737816) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 1135020364251758670) (lf 65426781003847) (lf 65426781003847)) (node (lf 136904835801273) (lf 6125012661583527231496) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 711654513434574986) (lf 918841537642201128) (lf 891797396802551834) (lf 711654513434574986)) (node (lf 96718788214909369626001440) (lf 7822230220953321111580) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 104576584825608357357961290) (lf 891790796242821134) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3408153) (lf 91268860657676) (lf 3408153) (lf 3408153))) (node (node (lf 1384489) (lf 1135014320561684532) (lf 1107976775717503014) (lf 1384489)) (node (lf 128107668906181) (lf 8043708244528061857822) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 141300532297764) (lf 1925315) (lf 1925315)) (node (lf 3490121) (lf 1062927584633061390) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957921293) (lf 3441023) (lf 115462009143366) (lf 24740957921293)) (node (lf 64325524299827) (lf 5756068777307456864272) (lf 7748542346939895201862) (lf 64325524299827)) (node (lf 14027448525) (lf 819754096684089396) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 1157560360003092588) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30238650343447) (lf 810737553593761820) (lf 8560181045397803286550) (lf 30238650343447)) (node (lf 4228276251) (lf 774702707247513624) (lf 4228276251) (lf 4228276251)) (node (lf 135804653068499) (lf 1135043453995942008) (lf 135804653068499) (lf 135804653068499)) (node (lf 68727732019293) (lf 1107960283042971656) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1302559) (lf 819749701120606252) (lf 107756703268900) (lf 1302559)) (node (lf 9445588753034933305504) (lf 7896161312436369653788) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820749) (lf 2105394) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 891789696731217932) (lf 3522847) (lf 3522847))) (node (node (lf 128105521160329) (lf 100066497904694) (lf 1107976775986495526) (lf 128105521160329)) (node (lf 129207314800843) (lf 7896017203845363302440) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803241) (lf 1062940778772611105) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227987) (lf 107762206408726) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918828892453732493) (lf 819744752043212816) (lf 16375562356) (lf 918828892453732493)) (node (lf 34638307680279) (lf 6198817656675055681552) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823505596499) (lf 7822338321638029361206) (lf 185823505596499) (lf 185823505596499)) (node (lf 1135043461982617780) (lf 639585917232857096) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 118209782145171) (lf 774708756708950046) (lf 909811792090529818) (lf 118209782145171)) (node (lf 8389107757) (lf 918817895323631640) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 1157552656710696968) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893308837950) (lf 1107960283043020808) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 105014031999119) (lf 94568939765804) (lf 891820483057057828) (lf 105014031999119)) (node (lf 1630279) (lf 8043537107742221467678) (lf 1630279) (lf 1630279)) (node (lf 8523603999) (lf 1157516373765963798) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 1062926485121548300) (lf 3457325) (lf 3457325))) (node (node (lf 90673421238059478307651596) (lf 927853684363739212) (lf 945864778902454314) (lf 90673421238059478307651596)) (node (lf 100344827939109294114897932) (lf 9298239969427482083368) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925323) (lf 107762944606258) (lf 1925323) (lf 1925323)) (node (lf 3440993) (lf 344100) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 106505) (lf 3506545) (lf 11141070886) (lf 106505)) (node (lf 855780697969049742) (lf 981901280086278228) (lf 1107993268392067122) (lf 855780697969049742)) (node (lf 114912858300615) (lf 8855256905078282829868) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135037413930401964) (lf 1157559257807093828) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 927828394321764490) (lf 783715955561054232) (lf 7305658333195195957270) (lf 927828394321764490)) (node (lf 1107989974220062870) (lf 6346382606463792283672) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470319301) (lf 1135017065716875336) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445950812216) (lf 5682272789415183171592) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 89620801896478) (lf 945840589646479386) (lf 1269787)) (node (lf 12819292335) (lf 7527028272577902870556) (lf 12819292335) (lf 12819292335)) (node (lf 9150562459341049888920) (lf 1062926485121409036) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3293455) (lf 9003056017858387312648) (lf 3293455) (lf 3293455))) (node (node (lf 3557105701) (lf 918841538447507508) (lf 135248118464548) (lf 3557105701)) (node (lf 99135754527527676485861384) (lf 7600869293167915466782) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1827033) (lf 1157554856941944858) (lf 1827033) (lf 1827033)) (node (lf 3522881) (lf 5682272792713718054926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 92369178460297) (lf 3219847) (lf 16375513138) (lf 92369178460297)) (node (lf 11879686313) (lf 119857707204698) (lf 135248118464562) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 9298140892434703007788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279994892218925104) (lf 1062960569982205985) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059465) (lf 981874339165716504) (lf 882787994900512790) (lf 114908697059465)) (node (lf 12416622761) (lf 8855148807692109463576) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 981902374967394390) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445854497302006923448) (lf 7453178234893030866952) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 981870491076804746) (lf 963862690173468712) (lf 945840592331096090) (lf 981870491076804746)) (node (lf 1564833) (lf 7379517370382741323804) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 1062927584633036814) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522841) (lf 108861046964236) (lf 3522841) (lf 3522841))) (node (node (lf 57727649128487) (lf 900827140072210486) (lf 8560172046994641551398) (lf 57727649128487)) (node (lf 8560262142083443769540) (lf 8855419026968287068190) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1597603) (lf 141302814277668) (lf 1597603) (lf 1597603)) (node (lf 3293515) (lf 78073513197582) (lf 3293515) (lf 3293515)))) (node (node (node (lf 86321394720907) (lf 734170311808974864) (lf 13288554566) (lf 86321394720907)) (node (lf 11363716799950966136882) (lf 6420151563962208682000) (lf 9076843028238220197958) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 900818889976905780) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 141303753949302) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252030385236410391) (lf 918841536836894748) (lf 891795197779296278) (lf 1252030385236410391)) (node (lf 8254808107) (lf 7822230218754297856024) (lf 8254808107) (lf 8254808107)) (node (lf 135804116164759) (lf 10805583994) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658288700) (lf 7231871349203642138632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431767) (lf 918828892922937388) (lf 127550328487972) (lf 52231030431767)) (node (lf 1728707) (lf 8855419025868775440412) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 13556596769) (lf 6241755165) (lf 6241755165)) (node (lf 3260711) (lf 747674506776330252) (lf 3260711) (lf 3260711))) (node (node (lf 1044936279962468488) (lf 927851485340483656) (lf 115454224252970) (lf 1044936279962468488)) (node (lf 8634058123378647646346) (lf 7822320299542938452008) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549880488) (lf 17247387690) (lf 136355549880488) (lf 136355549880488)) (node (lf 3391829) (lf 127553416003606) (lf 3391829) (lf 3391829)))) (node (node (node (lf 43433863553039) (lf 927831143100301328) (lf 693636809342795798) (lf 43433863553039)) (node (lf 34638307581975) (lf 7379409277394614468624) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410819158163) (lf 954863185017077814) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528440148023) (lf 9002650693891923230728) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386017198226) (lf 810737553727979550) (lf 747682203894595610) (lf 963870386017198226)) (node (lf 16980091061) (lf 1134990677437808664) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 639588115115261964) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 909801896485994504) (lf 1056889) (lf 1056889))) (node (node (lf 8191075032088930599054) (lf 900827139535339566) (lf 945864778902454308) (lf 8191075032088930599054)) (node (lf 179226167279687) (lf 7379472335485979164702) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967038159) (lf 1157533965952270358) (lf 14967038159) (lf 14967038159)) (node (lf 3457327) (lf 8707745985290935238668) (lf 3457327) (lf 3457327))) (node (node (lf 103365905588364) (lf 963882483530252364) (lf 1062960569982205994) (lf 103365905588364)) (node (lf 130305886871749) (lf 7527055302971760164908) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930605) (lf 111055640870945) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539297) (lf 13556596772) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 565261) (lf 3309941) (lf 13556596778) (lf 565261)) (node (lf 3288719377) (lf 1117009268907638868) (lf 1044943972181000242) (lf 3288719377)) (node (lf 114912858267791) (lf 7600977387255553949740) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772278959) (lf 909835981346619425) (lf 15772278959) (lf 15772278959))) (node (node (lf 1187857) (lf 819744752580083736) (lf 9002758787979561713686) (lf 1187857)) (node (lf 3825655833) (lf 7600761203478323494936) (lf 3825655833) (lf 3825655833)) (node (lf 134154915848402) (lf 8855401037858544992332) (lf 134154915848402) (lf 134154915848402)) (node (lf 136905775554777) (lf 675614714251886600) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107160603) (lf 878297596123529256) (lf 7453367395972985421850) (lf 6107160603)) (node (lf 516153) (lf 6641602571436743295004) (lf 516153) (lf 516153)) (node (lf 67626206978123) (lf 141296640409612) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457297) (lf 1107960283312078856) (lf 3457297) (lf 3457297))) (node (node (lf 1324087980348211239) (lf 963869287243235380) (lf 1044926379994726438) (lf 1324087980348211239)) (node (lf 110514274869385) (lf 7379517371482252951582) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777873) (lf 91268122460196) (lf 1777873) (lf 1777873)) (node (lf 3211591) (lf 8559964868217642598414) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900812294652559497) (lf 3416479) (lf 111063828348996) (lf 900812294652559497)) (node (lf 16174686377) (lf 1135039060579942512) (lf 9076689904751377694788) (lf 16174686377)) (node (lf 7583965263) (lf 1135001672554086444) (lf 7583965263) (lf 7583965263)) (node (lf 16175145169) (lf 141300801159242) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252850316) (lf 1134996726496591896) (lf 1062931982679687190) (lf 7674638256168252850316)) (node (lf 16711622825) (lf 6715371531134182948888) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389615723) (lf 747672307484622856) (lf 8389615723) (lf 8389615723))) (node (node (lf 10478164998020239958042) (lf 1080956280485314600) (lf 1098962979661971482) (lf 10478164998020239958042)) (node (lf 1548449) (lf 819740902544556060) (lf 1548449) (lf 1548449)) (node (lf 999919527894007962) (lf 141296774627342) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3473693) (lf 9076473701182937939980) (lf 3473693) (lf 3473693))) (node (node (lf 57727649128457) (lf 954863187500105782) (lf 9076689888258703278118) (lf 57727649128457)) (node (lf 1663051) (lf 9298239963929923944478) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 141303753916452) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 9076680867865308987406) (lf 3457357) (lf 3457357)))) (node (node (node (lf 95118293082253) (lf 734173610343907344) (lf 134154512400466) (lf 95118293082253)) (node (lf 134153036562613) (lf 5829873768000938803216) (lf 1062960570922008650) (lf 134153036562613)) (node (lf 14027399313) (lf 7896161325630509187124) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 7231754255613330292744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421443301523) (lf 963859940924637212) (lf 909809596288811030) (lf 87421443301523)) (node (lf 499765) (lf 7822239225953552613400) (lf 499765) (lf 499765)) (node (lf 135804116066455) (lf 9127862280) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468897004) (lf 8560036922513145774088) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 86441664369572614550798350) (lf 954870334929666092) (lf 107756703334436) (lf 86441664369572614550798350)) (node (lf 5704851525) (lf 1080949680932519964) (lf 5704851525) (lf 5704851525)) (node (lf 6376087631) (lf 17248911468) (lf 6376087631) (lf 6376087631)) (node (lf 3408169) (lf 882782497342308364) (lf 3408169) (lf 3408169))) (node (node (lf 1342130966160048171) (lf 963880284506996808) (lf 135247849472042) (lf 1342130966160048171)) (node (lf 51132458688581) (lf 900812292907139112) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255283307) (lf 141301337702442) (lf 8255283307) (lf 8255283307)) (node (lf 3473751) (lf 10335059994) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1216014783430656015) (lf 981874338628845584) (lf 693636814174634006) (lf 1216014783430656015)) (node (lf 93696104730989123407757334) (lf 8043492064049366286352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8043744303020015894674) (lf 1116992771602710582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775538391) (lf 9127100424) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10330573015638421454856) (lf 900827138461597726) (lf 747682208726433818) (lf 10330573015638421454856)) (node (lf 1135011022027194524) (lf 6641539521041959993372) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 5973286937) (lf 1157507577001721868) (lf 5973286937) (lf 5973286937)) (node (lf 2105585) (lf 74774978379784) (lf 2105585) (lf 2105585))) (node (node (lf 1318945) (lf 963865988708352046) (lf 108859839004708) (lf 1318945)) (node (lf 113263121064130) (lf 7895981169550786134046) (lf 113263121064130) (lf 113263121064130)) (node (lf 778329) (lf 1157554856673509398) (lf 778329) (lf 778329)) (node (lf 3277107) (lf 9076861010750892507148) (lf 3277107) (lf 3277107))) (node (node (lf 129754989961356) (lf 1135019267223158860) (lf 1108000964973576234) (lf 129754989961356)) (node (lf 130305886822541) (lf 7379508371979579588652) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314407980) (lf 141303619682354) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260771) (lf 16375513124) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 22541666230281) (lf 3375481) (lf 16509747242) (lf 22541666230281)) (node (lf 7583703085) (lf 981902377450422358) (lf 945866977925742642) (lf 7583703085)) (node (lf 113813078204559) (lf 9298077842039919706156) (lf 113813078204559) (lf 113813078204559)) (node (lf 16107815086) (lf 1062958370958917665) (lf 16107815086) (lf 16107815086))) (node (node (lf 44531361882121) (lf 918823944382414872) (lf 882787994900447254) (lf 44531361882121)) (node (lf 8120639541) (lf 702645113209454616) (lf 8120639541) (lf 8120639541)) (node (lf 48934106587207) (lf 1135019264740130892) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775325369) (lf 9002686722688942260232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407060603027) (lf 878301994170105896) (lf 7453376403172240179226) (lf 120407060603027)) (node (lf 499745) (lf 774704906270769180) (lf 499745) (lf 499745)) (node (lf 67626072694859) (lf 141296773971982) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277079) (lf 8707502790911056789516) (lf 3277079) (lf 3277079))) (node (node (lf 100617059377319) (lf 1080962877555081268) (lf 882796790993535014) (lf 100617059377319)) (node (lf 119310502125705) (lf 819742002056183838) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 8657453092) (lf 1712289) (lf 1712289)) (node (lf 3342663) (lf 693632410759413774) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10403045515) (lf 3539325) (lf 134153572876356) (lf 10403045515)) (node (lf 1482805) (lf 1135043458626453624) (lf 945863682075279428) (lf 1482805)) (node (lf 5436448785) (lf 1080959576537169966) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 141301338030162) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 8560172038198548529174) (lf 14161207443)) (node (lf 8254890035) (lf 7379472332187444281368) (lf 8254890035) (lf 8254890035)) (node (lf 135804250415303) (lf 1135026961321525338) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255266907) (lf 891787497707962376) (lf 8255266907) (lf 8255266907))) (node (node (lf 87971467575436) (lf 783720904101576748) (lf 882796790993436708) (lf 87971467575436)) (node (lf 2105529) (lf 8043699236229295472668) (lf 2105529) (lf 2105529)) (node (lf 6241869909) (lf 2105380) (lf 6241869909) (lf 6241869909)) (node (lf 3408159) (lf 9076491715581447454732) (lf 3408159) (lf 3408159))) (node (node (lf 89464347826477860678565896) (lf 981891933365026870) (lf 9076743931454231822374) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 6715389554328785485864) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621361844068098088) (lf 1157532867514368038) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3440975) (lf 10066624534) (lf 3440975) (lf 3440975)))) (node (node (node (lf 774704907479523466) (lf 878296495001272336) (lf 15570255976) (lf 774704907479523466)) (node (lf 1499191) (lf 7822122127965194256400) (lf 1499191) (lf 1499191)) (node (lf 50033618231379) (lf 7527172402059630149686) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 78074452492296) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118208171548823) (lf 1116982328255512604) (lf 9076897045045469675542) (lf 118208171548823)) (node (lf 4094074925) (lf 7822320290746845429784) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 1157532865501102088) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827243728991) (lf 747672313121783816) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 122606218076311) (lf 981891932693938220) (lf 127550328553508) (lf 122606218076311)) (node (lf 954875284611965122) (lf 7379454321087469649950) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604055) (lf 16509837430) (lf 8523604055) (lf 8523604055)) (node (lf 3244331) (lf 1062926485121482764) (lf 3244331) (lf 3244331))) (node (node (lf 59926403964941) (lf 1117002669690388552) (lf 1062957271447273514) (lf 59926403964941)) (node (lf 59928551710733) (lf 7896161319033439420456) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 141303753916458) (lf 8255266859) (lf 8255266859)) (node (lf 3490139) (lf 111061009776666) (lf 3490139) (lf 3490139)))) (node (node (node (lf 113809185431691) (lf 734172511369134104) (lf 891795194289356822) (lf 113809185431691)) (node (lf 135802505322663) (lf 774698309201002512) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 9298077857433082495048) (lf 1744981) (lf 1744981)) (node (lf 136356019716310) (lf 107761266884616) (lf 136356019716310) (lf 136356019716310))) (node (node (lf 101715094462601) (lf 954852741804097566) (lf 909811792090578970) (lf 101715094462601)) (node (lf 516127) (lf 7822131141761518780444) (lf 516127) (lf 516127)) (node (lf 16711885015) (lf 141296639705100) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 882780301943144456) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 1116988376039227438) (lf 111058862293028) (lf 270353)) (node (lf 48933166964805) (lf 6641611579735509680158) (lf 48933166964805) (lf 48933166964805)) (node (lf 761937) (lf 141297579229210) (lf 761937) (lf 761937)) (node (lf 3359031) (lf 91268994875406) (lf 3359031) (lf 3359031))) (node (node (lf 25841409253391) (lf 981897979403911246) (lf 129750560243754) (lf 25841409253391)) (node (lf 1062962225558880396) (lf 7896017206044386557996) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127639757) (lf 891820483057057825) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211625) (lf 11140481062) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 1335443) (lf 3441009) (lf 127554489745446) (lf 1335443)) (node (lf 12819226791) (lf 963886879429279828) (lf 945863679390810162) (lf 12819226791)) (node (lf 12322848423588720623686) (lf 7379517379178834346028) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1135039063399416012) (lf 945863682545041476) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 113810124955787) (lf 878294296514854936) (lf 82471559659542) (lf 113810124955787)) (node (lf 1107989974287310998) (lf 1134986279391297552) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 12544308438262711230532) (lf 9298239987019668127816) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2039929) (lf 134149546344456) (lf 2039929) (lf 2039929))) (node (node (lf 972878685320454294) (lf 1080953531370700830) (lf 84670582964250) (lf 972878685320454294)) (node (lf 4228243487) (lf 9297870667660967264284) (lf 4228243487) (lf 4228243487)) (node (lf 16711885001) (lf 1157533965281181708) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 909801899707416584) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 900818892459933748) (lf 127551536955428) (lf 1368227)) (node (lf 57729259970569) (lf 9297942726354516951070) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056849) (lf 891797393312587802) (lf 1056849) (lf 1056849)) (node (lf 3440961) (lf 115458251046926) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 14093533234) (lf 110511187435657)) (node (lf 11879702697) (lf 117658683949142) (lf 1108013059601662002) (lf 11879702697)) (node (lf 122609439662223) (lf 7896161321232462676012) (lf 122609439662223) (lf 122609439662223)) (node (lf 13577380161132188991536) (lf 945866977925742625) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 82209907429036952849055752) (lf 954870333587488792) (lf 1098960780235456534) (lf 82209907429036952849055752)) (node (lf 12416639145) (lf 7526983234382605828120) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 9298239993616737894484) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812360920) (lf 693629112224530440) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043492070650799079562) (lf 927833893154439208) (lf 9076707896060143026202) (lf 8043492070650799079562)) (node (lf 1564861) (lf 7896017197248293535772) (lf 1564861) (lf 1564861)) (node (lf 104576584825608357357961242) (lf 909805195020738574) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 9395585036) (lf 3424537) (lf 3424537))) (node (node (lf 22542605918217) (lf 98966986276916) (lf 91267652796454) (lf 22542605918217)) (node (lf 119310502109321) (lf 7896161313535881281566) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925283) (lf 141300800765988) (lf 1925283) (lf 1925283)) (node (lf 3539273) (lf 1107963581577854990) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42333143965709) (lf 3473791) (lf 127556637229126) (lf 42333143965709)) (node (lf 64324987412517) (lf 5829855753602429288464) (lf 909835984567877702) (lf 64324987412517)) (node (lf 14027448521) (lf 7822320306140008218676) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 129753177604204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47830836387863) (lf 819744752848519196) (lf 8707754997987748134934) (lf 47830836387863)) (node (lf 4228210715) (lf 6715425574329711493144) (lf 4228210715) (lf 4228210715)) (node (lf 122609976631447) (lf 88520082333708) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727732019261) (lf 74774978265096) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 17044242358287) (lf 878301994438541356) (lf 108856349114404) (lf 17044242358287)) (node (lf 1614019) (lf 8043735265026314502172) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 13153894433) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 909804095509135372) (lf 3326245) (lf 3326245))) (node (node (lf 828759099802173576) (lf 107214598553654) (lf 107756703334442) (lf 828759099802173576)) (node (lf 8634058124478226456770) (lf 810740300359565352) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 132506789159081) (lf 1157554857747251238) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277139) (lf 108861718052886) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1171471) (lf 900809545336029200) (lf 16509780086) (lf 1171471)) (node (lf 30239992635415) (lf 6346391609265000529936) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410953392339) (lf 7896125297933001785398) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 7231763262812585050120) (lf 2023543) (lf 2023543))) (node (node (lf 118209782210711) (lf 878296495940796446) (lf 945840589646364698) (lf 118209782210711)) (node (lf 8389107741) (lf 7896161310237346398232) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1157554855733985288) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 74774978314248) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 810743601377476654) (lf 1044942872669356068) (lf 122606218043535)) (node (lf 47834058006599) (lf 9297915704756752678942) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070935) (lf 141297310842902) (lf 14967070935) (lf 14967070935)) (node (lf 3506477) (lf 1107962482066341900) (lf 3506477) (lf 3506477))) (node (node (lf 90673421238059478307602444) (lf 954875282128011340) (lf 1062958370958917674) (lf 90673421238059478307602444)) (node (lf 114912724082885) (lf 1080956278002286632) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 107760797122610) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 409636) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 303113) (lf 3539313) (lf 409642) (lf 303113)) (node (lf 1450033) (lf 1080980469741125716) (lf 107760327360562) (lf 1450033)) (node (lf 14027448523) (lf 819749698637578284) (lf 14027448523) (lf 14027448523)) (node (lf 1135039063399170220) (lf 1107993268392067105) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 927837190414786698) (lf 878297595049787416) (lf 7453232285785140805654) (lf 927837190414786698)) (node (lf 1515577) (lf 6420169582758764707864) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 7896161338824648720460) (lf 134704738771141) (lf 134704738771141)) (node (lf 113643749955258445145505848) (lf 675614713312362504) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 2080612379) (lf 774711505823563816) (lf 1062934181702942746) (lf 2080612379)) (node (lf 12819292319) (lf 7822176177757792567324) (lf 12819292319) (lf 12819292319)) (node (lf 1794139) (lf 1157554856002420748) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 9076842994153359736840) (lf 3375377) (lf 3375377))) (node (node (lf 1315079681447624741) (lf 927840490224205876) (lf 91262820892710) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 7822230222052832739358) (lf 114912455614661) (lf 114912455614661)) (node (lf 1827025) (lf 1157560354500165658) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 675618012249899022) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109961364504713) (lf 3277179) (lf 16509747250) (lf 109961364504713)) (node (lf 11879686289) (lf 119859854688346) (lf 7453376426261984362564) (lf 11879686289)) (node (lf 1712209) (lf 1080958477025542188) (lf 1712209) (lf 1712209)) (node (lf 16175177961) (lf 1157554860163170378) (lf 16175177961) (lf 16175177961))) (node (node (lf 97316510998665) (lf 981891931351760920) (lf 891795194289471510) (lf 97316510998665)) (node (lf 12416622745) (lf 9297870665461944008728) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 9298239994716249522262) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445854496202495295672) (lf 8559982879317617229832) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 981871590588432522) (lf 963877533915988008) (lf 9076843004048964386842) (lf 981871590588432522)) (node (lf 2105535) (lf 7527091322972686172188) (lf 2105535) (lf 2105535)) (node (lf 122610245001371) (lf 1157554856136638478) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 115458116829196) (lf 3375389) (lf 3375389))) (node (node (lf 31338833174537) (lf 918834390481076278) (lf 9076680881059448520742) (lf 31338833174537)) (node (lf 7969930299079227113608) (lf 9150566932148176764958) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 133056612024482) (lf 129749620129825) (lf 133056612024482) (lf 133056612024482)) (node (lf 3342667) (lf 882783596854001678) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95117487743115) (lf 878285499884830736) (lf 134153975529546) (lf 95117487743115)) (node (lf 11363716799950966136868) (lf 6641512492847125954576) (lf 1098987168917782598) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 7822338320538517733428) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 76974940848136) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033067543) (lf 927831143905607708) (lf 7748542320551616135190) (lf 1252047979033067543)) (node (lf 8254808091) (lf 7896017195049270280216) (lf 8254808091) (lf 8254808091)) (node (lf 135804653068487) (lf 1157502079175065608) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852675792889672121417788) (lf 7305658325498614562824) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86440483642843358226989070) (lf 918841537910636588) (lf 129749620178980) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 9150566931048665137180) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 14093533217) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 7231871351402665394188) (lf 3309863) (lf 3309863))) (node (node (lf 8560118009301034123400) (lf 954873083104755784) (lf 127550328553514) (lf 8560118009301034123400)) (node (lf 8634058124478159274122) (lf 7896107275837910876200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033337000) (lf 141300398063658) (lf 131957033337000) (lf 131957033337000)) (node (lf 3424597) (lf 134150485868566) (lf 3424597) (lf 3424597)))) (node (node (node (lf 43433863667727) (lf 954852740864573456) (lf 8559982887014198624278) (lf 43433863667727)) (node (lf 65425170161703) (lf 7526983229984559317008) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605092909203) (lf 963870384271835190) (lf 133605092909203) (lf 133605092909203)) (node (lf 69826975031351) (lf 9076437670186895654920) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870386419851410) (lf 878300893987373086) (lf 7453232287984164061210) (lf 963870386419851410)) (node (lf 12684992669) (lf 6198817663272125448220) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 10805673996) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 945830694041829384) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104918) (lf 918829992434565166) (lf 1044943972181000228) (lf 8191210140627843104918)) (node (lf 179226167328839) (lf 7527046288075924013086) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038111) (lf 909809593067249686) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 9076680866765797359628) (lf 3506479) (lf 3506479))) (node (node (lf 129754989985965) (lf 981896879892283468) (lf 1107996566926999594) (lf 129754989985965)) (node (lf 112713566560397) (lf 8855220876281263800364) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 141300800766002) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162467) (lf 14093533220) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 565285) (lf 3211639) (lf 14093533226) (lf 565285)) (node (lf 7583703087) (lf 1135023665269669972) (lf 1098987168514752562) (lf 7583703087)) (node (lf 14027448463) (lf 8043699245025388494892) (lf 14027448463) (lf 14027448463)) (node (lf 16108044494) (lf 1157536168196784198) (lf 16108044494) (lf 16108044494))) (node (node (lf 26939175854093) (lf 878301993096364056) (lf 9076545764274534137878) (lf 26939175854093)) (node (lf 8120639543) (lf 7822122132363240767512) (lf 8120639543) (lf 8120639543)) (node (lf 134154714497220) (lf 9298122895628379537484) (lf 134154714497220) (lf 134154714497220)) (node (lf 136905775554745) (lf 7231799291609604079624) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 87421711769747) (lf 810740302842593320) (lf 7748515301152875118618) (lf 87421711769747)) (node (lf 516145) (lf 7822194192156302082076) (lf 516145) (lf 516145)) (node (lf 52232909905995) (lf 675618011645919246) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490065) (lf 78074720927756) (lf 3490065) (lf 3490065))) (node (node (lf 161631296618535) (lf 963877534721294388) (lf 1098969576328478758) (lf 161631296618535)) (node (lf 128107132035271) (lf 7527091324072197799966) (lf 128107132035271) (lf 128107132035271)) (node (lf 2105561) (lf 141298384551972) (lf 2105561) (lf 2105561)) (node (lf 3227975) (lf 9002686725987477143566) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 115461874925636) (lf 9597722763)) (node (lf 16174686353) (lf 131952335110256) (lf 7748542345840383574084) (lf 16174686353)) (node (lf 5436465169) (lf 8043699246124900122670) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 1157554860700041298) (lf 16174948529) (lf 16174948529))) (node (node (lf 7674638256168252850312) (lf 1135014318682636312) (lf 1107967979624480790) (lf 7674638256168252850312)) (node (lf 16711622809) (lf 756688308737998872) (lf 16711622809) (lf 16711622809)) (node (lf 119311441748167) (lf 1080983765792981082) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 74769609555976) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 1116985077504344104) (lf 1107970178916728858) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 8043681221830785957916) (lf 2105533) (lf 2105533)) (node (lf 122060489244826) (lf 10805788698) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490077) (lf 6125012663782550487052) (lf 3490077) (lf 3490077))) (node (node (lf 89462576903014139050622984) (lf 963870386754863158) (lf 891803993872318502) (lf 89462576903014139050622984)) (node (lf 50033081294923) (lf 1080950780444147742) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 8187576353) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490125) (lf 9076743918260092289038) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112710479126669) (lf 878288798419763216) (lf 14093860946) (lf 112710479126669)) (node (lf 16376070325) (lf 6420169578360718196752) (lf 1107996567195795530) (lf 16376070325)) (node (lf 16174948497) (lf 954862085505450036) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 7305541231908302716936) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615582834835) (lf 981874339434151964) (lf 9076743922658138800150) (lf 100615582834835)) (node (lf 499757) (lf 7896026202248525037592) (lf 499757) (lf 499757)) (node (lf 9076798002144061571270) (lf 1157507576733286408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609204256956) (lf 8707610875103090622472) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 86441664369572614550765582) (lf 963864889196724268) (lf 108856349179940) (lf 86441664369572614550765582)) (node (lf 5704884293) (lf 1116978477951549468) (lf 5704884293) (lf 5704884293)) (node (lf 8523604059) (lf 16375513121) (lf 8523604059) (lf 8523604059)) (node (lf 3424553) (lf 891789696731267084) (lf 3424553) (lf 3424553))) (node (node (lf 1417261) (lf 981894680869027912) (lf 8187691050) (lf 1417261)) (node (lf 59928551710789) (lf 7822338313941447966760) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742795) (lf 141302814277674) (lf 7315742795) (lf 7315742795)) (node (lf 3490135) (lf 10335109146) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1216014783430770703) (lf 1080953530431176720) (lf 747680004066017302) (lf 1216014783430770703)) (node (lf 101717107859607) (lf 9297870661063897497616) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929188018558074372242) (lf 1135007170112225334) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775538359) (lf 91268592222216) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10330573028833030774806) (lf 918823944785068062) (lf 84665751126042) (lf 10330573028833030774806)) (node (lf 1564735) (lf 7379409283991684235292) (lf 1564735) (lf 1564735)) (node (lf 8120901657) (lf 1157509776025010188) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 8560172030501967134728) (lf 3252619) (lf 3252619))) (node (node (lf 270367) (lf 981880387217866798) (lf 945866977925742628) (lf 270367)) (node (lf 117661167575234) (lf 8043555122140730982430) (lf 117661167575234) (lf 117661167575234)) (node (lf 778321) (lf 1157559254720086038) (lf 778321) (lf 778321)) (node (lf 3309875) (lf 1062926486061547532) (lf 3309875) (lf 3309875))) (node (node (lf 1062952877965025420) (lf 112161125810252) (lf 115456908869674) (lf 1062952877965025420)) (node (lf 1062963875027697860) (lf 7527082324569524437036) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13429788191944845393964) (lf 141303753916466) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3309923) (lf 16509747236) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 40133852274697) (lf 3408249) (lf 999466) (lf 40133852274697)) (node (lf 3288670225) (lf 981902379597906006) (lf 1107996566926999602) (lf 3288670225)) (node (lf 14966972619) (lf 918828890439909420) (lf 14966972619) (lf 14966972619)) (node (lf 15705161902) (lf 1157554859894734918) (lf 15705161902) (lf 15705161902))) (node (node (lf 82208726765350394861289480) (lf 918841536568459288) (lf 891795194289405974) (lf 82208726765350394861289480)) (node (lf 3825541145) (lf 6198817661073102192664) (lf 3825541145) (lf 3825541145)) (node (lf 65426915254355) (lf 9298140911126400680014) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641238745) (lf 9076473698983914684424) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 120407060603019) (lf 900812295390167080) (lf 7748524308352129875994) (lf 120407060603019)) (node (lf 466993) (lf 8043564128240474112028) (lf 466993) (lf 466993)) (node (lf 50033349713947) (lf 882783596853862414) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 82472767504396) (lf 3293463) (lf 3293463))) (node (node (lf 95668787273890) (lf 1116991674574110772) (lf 891803990382493734) (lf 95668787273890)) (node (lf 128106595147913) (lf 7896107270340352737310) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153043564894748832) (lf 17247387684) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3408201) (lf 9076491716680959082510) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13624270987) (lf 3359103) (lf 135253084520516) (lf 13624270987)) (node (lf 31339638579237) (lf 136350381621368) (lf 9076843027138708570180) (lf 31339638579237)) (node (lf 7583965257) (lf 7527091336166825705524) (lf 7583965257) (lf 7583965257)) (node (lf 16577880275) (lf 1157554862176436328) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 756694358065217564) (lf 9076680872263355498518) (lf 14161240211)) (node (lf 8254890027) (lf 7527046284777389129752) (lf 8254890027) (lf 8254890027)) (node (lf 119311441649815) (lf 9298276037806919712880) (lf 119311441649815) (lf 119311441649815)) (node (lf 13946306041455445885018) (lf 909801896485879816) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 103364831715482) (lf 878297596391964716) (lf 1107976775717404708) (lf 103364831715482)) (node (lf 1450145) (lf 9298077833243826683932) (lf 1450145) (lf 1450145)) (node (lf 6241869901) (lf 11141128230) (lf 6241869901) (lf 6241869901)) (node (lf 3440927) (lf 693631316616495116) (lf 3440927) (lf 3440927))) (node (node (lf 97318121824393) (lf 1080963977066709046) (lf 945847189400862758) (lf 97318121824393)) (node (lf 1486246157188972619) (lf 7822194198753371848744) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621357445551554600) (lf 891803990382395425) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457359) (lf 91269531746326) (lf 3457359) (lf 3457359)))) (node (node (node (lf 918820095555379338) (lf 783715955024183312) (lf 134156257230956) (lf 918820095555379338)) (node (lf 31339772796967) (lf 7895909104260166680592) (lf 31339772796967) (lf 31339772796967)) (node (lf 1522266157846528083) (lf 7896107283534492270646) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 5534662808028219293704) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118209782161559) (lf 1134996726765027356) (lf 1107967979893473302) (lf 118209782161559)) (node (lf 4094074909) (lf 900803496814116888) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 1157533965012746248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14093889002893577470014) (lf 74770146476040) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 105014032031887) (lf 1080958479508570156) (lf 134148203626532) (lf 105014032031887)) (node (lf 112163609419970) (lf 7600815249972386922526) (lf 112163609419970) (lf 112163609419970)) (node (lf 6376054815) (lf 1319034) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 76974001569804) (lf 3309867) (lf 3309867))) (node (node (lf 26941055082509) (lf 1135017068199903304) (lf 1098986069003108394) (lf 26941055082509)) (node (lf 59928551661581) (lf 954855488435683368) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 10805526570) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 127553684439066) (lf 3318163) (lf 3318163)))) (node (node (node (lf 96217938927759) (lf 878287699444989976) (lf 909809593067274262) (lf 96217938927759)) (node (lf 135802505322647) (lf 7527091316375616405520) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972369477) (lf 7896161336625625464904) (lf 48933972369477) (lf 48933972369477)) (node (lf 136356019716278) (lf 108860778528776) (lf 136356019716278) (lf 136356019716278))) (node (node (lf 119307280507017) (lf 954870333990141982) (lf 945840589646413850) (lf 119307280507017)) (node (lf 1040447) (lf 7895918118056491204636) (lf 1040447) (lf 1040447)) (node (lf 14564384921) (lf 141296639754252) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 8560181037701221892104) (lf 3482023) (lf 3482023))) (node (node (lf 1319071) (lf 1135002774548742190) (lf 1044950569250865188) (lf 1319071)) (node (lf 57729259987013) (lf 7379481342685233922078) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056861) (lf 88521021145114) (lf 1056861) (lf 1056861)) (node (lf 3424567) (lf 9529802766) (lf 3424567) (lf 3424567))) (node (node (lf 11142112670088899674126) (lf 1080977171206242382) (lf 1108019656671526954) (lf 11142112670088899674126)) (node (lf 1062963875027648652) (lf 8043591158634331406380) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104396091597) (lf 891820487016497220) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178861) (lf 107763280150566) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p34523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c1a083370d22208437e871326da4d4c540822325954db63798c7518da13bc3788c770c8a1b9c34888210dfa1c4c37a8c730c4e17ac63485ed181e20141a0833726d24b2e0fb8ce780860164540817d2595189e40286f318ea1bd463986f118ee1b9c67393690c4e201c37e882126de4db4636864509de1a429b6c6f318ea2014673936f1c7e0ea437a8c7326d2189c40386fd0eae382c9b684f715b200ac5e59371802e06f29b7c2a105462f2c0158ad8a6db20146738e3f07521bd463993690c4e201c37e88210de631d437385970d224dae32184988c4f1bd463986e70c4d4da61108223179600a45405367900a1bd463986f118ee0d6c63485eb19ce0ea471f536584464b2e22180a6900b17843798c750dea1bc42cb86072596201427784f318da31849b1c35b09254d8611184430c594d3e17086d0900b4b2c37a86f10bc2181c3048343066e4a5c4028b3500b6050a402d34f0bce1bcc63a86f518e61bc463b86e70b2e0d0c19e854f05ce1b449b08833063e0a8415186fb17962b64402810b0c5a00ac21f8c60a52f1bcc63a86f118ee165c3218645252d4d86173854f0d221b449afc81f26bb20d4419535ba6a62a0400e935982162b629a9c59b06860d0402c80b8890b191427785470d221214978881e8f271f7c3c952cb8dea1bc42f08609138a271c19e935925954d3e2f089c5138e4d3c9a993598c7a16ba9abc35b07594d4e37886f5067a178430492cba5964d4a9a7d34f067a0cdc12d9352a6ab1c0c39653538de631d43788c77188a4d463238d58a69f4d442cb84930de61bc419e8337269d4d4637a86f10bc2181c63986f318ea16cc630833d066e0d6c9a7c2510cc94d3695d881e8f2316843c8882b0fdd36c66ec8d0f03b236c29a5c343066e050a9a4c0bf00154d1e0d48be6a68b00f409753438dea1bc42f08606a54f4ca46c647518ea24a9c1b65341859a37ca99fc4cb265d4cf605f933b807a002a99cc1d724c94cde2e286ae83474c4c0d14b1b85b60b5c58d533589d21bb414b83010cda4cce192868f26634bf43c3532f86920de2991c44d26454cb697d8138a6171644985532b865e16440b8532980720182979c58b25e6121a993c6e90a7a1aec2c586e125be1f82095c181025520fe41f884110614b8e16e92e2a64b0c3497f525f86720ca492f532386b60eba990c32704a104ae2b4859e825304ac00081289a070d1c2238569261e167c1e0850106c518e637a84530c7134066808d0306894c7e1ad83f8a63b1bd431c531b878210b298cc785064949962d0926503a94c3e223930f0b3d4c5e1e083fa8347068c0e35315868e0d82970d2e106494c4e0c381c6a623061c0d1530f872210b2986c4470b3d4c2e21685e50c3115fe148857ea6130bac128530784ce402a982c03900b94c0e96f872ea6031c0c3f652ff833a0a0a5f4c6e90dda2fa297ec6fd10414bee2c58731106a1f8a97ac53d25e94be641a8762a5eb154c97a424985f2092297bc18100b6050297ac4e508ba162c24192f38fc64bc641a87cc8fd31c043f4858aa5df162c3f092ed8e0a20fc95e52eba2e6129c8c0476785ca1d9a974c58d08594b9e0c0813e8ecf152c2f881e707ca1d9c3dbc7eb0f6d4b96148866f25c70c9495e92e18f064b7e420883e8e3720b438d52dba306147c8be424985aa0a4411c832525b609223bcc8350ef14b76127832525b71de441a8784a5b3141c35652d7859e471a96ac5c90d5d33ee67e8cfb06890ba611682e903d915fe16f857e9b7336e46dd8344a5a7060c084859706894b4609c92cf849e1ccc3bdc8230ef54b361658fe4a5970ba4129457f84720be42bf82488207060c081416b82fe05aa964c44d06b60eca963d013080a0daa94dc46525361c6a962c5df03a904260c1810890331eac3e2407780ee1c263cb88190e111b96374855d0dc94b0e1db83e286e70d241b952c18f6a202c39a52bf8dd2158437252bd8dd21b9295dc8350e614ae6377862b256f0c94404880b0f114ad61a3839306e51f4642087d08fff20ac3ff52b3a512065a958c7f10b4115fe3bc877b0df61bf43c28733064a15fc09c4c398e9a1c76400871c97df1bc45f78c38a55f16441a1832f024214dc05e816ea5474a8c1b5479b8fbe1e6a3b0c4010ded1be637c8760a55b49cc1b552ab8df21d42954c75106de4a9e37c879c8e0f20b43835299880a4a62952c6f50de6172c2e6837b034a0dac0cb92a38f361f7c3a752a18f2a0dba94fc6f50c2d4a761b784650f2b1e5494dc82d0f854a662eb86f68f5720643d55297892a31b23a3c6f90e8d4a561a583ef06c54a4e24d84648f931f7c3e4528da51a1682948c64b251f1684231928d8fea1f1e40087c6a5170e4c2e552898b421d2c41687f08eef1f243ef8776a50f06a40cc5285a4c21dca941c7f50b4149f693e85a0a503094432f527f8bae49da931d2630f5549f63fa927b90021dd293cc3d124ed1bde37b83be97e31eb41df4bef8dea1bc45f88bee8f5b1f7c3d65277877a1bde37b87aaa4eb0dbc939d2670f5149c637984c90cf930ee01b80a9011d2fc637a86f10bde17c461d4bef97e217ac5f7526f8b4e1694936c037001549ae2d0836f24d31fc4933c82d0f291d7640c875c8def1bdc3f9c7f30b4149963ae926390321fca930c82d0e95497e0c3820ca4bb10fc11085b70c55) (ReplayFast.packedGroup 6 0x5ec3738341067a0cbc66b86fb0e4a1e1440f80f90d221a3400c85b10cce073c1428be700a606d49684cd78de21bd466183370e0228e451b8c3d001602ec1a1813f16aa0b9c2a780d915d602f40bd80430b221cc409b81110a6e32da61ec6f50de20d0c1a0832f006e00e46b2820d265630f45db8069150a01440278c1f0c1e4d0c6ec8cd71b8d095637886f519861bcc660833d066e09546b947018dea03645758a3714720cf419b87011ac635940058d7704aa1bd437986f10b2e164419e832f19ca0a0c32e8053019232c4234937909b535de37a86f30de231649a886f10dea330c3798cc10c8e35da9a8c65f19cb1bd42cb8591067a0cbc31d863d0516136c6725347819232c26b9d35118b1359637886f51986164401b8039007614e469a86b7196d358e38086f501b22bac2c88343067a0cbc033817327222eda66bc6f506820cbc03381fd041a30f2380c6f30dea330406c8aeb054613dc0bd86f119861b9c19e833719ae006407c872b0e02209c6b185b127121a426b1c6f51aca0d0419e8d7303924d1c6b15331a6620c9266bccd71aca1bd41a0833d038e358c0d38be6a6171bd42cd930b0c394e46062828300a54e3e0bd80fb014e4e1639388230e25339665880c900a503669c18ce50dea1bcc66080d5270a036406b80bb176e2d5465880530d0619b40878d8e99cb4e0c06180430dea28dc51c8343001600dc01c803b19ca4cac5aa8bb7271e014c06f8cb10abe043c37886f519860b9c2a78179026e1cbc382873b05fa054a9c7c6f10dea330c173854f02f21644181810f026e1cbc382873b02a615649c6c539196d4e2e420877ca713190c9c3c64704aa31629c2c343066e4e0c05d813e99cb0d0c19b8ce4a7070d0c19e8597020d4bee97d8136a703209c9bfc7eb0e554dbe01f800aa6b31bd41048618a69f037c08452d186060c926fac2e702713726323934e900b4d644028e01070638226bbcdf51b920cf41978d7705064b429b6c6f526da16cc9b7536d8dea4db4644537da6f61f8238ac72710461f9237fc6ff0e294dee420873a9be703ec6368138902f20b440b47778de61bc431d867d0cfe197c24d825d047a11843bb823a9aeb35d46f9833d065e0a1c722826b00a54de6379867ea6ef00e499553758de61bc42d5865ea6cf172c0e45359900a0e1c9ac53438dea1bc49a1936719854dce05c8a84a6df16e45f34e119c220f5c719536d8b6a2f529b5c4d90cf94da637986f1198a19b465953678bde30d29a1c6f526854d661c08e1aa68717ac2f88c2e99331bd4379859b0b2e0ebc2e54c1fa6861bd464c86f1193a4d642f68ad9183d4d6e1408682a6b34d0c6aa535387520d7a9a5c6f50de607042e652d184ce014a965c7030e314a5e93485a0a4c71bcc37885970cbe199431e849299cf05e49684ce5807204fa63ac59b06860d0401480b88fdf1fbc2d04c738b42498c1dd4c6f8dea1bcc378865f0b46181a636c731106a1c92404c6ff1011303e19e8337173b190c12d4ad986820cdc0f74a818dea1bcc2e6802b0b95201666f8cdd06fe33923e6c691071a1e8e412875990161e8a313c7030eb1014e31386f30dea014c2e54763867a0cdc12846278dea31cc3798c7500a631840a6c5b31aa5014e37a8c730de231dc0298c690bd620146aa405380a6006437a86f30b36165c0a6862706b617341d946278dea31cc0a68bcb00a600643788c770b2e0d0c19e86270bda4d6c60746278de231dc3798c7518da191437a8c73029a2f2c2da88051c7e189c721414d900a05346aa46fd8176002a313c053100a1bcc37885970b22197431d863d1c8a38dc0088e0b0726387c26b84a518dd05360298019100a1bd463986f118ee166c2cb85ed26da303c9a98a81029a0ffc1d9804300b616c459a86fd18da1d8c9b586268ec7014c00c86f318ea165c1a1833d09ee4d62313c6f118ee0b9c2a786f518e6110c111817d0de631d437383430c4d1bf63788c7705ce153c37a8c730886088c0be86f318ea1b9c1a1864509de189e348881f10421bec37e87310e261f9409b80a30b1604340a5806726562e720a6c6f118ee4db43798c750dce0d3c1ad8c6d0c8a13bc2a3814d0b621a4440f86fb0f9a121a0a6c05300320d0419e81d080a71bcc63a86f518e60d0419e86270b6216d45e581d10dea31cc3798c750c4e16d45e586f118ee1b9c9b4802b00522b64540817b0886014c63485eb029a010c05387170e022034314414d8dea31cc3788c770bd62014687804719cd014e37a8c730de631d431385b5179600a4540802b15b24dbc9b48053029a1d8c607804519cf4d2c59a49c78082002a3b1c80506820cdc0fb414d8de231dc40286f518e60d0419b8d0f0bda07dc60740538dea31cc22186f318ea13dc0bd88050de231dc4e289c70dce0d0c19b8043014e1c4438987150df61bf437f87310ec620cc39387890fce03e40a68b3500b6014c09f8c0f001602fc2f682e503ca4a5c6f982cd0d95053606186f118ee1b9c2c88343065e153c173858b026e0c940a6810d02de2e72313c8050dea31cc3788c770b36189c2f685eb181e31a49b692cb26ce0ffc021805900b62a0459a817d0446153c1738ce70e221bec3988138a6db1bcc63a859706860cf4151936f26b14b2e3798c7518da13bc3788c770c8a1bd463986270bd631a42f68c0f100a)) (q (ReplayFast.packedGroup 6 0x165c08586f10de619945ac835b004e3274543804715b2019407142c58de61bc411e865f0c76498c6b9866505be331414e8179012e1b9c27b8d531a8a16cc646835b193a31bc2a6879f1aaa030c31180f70e561c9c3f588230f161ccc19282c502691e16143878518ed2d4e0ed8dac80a71bc43798cc50b2e164419e832f09b60a1c65980530cda032c6bc4a638a9e37d453186d081c71bd437880e3183d2c7619e833704a24dd2575c349072a0d7a3c2c6f126d21e146594a8582f60a8c27b80f727021a4253ec54f05ce1b4409a8a6390761cde3f58736947318ec2d74833872a00ca3cfc0970de2165c2c88343067a0cbc26d8d75020e0a1c2f5805326d232cc5768785819235e212ac25516a60454584474586b60ffa33dc67b0e8a0b3c1688dcc8e8b37841658dfa8e0b07e430e4703907a055437dc7030e8919ee6c08d93059a361206cc6f50de2307c307934301b10c5e95b862c84ab044c0878bb281b30d0419b8d0f03e60364531804b14f9036602380491639025e37a8343066e036404b814316a9025e06c86f50b360d0c1a0825501722a1404b8c1f008e33ca071c60f2686343a04bc6f30dea330419b833d0de2330c04b93871ab2025e2cd80d901c60fe41fd85e70de61bd46608341065e0cdc19e8097018609549698aeb054613dc1a180b9150a1bc466182e70a9e05e437385970b22190c6b986d110661bec3f1881f0d1a199c26d8cb1095212b46848ce1013a162a12ac6f500320c5c57586f11986153c17382550de6330427b867a8aa7362c1ee8cf6894705e42a9425581c6025c06186f50b220d0c197810d02de2edc088938c81c7025c06186f10dea330c173854f0de633042cb8343067a095408687050032128c65480e30e6313bc33dc1790546154e07d8c6d0269128e38282550dea128c65b8041012e19ec37a85528cf714c406186f5146e28e42cb859106860cf419792af020e124c5db8aeb018a031c0298cb1050e136433d85af072a0f0c1af470584aa1bd42518cb70082025c06180d9146e28e42cd834306820cf419b832f01724b4c5428aeb0e0a4abc5db80c5018e014c65882870cf616bc2f183c5078607cc651808d183e4d0c0358d2e8e0b1bd412a80410aa728dc51c800a89470954020809701861bd451b8a390b2e16441a1832f094615542ac855319462edc6588173083a4d2426c44a384aa043404b80c301b21bd42cb8343067a041c6798aeb0de61bd466082a309ee1bc466182e70a9e05e406c86e70b360d0c1a081350e621bec39287e301f6162c00c809d26e5095612a8d38862f025c061938284ab1bd41978591012e030c1a1816f021e2eda071c10715d50266173854f0d9a4d7c34640978de21bd466182e70a9e1bcc66086e7067a0cdc04b86fb106602642f38dc90da22e7462c409981b21bd41a0833d066e0cbc0fb8c2f0132038c67d81db19fd038e04c86f501b20cdc1a081f7185e07740f18d9881331bd404b86fb10661bc466182e70a9e1bcc66086e71b921b446078c58812f1bd404b876318b1025e3c2873d0e4a1bc437a8cc305ce05e406c86f319821b9c2cd834306820a740718aeb04aa15d427484f3196232249c180dd01be2edc0298303064a055c03380b5150a026437a8597067a0c5c10f809717ce055c0158bb701ba042204cc6f50de6330412a84f3191213a465885750e4a038c575829d0f0a1cf43788cc305ce05e406c86e719ea037406f8bb700a60c0c1928157043e02645f3802b199d095637986f519820a743788cc30c8e1b9c40f868d0d221c940718aeb047a09546ac86f10de619941a1833d0b2e042c00c86670fc61e7c37a8cc30a9e05e466086e70b22498c1a7848d1aa21c141ad8c8926da009454284410b160e24251836509ae32c2382c6f51472307c1af8047004e2a1212ac0d919e5038e14e817909ee03da06cc6f10dea330c3798cc100860364575817b09ee0a8c12a8cd704aa1bd40718bb701b22bac0bd8a3714720d0c19b813f021a00e46e3800b1062047417e8705196e1cec2ac81529b8f1bc437a8cc30de633043b18c590c8e0b8451b8a390dce00e4005811d196e150435b86cc84ab1bc437a86f30ec6038c5db80d915d60cf419780c3018e03146588053050e19ec32f82549b1f05ec2a78df49aef05ec6f94d738de61bc4246863d0cb9359605d8d638072002a61ec32501f21e1c341c8230e4d038e61e86f5146e28e419e832f01c61a0c1438ce581c2002a341cc3d0dea28dc51c800b0dea0cbc2c8834301c61a0c140816f021a199c3798cc101b22bac15184f702f6010c3788cc30dce1df45aa82550a9e0b9c3218137269a1a32071c6f301c619fc31d825481c7014c61e86f5146e28e4071800a99af2d542a78df518da03da380c7870649038e37986f51982165c2c88343065e1c043368cb101c6136c05f816e987b0d0c01b93768e031bd406c8aeb0b2e164438080bb017e35e426d93468e0316441a1832f0e0205ba3bec343066e045c09f470181861a0c0c886f30dea330406c8aeb054613dc37382550c861a3440e87050efa0be413a46838dea28dc51c86f319821c0461e800b0176335c5db80e101c6014c65886830cda363c6fb82cf1c99335e37886f519860cdc3808a39146e30f400580bb068604fc5aa82e701b22bac12a864301861bcc66082a309ee) (ReplayFast.packedGroup 6 0x204a3fbc82d0ff91fb641588108fcf20ac3fd45a18fee16822c5c7ed0b151f963f3858a8fc71f942c547e18fc6162a3c5c7e10b150c963c583248f131e2419245258dd6155c35885410a494a961a3926c82a305dc0a8415382ee054a0aac17702a9053e0bb814e814b05f4052415782ee055a61ac5691869196e378865aa5471bcc96c4c598de23162637c18518dd303e0c28c0e8e77060c39d476386961d8a071c17d01c520862a18820a4e714049915271889a4c7a05cc185017102ce0c280b2816f061405b435f868e0d7a05ac185016904f60c0813c828306040a043cb86960f2a0b9c17f02e505be0bf816e86c70d1c1b14477869a11da23ac34d08e911ce1a68472a4d7177c1de525d8dde49721aec34706b90dde1a4837686eb0d241ba4479869a11e223dc34d08f50f1e1a583c6879f0d2c1e7410b8306042a082c1830209041e0c18106833f061c0cf43c986960f221e6c34b07991abe37986ae8343061c0d046ad8de61ab2355c6f30d551aa637986a88d4f1bcc353416d82fe05b20b8c17f02e11b6e37886da8db31bc436c46d78de21b5a36ac6f10da9316e0c28c5aa4d30d1c9a94b5983062d62931c2ef25ed1e1e19287870eaf208c3ab478d864a162c980878ca227147c1df47838f060c92726c2690e9538e6192878f0f191fd60d48cbc8fe300dc054806086f30d241bc4775817605649a2437988520de23a5c5a10fe21fd441688010e961dd40cc818d0475388e2ed85dd0baa47b265bc03d196d36f62528dbc9bef0f5c93f4c99a69632623b5c8410ed537d60d28cbc9be738cc2528e289b8f19fc140936a9b7b147494e4dad894e49aa6c9c0bd050d362e93983be9b0b06a46dc4c9f99421bc464f4d4ba54a352a6accd5900611c363ef870c9af314842324bd38b6a2f4a3eac7bf10161f526bac531079d35c62ed83be9037200440d4d6d802e36f2417c801105d35466a88ddc9ab306949594d459c4a35147264d519baa12946e84d45894a38f25f1c6f3012e32ec2da8be29a7b164429c80bf0a6534e637a86f1012e1acc65a4d338a1e1192292c5250dc21f743f588489a1333ac0078db899f74a8c0cd4cab994232aa67bc5db0ded32ae3788caa99eb14846614cf399c233d47114ce199e6338267ace19095235b2679c4a5095e35c2382c4010e092f9637a86f30de22f92670ce39094e35e266bc79b06dd333e05d815901dd1ad635a86b900a5330e9468464998300a40464cbda512066265bc159012532b6954819a995732ac3598cac8ff31fe42d04cb389360dba5f2ccbf17ca16e46434ca18d761adc0294c9f99421acc64f4cb1a6721822654c5df18e532960fe92648aa70ed42a985231919328e30383d118e5327635d8c168aa7154c6c64c2d8d6630b2646cd1507ba3922644c5db24ed1cb62d0926906d50d0e07d838b06861cb263bc01f043601149c746538ca616ba637c22f0169316e22b8237016d316617986da986b111498d4c2f889a167a315c6ef0c55303e22a80b497cf085c314465b8cb61b625dcc6f10562195c35541438302050a5dbc2e70d9d2e769bd87228e071504375855902ee0b6c35b811505fa1c0c3674b5981be0aa439d4b5589f615b49864aed8bc2187a56cc35108720f92543c58b26fa055a521c1150d6e08e48894a4189da0d441c4482182f20b6408981348f9b13ac06380f68f3f05f4023854d02711e1612390228efb0a8c27b87158b161c5407b476380760f2239dc4ff020d1cae3a881988e4f1bd4379928a8e3334c469586891a651c5e31f92708c470fbc01d805e86e31c641a1c78f0f4d08f605f8d6280a7014c378833d066e356412d8d3d18b6091c6a241f78a9235da0a6c80d027f1fac38b40e38446110c051405380a616c432186f10de6331437a86e706860cdc09f80e303ee050c5ac823d15da0a8c27b86911042208c3898807029a31d42e6414d82f200642d880970de21b9c1a08337150e088c2219361029a029a11ec053150204fa0fbc053027e038c00c85b10de2025c373804303ee2bb40138a8702fa088c22180a70e2e1fac406862a83ef010c09f801900a616c432186f10de6331404b86e702f60a8c27b86911042208c38981f726ca2a1a0fbc6f3027e014c07186f5005217320a6c0450bce07dc61a413f80a616c432186f10de6331437383430b2e0cf40858aed027e030c542413f81c6014c09f83930ec6498a09fc0e30de20d0c19e859702162bb42cd83af1ae6165c2c884d90de604fc31d867c827f1bc419e832f0f09038e37980530dea172a029c6f10de6331404b8053029a3232029c6f10de633141a1833d0b2e08f40858aed09ee0a8c19b80e30286010c09f80390c86290452180970dce166c1d983b1069e35cc005877d023a02ec5dc8cbd00a6199c31d868d0cba19f440f835b06e220d464e8ca50f6210ec162c53f258508f619b834301c6050c09f8039021a190c37886f3198a290452180970dce165c2c8833d0032002c05f877d023a02ec5dc8cbd020e014c17e81770ab22bb4333863b054613dc346865d103a124c420834f0e76188c0a98c8d018e0e5411e40e38de2038c3b18c5a847b136465940e38de22d6432186f3198a025c37383430b2e0cf411e829d24c619941a782c515da042c00c8623191a0d6c63780e28c4710fc2d984f30f99038e9318343067a))) (q (q (ReplayFast.packedGroup 6 0x30cc65d8e450e2e18fc70f85af0cfa0dfc24d8e0b262a11a41af926f07a249d46974cbb86f616cc28c8c3300862d5c2fb821d0de61bc466285db087e328c2cd86dd250618a43fd880d1976326c1fb93151ae611f43268e4299771edc6518ccb0dce20043268e431ae6382c1c283d50fd130ce65186f30de2166c1fd8d0f1866326a382c35f1c1517de2fb870498670d7c1ec8e0a96af328c37986f10b2238dc299851d19711c1665186c71bb117de2ed8705272217da382c3d107ae0d7c6e786c78bb61fe43f986f90f563284362c6f503aa1c141df4519a80e328c71785d5199216cc21f837b0de61b9c2cd859127ca17b436286c70d8617ac9bc8e311866307c6b99283262a0fec71485330f8e11f4021805b19762d5c2908519026e118495d84e70fc14f966518e2f0baa0dec3f787ff06be0f442fb8ca31c5e369c0ed8dd2a6f3328c71785d50d621b0c7188d731c524a0c3e3937926294dd60aa80a50dfe1d026fdc59108ce14ca6e6ce3d0eee37ea658c6f30de218ec32e847d1baa1ddc6e647918f220d625f1c5df17c5328e6518cb127ca07e437a86f11bc2177c3f9875d03aa075c30783d118e6100437a93e29963328c9f38e349947328c2ee93e503f21bd437885e119612f8e9ba83ba97c32f846508be297c332843788d39281616d43598be0a8171bcc37886b3197150263798ca11975328e37a85e10c2e10049f38dd30bb61bd43788ca2a80f380c00b8da6a80b17842d74c858de232143598c829be737cc70b5403a7da18a2a00d30d06dd4ffe37a8341065e08342118616a7fb1bd420d8616a7f70dfc2ee872ca7f3119c24853f7830e16ba9fac0e102dd49f62008c3a97e30d242cd83411ac602d23afcbf10ebd37be1668dee99871474232481b8a3a330a338c67110364a0a6d0d27d047533766d0800f19b94fce1e08532a7e30d3c00b93b0a7df4ac43fb85c0a55b4ab41dd53ed9012211a715ce2b1c2e0dfc70153eb9c4a384c1bf8e40a707126c9c14d0b86820cf419b832f1a16341c1bf8d00a7d3178c01d83f107954f9e2f186f50de20d0419b86090c0e0fc40f653e58dea178430c53e38bc2185a9f0c5e307954f7e15586aca7bb05f43f287e30dfe1a0c052831f01f5348e18881709a433484691859ea7b70dec2e753d9861a4f5e1548284a7ab024c04693d3845202e29e8c4a908c14f3e98e83330dad08f61a6823ca67b0d3499e4faf82de024a6f2cfaf1bca082c1a2519d9d9600448ce464f8d12193a9e6c44f263949960ee9264a797120480453c98a0a041a9e3c7f30b421eac3cd8c76a78b051406953c3880a0eea9e0c3811d5d4efe252836ca77b11241ba53bba5c21b8a9dcc7f30b421eac3e483bb08c2100424d8372a76f186c11b808ea76b114463753b386f6126c1bb5375a6ea1eba957d2af077d4ec673a80111fd14ebe209936ca75b070401953ab85561aaa9d3d3a700bd4ea6209839706e931de2028c76851b005c81b4289851a0ca41444c7798ee0daa9d3c2ef03dd4e9624d836ca747123498a53a1836206629cfc2691d294e760078e76a737173c2e59399856a1aaa9cbc3d106c54e560e286aaa72706a472c53918ffe1fba9c6c27104d23e429c4c48d06c5335e2028cd6a70f206423153838f360db299bc26b266d4df61d49314a6f311f4231537785aa1e329bac6f903a94dce151878ca6db0e3c1ba536b87260dd29b4c27103354d963a18324a6c34bf4422426f83fa066a130c26f04c21e329a9c7bf0fc94d4694b836ca69b0f5c6395347a62a13e42cf534389fa1aaa99cc017001e3b3299bc24704754cb614282a901d54cae0fe81d4a64f35d4371532587a24c8e23e83629d570e1c7554ce799ce168293ac40524ea0eea98fc35f06c60dec98dc47d06da4c363ca8460a603056404552ffa622067c0af92f7854e0a1a972c40118e54b661798142a5ab207c9ae86cca5a71294254907ca587112496152d189023fa2961c23526394ade104819ea55f10041ba4dc980720d1c00548178d1219ce95888170ce535d63f488488edb1db43c44ce78f92118237ec03d0df931de1dd837b17cf0f441af4bb78692359256cc40506dd2a1618292e4868713d41a14a7d82f24cb2531c2ff264d29062208c7681331bac04c477d82f61df2420c17914c520d616f8ce6905b0a9c992457f82f215fa0fbc4f103ed1cc62a48730905705e453e44858dd61212411c0411ae9204e3778be690231bb4542480b887229023e6c17b0f9920062a28ad88ffb1bac5db47eb8dda37223efc6f3266d1f7615392fe8f1f1bcc96a46918dda1a42347c6ed0d1d1a2e376868a826f05e409b413582f204d2098c179026104ce0bc8132827305e409c46e18dd21b82371c6e90dc51b7e37486de813f05f404f40a182fa0282346c6ed0d191b2e37586ca814f05f405340a382fa028a312c6ef0c4918b6377862c81f705ec07d40f582f603d207bc17b01ed03ce0bd80f281f305ec07c46cd8dd61b32368c6eb0da11b3e37586ce8c531bbc31447718f1e1dc23b4c78f0ed11ce63c787388faf1fac3ee47a58fd61f5a3c0c7eb0f491d0e3f587428e431e04390471f8fbe1c7a3dfc80b0f7d1ed640587b48edb202c3b6476590161d923e9c8230fa51f3e41187ce8f43208c3d0477f90461dfa3edc8350fb51ec641a87b08fb321043ec47fb9002) (ReplayFast.packedGroup 6 0x11a41ac85190bee18740fc85f307a216ec3bb8de11a6a10141b587970eba1fb40ea47778bae1ddc396c4050e591dde68e86c703b6346a2f9c5d70eee1e4c2f98d348f27101495647778dea18740fc85d7041217cc6e58341067a0cdc1978d85256517de28c835908d2025c29a85d7070a16c42cd8591080210b42dd83d1255916ee01b8ca30b36165c1a0833706be0ec405481ef00c1146629a80971ba2389436381db1b490d661ac8535012e0e14651859b07f616ec20085190bae4ab41ee8d1507ba33fc65185f68b77328c37a861d03f216ec1ee8c8d19fe17de38286c68b77175c2dd8d150be7328493b45bb8bae16ec36192651bc116ee1a08337194607cc3788705183914661a08337194607cc3788dd11a0e38940ee83dd0d8630721acc0970a6a175c1ac85190b62166c2cb85bb0762025c1ac84690a6a175c1e883dd1a2238843f992b10f56499c63b8d31006e02a403081d70bee392a2ddc35908d2025c29a85d717ce14666ed87f30f5628f47254469812e14d41c2859b19460fdc2cb85b1075a16ec1eb85f31b9e175c28c8ca108d117ce37a86f10eed16ee6518341066e17cc3c94535994635521accca31aaa025c1c285b11946166c2cb8341066e0d6429a85bb07ee373c1d683d70f2707bc60845bb9ba21bcc3788d731baa16ec658865d1aa24c6a29ac3590b621bcc378859b0b2e164429a83ad1ae616ec32e835b1962135c6a887930bda17bc64b47938dea1bcc378867d1aa232bc2f88c948b77165c2c8863b09ae35446f08533195514d61ac80970bae0e14651859b0b7635cc58e835f07f61e4c0d285350b7e1fdc95845358b760d1c2f685351aca37546e886f10b2e16446b384d9094e320229acdd50de2164429a8d810a3e320a3c9c6f30de21e4c2f68bd319151e4e6cc86f5067a0cdc5e8818904a2312a2ddcca30b360fdc6e783d70be50d661c285b119461bd4378859b0b2e0d642dd8d7307ee0eb42f987778bde17c464345f38dea1bc463d85ed18f916ee37986f1070a025c1ac85bb0cba11f42eb85f30cfa126c94b87930eee0db470c479386da37aa2f9c09706b216ec37986f10be61972362c4a519cd17ce23e85d70b2214cc3f985a10f561f242f98ca1147a17bc69c45f39c7a351423045bb8bae1bd437885970b22168c31d863d09ae1fcc3d58617080231cc1df85ef0be232846a28cae86b3025c2eb86f506b2168c3f9875d03aa07e430c4359812e0d646b985d70fe61d740ea81f90bae1bd4363861d08d24b921acc6f30de2197423e80970bae0e1437a87f325621b1c3ae926703aa07e430e84011c4a31cc1b484690d8a351204bcdd3194638bc51a8e330de61bc41a083371c6a025c71886c30d1207bc6d381db1861025e1c28e17146a38cc6518e2f1ba6176495892670fee17cc2008b570dea187404b8e350b421e4c3f9875d0de61bc42c8865d08fa16ec02985eb06b2307c701835b194235cc2998c848b7707e47198e17176a374c6518e2f0bb2385c37986f10b360db40ea8df30d6617bc6b983f71935025e04b85bb176b19a41b64b578dea2ed251ac5f30802385c1c286f5146a2d5c5dac5a30c2d2d5e37993a50cf928d66e98ca31c5e176494b45f3870a374c6518e2f0bb21cb470b4385946a0e141bd85b11946166c71a93eb0be64c5423e835f07f6328c72485d71c4a4a0c63987c708020d9c94f84610b4e38f4541c23d0cf528d61bd8375070a0dec51a45f3994617cc7244a358802328c7248e350bae17cc63947ff84d619ca3f7c30b0dc51fb66518341067a0cdc1978e491b72076c6f047198cce1b82382cdb10e0a36640ee8cfc8e0b076c0f18cfe8d8b35cc6e645f5828604922f9c3d106be11a228cc7f90b421be43d686c488d338d41eb8e12870b11a41c286f50de2164428c85330e090b8e0bc82e300964bea28cc6f10de61bd41c28cbf146a0dec51985190baa16c43f685f50b5e18f43f787ff0be60f441af8e110d1238c41eb8e0c8beb168c2fa4615842a4dd22fac6f10dea0e1451a8a330b5e16c428c837b0de632fc3f685d50b220cbc65087ef196a1ffc69e85390be617d41e881d716ae0ddc1ba8dfb099610a430a865d02e62fc45f78719176a01a45414b5786f62f9437a86f1146608f499e86f10de61bd465f80970b360d04197930b016a0834541819d009231c43358d128fdb1bc437a8a35146617541bd86f30b36165c2c887170c7e19f42d78ca10fde32d43ff8d3d1bf617cc98a8ca706a238ac70083dd2532342c9378d208a330e1437a86f108d21464382cca11969146637886f30dea0e142348cbf012e328c2c885330a32391434486691c8632bc31e8dfb0cb914662c8853306f6328c37987170c7e387c33e837f1bf64c547054469870a1acc04b43858a320dec2348ca30fda376466585db087e1b9c2d087ad16ae0f442a586c7043a18a440687051c3e0d7c70583850fd2146c957470586f6328c1bf870496af176c2d087ad14791fb62d985ed0d8617ac3598ca30b36164460f83f70bee35cc29994088bef1b1c6ed44698a32176c2d9837b19461bcc378859b0b2217dc23485ef19360fdc98a87ed0a6632e428e87f30f5628f46ea47ed88fa166c65186f10de6326c1fb85db1ae61fbc3f987ed0f5619346ed8a3d994249aa234c6f30de216cc51e8a3b0a32176c1bd8ca316ae)) (q (ReplayFast.packedGroup 6 0x15bc0b64a3d81a60dbc390879c946b15b41a248258c32187c961819e8fe300dc05487f100be201617792e68ff7185c04186188fdb13f4356478f856a1e3a3c9c4eb01ed07962a7935d25764be4367813705a207923c8c0db020d087610e86288eef0fb49f0460585e2181436d47618a160adc0854727846e02e238bc4fb0a1203b2382c50b020d1bd6085926909311bce63680f68de3142c35746c787ea0d7a35ac62f0c2d19ee317860a80a7014c6f2464f80a64d1a2f9c053185d167e0298b548b2f014c681412b80a604aa29ac053261d0d16029859e84b3014c1a24257859a0b447ec409784b20cc412b4053812e35842cb85a327fa4a7c2008ca10be637440298ddd0c7e375494e85f30b2e014c6ee863f1baa168c04b93fd1ba21bd430c93ff0936129c6088d6680a7025c2cb85a3253e17cc9fe8dd11ac23284200866700a637546a8929c80a7165c2d1809727fa17cc6e8929f0a6a358435a8ca108021bcc378863d1bb619ec36192b10a62014c9338cb90cd20dba2f9cd61059a14d435a85970b461bd430c81f90fe61d740ea81db1b3d166e5e98bb08b2f025c1a586f50bca18642d7818727fd1646200836a8aa724e449a85ed121d117e2b2830b0f190fee96f86e2870b2cf40878ba2812f025c6b0434195e2044c5bb433d80d601a45f14337815200ba06cc0e30dfe1cd204bc6f30dea03642e58097073e1c9c66e80d90de61bd42e58097073e4fc2197c2a309ee1a3c31581f39012209206ccca301b2376419780d903e6354c1c28be50bb61bcc3788ddb1ae618f432e8dcf08fa0f5c3c8432f81b2025c0f987171aa60e145f285db0d86377434492b125061fdc3fd85c10c9e328c37986f106820cdc0f78d99031230c20f9c0d91946376406c8be50bb6375428e809717ca4a3c23e80e507a20f5c1b18dce81cb1fcc3d592830f8e03941dc40d999422f942ed859101b214e429983fb0fe61eac1df840103e62d5c11e85a7253d07ce06c809717ca176c1fd87f30f560efc200932f1bf64e5a06ccbe50bb6036493b40e588024a4c99740d99aa62f9406c838517c232142cb859b076600a465183f719462d5c1a0833703de4ca42f986c681b30d042cd809707f60f4457580e501720cdc65181f30de234e40a180d917a20cba072c09707f60f4457580e51aa60d0419e8be126262a0a1fdcc8917c903961e8932301c90cbe651934081cb03941668df081cb2f942ed8097251a117c24d8761265d025e04b80e503221bd42cd859106820cbc216820d0c39025e19b8341194607bc0728191012e2f9437a86f30b360cf403385530f2617342e583fb038e00641d483f70fe22d5c3828bed14f63064396c21708861b9e315814d0149154e072809717ca07e42a98d4b0dcd154e39686f50802185c2d3809717ca1b9c2c8933d0a72154a396c09717ca164429985530dcf375c51a86c71c81154e19b8341194607bc072819117ca1bd437986f10dce166c19e85cd0b960fec0e38a8107520fdc3f88b570e0a29ec55f8c17183e306c60e8c1902fa10dc11184f7054615542a082ff05b61e321fdc6f50de60d0419e85cd0b9600a40e340e581ca1e4c6e5934b19d6003c6dd40e58eee039437a86f30f26172c2e6859b0b221cb42168ca306820cdc5a9818719322fbc0f78347254a4cec651859b07f62f943788591066e14e40a080d9193a154c61647778f261ddc3c98341067a0cdc197934b1a12166c2c8872d085a4d6469e85a3000e1fb461285970b22136451e8c208fdb002400386fd0cf503962cd85910e5a10b44028b5326b208242d193110fda34f460a8c23017a03941408d511955308e6e88d3d000e308c612d33d0cf5308e2cb859109b228f46708caa984333cc6554c1599461c142cd8591085a4d641049311182a168c003833d065e0a1c51e933d0be5305600480071aca17ca5a9c7770f2520163c9859b0b221cb421687771946061c64c92a50e091e4e04b8d528e5b025c3968dc30f262d4c4028c21012e390469e8c9e900b328c04b8e3f1bae2f942cd859706820cdc1fb83ad1c120f5c60a8be318f207cc0fc880518764c2a610cb530f26061c65180971c7e375c5f286f50de2166c1a0833703de308c61085eb182a2f8c1fd81f9254a4c2a5a9c0971c362f9437a84050c3a08246954793812e28d46eb472d8e5a1dde37a86f30b9617341a0833d1b2e071c1d48d6c8e5b1bd437985cb06f617345f2934b0c3a4a7c0fc8209033a174c2d1867f0eee37443968d1c8eef166c1a080b7066e328c0f7818717ca2d4c38287ed0eee30940ed8e1f1a5e1e4c16883d1254d30965f28da5186636f41688dab047a35f25a9c3370682328c0f78be516a6312c668840519bd2d4e65186f50de22f8c6108c25184617ac5a94c4b97ca003c619cda5080a346a608c6f326b51cae25782710e552fc6133823a8eef328c3bb4bef8b36165c0148c75254a0eba5f2cdd31bde38d25e9c10f16a12f462f78c2c976b06a49594b5786820cf419b832f16ae0f7468083d716af328c70583d91a1d0dc61b8838a96a71acc7244b1da5fa1f8a51ec6f30b2e16446e34a3599462d4c71f47779c8a076c6da470d8e1a16822fbc0410a620f322f9cca30fda0b446c681db1af916ee01d800a8a3300ec1f783ca88d3007c9c7435983de017204bc3850b621bd404b85350bae) (q (ReplayFast.packedGroup 6 0x179c0c0843d08860e145a685ff0c06166c1a0804503c90c5e1118443062d343e0c0818514c204a412d821b04462c643008b4c9a1704a40bf818104aa1aec6af4bad82fe0604094825516020bf4670864302ea0b0466882cf0cae2ca414d93190ef209325a6c17f03022d340878bac9a13166419d86ad0c5e096a683c5e11471337666e81288b3704a40bf81810b3533ae0878b2899bb05fc0c08cea825305fc0c0812919ba35fa681c5e10c5e1862680c423192d33f6111862899bb05fc0c0812919ba360a674c4f726e5337e2f1803b07e20f3266ec17f030204a41668d9097671f6439745298a821adc2944b4f853e2d3a12dc18102fe04a412d8d3695ef147493b4577854613dc99942c78d6e1acc5d9425b8b320cec0c2817f02ea060419a818319be0b1c08a81131512295412d8b030dde088c221857704aa0bfc36d86e3160e210c42392df0a820b6c9ae88090f161b3431584f70c8616c43578b048d934d743674577858e05fc0c0857684b70b1c0bf818104b615de2ab825484b70b1c08a81131a0215dc0bf81810b3a0cfc98e86c9160e0b6c2a086eb0b62061452a81831512337c0ba87e90fc620ec3d086cd04b62bdc00f838d069e33f45828cdd006a33a267ec64302fe06042cc864509322bf212dc64302fe06043648b0706760cd467e8b050c8e096c57a4d0182fe060c0c08a8909ea13dc57b8cfd160915de0bf82c7022a044c0c086c9160e0b6c375818514aa060c5448cdf02ea15dc21b844115f62bdc3098cfd04aa2bcc58282ff042a0a8c9dd4cfd8b3a0cfc2e1931c9903006c05247ef8aca1fba5d7d2d50d211b2619a86da8b074dfc27a8cfc858f337c0c2817f02ea060467086c9021e0b6453a82c70aea160c2bd84f109ea13dc5d48ba1175e0c5412a8ba50cb238e410f822316ca34045d646598b3205fc14f829b16ca2e4c32c878e974b166419d817f109620f437086670d56190c32a8d02862b05fc0c082ff04a90b1e0bf86c9021e06041638b6504aa338414f818502fe043c53a82d902ea1ba417f8b4e858f05fc364810f030a29d46708cdf02ea060419a8c81058e0c5414a82a305362e6c5d78b9319ba2eb42218255170a199c33c8bab0aba1b8442487e919c6195c36b4b8582fe043c0c28a7505b2166419d8bb90d5a4eac6718bb10b62190c366883916a3202463842c799be2d441638dde96a31b240878c81030a05fc53a8cdf02ea060419a8b51042a088c5c28bad1a02184c5d08ba504aa11042b086db0dc6338c6ba4d038d9a2ec25a8c1750d92043c64082d90e021a0c6708b5101f534062ce833f0b8e4c7267ec01f01f532060bf86ef0dda2eb466e8bae96a31b240bf810f19c2061400d8a74969f007410f8c8101f51b2619a81810d921b6c5a846c982fe060458082fd19c20b6c67e8b4f054613dc3758181030a29840bf8b0119be05d42ce833f1c8e09542b286c90b624c745a6822327751b260bf818116021594375818514c205d46808b4d0446110c71c878d10521b243484d0182fe060458085650dd6061453081750dc62114424884b25fa38e434882150d922c7c3f48613086e2d0a67ec2db0dd605fc0c08b0105fa06145308ce119be166419d81750b3a0cfc12a8cfd263a1ab43578b4d0cce190c11186df1086212c9ae8e390d9a0a6c2a38b2919ff19645a34cfd99be06040c28a6119fa33a400f801d166e17245884cfd830a060c67e85c9005933f60c28183005d33ce9c5827299d72d3c0878bae99c7043c2a78bb099c305fc0c081831556043c54d4b1d8dda0a8c27b8b1d0d1d337e19a86db02fe0604668825499bb167419f85c526393366062829526ca055a668c17f03021aec359859a99970fbc28c83cd1842165c1af4359867e0cd40c0818506b107d60fa8fbc99934b447fa4cc582f205f40bb8a55004e2bda65fc56709b132ee282810a997332e467181a919b132e60d381b31b8132d6009801707c932c6073856f02dd32be273855b0b1532ae01980b6891f123c1a24ca787da0f32651c28117c532861bb8447265d327e637844b08ae187264ec3cd088a0f3a64dc39506ed32660f8894c86c34c5422683608b47168c23d43c987de0f2264bc5e5079d32563bb8569079932361c985ce9917124c3314c89830a05fc20e808c990f1a4c32f4c85826a054c9bd872e990703dc640c6830e0131f62b2830b02a931ee17d8324982f112c60b4c79855a0a940d0472b87021caa63bc39f06e907d67bd81471fa907c60f8833303e931d6019802d09f611541a24c718446110c31544e1854613dc07c938501491376270858d09b9312e1a68349186713ec26b4c3180d20c1c0ab43d5887a15143f143d387a60f543f14c2f854e089c0ce81ce985b0a8c3464c258a42118a611c50109f20dda32dc2ed0cb5308601f841d0795307e31c93bd263930769ae87549837179421183ca9833129c2304c178452020c05a4c158c2e187c115931c86c3159c1a284fb09f20d82608c363079a0d7c2808569088e0d125f7c375265e20662b3881897db15bc6914be587ea0eca5f1c20926212f8690a838124112f4e33f868509fa1aba232c51d08c92f462b4856d08f51e1e3c381b696af07040cf481989f617ca232c3bf103211925aad3df0cee16ba5a9c39106892bae18780e70ade05ca541c5710c3d2a06253929c94f7) (ReplayFast.packedGroup 6 0x14e25dcc4cb06ed2ec61e78bad8ace14da5d5c41907d5117e0bb845e9753081c98843eb87d60d125d2d31125ee067a5d1c80500c12e4e1cc802e8fff1a243ff4af597462bd40898b92974704546754a35879e327451a44998b2a12625c4c3110c3d2b1e6218b89018e2b1a5d0c56b02d92d3e5a78b91018a2b3a5cdcf911f1e0b2c7c64b858c66185a5a9c2a9020d2d3e06580c915492d3602f82ef00c12d1e1888172968708a405b4b3d82760962414c6fb105107ae0f581e904b12cde20d83cf17de0f2a599c5030d4d2ca61b784011a660f3a1cfc39f06ed2c7e1238bf089ab13541bb4b1d8a3a176c9474b1b8d3219f258cc0171ef52c4627f8372960308ac1064a8582f633a222fc6e908bd298e0bd8cd894831ba4542484189e204a218ac17b06290c5e0be83168aef05ec2bb483182fa2d3a37ac5050de90b8e2a682e29057175c9a6434382f60d0a411c55714c5096e17c825a82ff0a4c0bf414982fa05223fec17b16391f7e01d8cca8fbb10cc65743d582fa0f521b0c34706c11e4e1c78b528f2330441e5478f89ea29023bec6ed0ef91e361738840868311141a0432d84460cb23c4c3ed19291d9614d87928e4f1bac41542c588620b1232bc657058d052e27b814a839b178c65341cb839a0ce40e5471989ee30b21e4c03b07911c4615487908d6b178435a43bb8bbe0eea382c34d10451bc615a87de8d970c3c6584659807e3222314c5070f1d180e15b86f08bf7115c393459b856e1c122ccc4a52619161e15981068b07112c05a44e186924fda1c2c62f0b990d06223835e866b0cac19c8282865b110c051814d19f90c7e1409310863713cc2d9868e858f0bb436c42c1844a083215dc17b05364c6213ac2170c55096e16a82910f110956113830d033a08320f2c339066609420bfc30909d60324337819301f209d49c5872282970a8c347414985ae086c71c412981f6121c97887248037342c094825b0b320cec0c2818103ca236446b8a610036087c1118b11169a052466e87df0b8a341c356414983ca006c0948181030a29841118b4d0292087c5888215163e0c7c0bf8b0103062a6c19684f7029603e406180c50fba2cca0a5c1e50036343c2cd8181030a298410d8b1904b604a41118b4d0c062cf42a5831b0bce1c949ae83850d9d05260c0818514c2087c588818315360cec19f8019003e2cdc2e381d0803704a400d82bb1a85006e0bf81810252079416381491602095437482c10296051c17e81831536166419d817500360c5466e85830f061c0496f86830dc203e433384f10d5619545a3431589ee0a8c61e401b830207940c28a610306006c54d42c1830206140f28a6102fe2c040a48129028e0b1c17e8183153605d419a82c10db209543748bad19ba13dc15187010d06006c07c4149858e0c540c081e5025205fc58082fd03062a6c0c28a6102ea0cd40a482c10db209543748bad19ba0a8c3c486ff190105260c081e503062a6c0c28a6100360b1c18a818103ca05fc58082fd030a29842cc8175014a04fc0a4834119ba160c5dc8b29199a0b541924341830206140f28a61062a05fc580818315360cec19684e1018603141438b32829306040c281e514c20c54052870f25be04fc0bf8b0105fa060c54d81290cce0d0466e84e102921b8412a4341858e06040f2817f16020bf40ba8583199a0c9416a83408b07060c0c081e515360a6c1a0c58316510b1e18a818103ca04a40bf8b0105fa061453082c70ae60e1412a83410bf60294387858725be1c622fdc18303022a6c0c2801b14c1161e1c2818103ca166c16d86eb02fe2c0417e81831536096c2f38599067605d4388813f26ba0c9436582a30c861aac66e434183ca06040bf8b01030a29840358b4300d22c7c0948255070a0c5412d85e70c261fbca018b4c858f06042cd817f02520b1c1a0438582fe060409482c70b350d060c081e505b61bac18a817f16020bf40c18a9b0252096c2f38599067605d43678831107620f496f8e3905460a6c66e8b2904aa159437087e90cce13c467f86aa862b06040f2817f16020bf40c18a9b030a298446b88d90252096c2f3859902ea161c2be843d08860e145a686030bf617fc2cd8b1b062a1b3c41e8e39053e0a541518b11166633742e28b54862b04a40bf8181058f1acc12a41e582520b1c1a0831503c916762218cfc868306140bf8129021e29d412d81810dde1bac5a68bb10bfe18045d18065008e331a163c18502fe04a40878a7504462d3412d818104360d04300859b058e377c1658df883cb05fc094810f05b233840ba8181066a07942ba857b09e213dc27a8ba919ba2e8432c82551c722e9466886550db107960bf8129021e338412d85e70302079414a82a305362e6c66e8b9304aa160c2cd8ce319a21ff441d883125be16742ae8bab0cf234245c28b4c8b3b06140bf8129021e29d40ba87e908861b845a686671a11160e19a86570db107960c2817f0252043c53a82d919c2096c2f3859902ea06042ce87891c724c6419287650f6a202441e937f0b062e840f286290f1a338c2a68549070a03ec5d485ff00320d6c5a683b30b620c5a314c129021e05fc16c825b0bce15cc3148b4d196a166c16386ce996b06140bf8129021e29d416c825b0bce060430085ff06822e8c0228cb503cd07960c2817f0252043c53a82d904b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac60bd817d02ee291c55882ef00aa0502558c17d02ee05ec5238d4106460c8418c857902ea006455081d3154609541868229041a2a7c0c88c6f04b20bac5528189036e1d5c6bd884505a21b8c5584c6f82ee05ec5508d41054a2a94556c1891af60b2c6cd476980aa31ba0f3cd4102f605dc0f3821d83a62a8a0f3cd41043a05f40bb817b148e08a460b804300ae079c553421d82fa05dc0bd8a4708960ccc17782f305d602d45508aaf154a015c0e98aa7154617c412a8613153e183c96d41e78b120c8c18e817b02ea05dc12a830d041a184c54f825918f22ab455285ef043a0624407876903cd4c2e05a93038452187297cc0a925f13396187811b0ad633940b752fb805a0a9c8bb52f9861e33940b552f7a6be1a4296dc1891b5d4b0e0cf8282a473115c961523786a2117470251bf81ae002a8dcc34d2691355e6a78d470902355a8bbc2ef04b208b4117802ca2370bac0a14b4f85522d3a88ac28103412d3e27f934e958f2d3c56350f18742173a877d0ef21e2147c2909238a1e348f42919236a1df446c88b851d2229439687790e921ce147487250efa5b6148c29091769c1338248df90f10a4646e2704ce090a4214748774e099c1243d2972c3c10a714a6e94d80d2a5bb3ffc9e5900489b7137426d84fb06e9357e0458d5f011d4b5616a82990f054b0e11b80b4a55f0c341158258a55b141c35352a78c16181c17886d8946b13e451a52a189f2159c1a2529f88960dd2942d285262917b64fa8c990bda27ca94cc5d12527172c11a9312a5231a8c28580ed01d64a361878284a50b0d8c40c8478a4eb0b3c8cd526f854e071a935c2ad05621742932c987131e0d9c4ca5255830e3fea923c1250ad604b290ac3ef06bd478e2409016a3770b3475951b7973a0552531c30314c529062ae8a40975700ec5d548418a92210218bc6ef062d34c6698903c86c30d841b1478d8dd61e32706c5d91c19354e00a8d528f13061c11e45e38bc61e220d7c0a9006106ae0d781ab25b92c462848b108a5f14bc1e7513b859a46da893c235183d43ce00185ae9fbf106c9974fdb85960b3c7734fd5838206827e6c03b166d3e3e16790649f1b15b43424659807e19627c1c18706964dba797c18700153a0620e932e9ce710e453e4c878c76321a725d0cb0176448a724c62f0b9538a6933926106d638a40cb4e4789f21a02102c27d040a4c42640c37b190139167ed80bb1f8d390e00b8ff89c83179451c4e3fa6064af271ec167011938de28f91f09c6b38d492385df23d138d62ee85db23c50d5e28f8357251d38ce29092469af312946bc85db25190d5e1ab92769c63386c69a4e2f8bbe176c8554e2b8c5e173a714c1a527b5389686980bb224d388615382849c3f00cc01782330391386e00b8e199fca385e1668ff89afb18ec6be4e139c2647ac2ed91f69c2717742ef92529c23383471191fc9c1b17742ef92549c170b3c8fe4d09802e3422704c51f2375380e0548e9e8d1b4cc434640e5802e0392700c281018137361358dcc9bf7099c13591bc9afb124c6be4df9848e36826f9d057017e3f826f8c65d05da09426f7d355109537ae1668ec69bcb39c405d8e729bc318ec6be4ddf8b924a8a6eed2bd1bb7055c6e9c6fb109535f6349866081cb03941da8dd281cb35f47f683d70bae039428e8ff89bb31a4c33e446f88de16ba6ebc42918ed375616690f49ba7000469d8b371fd935f66e9915b1afa439c165914a9ba702fc6e8cfd5259a3f9a6e7c4290412187259bc5e5166d3736839826721e5372e3da87289b8f00547934dc384e240ba0a4c29302911e8e34787a30715370626483789b7734fc1924db9884e10541a24db5899e36c6213932e9b570cac0f74da7a51209ba6d2c4cf084a4cba5d5c3cf17560f326cfc39d06ed3646186820c8cb3308420e86591b21101e9a984069b330b3c8f44d97897a0dda6c8cbef079d363600b8fc49b170aac3574d619ac202fc05e906c9b0b409c05e8fc295b310146c58ad89b071ed43f24d819f8202f480b4d7f8dde1bb42de47b3821a030211fc38d0f421eca094c4f1047e04a26bec0bf1fdd35d697e814a9ae7005c7f245918b2230ea6b6c0151e4134f600b8d3c9acf00547974d61a16602ec8864d5f8ae205ba659c401196535560098f289aa7004c7f44d51802e3ef260cc01722b91e5664087951831352e11985829a8b3ccc00a90409a8700b460780329a7b00547914d398902417a3ebc7d7107534de118931c99ff091c80d470d8902406a039c70d00e52c7e58f928519fd01de03b836a9a6b005c7f34d33802e3f8a698c0171fe934be15282509a5717642ee91889a43005c8104709995e051c3844cb1880232c268ec50f2521346e8f0911b0596483a68ac5d50b41344e0fc936899ff06a467f4d11a6220a9c0cf4d0f815200b2685c48120b11c2638480729a133ef405d8fd499ff099c0cc47cb8f3a1f2c5944cfd85b207da675cfcd01763f7a674c37f1d81338e0cf9311054e0742670d15d036244ea66ec3a706b9336600b903499a3003c7404ccd801e005c73e45878b0e00c2665cc2d0059331e1148258996b003c73e4cb183f230ea657c4a706dd329e0078e70992b129c9508c1899130c440b74c81894e0db261ec0171f052c6658c8f82985b040c08385090061304627c849280bb4b9c02e4bf18ad2) (ReplayFast.packedGroup 6 0x2bb2026c05b009a046408b813c82330474026805b061e35040bd817502320a941758259037e08bc3678140837f350402d830f05d605d41528259023a05ec0be9177005a089c1124119823a013402d8d410b020c8c190831d02f605f400c81bf0dfa06440c3860905e604643b38277109e293c52582251492294c4028085031233940db8a510eaa1adc364427784ee04623b3c1190dfa06fc08e805b1a8205ec0be819d0ece089208cc609066606fc08e804d00b60c3c6a0817b02fa215c12a811890af04740268d428dfb1bf40df811d00b635040bd817d04ee213c4268225010a002a13bc1bf023a016c13b8d408ecf01e40f346fd837e0474026805b061e35040bd817d0c120ccc6c88119844a02d42c781710232079a304c05b0c1206fc08e804d061e35040bd817502820964367c11903ce08a4113802c8c1306fc08e804d00b6350419c82a71a8600b413bc07f00f205ec0f3c1e708e2002a112ca4d03a6292a0dfc11d009a016c187817505de45dc19c81ec823b016c18781750552036c141811d05de09640df82252585047602d830f0552036c08e86fd009a0a0c08c817504ee05f4304885d1e5d182602692d91a82013402d811d0dfa1b3c08c8609061e0aa406d8279001518261a585a5068e1824306844f07f11bf6026813c8d9f20146d781d91a19199603f92c284ef009406d82a9061e09dc08f92c284ef036c154830f06664b0c388807f0b2a02d2026c05b061e05d402682a901b609e413b80a9015e2cf40b54279830e0a0a13bc05b009a047406d82a9061e35040ba817d04ee05bc0b9813b24da0964616822d044e21740e9886084ef016c026821d81b616345a9411d81b60c3c08b87110b1a05ba026c05b061e05ec0be804d015200dc427802d109a002c070811702de15c44168c3a809b016c1878d4102f605d408e8055009a02bc02b827704b204ec179816b02e203842b585710ec609e497c8f2f1112364410e427982f6169444f88af111622dc451860d0be20edc71642779a82016c08e80af009a0154575830f02f60a941538665022e1b3c005823d069222ac44588871126079c0c4820d1b4636a413c8277094e4b4c84246cfa4be11c2332c0af061e35040bd816b04ee36440f392f908e3222410ec1d31119079e44581d3111d047602d830f1a8205ec0ba817d25f600b4525825503a6293202dc17b00b605dc0be8a47043a015c5538055154202a423888831102047455581e715521d8c1db8d4c843b05dc0bd805b110622042388d41043a183c550814305e60bac5578aa503a62a8c3678a9f031219946db46cf84aa1bf4416460f85de07b210ec17d02ee05ec02d8a471a8208bc114821d154111d611681ec823f0c34663405b80b64b6408f802700b611c4367847516b20aa40bb8505020e050c06b833305de1d9c5ba8b7b16da00f405a92390b0611445bc860f16e20dcc5b785eb06ce387223ac6cf00b611c45ac82a902ee050c19382ef11ca239c5ba8b7b16e6047423a8b7708ba1adc71d47d7845e07b2367c2a92612047c013802500b62d642388d4102ee1f5c5c58b9103a62df460b8b8d06e61b3a3ebc1770fae2d9c0c48d9b059a36da3ebc1d30cca1f5c0c48db68faf05dc5ae8b5b16c6305c1b98b5f0d9f0d9c68281d91b4519960bb82cd0d6e366c0c488e111c604745b2411f80b62d6415484711a8205f40bb801914e61994534814306660bbc17982eb14ee047c282810702ee05f45358a67061a215c42a858106460c8418e811d0dfa29d412a820d0d6e29940c88189100a06dc60e86ce823f05dc0be8a6b14ee215c42a810d0b020c74538864b023a29d435b88eb0fae1b3208ec11f023a002a475c5810af21adc22e85268ccb016c6a0817d02ee050c17781d314cd016e23882a916b2016c3328d4102fa05dc475885510ae3594616882d03a629a2475c47105522d6402d8665027635040ba8177004e02bc02b8259061a23fc0e988ea91ff05dc6a08b61155a0aa447f8ab10a0a041c6b281d311d123fe23e835106ba351a332c03902fa05dc53388e511ce2dd401380571aca08f40058b6d16de04749e48b7716e60d7491b405b88e200e45ac82a902fa05dc02d805514de215442b8a731aca041c284850514da0d748dc8a7106a235a470284a706ee37f2238c66508e205ec0be8177027a02a4523808b11fe0aa406b882d185923fe0be817710aa215c00548fd91fe23f400548f591e623d40054b6183a62dfa558c1d317052ab60e98b80900b076c0ee8cf88ccb11c401b813c88e32ac45568025100a350409e804d08e2199419392e68ecf2394473800a8ccb07e40e982a902ee2394473800b01ae4b0a238caad027a015c057804d1562009c40282a902ee4b9c19382f305d61d9c47288e716d2002c10680d727922dcc1ae866508e2355a3b3d2e715622ab4012813d00ae02bc0268043004e16241918177064e0bcc5b08b8116fe2d6c5be8b8703120d4c3b34b61855208340c38b610a0a041c06b800b06be0d342494b6196b20ddc0bb835d0cca11c46ab8ba711fe2d8479780d71c0231e40c48b8e98f336a49698db288e32d64154834d08ea3cbc23880d70b3619f414346658cca166c06b8f2f0b52198a23ac47508e618fc6c94aad900a35040bb817d14ce074c534825514ca4b9c1758aad14d531be6e281fd1a59)) (q (ReplayFast.packedGroup 6 0x21940c9885e803706142c983190302188c19083f5003600041ac401b8306164c18c8181030a188c1a3801b1e5d060e2bc83190676061419f8183005a16140e445939a76004c6774321830a06041904589807e306a232c5db08c9053e5ce814e8b0b06140c183a9005d16063a8819a8af3334c0078d3a873f0fb41af43738c26022a1b8c39326290c8e1918c5f018e2e52191c0c9018a2e7a190c05f003700e400d431d8ebe075218cc3191a91006e2c9853900350c6600b8d3a85170acc39d42778a0a041213ac1bf020d09be01f8092844b1ab43f6821d8a0611da0dfc4ff0a0a11da0dec50516a505d61b183ac828308cc05c412385a2046616690e2822f13e41a240e186524c82068c30f01da05b2066c0ed02dd021e148823904990216157810680fb157435986e1107e1b3203cc35f092501ce27980210b720dc4052405b80b64474719924480b7016c9258523223d016e28f851d2249013e1a589c6809b013c1548073061e036c141804f00e6036c187805b055201340128664809b013c03980db055230b4026804f00e6036c154817d02f20c3c13c805b00fa01e400593c914ba0674047857102de4cf40908b5914c2297c22e8d4e80f30644027807301b60c3c02d8067055201342c48323063215e40bc817d010a021c01e807914ae4b0c52d86cb14be00ac52c8367081608043b887c080fb214c012807f033d01ce02d804f009a05e40be817714aa22f445d802500e601ec00592b701ae0c34154828280e705e40268177009e05f452a802515de016c05488bb198a22f40338d410b12161419183210af2006457980d11606045c3de80730232199c06692b701c22bec03e800b01ae0a22066c8bb117a019c154838b0f4e189c0dd819108162bec03e800b01ae0a2c19387d703a62bc2039c2a9019a01cc57f8afb023b0d9c2054119822e20dc0bb8179009a0064027805b198a05f452a80a9015a009457780d1160622ec45e82a90b1216142c08321063a047457d807d0016035c9e48afd02320e341a7835115f2166c58283ff0bce17fc58386450da1046606b8781104e046208ec1170f7a01340bc8177009e016c66280670b1215e4070840a822f05dc0bc804d0032013c02d8cc502fa29540128aef01a22c0c08e8afb022e2c2208ec75702f205dc45d88bd02fa2954191832100fa002c06b8073037604740c88667051101ce45d88bd0b6216e4039411da5fa05e40bb858506420466347859b1609045e3d092fd009a05e40bb804f02fa29540128aef00b6331403382a90b12161419083190af2006408b8667257a211c3df840b06ce2bfc06686790d1e2c1208bc0e1071616c42dc8b050a164f7a070c2a906ce2bfc06f873a81a316242c28323064216dc08c81bd0c5620343c080170719016e027804d1a8205e40be81770032016c0708a55198a009491c8aef160616dc0688afb0b06305c1178af315e2045c08cc757100e497208bc323064206ec0de81fd03b233b2068c17702f22c242db817702f216242c28323064205ec12e81170c561774406880f0f02189c1c581bb06ce4a0c3fc8aff0e3a4aac06f80d104de345a08bc58906460c642bc862b00e34fb4371405b809e01c402d830f01b615c40b9405b80e2013c026817902fa05dc52a88bd198a22ec0128aef00b616c42db85b9160601ce582850b0c222d5202dc179009a05dc027817d14aa009457780af004e331402d849b00e210046a0801900e606446c88af303fa34a41cf8d250b9e18bc63785d9022e347c934921507a231cc693411786460c8408b875726e1045e694817902ee22ec45e84010b120c642bc8845100e09d4581862f161231bc95e84af1056345c69380d70b7501ce0bc817715de0c8c19081bb0ea61d5c96f876b100e05e40bb8aef08020c8c18c857902fa4974581861315e62c2410086e30bba01ca038c07100b705e40bb804d009e016c5ac8afe819b16c42dc8b050cf21fb2038c49b265e013c026817902ee03846628afb06ce34946a0804f02fa01340bb817914aa009408b88bb117a0974038870b0e3a03346b28d87059637a2066c17b02ee03346b5411783f207f40cf8dbe81c3013c02dc30f01b608740b9404f809a05ec0bc817d02ee2a24522830f00b62bac54c804f02e605ac2c7856b0ae22a6c54a80e1022e2a3402c8a930ec60edc6b78119265e385208cc17b02f221f4253823d1c4d045e0bd804d02f205dc544805b061e013c0b58d4115d62a640b9858f0ae2038401c817d148a02bc2b58a9b021a2a742c6858106460c8418c857903ae018c0e98a8f041a064499786bb0dc6210c42287db0eae149c22e8a9704aa00645458033037616c49ab40e182f205ec0be8a4524724c2a027c04d00b605e40bd817715122bac54c830f10fa05f4522887f01c2002c08b8a8d045e013c05a8583181e163c2288a9506e62a440b88a9306ce01040918e15076e2a6a08bc17b02f201346a0805b02fa291408c8455023a02d41148116823b05e40bd817d009a291443e887f02ee2a240708d4100b6002c1878d6500a200ec0b88a930ad615c454d8a95076e36241658dec823305ec0bc804d1a82016c0198255022f074c547405b82f205ec026817d148a05dc544807f151e350402d81d31519016e0bc817b009a05f452280a903e205e40bd8177151205f4522808100fe) (q (ReplayFast.packedGroup 6 0x624377817b04912ab60038a8b006600640c3834f072a2a9454d80ed155a25cc4da88a5155e281a556c00701da061c55688c3118e235443e8aaf832603247df4aad8a922104555c8911112062441a4aa59252221442088be953715bc07484dc952b0cc436c4a8d8ca21b6253ac349265e15bc53a90f3012529d63288675255905a6161856502d10e8e0c38e2082d30b2c16681531ba61b8203ac0750ad215c40b4901d000e000c097814985960b3489b40758b56001c0c3807502924cbc54a8a8d0ad6059c0b0847b051229d413389b713760e8c891851f24910e8e80e84a7074529d603a8a8d02ce29d2546c14900ea000c049884f151a061c0a4800300ea024c4278289152a019c2a8901d04ce23c417e82cb059a05543a188490dc2271254ac0750006458454a808d0026003c7b380a91de52a560b08a9482d3001c001812f152905262b78567203a001c001812f02922a541659136829315bc2b3901d000e000c09782cd152901d680e8007030e000c2d380750292159c2b78aa90c2e08ac6c8812f02d22a6c168912309a241ca54dd25109a2437a0b4c007000604bc0b48a95a03a1ebe91682d1222105a680e82671376271416586bb226d05262d3861f00ea4cbc90c858d030e497c0b482892196099c4db81490ad623c40638107112905262d5800708f626ec924851d24a101d60a4807482cb29dc84241499536001c001849b0ace15bc0978149080a2b6447d8a050d76045489b4149a03a3eec1688f9e80eb2aa42d5800702ca10144fd807508f627f40a4851d094e437c0b4c1870b4e2a540b487079602185a0a4d01d2446052454a815d07470b2c8954149a446061c1448aa521ad01d620281f90aa2407454d81870a1e15ac0c28a05109e23ec17e87a90f5e1ba495e82890e0e498437c884b136201d40cb81492655059680e85ab000e3ecc0b28fb708f614b41d141659f66061c0b2856b152a0a247cc8267094e26da0b2cfb31f4e407454d8aab13fa28741b384a713ae05947cc4aab8a3a3eea554c5a70c3d2a862d5800715412a9e1bb84bf0cc92a9613389b0954726dc1b389aa9543140427d8476953f0ddc1ba856d153b104c1a24a9b8bbe407254cc3f506c5059600b837b080210140b28a99152a126c9a84a9982ce05741d1c2cb1f3d0596202840106ca116c6198a9502ca3ed454d834507462a6254dc3a71533003c7374a958b4e2a3e30f884f800e061c07593d901dd0596200816502b20b2c88c884f0a020d141d1800f1d61213e003818706c611341a285070e2e0e941d3828506720cc41528a8f07ea07b4165884f03b23cf2547c5a7263a185a546d08500060234009800f1c063cd2545c5ab000e11dc2b38478951316ac00384c3265e15a423d4a77802e42fa53ad0a9216e0584165907294e7061c00c801f003a261c48b85c9039529c60c385c7039529be22e8e0725e929b60c381cb0006009415980ff03920d14116844500c129ae0c38019034e072c48b4a698896017a533ca3b142e19244d14a658b56025c1578df08c9f11341d6864f07ed29860c381cb0a120acc9494a5f830e3f8c7f48e751fe20e1c0d8891e94bb24d449b85b3123d296e11693128c9f11341a285a70832193c2f1932e81a303440b84a59800e000c0b0812494af001c001812d21c929567f981dd1e45294e0918a4e94a333247f74a4fa2c64b3487443dd8bce078c1ee8c98949b005c8e34a4ba3c64042386c70d23bd292682c824720511fae14e87eb0c8e4bda523c2f10c02291611881ee946b40ec69c9052939740ac123905e939340c41239064938f0b2c4d9c2cd1fc125866c8897691ff38dc8fb48eba1fa147487f48e7859e238e168900e917b22bc7b482cb1e7d22be16882cd1e750f5e45781db1eaa0f5c7ac48af9e860f5c7a3485793ee1acc42b88af03c607748a948579156215c8c448b7864a1cdc09a48af9e96076c7af48ab9eee3d941668f5c8ebf1d7c87f48a391a20d44465488f80564c4a441c01721c921fe02280471299218611881ec90bb21740ec91ed07b2477242ed16907b245ea42bc1d923f9214e0c38fcf2012099c816484f830e072c487896112a616ac4a086610c921f7c7fa81b320b120fe76a8f0f04d23bc241bc21718f520ae11180a490330564075481184ce066c61c80d2900b0bcc97347df9cea39ec1238e868f833c3476082471de10e8622283a106bd1ef62b6835f088a164a3c9cbf108f51e4631e848d00351dc628e86f68ecf38347118e110bae47c23afd12d059a44320f3c75503ce074c40889608eab2234408897c8ea726c44d9800a87330e6494f8b928ea31014232401b803611da385d2a9032d1bf64e489cb0b5d006e00d9284823f006c08f41178036045a367c01b255d1b3600d8a348d93006c95046b7803645da332c01b1b71193e00d8baa87d7006c1f5462780363f32311c01b166d07ae00d81ea891f006c247461180362fba304c01b0fbd17ce00d8c748bc7006c40c436180360d822cfc01b0f25165e00d87908b27006c3274585803617ca2bcc01b0b3d14d600d8596877f006c29a434580360d1212cc01b04b106f61c783e706bd035e7ea93ad01ae06f21dec03f1a010d6637483050e010cfe01f85e2867700f40b093d4864303ac154810a86330e545dc40998d6602620c2c5df077d060e28e83bc8303) (ReplayFast.packedGroup 6 0x2ab654483449557244c0c4893c94bf0d9c02d4a5784ce09a47e849ff9236008c4d5424982fe1a8c12484510d420ce405c80b7056227fa41ac54f194e20d24ffc4510b56169c60a87fb07ea17fc6454833868a001c2d3856f01d213741ba8be51829102e4508895000e4cbc07688a9076222641b3917320fa09ac8ab424982fe1a5c35086a30c86001c15a82b105560adc147833108160d7c1ba8079049227940768833112a226444e88a5115222841a8836714ae42ec133920293cb15bc26b483386ea0d7c00380ed106610ec46fc8df13f2008c73f483386ea0d7c932843b10661eec0a18055119e228c4f289f99236032449648a392a20d9c4ab443b830e26ac48f89d30192093c4518a5e84930dd41af800701d21374124814300aa10ec41d832324ca233c48f894913cb062452f48cf93ca0d9c49388cf12a127964968957119f008c0c48e8e8647137441d88df064520ee4f289b7018a240221dc00701d20dd41af88951132227445288a9114222041a88367019642ea124c375000e03a426e824906ea001c07484dd06be233c19188df13ca20ec21d49e5818e032447848dfa17643141c38e98864713740c38323123e274c127907d034e3a62467c37509ba0d7c0c387bb1066297c191891f13a6093c451c1a71ce1210611c8fc2906720ec1b3892713ca20cc4fc483b925a281c4f5883380460d4442047bb919223541b388ce8aff38c4819443b86be232445190328493225444e88a51152220443e85450606032c124440b82fe1a843518643000e000c2d382b105560adc198833908aa0d1405c80b707620ecc021806706ca4cbc1a783630ace15bc32a812f182a4b9c2f382bb0876102c4568703110110ee4cc870311d9102e170843b0f76102c368883910761ed439b8d8f1196233c21883e4881715f42a5840b13c910ee170935d25761b446c7854b11950aee4e188b51456242c46f854306060314124c2d9021e32120bfc6970d421a8c3218007030e0ad415882ab056e0a3c1988339003200b40198455068a15441248655057615fc1d6834f06b6123454d80ed02fe20cc21d8a25116a24e406484eb049e03e40c9872312fe4dec92f807f00ce242c1818156887700cc016833106720b844ff843b113a22842a5843114862aac36883e50f6a20e2555c5e70bd617c431c81ef1585290e02181ed02862224025887c93ff0cc419c89fb13d6152c21889ff0da220e43da83e5008607b40a18957009623524ffc3310672179c2f585f10c7207bc615443b82f600640c3828f06620ce406484eb049e03e4392868326ba10ec2a5854f1246232c0c9814312de02a492f443b8dd61f8c36885e70c7210ec4f2843513e510ee218843b13fd20ce44a89af138626dc4d8817b0a9610c437582e109d61f849ae86d10bce17ac2f8863903de30320bfc551000e000c2d383310ad215c41e6812f25ce2a940bf889512d226bc46389c3136e26ec478854b05ce0c1c063883282ff001c001812f02fe290a552c08324bd290e44688c312fe25d44bb88e905ce153c064830310670444642457f806600b422a8345151220cc249417f82fe24e44988a4311c105fe0c381931c1228b4456817f14390aee019802d08aa0d1400c828f1306224448b89a305760eb42bf8967154a26540bf89a6954b169c3c3c56d0c3d15fe22a85a706620ce492f8083015219640f692710c1a305215dc6eb112205ec4c185510032001c0c3835b072a12344c58a9b0a9603b44ca80c909d603e4341824f0fc6064c218843b12ce263c309899c849f423484b84a52121092635182b7056a00b400c86970d420ac4155828f049215fc054925f05761e1c1274a75910a064c4464a57830e3ffa3c3c0430c86152432782df027207dc39988950ef6021a327ccfd1121093e0168643049e260c4b38917118a064c02a925503a62502127c02d0032061c127891b110a244c45f817b09e20c0402a80fb121e1c949bf82dd04221de4192824d1a7e09a46ae424f830e093c44a887d111a064c02a888903123f8a127c18702f613c407d872526fe1de412782dd0f0e236c0c98ffd04863f8a127c187049e06243c382130c9e236e4a28055118d1e1e49e80551185193e0c983011b750aee021802d0032061c4da8991125222944f3897302f6084c0c983010576234402a895303120b746ca878685770b7c2a681391a7e4aec15d457f8d420adc15a8033005a115435182ab05621a5c1248363075a0d1454585ab0cc6006432185a7051e0cc419c8c0f03da050c610842714ea4cbc52c807f0ace15fc52b864f1322254c49488db1415295e46088c5117e235c46dc18914ad193e16c80190c9e0054555464f8a922214470893109e20454251457f86c62a9487789bb12b626644f788d704320624025857e8493001c019802d08aa0d1454580190c860a3c19883390492303c0f681430c9e0d3c1ca8aa5153603b446d8a07136a26444a98aad1149236e00380ed11b6210446388c1118a2354556c18901923ef246dc891111222a40c48ff725a63fba327c5a7075a19641fc42498b56198c019802d08aa0d1400c8643051e010c02c80570152497c556864f0bfe09244948885122e243c45f82dd03ed09265588aab1186231c46088c511b6092443e4aab8a920b640fb8aaa956325cc4da899112a6283c4528249842e)))) (q (q (ReplayFast.packedGroup 6 0x15b407488e1107624b433790a902d242da350c44b088e178e42c8427803e247a0bfc923126a216400185a700c2243c30580490bde396a051c087003605fc34b86a10d460ad415882ab056e0a3c19883390bc6109c217844b088e112405182bb16060aec43289ab137e087c27a85b71d8206244a2938f008607b241cc26b04ce3b6a213c007068a15c42b680e9084e225444088a901961b42213c3450ada15c441d86d1106600744ff88650762109c05b4833830e20cc74d46d1830e1b4441f88339d1e06a474846d1830e0c041d990770d8b06cc84943b3834e0eca2f1c007030e260c44885e3068a15c42b680e9158e26543379097210a29ac74f45e38896111c22482bb130e178c4ce4087803605fc34b86a10d460ad415582b71276021c2d58007030e0d142b485710ada22e44e280e908f620ec51384250762093c4f080230ef209a474f40878d46006c2238a9f010d178e2db883e810f0ad449d80870147006c222844b085e0adc051889c810f1a5c00d8447088a0d7c225817f0d420aac15d8b03117626aa00dc2b50036021c49385611275021e00d82b1010e263c2b089a6810f0adc15582b50d421a5c0bf801b010e1a8c2a883450bc61b442b086c48da32c0c4d846c580360aac15a86a10d2e1a8c2a88345056e05fc04385e3160627122f1c187003a0c041f984550a7b08e44ff43f3847221921d9c1b104d24612180cce1034e06cc8d040879142158445c401b82fe1a5c35086a3056a0aac15b83310672021c00d8895110a2134450843701462274180888903de07b41fa83f307662c0c205c02111310c0615b801b010e228442684370146227415a888505622244155889502fe1a5c35086a30b56061c0c483010cc64b241ba889900422bcc57c4301856a0adc00d8885056222440c480871142213421b80a3113a0aac44a817f0d2e1a8435183310caa0c04581818900422264226834508162a2c41943179fc606c47f84301828621f40228f2281470adc42682b5110a0ac444882ab112a05fc350864300060a3c198833907a2028c5218301111201840c48f228603061c0f78a470bce22c411c82f905aa1de418b81b319c1028e426821f02fa0a3c1988339116a1bac170854b0a7a22240f781ed0bce010c3688839107a1bfc71c80a30602019c92f888c8a7b0f4400185a703ae062402485f100c218347a4401b810e05fc34b86a10d46190c0c382b505620aac147833106721b1443c891b122e249c42c8437003607b448782dd043614f449180490bc6195449c89f50be23d447b282691ee9178e494814309e2151445f8cf114f914f6226834507660ec41ad932f1252178c2b784f11262238449d853d08bd006e15a8879124e021c42c843705561b140bf86970d421a8c2d58007056e2bbc00d892295df010c15a88590562245c155891b02f605fc35086a30c86000c147833106720f4403081ef13ea19545238929126a13c42a286ef04462c224fac5e707a2169c3038b3d127121e63c686c5010e05fc34b86a10d46190c00185a705620aac15b828f06620ce400e886510c621b44fa804315de21ac030843103de179c59b865510f2181c59ec2e10a96114c36883b310720d3c3da83e4966f218c0bd85ab0cc621bc52384f10a8a21dc377822116130be49bb4aef8b56001c00dc44d07660ec41ad801b10664cba4fac863030e07b442d81890472338242bc94d10ae27d2558c9bb0472266246dc1a91d7d1e360bf86970d420ad4155878d1236236c73d478d8f1a3a140d48e7491b7236c3c6c1871ced1b16043817f0d2e1a8415a82ab0f1a4c549d1847d0d8a26ac48f82bb156220fc5778b0783523ae2362c6c50046007c42c46c586ea2ac45778edf1de63bac77786c50bba3bd2577ce7511b6246c0d48e8495630dd40c392551db63b3c76986c50bba3b723c6c375010e05fc34b86a1030e0ad4155878d1176246c42c801f107e2ac446d8e7695633ba41bf8eea91b709a4744483f830e20fa46bc1a91d9a0dfc76748bb830e0aec3dd8e85106b06a473b47bb9d7a33a475d478d82fe1a8415a82b1055626ac48f8987057608e43bccaef1d71193e493891f06ce24b215dc01d0046219a124cea11d260b44746408782fe1a8435182b505620aac15b824915620dd49d18087113222544488885047204c657c8afb15dd021e35186a102fe092455883750d2e190c2d58007056a0ac415582b7051e0cc419c8b0703ae07bc0f6805527d2010c02c82bb0caa2a2c23b847909be14e4061810d0c9e1c0c07b872525761de409888db05aa021a098c2df02611c0e27884f5139d193e48b8987118a2644011864e8577179c55893a306ea190c2d580070b4e198c303845718b60d1403382bb0d9215ac076883b0e061e344c3926511bd1e3641a884113851c0e1ba88c90f76237a15dc5ab000e11ec2b782bb0f1a235c38188ba960f092435186a102fe2ac49d183750d2e0ad415882ab15e12c1692f861a95e32bc44c18917130e008c581cac315de2c040d482691e1d2c060c3925515ff0b3476e4aef830e2bba578caf11236247c11c8afd95f63ba4775837f1de12bee5f08383070e480a57cceb922ae0e0c8ae4af39d8a09a475a4af1830e2bc44ff8023047225240c48ce095e3061c5618189128a08e4577cecb03523bc2561ceb71bd63ae2558c4550762) (ReplayFast.packedGroup 6 0x924132801b030e0ac415582b70b1a14f421d883306ea099c3c68ecf11224994062856f11d903ce12481810372099412d801b056a0ac415582b706620ce401680330a0e4ab41a286670aa221e498e8aed24be01fc03380a903da18ac07988a1140a254447d86e905ba086453140f3851e03cc170817b018a1452170c8b9111222043748305257e0b7410c817725c103ce03383450a7a154414780f311120b840c4907a81e705ec0798515921a239437483050a2903ce18181570e7e1a0c079462b9122263c4d388ed060a4afc0628dda84930adc155889502f60ac44c1818104ca096c00d82b5049200b401992ad10f2199c4d8828f06620ce498e8aed138a497c03f86e9015223c40f6830b128a145695f82dd04324b82124c2ab0562260c0dc89f8830306e4132801b056a0ac415582b70d4a1a6c1a2853d030221e42e18033037608863ef8982837714549cf8e9e830316c40dc825b0036061c15a82b105560adc1478181130626c43c680330b8626fc110843503761d5c403862a8303060413286a5068a1a6c0dc82b505560adc19c8249148600ca36bc5a70c3514f600380e90ade03b2124c007030e02dc76588391d22059c074418184ca1a941a2869b0372096c00d818700060ad415882ab056e00b40c08ecb0f1a260c579883924be38f47484181856e0ad401682650d4a0d1434d81b90b56001c00185a70556060404688790ade059c0b0856b0b864cbc1e7847b049214544d889ab136e297c4dd4515830e20e41388ef28303096c155925f03020aac12d925f0a2a0adc15a802d0372006c158853d130625a40368e6d1cc2091c732453d8fbe2bca28ac9b1032625c21acca75112906e6132825b00360adc00c8359068a06e428a884d00422264521843a8a2b09941ac83450372006412d801b0b4e0aec28a843b8d4e0ec41d9c4cf265d0d6600c825b003616ac00382b505560adc34e84fd0a0e140c352932f01da4c5423b8359004610ea1acc1870602225445283b325b906e645d833904ca006405b893904b6006c0c382b505560adc0dc83010e1e14f4170c239112906e62a8833904ca006405b80671272096c00d82b505560adc14783310b6229cc44a88a1116222e4374830515f222040bb862f0dae07bc45a888905c2062410c83590f061d5c96f937b03724afc138815695f316ac00381870006169c2b781610ad601fc1e7847b115a29d47044a738d360ce41328019016e24e412d801b056a0aac0bd802310f2170c4ff8a73019203144e9856f11e529ce4f083050dd20dd42a885ab000e061c0018a73012625ac2b781670ad6064c4e9847b049d29ce033800700060a3c198833900fe18bc47a86d703de055c4ef894926f60b8410c878292730064132825b00360ac415b8339112229cc0118863130e02dc28383450e1e22ec2e1899c9177188443c470f8a0e1a9c6da83b084cb096c15882b704ca24e44488a730046218c22a898684cb0adc15a8aef0b2a096c00d80030b4e0ac44fc898f11760dd44c3826508ae11444ce85cf07960d7c4c585b71dee3bfc781835124ca0edc4c893f91331099615b82b1056a2bbc4fc88911176261c27a898f0556260c2ca842f04b6006c147886315e6087c92f8067152a029435387790e1e1c4c33392df0d0603e413292bf134d2bce431898f030e000c4b3808f032601b473146e7a4be019c3734aef805a115401949398b4e24e4545c4530c2d24e615b82ab056a096c49c818715162a5631a85ce951708e41804939912a27fc00e845510c91e367658ed9048e3ad234bc5a70c6a185a12dc2b50d2e24e400d878d0d4e096c15b82b1122e27d4521c5c310f127d601987de8d2f1e3449c82b1056a245c00d82ab056e27d434b478d84b60ac415a891700360aac15b84fd0a0e00cc3c649f58b2a111c22485cf0d4d24e634e89f5056e0ad4521803308aa0d1444282ab1236006c2d5893b0d0a134c2b7856711c224c40628a9512721ac47e94a6ba1a241fc12390b09487096c15882b5122e27e600d87de93eb0ad412d82b1122e006c15b802d0fbd237e42c802d124e221448d8007000603a4470808d018a01ac72f478d910a001c07689f908133a3c74a82471d39096e15a82b7110a0ac448b82ab08121a8412d869b0f1a22ee22988798b4e185a3c6c8850d42246c1ba891f003e2164228835f04722bea12dc2b5056e10243c682b1122e0aac00d86a70b6222140bd891b0c6a24d49cd86ef08aa21641118c711012096a204c2b1056a245c15b88850556246c00d800710f21024076892d13f2021c337893a8f7f42bc25290b288131e3400d88790d4e0ad415b82ab0562245c34b83450aa2221448d85a70ade159c470893b126203141818409123e14562e1861688131ba44708927003205ec1bd84f5003e10cc2e7885918b6019c0ab874126f61d0c3df878b10921fbc28a840890f30adc15582b50f1a0d142a88019110a246c19c86670d3620f4267856f076224ec470891f060a031400f8859016e019c6ee483d8b561a1234bc3450b563e3434b478d80320ad415b8885000e0aac27e85070a061a9407689f9123e0ddc98a88df07020e0c85e4697910a246c00383450ae215b449d80e9107624b4051c66f010f42dc842824721b9006e00382b505560adc35186970036021c051891b110a1e3435083450ae2)) (q (ReplayFast.packedGroup 6 0x2ff455c82a301c6019c04d8d7701f6010c023872917ee1bfc2cb8c010bfe4c741d283fe81c7027409a87330d0603dc3e680c302e62daa04ec10d1055026e17682f10a122ae42838c0305461bb427d8bfd05e62c54271858d02f20cc41698333064e019c0718047013602745fb8201026a2084086810f17fe2dac0b780c30efa156c9728bf884031ccc39b92bb0d060c943f087cd05f6156c5b58beb01122fe2071c509157200745dd80190a0e300c15184fb17fa138c09c872f0e661cd43b586830dfe03dc07180c918022fcc2e38c2f039e2fac0c882fb042a08021adc2f305e20bb458a817905a60ccc193874515720d6c2c684e30a0e13ec6018bfd0dda0a8c4ce8019017202dc02181390e661cdc39c86830f9a2dac03f808117d62fe417d88370ab60c94600858b042610c45dd8bf70b8e17fc9e6499d85461bb42518d77021a043c021882b16d602e403f816f00522fac0618bbb05f6084c18a435b85da0bc43a28ab905e60b4c199834506b6303c05c8067003200a45dd829f162a0ebc251813509d61cbc5fe937b13e90ebe087811316d615ac5ff435b868a0bb4178894312821d1455c82f3162a0b4c021835b003200a40548bbb053e07dc5fd83af1ac600e405f936300c50ebe17882ed05a60bcc58a81f717f60c9c41581370e5e1ccc96f937b0d060ebc5b5856f02d62ff406184eb01f10ebe2a882f105da0bf40a980c7133a2ff21adc745066602dc1a2803700ce010c17682f115720bcc58a82d300c60d6c5fd84f102721cbc399937b0f9e27d41d7834f07ea121c4fcc6430da90ebe6d883ae93eb15442b7856716d62bd4458c2fd02a90d6e1ad8db124e51d161988509004e042a2bdc38b05e20bb41798b15021e0b4c3a2873c87170bc4176843507162fe417e82f3162a043c4a08943066615ec2a4854d0a862fec5fb8bff0ad20f04364834517fa14142808ab917ea031c15181530e7e1a0c2048019003e29e405c8051001611b4299443585e20bb417e82f3162a043c2c78595086a15345fb858508a2113c2228bf514f230045fc85b300d605545a88740886b10bc17882ed05e62c5408786ed02f20cc43ac843526f61e2c27984e909ee2fd45fe8ab9089a1cec4588bf6886b10bc17e810f0dda05e40aa843525761f8427984e917ea2ff42bc845517f201ac53c4759821e1bb40bc82d317f613bc3f08745a57604d21c5c2f105da0bf41798b15021e1bb40bc82d306660e2c5fe87590e8a1cbc95d92df26f60554033806b14f202dc00c899d17f613bc39887e1157210cc0138bf4933b0bc417682fd0d9224e65ff8c05100f1aec371475985da0bc41c58bfd05e62c542a4875909f22fea3a2c2ed05e20bcc58a8435821e0b4c09a438b85e20bb417e82f3162a043c376817906620b4c19984e907161cf49bd86fb257624e409b87dd0f16010c5fa8437086a10c453c8c0117ee02e440385ff0e8924e6199833105da0bc41798b15021e0bf41c5873f0fa613a42a48bfb0eb214142808ab917ea031c1b3870f09691d6617882ed05e62c542a18bff12720d121c5c4e90dda05e40aa815300ce01ac06180c714f22ae405b80250032009c5dd8bf50b7210cc1b3838b0eb21f942a493c917f524e617882ed05fa0bcc58a810f0ace2ff46028669257e21243a181530186032c0638bf316a62ae245dc6550d5522c606182f105da0bf40a9873d25761bec9bd8595085e0bcc58a817905a6153409b804714f2115c22a844b18022fd45fc86ef0fba1e2c5fe84f309ea300c55c86550d4e133424a482b821e044c5b58bff0ad605c2405c2f105da0ccc2178439087e2fdc60088078bfe4f349be83fe8e1f19a4602455f818a0a5407c42e3821e157c17146e7856e142c08446d187aa1e8440540d581aa4f221add27306b611341a284c318211a9e28582b70d551a9633786e0823b156c08e462b82f613dc3f44597888620aa28ac5970a2a479c0f18f568b2f45c47a281dd228d14560ed81d91ee5131614d80fa88d313fc1a2443b888a4c5a204c0c701f10ac6220829b08d1099631f84c508f504ae222812a839b1ddc0e68535073d096e244834483034a5436483c8828317941f7859681e74a5c9df40a38896050200dc2b505620aac15b80070b56006c12d80f30302163c2c685690ae215b429e847b0d0a1a9c13280a3112a27fc2e18408814716ac34280a31076220406588a8814710ec28a801d112222e405188a88a2b21ec43980a310c510ee00c8339154a02dc332843b034e064c84289810cde25d221dc187049e41dc8459095048e2652204c0190b4e0ce444a801d10ca1fec05b42658302163400d82ab01e616ac2b686850d4e0adc29e85710b4e0ad41588265005a00cc55285c30c3109960c3826503761e345638e9084cb22544c1883b0811060607982b505560adc0c08895081627fc132440b8a0e111c1a2426585620aac0c08983056e006c15a89f4830303cc12d801b056a0ac415b8181068a10bc225844708922bbc2e782490fbe218c4ce82650b6e261a132c21f030e3b54373819312cd092615d840b1099060612d8007030e0ad415582b70d3a13f428386a501da00cc3688181060206e613593068303061c41c877881e7096c003818705560adc13281b903020924079877908760d1434e84fd107203b4419443b8372060412d80f30ef2) (q (ReplayFast.packedGroup 6 0x113c5fb80470a9a0cc42ca845317ea054c050844917f205e424c84930caa300c376858b0fba15545fe846717fd028639c92cb026e028406ac0670139028e17682f1180a0bc417682f3162a028c5ff81130a86026c2ca833105fe1aec2ab80d51806195445d86670dc2210c3ed852708b6125206ac55705e20bb435d82ff05e62c542a186ef013610bc0bc8331086a2dac37188490fd218ac2748ab904022ff2051c2f105da028c601809b0b1e10bc06a8451089a111453c8bf517f2088c27985b301c61b542f383e90c5a14cc401845b08ce1f445fe83670ab61c3c25840e385e2026c06a84510b1e0bcc36980e30a6614e4246930507f9038e17882ed01aa25044a183c30ca5035617882ed0146300c04d858f12820bcc58a894306622fdc2a680e30296119c2998537008230140f9857509ee10d455c8b6b01aa002a0f9c3b508ce0bcc17882ed162a2fdc2a686ef013616542c7842f02f207cc26b8365081a2fe42b0840683e70bc41768943128239020a5c2f105da300c5fe8c0509d21bbc04d842f05e60bc41768b1502f20bfc334855d25dd038e178862101c61b52051c62101360bb417889411286195436a80a301c7178430540a38b1e0fa42fe853308d616ba04dc2ed05e20bcc58a8331013615cc2be85490a9a2fec5fb8c0505fe028c60185030caa22ec35786670b62038c60092bd108e202431285e70da9038e2ff86d481470bc41768c0505e62c5404d854317fe15245fd86c90a9a2fdc2b9894112860e2c5b5856b068a14042828ab901c6028c60040e385462fd45fe866905fe0c6c976881c814717fc36a8653091e17941fb409b85e20bb460280e3068a138c1ad82f105da026c5fa80a3180210fc24f82f3162a0b4c1998327086e300c2d983af0bce10ec2ae8bfd09fe2ae482e86dd029607cc312443b8bce05e43f4880d0c4910de271817909fa142c5fe8ab90aba1f8c2c58a7d0d061ce40218135021a043c5b5816f018603d400c801f017229e21d7c0e3068a0bc417683af17f60bfc04d8bf509e6028c600843f093e0bcc58a817905a60ccc193843b17fa13fc55c857b0ac215945fc8b6b086e2fcc33585770296088c10b881f14f22fac95d8083013a04d22bdc2a302f21f8c5428a7d0d06088c02180fb14f2006405c443b8aba19a43f4882713f21a2a1d7c2f105da026c5fa80a3180210fc0718117068a2ff4282855d0cd21ff455c435b85e20bb404d80a31802038c24f834506b6138c2d882f105da2fd421f82f3162a05e42f38e490c4a13f44068bfd0fd21574602435b8136038c05183450b961a7c36a40a385e20bb40518c048403037439d40a385e20bb41008c0301c60ccc17f8345075e2fdc2ff931d0b62028c08b850517fa2ae42ae8669257a4d840a540a386660bc417683af17ee17fc98e85b101c60d141ad82ff01362fd41008c0309e6127c1798b1502f225044a18331064e10ec5fe850d0aba19a497792bd086611044228bf914f24bf4347829705422fcc5dd8025014602dc1438037237d10ee17882ed17f617fc17f82f3162a0cc4169832709fe2ae421d866b17e61a9c5b5810f0aca15ec39881550032007c0338c5b14f11a9e073828688770bfc0a5881d103e4b7c95d92bf104204e45fc8bff008610ea1d7c0e3068a0d6c17882ed0402300c04d8bf505e62c5416983d1075e15942b0855d16d62fe45fe811709fe2fec55c8351086e2fcc335835d207d10de57586cb0102043453c801f0e610ebe17882ed01362fd421c80e305fe080460184f3093e0bcc58a817905a6162c3c5873925be4af4334866b17fa2fcc08b875916d604d408686ca86b7038c1a2820101c6026c176835b075e378431d81170cf90ebe72486d486b7199c17882ed05fe026c5fa8201180613cc071849f05e62c540bc894112860ccc193931d0bfe50145fb863f08724bbc2b285610aae15745b58bf917fe2ff429984c1084605ca100c49f05e20bb404d8bf505e62c540bc894112860cc41998201263a1b4c2ff8c050d5e180c3548bf709c613f455c94050cee10e45fe8bf30aba0a5406487148403038c24f82f105da026c5fa85c5177630141ad82010d3e0d121adc0e30d320d12100c2f105da0bfc1798b1502f20cc416993430d561a9c5fe84e30a062ae42ae8bfb00460a7c41881f701f629e402186830bf6202c3f140e385da0bc41798b15075e154404d8bf502f20b4c0718a7904022dac17e835b109610dc24f858b08662fe42b48938893f0bb417886e9180910de2c6855105e20bb419884ed09e6139c5fd8c0317fa22ec2b3866717fe301435d86e086b70b4c19987390df604dc458804300ce02d2100c3af02f215c42b78c0517f22ff437487dd0e7204d2071c2ed05e20bcc58a83af01362fd4169813508822c542a881790e5e1ce407192df04022dac0358bf90ada30145fe86e909ce162a0a9c019003e042c55c409b85a60bb417882f3162a0d6c53c809b068a0ebc09a8b15068a0ebc2a8872f25be4dec3ec80e304022dac17e806b02a62fe42bc856917fa30145ff86bb0dc212a429342018aa215ac5ff8c0505fe201a071c72f0fb24dec96f8739162a0ebc2a8817913ea2ff44588b6b0ad615c45ff8c0517f21ba417f86bb0dc210dc293849f0b15026e17682f106b629e41798b1505a60ccc193858d09c6141c27d85091806) (ReplayFast.packedGroup 6 0x15140258801258204e20bcc179100e31520bcc17916622d145a58a97039f0a443728305019208e4422877f04e505e60fb8179039e20220bcc17915ba2ba457184390dd215742a6846385fe4bba0e7c1cf1926200c63241cf8536153402581391aee1ccc00c8683039e1d9431287cd17c6030c0b98b9883ef309c6478ae718fe31ac2a6804b053608e46bb9029070e40820efc35d05e60b4c36081df03ee309c62a8bdd168a2b9c14c818908c507de0fb882517b22f243268bce83ef0bcc169806518a22f146218b27159e07dc62441df85e60b4c36081df00ca201c6ab880b0a272cac59185131641202e3ed8c53178e2b446228c4d03ef012c149802303ed1f6e2a486e90aba0bfc95e8843108a4aec34187db0c4a04e40258c3e8fb72b2c564804b0fb5201e5668c4f164a310462b8c4702f6153418286e90aba202a0efc1df100e2cc45a58b0f152e1b9418286e902f64b7c58b821925a9201e6ab8825161a2c4c58585138a8a1ba42ae82ff1015077e403851314a21524412881503be0a4414d8ab4902b2f6c5e58bd50c9b08e41a8902083bf05e4374855d05fe4af4421884b257638e40ef81388a27144c5eb8bdf179a153402586e90aba39ca289c17904320a640c4846315d2290456a44638ffa3fe47fa8fe90c9a20543e4801108c6309428984a2900f05e4403881f101220965288a490352068496e481f95762b1455f8ac1157a1ba42ae83050a8a202e21c92ee9013302c4018c28900f2f0c5de8bc115662efc27288038dca37bc31247fd9fde415412390268dcb0c1437245278a4e12ca3ecc3330db119463fe86a90ca217e62d785f9263a0ccc3ec47fd86720cc498e85f9151a16ba3f1c43906a229ba1fdc6e905fe0fec96a47dd86a2157437483050cde383c97747db8872355c40085451b051f6636c86db0ca250122fec5fd0db51f3e27d84fd1c911ee62c7859509b11e9e1f383448f3f0dfc48f433f867e00fc24784110eed1df626183448ee32e8c02f475988220f2a3a2c37706ea0e861d0835a8e7702f425d80ff01d91ce629682648e6f176c3b847358a0a0d120a0c03b02811cbe2128a9c8e2b176c20287708aef112c2bb470f896e0d1237dc5670a711bd618781248de7081c41246e1996e32cc66746cd8d4e1b2e00a80111c9d1a9e73e800d1e551a96290852323d51a2e6859232838316549744051838201420c0d32f26da0602329c4c908f611dc9978ca10ad2308c1a2462ba5ba069c5284625852a032407b46218ad211141a246159d4e43ec1c191008b17141c355435b8ada164a06bc39309920dda03dc5031c8d01460cf834707524df493480d700621144797807b00a20d6a2bec327066608322bdcc23262915de0418b428683337c9f4856907e20e7c1a083630aeb14041a24573844e071c194820c8aab1a249f7454386ea4cbc1c884d10689149e3e9884484f7006c13d868089df13bc28bc37f278113be7559120896300cc01684550759127e92b82cd23dd126625f8d9e89071b3423c446b83a6453221dcc6d027110de2ae86a4886b036c0b9410f85b2043c0638c84880f1524379813487fb01a418385730afa185208ec43302390fa60bd85490e290276324809c87871ba416a86bb27750ebe2b2806f1bb90e2e181856302ad0d6e11480b48373295c0dc8fbe86373ce44578f3e858b148c67b429d89f60d12100c009000a04941a6834b21ca241446c810f023343a408c90e0808f011c72741f398e205342cb4153801215c42b680ea82970ad412c40e381c6264c3238a1481c7192c32289a081b3158421987e881ab13b41a892f28147170c95140a1846e4c0a04ec29d0d21026e32a86ae80cb0bc4176809b00ca29e422a8bf501422fec2288bf706a2115c60086ef05a60cc41798b15014615242c7842f02f202742c587e30e721f3c09a8821090604345ff845b0a6d027617882ed0136019453c844b01c50196050809b05da0bc4179833105a60c9c032809d17ea111c071409d864e0b4c19882f305da0bc404d80a100ca2c540518bfb0a9210bc06a809d026a1ccc39a87cf0f6a052c60080d917f211145fb804706a2200424183e30bd2145c37b40d985da0bc406c414b85a60bcc17882ed162a02845fd854901360c9c06a809d026a1cd43da87330f9e0cc4051844f17ee011c1a88801090e179c4fc40d5864e0b4c19882f305da0bc404d80a100ca2c5403380d501c72fe406cc56118090356222844917ee300402380d90f3d019658a80a317f615242ca806502162ae406a86ef19aa300400f845317e903562ca842f02f229f42c580470e722fdc09a844d013a2fd4033815327b9019658a8bfb0a9210bc0bc801900ca300437787e50b161bfc39c859701aa04d2032c09517f62c54229844f17ea0d745fb806506a2011c79540a397f615242ca857509da13bc27884e517ea300c55c8bfd08aa114c53c8c01180a0bfc0518135021e08045b540a38e5e1cd496f8809257a31c433385b10d59028604d82f105da0cc40518c0108a6113c5fa80a109e613d46018ab90caa1bd430140a185e60bc41768b150136028c600844f17ee153422b8a79008e11245fc845317ea1654217833105a60c9c0a980a10f72038c3d3834f07120b141b38bff17fa01e6233807881c70c9c16982ed05e20bcc58a809b085e028c600845714f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9361a6834713a220944904201868e0d2457d802304722472023c657006a141c285850309fa1a5434e8005279e18042ff858d001216a41a6834706962f4c36c8533064e0bcc031812d04020a040db8033049a17ec0238a5101b2076445e40478066234c4e888a713d224ac4388023008d08060028009025a0d341a3834902de08041398af50562095c06c8cff1412472425391cc85630d341a3834b14d638bc7e283570ff9095e12b89c884e7004c790424d869a0d1c4aa8943122218ac3ef41758dd24bba01ac657006904e620f8c14813f17fc1fb4065831217e201ac065030e006c0db85ab000e00d404f80f1057605d428185070d2a11dc1bb9315006604e412687df1322261c52888d71dee342c784424da62a061c011862b139d04e698a80070b5611dc523890f122e24a448f8a5101b2076c09c8a350bfe248a0bac5ab006a0aec34280f1030e006c00385a70d5e026c1a281750456093419a41758b560d14342817b01e2061c0db8a470b4e4c7426285e70bfe3694186836302ea187c2588703085632ac139890f122e24a442c892d1246247c10d82b084e7061c13942bb81e200d40c3801b036e13f433c86af01360d142b684cf0ade0c8c2ff836302ea12c431984c515da082c655822504e70aec270422581e2178c46f409f80ca00d4112850b0c06166c1a284d3013d08960328035030e006c0db8a47112222244428189044a08ac11b802d04e619e404f86af0fbe141c1244273805a221400d85ab030e2f4c34283590d2a3ad41a28249099e0ec2112c0651122061c00d81b7110a0a6401a8667148e16ac139822517a61a1444a8695068a15b42b782e11141089645c86670cf208942ae88a884e7019452388891122061c00d81b7110a062401a8007060e19e413f8273013e03ac10686af00fe2064283802d04923a8c4738a4e860f006c2d5853d17a61a541a24273a63a17fc01a8a47003616ac0038679013e1abc281847108ee22941b180d8836f08d40e4409f8b5600d43428667148e006c34a8655068a154411280c304fe131411b822b013e218c4ca8991134e22444b384e50e220c244768c31075e1cfc4c787d30ad212cc22e8998813f13141158235046e083c06183450aa2291c001809f12ca24ec4c0887b11720b740c4829902fa1c44045890d060e30c4034937b1a321e0a04fc6e9098a08d411b820f01860d142a8825d148e027c555893d12ea244c4b9885f111a0b74272829902fa1c4408588e9003200c4185837b064a1c0421d87a50eae055c25a81b700d633ea04fc6e9098a08dc10780c3068a1544523830904e61c440858019009a027c14c843b25c62394618885a88771ba49bd92d4813f08d411b8333041e243c21d885911c21d0403486ff013e010c0228143117d131698e86d304b110ee11b823510b230c44704273800e0d142d3824d950603aa112c01b030e166c13c8335112222e444482f7061a0c3c0e486e905ba22344408885042205dc95e829925c100d6523801b0b56001c0c381f704e61fb435686a9014608942c684e32522190c14480350c26189412688a91122225445c8889111a19bc16e82111ab62902126c1870512291c0bd824d136a254c5038991143625cc16e8211148109360bd818705120ddc52384c5144e255c4db899512ea0b7414a8211087606e43bd824c898b05ec0c38289148e1944064894512d2260c4e282dd04220c2414d86e90aba0c9406a937f135e13142ff93cd046a27fa328c17b030e0a24127864d128a25a44c189c505ba0844184829b0dd2320a326ca571f8518960c3828913c226ac44c89d3019219bc7e84035830e0a242d580030b4e0c8c2ff83cb0a6600d44eb86fd139e26ac4e6889913a60edc22e80c9219d00d600185a7064617fc1e58377262a00d445288a9115a227445083b706a20d9c91743238b4e305201ac18705120ddc52386d3064608dc11a803515e10c8e0c3828906ee072412c8aed00660c44191883b119e49922fcc5130f760e1c1c0916e898b13c426245139d76459c0d8913c89c33a1441a8e7488c7394472c8e5503520dfc72984e11cad035621c854501a910ee37483090e010ac6024854508720ac44008ab70f621ba42ae87e086bb1ba49dd42738caa2cca0fbc50b056e1ab20efc2b50391073e2a284ed0fca1ed44004179834e06a477140d994961c348f940658ca2199c34386570bf218ec31f86750cee180c9e785e70bfe18043ec86d9064e0b4c19882f30d5e163427185030a0e0d740ef817900ca0364087823918ce04e462f410fa04e40b4240902081b3355c0e780d9021e04e61a89021207a40dc12392d0821f15240878c1315be3184025843b0c49043e2a4855d021e301c02582ff1c7e04e2087c5490dca210c42292bb0d0604e4312804b1579036608780d915b6200c62e410f95ca31a414d862501920be411c8cf30e4503662a486e90aba03646048ad305360bfc3c792bd25de043c53f884308662e5c95d8c63010204e4021923881b31ba42a486e51482210c422884925761a0c06c81350c4a2b840868abf0c2614dc1088821186d073e0e781f716822a4c4018b2e839f2ce459681cf152107de2a2843906a207dc59a8239204107de374855d08c501966ab82f305a601940fb85130fb6314c5688c45189a012c3128dcb100107de6288b271892) (ReplayFast.packedGroup 6 0x99c165925488bf139422f89d288ff15242a288ca88d717bc2f88a3288c7272c7f9445f89da139c503443b882e0d12203c5ab0b4e0f7c1eb84630042216a1f0ca650cc10f4e0c385f907a606cc0d391ac87a7061c1d88ef687871b8c3f7855d12010ec646b87ba862f0924419420789c2081c18b43af828a126c41d80cb11290c1e2b28ddb0dbd0b8e2b3834485c3141c1d642dd895209c44db42bb802e48d20d0c66f0a4e0682158c5131dee06a476640f7a70203da155cf1903ba3e92148c3ed073e14041b1427f855e4f2213ecd331ffd04e62c785e5027109ce01b80a91abd095e1c985cb0a060dc2126c3930e89092e0468c89011d08c61a6863f2809081e0d381b3200d027e7e3809f1fa107467e781d11f9508060d98a4883a312047e240478a8a011a0d0c66f0dc9064e2c693f282230a6c16f92cf0269027e2528fca8137010429b40478872011a04ac64b0e4d01962ae817480a7014c03285470a922cfa032c0531676153c64840538a8a152c2a68b48808f0d441f04035808e0d1401a834b068e027c1a68047012a014c032920923b60b3492040658342011c032803506920d1c1d68111006208dc10084c5069a025404d834b013e08c432b8009000a16940e8830d061e187c2b4812f032625e44cd893313e225745068905145e084c16e829908721514276845e8223011c0d08643006a0d2c1a3809f069a0254029806501360d2408882070496095c3dd424b8aa20d1c1258ee1059a3bf2125c347069206cc1c1892b124a37f46ff80d4840f3bdc0079166840300d41a58347013e0d34023809500a6019415581d12071068601a834b068e027c1a68047012a014c0328349075a195c30186af09620aac12681a103a2264c48c862b1ded025632a849080a7011c032809b006a0d241a383ad0cae08c41258273012a1abc029822b046e067c01885f8812b0adc155820080a7011c98e83450da600d432b809b00ca08c4139834d001200142d2834b0d5a131402986cf061e187c2b4812f21ca27c41a88a0c80a7011c03280350cae0d342d4834b00a60744342917922fe461c2b3851d0129019615a82350de2077c35684c5040e019498842318462180498e4273849609cc0c4899306a22632139c95506a2253a125c92b06a224920e8c053006a195c04d8047068a092c10081d103ed095e1a3834907060e1c8b2420183420d1c1a484b10bf2080448c424b806a011c02983450cae092c04d4193869a0d1c1a4834b0325092e0d08347069207440fb84b1049609cc17181b311ad092e1a6800906922a6a0e8c34d00120d1c2d48349000a0d2c342856f0ace04bc04a8193a1de0dfc02d4095933608e44de4053806a068404d8349068e011c1d680090b52001408884b100620adc30181f7012a08dc262931d064e1a141a2856d0ade159c2698aed025e07e40c9805303a2455a029c34d068e0d2c1bf8053215a44249029207080a1c220e8c3490696467c71a8bb483270d1c60c920882230d1c1a48afc813700d41a48347008e0eb432b8989013626b411c81110c061bc4258892103420c043e08b070f19044601a8349068e011c1d686571312026c4d6823905aa19544e88111056a08d42628ba903bd04463218349068e0eb44c489ad05220d342d485a5069624840d0830102224c742ff86010dfa252c1a281890aa245546cd824b22b645646ce847f0ef60f4a088c921045608dc4b6803103263b2a04dc03506920d1c02383ad0cae262416a82ab27be1abc04d867913a2278c4ea82ff09ca0194490811103a208c411582371296067c4b680310312074c235913903623ada0e8c2ab098a09fc2cd411186920d1c1d6892113c61ba42d2889b106221a411b8cab098a082c30f842b068901961558235098a09f40ef4047806a0d341a5858d09fa142c283804704ae1a8c170806513aa226c0bd829b02220ac40e88235033a4c74262896d0c020bdc4a5853313c608444ec855d0785044644d89d5001203b415d89ac80cb0b8412b8047006a141c285850309fa16341a683470696044401981d103420804183931d0bfe1804032853305c632e40c48959129e1f8c4ae43078402068400480ed046208ac1718189128e222c49f8aaf12b10b8e00480ed125e221c48e82bb81922102100c1a1068e0d242fc87bb0402221a032c34706922554032892a83a31a8c15d803482230b8412b86a3006a0024283850b0a0613f4271858d069a0d2400285a5069608d498e84c50bfe18040ef853303a2081c988830f0c3e04bc0e08805066e0b8c4aa88d311fa27a4506804b02220c6a171c2e313e227b444f88f9129e2334089829b018e0b5c20342e3800a0024097834d068e0d2c21c835121de241450f895d145e236437482e285c3095c35180470a0e140c2c680350012195c1a68347000a0d2c4c4899305c208d498e84c50bfe26340ef853306a2081c4cd931121de0c3c09742e1806a142c32b88930a0e262435184fd068e0d24019891900461eec13982bb8562067c115830d09890ac627e800925220a22139c8931232008c4cb8009068e0d2407689850342032446b8e9a84af011c32b80350012141c285850309fa0d341a386a9279e0ad415585ff00660684076824d1312265c4c98893131a261448c8351019218ac74b424d80660d1c1a487df049a2bec1008239112d)) (q (ReplayFast.packedGroup 6 0x1c6038859c89e3114c2e18034833b089c0ce81c687d3326c1ca93af06b60dd216dc4f107d101f616d807c9033125c45d432d888e0cb20bfc44902fd1dfe138877e8c032064300430786160c1a0d0c55d034115ee1c8857a91db176c57b433b8b1e0cea039c44100e520660618dcc87ef11f41fb440989d6102222fc47d08bd064e0c986208c7718ec6ec4435861e10d221bc0bb10310c16182843691cf15a497248e588520dd20d5c1a70355237e05d80ea91bb07c411693a691b709ac8d747b98d0a19fc3dc856f11b313f41a248d78002082404948d39c323f9a467c311061a03a2466c6a91197184c2e548c9855a094214ac29505462702460d25f04a1216e472895100d6216a3f6c01b0fd90aae15581e303b63c72440c2510cc1078e0ec81e31f5507ce1c0837f03e5192e0bb817b11010fde3258a670c8a267a1e0c3c107ed22ee04b887f201d22d623c84da915f1bac3768a3a8c97192c53348a7928a06244c1478f80621d14056878e865b112c2228449065912f60c38a9f097a12fc14448a3800e03a447689831322224406281d088d300c42f9844b08d1227e27d84550689226e27e84ff0cfe03a426d489791e226c403789689117061c0e58a5b0036172a436cee303fa39aa2dac5b514b9209e4b5897d0b72244a3e7c4fb09fa061c0e58a5b0f9e172c1988a44863b177c18e46d189da1b42392c08d085610ea1fcc4bd068904ce2c983f880db01b447d886d00d225c204ec72526fe4aec4138133118a237404e88d081eb014c40a80f50e4a4aec3d881331192232c40088d091130d1427f80b5016608cc2f9470d830e1c32443c26703a208e44c8487d86b221f243fcfe501b233fc4c8487d88e2495243dc031020921c6935929890d3000c52385ff00c111662e587cc865b00bc0c385cb08b2072c0bf85b5065921562d5865d012d214e0c392551d6a07647294851938216e44d543dd830e0f72425c2170446217a423c5d10b5613e425e84b90f0b198433a8201122d05be2d38b8902dd15362a692170f0a455a422c097115222cc4488899116a228432383670a9a485a07bc2a301ee1c62315c1872626072c11a85ca8403061c0e58097262a1f7c180854d0c56273c10089288c57061c528862b1492210e1c1891e9083458400b920c906f05f40bd884c906b099c3bd48338006169c10193b68aa7245c2a98462821f4cbc2d5800701da1c5c285850501fe4c545308a650ba2198433a892d122e247c493892906ce15340874831830e4a32272c6670a16139427045f99056109e1248859084e2212100c187004617e41008890905717443ef899f122e261c3bc85b91dc60b2c7574301830e2bec180891e904b061c92a92dd12a6074c4b94821914a24a400e886e903f07f448948159122229443e80951169202e00380ed0b561a0440a881f11662244452880b1129207e40f89c1130626d43249062903f061c064864d212d205600380ed144626dc5038995101719244294809a196021c9324807a65e061c12780c90c9920160408caa900719f414447efa63a18623f1c187132a260c350c6c5049d0f7672993931ca1012e1938daa808b0114025894c865b111c01785a70c16000c0308187039605fc124832d0d4101de00d8ca10b2a163c0a285ab030e000c2d386190c2e105c20781f906221004222844708960834160817300c2182c11385cf00621ab434280db02fe09243508077065b3b0472c83dd1e1501de12485a70c160d7c0c380770762276a0bfc447089600c40bf888480ef000c03085ab0b4e16dc43386fd1292145403b832c89cb061c18793d689c313942708a2289cb1394513866b136d1f8618783a28b6b16d451885b713b916d62da85b913b51a860c38f0311b63b420bfc4450d4205fa0f3c0070006079a3e0c8a31291012e022804b118101163f080450f811f86428804911951f6e52a81d903b63cc23e0c04b10d511ae23587c0809721fc025885a8fb3216c00f88888fa7061c1198025038d09ee2d5827a865b01242f7832c8f9b061c159802f03951f064af85eb12c51efe00380ed10e6219442c884d019219da3d2c2270c351e3e0c385a708961c3430d478d882e000c2d3808f08ae186a3bfc26722c206a4913477ba432129c91147658b360eba036c76511d201b442a476580de01ac42f4225844a22123abc01b030e17140db474588ae114c01847419f7247e40fe89688e4f44fc0d991c08197246c06588e08e47000c045844b0125152e2a3854b13cd1c462d384450892181a386c22904191c268b6801724611b962d5850b0d02001c0df83770dca027a380c381123d1b9628293150dca1bc615d91728dcb141498a85ab000e06fc25386dfa3021b4e00b923a849f093c36991b5094e46f2369c4a9095e46ca362c26904e21efa360d0d704d242ca354c1871c3d19de0c388330d5219da1d7c3af10762202354c1a70d891a8e47480c7111919de0c3883320ee06c4841438794ca4c5453086610ba219d449b89171252247c3ef8a510c9229241c3903c8ceb061c1034651a62a061c06c89cf132224a42fc8cff026118ce0bc8eb703624532301c5d108a61732300d06904d241ca2f8d3c9140d178e4c0866912f9153e4c081d312c915367f582472091149e4d38669133d1396334866d1389138651f866f1381131603a90d28923) (ReplayFast.packedGroup 6 0x13ae16690d48343001c00189fb0ea6281445084eb03410fae0b587c100da238c0c385a710a614e4544856708e623ac92a83eb03c523fe1678f9c8d471a8c4ba48eb82d61f0403688e3030e0b2c16691291f4243d40fe840503c625c442dc3351b21214e0b587c1030e169c4568903018a0fac4dd47c18b56001c5d08a7b08f505ae03685a70c722e240b546a58d4a23ac88346a58d4a23fa31cc53b11c6171431c82cf23e247dc8558fad0a3e051c48146398b8a0c8c29d88e3030e1d7c883906b21fa3e7428e826713fa240c4dd806f066a25822e2c9c711c50c8e471818724aa07d61658dd480db238c2d58007030e000c2d383cf03ea14dc5d8856b265e03ac2e2868500da495412789b705961802036c5c500da000c2d381f51762001c1e785370ad603ac47181e30645171600185a703ea2ec400383cf0a6e15ac075818707d70cd46c8861e8647000c2d38bb1265e0f3c29b858d0b1e0f2c47185ab030e2aa42be925f0c2e08ac36786390d0a138409cd073059642a2036c5a70c2e000c2d383cb027200bc1e781f50a6e163c0368233016a0fbc1f88bb1000e15ac07585ab030e0c8c2e2867d051213841f585419c6246ba1f5c00701d6061c14488e302ca078e41d8267075e2b5a09cc06d0b4e061c2b9861e80db000c2d383cb006601b42a08aa880db00cc00185a703ea2ec400383cf0a6e15ac075932f084e04e42e885cf003618bc7188985242a07c403681e30f8239a2036c1f1265e16ac0c3806d10b615f4367851510a61a140dd89f4827300cc00185a703ea0f3c29b8139039a25e20fac5a700060f3c1e5852b03ea0d143d3858507d6114401786cc93f3061c1038e851cfe1e7c73e41f58b4e000c1e585ab000e07d4245847709fa198432e82ed0db609442ff8b0483eb2a841ba85a700060f3c29589cf08e6238c2d58007030e025c0fa847724ca140c11c880313eb2a8c4d841f58b4e000c1e7852b139e05b425c81870512025c47181b911e2260c0fa89f193920b3467f49ed8b96061c01781cb0b6a109c77849e78006169c20783ca843b08741a246398b860eb41f6863893c7289c1b389e093b319ac8d2495b92de25cc1a8896a8aeb111c2ba46b98b5628b433e86850d721acc12e8a2b0c0a195c4ad8999031232f20ecc1d903b60c6c66f89ac890716ac00380030b4e120c23d49d5a62a0d8c27d858491c73f64471903093a3000c2d3921507de14641e68535074e10824e7c5ab000e06fc25d80d101d5106e0c3841a935b26b44e78e0b2205273e16682cb226526b68e8922905a2443a4d0c15d0689267633e8d8b0d091dc626580bd064117de01d87708b4702fc2d185f688431044210498d88ae023a4c4c093012200dc11b80b918ee307a4a9c5350c3d1d662448cdc87ff17941e583cd081e0ffa190c32101dd1cce0f78b4d03e115062288b428a5312241ff447388e647246cc90fa88e711cc31382d1243511ce88582cd22490b9e246863d08e504de040802e82270b9c2a081130a522ecc09b470f808202fc0974627859e0b2c8f442f583e20bd21c7c4c3096e1e9c387838f06bd18462bc9214872f0e5c1a24513830e072a267c38f26290fe626783f88497092c05c93d306563eba01fc03f0eb1106e31e9404872712fc1a242b199421ccc1bb41bd859e407a04dc6270136371c15881bd07263f7c36483608563026c80841b383660ac21e3ccb51d75026e313809a8367144c4a981b32359026e20d86110136325c0208393131241021c9c41b06ea17941e383ed0725026e7ef898d0136116c5d6400d8026003473a46118c22263602086228c2335b4168834f1a89026e04d86110c4600ec6b3495f8b8e449a17ac09705e92576106861e8e1f130c38743ff8a560d1204dc3ff0c22026c1f6841b27d2257a04dc09b0c23106c2f283751fbe13ec2618a8b06890ffe30883ff08360e4c1ba43ff883617941ff83cb00760dd47ef84fb151625721ffcfdf08360dd426184b707d611341ff49859a3626144c4c2d1059a44224c2d2d721f1184620d8611192e01041ba8393222e48f416891d887270e4c09c859e8c23106c308809b883617941e383cb1fbe159c04d4979a7d21b324b6d3f11df5259678f80131f79258e7f180131e49257e6a98f6a92bb0d141ff8567078d25666a98f2692ab476400b914a92a7069c289494f9dbe39940fe8eca85573aa41658ee083c70aac78d81e31f45252e1ba932f09a21612399c39b06890e4e20d936a867f0e4c472429187da0a441b1833f092915562aa93b3102d06d615180f8829708b40a5413589ee04d42518733036a35d24a3d1b10a3a46aa4a1c5db0ff124fe2ee8ce69273129467a4933880a36f23e5c4a50f9524ae25380d285c713fc1714915922a244c0054763856600940844563804a224400541558ac6055202cc059276919ee27a84eb179d19c601e8092833b0a9c0ce46098bc219ea2ddc34b0b750f16344867083030fbc94a921503021d8c611838f08320d120c0c609078a0602492d295242a1464280842188420d121c8c391096e0dda490d289274124761f785889233107c1a249118722365a290c521244a148c90e45218a3e14849104905a6223444671832b050d23e646e803091b7100446b48bd84ce236a45dc57101a11b8e18793f48b3b155c371431b917a0c6c7a982cf1ebd))) (q (q (ReplayFast.packedGroup 6 0x173c26687ed0b6a3b5477f886d107e32b202cc11300da15b4038800700b203a40b8832b065215e41ad8345100a13f4209411380da15b4038800700b203a40b8832b06520c9c2bc81e3018605b41da88e30b56061c0d181c9005e16c41d0844b0b060d1412892e70086273c27c84fd0cc214dc2e58e490db221fc5588a450a9e079c2ab8a6707ee044c468405980da15e424d816d00e2100402c8595089611242068639005e13342ac82a726260cac1d14559805e09740c385cf084e4f7c2da8ed51dfe21b4656405980da15b42bc81e300e216ac1a289cf097e130427c84fd00b20ce415282a70cc232ac01685f880b305b42d3800300da15b429b83cd068a13f427c857906b6097424d8071080216ac0c38285064e0cac209805919560694128866108e6209425ed2a90331104e0388187005e071c2e882ab884e27e20f1c16d00e201b4003818724be103c467841f02e20d1407580e909820a120b6c07100da001c0b682ab0b1e348c0f184bd01d5078e03680710556111c225802f02da061c2b984270ab2163c69188e310b60fac209849b03c515660c392551dba0b4475244bda4be001c0c388cf01d20b0414286790659104e036816d0556104c0fc840111c60fac1338cad08e50aae0b6806d24be01c447184bd0af215b41ad834509fa23343158577084e38c415544bd864601b40b6807111c6001c25e857101d6216c272c1e307d512f6191806d02da01c44718007030e10b427280d106ee213c144840b03c610d62708fd082db01c4036800702da0c8c21a84bd0a7f22ec07544bd8ada0e4c216443582da01b45f888e307d6099c29f85790ada10b41a284b7097a10d229fc06d00e205b41f588e304ce2fc42d58007030e1e4c2e286a5115a26ec50e8289018e13942b8890289cb16ac21683f90cfa102c1bb443591d626ea1bec427067b16d40f9cf11059a3b8a0ecc1db0a2d05b6036844902d3169c30c407180da169c03885711a4605a44b884490c3105a603885ab00da15c40b680dd086a1a14313840f068a141428484e501fe4c5488c80111d6101c6313806d00e207640b490e103e6111c222835f002e43e20f9c9190a0a142498a8e3121f10766038862700da238c2d58187081e184c20f834509fe142428585cb0cfa213c42d8601138213844df89ab0b6644ba0b4c0710c4e01b447185ab000e145c0ed88e902d206fc2688483068a239c223835f12de25e44b5416994a60ed400185a70c721c1c1e681d912ee24f42ac860524c625fc4618013022501c63138fd700da189c038816912e2111c222835f04aa26120b4c06d02d21094239416980da13442b6849104ba07cc1bd8169130a3f5c12ac01714a507ce28b806d0802238c67d836b03b61e5c87e91070d4a1eac6b841698a2e238c03684d10ebe15b45f8840106be4c5423e9401192a12940b481db21c2441c35286b92039076e16681fd1f4105a6471897711d226040b486a480e3189c0368401000e061c0fc857d24be27f40e084730a2e01c44b8856d09a2124412e885b04aa047c67d837b00620c82038c51708e601b43098bf10b56169c2258447088a0df4435835f13de23dc4fb86fd13e626144fd82fd0ab207cc5279107225201c40ed833c8a2f238c0c38dd524a90df61e8806d088e0d7c4c2844b085e11cc30981f90802238c003851706fa0be413383eb01de126c1b7870b24ce069454a803109de4ac44eb88f313b6219c4f086bd0bd21564038437d91e227144dd8cfb02ee0bf42ac86e90d7614fc1be93268a2f01b422381f908020974186825519f61e3c54a851693fb1094209897093f7238c1668fd68c4f238c165862692f30d4c4c24971868a10b427f850906ed230698a87c19c622612383c5690f8118e600185a70b1e14dc64e4627837a238a268c5ab000e2f42036c8e300da0b2c0de406d80da3f5a171c1870afa2302036c06d08e60b8c47182cd1f4244a42ef8a53002e4f1c4c2406d80da0b8c544932f0ade134431c406d85c601b4471870712f24b3416582cf23e23eb420289710c4d25e638382e300da17147ce90fd21c21014239897196220d149d78961802e261247fc2691b4d1c1e171853913fa1c1c475c5c50d491c1e17185390e0e27f403685ab000e061c2d381bf068a23ac52791071f4243d40fe897124be1a5c30b81b7226206a449348eb8d762812383c9fd05c601b447182cb022a1a9438388fa914323fc7d642e38b4e000c1e7806d11420b8c3e0932f0a5615ac23980e10923238c2d58007030e1a1407783eb11d626dc248860091d7238c25384af0ebe0b2c8fa48a18b4e000c1e5844f0c2d1f062d580070a6e06fc1a247078b56001c3e080dd08f501b62d3806d0d9f05ac30f44518ad614e20b5c007030e169c467870681c3187c0c385a70afa497c367861680db05ac3e0806d11c603841f58aa910b6114492a826711e2045488386bb1389114600385ab0a1e11ec23c84f911c6061c16582cd22523e8487a8267136223c41db840500d626bc239886508a22ab242dc18710b50fae47183eb0596214e16790aa87d7238c83581a1859a41d2070c16b0f8201b41f58b9b03421bec4fe890301c201bc4bb40e18b4e185c92f81870afa238c11586cf041a038455841a1973605ac22d806d11c6061c2d3932f08e62aa42be925f0c2e1b3c0d084052142) (ReplayFast.packedGroup 6 0x238c29e83eb04ce065444a87490fce0c6c147801b138213dc1a9816f01f607140148729042e219437f85970b7d0d4e0078dd08637374406881ab044e061c98981c907522582079c2b3111d0346066832300b2019c471892701a2238417e80f304ce09a41c5874310924afc49d40f38006016406680d1011a0c6c079837b0b1a37440d581f90646001c48d835307d6252c2398581001e126c0b7802701d50d4e0d581f9064616ac0c380c3051209e40ca8da500361d3c23993830cf90346191805911c6059c2b783eb01a2099c48d431b8356082c02c40f391c603cc0dec1bd1fad03ce49180030b4e0f2c49380cd0aa2016403388e305860b2c1669129076e24c437d845111c224ec4588dd30785033647189c711c606f407982171ba20c8c0d481ab03f24acc18d9107064603cc10b8dd10352033400185a70d7a176c49890fd0a6e0f2c550858486370c8c07982171ba206a406681ab00b2082c1ba891f08e60dfc30a864f130a1e3c2c94119a59a046210bc8e3042e0b2c1669130803b00b40b784270a022a84410853f0a6e117449888ad003a21d20b7c8e31fb646ec75340cd81e606ac02c820b04060c8c4718007030e072415382b302de033407684e482df05bc1a281870356016410180f303920acc28984fb0b260cdc0cbc31b130905be0c381ab00b2080c07981c905660a9c28981a5041607e4191800700060e640568473011a00bc0cb80cd06f64e0c3a740f381e61a5c1a240f381e606940d5805904160c8c471800702de0dd423988790c5e1d5c17683a306a627d411c826724ca0fac0b680ec86a706ac0fc832306ea11cc0cb874f0f3649842ca80030b4e126c2c984f906da26141a984bb17621d9c95843538646238c1f5826706aa26d2176c5ab0cfa19fc260882c82df169c2e3861681e716ac00185a702de006c30183850ba20d141bd83a507362a8427d867d130a11cc29f8537079e09543b380f3203905be0d580590416080c001825905da01fc0b78353068a18d454a90f1089a26145a6831b802a0c6a1a9c1ab00b2082c003818706a6174427e86990a160a1406643538b56001c283871709f619f441842ed835601641058007030e000c0468353068a0bb4142828309821a6407585090ba10d4e22a8a9485db06ac19188e305da13f434c850b109e1392176c5d10736227c550849108e5085e4719101059e47ea0d5c5a70356186c10b835300b210ac211853711d625da10bc3530a7e1004176805900ce0bec10b84290856108c23985370b8a0dac0ff86a50ede2a0494e813f0e8612840ab8903010221d4221800f01490dae0f188e286a701642d5800709a20e4c1b542ed80b20d4c211835305da134402c85ab000e0dae5f8879308f213e421d42ed83561714176835383561b5a176c0590856108c29b86a51451078e96690e0835706ac55441d985da21520d5c1e308020dbc1f5805903b60d4c1a281d9084610a423981ab093613ec1ad84bb130a14fc441929c835711cc02c80810802238c2d580070cfa1e4c29f81ab0202142428280ff02da18ac2e893150cc219d43288985123e0b2c27741ab8646238c2d58007106e03b412e88310fc20cc4152802d0742109c1bd850119f60dac330882105f61e643ce86d924f64aac45783f70476066416a81aa8743238c7ed8ead1d6636f4758436f80b20d4c1d0840106de103621484728743030c02c800302de024a1b7c32311c6099c061805906a616ac003800306de126c253853f08f614e41c9809301a21d4a1c9c42300b10dbe19188e304ce28f40a281e380b2076c0ec83530006024c04581e3068a13ec1ad87c083c70d142d58007030e19f41b781bf01d6078a1b7c5ab0cfa0d1402c8007030e10a4239849102260a2419480eb0a12141407f816d0fa619842e8882b0ca2003c529435380b2000c1a9842b01250d4e2d38a8284874fc44c241db800611244c641d98eae0164001878d03b2024c215840b068a140c46041d980b21e3447185ab000e169c54183450a0613f4285850708ee00cc29f8537077a187c2008081084e3f6c75687371d6504762ad8367023a1f5425a416d8a0a29920a3c6ed048e090c3464113800e061c996828881a3061c14485ab061e01c633e801b050501b600180930e4615b41a2405980e2126c02c816d00da1004471800307d6034416581d90a2e099c656862308e5034606890e100da01c42bc816d081e0d6c4b040d181a201641f588e324aa099c038849b02da01b42008003059e051c3118a3d23d1034645088e280e305b4036841f02da01b400385ab022611dc2ba848311ce0d7c03880d1000626140ed836f11ee0d4c47a436f80da05b424188e706be261402c83eb00e2031c44e83531131076e003816d00da16ac08984770aea120c473835f130a27ac1a989d283b3238c16581d88227044c003807101a201640b6806d0802238c31c8537068a0e4c1d0885b081a1a8c239853f094e287448081150a2e076c1b7910724ce1af4958453f91c6104e3af82cb059e47da206c05907d50e862d5807b0d02006c20586990d2a4c5435480970402228a1c9c00700e2034402c818703c70a241f5817190760ebc45441139fbe05b202cc07100da001c29f816d00da15b402c840d07250166038806d0ada044c2f98579093605b4200818700b2112c2248639084e)) (q (ReplayFast.packedGroup 6 0x70c12c85b1066e04dc00c84f909fa138c01481f900ce1ef400e810d000e000c9a281250d6e0bac179811508b614c40998d0310ae05bc14a819501f227044da8485138506560038003121223f4242890a82df00bc01985ad000e000c44c8895114a158c23883510472471a08ac5a709ba196429940cd805207e42b6801d000e000c19880cd022a04f41a284ff02af04dc19b85f4822b15b400e80070f1a108c1a284ff097204dc2999344819b006c06685d1022a053e0c38207123603ac036413d8ada165420a84de822b006c084c5ab0cfd03ce0c381bb10723a42066c01b005207e42b685ab0a260ab42d885cb03b60d1433f84e309f201b406680eb94ae370c32640cd8662006c2d586610db20a3c4e08983138a26d44e182d50c921acc2a38bae80db01b492a8187059a4032036c1871ff900a62d5818701e625ac01480cd0212223408a896901d601b400d82ad12fa259c11c89810cfe2762075c96b0ada001c0c38003122a03ac01184fd068a11244bd85cf0b6e3b52036c187034608cc42f801f00d904560c38289066a19e493780eb92d6001c0c38003122a174441380231da90336079896b00ce0074086801901d604dc44688e909ea03e4066896881f30c0c062814f0abd03ae2b684ff068a112c0754029805215b424d84010e160694234849b080200a438581a5195a03cc4b5856d0212223407c844b01020d1447484fd018a174433b40f9804613d40bd829300ce217c220821f014a1c4c09f868301f2099c1368ef51dbe336c15f832481e700a42b6849b080216ac04180f3195a1c2c12e81a50062042412481bb0cfe13f41a284490b9e1de4133867681e7020c0c380f302120164213806d96023b2a02cc1870a26089c465801b038d00a6014805900da108c92a856d030e14cc08a84b70cc901b6044801d000e4d1202cc02912d601b402c8969021222342148187211a3b3c062801f11d2020442f41098ada13fc21d406d805249540c3806d09fe199408a406d805249542b68187026e0cdc391806d06b6042408ad13b233d042627c81870b4e196425b81330a66256c4bb8947235103ce041802f01d70a2c0184059830e0a245a7867900b20fe407940598822112420a80ea8053061c014805905120cd433c80ad019a03cc208844901d7112c19685cb1116109c07540f3819a061c19a82890cf202b42b6834509c613e425c80f302120bb446584270c2603aa084c1870512199c00e800312d625f4446808b10be0a8c0af8441003e09e43d182a7104d03ce033801d021a001c0018083010202e44b5898111d225cc9a281250086015c63e853312de256c39e83b5087215143d883e2819b061c19a82890cf202b43338067003a04340038137006600bc9a2882d054e072422586c912fa22344c088e90b621c0c1518c7d10521a3a056c56d030e13fc5a782a9068a02b4224936700610166014856d003a16ac00380cd09fe0d1421084d909be1124222844b06be01644b489ab137e26bc43280890dde19fc4e2934511e21b9c2b2846700321b444da40599c6a03441338d590dce042402c85cb05660c02066c56d087600a4068818709fa13e406689691356225404188cb005e219430981cb003e03ae2da8efe819b03340418081111a031447440d1a15e427c16690cc819b16ac0178059084e144c43888cb12ce19842a640599dd6099c74c40298ada007400381870b4e19643328415096e0fe429984ff05124d140448081026e25ac446896910be007c0dd401d830e238c02c8323035607e40148401010603341f5826701a2007424d8cad08e6199420a83f909fe0a2401788651356225400f816e803b034419188e3019a0fac1338059035600a40418089080207e42d5800706ee11cc65684a70a7e13443c984770842141400e882d02e1034619188e3019a0fac13381ab00b200a420081f906f633ec20640cd835601640148089080207e41918007019a0dec2bc80ef01d609742848cfb0cca11ca066c059035600a404184011ba207e41918aa708e6033424d870b034a069c018816e819b01640d58029010602242d58007000603ac427867d0a161c92014c1ab030e0334014837508e6034418680f3022a04f426980df07460a14019801b02de17441c18216827b06ac0018059019a03cc0b3808d04520344186802906ea11cc6e88323000e03ac42782a90fa6096432781a9034e085c0b78e2b0c7602a436a813d05e9045602c80d1019a03cc0b380c304ba00a41ba84730aa206ac0fc832300ce23cc4e6858105fa055c24d8743109e212433392bf13c503ce0d580d1061a00a41ba84731ba20c8c13c882d00360aa401985d102de085c0d3884281a30c8c014837508e603342a881ab03f2016403388e301a20fac13389f50936159c40889c513760bf435d811511621d0c424859c81a300a406685511ba206ac0fc832300b2019c47180070006169c061816701de126c26984c70ace14fc5d880d101e609a40cd88f1138a26ec3a7874d05fa055c35d86a5022a1f2493d873d04aa44a4230823b25e214442768247090d03ce19188e300ea127a068c32311c623cc4f089d713561aec08a8269226d00a66e88323005206a40d3821702de0ea43e04029819a06ac02c800301a200a4416819d02ce3302014c0d10356089c079837b019a07e4191805900ce) (q (ReplayFast.packedGroup 6 0xa405b81e502f102de01780b701e6076c01780f3106e08e416a81570fb2074c92a91cd23aa0b7484d415793c229044e940b7906e25a44d5889510ca26fc220829b05f60b5495c401f80e200a42d5801b054e0ab434084e102ae184c05b802f0f9a16c40bc801f1de63c541668ee4803f076c0dd89ab112a007c43241bb906e06ec454884d116608540f941bb8b561a040dd801f042a274c4ee81f385aa4cd20ddc87307e6032485b4179805e260c4c3889110c6007c07940b780e202b4014801b054e16ac34084e1067205e40e280b7010206ae80e8171035505e60ab80290036014c03880ad054e0ca42d5868109c20ce40528377030e072c98e813702e610b40b8839f02c904de029801d000e000c09b817882af006c03885cb0f9a2a940b440ad8036055a052c071015a06ec05281578892112c22c40a5815a16ac014807103760a9c34082ad014a001c23d801d0a6211dc2688377085a0d14245815701e608820abc331003a001c0018156837702b400380290b5611ec00e853109a201c41bb81870c5600bc225842d026e04f633e828902e210d2056c0a500e200a400185a700361d5c0b7844508960d7c017931314b60ccc30580610db6018c3658ef8814b01c400c8059014a1d5c0b440a580e2006401485ab0c560a9c34084e1203a419c166902e80e304f405280ad005201c40dd801b02de09e41868722837700a42d580a5030e200a038c0290b5602940c38289015a01c400e413d814a061c14480ad005200742d58007027a4d14038c15f00e104f60568053027905e6097813d884614ca052c0ad00ce00cc014801d021a16ac052844b010205c409e8677110a246c470867b01f21a14014892d123e0ddc0c381790cda24dc0b786a082f3436c1c190ca827b00a405680a5010205c4041844b00ce00cc1bb81870ba220f409e811502de05e412786c51fa106ae85b819d859a437a0bcc92d1152008c4e9416f8b56001c268821c827b05c40c38e991d220d640c38e911d26007408680f31d3e246c4b489b711e212ac14f81fb236e1022052c0ad006600a40018427014a17442e78373089200742d581610355029621380ad00ce00cc01485ab0f7e04f43428427106e00cc079891b12d226ac4e288950ef2084c14f84410dd20c24052813f064a2b0c15c817900d904f60568033005216ac04486130d0a05c4079816f1d3502b601980290b5602b4213813d10b6184c34285cf01e605bc0d1413d806602b4213802902d2112409e819d0ba206ec0b88e951d260b3475041bb8b5615c40d5c3450d0a1a7c07980970441067609e8169089200cc056842700520ddc0c381a3033a20f40b880f30ae2246c42889ab068a140c98a83b0833b109c0198187062e3a4c748881f1cbd04f60b48449006602b42138187005216ac1448053068a19f434c85030d2a4c5404b87df122e4fc40d940ad8b4e15dc62d861880a7007400380030ad215c40974029803a16ac00381870006169c2b6802900a602b41a284fd09fe13e42e88033033a15dc05b8c5b06560ccc117833503ca16d40b9887d0cc2068c09786d9022a085c303813d0aa5067601480530ada02b41a284ff006613f42e887bd084e03ec30981a3104e39e40c3819d03fa398400b8e66834707cc77840fb884e00cc2e8833d13d902b6029844b0f7a165443d842700620f1c01893f0813b1b2c0d940538516014a031c5a70c1611ac2f64053815a00a42b6801d000e061c0018053068a1124222844b005e15cc289888b0b96018400d81a306560ccc0b985f480a706ac27c84fd09c6165405680290f7a15b400e810d0b56001c00181bb0c560064354802f119a16c42e588890086087c0b9832704a2198436c8249025a085c0318053148a02742f380fb102909262d58661003a001c08d876900ae11e426e882506ca20640758471135626bc14a84390685087e2b684fd037618ac35480290b2a00bc44481c3119a02b409940fb852a03ea10bcc35096e064a099c01d000e000c0928313026506ee27e859500521ef42b6801d000e000c1948339066205cc0978125028606ec05b85130b9618bc3e783c100c1076e4b5888d003e217a0ddc33109f213f42d582ad0cc21b640018007003a04940a1925f067216542d3802f038a1da402b860d0fdd06ae27e8109015b069401487bd0ada126c200801d0b5a16ac00381870006097442d8aeb05120cd433c82a7025e049433381c7039200642d885cb08920d141fc86c909c613fc25c8c35005e39243b48c590cba4c2441284bd0a9a261c2b1899f131610e415187a2805300740038187000600a414483350cf202b40dd82a7038e09e409b8337035506ee0c38029051219e419a80ad0ada105c1a281bb054a4c8413c41bb8066211a0d5c3270be900a62b6802909fa10ea0ced3391d6905be4d5891b0b6e26fa014c109005104f60118677018a23ca014c02902dd04564ff8894819b1744079891b10a201ce0f98778805303342b6813d068a13f408a862b09fe00a403387bd0102109c0ce836501e6246c109807281e7061c0dd80f31d9501ce4d589c1123601cc432419d89fa18ac2e889f8832b0764128416f822a033401481f9003a001c00185a7011604941898619046e17ec099c13b04b104562b6813d068a13fc01481f9026e0c4c066856d027a0d1427f80330d52) (ReplayFast.packedGroup 6 0x1f844188427054a03de2e881a3030e209c4a780f71cc23ad40fe8eb681ef03dc0d48b0081ef24b449b8885122e24ec123866901ed036e0298029003e16ac00380ff037e14141c340ad80a600a42d580070b96036c2da8101006202b40df850502da4c5433086751252245c5248a50815b040401480ac825714cc09741018b4e1fec029801f0b4e04ac07f81008257007c014805301b603ec2e585a70d5204062bb861881f7165419c81011955036e01485cb00a6007c0c385a7039603fc01786a9154a1862029c029003e00742d5805302ba0d14224844508960d7c05680dd01b60ddc34084e101f60acc00f8029003a014c0ae83450892172c22580ad088a0d7c06e83770b56036c34084e101f6061c0e485a7044e186207dc5cb030e16d40189185238248fc9268f0f034e1c02056c5cb005e27b4289837c80a700a400f801d0b56001c001815706720cc40298125025e0d140958449089602b407d82a9055e03bc0a180790cc2018436c871103dd055e014801d000e000c0298125068a112422585cb02ae00c408580fa82af00a400f81870c560724354833314da050a014c447014a007c00387170a0200a409bc2a5032900a62bc8007003e1c5c00e8509086e237c0ad8029016f16ac0c3925f0cfa0a12014c5010b56198400f801d0af2142446f80070e2e10dc33e883106621b6401480b7026b0fdc5338647142502de2d5867d0cc2406c03e80b70bc625d205bc187012b02548d181fd1f610256166906480fb48ac92d82cd23fd00a64ca899112ce149c4d389a307ee0bec2a3807c803f16ac0c3801f0af200a41448053081619f2044c63324a900a600f85790b561a1400f8579005202dc28384e080530224014801f0af2025400d840b254615c43b29085026e0ea453b4095811200a400f8579030e025405b858d154204d40bc82b1073a1dfc39380f2826b061c84b9085026e06a41d590da816f007c22380a4812b007c2238095014a02240d2801f0b1a142455083ab073a00b47e88029030e093c044801f0af20ebc975808103522d1c3a040958112270415086ed0052007c2238579003a043404a889502f602dc1a28501154226d409b83af138a0bfc0a389bb0326046c23f88c705b204d445b41478d76117492c4137830e425c84281a71d3d02de00f85790ae206aa04ac01f088e02da044c01f088e029400f857902ae246c04a84e11fa2271401489c109d2061c2c68509154204dc44a83af02f60a540b98067010202244328969042a0c240b4801907560e7412792eb0ef6051c4c1823b055a1dcc0db9261137e4a1c3964169842a144c53885b1137e110c19741578052007c223857902ae15c41a281691fa22a842848187019222140bc82b1073a072a0bcc187106a093a0abc05302ad05a6270866f012a24ea0abc029003e111c2bc840b068a14241d78434826f061c194832b026d00a600f85790052289a09bc1c707560722014c01f0af200a4270813380a6102a014c01f0af200a403240b78a12029204ac01b1bbd019650e85ab0d0a26dc0c386bb245a471413390de805316ac00f85790d0a26dc0c38569081613848178a572015007e099801f016e0acc3e98029003a16ac0c38003012a01945a6932904a208b446e81072792166c33081c90bce138c27086d90b621b945128a23132a152c3f5409580a604cc00f80b705661f4c01485ab000e11141a284e30a1606fc28284e103264c5453286e5143a19844e98873144e281c6ab8441104501962d5802902661a1400f80b705661f4c1bb800706be02540ab847d08be11dc0b48545026e0194433886508721f7209bc187049e27144f086c506a2483413390be80cb05f422f843d0a8a1ba42ae87e91092061c2d5868506ee001c23e8477049e0bfc03289ab0cde0c1409b82cd04ce42a2032c55d0dd20f543d0843d02fa15142d5868506a205e4270806482f31b9c0fb80190b620e320b4c5ab005204cc003847d08ee117c029801f016e0acc3e985a70dfa26bc43589f7088219bc0be88230dca27bc1a289e70a65055e00f80b70566055c9e48a1a82af04cc00f80b70566055c9e489b482af02540148133003e02dc159866f0dca041a09bc66f241a00547b340958b5600a40998685003e02dc15987d3136e289c2f8887313a611044f5835f003a0434001845f0a8a0d4409b8957045a237417481ed0c1e0bc42f3899511aa025451241378dd205f40c3804904360b5c7b78f4f1ee21b741304133803e00a42d581870512166c33e4047808e0d4411f40b78052007c04181050052007c0418031089602960298344810716ac0c3850b0ba219f414484e10dca24b451189d30b72416a038c187098a425a00fc187003e01c405b82330392071c22580a50052014c1a281570512020c09b8132810f061c0ab828902e2140c34f9315012e021a099c0530466061c0b98d4b041a04ca0abc5ab1635020e19380b70896014c1a28187003e01c411981c9038e02940148377003a16ac1448083119a172c286831302be10b491c862f13a21b6c94084968107061c1448327016e112c0298345003e01c411981c9014a00a43ab85030d3e4c54129816901062d1c0b88087914607440438a07136a19bc50d40b7803e01c40148187005e4c4c19a883d003e01c40179313030e0cd411a820f0a2616c452d8059014a))))) (q (q (q (ReplayFast.packedGroup 6 0xa400f80358d2600d443c404b803e0074001804982c20232023c6570052195498a801f06ea006c00e8187008e1a5434983450d52144c01a82070aa229644fc8927110a22fc4948917123e24d4213843309ea152416f86ef0166010c53e40478052195400f80310db6006c02286b50d590116003801b003e16ac0c384fd0d3e4a4423b86a90a26081c144892d110a201c48d40318052006c00e8007030e000c1798125025a15ac1a2850709fa142c34a869f252220c43548513029d00a600f801d0b56001c00185a70db21b541798125025a15ac1a284fd0a0611dc29983cb0bfe21e200fc01d030e169c00f8029008e00c40248059009601141a284fd009a10dc36c86d50afa340c01a8618808b018c0238031009200a4025801b030e169c22484450896017c305802f008a1b6c19981c7084e393a031c04700620124014804b00b2006c00f8a4705e2181436c835f009a0d14225802f1116173c21386ad09aa27e2026c029003e001c0c384fd0d2a4a42025c04900b2011c01880290036007c00e8007030e01340258711068a13f42818377086e237c076931502b620c40f582c10d32327c35485130555012e0248059008e00c4014801b003e007400381870b4e07c4025805f068a13f421b88df01da0b0441886991a6e186202fc04900061114534404d80be1c44026405f8092016402380310052006c00f801d021a001c1a284e309fa140c1bb88df01da05bc41886990d2a1aa42898201012e261c4488941134623144c88917053e008c172854709450136024801d089211142259329008a0202024c0490099014e72d8ef907b23c12024c047006201242b6802909fa0d14225802f088a112400d801d030e169c199813b05de0bcc0e3860b00c6173c0238031089600bc0c38513084e05fc76b8ec303523c2a026c047006201242b6802909fa0d14225802f088a11243de801b003e00742d580070006050c12880611116173c35686af0cf21334074849302b6198c0f586da8093011c01880290036007c00e85ab000e000c2d3837711be03b40ae811b106211ec3338049076a32741a286990a061a5498a804d0d52080412986d90a2626544c389a31332264448b89a70ca204c4161845d0a4901360238029003a007c01888df02ba046c00185a7009232741a28503262a006c00380ed10621a5434c85ab08f610dc1bb8187066604ec17782eb0afa160c017820102ad012601480470062007c00e88df02ba10dc1bb842d089201da023c133005100c600f801d000e000c02680dd024a00a4285804d0ada0d1422584450892007c06e801d0b56001c00185a7025e00c409d82ef05e60bac03180790c16198c4558463009100c6014850b009a15b41a2844b088a006c00180310286018447c810a806300a400d82510286169c014850b009a15b41a28449088a182c0eb80530bce001c00e801f01ba000c097850f089610bc06f87bd003610040c3804303d2042c00c8031039216c402f886710de21dc435886307e613b404a8351008e07e418e91c680bf05f402f82230c5a0534053405f941e28dc4ed890713e61ba42b281ce809b00a428580a5003e01cc014850b003600742d58007030e000c224844508960d7c018805f009a316446e93292236050c03183270666077c455804908c6198c6438493050a11ec08d80ee8093218c4a080491315013602f8073089600c4222835f0892163c217801f003200a428580c3003a04342d580070b4e179c388860b00a60bcc96c865708ee1b640a5804314da35f417b815b0b62213c077804d012a288451b89db120e25ec43b84e70dd2157403483fd150d0256425862d101a04fc3db80a710ce21bc400886a80bf01cc2258031088a112400185a700be0254388860b05e211d204ac01f00061114225805f0892007400381870b4e07c402280950db604940ac857d0c3102560f8808180c63cc2039c7610051016600f801d000e000c0ae8569024d014e22284490052169c3888655254d00a606d80ad00b208dc02984e30b1a1654014801f0186007408685ab000e01cc00c80330932020419882a7055a071407480ed263a056427c88890bce0704330804307e2337c36c811b01e90206029801f00e612640148033015a016411b80c3003a16ac0038187039223342d8808102b6056412c81c11a96485472480b701da1cec27c81d90cc2206436a809502030fdc09a8990812b061c04a8754816f16ac575867d0fc1020602c801f005201cc01988cd034a014c24c8401003a16ac003800311be03a424d87bd09f2130425d825d07460c9c09282510cc2050c02a882502ae12f42a6407380b202b40298029003e00740038c5b01022a9c21b80e909f212ec0398137020101ce153862a80b3014c014801f018616ac0c380b70f7a13fc27c84bb005e01cc0e580590c5616c493583310cc21b643e78157026a079c80d41579322259c4a081d301b101ce00f8053016e12ec056802909fe00bc25f84f90f7a138c0618401030e17442138613020207640ab81b3011201cc0b48ebd27f63b1a0b4c1870ef202240d48afe82af109c2e8802f123e24dc4428859122624ec5f487bb036a110410a83090e520c5437f80a700860784430890e820317442d58784816f014c2718029003e030c00e85ab000e036c017843711be03b40ad80b70cfa) (ReplayFast.packedGroup 6 0x3fb203dc01d0b56001c23c852d11b211da03ac5670d09013600d80070a0601341a2849504ca1aaa026c01d0a060d142968494808b00a400e85ab030e01d4022830f009a0a0c15382a50cbe01ec0b083450102040427c85010ba200cc10380a4810316ac32f808080f7061c14485ab00db2bac33e404d803a01d40ac801f0b4e1b3a022c075003e00742d3808300ea00a42d580450ad60d14026865f00da01ec0808081a0364194166902c80db013403a80450ad60d1401480810d9201b2040c5ab0cbe007c99784e110161404422808100be03245118a2500cb2654323807c809b01d4022856b068a138c00e811b005216ac04b88550c86123c24586c9184601ec270804d02ca01dc0bc8267144a289c359922c809b22544e089c3138a231c14a8098808b00a400e85ab000e000c02680970cba01141a2848f091613e42808c2300f613840b2812d09c201949848179055a49ac4e089ab0066045448d85b91e1d01162d58044809b16ac02280290b56001c1a28109009a11ec2708065015a140403640458cfe011202ac2ef00aa1f5a056c01f265e16ac32f8845100e017a03ac01d000e000c097802900ea1b242d5865d06c2025c0808d3080db16ac33f865d012e01b407589c1138627144c186470d664192053c3270285029604b801f265e245c327854c812b007c0c389f503723f0a040c01f265e202203ac01d11be16ac0c3813c80d3159c14e404d803e16ac00384f9116901160c38289000e0074001812f0ade138403a4035803a001c0019246805300a400f801d0b4e01340228069006a15bc1a284fb09fe0204041c1590d9d020600f83750ade27542d5867f003a001c26d8479023601ac036808303b20944040926b0066033408a82690601020e00f83750b5619fc00e810d0cc21b6407582d305e226c444a89c1138a26d44d58983118e251421982950dda1584324854d0a920b6c088873103121cac81e408183b22322035c06b22c201e68a882cd231901ae00b903e806b16ac01480450cfe138403a806b008a00a42708069000e16ac23b801f265e19fc026801d068a00d403c86610102046c7e8806502f227144da8147137501960328a268103076436d801f003a001c00185a7025a14cc1e585ff27c501e6163880a806b061c01a85090db21b540418333066239240e4406b80d2001c2d58477008a013400f801d02ba043c1a24069808a013400e800700d201ac0ae873501d901ae0228029009a01a4270801f265e196c2d5867f030e01d41a2806b0a02017c031926501d6469489f8247238501d6023807700ea127c90f4077830e49548d282cd238901ae00f932f08fa001c1a2850109161414076805f00c6499411c90b7244648b48ea877b127d018e0c390cb236a099c90c405f803e4cbc4fa904a808b01340228029003e00742d5818700c60a9c15482a500be01a433e8289018605740ac816b068a138c280803301f6109c07b40698ade045a031c5ab030e0a1413c80e70cf9017e2d58331054a198436c404d808a00a400e85ab000e061c001812505e61b6402f834500c6045c330804d054a0a142608278809b000c003801d024a0bcc36c85ab0cc2018c4ea84ff09f6126c271864318b2007c2d3889b01d21c14026806b00f201a4500866b140901a600f81870b4e01dc033806f00d22e141064079921219ac486407785f201e400e810d02aa20a403b407993ba19ac4f04077803e0dd400e810d00ee22cc07c8019004621c4289893680ef0074086866b052e1a4445c80c501f20e0c068406b8c96000c003801d024a0bcc36c864318b2007c08689b1112a27044e288f1136a26ac2b082950dda10cc03588b10e7e4dec97e878b0d2215142d9808080d723c400f89b100ce01ac44b870d10c9013600380e90b5619fc001801d024a0bcc36c8661003e190c62c804d0a1e01e403b89b1112a27044e2871905fe207496f92be810326bc2ff89be80f3061c2a04077803e0dd400e800300ee42dc90c920d245a475490f85dd15b23ecc04686710452392412c877f244e0ab43cf407784ce437c16690a880c716ac003867d022603bc27080350355017e0018007003a011409282f30db2316402680290b56169c2c685670a5a19f4031811301de0214330827725b24f2424986c7004e012c92f8952809b00740038003025d01160148045009a017c03b834480c700742d5818711be19f4144806280ef00742d58007030e000c03b812f0ace237c4014077803a001c001806300e7159c0974069930225f4335896880c716ac33f853d008e05c4270807080bf013419386d90db6007c00e80070006163402f848b00c64fa40954063809a00741938007000617d202fc3270db20ca401485ab1101013600f83270db60c445764045864e1b64014801d008a058c01a8344808b0c9c36c86db065200a400f801d000e000c01a8345008a4f24097856701de0c345764045864e1b642d583e0806b16ac28283e0806300740ae8007030e000c01a402980621b6c01484f1003e4f8a01ac285025e159c07740298052007c01a804500621b6c0fb801f0d69011e00f801d0006169c297404580621b6c01480470286011434f8345009a015c02a860880b3007c1ba80f313ea3a62026c01f0db6061c2d3802f10d2012c2e785730c35011602680290caa006c02286ac809b)) (q (ReplayFast.packedGroup 6 0x25628e8b1d011311f493c8362810f048c87440859f4201fc79f4003800611ba041c0030461013e001804e8103000c683407f800649b203ec003047901ee001933c80ef000c6e4407380062eda038c003147101960018d6480c7000c952400b8006002a030c0030b5d012e1ca804a80bf23b49928b1c809b01349be40598006501202acc8d2516095c9cc40539c564e5472440218042009a026c47d163901162ed804480970ddc24d8cc2808b129440d402987a200a201ac1a7197900c60748bed01d900be25383f5263d00a60eb8608804f0b9c9c483910c424cba010c4c3096e12342678344803f18fc329401d89960de2003c5bb0007007c43c8003000e18d400e4003800e000c03d845308ae113c318863706be009c0308029004200bc1ef86a6805f0084014800700f6115c22786370c62009c0c386350396248c4a681dd01110086003807b08ae000c22786370c62009c03081870c6a072c22985ab0b4e00bc43589230dfa00841ee402f8052001c03d84570006113c31b8631004e01840c386350396114c1af801f0b4e0f2c1ba83d71292243c20383d28053001c03d84570006113c31b8631004e018400f85a70796061c31a81cb08a60d7c1ba8029123e248c487805310ba14541c08f6c8053061c04e402780061cca00ec007030e114c22b8745005e0acc0db401b8b0e00ba003c01d000e01140138031006a006c07780ff1341006e04080270b5600d4022859b0d02006c014800724be0b8c08393c904ea197c2848101262a138403b805f110e48aa023c26904ce434a01ac01f0b4e006c0704031804e01142d58031006a1b9c33e40358062009c022827b0216009c2d58035008a00a42858509008d00d6013803104f632ec0224031804e011400e8007006214141a2803504ed00c60228031020616ac014804500621b9c32e81870512009c157810109c201f2018c027000e011400e80310a120d1401ac15d064100c601385ab008a00a401a832b067200c41a2850b008f29842e8865d010d00d6013801b003e169c547801f003a061c2d3815b12b9009e022801d000e000c013401b808a007400380030036009e27f83450ade01ca00dc045003a001c00d8509068a058402580270642041200dc0450052007c00e80470036142c1a28551006a058402586710fa60134427859a809b007c00e867100aa019c2d581870cce1a14186811f05060b4c17580c300b21bac041807f009a23cc4f086b3060d011e2d5867d003e00740018063008e057c049404780c60c340234063808a011c15488310225011e2708029003a333c03180450b56011c511806504fe1974503864500f9019651185ab0cbe0192023c01d199e007c9978045000e000c3728345008e00d40b0804b00e20154042812f0ec614b40658179114e4baa031c01f265e280c51289df138628ec1b3866d00c5021e33a80a480ff007c00e810d140a23ec4c7892700fe2542041c01d021a2404513899512ae24b403fc17702a20c2c14c821926c9016600f8a0313be2894026c4e702390116022801b003a001c0018059025e013403f834501061ab404380330b8601ea043c04500b2013403f801b000e0074001812f068a020c356816102c604b42e481c3005e096409d80b480ff007c2d3850700661d5c30b404d8b4e007c022801b009a1d5c3d29312809b001c00e800300b204bc00f8045003601341a2815d02c605842b7808304f24cbc03d80a318b6109c07989c5137627d435d8f0080f7007c43c404d800e00740018059025a013402280290b5613f423d807b00364c242838503262a007c1ba84fd0b56061c33180a500fe0a2431280870a9a1f7c4fa8095070222f49054087830e0a2400f83750fc64994825407f830e1a64103407b800e13f400f801d0b4e1dd407080ec80b30134022801b0052007c05680590ad60d14283850300f601fc08788310d2a1a6404b86a90a26021a03fc059008a15ac1a280ad009a00a403f40878b56061c3318087014a40240d38ff480ff007c99785a70c3e140c28393150036007c0c38b4700fe20cc01781c7084e021c04b869f13f1021e2d586631d0d016602280ad0036007c00e85ab000e000c2d3812511be02cc13c80870d0a187c30b87570456028c019825900b204ec19d4087808a02b400e88df003602cc13c8171003e000c2d383450a0e140c03d85330796187c30b80870eae08ac9e686a90cee4fa405c82248167007400f80b3041619c2059c32b003a011405688df003e169c040830d00b2185a056c56711b101660228757003616ac3428171014632ac019842700b1020600f8aa8809b0114321804d0101020e056801f076600742d58082815b00740038738810705740b182790f710206022807b0102020c04cd057202e0b3481340838c86025c01489a311a6264400f80030902020c36180992056403c81087770bba0d8c81283d115ed026632180970052268c03d88d31322120404186c3003e000c16680d920320d8c3bb83d111da4052041c0970036061c820900d262a141c31486af122e4df40d38e8a8103011403d801b0c8600a400f808101063fa498a850714861aba041c64300f61ff412389c9201e40842ee931506c6141c1e88345008e2bdc81240818c861ff41a784811032285c00b8ff90bba34747fc801f0006169c1e78a0b0a3a) (q (ReplayFast.packedGroup 6 0xde424d93a9085209c44a18cbd0ce61c8495581a50d0e4da42e681f9278a262203cc0111de9019e0ae8003002a093400f8dd72339005600f8003067e375c03c8003003e0cfc6eb8015022a01ec0724015810a007c001833f08521ad4047801f00ce01ec00a408f80421d9c00f83790936019c6a08108810b000c0ae8135003e375c19f80d68043007c08f841d1d020dd426183968007007c0018021213601ec85c82d120d9008600f807b004101662ef85dd2441008600180210f5e057400f809b00060084042808f2442177402c408f82ba007c0018021010a177c02cc27106f2126c214805925061fe42f0871d2556034c9b4814503f2024430e80a1183d021687682d1234d01663fc92ab1a26187a010c003003e0de424d809b02ba0d248c791cf23aa472c87b827123ae023c0998523238e205c6fb814323a5000e001802100b202140ab801f06f2126c04d813909d6177c0564085803e01ec042814900050216001809b010a177c1658fdc810b000c02c8021003e0de424d8084811f007c0898378810b099c16686730596027202cc01f00f6000c0ae81f48043000c00f83790986126c04d88e5085205741a4863d00b21d9c09a8021007a227c047808d03f2051440887f92556066c134819c8043000c1a4863d00b20084042801e81cb0b2c0d0408580ce00561a482cd059626144d6801501ca021209ac01f00f607d2056c269059602b2001c01f00f6007c1bc849b013605740b081350006428485390a9214a38bc13488168007057404d801f06f2126c0b08135098612dc1a4800302c74ebc1a2400382c6350424d80670212174c001807f032d04d68c99197211246548cc81350ffd058600f8d4106f2126c04d8067069218f402c876702c205a4429906a82d304240b1d105059e4802084c2670ce632f42d08da125621bb438f926101a6066c17e8213021105868cd82cf21d5057600f80a5885202941048aec82b70a1c0af812e82af01ec00f414f80f602da0a5ca4d2285051e0088eec803f051c00f838f029d007e0a5801f02ab45f48ac8151859a45220a5c09b0295053e1bb932f0832167a0a5c147003e0fa46684147803e051c04d8fec828f007c04d8cd8827b004c7b44137802e410208dc00f1e0d03466b9901080ab39ec0078fe6801b034400640279aa23f1200fc055004e007c05f87c081af4fc480840278c7e132406b802712222672039cccd2761015602a836502360c6403940f59a6a4082039c13700e602dc07a82d10596458c00b920e81eb35cc07a41378632047669e8d531e55046e02a83b50236015436680730485015608e83e900aa3dec02a8c3c823b015472e800f1ef5045684e80111d25030e90680111de501e64b68011207d015602a80791f85028e1668fe480f301e403ed087059a41e203ccfd31b1a0454166811c80ab01e4010805500fa028c061916322c245748af85db04e2205c65e849b0362326c75c40c38042015400781151de63bd409e8ef08147008402a80c3026e36dc8c6918b230e04c405141378042015413385db059a04548a689211d6d030e0108055001e04540618f11163e3c4a061c2670bb61d2a03ec079018604dc8b1914300fa048a09bc00f022a39ea061c079004201540618131028e45046db9153231a462c8c3826b0aaa04dc3f987ff078a36840fc875d095a0fec10c92c4828f0b3c05b807d80fa045400640c380f2008400780c3022a3c541358ee71e26177c6fc40c38026003c0618078827f0b3c05b40c3859e02dc05f807707d2393a03cc0c300f2408409f9011059a23fc92140798186005c7f38017026201e447f8fe48187030c69a91550026052c7b040c3828e030a0a6d16b059a45120a5c07d1309030e4c2807d12b2030c166916a8187004c06182cd1ee1051e0a3827d138e1e2469e4147802e256489c87890231050e8e8863d00b1042616a8299021104fe2ef85db23c104f613885db0fe904c62ef85db22a5046e99f811b1771047e2c684b70561015602a8371023e18d4098411f80aa18d408f4137a622067c12e81a50aa904d62ef85db233504ce2ef85db23ad04c6244877c825714c438741278a62168a092c34d0835000e1a68002823f4ad4212825b06e104760078e9282370c641c887710ae20efa08bc5230ded045664d811387224ebc3be40a384d2368440b83c5197a091412082ff0aba06b41ae405d8152332c19483311abe028c02e41119eb6018c8ec410f80263d4a085c01705964042084c76d03fd041690980bd215d040e01e80f68203004c7b140fb802e004c81080631e5103e680880631e4d03360fe80cc81c30d1c0704029880a18bc0fe85df1c521d6c3d481d500520eea07bc347001503d68088319202503ce2eb8088805f3e240178f7881d70b2c7bf40d5a4ee1bdc958928f0862100c933854501aa0db424e92f2819b033495940e9801e39e2073c5352429038605d800a801b003479140df8b421f243cd84a5165101c67cb80711f31037600b901081b7004c78b40d18026003c72740cd83163292065c0131e4d00fe1f7803f124903260098f2c818b003c77740c3802e004c7aa40b986f62f9c1dc40b79fae26cc7ec40b5894e206a059ccd70b4102b6839906f102e41c2052c8e51b9e257c95b40a383ae07e4962409da2621a2489a408981124a3a04bc34700e1) (ReplayFast.packedGroup 6 0xc83e40258bb602d200fd0190baa407a006c00d005e3f9a006c02f001a3e8c1668fa8801b38c4017814d005e003400f8025278e007c0a893c722f90036017800d022a0462006c025005e00340208051073e0fb405180d306c60dec23e8067222a00ac018406783c6019c16590e680cf1e5407a4051804a00bc02880d70231014603e8fe502120b340448fd28083009401780410146078c08480ad1fed010601780250082035c0434041805e0094006807d0bca01443798067174a07e4061804101b63fdc08485e50f961be43ed81d481b701f42f2914b01be4542061c02f004a021e06182cb010d030e03e91532296030c8a840a78bca02fc02085310e0a107c095812d014e05ca03ecd2b22a617548a7400d805e3fbc0068347005e01f4032811880fb00bc06d802501d6038403e40eb805e3fb2070c405094e11947fc40db80ce003200fc131003d00be01781031f0100be0818b19005e036c3c480b7020603aa017c1170206009406d8f8701d602dc01c80e11ef200bc2eb808881b7040c06d41178206036c0338f848207005c0819021004a040c08b8133278d045e08180131e52019c8124103822e040c08e87890235047608e8103804a048408b81030f1202dc20282cb058a407a081c121004a040c09a4117822e0094091828d19b2101439b81368247045c0128123024a384c9e34125a4a60b348f54123804a04842028737278e177c80f4121822e414416690148237042c05b4117802e045c8208017059a404208bc06701960b3409a4115817e013a081c5db278d028e02081cc804b009408a809d004a028c7fc8025804a040c8114031863e0a04018410382060b3401290128207009482640c5891a4a5205cc3ef0a62049c30883c880cf001c2f280e6804b019c0018085018a005c007802500ce026c0428eed00be3ba2012c067010a0092033c0b901360b34033809102350406397854281cf000428c83ef01ce0f3205cc06701d10296010800b014a02f405f80b9040a040410481170206355208bc00b017e082405e8021040a3d04081c27300a9040605c80131fcd01666aa8fe6804300841da800b014a02fc05b80bd000202e402c8101020608245f18ba5061e235c04584010152045c09a410381720152052c0b900160d3408080a5016e01fc08782d10279040605c91632286029409140f7801e3a2a05cc0b9014a06f205cc9c7014b01ec0054021814a409401080a5001603dc5f1812504ba405409c808f8bba4142010c0a50016008405f80b7204a01ce1659014804300840528be304ba01cc3b38df90171008601080a5209d008607b8017014a2f8c104800b0c7a0d3401080bd00c22e941938d2f206a18f4246808f27110086052800b00421e449024021814a405405282cb1fba040c01040f7814a055205cc15122f902960908f82813b021402a4089894e1684673879b013901ce8ac8017240a018c080400b8016409c0058142807b0214039400b814a002a012c00f1de9002e005803d1c620094808400b828e002c71a9043012a4132005c1470016052405c80f700b2148404491ca81ef002c05c82cf17c6002c8f8810d1c0203dc90040b9816e407c5f1825d202a176c28e815b094e04a466181450f861f1446b92670f56100405c836882b702ec7e04149807a051c0058149059601641688521011248820a4c0b70176052402c8157a0620254812414984120b3482885df1fa6003c7458dad01f749f409a409d88fa320498a403d9ff203ec00581471ff2027401e810d024502765f1825d016e02ec04e914920f21474094814511b62a0204ec0b701760b342ee809d22b1051e090800a826b004c799412184122f8c1de84230bca09bc0908a830dc5016609980592395002e052800b2026002c82682cd204504568ba80fba28e0b348ab400b801602dc07d901f059e403a07dc00b016e294c16580fa81ef35e480f403d859e450a005c03d001603dc068400b801600f407b8025802e4104166902080173fbc7f28f83001600946518e1722b2458c02c809d816a41ea012c2091a224adc5f18147004a04d4215809c804b00f40ac812f011604540128436828f4adc104803d19c6241411993008017082401e8b5700160d1c0394143a0ae0b3480b413993e2368209ad2ff0ce104a6253929a813b14cc04e40f38a3a03ca08fc0ff098210da08ac5670a65044e03f86cc82130b348c140f5859a421a056c4a507da02b2072d29508fa309206bc04101c1034e00082910399030e49c90e0815b0e7c1b1837b08fa16641b640a18eb20ffa048c077012224446d28162811f17f43314077801e01dc0338e8880ef003c04880770bbe019c73c4077869e023c03392b10b424a0c38d87c924f601dc044851f0a22379413584a9266e4f446d08129019d01de0338e7900ce0b2c03b80b6813b00f43ba815a8123019c666407780ee0032047c0031fde003c03380031d0502161f4806701e901e62ef839506be4c5423e83d12771019e1f48e1b202200861669040803f45242ee917c803b0b3c92940159bf61b048484003803e007400f8dc10005004600b90868007007c001801500220cfc6eb80c280230054001801f00420cfc6eb90ad00223a52010c0150006008400f833f1bae40840a38003002a019c00f833f08521ad401087672042007c6eb8079003e)))) (q (q (ReplayFast.packedGroup 6 0xb3c92b405986960d3429d834904d226e44de84a500b501261a6815906960d1c024853b21de287c51789bd0cde01aa024c01f069602dc1a6853b002e43944de826906ae4602002c34d00120d24002808d01de15b426b403981520d3400580091a1e0cdc0248c4b01da00e402bc0a705090126002816702a60232023c01f1c9900e600480fd054e03b2016c0390059011600f93508073007c4698347015500b61a380d08037007c65e4015802a0d1c0134015802a006c02385a90cfe007c00a801b008e00e446985a904ba0a9415482a70066011401683ab0a0213ec33080570fea2922016c01505520a9c019837b04ba00b41a683490b4a012424d84d90b0207e43c34049802a0aa4153801b0072011c02282a5005a015c469834d068e0124253828c8093063449740458b5201b2016c0150036011c46983310b52011412e82a505520a9c016803301620164024867c80b3007c1a683470b520d241d585010cc2153482287f50d16264a02bc99711de031c4494049868e0d241d68069069a0d1c1a48c111afa1b642a689a5133626a407186b1249d01160228047868e0d2415a82b70d3a1a6c25840458b5219fa01cc5a9007202d433f4039856a0adc687401b869a002c1a484dd0512006c01c801b069a002c144804521b201748514045869a0d2426e804480373f441a6800b05120d2426e801b0092412a00dc34d068e1b7a00ac01f069a002c1a4801b09ba0a2400a80471fa2015c924922304ce016202bc34706921bc4024c347094e26e41338840808f0d3400d800b05120d2426e8039008e011602290af04d2027c4dc4045869612944dc82692162011485c4047803e00541a6801b0692430c360805880730d341a3834904e226e425784a90e1100561a6801b00160a241a484dd11a600544dc80470072012425784a9242501261a6834906963e4485880752165011e00f8e4d069a0d1c02386d3068e0d2425382ba808f0d341a4834b21963e6486f90d70e2a434a00ac34d06920d2c024805704d2011c133801521963e643a890de80af0d341a4834b00ae09c49c686c1216201d685789332171015e1a683490696488c90c922d1f661c5490f4049869a0d1c1a486c50072099c0b24039869a0d243bd90b68037234c0248039069a002c2d48349000a006c054808b02be0a0c3dc401b803e01241a6800b001216a4002834b00ea097414186f5064e0c3c097853304a2163c2c68567020e19f400d80570ed237d400f834d068e124c1a485a5006612c434985c30db2182c05780d90272015203ac049069a00242d48349000a1ee4097834d0b520d2c03a8532815f264c4f48a19142217ac4e5401b868e0d2400d8ccb0b920b82024c8d3068e258201cc03901960d340058049041a02bc1138cca80930d3400485a906920014186831100921a1409784fd197d00e6065834d001200141a58203041600e412c813b0259032e05b80cb05960d2c05b834d068e40544aa80b3868e02cc4c240cb803e030e1a38055029502861a6800b014102d615482a71a1d029e00280a68167007c1ab40a7861a0c3c04540a1868e09f204ac01f2561024600f85a0811f116c005407d859e47c203dc2cb24e9007e0478fe5002e023c053808f2022007c1a08066809f013c03d807c811f02442ef808e8123030c46985dd012202541a08134812b177482040918bba390a01bc0a9006e05643924053a6fa0ea4724850300a500be0338fe501d2024401793c70086116c1a78f7f01f201641338d808123405c04a802f876a029a00cc091003206a405a92b30fea005c007802f01ed00660d480b525661fd413380190142005c017c7f9057a01743a3825f04c6099c0d4802f0422034a017cd4125621fdc6bf85a10f5a1e6c3c183251c721dac3e88781101e07fc06580d501ae16fc21c84f307121c54059802f0a3612ca06bc5b3258d035695887f70ff21d1c2de85c1087e204c2f780d38472063a065c0b927864792050c1a925661fd412e801703f216843d6879b20ae3f4c06580a1016e03ec88940cba0823e2c9e3904c816b0ed42ef80a681431b84826405d859a177402ac09d1a6a017402a8f8080770fbc01d80a08157033458c405d819a234a02acfe70062408448e8d5480633f9c02a805d0062480a02ec15700aa409a018d205241e379c6f192070b421f24476851d00264a3c6618545093a00c406a40398a7600e42994059a56232f49339261034a066c0d781f906f61642012c00f19a2009473840558196408402a80ab017a02fc00083bd08461624236852b07ce02d202ac0bf017a000402c805500ba4092065c34d1fce01fc6aa40c9826a3fe205cc5db03050126186867e807300e4054842b009102d605a824a81574a5424480b907de10841e48529015617da02ec5df0fe61d743f8805d07a206946548cb12565030e2ee85d920c100c628e85df0b424a0c47687370f9220bc218840319861f9425287b500620f92012c0251d15025604a901e816b0d8c98a83a70f4d013e05d804e815b026c80940a7a03e176c80a40a58006432c04190c6814738ac2c58384810f4ebc2bd810080fb02e4053406781963f92028c0c91fd500360068572807f00fc0734041814a0032010c0210019002e005800c806334543d686c30bba49fc0c286bf05920f6c2018174805f101437b402ba102) (ReplayFast.packedGroup 5 0x46008806b003a00647f2401d81320074034810b0049007601280110012099c00e8f8e804b006404c80bf1fad00661658099017e02da008c0411ffa026405f807b016d00260088d850022002405d80bd082500460048011010e0062010c00f010a39da00cc03d0023006401280111ff50066012900f004a009c010807d004a38c48088025005e0062013c0251fca00940108e31004e471c16791e0804f004c01c87c7203e0394793402580420b2c01280111ff9009600f82cb0043002405d80b68033404c722801105960192008c009017a002a004c0270012116c008909b1ac20b4485c40119f82002405f89c680133f04004819100e200361668fd280130024008800d001642641669088801b42c485a90b301e642e2004c8d3004217842f3800900e200a40068fbf00561ecc03086410cce009400c803100ea4312018c00d049a3f1a012c01100fd00360088fc9002200c401088d3001a020c33380711f7e00fc00c80571f2a3e6c7c9804d0049003601080290062234c02c807300a6028c0068d02805301a43d985e1012e008403888d3002200a47df807f00ee011c72540718102422a014c5e10c8600c4010800900523df40448070805300c401088d30bc2025c0348059002200a48479099212224cc84b40298bc2025c0088089007e00a47124089808e234a02cc0110112016c7be8f951f324e3402c408980fe400a018c0211f7e3ef40188081803e426a018c5e7006200847df802b018204340088fc7049a01d403fd0d500ba428203ac0770cce0064675402b88b6000c03480a5020a00ac8648269003900860108083001500c60208fbf1f7a00441a7836512ca00c40238fd115321b1c28080090106020424a403f805e4282018c0312135004600885e5007e2592008cfc51a120044690907a802301d4167801080eb0b3c860407386520ce41068d028087129c021406980d201b6035806c80d301a43c880bf027d01b60208ffc80d7007c807406980824034001904d00d2414406280c880d301a400f91d680d3116c3c88df3059600ba032c01f233d015602d8f7c803f007c02a4031803e00c202dc01f278d016600f87f480af007c0664035803e00d2024c01f1b41010e00f8ce68073007c94140378a3a4e1c05c402d803e022200ec01f1bf100160028064802b01fc002c0a1003e030c002802d002a0d2c00e80b7006e02cc0394037802a00b4002801d016e00dc00b834d00120d1c021811105a248f201bc015005a001400e834d230602dc168914a803b047c01b4005805a02a400a834d00160d2401c80fd01fe015c002815913ca01241a6834b016e00741a580b700b2)) (q (ReplayFast.packedGroup 4 0x3cda008c04104f9000e0208002801700ec801400380064002000c00100ce002c00a801e80170004020896280030d34004800b00010036020800d002240341668ffa8033017482640118022234a00ac2cb029d00360068fc08023099c024818d0035000600081128017000400a40078002001a004c0630003002c00e800900420002005c01d00123f8a000c0090002004422d800b2001002601180190012099c00d4023804606440008027040e00940d483e9208d009600080851fd500060208029004a0002014c02504f9009e0148027003a3fea014c029059a0062014c01d201a009e0138023800238c47f4857f010a3332000c0190012099c014819b033202440d281f900120044253801904ce38c4000879b0e3e0db4657892b019e0dec200814500de03c401180930066399a014d2610129009e014824d0056009c7f5402b802200242538044804f009c23e937d0012093400c8267006a39fa013c24d004e413400c82cd202500a61bd931508fa009c1268029242a0142014d31508fa009c126904300224c5423e802706be0f4412680372099009e004804300210096004802d0021007604780108033004422d800b1ffa00447188009003e006401691c6803300447188019013a486c901805f2421006600f8e31228647248e38181021d) (q (ReplayFast.packedGroup 3 0x44698017059a015c7c58009208100160368001059a0322001c041000a234a000c8d300ce000480b80dd000e000c005805b02824052005cf7f00120372003c0dd06ca407c01c87c7015a405402580e8800b09f400780050016400c7fd8007000601e473b400b800e026c001400792c600247be805b000e400a002c0012009000e00180192025000e0209000800300048078001001a001400180010379001600080e911a5000e00280668003000c000805d1f16000c02b88d28007234c00080411c62004c0078003002246447a68ec900aa002a008c8d30006004c02080011efa4034168801100b6400c9ce804f0076) (ReplayFast.packedGroup 0 0x2806d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34523 : (runProg 6 (evenMask 217) (s34523,get4 s34523 0) p34523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h29 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119 h125 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34523 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R (R Z7218 u10 10) u74 74),(R u65 Z28 65)⟩,⟨(R Z1173 u55 55),Z4638,(R (R Z7687 u85 85) u125 125),(R Z1173 u55 55)⟩,⟨Z1977,Z5439,Z1977,Z1977⟩,⟨Z2775,Z6536,Z2775,Z2775⟩⟩,⟨⟨Z335,Z4054,(R Z7313 u82 82),Z335⟩,⟨Z1406,(R Z4848 u127 127),Z1406,Z1406⟩,⟨Z2144,Z5777,Z2144,Z2144⟩,⟨(R Z3049 u115 115),(R (R Z6756 u10 10) u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z601,Z4230,(R Z7428 u85 85),Z601⟩,⟨(R u32 Z1577 32),Z5068,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2279 112),Z6062,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R Z6855 u125 125),Z3337,Z3337⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4418 u127 127),(R Z7550 u82 82),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,Z5226,Z1822,Z1822⟩,⟨(R u48 Z2464 48),(R Z6304 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3613,(R (R (R Z7042 u10 10) u74 74) u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z160,Z3860,(R (R (R Z7238 u10 10) u74 74) u89 89),Z160⟩,⟨(R u32 Z1219 32),Z4678,(R (R Z7711 u89 89) u125 125),(R u32 Z1219 32)⟩,⟨Z2018,Z5484,Z2018,Z2018⟩,⟨Z2840,Z6592,Z2840,Z2840⟩⟩,⟨⟨Z375,Z4090,(R Z7335 u85 85),Z375⟩,⟨(R u32 Z1431 32),Z4922,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2200,(R Z5831 u127 127),Z2200,Z2200⟩,⟨Z3093,(R Z6778 u125 125),Z3093,Z3093⟩⟩,⟨⟨Z657,Z4276,Z7455,Z657⟩,⟨(R u32 Z1637 32),Z5117,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2314,Z6130,Z2314,Z2314⟩,⟨Z3430,(R (R Z6902 u10 10) u74 74),Z3430,Z3430⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4460,(R Z7582 u89 89),(R (R Z986 u67 67) u115 115)⟩,⟨Z1856,Z5272,Z1856,Z1856⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6364 u82 82),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3654,(R Z7081 u125 125),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3881,(R (R (R Z7256 u10 10) u74 74) u125 125),(R u65 Z238 65)⟩,⟨Z1311,(R Z4730 u127 127),(R Z7758 u125 125),Z1311⟩,⟨(R u48 Z2048 48),Z5591,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z6672 u125 125),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4130,(R Z7361 u125 125),(R (R Z455 u74 74) u89 89)⟩,⟨(R u29 Z1476 29),Z4959,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2225,(R Z5870 u127 127),Z2225,Z2225⟩,⟨Z3158,(R Z6800 u82 82),Z3158,Z3158⟩⟩,⟨⟨(R Z721 u110 110),Z4318,(R (R Z7500 u82 82) u125 125),(R Z721 u110 110)⟩,⟨(R u96 Z1656 96),(R Z5164 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2351 48),(R (R (R Z6185 u10 10) u74 74) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3464,(R (R Z6948 u82 82) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1025,Z4502,Z7621,Z1025⟩,⟨Z1899,Z5321,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),Z6425,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3688,(R (R (R Z7176 u10 10) u74 74) u85 85),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3996,(R (R (R Z7286 u10 10) u74 74) u125 125),(R Z296 u66 66)⟩,⟨Z1369,Z4763,Z1369,Z1369⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5671 u127 127),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2996 u114 114),(R Z6734 u82 82),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z550,Z4190,(R (R Z7399 u82 82) u85 85),Z550⟩,⟨(R u32 Z1532 32),Z5021,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2241,Z6004,Z2241,Z2241⟩,⟨Z3234,(R Z6819 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z765,Z4358,(R (R Z7520 u82 82) u89 89),Z765⟩,⟨(R (R Z1762 u66 66) u114 114),Z5201,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2409 48),(R (R (R Z6232 u10 10) u74 74) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3525,(R Z6982 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z1112,(R Z4586 u127 127),(R (R Z7651 u85 85) u125 125),Z1112⟩,⟨Z1945,Z5410,Z1945,Z1945⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6492 u85 85) u125 125),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3758,(R (R (R Z7201 u10 10) u74 74) u125 125),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z7224 u10 10) u74 74),(R u65 Z32 65)⟩,⟨(R u119 Z1193 119),Z4652,(R Z7691 u89 89),(R u119 Z1193 119)⟩,⟨(R Z2001 u55 55),Z5445,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2782 u114 114),Z6548,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z346,Z4062,(R Z7320 u85 85),Z346⟩,⟨(R Z1410 u89 89),Z4904,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2164,(R Z5785 u127 127),Z2164,Z2164⟩,⟨Z3054,(R (R Z6762 u10 10) u74 74),Z3054,Z3054⟩⟩,⟨⟨Z616,Z4242,(R Z7434 u89 89),Z616⟩,⟨(R u32 Z1581 32),(R Z5072 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2286 112),Z6076,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3385,Z6863,Z3385,Z3385⟩⟩,⟨⟨Z894,Z4432,(R (R Z7560 u82 82) u125 125),Z894⟩,⟨Z1840,Z5235,Z1840,Z1840⟩,⟨(R u48 Z2469 48),Z6317,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3617,(R (R Z7048 u10 10) u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z186,Z3864,(R (R (R Z7242 u10 10) u74 74) u89 89),Z186⟩,⟨(R u96 Z1235 96),Z4694,(R (R Z7726 u89 89) u125 125),(R u96 Z1235 96)⟩,⟨(R u119 Z2022 119),(R Z5493 u127 127),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2864 u55 55),Z6604,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z380,Z4098,(R Z7341 u85 85),Z380⟩,⟨(R u96 Z1445 96),Z4929,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,(R Z5849 u127 127),Z2205,Z2205⟩,⟨Z3100,Z6783,Z3100,Z3100⟩⟩,⟨⟨(R Z667 u93 93),Z4286,(R Z7467 u125 125),(R Z667 u93 93)⟩,⟨(R u96 Z1644 96),Z5122,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2319,Z6145,Z2319,Z2319⟩,⟨Z3436,(R (R (R Z6906 u10 10) u74 74) u89 89),Z3436,Z3436⟩⟩,⟨⟨Z993,(R Z4468 u127 127),Z7589,Z993⟩,⟨Z1860,Z5293,Z1860,Z1860⟩,⟨(R u113 Z2518 113),(R Z6373 u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3663,(R (R Z7094 u82 82) u125 125),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z263,Z3885,(R (R Z7262 u10 10) u74 74),Z263⟩,⟨(R Z1328 u10 10),Z4735,Z7780,(R Z1328 u10 10)⟩,⟨(R u112 Z2064 112),Z5611,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R Z6688 u125 125),Z2962,Z2962⟩⟩,⟨⟨Z522,Z4150,Z7367,Z522⟩,⟨(R u29 Z1481 29),Z4981,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2229,Z5922,Z2229,Z2229⟩,⟨Z3175,(R Z6806 u85 85),Z3175,Z3175⟩⟩,⟨⟨Z737,Z4330,(R (R Z7504 u82 82) u85 85),Z737⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5176,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2361 48),(R (R Z6194 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3498,(R Z6954 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z1037 u82 82),Z4554,(R (R Z7634 u85 85) u89 89),(R Z1037 u82 82)⟩,⟨Z1919,Z5357,Z1919,Z1919⟩,⟨Z2674,Z6440,Z2674,Z2674⟩,⟨Z3704,(R (R Z7180 u10 10) u74 74),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z308,Z4012,Z7294,Z308⟩,⟨Z1375,Z4770,Z1375,Z1375⟩,⟨Z2113,(R Z5679 u127 127),Z2113,Z2113⟩,⟨Z3005,Z6739,Z3005,Z3005⟩⟩,⟨⟨(R Z559 u67 67),Z4198,(R (R Z7410 u82 82) u125 125),(R Z559 u67 67)⟩,⟨(R u96 Z1556 96),(R Z5041 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),(R Z6026 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6829 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z769,Z4374,(R Z7526 u82 82),Z769⟩,⟨(R (R Z1787 u3 3) u33 33),Z5208,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2429 112),Z6253,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3534,(R (R Z6991 u89 89) u125 125),Z3534,Z3534⟩⟩,⟨⟨Z1137,Z4596,(R (R Z7659 u85 85) u125 125),Z1137⟩,⟨Z1953,(R Z5416 u127 127),Z1953,Z1953⟩,⟨Z2737,(R Z6497 u89 89),Z2737,Z2737⟩,⟨Z3762,(R (R (R Z7205 u10 10) u74 74) u82 82),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3842,(R (R (R Z7228 u10 10) u74 74) u85 85),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u32 Z1203 32),Z4660,(R Z7697 u89 89),(R u32 Z1203 32)⟩,⟨Z2007,Z5464,Z2007,Z2007⟩,⟨(R u119 Z2816 119),Z6564,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R Z351 u67 67),Z4070,Z7325,(R Z351 u67 67)⟩,⟨(R u32 Z1414 32),Z4911,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2183 u110 110),Z5800,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3078,Z6766,Z3078,Z3078⟩⟩,⟨⟨Z622,Z4256,(R Z7442 u89 89),Z622⟩,⟨(R u96 Z1606 96),Z5083,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2300,Z6092,Z2300,Z2300⟩,⟨Z3393,(R Z6873 u125 125),Z3393,Z3393⟩⟩,⟨⟨Z936,Z4442,(R Z7568 u85 85),Z936⟩,⟨Z1846,Z5241,Z1846,Z1846⟩,⟨(R u112 Z2475 112),(R Z6346 u125 125),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3632,(R Z7057 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3873,(R (R (R (R Z7247 u10 10) u74 74) u89 89) u125 125),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z4710,Z7734,(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),Z5506,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2869 119),Z6620,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z392,Z4106,(R Z7345 u89 89),Z392⟩,⟨(R u96 Z1452 96),(R Z4936 u127 127),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2210,(R Z5859 u127 127),Z2210,Z2210⟩,⟨Z3108,Z6791,Z3108,Z3108⟩⟩,⟨⟨(R Z692 u10 10),Z4294,(R Z7478 u125 125),(R Z692 u10 10)⟩,⟨(R u96 Z1648 96),Z5131,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,Z6160,Z2339,Z2339⟩,⟨Z3452,(R (R Z6912 u10 10) u74 74),Z3452,Z3452⟩⟩,⟨⟨Z999,Z4482,(R Z7596 u125 125),Z999⟩,⟨Z1869,Z5305,Z1869,Z1869⟩,⟨Z2628,(R Z6384 u82 82),Z2628,Z2628⟩,⟨Z3672,(R Z7125 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z277,Z3978,(R (R (R Z7271 u10 10) u74 74) u125 125),Z277⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4746,(R Z7796 u125 125),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2071 112),Z5619,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2973,(R Z6717 u82 82),Z2973,Z2973⟩⟩,⟨⟨(R Z537 u3 3),Z4162,Z7374,(R Z537 u3 3)⟩,⟨(R u29 Z1486 29),(R Z4990 u127 127),(R u29 Z1486 29),(R u29 Z1486 29)⟩,⟨Z2233,Z5960,Z2233,Z2233⟩,⟨Z3184,Z6810,Z3184,Z3184⟩⟩,⟨⟨Z746,Z4338,(R (R Z7510 u82 82) u85 85),Z746⟩,⟨Z1723,Z5185,Z1723,Z1723⟩,⟨Z2401,(R (R Z6208 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3506,Z6966,Z3506,Z3506⟩⟩,⟨⟨(R Z1041 u82 82),Z4564,(R (R Z7638 u85 85) u89 89),(R Z1041 u82 82)⟩,⟨Z1924,Z5378,Z1924,Z1924⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z6460 u85 85),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3716,(R (R Z7186 u10 10) u74 74),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4024,Z7304,(R (R Z321 u3 3) u5 5)⟩,⟨Z1380,Z4777,Z1380,Z1380⟩,⟨Z2128,Z5703,Z2128,Z2128⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6748 u10 10) u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4206,Z7416,Z565⟩,⟨(R u96 Z1560 96),Z5058,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),(R (R Z6035 u10 10) u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6833 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z774,Z4390,(R Z7534 u82 82),Z774⟩,⟨Z1796,Z5214,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6268,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3543,(R Z7000 u125 125),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),Z4604,(R (R Z7666 u85 85) u125 125),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1960,Z5429,Z1960,Z1960⟩,⟨Z2754,(R Z6508 u89 89),Z2754,Z2754⟩,⟨Z3767,(R (R (R Z7209 u10 10) u74 74) u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3854,(R (R (R Z7233 u10 10) u74 74) u85 85),Z141⟩,⟨(R u32 Z1212 32),Z4668,(R Z7703 u89 89),(R u32 Z1212 32)⟩,⟨Z2014,Z5477,Z2014,Z2014⟩,⟨(R (R u119 (R Z2835 u115 115) 119) u127 127),Z6576,(R (R u119 (R Z2835 u115 115) 119) u127 127),(R (R u119 (R Z2835 u115 115) 119) u127 127)⟩⟩,⟨⟨Z359,Z4082,(R Z7331 u125 125),Z359⟩,⟨(R u32 Z1424 32),Z4915,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z5813 u127 127),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3086,Z6770,Z3086,Z3086⟩⟩,⟨⟨Z646,Z4264,Z7451,Z646⟩,⟨(R u32 Z1630 32),Z5097,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2307,(R Z6115 u82 82),Z2307,Z2307⟩,⟨Z3399,(R Z6887 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4450,(R Z7576 u85 85),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z5251,Z1851,Z1851⟩,⟨(R u112 Z2483 112),(R (R Z6356 u82 82) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3647,Z7066,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3877,(R (R Z7251 u10 10) u74 74),(R u65 Z225 65)⟩,⟨(R u29 Z1255 29),(R Z4720 u127 127),(R Z7747 u125 125),(R u29 Z1255 29)⟩,⟨(R u48 Z2041 48),Z5557,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2892,Z6648,Z2892,Z2892⟩⟩,⟨⟨Z405,(R Z4118 u127 127),(R (R Z7352 u89 89) u125 125),Z405⟩,⟨(R u29 Z1471 29),Z4953,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2218,Z5866,Z2218,Z2218⟩,⟨(R u29 Z3120 29),(R (R Z6795 u82 82) u89 89),(R u29 Z3120 29),(R u29 Z3120 29)⟩⟩,⟨⟨(R Z697 u10 10),Z4306,(R (R Z7489 u82 82) u85 85),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),(R Z5156 u127 127),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6176 u10 10) u74 74),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3458,(R Z6934 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z1011,Z4492,Z7605,Z1011⟩,⟨(R Z1892 u33 33),(R Z5312 u127 127),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2648,(R (R Z6398 u82 82) u125 125),Z2648,Z2648⟩,⟨Z3679,Z7161,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z289,Z3986,(R (R Z7280 u10 10) u74 74),Z289⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4758,(R Z7832 u125 125),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2079,(R Z5649 u127 127),Z2079,Z2079⟩,⟨Z2988,Z6725,Z2988,Z2988⟩⟩,⟨⟨Z542,Z4172,(R Z7382 u125 125),Z542⟩,⟨(R u32 (R u29 Z1522 29) 32),(R Z5001 u127 127),(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,⟨Z2237,Z5977,Z2237,Z2237⟩,⟨(R (R Z3207 u110 110) u125 125),Z6815,(R (R Z3207 u110 110) u125 125),(R (R Z3207 u110 110) u125 125)⟩⟩,⟨⟨Z761,Z4348,(R (R Z7514 u82 82) u89 89),Z761⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z5192 u127 127),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),(R (R Z6224 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3515,(R Z6974 u85 85),Z3515,Z3515⟩⟩,⟨⟨Z1101,Z4572,(R Z7645 u85 85),Z1101⟩,⟨Z1931,Z5384,Z1931,Z1931⟩,⟨(R u49 Z2688 49),(R Z6476 u85 85),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3733,(R (R (R Z7191 u10 10) u74 74) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z328,Z4042,(R (R Z7308 u82 82) u85 85),Z328⟩,⟨Z1395,Z4800,Z1395,Z1395⟩,⟨Z2134,Z5753,Z2134,Z2134⟩,⟨Z3035,(R (R (R Z6752 u10 10) u74 74) u85 85),Z3035,Z3035⟩⟩,⟨⟨Z590,Z4220,(R Z7424 u85 85),Z590⟩,⟨(R u32 (R u29 Z1573 29) 32),Z5064,(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,⟨(R u112 Z2269 112),(R Z6045 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,Z6843,Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4404,(R Z7540 u82 82),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5218,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2460 48),Z6288,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3564,(R (R Z7037 u10 10) u74 74),Z3564,Z3564⟩⟩,⟨⟨Z1148,Z4622,(R Z7676 u85 85),Z1148⟩,⟨(R Z1972 u110 110),Z5435,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2762,(R (R Z6530 u89 89) u125 125),Z2762,Z2762⟩,⟨Z3774,(R (R (R (R Z7214 u10 10) u74 74) u82 82) u125 125),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R (R Z7219 u10 10) u74 74),(R u65 Z29 65)⟩,⟨(R u119 Z1184 119),Z4642,(R Z7688 u89 89),(R u119 Z1184 119)⟩,⟨Z1988,Z5440,Z1988,Z1988⟩,⟨Z2776,Z6540,Z2776,Z2776⟩⟩,⟨⟨Z336,Z4056,(R Z7314 u82 82),Z336⟩,⟨(R Z1407 u89 89),Z4899,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2158 u10 10),Z5781,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3050 u115 115) u127 127),(R (R Z6757 u10 10) u74 74),(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨(R Z612 u74 74),Z4234,(R Z7429 u85 85),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),Z5069,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2280 112),Z6064,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,Z6857,Z3339,Z3339⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4422,(R (R Z7551 u82 82) u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z5228,Z1828,Z1828⟩,⟨(R u48 Z2466 48),(R Z6306 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3614,(R (R Z7043 u10 10) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z161,Z3861,(R (R (R Z7239 u10 10) u74 74) u89 89),Z161⟩,⟨(R u32 Z1221 32),Z4682,(R Z7716 u89 89),(R u32 Z1221 32)⟩,⟨(R u119 Z2019 119),Z5486,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2853,Z6596,Z2853,Z2853⟩⟩,⟨⟨Z377,Z4092,(R Z7336 u85 85),Z377⟩,⟨(R u32 Z1432 32),Z4923,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2201,(R Z5834 u127 127),Z2201,Z2201⟩,⟨Z3094,(R Z6779 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z659,Z4278,Z7459,Z659⟩,⟨(R u32 Z1639 32),Z5118,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2315,Z6132,Z2315,Z2315⟩,⟨Z3432,(R (R (R Z6903 u10 10) u74 74) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4462,(R Z7585 u89 89),(R (R Z988 u67 67) u115 115)⟩,⟨Z1857,Z5280,Z1857,Z1857⟩,⟨(R u113 Z2515 113),(R Z6365 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3656,(R (R Z7083 u82 82) u85 85),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z247,Z3882,(R (R Z7257 u10 10) u74 74),Z247⟩,⟨Z1312,(R Z4732 u127 127),(R Z7768 u125 125),Z1312⟩,⟨(R u48 Z2050 48),Z5592,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,Z6680,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4134,Z7363,Z512⟩,⟨(R u29 Z1477 29),Z4962,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2226,(R Z5871 u127 127),Z2226,Z2226⟩,⟨Z3163,(R Z6801 u82 82),Z3163,Z3163⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4320,(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z723 u74 74) u110 110)⟩,⟨(R u96 Z1657 96),Z5167,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z6190 u10 10) u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R Z6949 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1034,Z4506,Z7630,Z1034⟩,⟨Z1905,(R Z5326 u127 127),Z1905,Z1905⟩,⟨Z2671,Z6428,Z2671,Z2671⟩,⟨Z3699,(R (R (R Z7177 u10 10) u74 74) u89 89),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3998,(R (R Z7290 u10 10) u74 74),(R Z298 u66 66)⟩,⟨Z1371,(R Z4767 u127 127),Z1371,Z1371⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5672,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z6735,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z551,Z4192,(R (R Z7400 u82 82) u89 89),Z551⟩,⟨(R u32 Z1533 32),Z5022,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,Z6005,Z2242,Z2242⟩,⟨(R Z3235 u55 55),(R Z6823 u85 85),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z766,Z4362,(R (R (R Z7521 u82 82) u89 89) u125 125),Z766⟩,⟨(R (R Z1763 u66 66) u114 114),Z5202,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2410 48),(R Z6240 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,(R Z6984 u89 89),Z3528,Z3528⟩⟩,⟨⟨Z1114,(R Z4588 u127 127),(R Z7652 u85 85),Z1114⟩,⟨Z1946,(R Z5411 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z6493 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3759,(R (R (R Z7202 u10 10) u74 74) u82 82),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3830,(R (R Z7225 u10 10) u74 74),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u119 Z1194 119),Z4654,(R Z7694 u89 89),(R u119 Z1194 119)⟩,⟨(R Z2002 u55 55),Z5447,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2783 u114 114),Z6552,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z347 u67 67),Z4064,(R Z7321 u89 89),(R Z347 u67 67)⟩,⟨Z1411,Z4905,Z1411,Z1411⟩,⟨Z2165,Z5786,Z2165,Z2165⟩,⟨Z3073,(R (R (R Z6763 u10 10) u74 74) u125 125),Z3073,Z3073⟩⟩,⟨⟨(R Z617 u74 74),Z4246,(R Z7435 u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),Z5078,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2287 112),Z6080,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3386,Z6869,Z3386,Z3386⟩⟩,⟨⟨(R u2 Z895 2),Z4434,(R (R Z7565 u82 82) u125 125),(R u2 Z895 2)⟩,⟨Z1843,Z5237,Z1843,Z1843⟩,⟨(R u48 Z2471 48),Z6320,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3618,(R (R (R Z7052 u10 10) u74 74) u125 125),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z187,Z3866,(R (R (R Z7243 u10 10) u74 74) u89 89),Z187⟩,⟨(R u96 Z1236 96),Z4702,(R Z7730 u89 89),(R u96 Z1236 96)⟩,⟨(R u119 Z2023 119),Z5495,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2865 u55 55),Z6608,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z383,Z4100,(R (R Z7342 u85 85) u125 125),Z383⟩,⟨(R u96 Z1446 96),Z4932,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2206,Z5855,Z2206,Z2206⟩,⟨Z3101,Z6784,Z3101,Z3101⟩⟩,⟨⟨(R Z668 u93 93),Z4288,Z7472,(R Z668 u93 93)⟩,⟨(R u96 Z1645 96),(R Z5126 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2332,Z6148,Z2332,Z2332⟩,⟨Z3437,(R (R Z6907 u10 10) u74 74),Z3437,Z3437⟩⟩,⟨⟨Z995,Z4474,Z7590,Z995⟩,⟨Z1864,Z5298,Z1864,Z1864⟩,⟨(R u113 Z2519 113),(R Z6376 u82 82),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3665,(R Z7113 u85 85),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z267,Z3886,(R (R Z7263 u10 10) u74 74),Z267⟩,⟨Z1329,Z4736,(R Z7781 u125 125),Z1329⟩,⟨(R u112 Z2065 112),Z5613,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z6708 u125 125),Z2965,Z2965⟩⟩,⟨⟨Z531,Z4154,Z7368,Z531⟩,⟨(R u29 Z1483 29),Z4982,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2230,Z5934,Z2230,Z2230⟩,⟨Z3180,(R Z6807 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z739,Z4332,(R (R Z7505 u82 82) u85 85),Z739⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5177 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2362 48),(R (R Z6200 u10 10) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3500,(R (R Z6958 u82 82) u125 125),Z3500,Z3500⟩⟩,⟨⟨(R Z1038 u82 82),Z4556,(R (R Z7635 u85 85) u89 89),(R Z1038 u82 82)⟩,⟨Z1920,(R Z5362 u127 127),Z1920,Z1920⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z6448 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3706,(R (R Z7181 u10 10) u74 74),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z309,Z4014,(R Z7295 u85 85),Z309⟩,⟨Z1376,Z4771,Z1376,Z1376⟩,⟨Z2115,Z5687,Z2115,Z2115⟩,⟨Z3006,Z6742,Z3006,Z3006⟩⟩,⟨⟨(R Z560 u67 67),Z4200,(R Z7411 u85 85),(R Z560 u67 67)⟩,⟨(R u96 Z1557 96),(R Z5053 u127 127),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),(R Z6028 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6830 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z771,Z4382,(R (R Z7530 u82 82) u125 125),Z771⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5209,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2431 112),Z6257,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3536,Z6994,Z3536,Z3536⟩⟩,⟨⟨Z1141,Z4598,(R Z7660 u85 85),Z1141⟩,⟨Z1954,Z5418,Z1954,Z1954⟩,⟨Z2748,(R Z6500 u89 89),Z2748,Z2748⟩,⟨Z3763,(R (R (R Z7206 u10 10) u74 74) u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3847,(R (R (R Z7229 u10 10) u74 74) u85 85),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u32 Z1206 32),Z4662,(R Z7698 u89 89),(R u32 Z1206 32)⟩,⟨(R u119 Z2009 119),(R Z5472 u127 127),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2823 119),(R Z6568 u125 125),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z352 u67 67),Z4072,Z7326,(R Z352 u67 67)⟩,⟨(R u32 Z1418 32),Z4912,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z5801 u127 127),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3080,(R Z6767 u85 85),Z3080,Z3080⟩⟩,⟨⟨(R u29 Z628 29),Z4258,(R (R Z7443 u89 89) u125 125),(R u29 Z628 29)⟩,⟨(R (R Z1624 u93 93) u127 127),(R Z5087 u127 127),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨Z2301,Z6096,Z2301,Z2301⟩,⟨Z3394,(R Z6882 u125 125),Z3394,Z3394⟩⟩,⟨⟨Z941,Z4444,(R Z7570 u85 85),Z941⟩,⟨Z1847,Z5242,Z1847,Z1847⟩,⟨(R u112 Z2476 112),(R Z6348 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3639,Z7061,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3874,(R (R Z7248 u10 10) u74 74),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z4714,Z7735,(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),(R Z5507 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2870 119),Z6624,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z401,Z4110,(R Z7346 u89 89),Z401⟩,⟨(R u96 Z1456 96),Z4937,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2212,(R Z5862 u127 127),Z2212,Z2212⟩,⟨(R u29 Z3109 29),(R Z6792 u125 125),(R u29 Z3109 29),(R u29 Z3109 29)⟩⟩,⟨⟨(R Z693 u10 10),Z4296,(R Z7482 u125 125),(R Z693 u10 10)⟩,⟨(R u96 Z1649 96),Z5133,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6164,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3454,(R (R (R Z6916 u10 10) u74 74) u125 125),Z3454,Z3454⟩⟩,⟨⟨Z1005,Z4484,Z7598,Z1005⟩,⟨Z1870,(R Z5306 u127 127),Z1870,Z1870⟩,⟨Z2645,(R Z6393 u82 82),Z2645,Z2645⟩,⟨Z3674,(R Z7126 u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z282,Z3980,(R (R Z7273 u10 10) u74 74),Z282⟩,⟨(R (R Z1355 u82 82) u89 89),Z4749,(R Z7802 u125 125),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2073 112),(R Z5624 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2978,Z6718,Z2978,Z2978⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4164,Z7375,(R (R Z538 u3 3) u9 9)⟩,⟨Z1519,Z4993,Z1519,Z1519⟩,⟨Z2234,(R (R Z5962 u10 10) u74 74),Z2234,Z2234⟩,⟨Z3202,Z6811,Z3202,Z3202⟩⟩,⟨⟨Z747,Z4342,(R (R (R Z7511 u82 82) u85 85) u125 125),Z747⟩,⟨(R u2 Z1725 2),(R Z5186 u127 127),(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2402 48),(R (R Z6212 u10 10) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3508,(R (R Z6971 u85 85) u89 89),Z3508,Z3508⟩⟩,⟨⟨(R u29 Z1044 29),Z4566,(R (R Z7640 u85 85) u89 89),(R u29 Z1044 29)⟩,⟨Z1925,Z5380,Z1925,Z1925⟩,⟨Z2681,(R Z6464 u85 85),Z2681,Z2681⟩,⟨Z3719,(R (R (R Z7187 u10 10) u74 74) u125 125),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4026,Z7305,(R (R Z322 u3 3) u5 5)⟩,⟨Z1383,Z4778,Z1383,Z1383⟩,⟨Z2130,(R Z5704 u127 127),Z2130,Z2130⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6749 u10 10) u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4214,Z7421,(R Z586 u10 10)⟩,⟨(R u96 Z1561 96),Z5059,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),(R (R Z6036 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6837 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z775,Z4394,(R Z7537 u82 82),Z775⟩,⟨(R Z1812 u115 115),Z5215,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2456 48),Z6272,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3555,Z7004,Z3555,Z3555⟩⟩,⟨⟨(R Z1145 u85 85),Z4606,(R Z7670 u85 85),(R Z1145 u85 85)⟩,⟨Z1966,Z5431,Z1966,Z1966⟩,⟨(R Z2755 u50 50),(R Z6516 u89 89),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3769,(R (R (R Z7210 u10 10) u74 74) u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3855,(R (R (R Z7235 u10 10) u74 74) u85 85),(R u2 Z152 2)⟩,⟨(R u32 Z1215 32),(R Z4670 u127 127),(R (R Z7704 u89 89) u125 125),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),Z5478,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6580,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z365,Z4084,(R (R Z7332 u85 85) u89 89),Z365⟩,⟨(R u32 Z1425 32),Z4916,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,Z5814,Z2189,Z2189⟩,⟨Z3087,Z6773,Z3087,Z3087⟩⟩,⟨⟨Z648,Z4266,(R Z7452 u125 125),Z648⟩,⟨(R u32 Z1633 32),Z5100,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2309,(R Z6116 u82 82),Z2309,Z2309⟩,⟨Z3424,(R Z6889 u85 85),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4452,(R (R Z7577 u85 85) u125 125),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1852,Z5253,Z1852,Z1852⟩,⟨(R u112 Z2484 112),(R (R Z6357 u82 82) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3649,(R Z7067 u125 125),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3878,(R (R Z7252 u10 10) u74 74),(R u65 Z227 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4722,Z7752,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z5582,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2921 113),(R Z6649 u125 125),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4122,Z7353,(R u65 Z443 65)⟩,⟨(R u29 Z1472 29),Z4954,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2219,(R Z5867 u127 127),Z2219,Z2219⟩,⟨(R u29 Z3121 29),(R Z6796 u82 82),(R u29 Z3121 29),(R u29 Z3121 29)⟩⟩,⟨⟨Z705,(R Z4310 u127 127),(R (R Z7490 u82 82) u89 89),Z705⟩,⟨(R u96 Z1653 96),Z5158,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z6178 u10 10) u74 74) u82 82),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3460,(R Z6935 u89 89),Z3460,Z3460⟩⟩,⟨⟨Z1014,Z4494,(R Z7611 u125 125),Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),Z5314,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z6400 u82 82) u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3682,(R Z7172 u125 125),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z293,Z3990,(R (R Z7281 u10 10) u74 74),Z293⟩,⟨(R (R Z1359 u74 74) u82 82),Z4760,(R Z7852 u125 125),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2083,(R Z5652 u127 127),Z2083,Z2083⟩,⟨Z2991,Z6726,Z2991,Z2991⟩⟩,⟨⟨Z544,Z4174,Z7386,Z544⟩,⟨(R u32 (R u29 Z1523 29) 32),Z5012,(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,⟨Z2238,(R Z5987 u89 89),Z2238,Z2238⟩,⟨(R (R Z3208 u110 110) u125 125),Z6816,(R (R Z3208 u110 110) u125 125),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨Z762,Z4350,(R (R Z7515 u82 82) u89 89),Z762⟩,⟨Z1749,Z5194,Z1749,Z1749⟩,⟨(R u48 Z2406 48),(R (R Z6225 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3519,(R Z6975 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z1102,Z4574,(R Z7646 u85 85),Z1102⟩,⟨Z1932,(R Z5389 u127 127),Z1932,Z1932⟩,⟨(R u49 Z2698 49),(R Z6484 u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3735,(R (R Z7193 u10 10) u74 74),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z329,(R Z4046 u127 127),(R (R Z7309 u82 82) u89 89),Z329⟩,⟨Z1396,Z4804,Z1396,Z1396⟩,⟨Z2135,Z5757,Z2135,Z2135⟩,⟨Z3041,(R (R (R Z6753 u10 10) u74 74) u89 89),Z3041,Z3041⟩⟩,⟨⟨(R Z591 u10 10),Z4222,(R Z7425 u85 85),(R Z591 u10 10)⟩,⟨(R u32 (R u29 Z1574 29) 32),Z5065,(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,⟨(R u112 Z2273 112),(R Z6046 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,Z6846,Z3331,Z3331⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4406,(R Z7541 u82 82),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5220,Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R Z6293 u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3566,(R (R (R Z7039 u10 10) u74 74) u82 82),Z3566,Z3566⟩⟩,⟨⟨Z1159,Z4626,(R (R Z7677 u85 85) u125 125),Z1159⟩,⟨(R Z1974 u110 110),Z5436,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2763,(R (R Z6532 u89 89) u125 125),Z2763,Z2763⟩,⟨Z3793,(R (R (R Z7215 u10 10) u74 74) u85 85),Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R (R Z7220 u10 10) u74 74),(R u65 Z30 65)⟩,⟨Z1191,(R Z4646 u127 127),(R Z7689 u89 89),Z1191⟩,⟨Z1990,(R Z5442 u127 127),Z1990,Z1990⟩,⟨Z2780,Z6541,Z2780,Z2780⟩⟩,⟨⟨Z340,Z4058,(R Z7318 u82 82),Z340⟩,⟨(R Z1408 u89 89),(R Z4900 u127 127),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2159 u10 10),(R Z5782 u127 127),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3051 u115 115) u127 127),(R (R Z6758 u10 10) u74 74),(R (R Z3051 u115 115) u127 127),(R (R Z3051 u115 115) u127 127)⟩⟩,⟨⟨(R Z613 u74 74),Z4236,(R Z7432 u85 85),(R Z613 u74 74)⟩,⟨(R u32 Z1579 32),Z5070,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2281 112),Z6065,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,Z6858,Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4424,(R Z7555 u82 82),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1832,Z5230,Z1832,Z1832⟩,⟨(R u48 Z2467 48),(R Z6308 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3615,(R (R Z7045 u10 10) u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z184,Z3862,(R (R (R Z7240 u10 10) u74 74) u89 89),Z184⟩,⟨(R u96 Z1229 96),Z4686,(R (R Z7717 u89 89) u125 125),(R u96 Z1229 96)⟩,⟨(R u119 Z2020 119),(R Z5487 u127 127),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2861 u55 55),(R Z6600 u125 125),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z378,Z4094,(R Z7337 u85 85),Z378⟩,⟨(R u96 Z1440 96),Z4924,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,(R Z5837 u127 127),Z2203,Z2203⟩,⟨Z3098,Z6780,Z3098,Z3098⟩⟩,⟨⟨(R Z665 u93 93),Z4280,(R Z7460 u125 125),(R Z665 u93 93)⟩,⟨(R u32 Z1642 32),Z5120,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2316,Z6133,Z2316,Z2316⟩,⟨Z3433,(R (R Z6904 u10 10) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z989,Z4464,(R Z7586 u89 89),Z989⟩,⟨Z1858,Z5287,Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z6368 u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3658,(R Z7090 u82 82),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z261,Z3883,(R (R Z7258 u10 10) u74 74),Z261⟩,⟨Z1314,Z4733,Z7769,Z1314⟩,⟨(R u112 Z2058 112),(R Z5597 u127 127),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z6684,Z2958,Z2958⟩⟩,⟨⟨Z518,Z4138,Z7364,Z518⟩,⟨(R u29 Z1478 29),(R Z4965 u127 127),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2227,(R Z5872 u127 127),Z2227,Z2227⟩,⟨Z3166,(R Z6804 u82 82),Z3166,Z3166⟩⟩,⟨⟨Z724,Z4322,(R (R Z7502 u82 82) u85 85),Z724⟩,⟨(R u96 Z1658 96),Z5172,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6192 u10 10) u74 74) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R Z6950 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z1035,(R Z4510 u127 127),(R Z7632 u125 125),Z1035⟩,⟨Z1911,Z5346,Z1911,Z1911⟩,⟨Z2672,Z6429,Z2672,Z2672⟩,⟨Z3701,(R (R Z7178 u10 10) u74 74),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4002,(R (R (R Z7291 u10 10) u74 74) u125 125),(R Z299 u66 66)⟩,⟨Z1372,Z4768,Z1372,Z1372⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5673,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2998 u114 114),(R Z6737 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z554,Z4194,(R Z7403 u82 82),Z554⟩,⟨(R u32 Z1534 32),(R Z5028 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6008,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3236 u55 55),(R Z6827 u85 85),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z767,(R Z4366 u127 127),(R Z7522 u82 82),Z767⟩,⟨Z1765,Z5203,Z1765,Z1765⟩,⟨(R u48 Z2411 48),Z6244,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3531,(R Z6987 u89 89),Z3531,Z3531⟩⟩,⟨⟨Z1119,Z4590,(R Z7653 u85 85),Z1119⟩,⟨Z1950,Z5413,Z1950,Z1950⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6494 u89 89),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3760,(R (R (R (R Z7203 u10 10) u74 74) u82 82) u85 85),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3831,(R (R (R Z7226 u10 10) u74 74) u125 125),(R u2 (R u1 Z36 1) 2)⟩,⟨(R Z1195 u85 85),Z4656,(R Z7695 u89 89),(R Z1195 u85 85)⟩,⟨Z2004,Z5450,Z2004,Z2004⟩,⟨(R Z2785 u114 114),Z6560,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z348 u67 67),Z4066,Z7323,(R Z348 u67 67)⟩,⟨(R Z1412 u89 89),Z4906,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2170,(R Z5788 u127 127),Z2170,Z2170⟩,⟨Z3075,Z6764,Z3075,Z3075⟩⟩,⟨⟨Z618,(R Z4250 u127 127),(R Z7437 u89 89),Z618⟩,⟨(R u96 Z1603 96),Z5079,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2292,Z6081,Z2292,Z2292⟩,⟨Z3388,Z6871,Z3388,Z3388⟩⟩,⟨⟨(R u2 Z897 2),Z4436,(R (R Z7566 u82 82) u125 125),(R u2 Z897 2)⟩,⟨Z1844,Z5239,Z1844,Z1844⟩,⟨(R u112 Z2473 112),Z6332,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3619,Z7053,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3868,(R (R (R Z7245 u10 10) u74 74) u89 89),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),(R Z4706 u127 127),(R (R Z7732 u89 89) u125 125),(R u96 Z1238 96)⟩,⟨Z2025,Z5501,Z2025,Z2025⟩,⟨Z2866,Z6609,Z2866,Z2866⟩⟩,⟨⟨Z386,Z4102,(R Z7343 u89 89),Z386⟩,⟨(R u96 Z1450 96),Z4933,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,(R Z5856 u127 127),Z2208,Z2208⟩,⟨Z3103,Z6785,Z3103,Z3103⟩⟩,⟨⟨(R Z669 u93 93),Z4290,(R Z7473 u125 125),(R Z669 u93 93)⟩,⟨(R u96 Z1646 96),Z5128,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,Z6149,Z2334,Z2334⟩,⟨Z3439,(R (R Z6908 u10 10) u74 74),Z3439,Z3439⟩⟩,⟨⟨Z996,Z4476,Z7591,Z996⟩,⟨Z1865,Z5303,Z1865,Z1865⟩,⟨(R u113 Z2520 113),(R Z6380 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3668,(R (R Z7117 u85 85) u125 125),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z275,Z3974,(R (R (R Z7264 u10 10) u74 74) u125 125),Z275⟩,⟨(R Z1330 u10 10),Z4737,Z7785,(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),(R Z5616 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6712 u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4156,(R Z7369 u125 125),(R (R Z533 u3 3) u9 9)⟩,⟨(R u29 Z1484 29),Z4984,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨Z2231,(R Z5951 u125 125),Z2231,Z2231⟩,⟨Z3181,Z6808,Z3181,Z3181⟩⟩,⟨⟨Z743,Z4334,(R (R Z7506 u82 82) u85 85),Z743⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2363 48),(R (R Z6201 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3503,(R Z6959 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R Z1039 u82 82),Z4558,(R (R Z7636 u85 85) u89 89),(R Z1039 u82 82)⟩,⟨Z1922,Z5375,Z1922,Z1922⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6452 u85 85) u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3708,(R (R Z7182 u10 10) u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z310,Z4018,(R Z7296 u89 89),Z310⟩,⟨Z1377,Z4774,Z1377,Z1377⟩,⟨Z2116,(R Z5692 u127 127),Z2116,Z2116⟩,⟨Z3009,Z6745,Z3009,Z3009⟩⟩,⟨⟨(R Z562 u67 67),Z4202,(R Z7412 u89 89),(R Z562 u67 67)⟩,⟨(R u96 Z1558 96),(R Z5056 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),Z6029,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6831 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z772,Z4384,(R Z7532 u82 82),Z772⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5212,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z6260,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3540,Z6996,Z3540,Z3540⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4600,(R Z7662 u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1956,Z5422,Z1956,Z1956⟩,⟨Z2749,(R Z6501 u89 89),Z2749,Z2749⟩,⟨Z3764,(R (R (R Z7207 u10 10) u74 74) u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3848,(R (R (R Z7230 u10 10) u74 74) u85 85),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u32 Z1209 32),Z4664,(R Z7699 u89 89),(R u32 Z1209 32)⟩,⟨Z2010,Z5473,Z2010,Z2010⟩,⟨(R u119 Z2829 119),Z6569,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z353,Z4074,Z7329,Z353⟩,⟨(R u32 Z1419 32),Z4913,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2185 u74 74) u110 110),Z5803,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3081,(R Z6768 u89 89),Z3081,Z3081⟩⟩,⟨⟨(R u29 Z634 29),Z4260,Z7445,(R u29 Z634 29)⟩,⟨(R u32 Z1628 32),Z5089,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2303,(R Z6100 u125 125),Z2303,Z2303⟩,⟨Z3395,(R Z6883 u125 125),Z3395,Z3395⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4446,(R Z7572 u85 85),(R (R Z958 u17 17) u51 51)⟩,⟨Z1848,Z5248,Z1848,Z1848⟩,⟨(R u112 Z2481 112),(R Z6351 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3644,Z7062,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3875,(R (R Z7249 u10 10) u74 74),(R Z193 u66 66)⟩,⟨(R u96 Z1245 96),Z4716,Z7739,(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),(R Z5508 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2872 119),(R Z6628 u125 125),(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z403,Z4114,(R Z7348 u89 89),Z403⟩,⟨(R u96 Z1457 96),Z4940,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2214,Z5864,Z2214,Z2214⟩,⟨(R u29 Z3114 29),(R Z6793 u82 82),(R u29 Z3114 29),(R u29 Z3114 29)⟩⟩,⟨⟨(R Z694 u10 10),Z4298,(R Z7487 u125 125),(R Z694 u10 10)⟩,⟨(R u96 Z1650 96),(R Z5137 u127 127),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2343 u110 110),(R Z6168 u125 125),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3455,Z6930,Z3455,Z3455⟩⟩,⟨⟨Z1008,Z4486,Z7603,Z1008⟩,⟨Z1871,Z5308,Z1871,Z1871⟩,⟨Z2646,(R Z6396 u82 82),Z2646,Z2646⟩,⟨Z3675,Z7135,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z287,Z3982,(R (R Z7275 u10 10) u74 74),Z287⟩,⟨(R (R Z1356 u74 74) u89 89),Z4751,(R Z7811 u125 125),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2074 112),Z5632,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,Z6721,Z2984,Z2984⟩⟩,⟨⟨Z539,Z4166,(R Z7376 u125 125),Z539⟩,⟨(R u32 (R u29 Z1520 29) 32),Z4995,(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,⟨Z2235,(R (R Z5963 u10 10) u74 74),Z2235,Z2235⟩,⟨(R (R Z3205 u110 110) u125 125),Z6812,(R (R Z3205 u110 110) u125 125),(R (R Z3205 u110 110) u125 125)⟩⟩,⟨⟨Z748,Z4344,(R (R Z7512 u82 82) u89 89),Z748⟩,⟨(R u2 Z1727 2),(R Z5189 u127 127),(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2403 48),(R (R Z6216 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3509,(R Z6972 u85 85),Z3509,Z3509⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4568,(R (R Z7641 u85 85) u89 89),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1929,(R Z5381 u127 127),Z1929,Z1929⟩,⟨(R u49 Z2686 49),(R Z6468 u85 85),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3721,(R (R (R Z7188 u10 10) u74 74) u82 82),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4030,(R Z7306 u125 125),(R (R Z323 u3 3) u5 5)⟩,⟨Z1385,Z4779,Z1385,Z1385⟩,⟨Z2131,(R Z5706 u127 127),Z2131,Z2131⟩,⟨Z3028,(R (R (R Z6750 u10 10) u74 74) u82 82),Z3028,Z3028⟩⟩,⟨⟨(R Z587 u10 10),Z4216,(R Z7422 u125 125),(R Z587 u10 10)⟩,⟨(R Z1570 u93 93),Z5060,(R Z1570 u93 93),(R Z1570 u93 93)⟩,⟨(R u48 Z2260 48),Z6040,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6838 u89 89) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z777,Z4398,(R (R Z7538 u82 82) u125 125),Z777⟩,⟨(R (R Z1814 u67 67) u115 115),Z5216,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2457 48),Z6276,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3559,Z7029,Z3559,Z3559⟩⟩,⟨⟨(R (R Z1146 u82 82) u85 85),Z4614,(R Z7671 u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1969,Z5433,Z1969,Z1969⟩,⟨(R Z2756 u50 50),(R Z6524 u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3771,(R (R (R Z7212 u10 10) u74 74) u82 82),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3858,(R (R (R Z7236 u10 10) u74 74) u85 85),Z158⟩,⟨(R u32 Z1216 32),Z4674,(R Z7705 u89 89),(R u32 Z1216 32)⟩,⟨Z2016,Z5479,Z2016,Z2016⟩,⟨(R (R u119 (R Z2838 u115 115) 119) u127 127),Z6581,(R (R u119 (R Z2838 u115 115) 119) u127 127),(R (R u119 (R Z2838 u115 115) 119) u127 127)⟩⟩,⟨⟨Z366,Z4086,(R Z7333 u85 85),Z366⟩,⟨(R u32 Z1426 32),(R Z4920 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2191,(R Z5816 u127 127),Z2191,Z2191⟩,⟨Z3088,Z6776,Z3088,Z3088⟩⟩,⟨⟨Z651,Z4268,Z7453,Z651⟩,⟨(R u32 Z1634 32),(R Z5101 u127 127),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2312,(R Z6124 u85 85),Z2312,Z2312⟩,⟨Z3427,Z6896,Z3427,Z3427⟩⟩,⟨⟨Z967,Z4454,(R Z7578 u89 89),Z967⟩,⟨Z1853,(R Z5257 u127 127),Z1853,Z1853⟩,⟨(R u112 Z2485 112),(R (R Z6359 u82 82) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3651,(R Z7070 u85 85),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3879,(R (R Z7254 u10 10) u74 74),(R u65 Z231 65)⟩,⟨Z1307,Z4724,(R Z7753 u125 125),Z1307⟩,⟨(R u48 Z2045 48),(R Z5583 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R Z6652 u125 125),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4124,Z7356,(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z4956,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2223,(R Z5868 u127 127),Z2223,Z2223⟩,⟨(R u29 Z3125 29),(R Z6797 u82 82),(R u29 Z3125 29),(R u29 Z3125 29)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4314,(R Z7491 u82 82),(R (R Z719 u74 74) u110 110)⟩,⟨(R u96 Z1654 96),Z5160,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6180 u10 10) u74 74) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3462,Z6944,Z3462,Z3462⟩⟩,⟨⟨Z1015,Z4496,Z7616,Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),Z5315,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6412,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3683,(R (R (R Z7174 u10 10) u74 74) u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3992,(R (R (R Z7282 u10 10) u74 74) u125 125),(R Z294 u66 66)⟩,⟨Z1360,Z4761,Z1360,Z1360⟩,⟨Z2084,Z5663,Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R (R Z6731 u10 10) u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z545,Z4178,Z7395,Z545⟩,⟨(R u32 Z1530 32),Z5014,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2239,Z5992,Z2239,Z2239⟩,⟨Z3223,(R Z6817 u125 125),Z3223,Z3223⟩⟩,⟨⟨Z763,Z4352,(R (R Z7516 u82 82) u89 89),Z763⟩,⟨(R Z1759 u114 114),Z5198,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2407 48),(R (R Z6227 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3521,(R Z6977 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z1105,Z4578,(R Z7647 u85 85),Z1105⟩,⟨Z1934,Z5397,Z1934,Z1934⟩,⟨(R u49 Z2699 49),(R Z6488 u85 85),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3739,(R (R Z7194 u10 10) u74 74),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z330,Z4050,(R Z7311 u82 82),Z330⟩,⟨Z1404,(R Z4812 u127 127),Z1404,Z1404⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R (R Z3046 u115 115) u127 127),(R (R Z6754 u10 10) u74 74),(R (R Z3046 u115 115) u127 127),(R (R Z3046 u115 115) u127 127)⟩⟩,⟨⟨Z599,Z4226,(R Z7426 u85 85),Z599⟩,⟨(R u32 (R u29 Z1575 29) 32),Z5066,(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,⟨(R u112 Z2274 112),(R Z6048 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,(R Z6847 u125 125),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4410,(R (R Z7545 u82 82) u125 125),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,Z5222,Z1820,Z1820⟩,⟨(R u48 Z2462 48),(R Z6296 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3572,(R (R Z7040 u10 10) u74 74),Z3572,Z3572⟩⟩,⟨⟨Z1160,Z4630,(R (R Z7681 u85 85) u125 125),Z1160⟩,⟨(R Z1975 u110 110),Z5437,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2768,Z6533,Z2768,Z2768⟩,⟨Z3794,(R (R (R Z7216 u10 10) u74 74) u89 89),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R (R Z7221 u10 10) u74 74),(R u65 Z31 65)⟩,⟨(R u119 Z1192 119),Z4650,(R Z7690 u89 89),(R u119 Z1192 119)⟩,⟨(R Z1998 u55 55),Z5444,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2781 u114 114),Z6543,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z341,Z4060,(R (R Z7319 u82 82) u125 125),Z341⟩,⟨(R Z1409 u89 89),(R Z4903 u127 127),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2162 u10 10),Z5784,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3052,(R (R Z6761 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z614 u74 74),Z4238,(R (R Z7433 u85 85) u125 125),(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),Z5071,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2285 112),Z6068,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3384,(R Z6862 u125 125),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4430,(R (R Z7556 u82 82) u125 125),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,Z5233,Z1834,Z1834⟩,⟨(R u48 Z2468 48),Z6313,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3616,(R (R Z7046 u10 10) u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z185,Z3863,(R (R (R Z7241 u10 10) u74 74) u89 89),Z185⟩,⟨(R u96 Z1232 96),(R Z4690 u127 127),(R Z7721 u89 89),(R u96 Z1232 96)⟩,⟨Z2021,Z5488,Z2021,Z2021⟩,⟨(R Z2862 u55 55),Z6601,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z379,Z4096,(R Z7340 u85 85),Z379⟩,⟨(R u96 Z1444 96),Z4928,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,Z5848,Z2204,Z2204⟩,⟨Z3099,(R Z6781 u85 85),Z3099,Z3099⟩⟩,⟨⟨Z666,Z4282,Z7466,Z666⟩,⟨(R u96 Z1643 96),Z5121,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2318,Z6137,Z2318,Z2318⟩,⟨Z3434,(R (R (R Z6905 u10 10) u74 74) u85 85),Z3434,Z3434⟩⟩,⟨⟨Z992,(R Z4466 u127 127),(R (R Z7587 u89 89) u125 125),Z992⟩,⟨Z1859,Z5292,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z6372 u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3660,(R Z7093 u82 82),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z262,Z3884,(R (R Z7259 u10 10) u74 74),Z262⟩,⟨Z1316,Z4734,(R Z7775 u125 125),Z1316⟩,⟨(R u112 Z2061 112),Z5610,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z6686 u125 125),Z2959,Z2959⟩⟩,⟨⟨Z519,Z4142,Z7365,Z519⟩,⟨(R u29 Z1480 29),Z4979,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨Z2228,Z5879,Z2228,Z2228⟩,⟨Z3167,(R (R Z6805 u82 82) u125 125),Z3167,Z3167⟩⟩,⟨⟨Z735,Z4324,(R (R Z7503 u82 82) u85 85),Z735⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5173,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2360 48),(R (R Z6193 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3496,(R Z6951 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R Z1036 u82 82),(R Z4512 u127 127),(R (R Z7633 u85 85) u89 89),(R Z1036 u82 82)⟩,⟨Z1918,(R Z5351 u127 127),Z1918,Z1918⟩,⟨Z2673,Z6432,Z2673,Z2673⟩,⟨Z3703,(R (R Z7179 u10 10) u74 74),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z300,Z4010,(R (R (R Z7292 u10 10) u74 74) u125 125),Z300⟩,⟨Z1374,Z4769,Z1374,Z1374⟩,⟨Z2110,Z5674,Z2110,Z2110⟩,⟨Z2999,Z6738,Z2999,Z2999⟩⟩,⟨⟨Z557,Z4196,(R Z7404 u82 82),Z557⟩,⟨(R u32 Z1535 32),Z5036,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z6012,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,(R (R Z6828 u85 85) u125 125),Z3264,Z3264⟩⟩,⟨⟨Z768,Z4370,(R Z7525 u82 82),Z768⟩,⟨Z1770,Z5206,Z1770,Z1770⟩,⟨(R u112 Z2428 112),(R Z6248 u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3533,(R Z6990 u89 89),Z3533,Z3533⟩⟩,⟨⟨Z1121,Z4594,(R Z7655 u85 85),Z1121⟩,⟨Z1951,(R Z5414 u127 127),Z1951,Z1951⟩,⟨Z2734,(R Z6495 u89 89),Z2734,Z2734⟩,⟨Z3761,(R (R (R (R Z7204 u10 10) u74 74) u82 82) u89 89),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3832,(R (R (R (R Z7227 u10 10) u74 74) u85 85) u89 89),(R u2 (R u1 Z38 1) 2)⟩,⟨Z1201,Z4658,(R (R Z7696 u89 89) u125 125),Z1201⟩,⟨(R u119 Z2006 119),(R Z5453 u127 127),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R Z2786 u114 114),Z6561,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z349 u67 67),Z4068,Z7324,(R Z349 u67 67)⟩,⟨Z1413,Z4907,Z1413,Z1413⟩,⟨Z2176,Z5796,Z2176,Z2176⟩,⟨Z3077,(R Z6765 u82 82),Z3077,Z3077⟩⟩,⟨⟨(R u29 Z621 29),Z4254,(R Z7439 u89 89),(R u29 Z621 29)⟩,⟨(R u96 Z1604 96),Z5081,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨Z3392,Z6872,Z3392,Z3392⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4438,(R (R Z7567 u85 85) u89 89),(R (R Z905 u17 17) u50 50)⟩,⟨Z1845,Z5240,Z1845,Z1845⟩,⟨(R u112 Z2474 112),Z6344,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3620,(R Z7056 u85 85),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3870,(R (R (R Z7246 u10 10) u74 74) u89 89),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),(R Z4708 u127 127),Z7733,(R u96 Z1241 96)⟩,⟨Z2030,(R Z5505 u127 127),Z2030,Z2030⟩,⟨(R u119 Z2867 119),Z6612,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z391,Z4104,(R Z7344 u89 89),Z391⟩,⟨(R u96 Z1451 96),Z4935,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,Z5858,Z2209,Z2209⟩,⟨Z3104,Z6787,Z3104,Z3104⟩⟩,⟨⟨(R Z670 u93 93),Z4292,Z7477,(R Z670 u93 93)⟩,⟨(R u96 Z1647 96),Z5129,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2336,Z6152,Z2336,Z2336⟩,⟨Z3451,(R (R Z6910 u10 10) u74 74),Z3451,Z3451⟩⟩,⟨⟨Z997,Z4478,Z7595,Z997⟩,⟨Z1866,Z5304,Z1866,Z1866⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6381 u82 82),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3670,(R Z7118 u89 89),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z276,Z3976,(R (R Z7269 u10 10) u74 74),Z276⟩,⟨(R Z1333 u10 10),Z4738,(R Z7795 u125 125),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z5618,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6714 u10 10) u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4158,Z7370,(R (R Z536 u3 3) u9 9)⟩,⟨(R u29 Z1485 29),Z4985,(R u29 Z1485 29),(R u29 Z1485 29)⟩,⟨Z2232,Z5956,Z2232,Z2232⟩,⟨Z3182,Z6809,Z3182,Z3182⟩⟩,⟨⟨Z745,Z4336,(R (R Z7507 u82 82) u85 85),Z745⟩,⟨Z1712,Z5184,Z1712,Z1712⟩,⟨(R u48 Z2364 48),(R (R Z6205 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3505,Z6961,Z3505,Z3505⟩⟩,⟨⟨Z1040,Z4562,(R (R Z7637 u85 85) u89 89),Z1040⟩,⟨Z1923,Z5376,Z1923,Z1923⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z6456 u85 85),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3710,(R (R Z7185 u10 10) u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z320,Z4022,Z7301,Z320⟩,⟨Z1378,Z4775,Z1378,Z1378⟩,⟨Z2125,(R Z5697 u127 127),Z2125,Z2125⟩,⟨Z3018,Z6746,Z3018,Z3018⟩⟩,⟨⟨(R Z564 u67 67),Z4204,Z7415,(R Z564 u67 67)⟩,⟨(R u96 Z1559 96),Z5057,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),(R (R Z6034 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6832 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z773,Z4386,(R Z7533 u82 82),Z773⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5213,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6261,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3542,Z6999,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4602,(R Z7665 u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1957,Z5427,Z1957,Z1957⟩,⟨Z2750,(R Z6504 u89 89),Z2750,Z2750⟩,⟨Z3765,(R (R (R Z7208 u10 10) u74 74) u82 82),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3852,(R (R (R Z7231 u10 10) u74 74) u85 85),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u32 Z1210 32),Z4666,(R Z7702 u89 89),(R u32 Z1210 32)⟩,⟨(R u119 Z2013 119),Z5476,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R u119 (R Z2834 u115 115) 119) u127 127),Z6572,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R (R u119 (R Z2834 u115 115) 119) u127 127)⟩⟩,⟨⟨Z356,Z4076,Z7330,Z356⟩,⟨(R u32 Z1420 32),Z4914,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2187 u74 74) u110 110),Z5805,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3082,Z6769,Z3082,Z3082⟩⟩,⟨⟨Z645,Z4262,Z7446,Z645⟩,⟨(R u32 Z1629 32),Z5095,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2306,Z6105,Z2306,Z2306⟩,⟨Z3397,(R (R Z6884 u10 10) u74 74),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4448,(R Z7575 u85 85),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1850,Z5249,Z1850,Z1850⟩,⟨(R u112 Z2482 112),(R Z6352 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3645,Z7065,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R (R Z7250 u10 10) u74 74),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),(R Z4718 u127 127),Z7741,(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z5554,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2876 119),Z6636,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z404,Z4116,(R Z7351 u89 89),Z404⟩,⟨(R u96 Z1458 96),(R Z4951 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2217,(R Z5865 u127 127),Z2217,Z2217⟩,⟨(R u29 Z3115 29),(R (R Z6794 u82 82) u85 85),(R u29 Z3115 29),(R u29 Z3115 29)⟩⟩,⟨⟨Z695,Z4302,(R Z7488 u125 125),Z695⟩,⟨(R u96 Z1651 96),Z5152,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6174 u10 10) u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3456,Z6933,Z3456,Z3456⟩⟩,⟨⟨Z1010,Z4490,(R Z7604 u125 125),Z1010⟩,⟨Z1873,(R Z5309 u127 127),Z1873,Z1873⟩,⟨Z2647,(R (R Z6397 u82 82) u125 125),Z2647,Z2647⟩,⟨Z3677,Z7156,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z288,Z3984,(R (R (R Z7277 u10 10) u74 74) u125 125),Z288⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4754,(R Z7817 u125 125),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2076 112),(R Z5637 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,Z6722,Z2985,Z2985⟩⟩,⟨⟨Z541,Z4170,Z7381,Z541⟩,⟨(R u32 (R u29 Z1521 29) 32),Z4996,(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,⟨Z2236,Z5968,Z2236,Z2236⟩,⟨(R Z3206 u125 125),Z6813,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z749,Z4346,(R (R Z7513 u82 82) u89 89),Z749⟩,⟨(R u2 Z1730 2),(R Z5191 u127 127),(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2404 48),(R (R Z6221 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3510,(R Z6973 u85 85),Z3510,Z3510⟩⟩,⟨⟨Z1095,Z4570,(R (R (R Z7642 u85 85) u89 89) u125 125),Z1095⟩,⟨Z1930,Z5383,Z1930,Z1930⟩,⟨(R u49 Z2687 49),(R Z6472 u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3722,(R (R (R Z7190 u10 10) u74 74) u85 85),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4034,(R Z7307 u82 82),(R (R Z326 u3 3) u5 5)⟩,⟨Z1394,Z4782,Z1394,Z1394⟩,⟨Z2133,(R Z5707 u127 127),Z2133,Z2133⟩,⟨Z3029,(R (R Z6751 u10 10) u74 74),Z3029,Z3029⟩⟩,⟨⟨(R Z588 u10 10),Z4218,(R (R Z7423 u85 85) u89 89),(R Z588 u10 10)⟩,⟨Z1572,Z5063,Z1572,Z1572⟩,⟨(R u48 Z2261 48),Z6044,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,Z6842,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4402,(R Z7539 u82 82),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5217,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2458 48),Z6284,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3560,(R Z7030 u125 125),Z3560,Z3560⟩⟩,⟨⟨(R Z1147 u82 82),(R Z4618 u127 127),(R (R Z7672 u85 85) u125 125),(R Z1147 u82 82)⟩,⟨(R Z1971 u110 110),Z5434,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2759 u50 50),(R Z6528 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3773,(R (R (R Z7213 u10 10) u74 74) u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3859,(R (R (R (R Z7237 u10 10) u74 74) u85 85) u125 125),Z159⟩,⟨(R u32 Z1218 32),Z4676,(R Z7710 u89 89),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),(R Z5480 u127 127),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R u119 (R Z2839 u115 115) 119) u127 127),Z6584,(R (R u119 (R Z2839 u115 115) 119) u127 127),(R (R u119 (R Z2839 u115 115) 119) u127 127)⟩⟩,⟨⟨Z374,Z4088,(R Z7334 u85 85),Z374⟩,⟨(R u32 Z1430 32),Z4921,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2192,Z5830,Z2192,Z2192⟩,⟨Z3092,Z6777,Z3092,Z3092⟩⟩,⟨⟨Z653,Z4274,Z7454,Z653⟩,⟨(R u32 Z1636 32),Z5110,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2313,Z6129,Z2313,Z2313⟩,⟨Z3428,(R (R Z6901 u10 10) u74 74),Z3428,Z3428⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4458,(R Z7579 u89 89),(R (R Z985 u67 67) u115 115)⟩,⟨Z1854,Z5271,Z1854,Z1854⟩,⟨(R u112 (R Z2487 u110 110) 112),(R (R Z6360 u82 82) u89 89),(R u112 (R Z2487 u110 110) 112),(R u112 (R Z2487 u110 110) 112)⟩,⟨Z3653,Z7080,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3880,(R (R Z7255 u10 10) u74 74),(R u65 Z233 65)⟩,⟨Z1309,(R Z4726 u127 127),Z7757,Z1309⟩,⟨(R u48 Z2047 48),Z5589,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2933 113),Z6656,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4126,Z7360,(R u65 Z450 65)⟩,⟨(R u29 Z1475 29),Z4957,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2224,Z5869,Z2224,Z2224⟩,⟨(R Z3126 u57 57),(R Z6798 u82 82),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4316,(R Z7499 u82 82),(R (R Z720 u74 74) u110 110)⟩,⟨(R u96 Z1655 96),Z5163,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2350 48),(R (R Z6183 u10 10) u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3463,(R Z6945 u125 125),Z3463,Z3463⟩⟩,⟨⟨Z1021,Z4498,(R Z7617 u125 125),Z1021⟩,⟨(R (R Z1897 u5 5) u33 33),Z5320,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6413,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3684,(R (R Z7175 u10 10) u74 74),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3994,(R (R Z7284 u10 10) u74 74),(R Z295 u66 66)⟩,⟨Z1362,Z4762,Z1362,Z1362⟩,⟨(R (R Z2105 u9 9) u33 33),Z5666,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2994 u114 114),Z6732,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z548,Z4182,(R Z7397 u125 125),Z548⟩,⟨(R u32 Z1531 32),(R Z5020 u127 127),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2240,Z5996,Z2240,Z2240⟩,⟨(R Z3233 u55 55),(R (R Z6818 u85 85) u89 89),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z764,Z4354,(R (R Z7519 u82 82) u89 89),Z764⟩,⟨(R (R Z1761 u66 66) u114 114),Z5200,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2408 48),(R (R (R Z6230 u10 10) u74 74) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3524,(R (R Z6981 u85 85) u125 125),Z3524,Z3524⟩⟩,⟨⟨Z1107,Z4582,(R Z7649 u85 85),Z1107⟩,⟨Z1943,(R Z5402 u127 127),Z1943,Z1943⟩,⟨(R u49 Z2700 49),(R (R Z6490 u85 85) u125 125),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3756,(R (R Z7196 u10 10) u74 74),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z334,Z4052,(R Z7312 u82 82),Z334⟩,⟨Z1405,Z4840,Z1405,Z1405⟩,⟨Z2138,Z5768,Z2138,Z2138⟩,⟨(R (R Z3047 u115 115) u127 127),(R (R Z6755 u10 10) u74 74),(R (R Z3047 u115 115) u127 127),(R (R Z3047 u115 115) u127 127)⟩⟩,⟨⟨Z600,Z4228,(R Z7427 u85 85),Z600⟩,⟨(R u32 (R u29 Z1576 29) 32),Z5067,(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,⟨(R u112 Z2275 112),(R Z6056 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,Z6850,Z3335,Z3335⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4414,(R Z7546 u82 82),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,Z5225,Z1821,Z1821⟩,⟨(R u48 Z2463 48),(R Z6302 u85 85),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3575,(R (R (R Z7041 u10 10) u74 74) u85 85),Z3575,Z3575⟩⟩,⟨⟨(R Z1172 u55 55),Z4634,(R Z7685 u85 85),(R Z1172 u55 55)⟩,⟨(R Z1976 u110 110),Z5438,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2774,Z6535,Z2774,Z2774⟩,⟨Z3810,(R (R Z7217 u10 10) u74 74),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34523 ok34523)
