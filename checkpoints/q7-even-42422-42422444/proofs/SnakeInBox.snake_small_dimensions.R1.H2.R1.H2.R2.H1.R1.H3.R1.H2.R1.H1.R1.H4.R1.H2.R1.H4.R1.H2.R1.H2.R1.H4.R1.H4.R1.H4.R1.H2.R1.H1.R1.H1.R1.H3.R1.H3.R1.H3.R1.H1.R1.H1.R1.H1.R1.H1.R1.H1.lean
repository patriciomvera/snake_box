import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35852 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1134996726765027356) (lf 1138821) (lf 1138821)) (node (lf 8120639543) (lf 9371927866530652176424) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 639588116256112652) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186097745982) (lf 9076870025646728658970) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 46731190542357) (lf 1144008874291871788) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341871) (lf 7896107285733515526202) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 7748326143371455447054) (lf 6376087631) (lf 6376087631)) (node (lf 3522857) (lf 115454224187430) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 109962102145096) (lf 1302559) (lf 1302559)) (node (lf 128107668906181) (lf 108861046964236) (lf 128107668906181) (lf 128107668906181)) (node (lf 139654084813006) (lf 9224480000436622770190) (lf 139654084813006) (lf 139654084813006)) (node (lf 3318163) (lf 1126010965704917034) (lf 3318163) (lf 3318163))) (node (node (lf 131404458745999) (lf 6641602569237720039448) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 13288128550) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 882790193923653658) (lf 2039929) (lf 2039929)) (node (lf 756694357259911184) (lf 9076897071433748742214) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 10403045515) (lf 963859941058854942) (lf 10403045515) (lf 10403045515)) (node (lf 16711622809) (lf 837764093791649836) (lf 16711622809) (lf 16711622809)) (node (lf 9150562459341049888920) (lf 693631311247785996) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105593) (lf 3355787300) (lf 2105593) (lf 2105593))) (node (node (lf 14429905049) (lf 1144009973803499566) (lf 14429905049) (lf 14429905049)) (node (lf 499745) (lf 1056810) (lf 499745) (lf 499745)) (node (lf 663585) (lf 891790796242862094) (lf 663585) (lf 663585)) (node (lf 3359035) (lf 1098986069003108390) (lf 3359035) (lf 3359035))) (node (node (lf 1319065) (lf 131952334995532) (lf 1319065) (lf 1319065)) (node (lf 44535388921925) (lf 115458251046926) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145137) (lf 945837291111481364) (lf 16175145137) (lf 16175145137)) (node (lf 3211631) (lf 909835981346619442) (lf 3211631) (lf 3211631))) (node (node (lf 11879702701) (lf 7896044216647034552344) (lf 11879702701) (lf 11879702701)) (node (lf 102762089264516544363790356) (lf 16509747242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641107641) (lf 1098962979258679322) (lf 136905641107641) (lf 136905641107641)) (node (lf 1116982327450206224) (lf 9076897093423981297774) (lf 1116982327450206224) (lf 1116982327450206224)))) (node (node (node (lf 774704907278172292) (lf 900812295390167080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 137451571470490) (lf 9371927868729675431980) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510733439131) (lf 1107962482066243596) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293461) (lf 137447141163044) (lf 3293461) (lf 3293461))) (node (node (lf 32437673631771) (lf 1135006073083625524) (lf 32437673631771) (lf 32437673631771)) (node (lf 1728707) (lf 84671052693530) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098120) (lf 909805195020877838) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293511) (lf 1108013059601661990) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128487) (lf 1135023665269669972) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967755) (lf 130851816718356) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675407239156768820) (lf 1044916484390076436) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3252619) (lf 1108013059601662002) (lf 3252619) (lf 3252619))) (node (node (lf 1482805) (lf 981870486714155036) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 135253084520516) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204713140411) (lf 945840589646479386) (lf 140204713140411) (lf 140204713140411)) (lf 927831143637172248))) (node (node (node (lf 1187857) (lf 819749701120606252) (lf 1187857) (lf 1187857)) (node (lf 16980091067) (lf 9371927873127721943092) (lf 16980091067) (lf 16980091067)) (node (lf 8389369947) (lf 9076707888363561631756) (lf 8389369947) (lf 8389369947)) (node (lf 3522845) (lf 1126010965704917028) (lf 3522845) (lf 3522845))) (node (node (lf 85835946946058649289785356) (lf 900822190994817082) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393167559) (lf 945863682545041476) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517037) (lf 8560199055398266290190) (lf 16980517037) (lf 16980517037)) (node (lf 3227987) (lf 891820483057057834) (lf 3227987) (lf 3227987))) (node (node (lf 33538124849165) (lf 1144052856904466556) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465225) (lf 137449289236506) (lf 5436465225) (lf 5436465225)) (node (lf 66528440148023) (lf 8781532965983954173972) (lf 66528440148023) (lf 66528440148023)) (node (lf 3391869) (lf 9224317900536851087428) (lf 3391869) (lf 3391869))) (node (node (lf 134152768102548) (lf 7379535391378320605224) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311441748167) (lf 134154512400466) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227422780) (lf 8781541976481743814682) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 810737553593761820)))) (node (node (node (node (lf 1597579) (lf 783715955963707422) (lf 1597579) (lf 1597579)) (node (lf 3825541145) (lf 7379508371979579588652) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 8781289767206029213708) (lf 5973286937) (lf 5973286937)) (node (lf 140204578824383) (lf 9224480007033692536858) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 99516339658901) (lf 837765199141748782) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819325087) (lf 9371900854828492554298) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 78067876003854) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 107756703334438) (lf 3309867) (lf 3309867))) (node (node (lf 10551960982613844549646) (lf 963880282359513160) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1044953874766045382) (lf 134149814779916) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139654017433774) (lf 693635709831168020) (lf 139654017433774) (lf 139654017433774)) (node (lf 3473761) (lf 1108013059601661994) (lf 3473761) (lf 3473761))) (node (node (lf 130854635823246) (lf 6715425574329711493144) (lf 130854635823246) (lf 130854635823246)) (node (lf 185823505596499) (lf 15972810790) (lf 185823505596499) (lf 185823505596499)) (node (lf 113643749955258445950943288) (lf 1071941381091786778) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 810737552788455440) (lf 9076743951245441122378) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 24740957921293) (lf 1134996726899245086) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638576050203) (lf 7896107278036934131756) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626206978123) (lf 76968364376076) (lf 67626206978123) (lf 67626206978123)) (node (lf 3318163) (lf 127550328487972) (lf 3318163) (lf 3318163))) (node (node (lf 14362787992) (lf 900818892459933748) (lf 14362787992) (lf 14362787992)) (node (lf 1564861) (lf 16509837430) (lf 1564861) (lf 1564861)) (node (lf 1777873) (lf 1098956382188912654) (lf 1777873) (lf 1777873)) (node (lf 3375425) (lf 1107994367903711270) (lf 3375425) (lf 3375425))) (node (node (lf 160531650773029) (lf 139648916504652) (lf 160531650773029) (lf 160531650773029)) (node (lf 12249052440094493458444) (lf 135249460641806) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846332147) (lf 1125981278890655764) (lf 16846332147) (lf 16846332147)) (node (lf 3408241) (lf 1107994367903711282) (lf 3408241) (lf 3408241))) (node (node (lf 11879686313) (lf 8043681219631762702360) (lf 11879686313) (lf 11879686313)) (node (lf 134704738771155) (lf 13556596786) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445854497302006923448) (lf 882790193923702810) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 756694357796782104))) (node (node (node (lf 43432789811215) (lf 927833893154439208) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124077) (lf 7379535397975390371892) (lf 4094124077) (lf 4094124077)) (node (lf 138003407855819) (lf 891789696731332620) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473689) (lf 1098986069003108388) (lf 3473689) (lf 3473689))) (node (node (lf 1270064576834273307) (lf 900827140072210486) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 178126521434181) (lf 1125984577425514522) (lf 178126521434181) (lf 178126521434181)) (node (lf 132506789159081) (lf 1098956382189010958) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162443) (lf 1126030756914511910) (lf 3162443) (lf 3162443))) (node (node (lf 15570698409) (lf 1117010366271782998) (lf 15570698409) (lf 15570698409)) (node (lf 131405666967695) (lf 10335059994) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104664576213) (lf 1125981278890704916) (lf 139104664576213) (lf 139104664576213)) (node (lf 3424633) (lf 1108019656671526962) (lf 3424633) (lf 3424633))) (node (node (lf 64325524299827) (lf 9371900838335818137628) (lf 64325524299827) (lf 64325524299827)) (node (lf 8117540287063797563540) (lf 127556637229126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204578857179) (lf 1107970178647736346) (lf 140204578857179) (lf 140204578857179)) (lf 981874339165716504))) (node (node (node (lf 10035389090458612408332) (lf 900827139401121836) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12684992669) (lf 7822257256844736544822) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 666610812995141646) (lf 6241820701) (lf 6241820701)) (node (lf 3473695) (lf 1108000964973576228) (lf 3473695) (lf 3473695))) (node (node (lf 86322065875085) (lf 927843788759089210) (lf 86322065875085) (lf 86322065875085)) (node (lf 117661570228418) (lf 1098993765584617505) (lf 117661570228418) (lf 117661570228418)) (node (lf 2064556) (lf 9224281842053018107918) (lf 2064556) (lf 2064556)) (node (lf 3391829) (lf 1098986069003108394) (lf 3391829) (lf 3391829))) (node (node (lf 103365905588364) (lf 6198817656675055681552) (lf 103365905588364) (lf 103365905588364)) (node (lf 7583965261) (lf 13153894436) (lf 7583965261) (lf 7583965261)) (node (lf 1684412239320891446) (lf 7748542319452104507412) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 3506557) (lf 7748542346939895201862) (lf 3506557) (lf 3506557))) (node (node (lf 34638307680295) (lf 8043681228427855724584) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 134155988795496) (lf 14564384967) (lf 14564384967)) (node (lf 139105067245757) (lf 8781559990880253329434) (lf 139105067245757) (lf 139105067245757)) (lf 878304192388087836)))) (node (node (node (node (lf 13221666949) (lf 878304192522305566) (lf 13221666949) (lf 13221666949)) (node (lf 12416639145) (lf 9297969755648862617644) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 666609713080860684) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118554302) (lf 108856349081636) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 117110136348821) (lf 927837191689322542) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325175) (lf 7896161336625625464904) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 909805195020763150) (lf 8523603999) (lf 8523603999)) (node (lf 3522863) (lf 127550328553510) (lf 3522863) (lf 3522863))) (node (node (lf 12819095695) (lf 1135017068199903304) (lf 12819095695) (lf 12819095695)) (node (lf 58829979623499) (lf 84671925010446) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577380161132323012656) (lf 9076491719979493965844) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3162467) (lf 1108019656671526954) (lf 3162467) (lf 3162467))) (node (node (lf 3288719377) (lf 7822230218754297856024) (lf 3288719377) (lf 3288719377)) (node (lf 1089990970819895490) (lf 409642) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 136905775554793) (lf 84665214222362) (lf 136905775554793) (lf 136905775554793)) (node (lf 900809545336029200) (lf 9076870052035007725642) (lf 900809545336029200) (lf 900809545336029200)))) (node (node (node (lf 95117487743115) (lf 878296496611885096) (lf 95117487743115) (lf 95117487743115)) (node (lf 67623924949019) (lf 963864884029259820) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694859) (lf 1098955282677268492) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 137447141097508) (lf 3514795) (lf 3514795))) (node (node (lf 10330573028833030774804) (lf 927840490224205876) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1548473) (lf 78073982910478) (lf 1548473) (lf 1548473)) (node (lf 1990819) (lf 882783596853936142) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 1107996566926999590) (lf 3506497) (lf 3506497))) (node (node (lf 3154452519) (lf 1117005968225271886) (lf 3154452519) (lf 3154452519)) (node (lf 43435743043599) (lf 9932423188) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 945837291111497748) (lf 16846315731) (lf 16846315731)) (node (lf 3506545) (lf 1098989367538040882) (lf 3506545) (lf 3506545))) (node (node (lf 16174686377) (lf 6715389547731715719196) (lf 16174686377) (lf 16174686377)) (node (lf 121510330785941) (lf 16375513138) (lf 121510330785941) (lf 121510330785941)) (node (lf 69827377979451) (lf 1044919782924959770) (lf 69827377979451) (lf 69827377979451)) (lf 783715955561054232))) (node (node (node (lf 96217938927759) (lf 981877088682983464) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094074909) (lf 7896107282434980642868) (lf 4094074909) (lf 4094074909)) (node (lf 1126020867820241098) (lf 1098955282677383180) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3277083) (lf 1044943972181000228) (lf 3277083) (lf 3277083))) (node (node (lf 120409073885339) (lf 954863187500105782) (lf 120409073885339) (lf 120409073885339)) (node (lf 954873085387358340) (lf 115454224138273) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957033337000) (lf 8781532962685419290638) (lf 131957033337000) (lf 131957033337000)) (node (lf 3342667) (lf 108856349179946) (lf 3342667) (lf 3342667))) (node (node (lf 58827026571307) (lf 1117012565295038554) (lf 58827026571307) (lf 58827026571307)) (node (lf 131405532684431) (lf 107762474844186) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664330421) (lf 945837291111596052) (lf 139104664330421) (lf 139104664330421)) (node (lf 3539321) (lf 8781541999571487998020) (lf 3539321) (lf 3539321))) (node (node (lf 64325255864357) (lf 7379508369780556333096) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834291348) (lf 137452242026566) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144052860663316666) (lf 7748515301152875118618) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 1144003925751349272))) (node (node (node (lf 114910844559501) (lf 954857689941966892) (lf 114910844559501) (lf 114910844559501)) (node (lf 4228341815) (lf 7896107283534492270646) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 8781316789903305113614) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 1108016358136594468) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 963872585778118714) (lf 103914386137229) (lf 103914386137229)) (node (lf 12101460473106039095364) (lf 78074720927756) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 62129856700463) (lf 8781695092272004923406) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424599) (lf 1071965570347876394) (lf 3424599) (lf 3424599))) (node (node (lf 34637770743847) (lf 7600761203478323494936) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965201) (lf 15570108452) (lf 7583965201) (lf 7583965201)) (node (lf 140204444672183) (lf 9224317874148572020756) (lf 140204444672183) (lf 140204444672183)) (node (lf 3408255) (lf 9224281872839343685702) (lf 3408255) (lf 3408255))) (node (node (lf 11437512784544570728486) (lf 963862685006004264) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16577650899) (lf 135255903092846) (lf 16577650899) (lf 16577650899)) (node (lf 16980549821) (lf 8560235090792355086362) (lf 16980549821) (lf 16980549821)) (lf 107212853313564)))) (node (node (node (node (lf 581671) (lf 107212987531294) (lf 581671) (lf 581671)) (node (lf 12416622745) (lf 7822239236948668891180) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 7231790286609372577804) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 130849265991716) (lf 1056889) (lf 1056889))) (node (node (lf 954862087250813060) (lf 981880387217866798) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9371806279240076607646) (lf 294945) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056863) (lf 1107963581577854990) (lf 1056863) (lf 1056863)) (node (lf 3326259) (lf 137447141163046) (lf 3326259) (lf 3326259))) (node (node (lf 270361) (lf 116559171977292) (lf 270361) (lf 270361)) (node (lf 119860593516738) (lf 9529868302) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175194321) (lf 81367216193556) (lf 16175194321) (lf 16175194321)) (node (lf 3309923) (lf 945863679390810162) (lf 3309923) (lf 3309923))) (node (node (lf 7583703085) (lf 7822239225953552613400) (lf 7583703085) (lf 7583703085)) (node (lf 64327135158341) (lf 14093533226) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775456441) (lf 909811792090546202) (lf 136905775456441) (lf 136905775456441)) (node (lf 954870333050617872) (lf 9003056058540317540434) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 95118293049477) (lf 878300894658461736) (lf 95118293049477) (lf 95118293049477)) (node (lf 138001394393243) (lf 8043735273822407524396) (lf 138001394393243) (lf 138001394393243)) (node (lf 104576584825608357357961242) (lf 945832893064986636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440913) (lf 115454224252964) (lf 3440913) (lf 3440913))) (node (node (lf 14563877013) (lf 981883685752750132) (lf 14563877013) (lf 14563877013)) (node (lf 9445588753034933305504) (lf 882786895388745748) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 1098956382188945422) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 1108000964973576230) (lf 3227973) (lf 3227973))) (node (node (lf 1384489) (lf 963886881576763476) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 108861583835156) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867061) (lf 81367216242708) (lf 68727597867061) (lf 68727597867061)) (node (lf 3309941) (lf 1098993765584617522) (lf 3309941) (lf 3309941))) (node (node (lf 1378133375436881971) (lf 7895981168451274506268) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704738771141) (lf 111063828348996) (lf 134704738771141) (lf 134704738771141)) (node (lf 13946297033705294348346) (lf 1125984577425588250) (lf 13946297033705294348346) (lf 13946297033705294348346)) (lf 837759151089598488))) (node (node (node (lf 783713206245908618) (lf 1144006675268616232) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107741) (lf 9371900851529957670964) (lf 8389107741) (lf 8389107741)) (node (lf 1126020317460381850) (lf 8560181039900245147660) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391773) (lf 945866977925742628) (lf 3391773) (lf 3391773))) (node (node (lf 981886983818403978) (lf 1080963977066709046) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 5302198343) (lf 130850541649970) (lf 5302198343) (lf 5302198343)) (node (lf 7449960491) (lf 8781541969884674048014) (lf 7449960491) (lf 7449960491)) (node (lf 3457357) (lf 130849266090026) (lf 3457357) (lf 3457357))) (node (node (lf 1417261) (lf 1135039058432458864) (lf 1417261) (lf 1417261)) (node (lf 1071971074416623758) (lf 127553684439066) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1135041812513849524) (lf 1125981278890770452) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3277179) (lf 9002920942854914785348) (lf 3277179) (lf 3277179))) (node (node (lf 93091568025198314593337364) (lf 9371756729744811786280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65427317907527) (lf 134153975529546) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732084797) (lf 9224254827052323602458) (lf 68727732084797) (lf 68727732084797)) (lf 774708756574732316))) (node (node (node (lf 936845490254913678) (lf 981891932693938220) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4228309039) (lf 9371900852629469298742) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 693632410759413774) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 3355787302) (lf 3326245) (lf 3326245))) (node (node (lf 8117288054694580748428) (lf 1116994973108994106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595147973) (lf 9395552268) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203907735759) (lf 9003083042754686468110) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359067) (lf 945866977925742634) (lf 3359067) (lf 3359067))) (node (node (lf 61026049777679) (lf 6715371531134182948888) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948553) (lf 16778215460) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371822294) (lf 9224470996535902896148) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 3539327) (lf 9076843028238220197958) (lf 3539327) (lf 3539327))) (node (node (lf 1515577) (lf 8043735271623384268840) (lf 1515577) (lf 1515577)) (node (lf 5973401685) (lf 5682236762817187397644) (lf 5973401685) (lf 5973401685)) (node (lf 69827243729007) (lf 9224317877447106904090) (lf 69827243729007) (lf 69827243729007)) (lf 963859940924637212))))) (node (node (node (node (node (lf 1335429) (lf 1144003926019784732) (lf 1335429) (lf 1335429)) (node (lf 3825639465) (lf 9372062974519473537064) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 7305550241306580729868) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 9224443978236673507354) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 46732801155093) (lf 810743601377476654) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341855) (lf 9371846811632964010042) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 8781343811501069385742) (lf 8523604059) (lf 8523604059)) (node (lf 3195179) (lf 130849266024486) (lf 3195179) (lf 3195179))) (node (node (lf 10551960966121102983182) (lf 109964249628744) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8560262142083443769540) (lf 111060070252556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139654084812974) (lf 693635708891643924) (lf 139654084812974) (lf 139654084812974)) (node (lf 3375457) (lf 1098993765584617514) (lf 3375457) (lf 3375457))) (node (node (lf 104465417232526) (lf 6715389545532692463640) (lf 104465417232526) (lf 104465417232526)) (node (lf 50033618231379) (lf 13556596774) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393833) (lf 891797393312612378) (lf 66528440393833) (lf 66528440393833)) (node (lf 878294295977984016) (lf 9224480031222948347974) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 13624270987) (lf 981874339568369694) (lf 13624270987) (lf 13624270987)) (node (lf 9150418326558640242840) (lf 7896044227642150830124) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1794139) (lf 693631311784656908) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 108856349114404) (lf 2105585) (lf 2105585))) (node (node (lf 14429905055) (lf 819754099167117364) (lf 14429905055) (lf 14429905055)) (node (lf 1056825) (lf 13288874054) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 909805195020779534) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391803) (lf 1107993268392067110) (lf 3391803) (lf 3391803))) (node (node (lf 1319057) (lf 136350381572172) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 127552879132686) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174948529) (lf 1071938082556903444) (lf 16174948529) (lf 16174948529)) (node (lf 3244399) (lf 1044943972181000242) (lf 3244399) (lf 3244399))) (node (node (lf 11879702697) (lf 9371783742546483036184) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 16778215466) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9445854497302812360920) (lf 1107970178647638042) (lf 9445854497302812360920) (lf 9445854497302812360920)) (node (lf 1144003925214478352) (lf 9224471046013926146158) (lf 1144003925214478352) (lf 1144003925214478352)))) (node (node (node (lf 774704907479523460) (lf 900827139132686376) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 137451705688218) (lf 6863008549512073887796) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003542139083) (lf 76969169731596) (lf 138003542139083) (lf 138003542139083)) (node (lf 3375385) (lf 909834881834975268) (lf 3375385) (lf 3375385))) (node (node (lf 50029859676187) (lf 1144013272338382900) (lf 50029859676187) (lf 50029859676187)) (node (lf 1613893) (lf 84671052791834) (lf 1613893) (lf 1613893)) (node (lf 1621361843598065704) (lf 945833992576712718) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3424585) (lf 1126027458379579430) (lf 3424585) (lf 3424585))) (node (node (lf 10920940896786848227366) (lf 1135023667417153620) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 114912858300559) (lf 134150351650836) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675405039931916340) (lf 1071938082556952596) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3277175) (lf 1126027458379579442) (lf 3277175) (lf 3277175))) (node (node (lf 31339638579237) (lf 1134992876326453276) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 137452107808836) (lf 134705007206549) (lf 134705007206549)) (node (lf 139105067229403) (lf 1044919782925025306) (lf 139105067229403) (lf 139105067229403)) (lf 954852741401444376))) (node (node (node (lf 10035389081661512728588) (lf 837764099630121004) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685058221) (lf 9372062981116543303732) (lf 12685058221) (lf 12685058221)) (node (lf 6241869853) (lf 9224281840953506480140) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 1044950569250865188) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280084) (lf 900827140340645946) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 963883583378350274) (lf 1098986069003108385) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2064624) (lf 8781559984283183562766) (lf 2064624) (lf 2064624)) (node (lf 3277139) (lf 909834881834975274) (lf 3277139) (lf 3277139))) (node (node (lf 11068316686594672508940) (lf 5756068777307456864272) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 7583965263) (lf 311332) (lf 7583965263) (lf 7583965263)) (node (lf 69826975031351) (lf 9224254823753788719124) (lf 69826975031351) (lf 69826975031351)) (node (lf 3416479) (lf 9003083072441500418116) (lf 3416479) (lf 3416479))) (node (node (lf 134153036538004) (lf 8043618178033072422952) (lf 134153036538004) (lf 134153036538004)) (node (lf 135804250415315) (lf 135254024044626) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025498824769596) (lf 9002902905366661087258) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 878300893853155356)))) (node (node (node (node (lf 106663500660868) (lf 810737553727979550) (lf 106663500660868) (lf 106663500660868)) (node (lf 8120639529) (lf 810742496027377708) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 9002650696090946486284) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 2818883620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 117108525703317) (lf 900815593925050414) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325179) (lf 8043744288718243676218) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 78068144439310) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 108856349179942) (lf 3326251) (lf 3326251))) (node (node (lf 10671579279) (lf 981894680869027912) (lf 10671579279) (lf 10671579279)) (node (lf 1044953874766045380) (lf 135249326424076) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1974385) (lf 7231817312605183361044) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 1099009158747635754) (lf 3490145) (lf 3490145))) (node (node (lf 1450033) (lf 6862999526919656341528) (lf 1450033) (lf 1450033)) (node (lf 120410953392339) (lf 16375513126) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950812216) (lf 1098962979258662938) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 819744752043212816) (lf 9224317903835385970762) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 42333143965709) (lf 1135014319085289502) (lf 42333143965709) (lf 42333143965709)) (node (lf 67624193450027) (lf 8043681230626878980140) (lf 67624193450027) (lf 67624193450027)) (node (lf 51133398212635) (lf 76969169682444) (lf 51133398212635) (lf 51133398212635)) (node (lf 3350935) (lf 130849266024484) (lf 3350935) (lf 3350935))) (node (node (lf 14362787998) (lf 900827139937992756) (lf 14362787998) (lf 14362787998)) (node (lf 1564857) (lf 882782501436162060) (lf 1564857) (lf 1564857)) (node (lf 1153042465383121056) (lf 1107963581577871374) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3408193) (lf 945866977925742630) (lf 3408193) (lf 3408193))) (node (node (lf 160532187643941) (lf 963883580894396494) (lf 160532187643941) (lf 160532187643941)) (node (lf 12249052440094493409292) (lf 137448483930126) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16443662547) (lf 81367216209940) (lf 16443662547) (lf 16443662547)) (node (lf 3441009) (lf 1126008766681628722) (lf 3441009) (lf 3441009))) (node (node (lf 11879686289) (lf 9371846792941266337816) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 14093533234) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854496202495295672) (lf 891797393312661530) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 878294296514854936))) (node (node (node (lf 43433863553039) (lf 954855490918711336) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 7896044232040197341236) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 909804095509250060) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 1107993268392067108) (lf 3490073) (lf 3490073))) (node (node (lf 1270064576834289691) (lf 100066497495094) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 178126521466949) (lf 1125984577896005658) (lf 178126521466949) (lf 178126521466949)) (node (lf 136904835670185) (lf 1107963581577969678) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244363) (lf 1108019656671526950) (lf 3244363) (lf 3244363))) (node (node (lf 15570763945) (lf 1135024764781297750) (lf 15570763945) (lf 15570763945)) (node (lf 131405532717255) (lf 10335076378) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028053) (lf 882786895388885012) (lf 139104933028053) (lf 139104933028053)) (node (lf 3449251) (lf 1126034055449444402) (lf 3449251) (lf 3449251))) (node (node (lf 29140480991253) (lf 7895981175048344272936) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002018649834406036) (lf 130855172161606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204578660539) (lf 1125984577425653786) (lf 140204578660539) (lf 140204578660539)) (lf 1080953530968047640))) (node (node (node (lf 97316511015053) (lf 94568939356204) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 7896044233139708969014) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 666610813532012558) (lf 8389369933) (lf 8389369933)) (node (lf 3490079) (lf 1126015363751493668) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186389) (lf 927848738104918074) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 1108013059601661985) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8781596013080202592270) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 1126007667169984554) (lf 3424597) (lf 3424597))) (node (node (lf 1433647) (lf 7895963147455695224848) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 13288128548) (lf 5436448785) (lf 5436448785)) (node (lf 136905775538391) (lf 9002920916466635718676) (lf 136905775538391) (lf 136905775538391)) (node (lf 3539325) (lf 8560199086184591867974) (lf 3539325) (lf 3539325))) (node (node (lf 65425170161715) (lf 9371846801737359360040) (lf 65425170161715) (lf 65425170161715)) (node (lf 16577667287) (lf 135255500439656) (lf 16577667287) (lf 16577667287)) (node (lf 16980599005) (lf 9002920919765170602010) (lf 16980599005) (lf 16980599005)) (lf 900809546141335580)))) (node (node (node (node (lf 107762072780933) (lf 900809546275553310) (lf 107762072780933) (lf 107762072780933)) (node (lf 12416639129) (lf 9371756731943835041836) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 666609713215078412) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708850118846) (lf 111055640772644) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 810733705035423876) (lf 954858789453594670) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12819226783) (lf 981901273039798348) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 1044913185855143950) (lf 778333) (lf 778333)) (node (lf 3162419) (lf 130849266090022) (lf 3162419) (lf 3162419))) (node (node (lf 855771900802187406) (lf 1135017070347386952) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1486246156383649867) (lf 9529753614) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 111225898279995991730552880) (lf 9224065672569438814228) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3195235) (lf 1126034055449444394) (lf 3195235) (lf 3195235))) (node (node (lf 7583703087) (lf 7896017195049270280216) (lf 7583703087) (lf 7583703087)) (node (lf 1089990970954113218) (lf 13153894442) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 84665751093274) (lf 136905775554777) (lf 136905775554777)) (node (lf 89619861962768) (lf 9224444004624952574026) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 86321394720901) (lf 783718705078321192) (lf 86321394720901) (lf 86321394720901)) (node (lf 67623924883483) (lf 981879282807177260) (lf 67623924883483) (lf 67623924883483)) (node (lf 50033349713947) (lf 1125976880844144652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 107756703334436) (lf 3547567) (lf 3547567))) (node (node (lf 1261056277933719577) (lf 954862087988478004) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1548465) (lf 78073983025166) (lf 1548465) (lf 1548465)) (node (lf 1597603) (lf 909805195020812302) (lf 1597603) (lf 1597603)) (node (lf 3522881) (lf 1126010965704917030) (lf 3522881) (lf 3522881))) (node (node (lf 3691323431) (lf 1135020366734786638) (lf 3691323431) (lf 3691323431)) (node (lf 52232104534031) (lf 9932455956) (lf 52232104534031) (lf 52232104534031)) (node (lf 1126035163149394130) (lf 1071938082556919828) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3539313) (lf 1107996566926999602) (lf 3539313) (lf 3539313))) (node (node (lf 16174686353) (lf 7379472334386467536924) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 16509747250) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732002875) (lf 1071941381091835930) (lf 68727732002875) (lf 68727732002875)) (lf 878297595049787416))) (node (node (node (lf 113810124972175) (lf 1080956280485314600) (lf 113810124972175) (lf 113810124972175)) (node (lf 8389107765) (lf 9371846808334429126708) (lf 8389107765) (lf 8389107765)) (node (lf 990912328639266970) (lf 1125976880844259340) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 1098987168514752548) (lf 3293467) (lf 3293467))) (node (node (lf 120409073901723) (lf 963870386754863158) (lf 120409073901723) (lf 120409073901723)) (node (lf 116561454579844) (lf 130849265975329) (lf 116561454579844) (lf 116561454579844)) (node (lf 136355079848104) (lf 9002893891570336563214) (lf 136355079848104) (lf 136355079848104)) (node (lf 3375437) (lf 111055640870954) (lf 3375437) (lf 3375437))) (node (node (lf 1342130966160048171) (lf 1135026963804553306) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1071971074416656582) (lf 108861986488346) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135043461982863572) (lf 1044916484390141972) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3187075) (lf 9076689904751377694788) (lf 3187075) (lf 3187075))) (node (node (lf 64325524299813) (lf 810740297004122152) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 115462277578826) (lf 1761367) (lf 1761367)) (node (lf 1135045111048782010) (lf 8560172040397571784730) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 734173611149213724))) (node (node (node (lf 792721505079378060) (lf 954870334929666092) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 4228341807) (lf 8043681236124437119030) (lf 4228341807) (lf 4228341807)) (node (lf 16980353243) (lf 9002677718788222386190) (lf 16980353243) (lf 16980353243)) (node (lf 3227941) (lf 1126030756914511908) (lf 3227941) (lf 3227941))) (node (node (lf 121506572181645) (lf 981886984287633466) (lf 121506572181645) (lf 121506572181645)) (node (lf 12101532535098593321030) (lf 81373255860236) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61030076637231) (lf 9003056021156922195982) (lf 61030076637231) (lf 61030076637231)) (node (lf 3473751) (lf 1098987168514752554) (lf 3473751) (lf 3473751))) (node (node (lf 25841409253391) (lf 8855139800492854706200) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448521) (lf 15972810788) (lf 14027448521) (lf 14027448521)) (node (lf 136905775308983) (lf 9003056024455457079316) (lf 136905775308983) (lf 136905775308983)) (node (lf 3441023) (lf 9076743949046417866822) (lf 3441023) (lf 3441023))) (node (node (lf 16577405111) (lf 981877083783921704) (lf 16577405111) (lf 16577405111)) (node (lf 16577650887) (lf 137454926381166) (lf 16577650887) (lf 16577650887)) (node (lf 139104664395965) (lf 8781596019677272358938) (lf 139104664395965) (lf 139104664395965)) (lf 927831143905607708)))) (node (node (node (node (lf 9597722763) (lf 927831144039825438) (lf 9597722763) (lf 9597722763)) (node (lf 16711622837) (lf 8043600165833586163756) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 8781316788803793485836) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 134148203528228) (lf 1056881) (lf 1056881))) (node (node (lf 954862087519248516) (lf 1080959579020197934) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516157) (lf 311329) (lf 516157) (lf 516157)) (node (lf 778273) (lf 78068144455694) (lf 778273) (lf 778273)) (node (lf 3375413) (lf 945863679390810150) (lf 3375413) (lf 3375413))) (node (node (lf 270353) (lf 116561319460940) (lf 270353) (lf 270353)) (node (lf 113263322349706) (lf 107761669537806) (lf 113263322349706) (lf 113263322349706)) (node (lf 16175194289) (lf 882786895388770324) (lf 16175194289) (lf 16175194289)) (node (lf 3342691) (lf 1071964470836232242) (lf 3342691) (lf 3342691))) (node (node (lf 3288670225) (lf 7896026202248525037592) (lf 3288670225) (lf 3288670225)) (node (lf 46734814781461) (lf 15570108458) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 945840589646381082) (lf 136905775325369) (lf 136905775325369)) (node (lf 963859940119330832) (lf 9224416987425234813010) (lf 963859940119330832) (lf 963859940119330832)))) (node (node (node (lf 702640716170477700) (lf 819747502097350696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 138001528610971) (lf 9371900847131911159852) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 1044912086343532556) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 127550328553508) (lf 3457297) (lf 3457297))) (node (node (lf 14564139161) (lf 981891933230809140) (lf 14564139161) (lf 14564139161)) (node (lf 1614019) (lf 945837291111456788) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 1107963581577904142) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 1126015363751493670) (lf 3260741) (lf 3260741))) (node (node (lf 26940786663461) (lf 981901277938794580) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465358) (lf 111060607123476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 882786895388819476) (lf 66528305913909) (lf 66528305913909)) (node (lf 3342709) (lf 1108000964973576242) (lf 3342709) (lf 3342709))) (node (node (lf 168228903354419) (lf 9371720694350722990108) (lf 168228903354419) (lf 168228903354419)) (node (lf 119311307415701) (lf 127556503011396) (lf 119311307415701) (lf 119311307415701)) (node (lf 13946306040904549089338) (lf 882790193923768346) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 878304192119652376))) (node (node (node (lf 927828394321764490) (lf 783720904101576748) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12685107381) (lf 8043744285419708792884) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 8781541968785162420236) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 1071967769371164708) (lf 3440925) (lf 3440925))) (node (node (lf 981886983952621706) (lf 1116992774085738550) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5839069255) (lf 135247849472033) (lf 5839069255) (lf 5839069255)) (node (lf 8255266891) (lf 9076689875064563744782) (lf 8255266891) (lf 8255266891)) (node (lf 3359055) (lf 134148203626538) (lf 3359055) (lf 3359055))) (node (node (lf 26941055131685) (lf 1144046257687216240) (lf 26941055131685) (lf 26941055131685)) (node (lf 1071970524325265550) (lf 130852219371546) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023543) (lf 7453367392674450538516) (lf 2023543) (lf 2023543)) (node (lf 3309947) (lf 9076707919149887209540) (lf 3309947) (lf 3309947))) (node (node (lf 134702859460757) (lf 6863008542915004121128) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104422856315822162) (lf 135253487173706) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 14020102025499227619420) (lf 7453376403172240179226) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 878296495806578716))) (node (node (node (lf 936845490254913676) (lf 1080958479508570156) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4228309023) (lf 8043744286519220420662) (lf 4228309023) (lf 4228309023)) (node (lf 16980353181) (lf 693632411296284686) (lf 16980353181) (lf 16980353181)) (node (lf 3211559) (lf 107756703268902) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615939732) (lf 1135009371618508858) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 128107132035271) (lf 9395585036) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203907735727) (lf 9076870019049658892302) (lf 140203907735727) (lf 140203907735727)) (node (lf 3391835) (lf 1071967769371164714) (lf 3391835) (lf 3391835))) (node (node (lf 91277957943850287122169870) (lf 7822176175558769311768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399313) (lf 344102) (lf 14027399313) (lf 14027399313)) (node (lf 1144050661371822262) (lf 84664945770522) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 734170311808974864) (lf 9224416980828165046342) (lf 734170311808974864) (lf 734170311808974864))) (node (node (lf 3825655861) (lf 9371900844932887904296) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 639588115316588556) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711704186634747998) (lf 9003056027753991962650) (lf 115457138711704186634747998) (lf 115457138711704186634747998)) (lf 981874339434151964))))) (node (node (node (node (node (lf 1597573) (lf 756694358199435294) (lf 1597573) (lf 1597573)) (node (lf 3825639449) (lf 7379481350381815316524) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 7453124193896525578252) (lf 5973385241) (lf 5973385241)) (node (lf 140204578889967) (lf 9076897047244492931098) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 46732801187861) (lf 878300895061114926) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819325111) (lf 963872580610654266) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 9076491716680959082510) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 134148203560998) (lf 3244331) (lf 3244331))) (node (node (lf 10551960982613844549658) (lf 927851485340483656) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1044949476249747652) (lf 115458116829196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 131957436039342) (lf 693635709025861652) (lf 131957436039342) (lf 131957436039342)) (node (lf 3408225) (lf 1126015363751493674) (lf 3408225) (lf 3408225))) (node (node (lf 130854635831471) (lf 7822194189957278826520) (lf 130854635831471) (lf 130854635831471)) (node (lf 185823237144659) (lf 14093533222) (lf 185823237144659) (lf 185823237144659)) (node (lf 66528306077785) (lf 909811792090529818) (lf 66528306077785) (lf 66528306077785)) (node (lf 774708755769425936) (lf 8781596046065551425610) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 13624369291) (lf 1080953531370700830) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 9371783753541599313964) (lf 1531963) (lf 1531963)) (node (lf 67626206978131) (lf 9076491715581447454732) (lf 67626206978131) (lf 67626206978131)) (node (lf 3187075) (lf 111055640805412) (lf 3187075) (lf 3187075))) (node (node (lf 12215107736) (lf 837768497676632116) (lf 12215107736) (lf 12215107736)) (node (lf 401441) (lf 15570108449) (lf 401441) (lf 401441)) (node (lf 1810649) (lf 1044913185855160334) (lf 1810649) (lf 1810649)) (node (lf 3506491) (lf 1126007667169984550) (lf 3506491) (lf 3506491))) (node (node (lf 29140078370853) (lf 138549404860492) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 130851414065166) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464106941382832) (lf 1098959680723779604) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 3285391) (lf 1071965570347876402) (lf 3285391) (lf 3285391))) (node (node (lf 11879702673) (lf 7822320290746845429784) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400518164) (lf 13153894450) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812360888) (lf 1125984577425555482) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 734172511369134104) (lf 9224480053213180903534) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 1171471) (lf 92369916100648) (lf 1171471) (lf 1171471)) (node (lf 1548349) (lf 7379517383576880857140) (lf 1548349) (lf 1548349)) (node (lf 121510733373595) (lf 1071933684510441484) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408153) (lf 945863679390810148) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 837769597188259894) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 891797393312587802) (lf 46734412161093) (lf 46734412161093)) (node (lf 136905372803273) (lf 1044913185855258638) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457353) (lf 1099009158747635750) (lf 3457353) (lf 3457353))) (node (node (lf 12349472937) (lf 1144030864524427348) (lf 12349472937) (lf 12349472937)) (node (lf 131405666967751) (lf 135249863294996) (lf 131405666967751) (lf 131405666967751)) (node (lf 1675407238955171892) (lf 1098959680723828756) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3375481) (lf 1108016358136594482) (lf 3375481) (lf 3375481))) (node (node (lf 33538661834789) (lf 8043735265026314502172) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704470204565) (lf 111063962566726) (lf 134704470204565) (lf 134704470204565)) (node (lf 139105067229371) (lf 1071941381091901466) (lf 139105067229371) (lf 139105067229371)) (lf 954870333587488792))) (node (node (node (lf 82209907429036952849072140) (lf 878304193461829676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 7379535399074901999670) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 9224317869750525509644) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1071972167417741348) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736280076) (lf 102265520750650) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 113263121064130) (lf 1107993268392067105) (lf 113263121064130) (lf 113263121064130)) (node (lf 16913399980) (lf 9002920913168100835342) (lf 16913399980) (lf 16913399980)) (node (lf 3293523) (lf 945863679390810154) (lf 3293523) (lf 3293523))) (node (node (lf 11879686285) (lf 6346364587667236257808) (lf 11879686285) (lf 11879686285)) (node (lf 5436465169) (lf 344100) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537923154006) (lf 8781541973183208931348) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 3441021) (lf 9224444001326417690692) (lf 3441021) (lf 3441021))) (node (node (lf 1499191) (lf 7822320299542938452008) (lf 1499191) (lf 1499191)) (node (lf 14564384979) (lf 137453047332946) (lf 14564384979) (lf 14564384979)) (node (lf 16980599029) (lf 9076689881661633511450) (lf 16980599029) (lf 16980599029)) (lf 819744752848519196)))) (node (node (node (node (lf 10000375941) (lf 819744752982736926) (lf 10000375941) (lf 10000375941)) (node (lf 8120639513) (lf 7822230229749414133804) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 9076437672385918910476) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118619886) (lf 3355754532) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 117110136316053) (lf 900827139535339566) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819292335) (lf 9371909862027747311674) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 78068681310222) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 111055640870950) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 1080973872671359048) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 137448349712396) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323209296) (lf 7748326146669990330388) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3514795) (lf 1108016358136594474) (lf 3514795) (lf 3514795))) (node (node (lf 3288719405) (lf 7379508360984463310872) (lf 3288719405) (lf 3288719405)) (node (lf 981902380739748034) (lf 16509747238) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 113643749955258445145505848) (lf 1107970178647621658) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 837759150552727568) (lf 8781695125257353756746) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 42334217707533) (lf 1144003926154002462) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439015923739) (lf 9371846803936382615596) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909905995) (lf 909804095509135372) (lf 52232909905995) (lf 52232909905995)) (node (lf 3449251) (lf 134148203560996) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 98966985867316) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 1071933684510367756) (lf 1564849) (lf 1564849)) (node (lf 2900074) (lf 1125977980355788814) (lf 2900074) (lf 2900074)) (node (lf 3440961) (lf 1071967769371164710) (lf 3440961) (lf 3440961))) (node (node (lf 160532187676709) (lf 981897979403911246) (lf 160532187676709) (lf 160532187676709)) (node (lf 1695823) (lf 84672327663636) (lf 1695823) (lf 1695823)) (node (lf 16846348531) (lf 882786895388786708) (lf 16846348531) (lf 16846348531)) (node (lf 3457393) (lf 1044946171204288562) (lf 3457393) (lf 3457393))) (node (node (lf 16174686381) (lf 1143997876692156440) (lf 16174686381) (lf 16174686381)) (node (lf 121510330785989) (lf 15570108466) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 909811792090578970) (lf 2056315) (lf 2056315)) (lf 774708756306296856))) (node (node (node (lf 3154370575) (lf 954870334661230632) (lf 3154370575) (lf 3154370575)) (node (lf 8389107771) (lf 9297996781644673400884) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 945832893065084940) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522841) (lf 1126007667169984548) (lf 3522841) (lf 3522841))) (node (node (lf 102815008792731) (lf 927841589735833654) (lf 102815008792731) (lf 102815008792731)) (node (lf 116561655931074) (lf 3355738145) (lf 116561655931074) (lf 116561655931074)) (node (lf 136355549880520) (lf 1125977980355887118) (lf 136355549880520) (lf 136355549880520)) (node (lf 3260747) (lf 1126034055449444390) (lf 3260747) (lf 3260747))) (node (node (lf 127555698294953) (lf 1144031964036055126) (lf 127555698294953) (lf 127555698294953)) (node (lf 113813078204559) (lf 10335109146) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028021) (lf 891794094777843732) (lf 139104933028021) (lf 139104933028021)) (node (lf 3473785) (lf 7748524331441874059332) (lf 3473785) (lf 3473785))) (node (node (lf 64324987412517) (lf 783718699239850024) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 134153707094086) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144052860663513306) (lf 7305793443383040573466) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1116982327987077144))) (node (node (node (lf 114908697059469) (lf 107213927055404) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 8043618185729653817398) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 7305577264003856629774) (lf 6241755165) (lf 6241755165)) (node (lf 3522847) (lf 1071984262045827108) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230805) (lf 954865386523361338) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 1108019656671526945) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574799) (lf 9002956941965119864846) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359063) (lf 909835981346619434) (lf 3359063) (lf 3359063))) (node (node (lf 26941189349415) (lf 6346382606463792283672) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 13556596772) (lf 7583965257) (lf 7583965257)) (node (lf 136905775538359) (lf 8560235087493820203028) (lf 136905775538359) (lf 136905775538359)) (node (lf 3359103) (lf 9002920943954426413126) (lf 3359103) (lf 3359103))) (node (node (lf 65424633258023) (lf 927833887450169384) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 137454523727976) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980598973) (lf 9076707896060143026202) (lf 16980598973) (lf 16980598973)) (lf 900827138327379996)))) (node (node (node (node (lf 319503) (lf 900827138461597726) (lf 319503) (lf 319503)) (node (lf 16711622839) (lf 7379517379178834346028) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 666609713483513868) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 115454224154660) (lf 1056895) (lf 1056895))) (node (node (lf 954848893111279748) (lf 954870335063883822) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 17114325167) (lf 1135023662652096588) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 1071934784022020110) (lf 778329) (lf 778329)) (node (lf 3277107) (lf 134148203626534) (lf 3277107) (lf 3277107))) (node (node (lf 270367) (lf 1144024267454660680) (lf 270367) (lf 270367)) (node (lf 1486246157188956235) (lf 9529769998) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 13577380161131920359472) (lf 81366410887188) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3228003) (lf 891820483057057842) (lf 3228003) (lf 3228003))) (node (node (lf 3288703017) (lf 9371756720948718764056) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 13288128554) (lf 1744981) (lf 1744981)) (node (lf 136905775554745) (lf 882790193923670042) (lf 136905775554745) (lf 136905775554745)) (node (lf 927831143100301328) (lf 9076897073632771997770) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 95117487743109) (lf 878297596123529256) (lf 95117487743109) (lf 95117487743109)) (node (lf 94905178124558541550665754) (lf 1144008871808434220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 76969169698828) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375377) (lf 108856349179940) (lf 3375377) (lf 3375377))) (node (node (lf 10330573028833030774804) (lf 954870335466537012) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1515697) (lf 1071934785297694734) (lf 1515697) (lf 1515697)) (node (lf 16241934498) (lf 1044913185855193102) (lf 16241934498) (lf 16241934498)) (node (lf 3547567) (lf 1071972167417741350) (lf 3547567) (lf 3547567))) (node (node (lf 3691372583) (lf 1144027565989544014) (lf 3691372583) (lf 3691372583)) (node (lf 61028197556239) (lf 9932521492) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 1098959680723795988) (lf 2007157) (lf 2007157)) (node (lf 3178869) (lf 1126010965704917042) (lf 3178869) (lf 3178869))) (node (node (lf 8855234388183685070992) (lf 774704902915325980) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117112149942421) (lf 16778215474) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727731871803) (lf 1098962979258712090) (lf 68727731871803) (lf 68727731871803)) (lf 810737553325326360))) (node (node (node (lf 113811198713999) (lf 1116985077504344104) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094009373) (lf 963869282075770932) (lf 4094009373) (lf 4094009373)) (node (lf 1126020867820241050) (lf 7453367388276404027404) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326235) (lf 1107994367903711268) (lf 3326235) (lf 3326235))) (node (node (lf 837756402579759242) (lf 981884785264377910) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1630279) (lf 135247849357345) (lf 1630279) (lf 1630279)) (node (lf 8255299691) (lf 9076680867865308987406) (lf 8255299691) (lf 8255299691)) (node (lf 3391821) (lf 115454224252970) (lf 3391821) (lf 3391821))) (node (node (lf 1342130966965354539) (lf 1144034163059310682) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 936862535504150670) (lf 111061009776666) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1135043461982863540) (lf 1071938082557018132) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3219847) (lf 9224263857341322543172) (lf 3219847) (lf 3219847))) (node (node (lf 64324987297813) (lf 7896017203845363302440) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907539) (lf 127556905664586) (lf 65427317907539) (lf 65427317907539)) (node (lf 1144052310303523002) (lf 9002893898167406329882) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 756694358065217564))) (node (node (node (lf 936836693155233932) (lf 963864889196724268) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4228341791) (lf 9371846809433940754486) (lf 4228341791) (lf 4228341791)) (node (lf 14832853149) (lf 693632410356760590) (lf 14832853149) (lf 14832853149)) (node (lf 3260709) (lf 1108019656671526948) (lf 3260709) (lf 3260709))) (node (node (lf 121508719730837) (lf 981891933633462330) (lf 121508719730837) (lf 121508719730837)) (node (lf 114912455614661) (lf 84671790792716) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438094895) (lf 9076842997451894620174) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490135) (lf 1107994367903711274) (lf 3490135) (lf 3490135))) (node (node (lf 61026049810471) (lf 9371648634557661675544) (lf 61026049810471) (lf 61026049810471)) (node (lf 16174948559) (lf 16375513124) (lf 16174948559) (lf 16174948559)) (node (lf 140204310421719) (lf 9224443974938138624020) (lf 140204310421719) (lf 140204310421719)) (node (lf 3473791) (lf 9224317901636362715206) (lf 3473791) (lf 3473791))) (node (node (lf 16577454263) (lf 1144006672785178664) (lf 16577454263) (lf 16577454263)) (node (lf 1108004270019068102) (lf 137455329034356) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872513900345000124) (lf 9002956948562189631514) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 954852741669879836)))) (node (node (node (node (lf 10403029131) (lf 954852741804097566) (lf 10403029131) (lf 10403029131)) (node (lf 12416524441) (lf 9371765739143089799212) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 9002677717688710758412) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 135247849373732) (lf 2105599) (lf 2105599))) (node (node (lf 12282224793) (lf 1116988376039227438) (lf 12282224793) (lf 12282224793)) (node (lf 516145) (lf 1318950) (lf 516145) (lf 516145)) (node (lf 761945) (lf 78068681326606) (lf 761945) (lf 761945)) (node (lf 3391797) (lf 1044942872669356070) (lf 3391797) (lf 3391797))) (node (node (lf 1319071) (lf 117658683621452) (lf 1319071) (lf 1319071)) (node (lf 119860392116362) (lf 108861181181966) (lf 119860392116362) (lf 119860392116362)) (node (lf 132507192074449) (lf 891794094777729044) (lf 132507192074449) (lf 132507192074449)) (node (lf 3178857) (lf 1107993268392067122) (lf 3178857) (lf 3178857))) (node (node (lf 7583703081) (lf 8043600154838469885976) (lf 7583703081) (lf 7583703081)) (node (lf 64327135158293) (lf 15972810794) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641238745) (lf 1044919782924927002) (lf 136905641238745) (lf 136905641238745)) (node (lf 981874338628845584) (lf 9224480037820018114642) (lf 981874338628845584) (lf 981874338628845584)))) (node (node (node (lf 774698310208405636) (lf 878301994170105896) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 104466222637210) (lf 8043744281021662281772) (lf 104466222637210) (lf 104466222637210)) (node (lf 121510733439179) (lf 1071933684510408716) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490065) (lf 134148203626532) (lf 3490065) (lf 3490065))) (node (node (lf 972878685320454292) (lf 1080962877555081268) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1630403) (lf 1098959680723755028) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 1125977980355821582) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293509) (lf 1071984262045827110) (lf 3293509) (lf 3293509))) (node (node (lf 31338833174565) (lf 1080980469741125716) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 115458653700116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 909808493555695636) (lf 68727329169461) (lf 68727329169461)) (node (lf 3162487) (lf 1126015363751493682) (lf 3162487) (lf 3162487))) (node (node (lf 168229171789875) (lf 7822320292945868685340) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704738771093) (lf 130855037943876) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204713140467) (lf 891797393312727066) (lf 140204713140467) (lf 140204713140467)) (lf 900809545872900120))) (node (node (node (lf 927837190414786698) (lf 810742501865848876) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107373) (lf 9150548929844295155764) (lf 12685107373) (lf 12685107373)) (node (lf 6241869909) (lf 9224263826554996965388) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 1098989367538040868) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 5839118407) (lf 137447141163041) (lf 5839118407) (lf 5839118407)) (node (lf 8255266859) (lf 9224263827654508593166) (lf 8255266859) (lf 8255266859)) (node (lf 3457359) (lf 135247849472042) (lf 3457359) (lf 3457359))) (node (node (lf 33538124898341) (lf 1135043456478969976) (lf 33538124898341) (lf 33538124898341)) (node (lf 1712209) (lf 134150754304026) (lf 1712209) (lf 1712209)) (node (lf 69827109511255) (lf 7748515297854340235284) (lf 69827109511255) (lf 69827109511255)) (node (lf 3342715) (lf 9224281871739832057924) (lf 3342715) (lf 3342715))) (node (node (lf 103366442524820) (lf 7379517376979811090472) (lf 103366442524820) (lf 103366442524820)) (node (lf 12618104419557713788998) (lf 137452510462026) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020102025499227619388) (lf 7748524308352129875994) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 783715955829489692))) (node (node (node (lf 1220629) (lf 1116987276527599660) (lf 1220629) (lf 1220629)) (node (lf 8523341879) (lf 9371909859828724056118) (lf 8523341879) (lf 8523341879)) (node (lf 1135028616763703452) (lf 7305604285601620901902) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3326247) (lf 108856349114406) (lf 3326247) (lf 3326247))) (node (node (lf 8117414157133615939724) (lf 1144016570873266234) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107668906183) (lf 9395650572) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507191861423) (lf 9224443971639603740686) (lf 132507191861423) (lf 132507191861423)) (node (lf 3440987) (lf 1098989367538040874) (lf 3440987) (lf 3440987))) (node (node (lf 91277957943850287122137102) (lf 7895963151853741735960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948497) (lf 409638) (lf 16174948497) (lf 16174948497)) (node (lf 1117028513516011702) (lf 84665214205978) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 734172510832263184) (lf 9003083073541012045894) (lf 734172510832263184) (lf 734172510832263184))) (node (node (lf 3825655849) (lf 8043744278822639026216) (lf 3825655849) (lf 3825655849)) (node (lf 8120901719) (lf 639588115450806284) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634747966) (lf 9076843004048964386842) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1080953531236483100))))) (node (node (node (node (node (lf 1335435) (lf 774708756708950046) (lf 1335435) (lf 1335435)) (node (lf 8120639541) (lf 6862999537914772619308) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 8559928838321111941132) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889919) (lf 9224470999834437779482) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1243022086335823893) (lf 819750800632234030) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819325103) (lf 1144016568389828666) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 9224065669270903930894) (lf 6376054863) (lf 6376054863)) (node (lf 3260715) (lf 137447141097510) (lf 3260715) (lf 3260715))) (node (node (lf 86441664369572614550798350) (lf 954873083104755784) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1044953874296258756) (lf 127552744914956) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1144046262788145326) (lf 693635709294297108) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3440993) (lf 1071984262045827114) (lf 3440993) (lf 3440993))) (node (node (lf 130853696299150) (lf 7895981166252251250712) (lf 130853696299150) (lf 130853696299150)) (node (lf 185823505580115) (lf 15570108454) (lf 185823505580115) (lf 185823505580115)) (node (lf 113643749955258445950943320) (lf 945840589646364698) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 783715955024183312) (lf 9002956974950468698186) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1155085) (lf 1116982328389730334) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 7822320301741961707564) (lf 34638576115755) (lf 34638576115755)) (node (lf 51133398278171) (lf 9224065668171392303116) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 115454224187428) (lf 3252619) (lf 3252619))) (node (node (lf 14362591384) (lf 878304193998700596) (lf 14362591384) (lf 14362591384)) (node (lf 96718788214909369626001440) (lf 15570313320) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 1071934784022036494) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 1071965570347876390) (lf 3350935) (lf 3350935))) (node (node (lf 1315079681447624741) (lf 138551552344140) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 51132458639373) (lf 134149948997646) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 1107966880112738324) (lf 16577896691) (lf 16577896691)) (node (lf 3375473) (lf 1098987168514752562) (lf 3375473) (lf 3375473))) (node (node (lf 16174686383) (lf 7896107267041817853976) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 13288128562) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 84665751126042) (lf 9445854497302812229816) (lf 9445854497302812229816)) (node (lf 734173610880778264) (lf 9224480056511715786868) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 25840603766799) (lf 107213658619944) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124085) (lf 9371765743541136310324) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139035) (lf 1125976880844193804) (lf 138003542139035) (lf 138003542139035)) (node (lf 3424537) (lf 1071964470836232228) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 900819991971561526) (lf 50031738740763) (lf 50031738740763)) (node (lf 178125984563269) (lf 891797397272313882) (lf 178125984563269) (lf 178125984563269)) (node (lf 136905372803241) (lf 1071934784022134798) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539273) (lf 1108016358136594470) (lf 3539273) (lf 3539273))) (node (node (lf 127555698294953) (lf 1080981569252753494) (lf 127555698294953) (lf 127555698294953)) (node (lf 114912858267791) (lf 137448886583316) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104933028083) (lf 1107966880112787476) (lf 139104933028083) (lf 139104933028083)) (node (lf 3408249) (lf 1126030756914511922) (lf 3408249) (lf 3408249))) (node (node (lf 33538661834773) (lf 9298113862040845713436) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406084) (lf 115462009143366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139105067032763) (lf 1098962979258777626) (lf 139105067032763) (lf 139105067032763)) (lf 963859940656201752))) (node (node (node (lf 10035389090458612408334) (lf 900814494413422636) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16980091061) (lf 837769591349788726) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9076897039547911536652) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 1098993765584617508) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736230924) (lf 107214866579514) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661167575234) (lf 1071967769371164705) (lf 117661167575234) (lf 117661167575234)) (node (lf 1966252) (lf 9076707889463073259534) (lf 1966252) (lf 1966252)) (node (lf 3342675) (lf 1071964470836232234) (lf 3342675) (lf 3342675))) (node (node (lf 12684992653) (lf 6641512492847125954576) (lf 12684992653) (lf 12684992653)) (node (lf 5436448841) (lf 409636) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537923153974) (lf 9002902902068126203924) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 3473789) (lf 9224480030123436720196) (lf 3473789) (lf 3473789))) (node (node (lf 31339772796967) (lf 7896107275837910876200) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415303) (lf 130857453863016) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 9224263834251578359834) (lf 139105067245789) (lf 139105067245789)) (lf 837759151358033948)))) (node (node (node (node (lf 13221601413) (lf 837759151492251678) (lf 13221601413) (lf 13221601413)) (node (lf 12416639157) (lf 7896017206044386557996) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 9224011624975863758860) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118619838) (lf 107756703236132) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 117108525670533) (lf 95668450983982) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819292319) (lf 9371927876426256826426) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 891790796242845710) (lf 6375989279) (lf 6375989279)) (node (lf 3457327) (lf 115454224252966) (lf 3457327) (lf 3457327))) (node (node (lf 105014032031887) (lf 1117002669690388552) (lf 105014032031887) (lf 105014032031887)) (node (lf 50033081294923) (lf 81373390077966) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323209264) (lf 9002704743684521541652) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3539297) (lf 1126030756914511914) (lf 3539297) (lf 3539297))) (node (node (lf 3288719401) (lf 810731500911099928) (lf 3288719401) (lf 3288719401)) (node (lf 1089988771796639938) (lf 16778215462) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 113643749955257345633878072) (lf 1125984577425539098) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 878304191582781456) (lf 9224416983027188301898) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 42334217805837) (lf 774711505823563816) (lf 42334217805837) (lf 42334217805837)) (node (lf 67623924949035) (lf 954857684640301100) (lf 67623924949035) (lf 67623924949035)) (node (lf 52232909840411) (lf 945832893064970252) (lf 52232909840411) (lf 52232909840411)) (node (lf 3482023) (lf 135247849406500) (lf 3482023) (lf 3482023))) (node (node (lf 1261038684137005076) (lf 107214463926324) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1564833) (lf 693632416597884942) (lf 1564833) (lf 1564833)) (node (lf 1990851) (lf 78068681359374) (lf 1990851) (lf 1990851)) (node (lf 3473729) (lf 1098989367538040870) (lf 3473729) (lf 3473729))) (node (node (lf 30239724216359) (lf 1080977171206242382) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 9932406804) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 909808493555662868) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 1071967769371164722) (lf 3482023) (lf 3482023))) (node (node (lf 11879653521) (lf 9371900836136794882072) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206611) (lf 15972810802) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979483) (lf 945840589646413850) (lf 69827377979483) (lf 69827377979483)) (lf 878296495538143256))) (node (node (node (lf 43433863667727) (lf 963862690173468712) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074925) (lf 9371783757939645825076) (lf 4094074925) (lf 4094074925)) (node (lf 138003407790235) (lf 1044912086343630860) (lf 138003407790235) (lf 138003407790235)) (node (lf 3244315) (lf 909835981346619428) (lf 3244315) (lf 3244315))) (node (node (lf 120407194837147) (lf 927848737836482614) (lf 120407194837147) (lf 120407194837147)) (node (lf 109964384813188) (lf 8657453092) (lf 109964384813188) (lf 109964384813188)) (node (lf 136355549880488) (lf 8560172033800502018062) (lf 136355549880488) (lf 136355549880488)) (node (lf 3293515) (lf 107756703334442) (lf 3293515) (lf 3293515))) (node (node (lf 32438747504683) (lf 1080983768276009050) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 10335174682) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905641074869) (lf 909808493555761172) (lf 136905641074869) (lf 136905641074869)) (node (lf 3506553) (lf 8560181070686570725444) (lf 3506553) (lf 3506553))) (node (node (lf 64324987412501) (lf 7822203205952626606120) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002017000365523092) (lf 135253218738246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144052860663513274) (lf 7453367395972985421850) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 1134996726496591896))) (node (node (node (lf 114910844559503) (lf 927836092177694764) (lf 114910844559503) (lf 114910844559503)) (node (lf 1564735) (lf 7822320307239519846454) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 7748299121773691174926) (lf 8389369885) (lf 8389369885)) (node (lf 3178789) (lf 1099009158747635748) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230797) (lf 954870335869190202) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745223) (lf 1108019657409740916) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574767) (lf 9224317870850037137422) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408215) (lf 945864778902454314) (lf 3408215) (lf 3408215))) (node (node (lf 26941189316623) (lf 7379400274593406222360) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436416017) (lf 14093533220) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672215) (lf 9002956945263654748180) (lf 140204444672215) (lf 140204444672215)) (node (lf 3383707) (lf 9076707920249398837318) (lf 3383707) (lf 3383707))) (node (node (lf 65425170161703) (lf 954855485617045544) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430134471) (lf 134156391448686) (lf 14430134471) (lf 14430134471)) (node (lf 16980549853) (lf 9224281848650087874586) (lf 16980549853) (lf 16980549853)) (lf 89620667269148)))) (node (node (node (node (lf 581647) (lf 89620801486878) (lf 581647) (lf 581647)) (node (lf 12416622761) (lf 819749695282135084) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 666609714020384780) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 127550328455204) (lf 1056893) (lf 1056893))) (node (node (lf 954862087519273109) (lf 963865988708352046) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325151) (lf 9396297740) (lf 17114325151) (lf 17114325151)) (node (lf 778321) (lf 1098956382188896270) (lf 778321) (lf 778321)) (node (lf 3309875) (lf 135247849472038) (lf 3309875) (lf 3309875))) (node (node (lf 270365) (lf 113260637044812) (lf 270365) (lf 270365)) (node (lf 1486246157188972619) (lf 9529802766) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194345) (lf 81366679322644) (lf 16175194345) (lf 16175194345)) (node (lf 3260771) (lf 909834881834975282) (lf 3260771) (lf 3260771))) (node (node (lf 3288702993) (lf 6863008534118911098904) (lf 3288702993) (lf 3288702993)) (node (lf 48933972369477) (lf 13556596778) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775456473) (lf 891797393312628762) (lf 136905775456473) (lf 136905775456473)) (node (lf 954852740864573456) (lf 9224480033421971603530) (lf 954852740864573456) (lf 954852740864573456)))) (node (node (node (lf 95118293082253) (lf 810740302842593320) (lf 95118293082253) (lf 95118293082253)) (node (lf 94905178124558541550600218) (lf 7896161321232462676012) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072629275) (lf 882782497342275596) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408145) (lf 111055640870948) (lf 3408145) (lf 3408145))) (node (node (lf 12416393365) (lf 963869287243235380) (lf 12416393365) (lf 12416393365)) (node (lf 1515681) (lf 1098956383061966862) (lf 1515681) (lf 1515681)) (node (lf 1908841) (lf 1071934784022069262) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 1098993765584617510) (lf 3178821) (lf 3178821))) (node (node (lf 1324087980348211239) (lf 963886879429279828) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197523471) (lf 107762072190996) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 1107966880112754708) (lf 68727597867093) (lf 68727597867093)) (node (lf 3277173) (lf 1044950569250865202) (lf 3277173) (lf 3277173))) (node (node (lf 32439284441139) (lf 7822194192156302082076) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319253) (lf 108864805060676) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827243499579) (lf 1107970178647670810) (lf 69827243499579) (lf 69827243499579)) (lf 819744752580083736))) (node (node (node (lf 113811198828687) (lf 1134999476013858856) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107757) (lf 1144013269854945332) (lf 8389107757) (lf 8389107757)) (node (lf 1126020867820175514) (lf 7748515293456293724172) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375389) (lf 1126008766681628708) (lf 3375389) (lf 3375389))) (node (node (lf 981871590655615114) (lf 981891933365026870) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 47834058006599) (lf 130849266090017) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 8560181040999756775438) (lf 7449960523) (lf 7449960523)) (node (lf 3440973) (lf 127550328553514) (lf 3440973) (lf 3440973))) (node (node (lf 1342130966965370923) (lf 1117024659922944112) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1071971074416656526) (lf 115459056353306) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1117027414004367540) (lf 1098959680723894292) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3244411) (lf 7748542345840383574084) (lf 3244411) (lf 3244411))) (node (node (lf 93089501971846011145191444) (lf 8043591156435308150824) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 130855440597066) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 9076680874462378754074) (lf 2072701) (lf 2072701)) (lf 878294296783290396))) (node (node (node (lf 7674638256168252850316) (lf 981879287706239020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8523341883) (lf 1144014369366573110) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 693632410490978318) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 1126034055449444388) (lf 3309861) (lf 3309861))) (node (node (lf 121508719730829) (lf 1080966176089964602) (lf 121508719730829) (lf 121508719730829)) (node (lf 119310502125765) (lf 9395535884) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538449985582) (lf 9224416950041839468558) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3539287) (lf 1126008766681628714) (lf 3539287) (lf 3539287))) (node (node (lf 61026049810447) (lf 6346436649659320827928) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 16509747236) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 9076897043945958047764) (lf 140204310192311) (lf 140204310192311)) (node (lf 3506559) (lf 8781695123058330501190) (lf 3506559) (lf 3506559))) (node (node (lf 135252682408119) (lf 7896161319033439420456) (lf 135252682408119) (lf 135252682408119)) (node (lf 1777753) (lf 137455463252086) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 9076743924857162055706) (lf 2089087) (lf 2089087)) (lf 954870333855924252)))) (node (node (node (node (lf 13624254603) (lf 954870333990141982) (lf 13624254603) (lf 13624254603)) (node (lf 16711622825) (lf 7379535393577343860780) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 693631310979350540) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 137447141064740) (lf 2105597) (lf 2105597))) (node (node (lf 14429708441) (lf 1135002774548742190) (lf 14429708441) (lf 14429708441)) (node (lf 516129) (lf 344097) (lf 516129) (lf 516129)) (node (lf 761889) (lf 882783596853903374) (lf 761889) (lf 761889)) (node (lf 3359031) (lf 1071964470836232230) (lf 3359031) (lf 3359031))) (node (node (lf 1319069) (lf 119857706909772) (lf 1319069) (lf 1319069)) (node (lf 981897982089117834) (lf 111060204470286) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145169) (lf 909808493555646484) (lf 16175145169) (lf 16175145169)) (node (lf 3211625) (lf 1126007667169984562) (lf 3211625) (lf 3211625))) (node (node (lf 7583703057) (lf 9371765728147973521432) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 16375513130) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641238713) (lf 1071941381091803162) (lf 136905641238713) (lf 136905641238713)) (node (lf 1080953530431176720) (lf 9076870068527682142312) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 774704907479523466) (lf 837761900606865448) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 137451705696443) (lf 9371909854331165917228) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003542139091) (lf 1098955282677284876) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522833) (lf 135247849472036) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 1116991674574110772) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 84664945745946) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 891790796242960398) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342661) (lf 1099005860212703270) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241189) (lf 1117009266760155220) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300615) (lf 127553281785876) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407239156768852) (lf 945837291111530516) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3211639) (lf 1099005860212703282) (lf 3211639) (lf 3211639))) (node (node (lf 168229171806259) (lf 954848888547278876) (lf 168229171806259) (lf 168229171806259)) (node (lf 134705007206597) (lf 134153572876356) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204713140443) (lf 909811792090644506) (lf 140204713140443) (lf 140204713140443)) (lf 89620398833688))) (node (node (node (lf 927837191354310794) (lf 878300894926897196) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107357) (lf 9371909858729212428340) (lf 12685107357) (lf 12685107357)) (node (lf 6241869901) (lf 9002920912068589207564) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 1107996566926999588) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 1144014371850010678) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468220762757857351) (lf 945863679390810145) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 7181262891) (lf 7748542316153569624078) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 137447141163050) (lf 3162451) (lf 3162451))) (node (node (lf 24741897609229) (lf 1144050655733727352) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465229) (lf 135250265948186) (lf 5436465229) (lf 5436465229)) (node (lf 69827109511223) (lf 8560172037099036901396) (lf 69827109511223) (lf 69827109511223)) (node (lf 3375485) (lf 9076743947946906239044) (lf 3375485) (lf 3375485))) (node (node (lf 134153036562613) (lf 7896026211044618059816) (lf 134153036562613) (lf 134153036562613)) (node (lf 12618104422856315822150) (lf 127557442535506) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 114852675792889672658288700) (lf 8560181047596826542106) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 878297595318222876))) (node (node (node (lf 29139004497941) (lf 1135001675037114412) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 9371927874227233570870) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 7453178238191565750286) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 111055640805414) (lf 3424553) (lf 3424553))) (node (node (lf 8117414157133615890572) (lf 1144021520219095098) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128107132035269) (lf 107761535320076) (lf 128107132035269) (lf 128107132035269)) (node (lf 140203773255855) (lf 9224470993237368012814) (lf 140203773255855) (lf 140203773255855)) (node (lf 3490139) (lf 1107996566926999594) (lf 3490139) (lf 3490139))) (node (node (lf 131403519221903) (lf 9371702677753190219800) (lf 131403519221903) (lf 131403519221903)) (node (lf 1080978823360086160) (lf 13153894438) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1144050111280234678) (lf 84665751076890) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 734173610343907344) (lf 9076870049835984470086) (lf 734173610343907344) (lf 734173610343907344))) (node (node (lf 3825655833) (lf 9371909852132142661672) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 639588115719241740) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 9224416956638909235226) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1116982328255512604))))))
set_option maxRecDepth 524288 in
private def p35852 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa9a87cc2a70d6a1aca814c1bf02ae1a568148694a1ef042c02d42e9857a0d4417450f582a604c409450e38042438a7d8c3d71cfb10c418b902707111c8e2568fb10e4506260bc81771cf9061e0c382ad031113de26a84f68e5b0dc425187090e5e1cb484250f38cde04a2878c2c121df14c425a475b88463f1a367c5bb0eb61b3a838c10b20e1049e0e68126a0ef160c2b446f38dba1cbc37947438e4a1d0a3acc7250eb119be25690770cdd43b626a85f90ead43ae21b8fc69f77136c21b83168eaf16ec7dd8756a1d3057c0aa50e78792154a3aec10b01551a2e34585bb0d4e1d7238bc7170711439626e8fbe89ef17e427b50e38216017a390c7550e411c6e38d84aca1c3137c18950df832e00a485145498a9212d286ec08f04d203fa86dc61b033a12f428a50d9835601da183c37d036601e2182c30509520c1a289c61b0a25435e0c98510a1ab154423b85f481ff047c07f50d384b21782868c40f06e612aa867c2c506ce0caa866c11506be013c84cc4a321320422178c401058a0bc2865c1170496031407150c987fe02c2863c11b005611b407350c5822e095401480e6a187185c233853d0bc543060e681d51a9918ee106840b094618ec05850bf801a4232363c145099d18fe31f86b50d8d42f60408469212542ee398863d8e1a18f285cc19f06e20192318c11704b211bc318909ca0eb045c83a50b78232083420580b1213e163a85ac7690cbf1c3432f4fb78a4e12d218fc2bd069a0c7a336c2bd0a563eda319c6330cd942ce25d820b202f405c28a50b184660552857c2bd096902d608b80b4a15b100c08b820d010202d605a865901c542ae12c846f0bbe41fc2c550a9840e045c205807f0161424e08c9092a14f0a9c05986ad0c8f1d2c32350a58d5a0a9a832d065054d428e08c80b500d24286323874b0c711a7e3b7869ea08f411c072509f8e9e192e386864aa13b096407350838a72420a84dc4a300ca18bc38450998cc61c0a84bc4a30c77191c3a587068c5f18bc31d47278e4e198e3b786628e7b1cf43755095857600441695093816a1964073473f8eaa1cfa848c3851fde06ea35bc6b70591423e266814685b70b6c164507d886241ca7e0c0910aa51c5683e812a8c4f12b411287150c4e3f02846c01d001540660f490189fb341e416547118e2212b2189c4ad1fb20c4a32cc6590ec61912845c62f0e5900c6018800a8d8b1d3439786c48d0318cc3405089803e002a843c025001542160cf83710a29420e12985e2a1030964237858f0bc641fe3a387618ec61d82312c4ad0c4a1c4283ec6770d7b1c0435e507b8a5612d239ec74b0ec91936319864c8d6f1adc3a9873ca0f312b435b90778ea61c4283ac46f04b2038c318c65f0c621da42f15073845e3fc2838c02101b541be08580d6a0db0fbc831506b8042002a834c4c70b55419e0d48144a0cb18b43565063857a0ba2830c01d0079410e251904307494176251905d0bfd417e251901f20bb40ec381476d8eda1dbc3af505ba09e114a82cc2b50556060a82bc5290969415620a83caa0a70aec1b9905109561054169505188e20b4a355c6ab054d3ece2568fb302a541361b9904d0955413e1c6838f0a62115a168c2bb05a140f681e82a6a09b0bdc1aa504b857a002a824c52d0af1280e319870e8e93185430c8a028c5b18b43a45047894619643b18704874311741d05045a05e03821d0c47f0741075e13881d687430fe41c184a30742410e38286e98ec61ba2385c6310e16128a820c1fb0ac640fe153901f207b1aa481dc76f0ed91d0673584331cc1075e12381fb036e0a9c3a081d68d3b1d8c34e47418d3a1d8c355464f8e82193a81cc2311d9d40de26585aaa06b06a41318168a06714b425a503184c6077a817c65f054e18c4358502d850a08f2815c65120531c943434fcf9f9e0552813c6850dc11d6e380875a98ab0aec15f8c54a03b096480e5025857e0c7a301c6150912180a811c6050afd1a863b786a085c70af417150218c2a1234301501f8c2a180a80ec61708de0a9c07386ab20371d8c32c50198c36144c80bc2a70e5a1cbc35750158dc21bb63a087568dcb1dbc37646db8ede1b6a314c6e50a8a18a439c47138e2612b2360c7010d81404e1968fc68c5718ac345501189be0c5c7e781568cfb18ac33e46cb87de02aa342c7410d9519ce34281290c4e19ca807c3991fed19e63158678a01b13647df46258c4a19bc096500b8d0a189c804c6e1070d401e1cc9005870e0b2c36fcfc50dbd400e008800aa003037c0644fff87a60e227fec1bd1fde0e1a7fdc7010dc91c5e38b84ac9ff314f47fbc4ad070e1c5e38b86e38e4a1b8a7fac2f909993fce311861f09c53fc61c481bf1fdf1b9438086969fdb07347f5c13f02553fa60f68fd5895a3f540df4fe783da06fa7f2c71709593f8e09686931fc31d4c3374fdf9fb63f767ea84ac9fb707340de4fd99f621b2a7ebc4ad037a3f5638b8fd38e4a1a527dacfb502a93f1e7e383169fa33f3418b4fcf8d123f3638086ce9f973f1c18a4fc9801e3f0a7d5c4d91f553f1e7dd86ca9f8b1d4c35b4fc38036002a7e0c68502a93efe2568fb302ad3ef63a086849f77189c7dcc71509593ede1f783929f573eac7dac4ad1f671a147d8c7410e2919ee3aa867a9f5f05d47d6c4d902ad3eae0ba81569f530db40ce84bd0a25) (ReplayFast.packedGroup 6 0x47de21b8233202118fe31f82f2a3eb3f8409551f388660e1a8f8c62d0e0947be1cc82c8a3db3f4c0dd51eb803a03a402051e9801a03a404d51e78046017a8f2c1771f7d478e18582e6a3c30f5c85951df8c56055a823c2590056411a8eec1cd1fb9476e00882cea3b31d1481d85fea3af045c12a802f208d47563318104a3a7041431984a2a3a31c3c38851cf85d645128e6c22f02ad472e0ea812aa3930e2c22851c78d323f6a8e2c4df1f7d1c8e39184f6a3870fbc1c951c189ba054a8dfc34d232d46f617591a08d171a2c0ab51bb80f6016a8dcc399216546de1c583c6a2af455c16451b590a621642778832a3672284276889a8ce719cc0aa51b18cc604228d7c7610e0546b67d490bb210946ae01080d50066016283cd07905913f467e88688a35308bc7ea51a7a2ae130a8d2c43107111c5e21887168acf159c3a18fe49fbb3f740dd41b9839a06e28d1c3f320c546861f982e6a33f08bc26e8fe8a33b160c26f919b8e261c642614fb382ea3eca8ccd08b0ee9465e00f831aa32b1b743ba50f382be43ca8c9c4ff0c25464610a85a8a31f03e407e82650131463623c825f01f9462e2388456a3130a4c0895187843a02f28c2c531089a0e428c1c28d2303084c0fb517f80b6069403d5127845a449a8bec2eb05cd45ee00c8b52a2f31d8435551778096019a8bac289047945ce2269134a2e3006478a516f84b608f2846c2c1211945b613181a1057145ae2c184c2a2d307b409b5167873215128b2c1ed0375458e1cc8d34a2c30dd4172503da07a18028afc4331f7212b43428ffb21b942de85b9080a2bb0f4c831515b8a0a06cc02e5159870a455e17583d305cd45565a5822d16f9435686a831680870fbc83682e706e60b9c89a82fd227500fe0218001007d454e2988391071e0f8489d5151868a44b28a7c5cf0522184a8a6c2150b4d452e34a81bca29308b47f3514787660b428a2c3ef05cd450e196906ca2830be4167513f87620e42260c583098144f626884cd043e169a89dc43f095544e600782cea26f0ecc1c751358a620e4a882c2f9223a0f4c8825133862e409e8138386a26309b42e9512f834a0612896c2f505c944ae17c82e4a25305dc0a942df865e0b7a893c1ed2051449633582a6a24718b43b951218cd61a9288fc6dd0e0d447617c82e6a20b4414256511b89a2133410f91198822169a882cffb220a0b3288bc2bb096944560e681baa22707dc888c213014d443e00c8ddea17b42f4300510d872a0b4a885c5830a8542ce85984aca2131a5c0dd510782160162882c3950709440611c9100a207073c0dd510184760ae287fc41f013143f623d826d01fd43ee3a387610bbd437e3878692a1bb420418b90b787a642da86dc43305ca0b9c19683d3062e409c84050d986a20b9286bc1cb219942461ce81cf2121435619682e4a1a714a42f385d2a19f0734866cfe30375432e00e800f0576002a2b4c5830e261cfc2b450c984fe433285ec70b0eed142e17582e48983159426085f70a16140285bc32d20c542ce7fd8384a15b409c18a50ab803a03a406c509d857a4232841c433062d42062198388a0d3069403c504f878a4252820c27d208141160ce90b2a06f045c822501d86de437a3b7c617215518ee08c863a8ec7185c84047558582413a3a9c40521791d2e23490ac8e6f045c80e47358c36435a397c619216d0bc61b382f08e4b0464864471f88ca433a386c61721a51c0630c90828dff045c84e46218c4241a235ac621206d163e30c858e8b1b18642c645898c3216222c3c6190b0d039608b80e481c7045c07140e1822e0382073c11701cd17fe30a85fe8c03185430045fb8c2a17ea2fec6150bf9018e08d80628b1718642c545dd8c2e1772034c11b00d1019608d80648a1f186c287450d8c36143228ac61b0a2902c608c80b0815f046405740b3823202ca2efc6170bbd178e30b85e28bb7185c2ed45e18c2e1782288c61b0a211a4635a86908cc31ad433046f58e1a1bfa353c70d0de919ae386866a8d331a9c34c46558d4e1952329c7010ca5190638086408dbb1cbc36e46d98e5e1b62347c72f0d1d1bc63a586f08dd71d2c37546c38e961b0a37dc7630df51b563b186d48d471d8c35146f98ede1be238ec7250e6d194639286508e331d5438f470f8ea61cd2384c7530e3912b638c84ac89471c3c25147078e12128a382c70709451c0e38284a28d631c0c25142a78d620a9a357c6af054d3f2615d8fc8820704540814105822a0412083c115020d019e08d80668213045408450c386da436a01cc03921b9187e30f90d48247048c86c50b984a6430a842c11b2171414623190ca9f53186c8424a0385764142311c21720cd047e10b903080f7048c03d4075824601d2039c12300e501e6091807881f7047c07d42cf85760b3a03bc12300ed03e608f80f881fb047c07e431b857e0c6a292c6230a490b4e15d82d2871f0b041c7438d85820e32356c4df0629187630d8fa8859b0aec16642e7857a0b9a172c2bd05c90e46160839087270b041c94319857e0c6205ec12101790c7615f831c8b5718842d546138c3a184a2d4c6210b51169e31085a68b4b18842d245a38c42168a089c11d0225184630e86108c1f1874307460d8c3a18322fac61f0be90c1e09183068cff050c15386ad0e9619fa359c2a70946280c35946a98d52)) (q (ReplayFast.packedGroup 6 0x4d5e23883d0a6ab097401f5353825647b68f68674a6a30a54308534f82ce0594121534d9fc23f14387812b059212fc2a14c6b839a075463550dfa1be15121e7c4df079d4d2e00c8b1ca6874d0c6535349a2863eea9a3c3e105cd4d1699382e6a687006466c534185fa0fa417346778cee04aa99fc47106394cf620b85a2a677073438a4ce1827e338299cc4df062d4cde1a59062a66b07348b25333869641b2998c00d01314cbe2098098a65b007c1a0831aa6570f941c743cf895a1af499383cea6530bac83c532787a642ca992c12b1fc21a4c7ed517d865a468a1e7d17d05910f361e784a50799409e8138314a6470e54921532189b6137c65e531f8e3a19d298ec2ed20f14c6e21884db1fed4c6609f82ed0e294c5e11784dd1fbd4c560f2857ca61f007c9874ff1846210d47f84ced86960c6a637cc6f073e33b2989c1a703054c461cc839b18e54c3e7fb930d88460c72961c1192585410630a9040a5e31014978472d8c361cb2853c119214d405e08d9016a0bb045482e51d788da475a345c4dd0d15411630c9044a5fb09c497e52f382364bca95ec01f25794ab61b092ac8647046c191523f848e48fa80ec409203918ee30c863aa60b067c98252fb83264bea920c205248148f612b923ca0eb185c83a52f588164bd296dc37125b54a462379290829700441e282d08293052c15a8148a503005c940528388164a0a8f5c00d23d5408e2969022a49b14b4926470d88de1c3237fc46f0dfd188610f8620a557105c955530b852e183a35ac41b0d6948a61109228a48f1044923523186fa48c2933c28b24cd00e623c8038a613145c267530786e60b3a982c37100ca42ec96d5303880e12e42c6530188e617d297fc1a10305171613085c50be94bf612381fb0d5d4bee278851299af335c678832f19c14be60d192f7851a060a34fc2b5056607720f8c0b303e21a7c32152f5841a1632979c249032e43e2978c08101620e943748644a5df191c05945758aea12d2976c4c90299429e205820d214d4bae27c8610a5d3191c0585017833e0dc480b52e788c2176a972c22d03da2312314c1cd0c520e127d9c4d91f654b8e28b84b525be4b862de84e28e47135439152df8a2e140a96ec34f20494b6e0cf8510a5b342d407252d791e623d425a52d5803e0c72905d20b00d14b4e2c884cca5a307b47ee4fcb88623f2a90bc491242d4b3e87d858ea59b009c03452cb8e0a4b2637883daa58f43e43998510a58b18bc35752c383fe4b068928108a57f05d489352bd801e465c18e904d059d4aee26b8231086e3eec2fc86cea57311d407d52b7a56e34941cd8e48a49711d492552b787320e7468d52b582be04a28f1d2a923c52a9610c808d083202f254dcaa5027e2a6a56dc47704da022c07f4ad595b6073456a52b3880614dc2c552b1819e4abe23a80fca55b0fec24384a2a557086c2a785aa877f10641e343b987720efc15c52a985ce0dcc83152a784c60772952c26b034205a2951c5290bca174a950c3750a494a7e1da9094a0df0004837529d8732442a94dc00f05a547f617b82d0a02b0e6c1c342b789b610c41c390150b710abe13a82372242041a090c2f909a1047615b811d055e048405291fd014d4a6630285009fc73f8c0de52978b2215527e7c6ad09be3f3a94ac0e3020a198c32b52938162191c852529184b2177a935c37724d548462389210a51f10d41c4528d833e0dc4289528b852613ec3095289841a102c850c0b32142019a943c04704fe0422191c36b08ca1c12190c32106461c12942c1a302994a0e106858aa50300545c0527f8512044a93ec415081a0b9a93dc3990dbf0e1436f82c8a4f30a4492a461f84ce187a93bc023069a0c6a93ac5e50b9d49ce1a7831aa4e30dec03c4cbf997e49c419a83371e4149c679783311e4949be14b8112a4db0ddc03d4cbf998e32fc1978cc0a4d7069402a8076a4d3069c27252678b96183a8c9c29523254996148860ea4c70c941635133886244ca930c6550da1497e1bc8524a4bb0fcc054525b8af615fc20885aaa4b30874052525785da0b22224c449226949562bb8612a4a706a412e8242a4a30dd427e81a70a49493e20682b8a35313748d4524d8c0a15e2925c26901f54926011831ca48f15cc8a65245882216a2921c3f10a5e0e3a35ac21f0d69490603f8724a47f09c40fd86aaa47b11bc017923b81ca48e685a85e0a46f081c29c858aa46b0a442bb860ea467107c11080bca46306cc03d522f881e1074054522d801a024a915c659016148a620f85aaa44f0c0426952258a2e488c14a8500a447145c282516d808200ec0d58078a2a7145c2734ff39fe645b2021cff3008544ee7f99152a2033fcc89d50d19fe64402829cff321a141367f9905289573fcc82642b99fe612aa121cff30571090611782331a11078e12082a9048507860f182b103c148861ca8ff6a1cb08bc872521f8a8a0e1c90ecffb0e71486e8cc85129faf08bc7eb47158e2a0b227ffc4231ffd48661ce8ff6a0bb1244141905ca42f0a0c3005215839e3f72909d03b0c0148461c58452a41f12c42e680d30b9d48360729085241718bc32e5209841a102c2c692078a26422c3a652059ff60c5c1968fff20c5480e1e99013a026418a900c23302ad47fe28990bb00cd43de01090f6a3fb0fcc0fb51fb845e40a28fcc22f1f7d) (ReplayFast.packedGroup 6 0x10dc7ab4d859bb237442188dce8e831d046c78d87086236123a0c741086e10d472c4d999d92367c21b8eac8e431c8475d8d9b086e3aaa390c721086a10c46cc4721a822369227bc72109ed3a6e8b18e9b1d420e746965163a98e458c69854c7873e0e6c75b54c584320292a61c247297953061be8524a97f11ec07e54bd84061aa2a5dc08901f51a463488778a97306cc03b54b78a560e42a5ac28d034e090aa59c41b0b4552c628b94af89ce138c13594ad88ee17d2a55c37509c552a6003831aa94f152c27154a585fe0b3aa51c0ad0151528605680a6a49f11c4927549f86f2139aa4ec55304ce0772a4dc2150151526610780a8a92f10442c99486862b0c9418a549581d200eaa49c4b10bca1552a48c37909c5523e144823ea91b03cc23e548b89a6522626681b10289521e2d0841f0152029ca42c28f03ed520e12d93a2a90315542a9857d04ca083c04881dca8ff07dc10782150aa951f60f1947b847e0a2406b547983be098c2745477841e0864054547580060b4aa39c2170436134aa38c8a911620b5c45b546f84ce077aa36c51909cd4c7e98f8540a8d70acc0a2546983be098c27354679dce05e473d53dd87324f7276cc17302f23b62a32c22f16c1518e1a693a8a58709ec96150c9891e4322820c48920814bc623492f08e5b046c39650178c36405a82ec61520b9518615f90eea8bf0afc81946318c2e18c2858c4dd21614bee1b192faa26f14ac89b53d7804a4f5a9d4c0252751517607480d4a8b708640ef4fc3857a3f0aa2cc25d0479515e2198f96a62b0f4c98a5455a896433294bc01519d11b06293929685bf135c19784ad21661b0416f82c50625514e28b84cca8a30bb47a0544f803239e236fc2ed07ae1b7aa26d0250b921402986c6e707324c32a25c15909d151262f284e8a88f1a8411b544587360b6aa21c39b26353fbe1eb8fef1fcd4fbe206857c99bb005466e47598a4e16442a945b99fa61d640de93ef0b7151062198f0085b71c448598fc505b53dc6a208f7109be3bdaa20c4dd09b63bb2a1fc4351ee150f62f284e2a877398426a8e5a86230c441654f4789ae136c7a35439835e01e2a1bc16b286b17dc96f50dd88661b9c36890dca8670054657468b8bf21a2a9f3c37b061533069f38cc0a863145c268542f842207daa16c2970c2550ae26d9202a853056427354278b9a174c145823ca7ef17949fb92a2a84b17942ac52bf89b24afaa11c01518f1506634c9418a84313545d153df839606ec34c93dea83f507c77c84db1e09507e26e84df1f15507678084d51df5506e34c86bea8330e6435f52059f9a48127e7c32502be3f3aa0bc1c10986155a8acc39922b116ee27a85baa82b1b941ef52038862480c38b5413802a321aa08c4331d654196832858aa81f3a4c00a8cc6a3db47b49d346a78d4e0f7a876c23321d93ffe7ff9024a81b0d3483153d1a7a215e2a05c22f16f1500e2939402a813407ca03c109280b18cc3bc54038b22155aa00cf9106a2339a9ffc5910af14ff61e982e8a7f7155c2aa85e707914fe61178da4a7ef173414586129987005466153f58ab2154c10d9244a7e708c47f453ef8bae4fba9f8c22d046238c29f7c1c10ab14fb600a8c7c9ca7073c72953eb8d261c3c88553e987e60ba29f3c0151d194f9633c93dea4033ee40bb8fbd24014f8e14a84ff0c21325e00a8c96a7c308b47ea91df8e3604d48ef53df87361afa634c01518d11b162c682f38d8a0bca9eec39f1a7d3eb60bb8faca7b70d1c15c5261889e4b5285bc433216d1ab63569261019542de26b90b6a7b3135c19a8fc6a16f4f647fd90b71f8d4f6626b84aca7af113c18e534589b24d129c2c31d08864e127d7c22d1f5d31ce69a801518e51afe37386bf22b14d161cd9345278d4c369868386a68b0bac9a253d582ee055a9e9c2311ded4f462be82910c214f3e22985d4a79b08542d553cb8db21c1a9d5d3ab0e354db626f936ca79308b49cf86958d2a3f6a92bc7111f8a495a9e3c39b20f14f1697a909f01650b1e16c82c6a10310cc2568fc71ff60b7484053c38dd60e8a856c433215a47ce1cc91f2a78318142ea53bf827e4ad29d7d3af0bc14eb61cd93aca77b0e6c1cc8d728deb1bd43b453bb839a08b49dcc15f1fc54ede0e58c1ca76b18749d9c1430d021cca9d8c1cd0396351292bc39924ad4ebe3af86f908754eb61cc8d44a75719e49d353a9889e40929d3c1cb02554e9600c8b84a747083c0ee44c38b02130a9d0c4231ff14e7e11681548ea7092c3a9539d85da2eb29cdc2ed16e14e6626a9392a72f0e6c597539589b219ba9c9c2311fbd472e33c91caa723129c1a9538f834a090a9c6c40d07914e2e35e8ffb22b345641645389827e2c8a9c3c0e901294e1600f82b9067e0c6a9c1c4a722d94e060d681b300794dfe0ef826501294c869908ce909ba32ca9bec40d07a14dee12d81dea04f10cc8135379843202529bbc0f301293fbe7f78384a6eb1074185537389b21c6a9b8c0d122ad4dbe130823ca6230a141214c6fa62231ba8abc25f01f51d0e7f284ad0e861af48ab9076a6db08b47ef536ba6ce338c26c8cb2a6d308b40de536789ae137c65b53658a3214029b1c4a709520f429b0c6050b994d7e63f8c83065e31f29abc38f26ae0e4a9aec0f301354d6e28c8504a6b3331c0e68cf898d731ac63981cb1991))) (q (q (ReplayFast.packedGroup 6 0x54c2a99c6d70006001c04d83c308e23684a98c4e901b254be12e9518aa5b215c83a87d4a88348c42824f05a8823c12a95cdad086236baa94c00704b651f2629cc2318a608b46134c23846608bc611552181820a9c32f80e28dff042c06a46d78dfe1b5c274551f808e1f72a46c0c526f20e64a46551b803225caa46d32d1b5d4f0e47d88f90a6e23b29bcc0c51c0e36d41178dc69bd737ac6fa84311c0d1bfe37f800304ce11ec2f781e126f2077a9bbc7f5058a1fba375c029005621aa36bc6eb0bde1b5a375c2630dfe000c0f09031056a08649bb81688daf098c37f84b10aa6086c0ee86d708465234a8c46d78dd6098c25886ff0aa6086c0ee807d0a6a4f0c22d800305a6546407987f50fde138ca8f86d70fd51bae13184b10dfe154c10d81dd00fa14d49e1845b0006546c4a9894114062494271951f12221b5e20082c50e3e0e9437586d6aa3f129c25284c50615546e31893c384c6009c0b482b5035a077c2f784e2a56711fc1c183f927861c1237fc4770dfe009c95982632a33138c973c1ad02d11bfe238951b2a3211e423b8007267e129c25280030dfe13a427185350786153c9538263035a0aac0fc82170432083c0b4803b2a421fec40087a50faa1ffca8f840b25ce1d94316858f096e12fc18587eaaa4314d4253845b0962001c08b90932a5624944a9895d0c32102ca90823d047e02fc06b85ad2a521732a90c8dd10ae254c08b845b000e434c06c88fb2a421d04390824b04e2039409d902eaa5714d422d82590bc61d943b4862d0cbe039405f823d21a6548446a89512506156c2af860f12a9548605f80c50e422314099883ea127000c00387c90f9e09642f187690cbe039405f80c5047a52e237fc1e1011a01f4238847908ee001c99f800309d2138c1319031035a0aac0fc821b02d200eca90922b21261f243e786ff0cbe1da438685ad0b6a08fca5c522b92a2257437f865f0ed21c342d685b5047e23e2849c117094e116c25880070c32102c915892512a6424c2d685cd0ba608f405f80d72a535494a938932a12708fc47d824b212548ae91586feaa43129c22d84b1000e1fec40087ef0f4a1ffc30b81190816547ca9087650bc209343f3823d047e02fc06b85cd2a4a1fcca93c05309f20d5aa92c4812a470d7c4b6552188164ba2a8fc5ad0b6a08fc3f3551d89fa0612a8dc4b1227e50440f05519894e0ee4a6b81e0a56711dc274516f851245ba43fc3e924fa0b9c20d841d2a3248bc173841d0f5a106c43e820d24fa21c41fb820f014e0a3c0fb855b0166192c3a792b3250621fc29a946eaa3312c4001885d0aae545e04c9500aa2b2e1c5f581ed17592a6e25b8a9b1531544e10584bb0b19544606280b4aa1f067c033550da5520ae2a74c0a701561064a74550b8216029aa84c15f0259541e06b825f047d54168e183ef00864d04a7d92a908820ae2a81c47b04da03eaa80d4ff16ce2dd40e78b2ea9ff53fc5d881d5166953fe0e681cb168553f65f48b71039a2eb29e0c52d278153ee1c7918b072553e62f78558a9ef014c1bb94f582260ab403c54f388623f1a996cdf9045e3702481c90329721cbc47c490392061a040a7872f10f9240e3d8872f1139233e46688cf001524064808903096941fe99684430571047608e907ea9af0474a6b51dd823a4772a5ac11d2969493e08e924ea29704748a553db823a4f6a9c2c11d27094d3e08e934e877304741dc52bd823a4af2929c11d24a53fce08e8ff280870474021513b823a44ea880c11d2201434608e90d0a0a70474829504d823a4132255c11d09550ae608e82b88487047412154f1823a0b4c166800105f20bdc17a8ced063a0ae423984e309d253be0d6925ea5bb008c96e50a58c2a09f485254ed82161d74a75c0a729d3084c05e54e78636000416754e582b25122939c02324e5538e196816b202139f626d8e7ca9c3057c9e454df80fe2692a6ec1cd26a547b60e591ec9547001c00484b4953b137c0a9411d953a047400c8aa2a25313648944fd19fa2054aa6dc14509a14d862969360a9b3035c11e54d787760f0415c54d588f603faa69c70f22cd43fe20b90fea9a3106c8a654cf882e0e3aa66c41308320e3aa65c1af00f553266518ca7065e3282a63c233287f08bc6bf51dd881a11dc15c519985560aa40ee5087851e02a281fc2670be9376e2468615033e13b481f4ad38afa183a556c5c1261507660fd81b703b11db624485b10bfe1db42ef4975859e0f2231fc407097e18fc033497392e6376ca1f8f6892e725cc7ba84371bb925ce21984311bcd25c615f908692db0c3c22f89638e061bec21d433d85ae0cf214fc4a1054a0a7c24d84ed0a26466430047b389be4772283c117023225c44ba811b12c62aec03b812312e606944b684ed0a0e2ab40af8ad28f5f52e4340c7af0f66002a0a1c1430d021d423d9c7ad029e1ec23d7c7af029e1ecaa5cc7b90f76002a9c7c26902d141fe146938e95d306ac0b446f58dea177a408c80f1022002a571d07f0b1d2b7e1628d84957b18442bc4abb86fa52e255ccab915be2aec1cf8ae895732af455c839d15c52af61cc839b157950461d794b6a62309fc083514b841e4c427b0c22d22964e7a7aed2a31eaf11c42294ebb8126026423c80fc9ba30bfc2684c819902337c21b8cee9b0b36146e7cdcf086610d47ae4dcf9ec2) (ReplayFast.packedGroup 6 0x1cde25888570faa094c39b84e904ba2b0c2d685cd0bc20a2c3b4823d0cbe02fc0724ac3800e51f239bc02702be54bc41741239a5e11c431386d70962001c2e980d9024620dc42b87d5107e214406285b51b96072c0e68c3e824713a409e813b08e21b5c22d8ac9024623043f088a504b23adc1138ac282472b24238813b027a1cdc09f800701b212c42e9933f15ba23ec3f388f311ca094c09181cd189e34246df8dcb076210c46e04c4f8fce000c00380c31022044c62781311111313e47287e70006001c8f9805100761e3401584e30a2e313a091c1170c2e129c22d8003000e178c31890750ed6009c01580c321f21e344088171024601444444add800e11c406c84b10ba6116c1238ac3039a08b41178e070786344a561c00701b212c42e982291586185c75b87fb0b6a178456e91789d6f185c08b86ab0ec2406c386823301c52b0e4008953022e03148288ac3205d2b26238813b027a1cdc00380d90962174c99f86d71592230440088fb12a6072c0ea80c51b7e372c9bc8431075e3702564c13d0276001c23880d90dae116c30b8ac9022e096475b88a5117203142da870d1b961dac11390f89d6f185c09f813d0276072c0ea85e30ebe1d9c3b586db211643e40b8822911e6239444491f325fe068427580450a1e23dca8e88e915971204115c35f061e0cea114c2290456372a564c00708e2036499f86d70fc21f9c3fd81cb03aa16d479a8dcb1e9610cc1d78f3c8e6f12c42e986d708b609bc1549519004e1cdc564861715961f843f387fb04a6072c0ea85b515ba45e42f14acb8c2e1b5c22d811704b21aac3b0901b0bc61c3407281d504662292564c00701b21b5c22d88c1100223ec4a982510396045c0628ac3205e039239bc00701b212c42e986d70e6e230440088fb12a609440629037159608bc5614737800e036436b845b0c2e1cdc3f087e70ff6094c2da85e10ed643e456e822d159134be31386d70006026c6978eb7215a212c459813f024a07346a984e30a2e3ecc6aa514da05a08f44688287025e224a856ceb71a5e1b5c001809b096242b4a3a8d4b073235441c88441087e078c6ac824111f614f445250ad9d6e34bc36b84b10ab2189c252845b039a23043f0883704b214dc45f81331146491c8a68571116e156c46183f909120734866801902be0f7c07386610ded3ade69786d70006026c0ea88c1247a1f82697c6270dae34bc75b88370faa02144254eb78dae04ec09e813f1d6e42b44608085128142b608b86d708b6185c12c85e30ebe1d9c3b586e5211643e41378171291e42b40e581e91166228c04087b50142084c04e8019116e07dc405848b07f2156c1ef50ad8962156479f90ad030a47cc934548f9106021444951f383420612856c4eb0a2e143c45e808512793ade36b8003013612c42ac94ff0fc134be36b8003013612c42ac8b42987f215c3ea952d0c6202fc116802702be20fc417825d047a0ab40b446278dae189c41b88570faa30fc42580850a7a402a61fc6d70c4e20dc42b82530faa129c22d8007267e11c44228851187e178c3b4865f1a5e072c74a8e8d07720ebc7448e8f064a10cc0724d2f88b61b5c313883710ae094c61f85e30ed2197c23888510faa54b469790511d6e34aa61fc471000e075485681cd2a6a54c46c946278dae189c61f81d511821f84a47847123e622e405f80c52a6e2292a47c07d0dae48f64598537010222fc91987b4a3e71b5c46084b1000e11c445c84e92a7611c436b87e1000e0974a9b80d7291e3a2e36b88ad1182096422d85ad047248f4386885d0ed2546432f802701c930fe31386d7094e12c40038c3f23e60e5499f84712a7a04940e58e951b263a342aa83b901b2035c27484e309be3a24112825d051206b40aa823f04861a242e6859f0d7a149474882c909f20bb417582e51d1554f636b845b0962001c46087e1117209642f187690cbe0394013815f10ba546412e953b8ba6229406c85b51b4947ce03e86d7096215646d08e95039622cc36b84b10ab2000c169847d08823a6a61fc62700fa1b5c25880bf23e6072c11687e1114a037c0f195370ab222cc61f929b08fa10fc74d553783c612c423885cd051654ce11e923984ba13a28f9c07d0dae12c40038e950ab215541d7933f08e23a3c74684330ff622e403f92330f91189e36b8627215a402c6978e95078634aa805c4b10006156404d8d349a5f08b48568007072a4cfc27481591d6e34d469783af09be34c49cf843320153ade2388007267e42b425383c329ae0ec47508eb71d5e10cc3fd89531f9e18c2856c6d7000613a40ac95331a56026c69586d7094e116c003933f08e23a34a6b83b109be3a2474790ad23e610cc19286e10ff6254c45c8fbd04a2039c8589238aa67056436b822d039a54cc45280272a5d189e36b84b1000e189ca9a84e92a320974a9b84710ba603646d28d93045e54e60e688a4aa6f14d436b800301360b4c23e8d051a5634b422081cd22c622caa9ac0270dae000c003804109c605640b381ad2a66364c69591e9012611c406b80d9051202dc12155338dae116c0e688c10fc20964073865f0ed21c3411784dd0d2b1a540aa46278006001ca99804102b21b5c25880072a6a34d46828559267e11c469780d909be189aa9ac6d70006026c1e18b8aaa671b5c25880072a6634d4682855908e2)) (q (ReplayFast.packedGroup 6 0x11c4003933f072a12c469c8ed303aa3b6c1d78ed526363b7c2e9825d01e611c425884770246001c99f8ed3044e075476d83af1daa0e5436b931b1dbe174c2e6828b0aaa13a427181ad08f22dec121821f0442167c5648ed7027e1f52079c123044e03cc21793b10e6f3b6c0ea8d38885f1b5c25894f881e71b5c00180f2844f1b5c001842f044e03ce04d80f301ea11ec337d51909d1089e36b842f096219bca7c82268cdf1b5c21788b3094e129425880030cde0e4416991010882078c4528737073e341c6a482311a711cde7678eeb046236a2337c6d7085e22cca3a8653a7ba3b941ce8d3a885f1b5c23b847908e21f8421784c98e6e13a2217c8b90fc223042588007114a174c06c80c50b6a36e2113c4b1044e3c0c264839108f210ba264cedb0dae129c25291010882078c7898db504622292217c6d70fc212c4003847708e213a445c8737114a174c06c9378844f1b5c2588007044e4cfc23b847908e23bf427487e1117210c439b85d31e25089e36b88b328ea04f69d68ee882471b5c22d84b10006001c09180dd08f211d423d855905a60e4418e84e309d206b40ac938f004e03cc01b80ef027a22cc45c8227085e13241cd8d6b0866343a264cf5908663752217cf391f0e37d426f8f60844f048c36b845b01ba11e423a847b09621564274815909c606b49c7802701e600dc077813d115a1e241b5800305a60e444598e9b1182129429b88bf0c4220dc09d813f00d218dc36a871f065622a41cc839f098a35b209ec007063a12c41c8800305a604f40ea81cd1aa2352c6a78d0908660e6449d413d800e0c742588391044e10bc09e8f39039635ba09ec433027910be68781cb1b8d089e6b581cb1e6104f64a9893b123e1e7412985e306d61d9c36c83290656137c1cd8d571a1e4e7c11680c98d12194c0644123885e089c09e81230dae12c4264847109c613a40d887370cde155410f84c7028d1cde258825d1586173414587368cdf1b5c2178227027a132409184e902b211c445c8007267e230409c84b1114a174c06c80c50b6a4de46f78dcb09be19bc09344c9844e04f436b842f1182048c25284b10ab251d44598ad703522b740b482a90562051c27188ad0c42132428b88bf1152061429b82c511063a840ba8f628ec7101410685370ec52b7636b88b30962156446084a5004e138c380862115b92b5e36b842f116612c4113813d0ab2230409184a509ca217456b862102be2b763da88bf010214dc3184ad983522b2a56bc6d70246000c04d84a5230d2b2e12e8168885f089c09e842f09c51c0610e8003000e419c020442f824606c4114812303620514113842f027a1f3c03f820500061b5c04981230962084410f88dd12ba155420587011aae34d40f690a9213e162a380c07f039a34ac27481591f66355428b8148885f048c0d88227027a1b5c2588003085e12dc0a382ab0562087c10e855501262b2456585390a7a24fc23884e90e0248aa565c63120ea355c013815f017e08b40b4823d10c52b2622d81d500fe02143e1847109d2424c380c0272a3110be09181b1044e04f436b84b1000610bc0a3821f043a155404986278c4e072c0ea8f3e8c4f35cc0e68d52885f185c09181b1044e04f426384c90c4e243c3808ac90ece1da436c89230cbe094408b84a708b60d9c3858acb0652039438f842f127e11c44a84acb804e00aca6587a0959342e4386893f0b5a11c44a885b5159623e2380c123081208a43e6462788b61454203840b0f7a08a610e8144844f048c36b845b0fc208a411388010c4e12dc26384c90ffe1fac20385148c4f05240914589810602c228ac2070e0214e4571422989c6089e00184770dae026c3f085ef2a01048e36b84b10006001c091847308ee0e4418e809b05a604f43f087f50faa1fbc3fd85eb024a080c3ec826b158603643f38721048e04ec09f822709c21ff430d822921161abc2f78ab884530da428a4227844e08a209ec13d08e617ac2c482611585162636b800308ee026c2f58473000e0364001847705a6001c239831d09620e442f785890ebe090431388ed11e637ac68583991a191d7e6ac81cd1af1189e12088f3086e10d46b44589839607540428f311e96371c21b893a827b000c23b82d30dae001c239831d09620e4445988b9027a036445285eb1b0a17bca46413d88e609842f58ac282471b5c3138d2f08e2048c2c488c10fc220dc12c8117027604f409f875f15922b2e91c8ac295931b5c460861708b612c42d685cd0bc20a2c3b3876b211643e40b88883030a13ac27d850f11791d7e36b87e1055a0acc5618737847a02fc7454589824634bc2388007267e189c22d8737027604f409f84e9094e116c2588003000e0974a8c8ac3004e00ec2d685cd03560a2c121823d09c602fc06b8ac9039607340e2875f01ca18c432b865b124a254c36d862d15961494a16855b0b3216244ae4acb89d613ec27c889f159624ca3afc4e3094e116c40087ef0ff617843af87650db618b456b852509d613ec27c87dd0fe62b2e0b98aca95af145ca16855b0b3216243ff4ac989c6129c22d8ac910021fbc3fd861704a617843b08ad90a2e06143ee817502e22b5c3554ad98a4a3cb427c830f0fe52b26271811704a2039432f901b0ed21c3449289531592145c27c8f2d061e24ca564c185113e05d40b88ad90d55) (q (ReplayFast.packedGroup 6 0x218c09781b716f93d2e41d882f107e06dc0a78d389e7f20cc092885a9dcb16542d0821504423b9479cc2e507ea02a279ac7eb0ff20b5c3f94ef5810601fc3fa4ee98496030494a4ee58b423b7e06f8eb786f60ae2750c0df05713a2e3d4812f0f611d4e3da87531149397643080370fc9392642d80370fb937ae125825504a2281a4fbc9f708ca27c26dfc1b101be104c10e82b90a3a051a6b9c105280a17fa6b6c61b033a1aa26b4c48b092225326acc53b040e162a6aac08903b9354e05580a7050a46026a0c00703c60a1ca834d2fa6261402627c4b1189d34ae25883ab071d349606f82e707d24f6a689c69f23320612687c213052207da686c433121534261f48ad69a0f137c5d04d038b7e138a627c415081e0e3a615d1010a32138c2df850095af037c1728a03868a0ae2380c0191de91b5e053918301551ab6219822d0d59132e26581488c6f156c2b1855d114622fc10a81f686d70dac23580650bc21d8431b465f82e605d4982465d87062b841d045f3829220da2f3c08501061e922d9c003000e0c6c1bb803a899325744a0853b118111f625881e10432527222dc003000e23cc0618810888b052420e821d291110be18283af16d22dac17683c3921e12ec48643af90a6215425c884081e71f343de80f30f5103de25880f70c46155207bc4d312ba244442b80f3897e2dc2077c93105ae243a076d08702250396130823e81bf037c23b80ed01ca13a2076c0df08ee11c407984b10ba603bc07b83af01da048c21b8e2127e223ca076c0df08e250441d88007267e03b40798e371a3e073c72e43af81be11c40779411076212c423b85d301da03cc7208d29039e39da113c8fd09ea222207bc0df08e203bca0883b1000e11e406c80ed01e635fc6c581cf1a0503d61f8930a81cb001c06f933f08f211dc23880ed094e116c258800304ba2b0c27195190b5a1734013803b051608f405f80d701ea549c07287f310021fbc187848104a64eba072c0f501be11dc076845b04a2039432e865f0db21da4386892512660c3c1af832881eb037c23c847708e203b422d89530ff6094c91d40ef800e037c99f847908ee11c407984b101b2174c56b88f3187e2b7471082311af9037e07986d70962000c00380df08e611ec169831d0722026c2178ae3127603bc438826b0bd6001c1d740ef81be03cc00182d30dae11ec04d84b108e60e442178ae312321fd40038159005e010407b40df81e61b5c25880030ab203bc04d80df01ea51d457140f581da1b5c00180ef013612c42ac80f301ea349406f8085044e0e44220843f03c630fc3f340dfa89603b436b800301de026c258855901e603d469287f500fe1f0c4a08e3d038e386c113845b10e2178ca3a87691c9211f448c865f078630c406f83251b16111472e43c38fea009c0b3870101ca212c05f822d229a23b207ac0ef08fa1b5c00180ef013603cc1e184b10ab203d494d8ae301da089c21184c911da16cc61f84430bce38e471b8e3309be403a2f3c1cf045a340a2d9c0ed01e60f0c36b800301de026c258855901ea4a6c571894104a6116c3fa8027017e039432f8769099223b421182270e1a16cc1178e3924323462264c003000e0f0c07a80ef00821b5c04d84c901e612c42ac929b15c603b44a08539127e1fd408b82530c2e009c11384a508b6097427186211096080c8a680bf088e039411f865f04de0a1c153816d1125132607680f31c1a073c68a43c3844e03b407984b10722110421f81e3187e23ec29e88ec81eb1b5c00180ef01360f0c258855901e603d45018ae30fea246401584e324621e5a07ac47d01df12c436b855901da03cc00182d301de38cc72481cf01ea346a077c4b108ea0e4400182d30dae156407984c901ea2b8c48c893b064a03bc07bc3c3186103be0038475063a03cc25880f701de313a1e1c0ed01e630440e78c2a81eb0f0c07a44c9800e11d418e84b10dae156407680f31c6e39740e784e309d2347c0d683c3271d089e25886d70ab203b407980031c4238b40e78d170786026c07ac0f50cdd03b626480ed044d132607986d70962000c003847308ee11ec169831d11720e44459809b15c6179c2f983af8e822b0c06c40ed81e61b5c2588003000e0ebc2ac88b3099211d4169831d11720e4457180ed01ea313ea13874089931b5c1d788b3096215640798003013613246278d07140610fc5714d07875e11f2627c6d70006026c45984b10ab2078c23e80f30006280c2208ae289931b5c00183af013622cc258855901e622942648a0315c610fc2208c3fa98e2b72571d2b71c8a399c1cf8d2095bb39049f88d8e89931b5c45287e1118203cc2588007117203642e980c50b6a363a1d7c0f30dae12c4003847108f2132445283af01b2174c116822f1b1d132636b84790fc211c42644ad78962001c06c85d30e812b2685a80e287871b5c001935c875f22943f088c10962001c45c80d90ba603142da8dca824710dc11988f281e7048c11380f3075e0f0c5cf81cd17210ebe079847108f211dc003933f072a048c1138b7b0dae129c25884e309d206b456481cb039a4ec469e855507720ebc69d8d3f15ae54640138add086610c46838d4901b2434410f859f2a5a04fc6a04add8ff618c44a94ad7800e09740b390d301b230546a48d07064a136c8134ac981e611dc091822709d2) (ReplayFast.packedGroup 6 0x86c10f883704421ea407081f905620ad42cd85991d420ddc1b9837506ba1e04420885309ce5404204819f02d201f401390a28b33167c2cd85990436087c41b80e101be085411080a90ade0ae442c94fd1092000c1be837b10a6140416782e5108213b481b91870deb07345f7459f843e21242cd8599043620dc07080df0006001c10a8221056a0aaca8094fd013202a42b7859f05720de418d8845059e0b9442083c7206e461c1c581cd10a20c3c5ec45a1847a08fc2e580bf0b5a5494428459f90a61e04424800710b2140427681851066017402593591929165625b87a9023220ec15882ab09d614742828853227a4164052861b06f6042c3c0823d033e4a3441f908b25f9126675083338442085420880a881c3087c11083330f5203842d080df05720d741bb849906e6102442044998666087c3c0821b106e08843d480e103f20ac415a837510a6067c273816909c6009c2a590a30106212a199c0e10b2a167c2d080030436085411081f905620ad424c8ea106ba0ddc1b983750666178c7ac94a70131178e72e878b118e23640cd8409097a2dc409281cb10c2428c01381688937072c5b8449981be228c15c837306ea22a445e84bd2a2912565bb8b63206e07b4463433381c20ddc1ae82210bc503862ca859f0b4214d406f84b1043e086c10a822103f20aac0708493092a0ae437a8333106e212424684870902216442788510c1e499c2df85ad107e156442b82470716177c1fa8765225a191c1e4807d01610cce2d080df01c20ae424d84990926165429a84b1043608540fc82ab0666228c458848d090e120446188b71172183c93385bf0b5a22942ac88c104e209341c585df07ea1dac17290f906f6066c3c443338556088410a821b0b3e165407082b11dbe12341994edf9cba000c46681b71eb223a4049823d01a20334496848510350cce2cf8215043e165407085a101be0ae40fc822104361bd472e8497092a001c15882b509023b7c1bd902f1e960c6c0cd807d214602c4013864902d218bc03380450666012c82c8f3f16d93b7e0708481090e08542cf85950b420aac110821b05ca48e476f8f58a47312c446a88df11a6183c1fa85bf24570e2c2ac502f8f161e8c3ce81b724ce1e323b3c90506f61e5237ac003000e1edc3da87a90f82123424087d10f92499c3b340e18442038437a877b0f820d942f1c5e30f7d3d667ac8e5c8bc7088410f87a904361ed410a87b70b3e14d415882ab0bc6000c00385e5047e1d9e81794b88bc71dec0cd811b03f20ac415a87cf0c2e094c235944b0f5a05a401385e30ece1dac31790f900ca09e402290590f611bd637a80e10b3e1684001821b04423d2c04c83c50a965244185519991aa22e40db88f2a15304fc5b64f4b8b2a167c2d0821f043608540fc82b12332152c7a5883b106e212c7ac808316693d2e72e90a91eb23d2c4688083167e04fc59750a99cba037c3c488b1215222cc1b2819b1662101404080b30fc2192407f862f25994666a488ea09eb33d2c0f6918316ed3d2e5b181cb16611bd62ca859f0b42000c10f821b042a1bd416883c51eb23d2a813c13f16cd3d2e1728f4b23322d9c5d98ba71756409c1eb83f5109d466685491472306072c41d813f167d451e00c8b6aa153228c41b951503da04fc5bb4f4b85ca2df45c08b631662072c1fa94708deb0b942ca859f043e086c10a8f4b0dea42a48a3883b206e54548c381cb23062cc28c3cba505da2e9a8c1c1cb03da2d12854c8a3106e397481b914d21522e1a8a6c13f16fe0bb45c051479cba40dc0e58b3f21a704fc598503796d64e6c5b446f58b3e087c10d8215118e210445486f511c240be0db8e5c8deb086c2d082b1055608f411f85e50b5a02fc454853501be12c42ac89110792094c1c0844d1216118437a84389e9716542d0821b042a088476f4f39a05e075a772c231045a2e8a76fc00301320edc79c469d9092210416b884e81c316542cf85a10006086c10a822101c202641db83c527ce3ce2070c59f0b42037c10f82211dca3b7c7ac80e10f521a742a58f869cbb409c5b3469d9dbe1ef406f87c305720df43e587bf097a0b145dd40e18b423b9476f853501be12c410d8215044207e415882b505563d2c0ac8169006e465c0139037047e42b42a5839108ae02fc3a98ef5216a02c4322901b0d3a03843f38e5d048e0762070c25101c142d62028409120d1d4e3f08753116542b606f8f86a06f037c2f28f8789c60df415c4f4b9dca16842cf8edf1eb20b942ca80df0962087c10d821504420ac41558f871e9608f422691850a96173415c861306fa029408590590a093d2e15582b1042a086c10f859f0b2a16847728edf05ca3d647c384b11e9611348c2854b0ba53e1e11f9037114620dc4528f87204e424c09f90a983da2faa849cb7b045e2e3a81bd0371076210441f81b720a32e949ce8ba6a06f40dc43188c5024a2d9c5bb81ed16c540de7c3812510c240be0db902796fa04fc5d64f8796ca502c5b34f4b81be087c10d8215056203ec7a587e10faa1f943f387d9036e04945b34f4b8232168476f821f0436085411081f91bd63d2c03f8081114620dc45888a511522174459819504e210241b0854b1182185c23786b29e972cbc7a588a5165a2ccc1168b349eb3000c8a34f4b9e963cfc82c805101493d2e7a5812510c2))))) (q (q (q (ReplayFast.packedGroup 6 0x171c915555f80322e52aaec37306f6016aaadc343063555661d982ccaaaf4d94838825f01fd53ce26d94f2aaab037c17392a9245e0ae2834c37720d1554e94c8509034e4bdaaa8c2bf057a2f1236fc3990dbd3f5e26e8fd6a0c3112c1c946ed8dda0a4c06a403f807e13a48309502aa9f0c1c273554d886a10dc77c554b89520d52aa4c10107a602aa18fc023063d0fb61f69547872655161c79385a55211c493e82b8a47f091c0db923f0d4608d2920c195049e0a9a061c0c301c5452e00f9384a08f096c8a5435f8c2e0d7c823465980fe0944920865901c51aee2df90488a870e6493d81cd05921afc35d86990e3a06ec2b08542a7df105c9f753eb839e4fac8b250d58dc21a1486a554385520acc0c1554185f2476a995c3ab265541a602a9068a19b07340af90cca337160c8cd553f841e07dca9ec2a903bd54ee17282f7057154de37887728b9303840f9857c8887110c2e482b906f21402a9ac2e7014e02e41855531969254be0e68b5caa4f2d4c1768b58a6ff4dfc04c551d85660ad40ef550f96de07345f05507a3a2150aa7cc3f107de3dbaa65d18f012949c620980948ba306949384475aa0603ec23a85d0a6f312249bc535989124d62a63c1b10422090aa53c08108d202d2905d0c50052482aa4ec6050a050cf61b0833ca75f14ec9d7548d8c2a091c2db903c828712ec0a19512a767430c25e93b2a5f7124402784f528111a4680f869102f91c9e97d804f04fe1c9a924c35324920d629c8c27b091e04227fac1ff081202ca611c2950c1d30866108c23184d0eb61d682cd071a129c25282e125360b4c1c8948d000214c4297831d27223fd427e948f89c64a942734ff5894e0b849c883551fea48c403d8503055a183a7fac05926164b7a090cff50242087c88c911ca91b0c241664aa3954633b2a44c40f0571494e1429252a87f50fc6be547d86de1024102807f2145509e015807f15e542ee94690bb24cd0a8e31c862f0c8e1c1c15180b2a823087c121540b8a560edc1c75405891a0d8438543698c2a13bc1b4905ea08710041629042a7bb0c0416842f389720bcc98153af840e163a9d6c54b0b553d5618d84529e2b3c547aa822f1dc14e7e15485ed0c2142f624190bca73b167415c539b84ea041a9bcc55d0bfd28362a585a693034de44c0808114194de6042807f13092a4e158946a938b011c4e0c19100cd118e23189c5137e11744e049c588be11944e2446388d211b42318a929ab3100c6ac4323822a0d9402483228d870e0c23f92ca8647123c84c42f186461b0c1785365a0de41aa9aac25f26a94d7620f82210b4d4d662b185fe8a230da4288433d890e0cf2966c11908161c2a95bc2d707bd49a62b79118a4cf0dc4a874589840a162285cd0b90c8948f6041923b86de081485150b98ec242e291cc08b017947fe25a85c3260144ce0bc817519791bb612d82870485178e28b85008b770c6c18e904d059d167e1bb94ca8b2b10c426f822f22660e1c3708fbd0dda16ec0ab41418ac6225a070c14101be0384199c41b06e60ae2070c21b042a0ccc45182210f6e05042ca80e101be000c10f81f905620ad4a8090ff05720d741bb837509a2178a199c1410b2a038406f8003043e086c10a822106660ae41ae837706e60dd42cf84d1059e47fc3c488bd247212f4454523983362e1c35b812f110547fe06f80032a0202641e383f1015146de3da87cb0f7a12f4a7e50a59d8a073474950a1833a065443d502f912224bc27789349eb332fc0db82269e97001c812892d233232fa3d7c003000e1eba745c8cd025e224224cce8b0f6d05060a084989dbf091c12988fa9ba313ec0c247278e4e04220a0c21f0952165407080df0006001c10d81411162374417288a91dbe0df445e84d106360b3c45684bd17762f245ea82c528e20c3c45991b711713b7e110821b02821ed46e888a908120854451835d0b2a07e43c4876b0336416402290a09ba3088410d8141042a228c254835d0b2a038415a82ab06f60de43c488bd03361dac0c286b70a0212dc2d1856f01511dae3c488b1000e220c02e812f00962c5235bc2b5055641640c2804509d647fa33fc51d09a115966448fdf1951050610a82210152038410d82210006540404c83950952087c155858107a61dac0a085f70ade3b7c2d186131766147489e8dd10aca0bac35b8ba482831654070821504420ad415581410cfe22842cc81849dbf086c11080030952038410a82b1055615bc2d18613096e14743b2913d20b20294085837b008a08f475d8027175e06dc47b91ad0f192ebe46c91ad0f151dae07086f509521654155816b025e1dac2b785a30eca184a3b5c2150282237a3b2c51d0a091bd63b28b7c8cff237c15882ab1cba1d940db812f11fa228411e9059021602920a0c0e12a0201f42ca8215044207e415a82ab0cfe53f472e8765027e050454c8b7516ca07243b593650de91dae275818502ea1ec444390a50c8e02ba3b2cb8b039a2d8a33fc61501c2165410a822103f20ad415584b70b32061437a8765112223343e08279031e04bc08c8b7d1716072433f476589ea13b428f889a8b331474280459581c2087c10d821504420ad415588370b320ccc2d18765109212642ca81850c2620cc42c84f50deb2dcc37a8bae8ecb0ccc2cc821f01c23a842cfc4a906e60dd426885a28b33) (ReplayFast.packedGroup 6 0x22ac4718215232216ac0a688430be206b40d38869111a04940a78b648be308542f8414d83620532283c7990a0e1044a4347998a0e107c208949b0b49141e2a68999000a43fc20d841f082e10442c9859b1312141a3c7c4e104da43f42fa803f27021814a60450780121294270800505820aec15f85070bea1144136804101b2239c918868115c604f40af815b18a61fa447187bb114e51f43c746818fee1f1448d88b5284e1e62283c2c1094a0afc25785d508a602fc92d83f7057a17b4a5a899b0a0e542caa5450789c20014473800905820aec284852503664e0402e90fd0a0e2194340813d12721fdc3e2891b116a11b432c4681849200140048681029e20d43ef8885112a080ca5348e7aa02217a283c507153d219643288e311ce23fc47588ef0f1e00b4329499b8362149412181f52045266604b854d84ce153204bc09701be000c4c290ff057117c60fa85f0932f230c458880b130e220a4cacf3f024a201c440886f130f09fc97d4985812e03844c684e10006261c4c28ea10822105c20f841b0f6a1eb43d482e705a2262c3de498581be261415c498b824a40da4c2c41101c226140568411131315c40544987812e03844c684b10006261c4c589891d42105c20d8593071e0b9c16889952a0222cc4548ae3229a2eec9de8bde932b000c16888371096210404185a3108926264c385731311264e03f80811165264605680a49317025c06f898b083e0ae24c5c0970f6a262ca80498981c2037c258898924b5263e169813c931b06c40a3498b930e037c4c4c593057117c62f88242930f038492285a9130b521c2d2465386c21854246865292ff06540c78a048b1310142c4497d831e45da4bdc01916c525be0928b2f12f626f4041896e92f70214a6f4979967e434c597496b95ee2c1c09f8af892cf0d9c232904292cb046c08c896712ca049454c4703805a11941b3923d0e3e25fc36a861509121c0a301c9cb12fa2754301896a8d67185481e465d880210244bd42218a964cf210fc41f044216a20a6c21f0299194e23284010e0e1b6438f4603805a48f22e2c13f173515b65c4813f17cd150638785408ad7399472383991cdd151e5de8b41073e2fba09ec653027a3c0a04bc097096a149c2b5856d0a8d16f66a88d570732352a2d1c2c5166d151e91480a88a7f0e0c250cd211ade07346a8449f84fa180a231c27d203e54dc1ed43a1824a2b8a0ebcc31276e314204bc0970b4a151c25a40978bae160415a82b103f2088410d821f042a149427084eb096a151ca5985a3094a0fdc20884170bea171416685ad0b7a14c42e180970742118c0eb8a4f13b2294c52b8a61148e296452f824904e206541b3845f058a11fc1c18ae10d65075e25081d714ea29dc53f8a79133e127c53e44a193ea28044fd89eb13fe25fc24fc367058a020c32e41d7832a049424f81d715122a0c5478a8d150e0e0c1628e4483af06dc1388acf1c6638f491f81d7073e02fc03e807f2a06272224fc9ab135a268c4d781b7058a38ca231c119133e26544bf89a3024a06dc56643a188c614fc24f83a10942158c56a8aec894304644bc8999133a04941c18ad08743093c244861509420654820898114da299c534899706ce0b1404183a09303185413b92132985128630a84a10c021ddc3bc90f9031a26044c1c98308be11944fc498393e611744f749818c2a1c2ca02836713da49444e644a184ee09f44ed449f891218544c186010eee127c4c089d713a6117c1b3870a893f046424f84a11312263c4c882c5137126060ca8489130618043bc861521f209244c0898a930709dc13e8a429303122430092ef0ee514fe30a8981032a14fc52d8a551326292c241845f06ce046413b82490d65260630a89df13e227dc4be89fd04fa0d9c08c90bc8a7f093c0ca81250a7e29ac53d899b04ee120c08c948c8a7f185413e853f15162a144d0848308be0d9c08c86b28a7f06dc7198e3d1c720e641c2921d0a7d118e30a846314e2294454889a71502279c08c8083032a04940eb44638c2a12242318a45149227444c6827d0492065408c903c88c7118c4f089dd13ca26d44f44463849e0654092898308c629bc4c089a4930729cc4d4898182324102231c489070639a4568856314ca09dca464097937626c42318097136626046f581171306261c51e95111445260e30a8489136e0d9c4c1870525d226124ddca1d1426290451f8a35144a28b451d81b707060b1478c49b1936226ce50a8a27141228a450f89b5145526c630a89b1130e28dc5188a3d141e046423283670906425c2c449b18c2a12244db8367136201f44d9898386ce185416284651372260c50d8119074126e6244861504fa158c572905e9363535401389b0936f28bc5198a171442282c4dac3830ac606dc79d49b1891218541b389b1136728644c28a3904fa158c08c845f20bd26c61b38ab90e3e11949e54097936226d44d980971376118c4dc89b704fa0d9c55c95698c2a12242b1905e8a9b086c2a681deaacf0a0c2ff51cb86660c6a885c40f0822514a39dc1d5221604fc8e5873a85eb0d1c17a82e2aacb2e541618b6516f62e6c0a48305027e558e1768840a84b14a4a125561802a2c5a1f6c52f07d952de1d994b6a25b0cfc8965421a8422e72916c0e9245947468e8910aa417065c905524b8076492c01e522b8a56)) (q (ReplayFast.packedGroup 6 0x2014412819d298523be2d6855b11d6122405390490006001c4648811049609dc2ff8771203648cc03e80e308da205a457c8a70b8e4124053894d105a23f449a848b04ea092c06088af093a4a5403e9232915f171c47e80c104ea253424581050cce1bc42ad82dd07bd125e24b894d105a23f449a8915091609d406082d707f604142f7c3df0de2199a24bc49711d617bc47088af102523ae41088f1115f030446445ef8006001c1fd88af1022206c13b82d70bde17fa457c3fb1192559c060877311d21bc495b487381a221ca24bc493092e122424688af1211239e1fd82d706c2505435848e3902e24a4464cd69050635ca45dc853121a21ec4c588bc916b40bc8d984f509e2256a457c92b103624d41fd905c914f412407084b10b9e15fc14288a709d10186030837706f61d9c4098915130e222a1d0c859128a22041d088c291570d2415c48a784ba4d3ca8c487384be08f222dc46b08da2002062c45b018a0304411483d8f3e12e43d0421b8c3618644ab40098a5217942a98009287a086c1ba84b51073037c41e45db8c02485c2448820843750f4a129449035a14a42f285530436002413182431072411c144887306fa0a2c44284b50a12037c2ed4653896a194c0b4489582d2217c329c8451092212c4208859004e194a41cc5e50a52173c3038609111a167428f8838911b149425485a8910b0a5414385ce90e714a42f28553284a086ca24826310e6001c0019519007635540524879a29a40da439c529001212d2436c28901a6044a434c4f1009631c2432c12f09e2329a42fc115023625a2426c28503ed210e10490c30e62192c059482b852e017a40fcb15164604fc5894819962a2e2419b8b80902b1ff479a87eb0fba1fcc27884bd1eed1d660238cf08607200c3ee89870fe50026a1294490a5217942a9821b057e0af415d82c110861d6418180090ba6173c22984a5094e16a42718605074b06b42924303a9220c0a004d449108600241449458801314a42f294250aa600241d247f78922501c2fe47f180323732318c0191bb90e96a419233014900262f294252892210c13185350b5a08f481682ad051605a4013807d102a0454052808900120e944a18961124e18542488966874b18c43fb83a50fe1205640f882b103220541d2c401058a0e923acc5290bca154ca1e85170b3a1d6416082bd109a173c8a783f5285a02aa426d449287a1794a1282630a52154c10d81ad048616743ac8289208e0b0415e83f50155211e83384d090875094a2482630a5217942a9821b09c61cf62f28529035a434412185d30b9e182430384470bb612a428f85a88bb74e74292430388360c0a1d2c467074a1cf42ed483da92e0ae2231c56308c520e615c80df096920c612d902c8fdb2da45dd813f16fd1fa697a840b0fc7427c05843b188820ec41c647df845a073486f8fda8fb70b3c3ebc41505a51f16189831a83af075c0e781cd18211eee2b892648d070ccc17344f789aa4f540bb84f70d051eae35e8ffb22b11e0e2978392862742548ed837329ad0b1e19282c706251c0e25e93b48d03068c14681848c431794167944929de138a301c2c10a5e12d22f8ce67039e38e22f7c7730de20f7a2d2c6e50c85127e2b1849e8b47168c50882491499168e12b8253049a281a2cdc3190636009422a4589a1721622283c53d010a41d2257c4af0a0e119c23489c28a0f12bc4df846f152912be232846b08da271a216c2390b9d08560289188829b546c39040098fda18c44894005829a15344cc8005085a43fc20f841109c2002410a81b300f201ec020950b2a050856216841f08362664002854d21fe105c28384e1001200f42f890fd0d0217bc2cd84af0429166e16082bb0e0618843dd85351072211c57181cb0b45085610a85a50a6a1eec41c87ab0fae081497844af8836105c20f800521fe002401e90fd0bde1a042f8841107ee129413082c1057612bc2c9859b0bea2ae42e0857f050a090c3dd818b1072211c30188308e071eec41c883d0f561f5c0fd92f08c071e0c38186028f770aec15e8799a06e45345dd45f1800a002401e82bb057a026487e87e90bdf001404c88ab10d225bc421447b82361c2a216c2b90bd6266400484e10576001415c847b00820b0423b854d013611cc0a682bd060610b42f78843109a211c41887c50fae02140178c18885b0024002804105820aec15f88ab116a22bc42f87e3117610041b382c5005e373c5558c5518ae10b48eb45ef9332001415d82c108ee153415c847b013611cc15e8303057e13842f7887310d21f7c43c87db010a356c6ae84311ac517be4cc800909c20afc15d8005057211ec02082c108ee141c11285d7024a17bc48d87f7005e30cc61782b7185917be15c847b13320b04002854d024a0aec23b809b0bde2b8a283c5070f32266415d82c10a0e11dc2f885ab042a1eec5dd44778a9611dc1e345f1829a17c44cc82bd0576153427087e9a06e1f143ef8125116a0b1445747df90e60b1443647c5909a0b1442347bb8a0e1eec15c85f10a9a2664004847308f61f1406c85eb05820aec15e82bf1b0a0bb44b947c5917623d40db88d68f7726642f8862185760af482845f193320af415d85070606153447188ab0be223240db87bb0c42210ca7e90270de91eee28387998bde0ae22f8c999057a0aec28383030a9a) (q (ReplayFast.packedGroup 6 0x72c0dd86970c8252840434771a19a0024765470189620e3c7c48d0709620e3c75c84230032404c7b946fd89621754227866504ee01842d686b51b461bf40b988c90dae228237ec4b10baa113c0308da30cca09dc6b480070b5a321437e939b0cd61ddcab386d700be22841a781751c011bf646488fc8d6b35a411688fd0506559c36b8777111219ac02681088ccb01845d0461d815612c430e85d50846173c23d839504ee01842d686d7014e084c20c81f7141a10e413786650d6a1c0411688fd111205d40b987f68d6b175c5bd8e1d0fbe179476546659ad204544648105129a228447e895f0cca199c331861907fa1a8c31686f107b60e1c37386990376091c10386a9046e162c0b681cd1c3918760308d528b8f070c0e286b288f70794055443981be543213bc277103a20b430a8821091201842588003000e16b436b80ab014e20240f2821308320a0442685cf0baa20445068423104e15741fe93790ee61de431686f107b610e474b8edd02ea053c7a2880709c2140a21cc3870dce1a640dd8207048e162c56a81cd21f238740b68e2e84ef0184258843904ee354c2ea443980c212c46a985ce84ef20844168003000e16b42e3881104ee10e4413855d26f21dcc3168d591016029c13382190bca077a21cc061014e0a7e2f2935c80c312c400180070b5a156c2bf9049114e018414f8821105a122430a861d103a0fe421c85c7102209dc2ff877711d6037c15c881706ba0ddc232847b0efd10e61fc882d091212c42d685d510460984142823d08ba0e0c05f843925921bf230ec29f105a20842448061114e4124258857f0ab6037c003854b082e18742ea878304c20a1411e83cb01ae022c053461d882e152c30a854d1016037c00180070b5a171c40883330572205c1678277048e0dd41bb93630bfe20943bf807d0ee21de40cf811b203643e486382050fa6022c3d3429f80c2229c824855b01be12cc2d6829f014e107c47f86b50c3a0ccc15c837506d2246c4a2905b017e232248dc0a7083e03849d684d11227068c0a2461d8ab612c42bf9049114e0a7c14680a7083e23fc35a80df000e16b42ea878304c208f405f80d71192187247fc0df06ba0ae235ac4b10afe4124070829f051a0454453855b0b5a1ad42ea8261047a52d405f88c9129a25544ad88e387f2117430d86c28d6b12c41ca838f20920a7c053841f1ad2045403088a70ab6037c2d685c705720dd41b48453017e2324471894d11fa256c23283f904ea186c8e9436986820d0c0c3429f80c2412445380df053e17a4053841f24520ccc15c83751526134214fcd6900c2229c82480e1096215fc2ad80070b5a22bc14f83690b8e0a1411e8243017e035c053818b0d6a23244aa88a110b209fca6381af020a256c02c87a30cca19a41ad804706e21bec317830d00ca10ec013845d15b625121b4c29f2092229c03088af01c2156c06f8003000e0ccc17388eb05720dd41bb82cf00b20d6c224847706d223d683384e691df11a423287ee86d335a408a883f10b2213c41988411096214c422827507f611941b4429f80c2001c35a9049114e22bc14f805906ee037c15c88eb883e029a457d49d06ea145c00246b580c2412406f86828c3b25142a584c581160f2a14fd049114e018414f813901c2037c003835b06b2472c25484d10b564eb4004449780060b3c4948915128a0c0e1628798853f0dd400284c505ce0d62030d049114e153407084b10afe156c06f80070b5a418c14f85d5204a0984142823d017e029c20f82b9092e142402f8061132e04546b488c9126a228465f827f009e0414331866b06062164101861d09c222044ca8ab12481187610189351142013c13f8509116a22bc0e28c948607142414282430316494ca638881116a093c55a830319290186003805f0a120a14121902520c6208c410882d1036202c23f880900c232fc14084f5100a494ca6381af100e20943bf824f0236012c6ed81c31929125e003811d296a016c94c818680c3206c416835d0316202414084f50bfe1dd4317908b00c245dc3bf40618366018430e8824853f12c42bf81f5053d0c0e0e186a8853f229c2e390490a9a0384258857f0ab616b424b829f022a35a435a88eb0c2a0a0cab38777207619ac08480452aa6061c181899704da090c0c588ef130e23a4a61884891df2224a61883291d7156c00388fd126a230c401885904ea091c1368203115e1384a5a88811142017c4ca804f029e322a457c935022a4a644ad8d6d0cc60424022804f030e228235ac29f114e412407084b10afe001c2d688af11fa24d4401826d0486531c0d481a3253222d444088a100be013c35a48af9ad212c42bf80e10ab60a0cab387750eee422c3358109008a4be4181826d0486531c0c581af116a052425b850f0f3e0124497429fa092229c2a680e1096215fc2ad8003000e16b44088821105a1f4c40d880b04ee122413685ff048640ec14f8805298e06a40d181af2532201c02f88b510121dfc02586b5829e32da14fc18b0c2a09dca61811b15360a7c3bf81b31049125e258857f2092029c45385c70a9a156c00180070b5a037408b8497115e1854475848911de23d440882770bfe40ec91986b5013523d62ad85ad0506559c060877711d219ac4c3810911120114aa981868d6b107c070854b275a023435a84c51016) (ReplayFast.packedGroup 6 0x1c2c319862d0ed20a6c413923710150a6e082829b04ea4f0c2ef46f188ce11ac48c449d8952037c2588007093a114c06a808b29020f2a24ec4a901be12c4003849d011a15543e283c6893b12a406f8003000e0f24983831a849701842e585bf01560a44053821303ee15c4302882d0f4e054c1c091730892490c125849d0de21f4c400848b0ffe0f6c3728745246e2a943f046f1814e022ca74449d81be000c00383fd07f61ffc487808b06f6492c07c424ba5520d74440824b114e122c0608275020a199c37883db093a4a5403e94e8914f045c1ae8827105218641fe846f2596121c40d837506e60ddc1ad8817104a204c3bf8045097200ac8d64881822e203c47c88fb091618641fe846f259520b6030855b0156343c0534821834a060a3d3c7a70155201e29b92ce9007001c0c28187034a016a3fbd135189e44023d3d1110f4d1f7e0ba85c48f4f018414880df096207dc0538571057202e420e94cd08320b9c3c1c47d088a1c3e2ab86fd89a61a3621c863faa0220da21cc4b10aae000c168843915c640dc483443992f212c42ab800305a210e4a8088a8887312c42ab8e5d0f32072c45988bf073e0e6c25f8f988713000c168813d120e22cc4259037276239720a9c0df02a610e415c415380c202ac14880a7042607dc2b8860502a60a7c332863f02890a7e5bd8149109e09de2e28b6482a7208414881f70ab615c44a48277112e09fc1ae8619022a0e241218145048a213c10581530d5e18bc332829f298227143cd466589a60de4267464182e605dc75e463f8566531c2e3c1a909cd0e2644b92a91042001c1c481af0f360164023934b16290e2644b8523053f213c4a48947099e12ec5f38175170d09de1ae8007030e1a040c281a5034e0114aae884f03161e6c4a38909041618fc2038019028505be13b816f193909de0b981771d25070e5bd8ed9195d05be0ba8cc682c712c413281dd1f82077a0a9c18f033a225c6e88946810f001c12d8d5529b10186043827702c6253414181531ad2018425885ad0dae02ac0538897042621342e788f1045a053c08288750cd613843bb894709de1802043c27702c62534141808702a635a403084b116f607b446980a7042621342e78389038622dc0b780191c45070e10981f705522134478953f1aaa07742a887f900fa24dc2348ee882df01840b18153010e2dec0f688d3014e084c0fb82ad096221342e786d7112e09dc4a682831ad216b40b781cd09c2251c28185e509de3c2a0b1c08702a609dc03084b10b5a190405586d7014e084c42681f70b9e175413782a9055a1bf414f816282df2dec0b78131028a20ba0b7c1c30c2a0454127818d0b8e1aa40bc91b082c7029c1c48b7b1ad212c43b8870f1aaa1ad41238783017e4ae4957808b004e05142ab856b02de19940c681630d1a40ec3318109250e01140bc954f242e1e8a0b7c56b09c2425401b84cf0a060c140b7866b0eee1e9c24b88588f4f157430084ef12ad15ae450855d113905be0848115250e05e40b787a30f2e171c2b54783820a448411b470f8ee2001c06a870f0182200c2ae87fe8ee323f42ae88f88e1f36ac1eb8dae8dfb018405580a7042612c442685cf0bca1bf2380d4470d511bf603080ab0dae021c387855d1142029c109884d11fa1864258838f0b9e533450681f7055a09bc3208277022a16b4a9f86fd0d6a0514045824710b21c04401470f80c212c41c780ab014e084c42685cf299a28340fb82ad04de1b5c043864104ee04542d688f912be227430a85e52a7e1bf435a81450116091c42a87ff0e03063ca6180c1288d190603084b10156029c109884d0b9e179403080ab014e084c0fb82ad04de213436b8153010e09dc6b4811526ba54fc35a81450e0218542ae88f9113a215411686408e03045447e88a112be216411686190c83063c8ea94c288f711ec0e581cd1acd11ee7298d1c82a7021c0a9847b07ae19045d546b59186157445f46419722018413b808702a611ec05586b52a7e029c10981f7096221346b486d7055a19042d69173071e1bf4045814516fa045438088fd100603045a747018aba23e444e8855117e05d40b689808dfb12c4a74838e8d6b018405380ab0426213425892748ccb22042ae887c8c8312c42e783d7083e28341c78baa8c3b15742b088de8bdf257c2b188da88f7029c1c48ba6887312c421c41538962054c21cc0a70172106420f847d116e06ee2ab950082a7054c0dd894d04ee35a42d6889708720a0c6578c9d02ea501c90b443984ee013444b41bb81be001c0a9805f00b20ddc15c415380c21b5a081c37d0a01021e0308087014e0e2479480191d2d021e0308d5308f612c42e785d70baa187403080030dfa1c04043810303761a4c38785e51f2a459c1698f5a82071bf403080871cbe18740e680091f29021e030861d0962175433286fd0e02108c13b8d6901be12cc00385ad0d6a021c82d80d502061a5c0dd81c102a610e469391031cea155c00c8e5505ce0ccc83144398382000c04c80191caa0e26173841d0871054e6b484b10baa108c0818697037e09d40dd82470d12341c0e181cb039a0e240748009022a2bbc633815f02a600540b6912526210e260048d7682073fec1c48387002a00641fc85ef0205021e2d6806104ee199430e86b5000e38746d180d501ba1dc462080e91a6e)))) (q (q (ReplayFast.packedGroup 6 0x4b6c195cd03129d0a9608d835d0962108c23f845f07261c1c36c942908be12a41ae80df25b621ec0b4802706560ca4161830f078e24bc49e8373058a2432150c1a501c2086c0308297285a1194275835d0f361e7c3d083fd09c61e4c2df879d08fe117c15087310a221cd428682a50f0e12e482c91930ece011411542a181c21e841fe821b06ba1c2c96682a10ef6084c10e86650c661e02232c37d08c91a862f281a501c212c4a3b85548d37042c0c141a580c250b40d286a1052e147434d8703048617a42714703834206a43b283730cfd07663c587890f1a091c0ec44c79196248447284c711591a6e030942d0d360692363c51d099e13340d183730ec91a8628e84a90b4e44f4267846106e6068c282469b8a3a139a232c37708ca0144282458f83b20c8e3f2832311b9076613881d9036e1a6c35082348a27233449788e91162131e30d835f84e248fa0d2c061285a14640d241ef890e0d7a0f5c84f109221143ea882f090e475a0d2c061052e07dc0f5926f22e602fc25485a9285a4aa41ae85ad0436069423281ef11b2255c3cf856107fa046c263919325fe24bc43d8487124254948eb894f019e1ff2263c4a90b52255c282889b06e624340a48853025e12fc76041ef88ca12a42d481f709d607bc46d87a10496141444e837309ce243c26388550352051a263c19f025e07f4381446586ee208428241ef895216a40f784bb08ca05241d7446586e60f66282824ba5fe139a0f7c4a90b52086c0fb84eb06ba000c0f7878b02364a34395908b0c5a092c2828373059e232c46383d90416052441d43d987fa037c2c7858d0a6a0f1c4688465058a1c1c1ec8f4e84970ff40c1954325fe068c430883b0416544c2c7853503be228c0928e6307ae39420f7c3fd0402158467a8ec11e1216340b9874d21164a3428987870316060a0d2c21b11a625240d28149109d0696100894709d60d7425d819d0a260694282889706e604bc3818908834b1ca43b0873300c249bc14b818325fe069443a879b03de23c413892f283df01842d685c1019a252c38687f883d712a42d48061052e07dca1684eb020201141a4849d028e090c12284a302d64a2c02884c503d6252442789470bc21e6a0f5c21b098e092c46d89570f421b1c08d819d03fa001c18d87050d5e09c40f581ef16f647147464705a1164b6a363c931000e42ec18d89230d8e2dec74b8eb11b46137c187822d02ae40ac06546c7823606740fe813f1c7e499c330c1e92589092e1ae863304961784497463384161e2c3cf8561097606745758ec120323d02125c0070636092c2f089208497046c24383fd06ba037c2d6822b0c6616fc22983810cc2158446c824b11b919861fe92cb07b611ac37289590e8a544a319c94f0bc312ec85d44c784360d742d688551092214c3c083fd090e046c422824b10ae08ac2df8850845708ac22f911e898b042c03044a38692001c02e837d0a0912761a4800702fe01bc02e44618a3a1b1a191d29108de2b22189c1a30309092e235861b235e1782103c2071012012c3bf4207809e01243c3415393221ea206ec0e1098e2632061c2d700962c72043c00700b20ddc02f4061905a1e9c95484a906ba054c03080df096216b405580a70522084c0fb86050ae203741c983130ba6092c04386170aaa030c41189511172045424583fd246e081c29c874f0ede1c2c3fd8467098a24ea061c4a906ba001c23f84610646030c1fe83f90de21274aae837b0cae061c3d08663250e2272061c11508c211fc30b80df09461c1436186610c5a127491b88b3079601f404587e104b2030a24ec46101be24fc45f83cb04a601f404580c30ffd0c8e413880b07fa094c91b853921f50c4e003831d052216b42e0831306ea0ddc1ad805923e6139a189c00701b60c741ae80031006017c189837d06f2138401e8323104624b4485879d123e21dc16b8049005a300a191c00700be18cc1918827102e204c40d877f0c32117c08d88e686471bc424e861911f203bc0638ac6862718cc00380db063a0d74189837b06460ff44a8882711f22274498892312ae031c18784f11bd10c8e10d800700be036c3b4882311e624b44a7879d1132247c13a84f100920c8c675936b08ca3fda3b4c00700be127440b881b104a1dfc404830f0e4f13c40258ce28627086c003805f0c66036c37887270626127440b881310362094404845f061e13c457388e6893b045424e88e9122e031c13a845f23a5127608a849d1112223c063896c8e4f001c02f8951104e227424e89308de30ff41fd890e893b045413f804f21324d7c215842719bd0c4e411892d1216253c3788898853720543ea424b89520d7425885d312a62574043861907fa1554414811501be249422f86c312820f1c1e58313100624cc864889e81bb01840558291014e084c0fb8571105a1e9c0a980df000e16b42df85cb0496127414d80dd01aa1f12378c4b90e4d0a6e3b480ab014e084c1ae829b10522504400895d124a0454245846502c6186438288c10c5a356214dc7690156029c10986f10536122c31988270fa60dd41b98163104a204c40584b90a290a6e05580a704260d7406f8007053602fc3e2c45329560c6a14dc4b10aa651e4378829b022a0a84413881d101648dc29b90fa8ed30ff41fc893e8c67122c243881a8537185c37884a30e0a) (ReplayFast.packedGroup 6 0x3de26784b10af2216442a884f075e15745f540f380c2037c0018007052e06942ad860503b20c8c2b880f70d4249bc04e850d0e6603cc196872900ba06148f982b3007a03f23b7c20d0fd11dae39a8769065e2e045e4813f16d51da65ea90a917051cd62b68b728e671a04399837b035e423a399c00700ba0dcc31cc4cd029103ce079804506ba133c39487330c7221543c08853033e4a22399c0df030a015c159872b00fa03ea31cc04525520d74001800700ba0dcc16781430f421e7c3c8883d033a40dc31c92088e5301b403786f1a71e139a31cc04506ba001c02e837302861e443c3883d0fbe2e1a0a1c2090336019c94486391292191c37880b281e71f1c3e687cb0f820ff41b9837700ae13343bd87b10292067c3d480f3041615b43ef81428d43018408586a08db312ec90446a181ee018422d826d000e033c18e9173017e07640d283230ae2086c302855b052e4aa4254835d01be000c2d68187013a0d6c28682430d4206ac0d4837f099e0c141698729079601f439587270e661f1c3e6877b0f921efc1fe86d88e67086c08c87331292248c4a883ff090e25b2399c20908161fa405884bb0c921e7c44d862f12f91cae49887c1125e212410584bb0fd11ca600184cf0c411c9e42a87810f522114428840b0db11c1e0c389790f02214c419886910911bae0018007120503de0d283230ae2076407b8665042223d2152c0070dd503de15281d9034a181403082970006001c07b86a123e6138c16785bf0b820dcc06c805d24dd1bae2df85c101b1163e3ec885d00fe1eb207bd2a9060a03da017c02d005e1f6207bc1a5064615c40ec8061096203dc89a809d0b7e14342c7940b0aaa4a9c272458f800612a42589357012640c427240f7834a0c8c2b88061255212a406f800301ee0f1c0ed820f03c202749bf41db8006026c0a4868c81ef0694191857100c212a4258800301ee4fec04e809281ef07640d283230ae201842548003041e027407b81db03ba02542a884e483b7037c25885e903b6439a07bc2a50646018414b820f029214d40d2857103b21814954800723e64a9c2f2807d2956017414d926f017e54b483a80f71266227c40c87df0ad90a962c785bf0549163e0ec84e3034a018414b80070b820364937850d00de17b41214323854a16fc2c780a909620e4c0d2857d0a9a0384254800308ee026c05e402d805a00a4191402d8efa00b43f7458f800e0a942df831d09620e4c0d2857d0a9a170407081d90c0a018414b92a90b5a09b4121818b0b1e061c937835b017e3d2c31e861b0d4206ac23b8513197e1bac381811b098e54941878727112e0fe444947038f1606dc3c646eb916e1e2445688b307f21b6608d95248d43076427345138f2a046c289463d86b624bc46c88f7117a06dc65f458f834a0184152810b0b1d18ce429883b107e20dc30d92fc8b93000c9a7803e88ef03842548003275a529423b458f896215f4070829704da090ca5f81650b1d0c0e00182d30f261e4418187968b1f01bc00380030079141e5c3846580322f2222dc4b1019e1192191c793005f1bac0178784854b076427141ef835e05120ecc1a50c0a018414b92a9095212c4003837506fa0de4150805d24de02fc8b985230a1a090c86882a50afa02a406e80bd01d603642df81d9109e1e04422884910821f5442b83fb0236116c0f741d9800e01841be8375052e069430282a100ba49bc291850d21a2090c9549173054a12a405480bd01d603642df8423000600ec12280bf06f20b3c18d85ad0a0e098c28f81d8854b001c1be8375052e1814150805d24de15c404e82a483b3143495484a9096215f405485ab017a14d403e832303b21724470858f115117260cd811b0f3240dc8a6896b154e2f545cd876b1e723f3a286c4b10b91141e0d2860500c20a5c1508523000e0df41ba805d24de45cc0018379059e12a406f851f289213a41e385bf0b8217b406c82430db21e3a152c00306f202fc16784a901be12c412181450cca17b4274826304d2155404983c70872212c42b87d50a0e20da150c1a703090696030942d0a32018414b942d0d42069407082b5255212a406f8003054a0a84022926f030645cc2828373099a0b3c0a483c710aa1b640f084388543069407082a512ae0a8415882b500c250b4275850d10fa05a401393048a1b069407082a512ae0a84030942d09d6248c195c02d26090a96030942d095218cc1a482a5185644d2152c1a505420a94398863d0a1a18cc022870700c250b425183490236038410d86a105620ad427584a906ba1c0ca478027210a24bc195848704551c1e15882b5128e4214013802d02d221d2381c0df07fa102c20189470f8e24dc84283cb004e00ac016808b02d21f62319c2a50e5618b40308297285a1a840d280e1056a4aa425480df000649bc0c191730a0a0dcc26682cf02920f1c36c81e10c6610e41fe884e8db3000c05b80a9041e0262319c4cd03c210e441b83af275e212a286c2a50e620a8408d81a501c2086c030942d0d420ac415a84eb09520d7406f84b1285221ac490891d02d20ff42718027155a16fc9828393123e011423f926f0e1642ac22e83cb1231119606685d2854b0a84030942d09d60a9496d8946854b0a84030942d09d60ff415292db12410a9615081a501c2086c030942d0d420ac415a84eb054a)) (q (ReplayFast.packedGroup 6 0xbc06f82b909621fdc3b185d50fae114c00184150132001c18d927300ae1fa6a8085468ec70aac286861300c20aac061811305d202a410880e12612037c001802f05721f6c18240f7917e1ed446088b30ec61f82061c02f01be030c07b87df80121a6e20a82b881ef52640619173017e038415a82ab005e018406f80030572105404c80f70fae1f7c42e88b30e9604f406688a5029e1a6c44147df805e030c06f82b900061054a8b47d988ba0dc4959474b917e1ed442e88b30fc209543a547d780061f5a3e9c1eb12f2215442587810faa14ec0148c1c81ef030c01780df0572105400182d301ed168e0e58e6e8a8f105444188b3027a3a6c0ba854681ef000c061802f01be018407080f70572105404c9173056a0aac08581830b46133c3e288bf106e22f444188b3097604f474d87d182e631bc66747c5899e1e3c425893f112624f425d86271c2e38a40b98c928f1f2b8c09e8e9b0c4e31ac09f85ef82e620ca2d1c06102160ac415a8169005e000c00384e108b645b2061d17301c20ac415a802f01be02a415c820f0842524c0618169245a44e41e640c381c202a41079493005e037c03082b907ee0ad407b810b00f20aac0c1850d09a60b9c2d185250bde1424394884f1082212441980c30f011ca6a4980bf00c2000c4b287290f1e116c0499501117e12fc454478f85ce12c400185ad0b7e0b3c43c8909121e24044858905090e1864a91472985ce2f24a7e94708bdf00bc2f3d3d706a9168e06f82b907ee0ad4155818301c2134c00181f908ee42848db80b30c92422c2d184eb059e22ec1e1850e8b470d643098585916a1cd223bc4d3106e0ebca7e442f91b6235446586192a4a23321e1c4cf085e45341e1446f917e1f8446085a3116611a440343a181c207e43fa8941127e11bc29c92ce83d7179c77a87c281ef084405440f385620aac25885cf0b9a034c11e402f800600bc1bc82cf000e0dd418d837d01e64aa4254835d00c2037c258851f0a4614640ed84e10bca17b401e80f7245215e4399831328b611dc155821d030a01740898beb017e45cc2fd80b7078e0e84016872908721854633858503d511de079802f0a3e01841ba837d0a32076c2f280f7245212c42bc87330626000c00384e1007a17b4291831b04860a2414985d500ba17bc0868423255e00b463093d9181903de03080f3005e0dd41be851903b617b42f280f72932077a0edc4b10b9e0a2423b40f7805e147c1be800306f2146429182cf06ea03cc95484a900c2037c00385e501ee0aac070818500ba03b48b985fb078e076a07bc02f0bda148c0309087048500be07b80e1005e0dec3c787bf83de13423c7c0f701c212a43c7402f81ee0384254802f096e1e3a2d3c5fb2a0511de25880070b9e1734069886d22ea01741598184805f03cc07b80e1095212c423b857f287a169a016c02d005e21aa23bc0f701c212a4273847706e6419c268878fa87a16aa23bc06101e603dc2e3828f09ce47cc070809d03ee156c1ae8003000e16b418d88b500ba044c8b985fb09c617942f6854d08ee090c04982d30316050e0a18ce3002a3ab20a1c003000e00ec3c787bf02860c943e28e471ac23d8c0ea8788828724a4490848d02851f16192802b1c8e35847b181d50fc11efe3f987950056245a3c7cc09002a30f22fdc4b1019e03342ea40f781e6018407b85c78a0614041a48293049503de0798061096215e407b87330626001c2d6878f0b8e22d41498185030e067415982b5099e17ec18d80f3255212a406f84b1017a0c143ae929f047a4f3a2fdc06101e603dc2fd85ad0b8e0dfa3d3cf7900323b022e3c4b10af21ccc189878f25520dcc2e387a380ae061a2e3c4cd00060b3c18984b10af2171c7608ea31d520bb43cdc915121a1e5e277888a8b8f000c1678313096215e43cb85c71c96395471782ed02ea222a3cbc4cd062612c42bc8f411e1205d44508897113a226c443888b091208040f491d92605171e266813f075e08742e381468f1f4aa47bf80191d8d17be003805d0bdd1cce14791808bdf4aa40038cfb1e1a3dfc763817311220cc418d8f9086270c4c2f789488e53252449888bf01de11ec65f45fb86ee1adc45a85fb043a07ba2fdc00306f60b3c26692a90c3a133425885790e5103de25880f30af24aa4030800301ee0dec1bb84cd059e14042fd86b7116a1874394c85910aa213c1d7855d1f3d1ade149912e8c3b15b42178e6c81ef12c4079857900c203dc2fdc1d901510c4e30e894d0abe234a0ecc28f285d067614983128287486c2fd40f781e616b407b83730286067442c878110a6213c42484890aba13b42fd81a58e0a1dd20cec0f301ee0dcc0a184cf096215e40ce895b128e1e7c3e5855d033606945bb813f1719067607980f706e6050c28084cf096215e40ce84bb034a1f440ec87c109da3e7a0a1c501099e257c4ab8855126213b439a40f781e603dc0a186a18646255c25e890e864712ec25f890c828703cc07b84cf096215e45f5814303b31f1c3e8855d0f99050e5b88b8702762e6c25880f30af22faca8a835d00c206944ab89490f42236c14781f702861adc0b9856a834b2fac07981a50f4615743cd41a597362e1c5f5951506ba01840d2894711a60a3c0fb86b7251205cc44b41a5a5522f24079835d00c218741eb828f25122f7c02291730225) (q (ReplayFast.packedGroup 6 0x4112355c6a311650f0e03086a5012e12c42d680bb005e037c15c84c50d4e15f404e855b072a1a8c45f87b50786052406f84b70ede05144c982b301f61f821e1c0bb00c200bc06f82b90b5a131435286a70d460a5c258857d013a10842ab83c3244e133c15085468d4f107c4c446a58b5a018405d802f01be0ae426284b1000615fc824809d0836105c2cb859305a2179e9bf81e10292540445988371d362b8c4bc87ed027e0e6c1cf8f98898b12c4a42942d015248bcaaa841f299a106405c847d0186111426984391096215441d884f106e21646ac827d22464d620c4c8cd110e13d446f409780c2042c030809727ae17ec14b8189005e037c15c80bb2a960d5caaa811d8c0a07da04bc02f01be0ae405d8061012e047420d84c50a7f493439444c5898a00bc0c493d706ad08d61c48502823b0b9c0c4802f00c2042c2f34097812e00bc06f82b90176047405c92a6823b00bc06f82b9083a0b9c20c809722e60184001809b083212c420f855700061074168810d02164bfc22284d30872212c3c78836812f06248b9802f01be0ae403084b1046a042c3528355089e025c20f841d083202e4222847d09a6155c21c884b109e1f5441b8851010a14fa04bc007046a0184085802f03121a941aa844f01b208e41ac810d01be0ae41fb80bb0966000c05481f70ab649349b088af0836105c2cb85930a9a025c97c811d05a222ec3b1861b0d4e22dc45488b311721e241b785ee8d4f000c04a95008d4b08d405f802f01be0ae405d84b100060b9c93e841d0836025435185572a021d2a351c4b103c207742f48552846f1f9443088c711a21e2c1b7808108d2482a11ac189005e037c15c80610d8608d420e82e70572042c05c835524c203fa11ac0610bf60a5c05d86c30486062c06680cf031245cc05f802f01be0ae41fb85ad0fbe106c20a84c50e5602a416a934105ee21fc0fb81490ab618143d18357061a1fa435586a30492053c1398235046e0a7c4a886a508fe1a9a351c8f111da1a8c4794235849209cc11a46ab912e226444986a388fe11741ef843b0df61bba11ac20d0c3204640c583f7054e1aac87c864b0d461d4405882350b1601f429a81cf0d3e151a3f4c7cd0f621ee43d487af0c3209cc124820b153e1c023b1c11b0ec51f7e03080cd019e0624173810b0e551d8e08c877a8e5702ec017806106b24f04394d48501510626030810b03111b0e136845a885b001c0d581a100b9109e25885e908590e2625884e1035a43442e7429b800e05fc8ad4189a0c645cc05f802f01be0ae405d80610962000c2d6829b052e062420f841d083202e404e82d1088a11f408084d30aae033422d843904da20ec42a8837109620fc12186191572062c1af418980c20a6c14b80bb015207dc3028389084e1ca42c384b7031201f495394488b0f00bc06f82b90a4a1a7c1de8008831300bc05d829b00c20a5c05481f70ab618142b883890e52061c83180df05721b0c2c389490e56108407783bd1aca0624636472b80c20a6c05480bb052e07dc017860507121ca406f87de8b0f14d42ad802f01be0ae41fb84b10b0e1dbc3a287c70f821b9424383db07be0b5c3de84150aa61f0c35d83830f911ca60ef9031273e13a2361c89d0ede1ec2356c17902ee2dea213c3890176109ca34464d84ce1392213c0bb071200bc00480df05720ef495384e687130a6c05d8061052e02a40fb857129260a6c05d8061052e02a40fb860520c645cc01780df0572109c1c445ef88ba1b0a213c003082a02640c383c306021fa21e1c00305a60c121c4c061053602a405d829703ee15c4302855b2752418c05f802f01be0ae41fb80030b5a0e2403e922d0126033c22d80eb04860f0c55d84e1298e148439488551092186439343c3899a139c0d484770ed61caa1c4c00322e6018414d80a901760a5c0fb8571005e037c15c83c308410a6e8319173005e037c15c8061096612c400185fb084e15fc82485932aa6107c2cb841b082e02540a481e107120a6c4c2830703b50a6e0a48003012a061c83188b5053618dc4bc8d330bde31c231bc1eb13261ed2213c0610bf645cc01780df057202eca42810087870b3c1e64101a0c612c400180a9245e107c20c80b905a2111423e84d30aae10e44278837108221243ea884b05ae021423d85bc8187156c20f8733062502ee061802f01be02ec15c40c381c20ac4017806101be030c8ba82b90152083c10894930ec6108408094d70641040607080c300c20ac48ba80a904221d8c1079493005e037c15c81011a560c862699501117e20dc45488a51cba12fc5cd822d16b10406070802f01be018415880c322ea0ae43b18421055602a410884d305ce083ca49850d07ee040425883cd00fa0f0c22985d50c260c8421394fd1cba461c420442781c2134c17381f929fa54c4a8786370f5221544278841075e214408c80b10c3213e4213864d255a212231bc76910f23432190c0e109a60b9c0fc88b7117e1ed441b88a91172186408c80b1097e39743cc952708fe191c3b48bdf17360c8435643c38186018415582b122ea02a4107800301c2524c01780df05721d8c21083cd1d760e5410884d305ce143408982b50962465c1a78613229e14942eb847707862dc4a7e8e5d17d22f7c5f586290c6e230a3b1c0e10186018415582b122ea02a410794930226) (ReplayFast.packedGroup 6 0xc01d803d04d2138c0a185fb0b4e45d499892110ba9050e0018007005e037c20782b9007a05941bc84e3007609a401380ef0436018c04f876306ba414c05d85ad052e17042df82430446050c089804500ba0674275832908f64c144ab87cb125e10ec490447b8ec61e843bd87950f2610ee205848104550ca63ce9305129d0bfe2638513061e235445c835f11e5050e14b809f0ec6001c18d80bf02164bfc282861307e63d2c31e82ff098e144c187814285ff064c0cf87868287131c289845f09020ca421d86f90da503be00380df005e414c20782b906360de400180ef007a047e070802f01be12c4a1e934f223249a4144810d07e24f3a077c0e100c600bc04f800701be414c20782b906360de41ae80030b5a138ca1e84e7291e17b488c92690b5605a4282805d116a156c25b82ff055a062c08985fb0126050a031c02f01be103c15c837900c6153427140af8a9a0384017920f08f649a2031c02f013e037c20782b906f20d7482980bb000e124c271943d09ce099c0f0951d2062047c03e8169055607e433280270226011402e80ef2532131405786490c5e018c3d0878b0f021e7c25d9514898b1f343d487cb0ef612ec8d64493892600bc06f840f05720de424dd43d03c1124e01780df081e0ae41bc8003000e124ca8e84e309ce099ca4a8168892700bc06f840f05720de4a1e447b8006153c2a6845b012907ae0f584498c6e1f8219cc56f0c2506ee393884881df0a4c0c240bb814600ba04bc003059e4d8a030c34705c900be06f800300c200bc05d82b90376025c20f841b082e02a4168828f03ee165c2c985e6812f03bc01780df057202ec030924d290a025c05c80a8812f018405d80ef249a521401780df05720ce491780968673018405d80ef249a521401780df057212c422485e903ba0ce42ab444989620ce42a9409780c202ec077924d290a06ec04b802f01be0ae4224810101f6540c12f806101de06ec04b80df0962173c2e9926f24e6114a224c1bb01de025c03080df0962112423d85cf0ba649bc1a7845288f711240308097051254ca224c09700c21124144936e8893078403080bb01de4934a428097005e037c15c8449084211141904449805e037c1eec2b90673106405441bb81de00bc06f82b901760184258838f299a105c29f40ef805e037c15c83f70176018425885ad098a156c0dd8381089244d41c794cd189e0ea4695841724fa07842bc86bb06a6172c1918339129222fc07783c388f60f0c793433983c20ce44a588b711e248dc12685390e8e1d842ee4339841a078419c849328e202cc2d283dc892714e4488893305ae11ec1e1d0c11c690ce694187450e8e1b943b083dd07b651c424984871dbe177c499432383c21f1c3e687b50f7a1f3c3e0853905ae11ec79341bb8b5a018405d802f01be0ae426280970962000c19182e720c649f417e841d083603b42bc927700a6114c3b183390c3206ec03e937f01321bbc29a85870f8e1f0c3bd87c90fb21f2a0ddc4b100c202ec01780df05720c8c173841b20c61e8c17b927d0d46155c0dd8546867312c42d68061017600bc06f82b9098a0c8c173841b0af2107493e87cd0dde1a8c2f988be864716b403080bb005e037c15c84c50ab6025c1fb84b10d4a0a5c93786a70afa02741e1807d09361bbc20a83bd067216fc19186fb121d0c8e3b784b70292190c19183ae8c87001c15085250366492402e4339812e01843528297096216b405d802f01be0ae426286a70afa02741e1872b09361bbc1de841500fa49bc2ad83f70ba6114c1868339041a1dbc05884b70c9605243a786431222210491b8323115254742924643896e12e425f885310ae149491b951d106d0ce603e80451292243c3a580b10c86192436d862f06721e8c029889d0f420dbc4e04339921e24c40778361090e0ce23a5c2090d562152395c003047a097c12d80928df7000c37d946f01251bee03e80df04da024412180fd117e062c035802724761e82377c07d00c212c42d680bb005e037c15c84c50d4e15f404e855b07ee000c9bf85350aa616fc37483a392a224fc22e894908fe0e0c1d146e9841a1f8c941449b80fa018425885ad017600bc06f82b9098a1a9c2be809d0ab60fdc00187c7093610549bf87c30a6a154c2df87c908fe0e0c22e83a387b60e8c37486ee89370a5c04e80df057210841de86ab0f7a1f3426987a9097e53f43da81df26f60244a8e8245030a149437d43c380c21a9425885ad017600bc06f82b9098a1a9c2be809d078617cc3e681bb0f7a1aac26987a912f212fc24d8e5c837710540e084b1037517ce05d802f01be0ae404b85ad00c2131435384b10be607040dd4729927e1ffc3d0887d08d243122f9c0df0572131435383f7082a17cc355c145029206c426645f38ab6134c0e084b10d5625e4a8085f300fe1554a8187fe8d5721542f9c2052a0202cc29a864b0e9e4a0a1e1c0610d4a12c42d680bb005e037c15c84c50d4e15f404e855b07ee0f0c35584150e5222fc3da88a9041a02cc325874f0b1a12dc25f85f28e5300bc06f82b9082a018425885ad01761314353857d013a156c1fb81dd2906078434f8d13048a09941338535028a134c2c386fb0e52243c42a884312ad1ca694187470ec2177448889591086215a37dc7cd0f621ef43d287a90f961ee408b836d04e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46dca7e8b870a7e228a0edc07f08d609b4031802f01be12c400195030a2652fc99881db052e17542f2847683b700bc235807f04da52fca81933123ba1034289806301be12c40018113098e11dc0ed91390baa0dfc1e3834907e250b2263c5e508d509663d4825910a911ae03f8063005e037c258845b08d6103415c84c70aaa038428985cf052e49bc19c856f093a16a40a2867e8a27037c144872b22ad131e01780df08b612c400184c708ee17342e982970e5511de2068476898f00bc20680df00060f42235c003005e037c25880990ab203ec8ab82b30562173c0a284c680ff000c003803b00fd096620586e8834f12c400180950aa6078203fc063005e037c258800300fe069c8b7825903c2532c206846b0ba611de1c582cf078d11ae01780df000601fc0d3825903c2532c20682b900c6153413381df0556044c07781db800e11aa0d3c063017600bc0018093034e076c23b81eb001210b426682ff098b0524111442d81c2104421644778006024c031802f01be103412c83d1859e0f42216d4db0b550966a72825883b7000c049807f00c600bc06f84b1000e076c20682b906ea0c6c167897524220f4421685550bd245d42ea926f07e24a2c02e442d805e001c06f840d05720dd418d92110962152c2e985cd051249fc19c823789f601720edc00903b609640ac80bb00c608dc0ff8003012607ac2a3842d051200b40eb8752885b01fc06f8007022610b415c846b86ea017428c82a0885b00bc12c815903b602ec031823703d6000c0498411085a04e42698978885b07ac0ff90b50162191480d81590e52000c0498547085a052425b853f166110b6001809309a61f4c41b41a78006024c03f8063005e037c2588007055a044c21681b1034e01741ba8d250572103420883e50e1d10b6a14825885ff1aac269897908ed096603f8063000600bc12c82ff08d6024c15681a9035a044c268842d1a4a11ec206841107ca002421c847688f7000c04980df057252ac077943d098909660ed807f00c602ec43080032892144c4178259012611ea289d4490f0a219c1b7840903fe066c28981e100fa00b485145138006024c2c7885d08f625e45988b35165e524c2c8918288d701fc0318003005e12c417f81691596024c15482b10bda05142e785d308d6131e934832088d700bca498009082215bc19c924f0cfe16a20edc07f00c61d8c05d85ad0f6e1ef43bd87a503b61eb417f87b503f60944235816915960ac42f687b9028a1f3c13887a90c2e1c340cd917888d7062c0d481a1035a1ea424c93b30f950bfe13181692a3a06b4a1e41db8f7a1dec1b787a50ec600a40ed82590f5207f417f425981be000c10b86ab028a547434f854f2995076e3bd87a50052000c04981db0f6901fe031800300fe02bc04982590ef61e943da846b0052076a235c00300c601fc0578093005e104423542598006018c03f80af012600bc20880bb04b211ae235920f0bca131607085ab08f61384423447baa022172235c02f01be104415c80e100c615bc14b8339054a16a433f851d20ce1392057c02f0822038405781e10a9a07742a7920f05524614224c56f06722b5c1fa425981be104415c835d0ec6096445187e10f1207fc01482ff952e11aa12cc25902b200b212cc0030126076e2628af703962bca03fc0bf00c6000c05d85ad03b60bfc12c86ab029206c41588217096e05a4049847b0892243c3de88c70fd61e44454802900fe151c29f8c12889302ec03185ad017e076c17f82590d56085c0a484b703620ac40b4847b098e1f343d087ff089222fc0cb947c898f02ec03185ad017e076c17f82590d5607e410b8149096e06c4158816908f6131c2894547982e34640af8d388a7f07b43b745138f6e1e2c3f288a300fe4072263c4c7098a101c30c876309261dec3d2836f08d5131e5bd8b6302be2be2262cb671722057c57e449383da4f1223dc003012621f42c7885d0f5a2cbc59a81cd0e5d09663b18855107621043d487810faa1864106836f08d60964417446b84aa065c014806915f2198457e425989c2215c422846b04b21c3401592d885ff018c258813909a625ac17f8449097e1fac3c8802b120111263d087ff0056248a17fc0630272134c4b580bb05fe1e2c3f2802b11950bfe031813909a604cc5c341db80c603ba0a1c4cd029220ec42087a90f020ebc4298fa90e62192c7fa40ef800613340a4802f09c650f427385ed02d25474049847712f207ac04b91dc80c700bc06f80070b5a414c20782b906f2027c077821b0286076c03182ff017e036427184e7291e170456c8505116a199439a81ba85ff076c0a1802f01be103c15c8379000e414c258844922ea175417f926e8893037c20782b906f2414c00382a902260bfea47805c80c7076c0a18063005e027c06f84b108760bfc07e918d22610bfe017809f00c6050c0ed80df081e0ae41bc80ef20a602ec05f86c3019a086c3b18007063616b42738169031606a417f86650ed206ea21dc0df0006463c04c86c301fd076e01780df081e0ae41bc8d0303b50ca61c5905483b700bc06f840f05720de427380df005e414c20782b906f214040ed814301de018c04f800304d605a4952949325620ab40d4842d012619940898707089a0f2c16987c50891050e031802f013e001c06f9053081e0ae418d83790962) (ReplayFast.packedGroup 6 0x216442981a5242d01d6003805909a216ac03891b50d422c8c35694fd110501c626880710d4215b4736407189a2001c02c88050f0220cc1d7875880c7018400385c10b7e036a030c06300c201c455d8075012303cc271407580c601840388abb09cd01c6048806100ea21b403180bb005e037c2588003000e025c15c837b06fa0b3c18d80710082033c10a811324de484404f82a90b9e01bc23a854d266101c6003809100c6037c04b82b90636000c1bd82cf06fa018405d8071042a49bc08f806e80e3018c048802f01be025c15c837b05ca01c403a80bb096211341fa810d016216fc135857b01c2090a058c097215a018a04bc07500c2000c00384a9012e033c8b6409789520184a7a80628123018ca7b80df005e018c0308377057201d4227809680eb037c017806300c202441bb807505724b5404bc3e92a95024603180df012e3e1c03180610122025c9078297104200bc1f58613060e141204bc06100c60c1c04b40af8736478204bc063015e025c031806101220a9401b954e812f024403080630176037c25880030baa0a24410809705720dec1be82cf016201c486880e100dd02c6031837d015f03cc273409780c601842548075012217ec00180610952001c8b6409180c212c4089926f05121752030c02f0176018c029805100c2025c057840f00d6088c2e085bf0122000c20880df000e03c426684d309c21aac02082b1016103c60318053000e025c11185bf204a170401780610826103c00182cf082210341fb85ad029203c442a884110921ea4425883f108a214430c8119058a0c3ca928f17045a3b8a078c02f00c2103c05780bb00c6014c028809700d6088c2e085bf01220f941728411081a10e495181e08163042c07d4091804e0a5c2078413082210341fb800300fa025404c80f1006e08dc121814903f20fac1e38143016209c4322890f127e024449141438932050a138c619023202c4322864b0daa09c425f84272a2a232a138c8c711c2219c4bf827104920a9a213c71f097e545446843c790aa210442487a9108a21444c18367090218ea111c02f00c20f94209840d00c6014c06f84b10006001c111809508b6144c7aa85d2844700bc030840d096210442a9840f07ca018c02982e503c2088c35586fc844700bc030840d096210442a981e1078e104c2078097052e0f9400182cf07ee018c02880bb01be16b415881f90446052425b810b01f608f40f5846f1dbe0e84571813d0b7a073437543c7805e0184206841100c602bc0358413012e0a5c05d8037034e109c1218223078e0522213c02f00c2018c003805306360f9406f84b104ba174c0858452878f442c26341bb9a2e04f49d888b281e709ac57440af80c6014c04b802f00c20a5c02883eb2882184a04bc06300a60144284802f00c2103c00184a9059e104c208840d0176001c03781b32462149426982370d564cc407985a709c20102037c4b10af6142417284cd116a02ba030c06300a2014c05d802f01be000c00382b906f60df4037806109460b3c18d8097116a06ec070842d078e044412143c7805e037c25885e9084e173c2e6825b2456114a0ddc4b1099a15ec057c1490c3a216441d8855075e157c3d34097800e018c029802f01be0ae418d837b00a2128c030806d06fa12c414b8339285a133404f83f10216114c04b80af22de174c1338ae909cd050e3d78b7a815f052400182cf01be12c404993fb12ea1a3204bc00300c6037c15c837b059e12c407e8265087609b42aa83c680c700bc04f806281231b5438f407f8f1246b445e406380c600bc06f84b100fe025c13280910286038420880af0a9a0ae48b785cf052e0ce4937849d0485024613280df012203ec0f0855108b5050e04b807f04ca050c155800903bd050e0318097046e01fc13280bb01be12c40a185fb0af645bc07e81130b9e009c022844903b5050e0318097046e01fc13280bb005e037c0a183e5230a0ae407e8113004e490c0228613094613ec0ed41438006018c1688097046e00bc06f800702860ae40dd849507ea18142628375085e0c6c3b58904898b1a84283449595ae0fcca16442f805e037c15c80630176001c1ba831b05ca0fd443c8605170e1dac1508e8a8377000c168802f01be0ae421781490176001c420884b0cba06ec1ba831b108a0b9442482c507ea2ee45db8605065e2ef2217c1491cba2eb442083af22c2461a11bd473291506ee0a487a9107621541d7820d09262e1a0a1c00300c60b4403f809704ca02ec01783d301be0024a8e81e103be085ca39823701fa4ac405f845b0bae06ec0a186a11cba2fa45b88bbb17be0e6431441bb87ee12a43b185ad0a4a181427c82e5085e131417284952a2a06ec5bf8b85171a2e2c36f8b80837707b409f8aa9037513165d3801916f911ae5fe8c0103da303211bc007004e03a408983eb008a184c0ed84f9046d1126001800709c200f20edc1430d4254545d7409780fe018c00180bb005e037c235826d03b617ec14b8097013210ec8c28449098a0ae42638605221605241118243269e146c0da814323260b9421c44c58b92131431c8222898f0faca164449852e1044224409780fe076c2fd829708d609b403180bb005e4774263809700fa147407092688a3b131426681430d4253f428e88be898b148c28f84c50485147626681431cba)) (q (ReplayFast.packedGroup 6 0x686017807f081e104c2548411081a018c0138061051206840edc14920ce188c26682ab09c20a8444f88930f62162444141a18962134c1788271034247cc0c38525051a0a54022857b03b50bc626981a503421494152c6a1075d0a26017807f081e10440308007024e081c144816582ca069435084fd00b6094a144c02f00fe103c093841109a6018400382710512016c1a8846485130684017807f0826018497b80a484e3134c0038059002a2c8a103c02f00fe103c208812709a60184003832d00b6094c10381a51645094e25892ff110a18242708500834b222c44e84bf10650596424883309fa0eba093d10b029101fe031815900c200bc06f84b1000e06942eb84e102ca01fc111825302d64bfc14a9225050e179419690530baa2b5c26884cd084641fc09c858105120a9400c82f104e23b440938ef285e33db40938f20854b2dec1388eaf024e3a32144c28900322dec1388e128513393c711827189be3f42129c02f01be1414a4e9053287a44f2110cc8b02ea32220e1ccb902ea32a20b7c16f038501fe01781a509c2059406f807f20a6080e26684d101c2419a093c1cd263e049a03fc061000e016c0c380bb034a138410188b5198e325465b8165096e018c0138159000617948cb8cf900764dac0e693c900fe320c07481e08407069427080df05720dfc00380df005e06942df831d05721704030805b030e02ec0b284e100c6009c11082ab24aa080a110c02f20ce133ca1e926884070bec17584b701c21994311863d235a094a0b2c06102ca06a40a3821124b105960d284e100c6009c01780df02ca080c11082ab0bca16ac818827120a61a841448187008a53f403f4289855616ac3508061000e016411a427180c2025a110c20302ca0694270806123e6088404b42538f121d9c3818cbe8443018401780df20a61cd41108003059e001c02c82350d4203849d68253104a1e7c490890d12b624f424888790c2a100416a82f084a712f43cb8914846b08d4591422181be00bc15c835d0e6a414c030800700b216fc3098339063a156c077835b0d5a0b5444d888b113a082c20382f2840705940d284e100c200bc06f84b1000e080c11192ff0a0a140ca4e90530b7e2b5c1fa839104421a840778235802a2e1a111c8ab00b5080e2758165034a1384031802700c200bc06f84b10b5a09bc15586090a0614042f28287051a414c2d585d50af62b5c15c83f506ba0e2c18184970336080c3ba862f00d1080e90b85fd104e157c4064165834a1384031802700c2217c3c08853033e080c0d085e502ca21142758511260a422c02292ff20b24bdc14390310c65080e4298371033e018440285ad1066011c03286352076198c10185c10b7e20fc4288485018e4c42101d1b5242e21620d6cca519e205d465a4165834a1384429878100c220140318027005e037c00381650bca06b441991f3030e0aac022805b0b5646b482983ae835b214c3c080df008e46b498284f11092414c21683ae834b018c013806101be000c00385ad0572138c1ba83790076016c13485190a3e061c0d281ad055605240a1809710be215c4228855108221241018617080e168204bc00700b6061c39a8097103d080e40287811066215c422883f0322011c126836a835b138c0018063000e037c15c803b04d20694030837500b64e0428c81870a3e0de41728027005e12c42d6934f02c6051c0d6828b0c0e174c1fa844d040620143c0883310ae211441b8191008e094c1b54203800e016c0c38202835b000c03180072702051c9a7806100b6061c18d802f096217342e78389050a48442bd81ad04071cd404b8b1116322ca458b92bf162906b60018063000e00ec13480611129069606f82b900c6001c00193810a3e14641ba831b005e12c4070888d0b5615bc004873d242217320a1c4b10b9a21cc2e740f381e601c208fc3e7057103ce267800700b2025c077883310a613c442440ef8d422c8a031c061005e037c258800700c613840d6951915964e3c15482b104c6173c07980ef06fa2aec15c805f082613e493c80a481e713ec8f940ef8962173c2e98061005e037c003805901de0c6ca5584f905720d641f3861281df018400380d5005e037c00184532422002404d926907e2184c28c85170572051c20783208177081c40d8795008e2242031c4e304d605a415a943d005e037c0018063057247742088413081e03bc058d37f01fd018ea1e84e304d605a4a8e81a903160ab4030948f000e03cc02c815901be0d74254806328b203f405880bb01e2047c0a1877f0f0e1e7c3c4811504ea1ab430d81a482870184103802f01be046c0a18275008e1f74441889b112209441019053202e12f4445414380c200bc06f85ad104a202c40d861b20a611ec1af80a11019047e0a1811b023e2094404880b0c361ab413981a58406091c96341438efe03043be411f8182547a078c80f0f1a011c44440bb89c609ac06f80fd055a51640798b1101762fec6468c8b045a1f9c3c6802b11c902eea8e8b19162e2c9c1169538816320143c08833108a214c41b883f0faa011c12380c108da00ac9064097840e1ab44484063895250f4271826b02d254740d482b500c2523c079802f01be16b4031823500ea414c45a809701be414c00380590e6a19945b99247164a081c4588e8b2149025e45a88050f02) (q (ReplayFast.packedGroup 6 0x39c172807901de066411040ef81be039c4438889036e220ca8e826503be085ca3980e110665304077419981be039c172936b0366066410394c91f8e328a103d36b04a101fe03f8cd08333203443088cd118a05ee2478249029e0aba0a8c0610102030405f8239033207e40708151064205ea0e1c1c3000e017c0b7936b1fbd0546112800700c2017c04093a901824dac0a88c8b04423efa0a8c19901c20304003806100be018c0d9885b101222444438151113a3cfc127848f0c32087496187b0836705bc0e681c282f7001c030805f00c6220c458880b1146217445f8221022a09ec247818d0c324c4433486630d1e1aa412b815d118205ec2e084f5118506660608081017e001c030805f00c64dec86881af0366066410381c30442073445e88b11146219441b4221844232520e1c1c319f1081e42d88091122221c44188331136045413d848f03f6093c6b68663020d0666646816f1e7e220a060c06100c603020a8c06310b60664183889a818302ec003805f2a9d0206003806100be0204060830701750306040823d000e018402f8063005e037c0608c8d02de31ec657885b10122224063815f113230048cb80792422114c17283792275030611e800700c2017c03180df02a2081c14c885b10122244443848f036e220c1538c7901821f7405282f384ca52ea153c27b022a09241168c7718ea2abc08381e702b6449214cc299045a05d463b4299800e32e464581cd05320c6c9b5429996f6322c7ee82518e2204bc8fa4207911223a4279856502ea32e47ef8c8a810308f4003806100be018c040820704a20c0c14c82a702a3320c65b8c9519f208b40e681bd10c622247e981511fc90a9e17982a710de2244466814f036e2dec458812f042e2122181c00700c2017c0318cc702de31ec1798809018e22642df84e4853308f40408207000e018402f806305320bcc153886f1122206c466814f036e31e445880c103be09943f942a784360a9c412895710f6236444d8115091e09ec1008249031a4b02153c4f110b6202444e88870492066408a848f04f608040db82a72586220c33587b103c2041c04480c10fb90bce47b888909e223a214cc063190632dc64a8cf9045a073445284e50bda077a128c4b1116a15ec6418cc7196e329c9728cfa840f001c030805f005e12c42c080e124d2173c45a85d71906331c65b8c9519f208b41034081847a018401780df0176039c181808101c2104493485ab053213440d7824281030c0c06f802f047a018405d80e700c613340a484cd01020a9417982510643516c052430380c6193415980df005e08f403080bb01ce02040318251085a0ac415984cd028e0a94179c2f30d5a190478342f391123cfc0db8e3a847b0184031802f2952139c003805f000608f40208abb017600b46008c0b17f62ffc5fc936d180908f606f8003000e097c8ab823d01fa0aac01e937b06fa0ae4206932e85e3001c02f800300822aec05d802d08d50a2615c825388260292128c8831162013c40542079fb607342a0869280e313a4031c02f01be01c403180e7881e3ada040c80d119a013c4434079997e05bc448406380f2018c0a4906702ca0aac07094530541018e031807100f241a4073806d005e037c040816789a6045e20882b88103018c038807920d2039c0368003006e06ac030802f0962001c04094c123e60aac1438295110a17942ea80d5085a40c4927809b06410206031807100f241a4073806d00060b3c01b802f01be081c3ea8841108a045c15c840d0822104c04a884b054a1ea404082c51abd045e0318071006e01e410387d5022e41a4073806d035600bc25984b109c213ec0b385cd249e194a103c07120d2039c0c0806300da00dc01780df0962000c10384e109f64d3c2e682b901c2493c2098095034e07ac4bc420780c601c40368037005e037c00182b9081a104c04a8979093607aa073c253030d01e603881ab00c2039c1838079040e059426883770a0a03dc445889b106612f411a40f78d5a1cd4424804f1009039e0318071006e009c030802f01be000c2d68087057210342088413012a0bc407384d301ee25e40f581a703c21384a1e40f78006025416787d510961ea442082891089039e0018413081a025420883f7059e05248338623024e059425b81eb09c212bc07b825101ce243c28a891084a30bcc69640e7895e4ddc12880e70742196c162862d275e248a179cd6102ea34ea178c0370006025416781591c92223c44588930f620a261628081166d081e00182cf03560c1c03c837705ca14149a181db1116059441984d1034321e459141658292419c07084cc80ff05d4658407180c200bc03f84a90822104c2078165034201c42699067042202920edcb1702ea2c52038c00702d601640a483a500e20a9435681ac83430184003816502d60164017807f081e000c1678411081a12c409384d303b6081c15284e10342154c28482e5063602ec3028b17163a2c6c5898b1f164e2ca4138c2ed027e4672103cb9b02e62c8a0edc02f00fe103c093841109a60184003816502d601645c38b1501760a940d0c02f00fe10440018413081a018c06f84b1000e138427c85530b9a173c01d887326e20aac9bf4165805e01fc2078413082210342548061000e06840ed8127040e134c0b28b8683b7076c26982f1170d) (ReplayFast.packedGroup 6 0x417082ce892b008caad447b804245fc8714477a2564d049ed44758a62118e15d802909691186160802921dd110e954846305cd0d2e30781830a110c2e999844306960c641729337081e166c253847108c253c4185446f88de08cc1178dba88df40e46d4446b8e7e1c64260444386962a8c18c834b05ca4cdc207844288d307542f8446597222c640b98b7c88c30d2c91185e30a2e118461192e11545118e17e82b888c30d2c2f182bf19da4cdc003857488b70be486c4453841a02ca224c1a9282110f699f869a88770e5498e41d78662075a217c7ab095910b60149032884f0e6416d4403a7ca4e9a200c3fb2ad10fe641a8833001500c63d48977006a00c21fac01d28b90f9e15f908887a30cd40bb9010879b160c2b343cb8032360a1e3c23309ed0bde17b9346875f005474c43a1aa023f721c4c1ed23d90dae1f482b886bf07b4a6e4349a16e3b9a19cc13923d90ca626f90b10c564372190c1ed027e537203fc32100fe327a190d46702e605dc74f4303887a0ae217fc029057a415a178c5550ab2105c8c842af8b06469c83b42a798a630846218231188d0a8e1c58974853300441da82d085270a043484289855a1bb213ac119054509561fc85ee84a33d7400441f183fe07c2126c24d0ed901c61e6807080f30d6c03c424f8912118a11ec405294d08e61ce93ea843b136c7e54103872a040a103c6c708c107ee1b2897c83af136c7d841678506059a0e1c52727fd06ee20b8a0c836714a49fb419586f650e20add3730c5644a20abc2bb20050546149828d0149032611680c902ad047625b873481df03849224063850e4c4a030c6ad01dd00a60319449005100be42e87ad010621c2014c1b3005e01840938028820704742648537117d02c61a4810304450236206927080e307840dd8d3880c300a40318061005e12c42d6807103c202c403e815103be4dec122826504ce173c3029269014a02340ad881d100a209c40688290806119c29b81fd032a4b3c25d882482b7056c272819589f213ec178415b822a218446d883b118a1f9446881950c32082c13a84692a41054603880b100c25312038c02f00e2103c06f8063293e0ae208ec53d099101c6038802f082606ca038c151005200bc06f84b10006491c2698d09023a0aa41558609051a0a142e785030a1217541ba815b249e028403892b9230a1a3208ec02f000604740508099005e10340d9c02900c6037ca3682b8823b00bc06f8003023a10341e8411d805e02840148d09248e134c08e883710aa1ea442580830a7634d40a1c0191acd047601780a11a12037c4bc843903d64614a8180fb02860ac408e407189a607ac4bc8b2f29fe20da01fc8b109ea220a014c03f056a00a41088071005e491c03180df09ce1494a4484d28333057c7d94071807e0ad4155818500520844058802f248e018c0308665010e019427383750176025c5898837036620ca01fc02f005249e403180df007e0ab40fb83eb0572148c273403f8052018c01780df0962000c0388243050a173c2ea803f02b6070c0cc949f01020b920e1c02f00060e2c050937e833312a40fa83f482b70ae48ee841326fd00fe03880df096200a412182850baa0a34058802f248e018c03080030b5a056c07f84e7007e039c0cc94c0836b073c2d1415b81be000c0ad832908ed056e27380a1248e037c0f5815b057214942078199828a134a0b3c4910211056e2738003000e0104032837506f202ec0ad4071805202c4017924700c2037c2588003000e0aa40fb80a107d60fc415c807104c209b42ea80d50126114c1e581eb0636414c1ba82fe816300bc258951d041e54fc82381df0aee099c2e740298162037c01780290006018c003803d06ee0ae4209815180c20292058c0df005e00a48298167016254740a8818528e654f2058c5ad005e018c01480b102ce06d400180df0332024a0dac187008a49ac00180df20a60b3c0f0815b26fa07ac0ccc41301020ae20adc1e1005a000c1678c15182e307460d8c11183213640eb8fe510ba1e2445487e1115a1c7412a815b058a0dac2a241978d5a2ff40ba8bfe82cf00bc01480df00c601840cb816704a60ae41bb83750369059e06f905309ce0dd40b392a0832f01840cb82290149065e03181b109cd02c606f802f0052414c0318061000e02c42cf814902f601640cb86ab01ba139a0cbc02f01be414c15880e101fa13349eb837506ad05ee0d1814505560612077ce2b02e63862060d0fd09d102c6017802901be414c07780b1082216ac15c837509a102c600180df005e00a407780b120a6018c2698151018209b427440c18052037c031806101fa4f5c06041518052018c92884e681630ddc15c807b081a104c15980b081df00a406f806300c20aac15a82b1030a03f49eb926d0183001c02c835701030dd4273402980c6018401780df000e00a40c3805b051201961be84e68053018c030800700be020405f80c101de05ec42d88091122221c3c3811504f6123c1b28197020e19a4331862f00ca00a43ee80a502a2220c12781fb0d522adc55981cd156105ee06080812752018403185ad02f60894003805f038608820bdc00700be08840d980bf01aa05ec0a880a482f72294458880b02f621720a8c26528b503be0608081275202fc003806100be018c01780df0b5a054406d80d50846)))) (q (q (ReplayFast.packedGroup 6 0x6ee07c822f190e068600a8da48093012407c80291dca068401494a9009203e40dd84c5045e321c2378dee898b52a4024802918f236b4237c33120da126a0ddd4a9054e508c07c8049005252a418782a68343037c01494a908ae012407c892d034206ec153843d061f08bca0941bb81be00a4a548457034224b402484c501f212c41c88393299a0ae40dd8add1b72321c6d281731122061c82c830f0b3214044c68dff027e2122187c0df005252a422b84b107260fc461141bb8052000c00385b70b6a24d449992350c3e233c0db88b0834324b4a548049098a03e411680c7087a16fc40d412388de13d42d24049800e0c6c024404f8052037c2588455299a0ae2024c02901be115c003802903c6000c091881111d21314479853b009206ec444804f03420c3c2c4c17919c5068606f84130572000c2828dbf0eca0de441f82cf05ca068447041bb800e000c40888e90052061c82c84fb18460a5427588f70ade208448988f90b921e32024c02903c623a400380030246204424788fd0b120a0c0c390590b3613ac28088c503761ddc3358048837700a40f188f301f212c4300901f0b5e156c0f6855f11f61c8447c81bb0721012601481e302ce0124183878c8a77001c01481e30006048c40880ab0a76166c2c4453b8b8200a40f188e911e212c41c988f320c625cc16b88e1098a048c0558213000e000c408857111f214ec0c395430ba252d497c84eb0f1a23dc2e4c83f0092178229dc4c50052078c47488f109620e4c479906312e60b5c470841d087a0a9c06f888902ea16f429d85048b83131409180ab0426001c01481e30006204436b81f705221622091c02903c615d447984c50b7e10f493788fd11d212c404f809d20c623c42bf88c512e6158c2e0812328ae3e722e0cc85066237b2091c123086a3e222dfc4b1013e0e4a262c02903c652a42d885a10a1213144748889044e15d44798d990b7a3c3c77d84371b6516f601481e302e6320c671812319f916860c381511a5d13162d894a90b42142426245b1805249bc2d5c0a7246a02922d0c0f9005216ac5bd85b104623c0465e91330b4116c66d68c790d5a16822d5c0f9005208b41178def1b4a321c0ba85a1866a2242262c0f900521314116822f1c05166e0c3954320b252d428045898052078c47488890a12089c0278c8319c633f40918cb6849f093c46245378d5a36ca262c0f9005236cc1188f0e887b00a41f0952b1b710f86aa680291e090a9e014845901f2078c3908b7b11e608b49fc424192f22cfc59c9563166d03e61f080f902de16842c4802901be001c22a8565098903e62d085890052037c25884550b7a0d0ca66843d0b42037c01484550b1216f41a18d2b09620e3c1d481e103c6000c003859b00a614dc07c824111ca52e43c688a5284e1f9a120c0df087a168401484550b1216f41a18d2b000614dc07c84b1071e0ea40f08241054e22b43f0802b0f11166e21e80a6805f00bc0b5814f0f5e163e4768083114910f62c485a101be00a422a83e1087a16aa257c4cd02920a945d6443d800e0c6c24a834102dd0f860038589063600a40f1843d0b4212bc06f8455071623b400182d311121624829836911ca238415c82c507c245c474444af8052078c21e88890b42162406f84b1095e16f41b48455299e0ae2257c02903c610f44448589000e12bc9f1831a895f00a40f1843d11e222242d0858901be12c42bc87710b1e0da422a82b9071e12bc627927d1e3a23842df94511e51163e478906311d20b74794443d8b12001c21e831a8a9f15e436b446f929a0b5c48a443d8b82166c2d0854f0052037c2588455071e10f445085b1113e11bc20b854b05720dd4a57446f8b82225c2cd854f096215e42b58dc904663b7221ec54f0052168400185890962037c22a838f087a0b3c237938509360da415c8d2b082e0ea42df81e10482163c17688a88b8316842c4854f0052037c001845507160b4c23785bd20a6169c1b485aa8b7f133426984fd02f516f6a5485888b570f9415c459b8b4216242a7802901be000c00384550b360e2c169846f0636037c014845507164f8c82985a7911e224c162888a8b37168406f802908aa153c258838f270a126c2d382330b3510f600383730879169e01485a101be1154258838f270a513c24d45a59122225c16b888a8b47107c05245a18b12167e003831c861f0c3c472459b8032364a2c7c54f1dae08cc6e145758052037c22b42418b1e153c39b82330aea09022c7c029187e38822c4c54f0052078c06f8b4f17222ea422b81228b0f006424d4577803236f22bac1d51b8d159e28480788acb12c4a6683e50aa303b4053454f80522ed2143d11d22560f4c1968e7c830b0a1c0c245478732541a2a2c579279a15fa2a0c0bd04261b2a29fcb8517be04fc5b7453b86f20ae229bc01f249514762eb84e28a2b0dd41bc94e68a2708c40de44f389c60c7427984e686870d0c15c44f384d64c020bcc4f302f205dc73f44f3994605d465944c7a542539a262c31b063a0d0418144c1a9d602aa25fc2b90822105c3aa44af874e0c0a24dc49b1da24f4c6d5449b893a126c1198f2a893b36f41178de6876b0ed41c6449b846208b477b44738a564fd423994b689330be4aac44978052415a18cc13f0711030628f911a807300e406042e1a9e244b4927831d0632) (ReplayFast.packedGroup 6 0x314474806111124d4447e802b008a001c02d878d0222067415080f1907e23dc276811d2175031606f80ad057200a40f1806111124d4447e802b008a000c003837706ea1e8c3c688f7102203f484286350cc6059a056c02903c60184444935111fa000c0038413297202b4462827d018d02b601481e300c2222414680a301e2200a030c02b0052037c003816b015a028c02f8087018a414c69283e500c20d4a078c411081a104c06f9053005600a40f180031a4a0fac1f281f7285e083c41f84d3013210e2056c16b005600a40f180ad0f72104c04f80c581be021c15c40ad8052078c4628279005603e406f84b1015a04640ff80a50222184447e8615018e0ae424a80c508ae07b409788f3107e120c07783f10af610f43a0817502da407c3bc90f9048a0574224886281df00a40778ba102ea3e9421b8e0081df3bfc0ba8f90818f03e401481e301be0fdc1f483eb07ca1034208840f08aa51d447c88e111e6157c0f880ef018e375c7b384351ebd03be6f28f83086a3dca063c1ff05da124a062c02903c623f40b5802b01be125422b88f31b32089c27788e906ea23da024c2c511d9011e1b684b9241100ae0158551008e012406f80c5067e0daa062c04901be03ec8298047018a0dd406384d107e203bc07840fb805603ec0528113055a0aac0a240fb8092037c8298047018a12a41ba833f018e0fc407d8211028a0ab4a1740fb89a24644078c2a50a0d031606f82b90aca031c02340c387d607da023c02b0092011c061815125fe0202061c04901be03140148049008e4f8c01580c301da1b5a023c02b0092037c0238551018b0dac1aa40c381be12c41aa811f0d0615e2023c02b0b6201241ba85750962140c1ad91c3018601241bb857501f200a40f180c5087a011c77288f2818b0a9c061804906e6000c167837506ee15d401481e3018a06b444481750b7903162ba80f90052078c11688f711e6088447240c3805601241b98375095215d401484b124de044c28182ab055a0a3c1ad814524ba470c26885a901020a940ac8bd517be2fb45cd832916b100ae02480c524de462404e809f2aaa00ac179835b06ea140a015c0c524de12c4024809f013a15fc8c4802b01be03c408280fb0572030c5af40fb8052001c18e8341084600546cf8da5032e368c356868a81e3031493784b10092027c04e857f231200ac07c8b7b18f236dc12781ed068214dc44340c58056012406280fb01e231e4127833f002e36aa127c0df05722dec209841d05ce06ee00c8daa81f70314024802901be12c49f183690572104c20f854e81e303140158049020a03c400a819681e300a40f180f106ee03ea082c02b009203e401481e3190e31dc117888902ea320c1a080fb809e167a062c02b009200a40f180df0962000c0038575018a06ec40888f311120454242827f049e03ec63f8c87020e31dc55784310852198c0ba8c81190653ec08282f320a631f41ae837706ea2384358878d11ee0bbc85d40fb818a00a40f181bb01f60122127c02903c601240dd80c5005631e407dc0fb01e106ee0158197284600a401581ba835b00a40cb80f9061e011e2ba8c79087a208c44c80470f39031601580490052061c0628105093600640cbc0f900524fe45bd4105868a0bca07ec027291d031601481e3000e000c40888e50052078c02480fb018a1e3207dc37705e5031601481e3030e012427e88f727c623f414184eb0056067c01481e30aea23cc24281050cd2422c288402b809203e401481e301be12c4001802b045a065c2ba82f311e60ddc1b988e1059e23940d680c50fce03f4078954301f6022c1c88adf11d903f601481e3005603e41168197009215d447982f306ee0dd447b837300060b3c47281ad044213ac0038811090a03143f3845f0f1a067c30d811b06ba037c258832b10c609a407d80fd0116009c1c888ed213636141cb8c8084431e340148187111203c403f8589064a10dc32f8cac835b01240cb82f306ea49bc8c4809d0a06027caaa835a832f03e4015822d009200a40f180df0962000c0638381299a167c15c837506e60da41a082cf11ca23dc470888900fe0b14476838b11e20fec0d6926f032e13bc47e41ad81f200ac116802903c6012406f84b1018e533415c837311c2167c472834100060b3c1b4888900fe0b14476838b11e20fec1ba88f706ee1e3419f8007102203c4245824f035a12dc8d683270e5906b611080f90052078c91492ab035a502c45282ed039631b2127c8e111ee23e426684b90359065e07c802b045a00a40f1926f013a093c47e402b81f200a40f18b7b0056065c2ba83e111e608c400a8cbc85e7037c15c83550826107417341978056031e01480df000e018622a831c8057012407c802903c6037c2588003299a0ae41ba8373059e031c211845706d20d0419f84c511ee23844728889005601fc16288ed032e018464541978396073423781971a860edc785419789aa13bc3ab402b80920d041b483770052078c06f878d11ca229444482f30fce16cc0158197188913165bd80290b0d031e02480df0962533415c802903c6001c18e83910b7e031427a84c5018e187ca5540c7914a202c06388b889eb03e401481e327e238c4712843711e51316258839101f200a40f181cb039a11bc11888f30fce10dc0458d3c88df00a46a483b71e25)) (q (ReplayFast.packedGroup 6 0xa9c1c1843d07b605c487c86f681f7121c16b833d0de60f7a023c1190c3201842ad804f09d600ac01481e3069e13e4029857511ee1e344798371008e0954470841511d903c601481e300c2031c47e857111f248d447883fd0056013c17480df0962001c07880a701f6128c02f8059057213e40f794cd0832107405c811d107e133c21c40fb80c2156c02784eb005600a40f1800709fe13ec474805b11ee07bc1b1883f2a2612ec90340f1800e00a40f180031022018406388fd0ae223e430c923511e2156c02784eb0056011407c81f90426083c10894b9114a20fc078827f111213fc27d88e911ee0d8c36c40f18916045408486670cc6191c35481c70e49031e030855b009e13ac01580450052078c2588003000e17dc05885790146204424880c6816301842b980b0818f0a0ca0440b1805600a406f84b1000e02c41c9838f08ae105c1a1831a816300ac02782e90052078c06f845511e64b740a640678bee01842ad804f09d600ac01481e301be05ac14084a30a12140c1a78575057223cc241901f0ee618b4033841101ba12fc20b859711e220fc47683830a7d019e01481e3009e00ac1a7857511e6037c15c835100c2156c2588003000e23e42bc905308260b3c1f188e1297236144b982ed25e90186027802b01f200a40f180df0962018498588fd00ce2224251850905020ae41a7805307ee15d43c688f30236064405888c50146521447894fb03f20384107874111f21dc407d88a4816300a40f18061261623f402780670a1200ac1a7857511e6120c44480530f1a064408d80df09460ae41fb82810a06185427580f9016207b40f3812f203e20fc3b9877901ba06c431690f911f216342c584b70392051c10b88a4816300a40f18061261623f402780670a1200ac1a7857511e6120c44480530f1a064425184eb008a037c14982a70abe12fc47c40678052078c030802b00ae23a4028878d06ca0114001800700ce1ccca4281d92972038441f88f903364a22033c02903c60184015805711d24c2c47e804f09d6011406f88c500ce0ae491788e1016223c424f9195067902c601481e300c24c2c47e827d0006001c04f80c72971019e01481e300c24c2c47e827d0056015c47480510f1a0d9408d848d009e140430a84eb008a001c1bc88e1063623942ba88f308be08ac200840911e2027c3dc40618052078c03088fd184600a40f1806111fa001c0018811009e00ac444805f069e13e42ba92650c1e23dc47982ab055a064c242802903c62314444827f009e13ac0158045021219a4347817d025e051441f4061800e00a40f180031022013c275802b008a037c2fb8491050601840b386690cd61a3c3bb860100ce222402f80870a060d3c2ba82b911e616bc47d84e110c606340be80b111e2029c20f87708163037c027802b057200a40f1834f0aea23cc1a883e52a35019e003802903c6000c408802b008a018403388c502ce199c323828d0dae07dc05080e1297223e4205845280cf001c01481e30bee013c01580df0ac6157c47888f9082202c415c4061800e00a40f1800310220a0c248804f09d600ac0229408809f00ac030804f00ce02b405540678052078c033860d11fa018447880f10ee2158c0709485118903c603380290c1a0184027906303c623a4478802b022203c416e8f7e81e323f411384ed054223da033c55b0052078c02788e900c200ac02284b100ce23f42bf8579015a0a3c07e82150d020a84078878c81fb00a40f1802b009e019c47e806111e223a4243804501be001c444805d044e0a0480f87750dba0cf4470837b01df106c15c40678052001c30893511055013e030802b0052037c258804f00ce4f442bf93e30c220a5c04385a30571019e01481e300c223c402788c50c1a23f42b184890c2a0414033802b008a037c19988e107f605441a182b90aea03bc1ae837706ea23cc444878d11ee239407e811b033e117c84d415180c2107c0544105805209bc13e861111f9019e01481e3009e23e403387b900c223c4462856104020ff401580f901be02ac02b805311121e3408d810501de064407d8343023a2292077c0610052078c258857529f60a9c07788f2823b106405c847c820b387473881751c5d03ee30c81cd038a4192033c0612945013e01481e300c223c401580f90006001c027805700a60a3c444878d0c2202740c888fd29721854140806703ee038410788f90ee2229485381c516ed019e01481e300c223c40018007009e0274a5c83ff0056015c444828f0c2223f4140848900a61e340c8804501be12c42ad93d1066623841b780670c6a09d481d86e50bfe0f6c1c0842508aa23ca027c02903c6018401580df0962013c88993d1014e107c1a193db0aea53ec062c2a72a3623ca027c02903c60184478800700062044245802b008a12c413782a905560ab4148828d021223f4444808700b2198c3358777018a029c02781ef072623cc41f80fb0832107420f80b905ce134c23e843881f700ac01480df06864f6c153843d12e603bc0ba83d70bb637cc21b8f84818b23f430a88f10916045401480df0962156c9e8901f09de23dc95080dd038620fc0ef85f5031e229476f94bc815b001c02f828d1005018601481e300c2222406f935111fa02b415c80c511d203ec1be837b11ee05ec276883f09a21cd207dc02903c6) (q (ReplayFast.packedGroup 6 0x18401584b10006001c17380752a16029c05484212a960d6408681e5018e0e5427c857903b25214023820f0b764184041c4d3096215e4173802901062e1c5f68bad17922fac5cd8bdf045e3fba041c1a508ca020c5898b6302e62d92041c4d305ce00a40418879027e424c4704083909e21543d4883710b247b40e6855d0dd101d602480610962533420c80b90f05015e02480610962000c2668075054a020c1738057299a106405c811d05a2155c21c884b106e189c571405781060184015950b00ad020e0308075054a1334024802907d612bc5f68b9b2a2a46a203ac0610c71012603080df0056012415c83750216015e2668149054a08d2024c061005600a406f84b10006001c03a82b1008e036c15c837500ae012410980b7043202ac15180d080eb018401580df000e01d406a82b906ea020c02480bd01d6022a024c003054a1334167802b000e036c2118029014e029425783d303ca2fb45cd8bbb20e608bc5ef88e111ca0e2c024408b81be01d415c80070056035401484b1017a355404580d18aae17d4a55408380c21aaa03ac0610052037c15c837506ee133404180a500ea051c044c2ad056608fa03ac02b005212c405e80f904be0224068808b047e35042ab828b0a0601d207cc0290006001c01d84e704ba03d656582ad047d020e2668029050a08fc0a4825f04ba4d54152802d160d018606f83730572037c829802b017e00a42588003000e0fdc20e8415245e542c053810d018e020c108942f032a156c2bc876325d603c403089490f9a24fc07a80d3019e00ec47780fb0ffe40d432c88be80c300ac06f9053083a542c04180f92a960fdc20a80a7245e08440ca810d285e156c01484b10af24bac07880c7020a01840698415083a05240a2906701f612dc34f87c303d61dba082c02b000e033c18e40fb989e105420e802901be12c40a48145096e0c04159869f0aae17d409e8103005e1baa07cc0df08860522078c21b0ec600ac001807d012a4dfc067853501ea1ba43e387cb0f921f0c078877a81eb086c4a4893f12ae25443d080f186e20952041c02b01be414c20e80a7021a48bc20a83f7005212c40018083041e07dc2ad857927a24bac2758045048607740ef818b00fa025429a80cf04b20e8c105858b0dd21d343e5908b0976143a041c0df20a648bc015841d2a16029c08680c7005212c40418047047e213412e82610af24bac27240c7805212c49f190590af207da041c4150962155c01580df20a61074053810d245e0794a85802901064bac2bc9485056217d4058c0b1018e039e08184c90a7224fa063c4b10af2155c001809901ba039c06280c70ad6225a073c4b10af2155c001809911e21dc43dc858f1aed03766a28edb039638b2063c14f018e3a540b98cc8818f00a41178e7721ae35e2062c0291e923e9c1178f10816322dc45288b311061ad446188c1020609cc233824c8107105425885570006107404c802b01be414ca858c4f07ee086c26780830fae1f1444188b315c63a6c09e813f0fa1020e41f884b10a61ea44198837032604641028273048e020c949406784ee2dea030c02b0052001c06c8ac3008e51aa02bc0e106ea18e2017c02f0f5e224c041888280ab231c41d84bd11b1014627c860c809f03840a2404780520aac158823e805700ac07c80291dca51945a6404584ce09940d3403f807e230a015c02b0052037c258804f00c2011c02a860b008a128c15c83eb0d4e2b4a022c061009e0154305802903c6011c462802b01f212c400384ff09f605fc47b861b00ae2b4c0708243048a011406380510f1a046c0338145107e07f435781e9063615d41c982a680cf00a40f1802b008a01443c6804f00aa13ec47b84eb0e09011601481e3009e015427f88e900ae23c424380610962011c3058ad3118a13ac015804501be000c003881104f6042433486dd067a238420d955d0571015e01481e3009e015427f88e909f623dc1b1861b00c2011c462855b09d600ac02280df0006001c2b788f90402015c408805b022a123c13d80e711c24c0c20387450e9e1b6c331870b0676041c186842b08ae23ca02bc02903c6018402a804f09fe00ac06f800701ea4fa422a831b0189015601481e3008e2314030855b009e13ac01584b10006001c47e857f0af61854033827d01c222240bf81810486091402a8051013e015c3c694b911d2140481080dd107e1d8c0ff8779033643e202ac02903c623f40338889008e12c4030857b0afe1044462827d0ab6013c275802b008a037c00180071022088c2488055203e23a43bb866b2721011e030855b009e13ac01580450052078c0018007008e0a7405888f901e248d405188fd10221244a0440f1808e0184027802903c612c42c0857901e24f8c27c8889032623da078c02903c623a4030804f096216042bc88f107fa011c2ad84eb0056011406f800703e603ec47080f1018e029caae80fd883a0ae2078c18b111214140c792ed107d031e027802b0052078c27d805111ee067c3c6404780c2156c02784eb0052078c0018007018e23f491a857111e223e4078809d297207cc02384ff09f623a447b8363241212dc25d9285107d011e10681190c320ff4030804f0c16156c275802b008a00a40f180df1112128c15c804711d20a6c2438243048a03ec4708c4f082a115493988ed11e6) (ReplayFast.packedGroup 6 0x1401584b10afa083c0ee82432a16029c28d80b50a0901d6014808100ae183c2ad80df05720fdc3088077007a0014015800700ea022c06c826d0bea14d404c861f013635540ee82430536146c28283eb016b2084078409b8052183c2ad83f70c22001425881f9042e0864107930915a651d420787ed109221543d4884b108221441b086190b16046422e848123e1026606f802900ae01dc01580070116036413685f5007a020415c860f0c2200142588557082a0ee48ee93ef24fa514c03487ed0d3a3c5441f408b811600a406f8082811700f402b808101be0ae4014860f0c2212c462783e3299a34ac04384210bea40fc1d382b30562514c0a387ed0c7d01d603b802b0052037c003807501aa09b42fa80870107020c22840878962313c1f194cd07521082041c0052951020602b8077007a001401580df09620204041857b01160264a3a82b9081e104c172810b0b42021c04d8cd5002e3d4a04dc4b1007a020c2bd80050132037c04082b9082600ac02b808b081e042c2d0850905ca51d403b8087013602d400a8cfa816b12c401e80830af60264040808b28ea001406f82b9081e0b9401580570826042c2d08077010e026c2d381751741026e75480171955021e0028509005201840b7807f0136021c0f68b7b045e3b243568cac8137234446382c51195026604584b1071e020c01e80050052037c05482b9023a04042ab826d0be9022e04180df23ba0f72041c08100ae01dc01e8005005600a406f81e501320ac41088213041e022c2fa839523ba042c2d082b907720fdc20a83a90105026625881f7014615e2045c02901be12c4158820f0aae17d2040c05700ee00f4015802901be12c400380d504da17d415c808123ba155c045820f0185022e1298080810f23e42af88fc810312c42bc9113015501de01480e480eb00ac014800701ae036c136823e80af037c02b82b880c3228444e855f110d015e030805700ea1034053407580c2015c06f8029055217d415682ab007a001401584b10006155c0ee938700ea10840408077028a08dc0438295246a02ec40f8152810f0aac1568145000a029414685090a4a03ca040c057000600ac15482ab007a037c01485f50962155c0ee938700c20ab40028007237501d620780a680c30434015405781be00a415485f5007a037c25882b900ab106408e8556809302b4052403d90720014015802901be12c400385f504da098406c82b90822105c1c7802786361142002c02b0052037c01380e100aa012402b803d0572104403082e72a16029c05485f506b2550ca42857125be0014281403d810201540248003007a009c02b854d0126038401480df09c209ac2fa82cf0a9607ac030816509a216a48d0824080c3525c0134057807a0154024802701c2037c001805729560ae4208841705ce029c05482d1012a5214953859703d605241204057a95600f402a8049004e038401580bf01be000c15c83f70822105c05380a9012a52142cb8593029254040f087b510ba23043f088b3106e07ac104825708ce02d201ec03d01be01d4013841105720dd4030403d81be01d401384110572015c01e80550092000c06f8075004e104415c80990a9a52aa01ec0550092000c06f8075004e104415c837706ea0384015800701fe00f40b284d10b5215cc052810d269d01d602a802b0092029c0678007063a009c0708055009200ac05380a9290a15c4a8582e706aa0d6c1ba85c680ab009c06f83328093009c20f802b0052037c00180070092027c15c837506ee015401d80d52956139c13080f480ab037c013841f05720dd402a806184d2139a02ac02701be107c02482b906ea027c00182cf09ce015c02a948f02d2021c0d484d1043e15bc8d08503018e01fcab2806102e605d459240678a061344420879b0e690156013841f0056038407480bc8093009c20f80df00ce01542a6804880cf009c20f80df0572015e1ba8027005252ac2a594ae80ab009c919841f0056037c00391e905720dd41bb8055291e441a02ac027246600ac001809b01d600a402b853523d201f4070835d06ea0ddc273948f20ce05a426882ad043e08fc2ad8055153e0a7c03388411096214c42280750c36259c067848b10090156173837509a2031c2ad837706ba12c41c780270052037c045817502e62c941a0850308a215c403a812f00aa2c8a03ac07510a1022e173837509a2031c0458060818f000c168800711160fe42d3879881170dd4258838f004e00a406f83410a0611442b88b7d171e2e145c18431233101d6425878110a6213c08d88e280c32e243568b1480af009c06f92330056000c04d80eb005217d420f8049a9560ae2013c0610092009c20982e700e9014e08180e71165009e0138057009201840158003060e48c40298d252a16029420683e5270e01a40638045274501a610886aa804f012425480610056022c20983e9004e1aac10880a50216049c1ac405191662294441885d029e04f2013c04901160fac01483e500ae0144030800308260fa420682cf07ee134c92880c7008a009c28381a500d204c45b140699cba019c0148879027e243c48a8b8f171a157c8d4402789a6210442a87a90f0220cc42c8749206e114c1b7819105021924853862f00d2009c0b092e7105d031e26984b10006155c04c868c8117015c02483f70952))))) (q (q (q (ReplayFast.packedGroup 6 0x14014800700ae00f42ad86d700a2499402f88b5008a2c9202bc00520c6009c003852306fa016c97b80bb00ae01742d28b1c80bb076c59240578a32009a01ec02d0156009c002803d00a214140fa805710420dfa02bc0050a0a009c0158053a1ee01b4a47403d805a02ac1098027095213040029063005202b40c3803d03ea184445a9343008b001405d81ef09a203dc39a8832807b00140568187005600a4426911324ca0fd415688b500e602ec67d402d804e12a4002802b0052042c04e810d013e00f415a8523017a01149858051030e22d40c3800520c600a4003831b00a60c4c9ae940b005a329c7538ec91d5a075c75a405399f6005c7bf4045800a00a4258857f07b2184201ec005013e00ac086809d0216009c01484b1030600f42bf935b0c2100f6015810d0216060c002809f20c6027401380292616014c016803d1956329c6568ca10bf222d449a8379024500f604f800520c64a02016c02d007a2fc4022805582e62e72022c8a10282221a01ec00520c6009c00388b503121ab41bc88a11122225c2d2831b066a158c7b7402d800a418c0138007164a22d40c483790636159c0f68cdb197605d42d24027804e037c0168419057100b601380df01fa0114258838f000a418c013802d01be0ae420f811d0172111426985530079014e002802b005204341a54051800a00a4282850126161b5a022c0df004e104c15c40419a82036a01ec43900a900be0148088804f00bc01e8027005a037c15c8411082e029c0158029019a034ca948040805f001c0228005007a009c07080df0962000c02881450292419c0d181af00ba0ae420884170b3a4f741c9937f005e31ca028c0df057201140138411000a106c20b802b000e036c0708029000641c405487bb290a166c2c985970a124dfc0f080552a0200fc39a4045807a009c070802d000a00ac06f8003022e014406782b9082e018404a8101290a164c0f0804180060254258855903d62d0a01ec02701be00f40228535004e0384016802b017e00a4001937f00c2078402b88c10f6a22cc202846700d235c469f8d510bb208bc45280410fc2038c32b86e500e2014c0ff823c80e3001445880e1248e213445b855b090e0f6a020c02b0052033402040698a6a07844598003073201a41698d4a80d314d40f08061116601c40018069131d01c60148b4680d34c5c0148d171a523f5c68c4057804e0184070853500064dfc022802d01be015c03880691a3501c606f8003039a352c034c0ef05a1015e29a80290942001400382c3073201c44a08057039a1d7c26e831b00d2353c218893a80d3108c29a8ff90941015e0148d2909ba4e840148d29000a001c812893b0862347a022c535004e0014014800700fa0784022806100ae22cc0e781d51c8238e418d931b1c6d015e013853500fa011403081e1073e0e74234802700ae018606f84b1022e0e3a02bc02701be0ae400280030836104417282d128e23d32029c8a311ba14f4468404581be00f620b82b8804f0184028803d005a001401584b1000e042c051906300ee07cc0138553008a014c63981eb019e0334812805700d200a403a8ecc80d331cc0028069192e072c4588b27179a0cc45ec40699e4e005c664402780520184015807703e6037c15c8005007a00b4003841500d2078434f904702c60ea401380d880d3018403b81f30ab6037c015805105720fdc00280a320c6042c01e802d0962155419180692a8652d497c82a52a020202034c00500c201440519063007a00b42588555064600a4147802b00ee15e430880df05720fdc085850500d2015418382090166540432488b111061e2431781fa80d301a40304081800a51c445888bf115208341b086c480ef037c015805105720184051810b03ca00f40168005005212c498581d9290a168415a8047041e14242aa80b1082a134c02a85250b090186028803d005a0014015802901be12c4003810b01520ae420683eb07d2154c98581e10b42014c2848081019e0334812856718e6015c062806100ee3b348998fa2810312c42a981e100a607ac0a1900a806f09a401b8ae880a300ac014800700a2035c06d804184be0102028c0050052037c00380a705720f94013402f83c2014401780dc80ef01d40f081ed045e0374451407596f608bc74a40578b1e1ee202ac1e1000a418c41b869d078500f6015802d007a03a4075866e808308fc14280a4807b037c15c8003012a024c002808d077a0eac01e953f020100f6a8e802b0052037c258800727de411c04180d8805b00ac01480df0006001c01e805700ee020415c860f00aa0354045802d0126187c04a402d81be015c04082b90136105493e80290c1e00f400380770056015406a80d900ea1844002810b005a021c013402d872a001401480df0006001c2fa826b2a86514c2828307008200b457c8af7160e540498c8b008137015c06f80810052183c00380770056015406c80052486009a022c04503b9022e2588413013a15f202ac0df057200f401484b104da17d402a803d01be015c04082b90052183c13685f5010e18442eb80050962022c1ca93ef23ba10541de945321fa465c28682430a3601a415284af17da2e6c5ea8bdf045e0ada045c03d01be015c04082b90052183c13685f507ee1844258855707d6022a04cc84b10820b14422408b8ab6) (ReplayFast.packedGroup 6 0x641738dcc809f011402e8067009e37f45aa8db709be018c7029257095a1eac6f2404f80ce011402e8b5500ca07945aa806300d236846c8804f1b3a0e6426f874280d316b40f28b5900d204fc0dd84df0e261c6c33d8679003204dc7f581291bc62b140c6817502e207440e98569079a0f543594069827e07945a684df0e261c6439f82af16b901966bd83cb00ca35f2033c06708c237da033c05d008a2d540318b490006019c8788d9a80cf0794034806700db000c25a40698a6236bc6e087b31be9019e15e82c11be236bc6ee82711be9018e29485e5092e0bc4160883104a1011602e806316a201146d18b5500da3814038805380323792022cb5500d201b40228087009f365c6d08d9107ae137c8dc4045808a014c6d08d9f1b26013c028405380ce137c02940699af62d5403683cb008a01a2027c139009d01b600190f10a521794128828528fd01765af805d169601cc1e587f1010600646f1806d1b79021e00c8dab1bc636f426f807881070e0424b800904a2089400c839507022d546de81ed1faa06fc34b8f570d7a0c4446b40818e3619e400c8ddf1bc63fb46de4079839a4b42039c00321e218c202ec2bd00ba01cc03c8d8d1b46375c6fe8dc900fe125c702407f827e014203cc2bd00f236746bd8d951b2601fc24b8da080ff0e640e6929d27161ce203cc2bd00f2374c6c0813f1b760d7c24b8dd480f32d2403c813f057a125c03ecb4f03da54bc9a94079857a125c6fd94191b864cd46fd4065857a137c24b806480e701cc6fb80778a620fbcaa3407380ba01ca03ac14f026d01ce00182bd00e643bc6cd4073857a125c5aa807300ea01e426f87111fc22d3c0e6807680f3369c1908db080ef3fac5ac407580060af48778df480e7000c15e90ef1b0d01765aa82ff00c601746eb8e0500e30e641e78db680c30054642405d96a22d5417f806300c20172037d41b266901765aa806900de137c0298d9f1b2636842a1805d00a1014e7f287111fa63f145ae933523de37141758053027250c2037cd9100cf019c6da406d83da073499a94550d26175ca694067a832019a02ec13900b901a66bd8d891b1635f426f801523724ff463a406189ae01146ea8d811b2a3f947e993351b75011626b806900ca3f947e980450e2619ec3888fc51fca3f4c0ba8fb302b201846e391ef26820bac17380c109d217ac15c406989ae01947f28fd300d201166c98da1039a011488a406989ae3f947e980679b6a4cd46d34065885e362a031c46116ad01868b2812522d10176175943080b71c6c38890790cf21c241ca94170255015e38d90790cf20e5409581c1280501560018527215d014e38d8679025205648a94051873207349c58676809f50c4a68930880970be48d0404980060aec7db404783820e54a014045a37215842a34041800642ba01fc0030c0500f629595450cd900de1ca932880630e542118006805f000c878945f0a5a17942c892d304a21b042698521208e096c10b857b0c0e090a016c0031f6d00ae302924d082e1512014c1772019009e1c5938c800f0fbc1c64005802e2c52001c027000614640038005004e000c18d802b06fa43dc1bc82e5030e00b4014802f112220cc28f876a805f1ab40ed4029805a0014015802700060df487b800706360de4172818700f200a40d881450422085c0238189007e06dc7ac88e8805b00ac013800306fa001487b818706f20b94003803c800700b401384a906ba001401584b3000e0104014800306f60c6c022804921c622d40258159006e02440a4873517ce019c01780310faa2114429884910b20a94204811908da186c246828101c216a42ad905e8097000c03280268093000c020802d000a061c35b8048808b009c1bd84d1099a06bc0274003808200a401380050056001c87b8187116a139c001820305f600f618d8b25000a00f44488bcb06622f5a01ec0551711000e0c380050006001c0a487350f0221241fc804b164900a60148611052e00f2020c005005614042828295007a042c125403d805a00a42d5402f830e134400282e51122226c4458833097a335c0178f8d06623dda017c337066a3daa016c02d004e0014015802901be001c01e804106f20df402d831b008a01441f8845101b6035c017806304be08a411f828b0a12147c002800700b6000c16782e5012e031c04c807e80a3001c0028027063601141be837901421464003800500b60b9401481870c1a02ec9a18007000a0c6c172818700f2000c167818903b622442d394c903da3352022c02901be472401384a90056001c06d80d7008e48e2020c02d004e12a4002802b000e0c6c02080db01ae011c01780bd01d21bc2020c041008a061c01e80a1005a001401480df00061144836838b07e20b4c30688b500a202ec9a14051804e00141bd806f01c21efc10f4045804e0014015805321c5010601e802d000a00ac01480df000e140428282950c1e0fc418d8451008100f6016802709520014015802901be001c83180ab0982084c01e955d06f20c6c02285010a0a1eec97b8207005e0c1406d929f08a10116013837906f6001caae8213005212c4022822909960ab455e81f6808b00140c380bb0052011404b8b25099e1eec45a4045800a02ec01580bf0006001c1fc878110a62124402884f09e2121c3828669262100f601680ab0426)) (q (ReplayFast.packedGroup 6 0x3ecc05c8ced002a2c92046c01f0119033600a8b18818f4fb4185801517f2057c7d98c828183323c1858c94803f00640609277003e2daa060c01f014f0054589402d97c200b45f140a38556044a048c42d1741007e00c801e80db005458d401f80da49dc05380a300da03041858091030e052400f8015257a2c6a00fc30b002a2c9400f801522960afc0ba800b24fa2c8c006813f161e0e6c4e740a780da029c060c0a300da49dc1858015164a066457840a380da49dcab04087801a000a036c0b901220afc24b806d25aa108c95e8bcd172a2edc011900f09b2031a036c2bf092e02e40368bcd172a021c09f80a3039a08b499240a3804631240af8fb3018d021e62c93bb1e4501b615f842d010e024400f82bf092e01b496a85c3257a13a427181590a2e028c5d381cd219e04b40f68679261a3d4a051cf811de63c9c95f8f7c810f0afc21680c1057e125c03680870146316c7be8ef11efe3c940f690cc8147008c28b834f2899021e15f80870a2e523c05140c786360d3c5e540c1972a066458040b9802a2c72053d341229502460538bc724ee022600a8b20810f005466c4081878a002203fc2490e0101ce1db800880b70e748e8404b89ae012a00dc01b00b5015e16e91a480970cbc16f82db07063f1a023c43f227d011626d86cf267100be5aa8045008e00bc02b804b009236946d0843109b6486468280658022018e8868ff680b700340054057808e36545aa802f1b4a136c022804b070210c422c8057201e368202bc5271b4a10c46c88d9303c608bc96b404b808e366c01f8044805f011429684630096011c01780451b2236545aa84df00ae365c02d92571b41016e5aa8d9500ae365c26f843b0011015e26f82bd005a10bc6d0404b808e01142968d9b08c6011c6bd802f008a36541608b55005a36846c884df1b2607343889323269900be0238d9d008a14b4025852d16aa015c0178da1073201b415e8d9705b6137c6c8402f96aa364426f802e80af11846cd404b88c63652023c04b16aa011c04880cf019a02440228b5500ae2d8202ac52d08c5011e02382bb005a0112025c047008a012c8bd4047808a0244066804700aa2d445aa80630102015c6e58dff00fe381a02ac091008e01145aa852700aa36046ec8dd31b76136c09f871127561c2468587f100ca468406982eb098501560228527019a02440238b5500e6015426d8057221e04fc98d821d058a016a032c3f327d2031c95480b901da54d202ac05500c901ce1c08b551b1e1d046bf84db1fee3f941ca943f0b71018e1c08b551b1e1d040398d8a808f011c5a84057a2fa53ca023c0cd012201145aa804700ae018a038c1cd07323ff2031c0650862018c38d84ad0c563f34043808926720cb4911915302d605648e0405780c62d842188711095a3f147e691a323420cb4175933923de36d2023c07116aa015429380d108621644031804728a64c24175813900ad011e2c8852700c602246d38db31b563fdc02380c081a70fcc9e840d1803201046f3407187022d543a083cb1b1e136c020852700e1033e5a4808180ca136c04040cd8122011406780cc81133ee47de8088819f2d5403183ed1bf236bc6e0932d23be46a2044c0191bce37840448dbc819b00fc31840c787e6478a062c52d0081030e00680aa8123024402240c189ae0b7c98a8fdc8007000c1f340bb8006055a05ac0032aad02ce00191fe8163000c9b240ad800625c2055c0031f85029e0019460814b000ca2f40a380064b8a050c0032119027e00190ca813b000c835409b8006427204cc0030a91025e00190be8127000c825403780063f22005c003001500be0048037005d0246001852d215e45ea030c1c10d8101160228b4a80a70be48a2404596be014c0228b4900c20e04048853300f902465aa809116aa2d645b08b4f027e136c2188ff727560e5484a8b2c8123024c17c814b16c22d3c59681cb22ca1a5c7fd808a80c32d24029804516aa018404c8b55253e025a030cb5700a601140308b55012245ea04ccdf91bea370403cc4db00f102460489541012f2d8426d8b4f16ba2cb40f69214812312645ab407d8006445a030c3b3226e52dc239845680a72d7c0228b4900a601745ac813f00f9017615d849680a72d7c0228b4916aa0aec24b917b05f22d745a781ed06be073409c8fdd2862135c5ad404596a201145aa805d0122368c02980031c1210c426d8da31fca12b43718fcd202a0c546888c25001a3f0c0304091808a01745aa80911b4a136c04192031b2d0256a79832d22ba4692048c04500ba2d54048809380ca2d4c041c4db01050246022805d16aa2d8426d8431095a3f3418a8fe50dc64054048408b81160b9a048c003165a2bd40068fc3011b0054588408b87a64692044c1752399021e8078db481070f5c38b407389b6403a038d00f1b150176022805d1b4637dc0298db716aa382426d806680d30c947ec405d808a2d2c5aa805d00d2018c1e5871b0d3206ec0388019093a378c0dc8dbc80e307b42bb406996ae018c5a68067895a3f3483683ef065a0b9c99c82eb084641e41ca800680bb01743188003058241ea032c0191bcd018e26d84df1b71017602e804f1bf236bc8d48dc080bb07b46e0804f87de00f2022c05d008a013c6ca8d811ba604fc6eb81e516aa36a426f80631baa466c2b482eb07a6) (q (ReplayFast.packedGroup 6 0x34605a8f36817f557407a40b9817201dc5d340b980a22eaa048c39501ee4002038c43300c5014600c8071027e014405f806d012202e426f80df275603740e680371612020457940b980e2014405f8b95027e015417f80b917410246028806d006e0144038801f01222c0c9df8675178a0bfc7e980e080e30144030806d003e2f5401b8b9b01be2c1a028c0bf00da014406880e5027e01c407c84df00324eac57f8bb701862cda07ccb9300e300640688051017e01b407c84df00e2038c38d81cd018a056407d80fd018651245a140fd817e137c38d80c502b201c40e69449179903ee0ac9449161103e6072813f00a202fc0368b9508062bec0618b3281cb006405f80d100da01840288b9b09be038c5e480e501862cfa072c061160d0346028801f01ca2ee400c80bf027e01b400f8bc51606030c59d81cb07360e2438a91bd17b5014600c80d1017e03e406f8b9301be04fc5ca82ff00a22e7a07cc06101be2e6a068c01901ca01b400f8091277e066433a8bc517ae3f4c17f93e901a102fe00c80f900aa02fa07cc0bf00c201b400f8b9101f2037c036803715f903e67998f211e5a00dc09f8c4b256a19c40cc8f2f05d20d4486c82ff07a60bac2358f3081ef193c80440bf974a02fc030806d003e0e6c07b8b911752137c5d383f32342468c95482eb065a0b2435c8685210600bc9ba950a81ef02fc030801f17222ea407b8bad07362ecc39d82ff176103de26f839b00c23c8c794873b0e363c9ca7280c481cb018400f8bd4817f03940368b35017e2e9c063c0c315f902fe0308b9109be2eb405ac13f21e502c604e808f016101fe00c8bc480df02c423c80b480c311840368061004201bc05d806f00fe0064030806d003e02fc01b80f301be2c0205fc0f3178901fe00c806f153e031c0368061017e007c2d68b97172a116c03f40f385f20aec23b8447016211e4166407f96662a845ce84d700fd031e0378b9101ca018404f80df15f9024600f8b9680df01b4030801f018e03cc0378b93177203dc06180df15fd01be07c801900de2e645e380c301be2c12037c06f00e2073406f84df0e3603140ac91eb16020bfc584406f972a0af424b809100de2e7a07ccbd3172e00645e2955101862c0c0af8fb317ae0ba486c849707a60bac93d8bd881e703cc5d240f780322eda079c0f3175503d6085847a81e7039400c80f31721031e06380f5003e2e645e980eb167903d65d580c7818e03d400c806100da2edc59b82bd268253b41e983f3178207b48488497177d03d60638ba481df0fcc3ae40c78032031c07784df01e6038c59c82bd00e2125ca8040f3974e137c15e8497085e2ec2077cb91172a0af459993df03da0242063c01f178a0af424b842d018e1afc34c80d080ff072c3888fe51fba3f847e981e903ce4e9c09681bd027601fa075c1cb00e3137c06e4061803203ac02180eb00e20af4030801f005e125c5d58b9926da2f82075c46101d5035e5d38bcb179a135c06b40eb80c22f1a06bc1cd01b9031633c862b21e901c6030801f178a010c5e9406181d6007c017806100e2035c06284df26da00640698bcc818b006403680c508b62e5206bc05d00c103165ce84d701a62e52038c06101d6006400f805d05762f1488e954107a610b45ec8bdb167607b48484061803203bc075801f005e035c03080f100e24db45df407189be08b421980711fd2457c7c085172532538ca4e406189be08b42198061018a03cc86e91c7177d03ce7d58f50818b01c47d58fe91efa03147d040618a52137c1168fab1fd201047bf80dd0bca018206bc0ef01d6007c017806d01ae03c45c9843301e60ba486c83d305d649ec5cf40f39de607341cc85170a3a487a078c5172879035e06b80f106923b82078c433173a135c8078b9e81af14d417f84331de2135c7fb839501ad03be00c80eb003e2ee40778bc517b2073402887ab02664422077c2ff178903ae00c801f005e2e4403680ef01d655045d4803701be3122075c01f00da00bc5c880ef17522e9c15e80c3092e2e9421980ea81df03bc5d4843309be01740698d4d24323c9a077cba9174a137c219900f17620bfc5d340ed81862c2a075cbb115fa0c9480340e780322e9a072c01f1751038602a80d080db0064ab0801f00da00bc0668015163e137c07080e3161e025c15e8b1c81bb1c6c06e8fdc81c7072c9d581331fb9038657880df82be137c38d90f30c5604c454e40dd8cf204cc09540db801a028206cc6bd1ff60b2c1648385070e11fc22f83fb06ce258a06bc0091de501b600c801500da01dc58e40cf8582125a023c531008d02e61af8b9e80db0064036408983ca5522036c08900da005406784330172003c02a82d3072a0e1c37395610d322c648a48b2881732c6c219956109be02e48078b268173137c910800880df0e64037406d811201b400f80150172015458f82ff01ae2c9c9c48b2906be2c6206bc1210a2e4d9c069c2f921b503465d48bd9266a2f6a036c06d01a2033c19280890866401c00a9005072a002459340cf803e005458f40c787360e646b5408d80323bba00fc01f24c20064067808c803f006406980c7003e4ea41a68b6a803f034c063801f24ee360a069c0a7018f4f5c00f917b24ee031a067c01f24ee2d4a063c019003e033c01280c72845033eab080cf01a3005457840cf82be) (ReplayFast.packedGroup 6 0x1a149a48bb48087010c026c00707da0fbc15e810b00420274a85875d042607dc156828d050a017c02c91ab068e01ea021c04d00ee001c1f683ef05d203f489b911d253e010c054950101ba2dda021c30d03da0e8426d84d7008635d42b6838881fb0c34017804d00ee001c1f683ef05d2040c07e81ed1781040e26d84d71ec903f67ea8231178503ee0ba91fa809b01341f7800700ee00c617480a30061014e03b83ef000e14ac336940b071e462c08594e8809b0c3403b800707da0fbc17480fb2682014c83693db065a03f4017804d1d4a3a7c95d8ea2809b3c7c78d8f1d009a3b3a07ec3b129d903ee18680fd01f503fe312815f16f503f6003807707de0ba4051906305ee0cb49ed875b075903ee1f7800705ce478c252927d083a542c3aa40f9886e08cc8004043808650ea033c0671d5a135475940e581ca072c07c40f780f23892056c2331f55023e1f68f96809f03fca0e84d91f2500f61198fac800f00f4047830b198200f4047830b015a324427580fd194641b402783ed280233940f681cd26a6001c67040ad811e0c2c01e80151705023e056808f01ed030626a8104811f00041f792a9228a0c74225808f060502b6060940f018203ec0568c8d193a000c6008199195d040600a8e0c815b030407d8077002a0ebc26a80ad1b26480473c40c181f601dc16a81010206030400a8e188207040c64480ad07da322c63a92bf1931040e5bc8015015a0fb47058d7b1c3a450c1e3410181f601dc0808103194e33f41f68cb7233e33ea081c103002a041c0568d9e820f0fbc0018e83187a13740af94e11ec23b140e5940b1a65040e00a8ec8820303ec03b810102061354056800307da041c0708c7927e632ea083cc9b18ee2ff40af93730c5642c2081ccad015a0fb465e9133190e340426c91268203040426a8103020b08bc8f24103802a2dea080c0fb00ee02b408181010341040e00a8e86820308b401440fb807a03ec01e8cc1020600f40808ca319c630140cc8cb2820300f403b810081f703ec6484103807a330403b803d0206328c6748ce3013613541f6802f0e36339c1188046820700f4080c10101fe00f400a8ead1cfe05e48fc4101802a3aca07fc4dd283903f6651802b192103ee00a8e1281f3073c70d40e59a2a073469a40e1845e3eaa05ec517024102e60da8d22807b01dc01e40b389be136c77540a989ae136c7d240a389be135c26d8f0e80f3137c26d8e30807b013c01e404389ae136c739403d87da02cc01e80430152332c6628ccd191a332409f84db239e466a021c0b3007a0c340518015162600f48a282eb00f204fc02181cd025619c47f087190e2245ac26d8d008087334c0218cfe80f300f467a8cf700f233ca059c00720da0c341f792a906ad001e15e851722a652c4271826b0166001a051d06d228a0fbc17b80e10aa24a7c2a080a3017902a600a803c811f10742a8403d80ee0fb401e8b8c8087136c018403d808a00f438d8699011e010c0278b6316fa02e45c581e10b060fbc0e6911503ca1b2c054930b2452298c2b18a5c81730fbc5bf801105320ed48269062811f00c4022c4db171d00c62568fcd0d7a0fbc173906d05d60cb41648031062d010e5be804316f641b419683ed061a023c05c8cad18ee32ac117843723ee4aec022816b286a329a05ccb8d22aa2e3c5a584f7086e47dc0728b88811f41b40279341017100e6047803881af003c31040b185560a2201fd25f098d009e2388026807b00f401f8b9a807b0c341f7906325520d5c5be83ef20c60cb401e830d016200bc5c782311f761b347e98b631fb62e2a058c3ef2682418c501803d0161019e26d84d71d91013621b90ec807f00fc1868067005e0fbc836803d065a2d8c5c7822d086e3eec8fb86cd0ca23f4c0658fdb009a32a2033c3ef007e137c07c8e171d8608bc0338e9d013e44dc61d80d71d7d019e26f806681f30fbc186934120da00f405cc0b901ef0fbc954835720d9035e0af8694807f0fbc18680d7005e03dc01f9063065a03e47a08f43078e331207cc3ef09be447407c80671e3d03e626f90ea81ef41b41968e911d323a4c21b823323ee0396a1b804481af035c1868c9d1d223a6419a81772a0a14bc3918e9681c312ac22083ac81af41b48a283ef007a3a4474982fd0173280c058c4412962001a039c02101c901b60158b6a80c300ac5b74051803e00ac5b640478d323f9a015c06100a200ac00c8bdf00ee2f22015c01900e614c4160802b027e02c4036801f0172011c99582b9178a470c1f793db089a416ca0582f505c60e541758bb926762f6205cc02b0172007c59d407380a2007c5e9802b8032038403b80e1027e02c401580d7179e07b49a981cd00e62f3206bc0b9167100ae07085310172018492183f11672502c01580d681d704fc07540e180a22e6400c80b9027e02c4028806100da007c26f80e101d73fa4389871b0cf603140a7916881c303840178be300422f1c072c3f32342542c954841d26ea02eca7640e189be08b4339815f167a2f1c0618b048173038405c80eb01c2014400f8bd2817302c409f93a70cea3f4c18c81cb00a201b400f939501ca0064a7c9173017103967c48f8500324fa47b440e181c20394075c01900ee2e52072c0eb01610386058805101d62e6205cd369005d02c600c80b880df11348c280b100dd)))) (q (q (ReplayFast.packedGroup 6 0x3ec075800100220392020c07301190096000801901ed000600880410fb60b3c84a904f295e00fc28a83090082413c01f8011004a4af400580010086014c00c822f1f56024a029c01918920664792404380322f42020c00b0082507c06980430576006c029804d01a23132029cf9b016a3192021c043009a330a021c05b1eea005c67740418016034c0218041007203cc029904f011d014e06a80628083413c069804300a6002c06b804100ca03ac047c101011e318c05a8f8e80cb0194031c4df00220aec031843301be0274613405381ae44e484a904f077652bc02080c88087413c069800b008600e40298091252e0404047c22f011d024606a801501da03f2029c011212a025c1ca809101fd010e069800b0086014c94b84dd009a040679680b51895014e00880530202137c044410189be005c67b80ed816a303a029c0d70022014c032c43109be0192029c4df0146317405a8f7a8087425404b839501da2d54021805281ff014c5aa40ed803242541ca931b01da3372069c011294a035c06940fd802a33c40cc8c0681f7035c00880a281ef00448a08b9481e70aec00d40ed8022028c1e0929a81a7004406940eb80323dc2072c0191dee3bbc0448eec81c31454184404185d201048a8811f0a65028e8a880a324fa47f2056c0151655002e01980110576002c070801101ae451c15d8033013a00bc07280eb1cca02b471340eb81d650ac71240eb846650ac7d58e5a81cb0d448a8953a81c301e4735803300220aec031809d0e81016e003805a80e7001c0394085800e021201ec0070079035e1e0909481ab10c4032403f861653c417094af223a00fc03e82b32959034ea6b93dd0571000628b94b109e6000416940cb81022f7426e8b9680fb138c28a807c81931464184407980f203dc26e8e608167136c84040978576025a012c0250b7502a626e8bf2809f137402740a78ca23f4c371806b846210d4947806b037d028e501953a81273df46f093bb18b50246038802e811f1c6c7ef862b21d2317a03ec4e9074a138a03dc0131ce501ce76a802d1df1016e7c5802d1e79013e11790e8807b021471c40398146013a009c4eb002500c61cd93272819004e0188461002500c60198b6716ca004c03d805b007200f4018830d005e08b426c82bd21ba18ac34c8faf037a125c072405b810a007c70a4031a4ee00c201ec4d9007201ec0099277005e02141168b6d01a610cc02a803d257e2dda01ecd151c2e387401e80d700120244614403996ce004c03d803916ca518c0428b2f268a2da201cc02100f6004c93b8085165e2d945b184d902ea03cc5b88093013e042c0398b7703da08e48148b75044a002401c80d4807b386c072805a8063347c9a28e42802725ec009800716d5004e03e803116de01f40098b7916922d94597803d162501f603e8b66810b00b472c407d80f601f401692771cb101f65bc807b24ee50ac5b6403d886a135401e81770d121a1c0648ffb1fa60e1c04285128067029c5b14013802601ec0198031005a2de45b28431045e0f44589403380f6004c0198b67005a2de45b28595272e2da2019c07b00262d9c03e8b7916ca00b40238b6301f607b40398b768027004c0188b6516f208bc0608fab1911004e0478b6d01520d3401080930066004a054c97b1c6a395c71180e11c21023e5b6897b16d60d3495e912d01e90226218806280df0b04037406b8112032a019c2bf013a042c01291e721ee00cc035818501a9002e011800a81170afc04b407d80fa39cc26c8e3080fb137426a8e2a80f7451c5b1404580f600ac022808f09b62fda023c43105f243540454045808a011c17c807b0056001c0f6808f09b6135c03e853302962fcc5a383392861023e0168045220a011e03d804709b6137c0158ba2808f011c03d802d005650ac5fb4047805a011403d8015011e07b418680a9008e00bc01080bb016603ec075907d27fa2f9a059cb9b06322cca023c231008e4372054c02b17da03ac5d1408f805650ac595408189be136c5d1407b80f600b4a158b8e80f701ec26f8b7a80f73f947e9804500f6072c0de8b7b01fe455404f8af880f7011403d8b7b0e223f840af812d1662020437a407b95f200b4186915f013e00ba022c045005a01ec047802b17ee136c21880e3095a2d147e68015062a03b4594408f83da00b49ef8015285600ac5a38b2b01862c3406f8ba280f72f04022802b005a02cc0f68bc3172610c400a80fb20e62c6c9fe8bbc808b2dfc186802d011e01148af84ad005e4e2c1cd82bd16f62cc403d809715f1023e5bf802d061a001c15e8b7b09be01ec8af84ad15f200bc9c58497012e458a016c00716de023c01684df000e0af45c280df160a025c0718b3c811f001c5cc402d805a001c5b7402d800e0c340178b99045a137c00382bd170a4db47f4802c80bf0e7402f407b864a137c25690e10d7a0cb4285926280ef0c9410e406782be056a02fc1cf23a1014e7fb8435252d013687281352351010e00a932080630404646400787de001ca06804d00622d5401880431752001c1f683ef05d200c4029807700be397c7c88f952732023a02fc04f1fd208c45ee404380623a34029803100ee001c1f782e91d66019c70993931d5d00c6003807700860fbc018405989ae2fca021c30d00ee001c1f782e9009a010c7a3802f1f72) (ReplayFast.packedGroup 6 0x5c58a802301762cc202bd2bd0396005c58a802315f24ee418e822f22aa113c5c740518086014402ac00727490146186804300a202040178af9013e00f40768b7e80a3010c1868b7d00aa2e3c040805080ab10c402786891f9a3fec02b933880872dac02a8b81005601340214055aabe2e02001c003005d0146006802e807f00fc739401b80623a4a003c01b00a2001c5ca4053818a0232028c01b08c2001c5c0804d17a1006e4bd801916f62df42308b8f058202347eb862b002e072c0278b1515f2006c598402183da0082025cc3d000634ca01ec03d15f1011e0068b8e807b000c598402d861600b201dc0f30061009e18580848043072c069401d81ca01e2006c00d005600742308b6e803b00ac00c8b6b0056001417f807b16e90016015800516d100365be93d7001a2e0c010803b003a00241ca80e3003a033c9d2800c803b00140068003003a04049d2918522e64df423c8017014241bc58a401d80060034211844d003a2e2c06b8b8b00da34c200ec44d001a4e940018005089a018421183870dc21a14004844707921064013800d015a0cc400e403b800a2dfa012c089171600241ca80e280432e0c0068005004230dc0128c390112012c5c58c3d00120e5407380f11875009600b806f162900865c18005001a009401d8021171500ee0028b7f00120e54034402592f60032010c1cd00b601c40af8e7a801b2e0415e842d0019004687b82e506f603d2006d3d717020af424b8b8b17060114006807b007900367078005801a2df4008800d27ae2e0c0028055008a2e0200ed50b16290046006800500aa11d470680331c2a384470e802101763454023805d017a2e2c02f8e16801b0004015801316e600ac5b3802b00022cbc23a805500ba00ac0328005001a39a473a8e55073a0324174400d80ba00ac5ba81ed01a9001600c800500ba2e2a002c475170a001402a800d073a01f45c6400d857602740088b30800747ac00182a9001a42ac11d8024801b108c00180e9003a00ec253847123d202c402880e9003a0034871916c80a347a40e0800d003a03a4001803b0116056419693830186043c1fa822500a2032c03f40519706014499c8e0b1fc639e2028c6c90da23f84315812d0152382a01dc08b00060aa402c823b07ea0a5c04b803b0a5249d201dc2ab0552036c0ef81048007014406d80e9003a003404d803b04ba42ac9c1800308a20194029403b80a200cc0ac81030075016606d8058807748b405b803b04850166228802480a300740838263021601441218ff300b1041e91680e9003a1bfc05b825d047e00ec8684105a3d20efc9164103838201c201dc0e9003a003401d81ab23d504060448b8a81930f4c06440ffa4ee2c5201cc055008900c601c8030815f00e4057405f8072017a02dc03900b503f601c8fb481f700e498740f7807243a2034c03900d103ce01c93e0818b00e406240dd80720372076c039288903ae01c8fbe81cf00e498e40e580724812071c03905b5038601c90dc81bf00e48af40d78072403a06ac0392429034e01c8fdc81a300e47ef40cd80723fda065c0391f8d032601c90b2818f00e481440bf80723f9205ac0391f7102b601c8316815300e40aa40a380723f5204cc0391fd1024e01c93c68123056c58a408f839a5422046c0390e35022601c8426810300e4840407d8072478203dc7ab00f300e425640738072038a038c0390c4901b601c839f1f8e0b6483c4065805600ca030c39500123a6a02cc1ab220d014610794c4808f004c70c4039808e00e400f802b16da011c01c802b09be2d9201cc0cb0072011c028830b2abd00e626e804700b200e400c803f1ee1016626e804700a20c2c0214051a8421364054404796f6137c5c1804700a2011c939800480a30c2c5c04049872a0e640048e84808f2dec26c8b88807f2de4056830b17ba2ed49f48044805b011c1618061009200fc01693ab00622e8a01fc00124ee0142016c02d007e0c2c5ee403f805a011c15e8bdd007e53c404c807c805b0c340168078809304fc5f6402d89ae2ed40168bf2808f016402482c305f201b40238bdd008a2ed2023d12d008d0166161806505f2001c5f28bf5073a00fc5ee91a105ce04841e9851700b242ca036c06121b200ca032cbc300022d1a016c02b002a00b400c8065009a2e52016c02d008a02042568ffb012a4fa459540658056010a026c04d09ba00c2031c007005a3aaa02dc4ad0d7a0b1a029d2811629011e1dc94f0806303340738063008e014c018805b15fa021c59a405b80b62d9a031c0cd16ce011c029802b01ce2ed45d49443043a2cd419280c6808f2e94073804700a62d9c01592bd176a50ac5d44047819a039c93b80e716ce014c0158afd176a2ea405a80471759014e02980e680c33934000807a80b71c6c0af80c480a7001c5d54051802a2c3a020c021021643641a880be804b03a400e947b2155002e15e809c80034a7c005800100560094030804109be3882020c0010056007c01982bb002202740178071004b0144000400b80220004005802b003e00cc15d809d005e014404280d7014601c426f84d71c55002e00c806d00034a7c008802500021f6c1679095209e52bc01f80e08003413c012800100160044020805300721c447f085c5174604ac02d81cd01123bf202dc0d51da50106000804080a7)) (q (ReplayFast.packedGroup 5 0x30a468a8b831c3e038432a80f8800b001c001897b00860c2c01983510016000401b8011005e01743a0845905d20f4c018803f004e4fc40f18ff10266278a000c0050006002c5b18001002600c44bd8043003e00b418580b91fad0016001800b16c60004009897b00860b0c026803b007e0014017400b96c6002c0038b6e8017006c019802116da0c34005802f0102003a005c00d0066006402190d905d20d44005840f008243dc01a915327cd0036001830d00620054116802f045e00345bc401580060c3400a803b005d0056001897b008600540ba8b72802b000c0188033018e07940f680ef16ed000e5b280171726007400a8003001200ac57d8b9700ee2e8a00ac0152abe002200ac01d002a008605f86e300460d347ff940c802f002400b813f011a19e401093a71721008600480011665005e00b801d001200acaaf8b9b172e0a1c5d140178012006c93b8009000231a40399432801f037c02140038006010c00c80088007000c00780ab002b2c5c00a80088007005c004800300e63b3a001c009003a005c001809305d6468400d401796660074043800900562e8c00b8b96803b001c5cc4003800e2e64004802b17462e4c0018ba1003a021c599401d80f20e6c05780568007002400e8eff1752008404c8d3d0462000a00ec01d1dba0114a2180431a8e02cc001401d8012020ca218043002a011469c80c3195d006e00c8042801300245bd4017817e1b8ca7991a505ba025402140098036002400b804f003a2e0a004cb7d001200941178046804b005c1858009011a18ac34c80f7037a072c025802901fd006e00380091d023a3c00b800d00c60c2c5c78eb5045e030400d4009800e00247408e8f1b36005c116806306163ad4014801b81fa2c540af91bf187100260048b7d1696029c05f4009971e006c01c8b83004a3a2473c801706163a4c0048b8b01ae0e6421180fb063e00f461a40099cf2005c1858009014a0e540668423036500965c7801b00a2015473d804900f2009402bd38b0085015611680d117161794a2580fc80a32e3c00d80391b2a2b0455f807901b20e541cc8050803700e45c1805d1716006c6c98d91257a023460f8679011d006e02e8b8b003603441168b7a80374af473c8c35002e057c185801a80730c3401780550072015c73c40398072020402140558866015402bc0df002d015673d80490199013e5c184330862011c017403d80ce2c5200dc01f1cf2006c00b92770121005e021805516fa005c5bf80791ff6023434c80b51f7a193c0768057171e013c01e806b1695015e021801700aa00945bf405180122e2a00bcb7d008601445c180570086) (q (ReplayFast.packedGroup 2 0x14001808d0cfa002406e800b024a01d4051400b80020014003800301ba04d40db80ea8013001400080530005001e0028031000500160048001801625ec02180330002004c002845b16e50006000904f001500160098b73000e000c009800b000225ec0218033006e0c2c02e83510022052401780051c2a) (ReplayFast.packedGroup 0 0x1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35852 : (runProg 6 (evenMask 217) (s35852,get4 s35852 0) p35852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h57 h68 h73 h75 h82 h83 h85 h89 h102 h111 h114 h115 h117 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s35852 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4182,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u32 Z1420 32),Z5411,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z6890 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3235,Z7484,Z3235,Z3235⟩⟩,⟨⟨Z472,Z4366,Z472,Z472⟩,⟨(R u32 Z1581 32),Z5711,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),Z7075,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3515,(R (R Z7571 u83 83) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z724,(R Z4554 u102 102),Z724,Z724⟩,⟨Z1858,(R (R Z6722 u4 4) u68 68),Z1858,Z1858⟩,⟨(R (R Z2834 u115 115) u117 117),Z7172,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3756,(R Z7666 u85 85),Z3756,Z3756⟩⟩,⟨⟨Z1194,Z4953,Z1194,Z1194⟩,⟨Z2083,(R (R (R Z6809 u4 4) u68 68) u83 83),Z2083,Z2083⟩,⟨Z3052,(R Z7401 u82 82),Z3052,Z3052⟩,⟨Z3986,Z7794,Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4230,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1458 96),(R Z5455 u102 102),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2292,(R Z6934 u85 85),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7501 u82 82) u85 85) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u75 Z548 75),Z4418,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1634 32),(R (R (R Z5983 u4 4) u68 68) u85 85),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2469 48),(R Z7098 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3589,(R Z7594 u83 83),Z3589,Z3589⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4606 u102 102),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1925,(R (R Z6741 u4 4) u68 68),Z1925,Z1925⟩,⟨(R u118 Z2879 118),(R Z7208 u82 82),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3820,(R Z7697 u89 89),Z3820,Z3820⟩⟩,⟨⟨(R u96 Z1229 96),Z5006,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2158,(R (R (R Z6827 u4 4) u68 68) u85 85),Z2158,Z2158⟩,⟨Z3094,(R Z7420 u83 83),Z3094,Z3094⟩,⟨Z4038,Z7849,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4274,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5502,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2328,(R Z6969 u83 83),Z2328,Z2328⟩,⟨Z3418,(R (R Z7521 u82 82) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z621,Z4462,Z621,Z621⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6299 u83 83),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7120 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3649,(R Z7621 u83 83),Z3649,Z3649⟩⟩,⟨⟨Z996,Z4666,Z996,Z996⟩,⟨Z2006,(R (R Z6760 u4 4) u68 68),Z2006,Z2006⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7232 u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3854,(R Z7721 u89 89),Z3854,Z3854⟩⟩,⟨⟨Z1307,(R Z5160 u102 102),Z1307,Z1307⟩,⟨Z2180,(R (R Z6846 u4 4) u68 68),Z2180,Z2180⟩,⟨Z3135,(R Z7437 u89 89),Z3135,Z3135⟩,Z4090⟩⟩,⟨⟨⟨Z353,Z4322,Z353,Z353⟩,⟨(R u96 Z1549 96),Z5646,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2351 48),Z7014,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3458,(R Z7545 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z692,Z4514,Z692,Z692⟩,⟨Z1796,Z6543,Z1796,Z1796⟩,⟨(R u118 Z2775 118),Z7146,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3701,(R Z7643 u85 85),Z3701,Z3701⟩⟩,⟨⟨Z1112,Z4732,Z1112,Z1112⟩,⟨(R u48 Z2035 48),(R (R Z6792 u4 4) u68 68),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3009,Z7253,Z3009,Z3009⟩,⟨Z3874,Z7753,Z3874,Z3874⟩⟩,⟨⟨(R (R Z1357 u82 82) u89 89),Z5363,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2217,(R (R Z6866 u4 4) u68 68),Z2217,Z2217⟩,⟨(R Z3182 u54 54),Z7457,(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4198,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1430 32),Z5433,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),Z6897,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3252,Z7488,Z3252,Z3252⟩⟩,⟨⟨Z497,Z4378,Z497,Z497⟩,⟨(R u96 Z1601 96),Z5737,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R (R Z7082 u82 82) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3524,(R (R Z7578 u83 83) u89 89),Z3524,Z3524⟩⟩,⟨⟨(R Z749 u11 11),Z4566,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1869 u68 68),(R (R Z6728 u4 4) u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7191 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3761,(R Z7676 u85 85),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4979,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z6814 u4 4) u68 68) u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3074,(R Z7407 u82 82),Z3074,Z3074⟩,⟨Z3998,Z7801,Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z261,Z4246,Z261,Z261⟩,⟨Z1480,Z5467,Z1480,Z1480⟩,⟨Z2303,(R (R Z6946 u82 82) u83 83),Z2303,Z2303⟩,⟨Z3326,(R (R Z7506 u82 82) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4430,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1643 96),(R (R Z6023 u4 4) u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2481 112),(R Z7104 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3614,(R Z7603 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z4618 u102 102),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1948 u54 54),(R (R Z6746 u4 4) u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2924 113),(R Z7214 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3827,(R Z7703 u89 89),Z3827,Z3827⟩⟩,⟨⟨(R u96 Z1238 96),Z5016,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2165,(R (R (R Z6831 u4 4) u68 68) u89 89),Z2165,Z2165⟩,⟨Z3103,(R Z7424 u85 85),Z3103,Z3103⟩,Z4058⟩⟩,⟨⟨⟨Z309,Z4282,Z309,Z309⟩,⟨(R u32 Z1521 32),Z5598,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2338,(R Z6983 u89 89),Z2338,Z2338⟩,⟨Z3436,(R Z7528 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4476,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6345,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2673,(R Z7125 u89 89),Z2673,Z2673⟩,⟨Z3661,(R Z7629 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z4682,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z2013,(R (R (R Z6779 u4 4) u68 68) u82 82),Z2013,Z2013⟩,⟨Z2978,(R Z7237 u85 85),Z2978,Z2978⟩,⟨Z3860,(R Z7730 u89 89),Z3860,Z3860⟩⟩,⟨⟨Z1314,Z5177,Z1314,Z1314⟩,⟨Z2184,(R (R Z6850 u4 4) u68 68),Z2184,Z2184⟩,⟨Z3143,(R Z7442 u89 89),Z3143,Z3143⟩,Z4102⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4332,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1559 96),Z5656,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2361 48),(R Z7041 u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3464,(R Z7550 u82 82),Z3464,Z3464⟩⟩,⟨⟨Z702,Z4522,Z702,Z702⟩,⟨(R (R Z1817 u67 67) u115 115),Z6641,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),Z7151,(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118)⟩,⟨Z3708,(R Z7649 u85 85),Z3708,Z3708⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4768,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2044 48),(R (R (R Z6796 u4 4) u68 68) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7265,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z3878,Z7769,Z3878,Z3878⟩⟩,⟨⟨Z1371,Z5377,Z1371,Z1371⟩,⟨(R u75 Z2224 75),(R (R Z6871 u4 4) u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3191,Z7464,Z3191,Z3191⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4212,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z1444 96),Z5441,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R Z6903 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u111 111),(R (R Z7492 u82 82) u83 83),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z504,Z4390,Z504,Z504⟩,⟨(R u96 Z1605 96),Z5768,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z7087 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3543,(R (R Z7582 u83 83) u89 89),Z3543,Z3543⟩⟩,⟨⟨(R u75 Z767 75),Z4582,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1879,(R (R Z6733 u4 4) u68 68),Z1879,Z1879⟩,⟨(R Z2864 u54 54),Z7200,(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z3765,(R Z7685 u85 85),Z3765,Z3765⟩⟩,⟨⟨(R u32 Z1209 32),Z4984,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2134 u73 73),(R (R (R (R Z6818 u4 4) u68 68) u85 85) u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3080,(R (R Z7411 u83 83) u85 85),Z3080,Z3080⟩,⟨Z4010,Z7813,Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z276,Z4256,Z276,Z276⟩,⟨Z1485,(R Z5475 u102 102),Z1485,Z1485⟩,⟨Z2312,(R Z6956 u82 82),Z2312,Z2312⟩,⟨Z3337,(R (R Z7511 u82 82) u85 85),Z3337,Z3337⟩⟩,⟨⟨(R Z588 u11 11),Z4438,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1648 96),(R Z6115 u82 82),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2519 113),(R Z7108 u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,(R Z7610 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R u3 Z942 3),Z4638,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1990,(R (R (R Z6751 u4 4) u68 68) u83 83),Z1990,Z1990⟩,⟨(R u113 Z2936 113),(R Z7220 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3831,(R Z7709 u89 89),Z3831,Z3831⟩⟩,⟨⟨(R u96 Z1245 96),Z5090,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2169,(R (R (R Z6836 u4 4) u68 68) u89 89),Z2169,Z2169⟩,⟨Z3109,(R Z7428 u85 85),Z3109,Z3109⟩,Z4066⟩⟩,⟨⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u32 Z1531 32),Z5611,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2342 u111 111),(R Z6989 u89 89),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3446,(R Z7533 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z654,Z4486,Z654,Z654⟩,⟨(R Z1762 u114 114),(R Z6373 u82 82),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7133,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3670,(R (R Z7634 u85 85) u89 89),Z3670,Z3670⟩⟩,⟨⟨Z1046,Z4698,Z1046,Z1046⟩,⟨Z2022,(R (R Z6783 u4 4) u68 68),Z2022,Z2022⟩,⟨Z2991,(R Z7241 u89 89),Z2991,Z2991⟩,⟨Z3864,Z7737,Z3864,Z3864⟩⟩,⟨⟨Z1322,Z5342,Z1322,Z1322⟩,⟨Z2188,(R (R Z6855 u4 4) u68 68),Z2188,Z2188⟩,⟨(R Z3155 u117 117),Z7446,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4118⟩⟩,⟨⟨⟨Z395,Z4342,Z395,Z395⟩,⟨(R u32 Z1573 32),Z5666,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z7049,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3489,(R Z7562 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z714,Z4530,Z714,Z714⟩,⟨(R Z1840 u4 4),(R (R Z6713 u4 4) u68 68),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2797,Z7159,Z2797,Z2797⟩,⟨Z3719,(R Z7656 u85 85),Z3719,Z3719⟩⟩,⟨⟨Z1159,Z4913,Z1159,Z1159⟩,⟨(R u48 Z2050 48),(R (R (R Z6800 u4 4) u68 68) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3032,Z7277,Z3032,Z3032⟩,⟨Z3882,Z7775,Z3882,Z3882⟩⟩,⟨⟨(R Z1385 u11 11),(R Z5384 u102 102),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2231 75),(R (R Z6879 u4 4) u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u118 Z3202 118),Z7468,(R u118 Z3202 118),(R u118 Z3202 118)⟩,(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z4220 u102 102),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u96 Z1451 96),Z5447,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6907,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7497 u82 82) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z509 u73 73),Z4402,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1624,(R (R (R Z5973 u4 4) u68 68) u82 82),Z1624,Z1624⟩,⟨(R u48 Z2459 48),(R Z7093 u82 82),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3561,(R (R Z7587 u83 83) u89 89),Z3561,Z3561⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4594 u102 102),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1918 u102 102) u117 117),(R (R (R Z6737 u4 4) u68 68) u89 89),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,⟨(R u118 Z2869 118),(R (R Z7204 u82 82) u89 89),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z3773,(R Z7690 u89 89),Z3773,Z3773⟩⟩,⟨⟨(R u32 Z1216 32),Z4995,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2144,(R (R (R Z6822 u4 4) u68 68) u85 85),Z2144,Z2144⟩,⟨Z3087,(R Z7415 u83 83),Z3087,Z3087⟩,⟨Z4024,Z7820,Z4024,Z4024⟩⟩⟩,⟨⟨⟨Z290,Z4264,Z290,Z290⟩,⟨Z1502,Z5489,Z1502,Z1502⟩,⟨Z2318,(R Z6964 u83 83),Z2318,Z2318⟩,⟨Z3394,(R (R Z7515 u82 82) u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u75 Z595 75),Z4450,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1658 96),Z6193,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R Z7115 u85 85),Z2645,Z2645⟩,⟨Z3635,(R Z7616 u83 83),Z3635,Z3635⟩⟩,⟨⟨Z989,Z4652,Z989,Z989⟩,⟨Z1999,(R (R Z6755 u4 4) u68 68),Z1999,Z1999⟩,⟨Z2959,(R (R Z7227 u85 85) u89 89),Z2959,Z2959⟩,⟨Z3848,(R Z7715 u89 89),Z3848,Z3848⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z5096,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2176,(R (R Z6840 u4 4) u68 68),Z2176,Z2176⟩,⟨(R Z3130 u57 57),(R Z7433 u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩,Z4078⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4310,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1535 32),Z5637,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2347 u111 111),Z7003,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3452,(R Z7539 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z669 u73 73),Z4498,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u3 Z1772 3),(R Z6519 u89 89),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u49 Z2694 49),Z7141,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3675,(R (R Z7639 u85 85) u89 89),Z3675,Z3675⟩⟩,⟨⟨Z1095,Z4714,Z1095,Z1095⟩,⟨(R Z2028 u111 111),(R (R Z6787 u4 4) u68 68),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z2997 u114 114),(R Z7247 u89 89),(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3870,Z7745,Z3870,Z3870⟩⟩,⟨⟨Z1330,Z5351,Z1330,Z1330⟩,⟨Z2206,(R (R Z6860 u4 4) u68 68),Z2206,Z2206⟩,⟨Z3165,Z7452,Z3165,Z3165⟩,Z4130⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4352,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1577 32),Z5692,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),(R Z7070 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3496,(R (R (R Z7567 u83 83) u85 85) u89 89),Z3496,Z3496⟩⟩,⟨⟨Z719,Z4542,Z719,Z719⟩,⟨Z1847,(R (R (R Z6718 u4 4) u68 68) u83 83),Z1847,Z1847⟩,⟨Z2821,Z7167,Z2821,Z2821⟩,⟨Z3733,(R Z7660 u85 85),Z3733,Z3733⟩⟩,⟨⟨Z1167,Z4940,Z1167,Z1167⟩,⟨(R u112 Z2073 112),(R (R (R Z6805 u4 4) u68 68) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3046 u115 115),Z7291,(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z3886,Z7785,Z3886,Z3886⟩⟩,⟨⟨Z1413,Z5398,Z1413,Z1413⟩,⟨(R u48 Z2243 48),Z6886,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3222,Z7473,Z3222,Z3222⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4186,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1424 32),Z5416,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z6892,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3236,Z7485,Z3236,Z3236⟩⟩,⟨⟨Z475,Z4370,Z475,Z475⟩,⟨(R u32 Z1582 32),Z5716,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),Z7078,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3519,(R (R Z7574 u83 83) u85 85),Z3519,Z3519⟩⟩,⟨⟨(R Z746 u11 11),(R Z4556 u102 102),(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1865,(R (R Z6723 u4 4) u68 68),Z1865,Z1865⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7188 u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3758,(R Z7670 u85 85),Z3758,Z3758⟩⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4954,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2084,(R (R (R Z6810 u4 4) u68 68) u83 83),Z2084,Z2084⟩,⟨Z3054,(R Z7402 u82 82),Z3054,Z3054⟩,⟨Z3988,Z7796,Z3988,Z3988⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4234,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1463,Z5458,Z1463,Z1463⟩,⟨Z2295,(R Z6935 u89 89),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7503 u82 82) u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u75 Z557 75),Z4422,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1638 32),(R (R Z5994 u4 4) u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),(R Z7099 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3591,(R Z7595 u83 83),Z3591,Z3591⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4610 u102 102),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1929,(R (R Z6742 u4 4) u68 68),Z1929,Z1929⟩,⟨(R u118 Z2882 118),(R Z7211 u82 82),(R u118 Z2882 118),(R u118 Z2882 118)⟩,⟨Z3821,(R Z7699 u89 89),Z3821,Z3821⟩⟩,⟨⟨(R u96 Z1232 96),Z5011,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R (R (R Z6828 u4 4) u68 68) u85 85),Z2159,Z2159⟩,⟨Z3099,(R Z7421 u83 83),Z3099,Z3099⟩,⟨Z4046,Z7850,Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R Z299 u102 102),Z4276,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5587,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2329,(R (R Z6971 u85 85) u89 89),Z2329,Z2329⟩,⟨Z3432,(R Z7523 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z622,Z4466,Z622,Z622⟩,⟨Z1712,(R Z6307 u89 89),Z1712,Z1712⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7121 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3654,(R Z7622 u83 83),Z3654,Z3654⟩⟩,⟨⟨(R Z1014 u4 4),Z4668,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z2007,(R (R Z6761 u4 4) u68 68),Z2007,Z2007⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7234 u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3855,(R Z7722 u89 89),Z3855,Z3855⟩⟩,⟨⟨Z1309,(R Z5163 u102 102),Z1309,Z1309⟩,⟨Z2181,(R (R Z6847 u4 4) u68 68),Z2181,Z2181⟩,⟨Z3137,(R Z7438 u89 89),Z3137,Z3137⟩,Z4094⟩⟩,⟨⟨⟨(R Z375 u4 4),Z4326,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1556 96),Z5651,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2352 48),Z7015,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,(R Z7546 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z694,Z4516,Z694,Z694⟩,⟨(R Z1812 u115 115),Z6557,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),Z7148,(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118)⟩,⟨Z3703,(R Z7644 u85 85),Z3703,Z3703⟩⟩,⟨⟨(R Z1119 u54 54),Z4733,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2038 48),(R (R (R (R Z6793 u4 4) u68 68) u82 82) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3018,Z7256,Z3018,Z3018⟩,⟨Z3875,Z7763,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1358 u82 82) u89 89),Z5368,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2218,(R (R Z6867 u4 4) u68 68),Z2218,Z2218⟩,⟨(R Z3184 u54 54),Z7458,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4202,(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1431 32),(R Z5434 u102 102),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z6898,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3255,(R (R (R Z7489 u82 82) u83 83) u85 85),Z3255,Z3255⟩⟩,⟨⟨Z498,Z4382,Z498,Z498⟩,⟨(R u96 Z1602 96),Z5738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R (R Z7083 u82 82) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3525,(R (R Z7579 u83 83) u89 89),Z3525,Z3525⟩⟩,⟨⟨(R u75 Z761 75),Z4570,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1870 u68 68),(R (R Z6729 u4 4) u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2840,Z7192,Z2840,Z2840⟩,⟨Z3762,(R Z7682 u85 85),Z3762,Z3762⟩⟩,⟨⟨Z1201,Z4980,Z1201,Z1201⟩,⟨Z2110,(R (R (R Z6815 u4 4) u68 68) u83 83),Z2110,Z2110⟩,⟨Z3075,(R Z7408 u82 82),Z3075,Z3075⟩,⟨Z4002,Z7802,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z262,Z4248,Z262,Z262⟩,⟨Z1481,Z5468,Z1481,Z1481⟩,⟨Z2304,(R (R Z6948 u82 82) u89 89),Z2304,Z2304⟩,⟨Z3328,(R (R Z7508 u82 82) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4432,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),Z6063,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z7105 u83 83),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3615,(R Z7605 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4626,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1950 u54 54),(R (R Z6747 u4 4) u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2927 113),(R (R Z7216 u83 83) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3828,(R Z7704 u89 89),Z3828,Z3828⟩⟩,⟨⟨(R u96 Z1241 96),Z5020,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2166,(R (R (R Z6832 u4 4) u68 68) u89 89),Z2166,Z2166⟩,⟨Z3104,(R Z7425 u85 85),Z3104,Z3104⟩,Z4060⟩⟩,⟨⟨⟨Z310,Z4286,Z310,Z310⟩,⟨(R u32 Z1522 32),Z5602,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2339,(R Z6984 u89 89),Z2339,Z2339⟩,⟨Z3437,(R Z7529 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z4478 u102 102),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6347,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2674,(R Z7126 u89 89),Z2674,Z2674⟩,⟨Z3665,(R Z7630 u83 83),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4686,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z2015,(R (R (R Z6780 u4 4) u68 68) u83 83),Z2015,Z2015⟩,⟨Z2984,(R Z7238 u89 89),Z2984,Z2984⟩,⟨Z3861,(R Z7731 u89 89),Z3861,Z3861⟩⟩,⟨⟨Z1315,Z5321,Z1315,Z1315⟩,⟨Z2185,(R (R Z6852 u4 4) u68 68),Z2185,Z2185⟩,⟨Z3147,(R Z7443 u89 89),Z3147,Z3147⟩,Z4106⟩⟩,⟨⟨⟨Z382,(R Z4334 u102 102),Z382,Z382⟩,⟨(R u96 Z1560 96),Z5657,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),(R Z7042 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3465,(R Z7551 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z703,Z4524,Z703,Z703⟩,⟨Z1818,Z6665,Z1818,Z1818⟩,⟨Z2787,Z7154,Z2787,Z2787⟩,⟨Z3710,(R Z7651 u85 85),Z3710,Z3710⟩⟩,⟨⟨Z1148,Z4793,Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R (R (R Z6797 u4 4) u68 68) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3028,Z7269,Z3028,Z3028⟩,⟨Z3879,Z7770,Z3879,Z3879⟩⟩,⟨⟨Z1373,Z5381,Z1373,Z1373⟩,⟨(R u75 Z2225 75),(R (R Z6872 u4 4) u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R u118 Z3192 118),Z7465,(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z4150⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4214,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u96 Z1445 96),Z5442,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),(R Z6904 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u111 111),(R (R Z7493 u82 82) u83 83),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R Z506 u73 73),Z4394,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u96 Z1606 96),(R Z5797 u102 102),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R Z7089 u82 82),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3553,(R (R Z7584 u83 83) u89 89),Z3553,Z3553⟩⟩,⟨⟨(R Z774 u111 111),Z4584,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R (R Z6734 u4 4) u68 68) u82 82),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2865,Z7201,Z2865,Z2865⟩,⟨Z3767,(R Z7686 u85 85),Z3767,Z3767⟩⟩,⟨⟨(R u32 Z1210 32),Z4985,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2135 u73 73),(R (R (R Z6819 u4 4) u68 68) u85 85),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3081,(R (R Z7412 u83 83) u89 89),Z3081,Z3081⟩,⟨(R Z4014 u102 102),Z7814,(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨Z284,Z4258,Z284,Z284⟩,⟨Z1486,(R Z5476 u102 102),Z1486,Z1486⟩,⟨Z2313,(R Z6958 u82 82),Z2313,Z2313⟩,⟨Z3339,(R (R Z7512 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4442,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1649 96),(R Z6127 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2520 113),(R Z7110 u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3619,(R Z7611 u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u3 Z944 3),Z4642,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1992,(R (R (R Z6752 u4 4) u68 68) u85 85),Z1992,Z1992⟩,⟨(R Z2942 u89 89),(R Z7223 u83 83),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3832,(R Z7710 u89 89),Z3832,Z3832⟩⟩,⟨⟨(R u96 Z1247 96),Z5092,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,(R (R (R Z6837 u4 4) u68 68) u89 89),Z2170,Z2170⟩,⟨Z3114,(R Z7430 u85 85),Z3114,Z3114⟩,Z4068⟩⟩,⟨⟨⟨Z335,Z4298,Z335,Z335⟩,⟨(R u32 Z1532 32),Z5616,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2343 u111 111),(R Z6991 u89 89),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3447,(R Z7536 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z660,Z4490,Z660,Z660⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z6385 u82 82),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7134,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3671,(R (R Z7635 u85 85) u89 89),Z3671,Z3671⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4702,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R Z2024 u111 111),(R (R Z6784 u4 4) u68 68),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2993 u114 114),(R Z7242 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3866,Z7739,Z3866,Z3866⟩⟩,⟨⟨Z1325,(R Z5343 u102 102),Z1325,Z1325⟩,⟨Z2189,(R (R Z6856 u4 4) u68 68),Z2189,Z2189⟩,⟨(R Z3156 u117 117),Z7447,(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4122⟩⟩,⟨⟨⟨(R Z400 u68 68),Z4344,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨(R u32 Z1574 32),Z5667,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2377 112),Z7050,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3491,(R Z7563 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z715,Z4534,Z715,Z715⟩,⟨(R Z1843 u4 4),(R (R Z6714 u4 4) u68 68),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2803,Z7160,Z2803,Z2803⟩,⟨Z3721,(R Z7657 u85 85),Z3721,Z3721⟩⟩,⟨⟨Z1160,Z4917,Z1160,Z1160⟩,⟨(R u112 Z2061 112),(R (R (R Z6802 u4 4) u68 68) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3035,Z7280,Z3035,Z3035⟩,⟨Z3883,Z7780,Z3883,Z3883⟩⟩,⟨⟨(R u75 Z1396 75),(R Z5385 u102 102),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2235 75),(R (R Z6880 u4 4) u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3203,Z7470,Z3203,Z3203⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4222,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1452 96),Z5449,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),Z6913,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7498 u82 82) u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z510 u73 73),Z4406,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1627 32),(R (R (R Z5977 u4 4) u68 68) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2460 48),(R (R Z7095 u83 83) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3563,(R Z7590 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4596 u102 102),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z6738 u4 4) u68 68),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u118 Z2870 118),(R Z7205 u82 82),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z3774,(R Z7693 u89 89),Z3774,Z3774⟩⟩,⟨⟨(R u32 Z1218 32),Z4996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2145,(R (R (R Z6823 u4 4) u68 68) u85 85),Z2145,Z2145⟩,⟨Z3088,(R Z7416 u83 83),Z3088,Z3088⟩,⟨Z4026,Z7822,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4266,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1508,Z5493,Z1508,Z1508⟩,⟨Z2319,(R Z6965 u83 83),Z2319,Z2319⟩,⟨Z3395,(R (R Z7516 u82 82) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u75 Z601 75),Z4452,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6205,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2646,(R Z7116 u85 85),Z2646,Z2646⟩,⟨Z3637,(R Z7617 u83 83),Z3637,Z3637⟩⟩,⟨⟨Z990,Z4654,Z990,Z990⟩,⟨Z2001,(R (R Z6756 u4 4) u68 68),Z2001,Z2001⟩,⟨Z2962,(R Z7228 u85 85),Z2962,Z2962⟩,⟨Z3849,(R Z7716 u89 89),Z3849,Z3849⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5101,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2177,(R (R Z6842 u4 4) u68 68),Z2177,Z2177⟩,⟨(R Z3131 u57 57),(R Z7434 u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4080⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4314,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1546 96),Z5638,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2348,Z7005,Z2348,Z2348⟩,⟨Z3454,(R Z7542 u82 82),Z3454,Z3454⟩⟩,⟨⟨(R Z670 u73 73),Z4502,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u3 Z1774 3),(R Z6525 u89 89),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u49 Z2698 49),Z7143,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3680,(R (R Z7640 u85 85) u89 89),Z3680,Z3680⟩⟩,⟨⟨Z1096,Z4718,Z1096,Z1096⟩,⟨(R Z2029 u111 111),(R (R Z6789 u4 4) u68 68),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2999,Z7249,Z2999,Z2999⟩,⟨Z3871,Z7746,Z3871,Z3871⟩⟩,⟨⟨Z1352,Z5352,Z1352,Z1352⟩,⟨(R Z2212 u11 11),(R (R Z6861 u4 4) u68 68),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3179 u54 54),Z7453,(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4132⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4354,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u32 Z1578 32),Z5693,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2390 112),(R Z7071 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3500,(R (R Z7568 u83 83) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z720,Z4546,Z720,Z720⟩,⟨Z1850,(R (R (R Z6719 u4 4) u68 68) u85 85),Z1850,Z1850⟩,⟨Z2822,Z7168,Z2822,Z2822⟩,⟨Z3735,(R Z7663 u85 85),Z3735,Z3735⟩⟩,⟨⟨Z1172,Z4945,Z1172,Z1172⟩,⟨(R u112 Z2074 112),(R (R (R (R Z6806 u4 4) u68 68) u83 83) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3047 u115 115),(R (R Z7398 u82 82) u83 83),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z3974,Z7786,Z3974,Z3974⟩⟩,⟨⟨(R u32 Z1414 32),Z5402,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R Z6887 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3232,Z7476,Z3232,Z3232⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4190,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1425 32),Z5421,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z6893,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3248,Z7486,Z3248,Z3248⟩⟩,⟨⟨Z478,Z4372,Z478,Z478⟩,⟨(R u96 Z1599 96),(R Z5719 u102 102),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),Z7080,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3521,(R (R Z7575 u83 83) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R Z747 u11 11),Z4558,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1867 u68 68),(R (R Z6724 u4 4) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7189 u83 83),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3759,(R Z7672 u85 85),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4959,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6811 u4 4) u68 68) u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3066,(R Z7403 u82 82),Z3066,Z3066⟩,⟨Z3990,Z7799,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4238,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1466,Z5463,Z1466,Z1466⟩,⟨Z2301,Z6944,Z2301,Z2301⟩,⟨Z3318,(R (R Z7504 u82 82) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4426,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1639 32),(R (R Z6005 u4 4) u68 68),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2477 112),(R Z7101 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3595,(R Z7596 u83 83),Z3595,Z3595⟩⟩,⟨⟨Z894,(R Z4614 u102 102),Z894,Z894⟩,⟨Z1931,(R (R Z6744 u4 4) u68 68),Z1931,Z1931⟩,⟨Z2891,(R Z7212 u82 82),Z2891,Z2891⟩,⟨Z3823,(R Z7701 u89 89),Z3823,Z3823⟩⟩,⟨⟨(R u96 Z1235 96),Z5014,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2162,(R (R (R Z6829 u4 4) u68 68) u89 89),Z2162,Z2162⟩,⟨Z3100,(R Z7422 u83 83),Z3100,Z3100⟩,⟨Z4050,Z7851,Z4050,Z4050⟩⟩⟩,⟨⟨⟨Z300,(R Z4278 u102 102),Z300,Z300⟩,⟨Z1519,Z5588,Z1519,Z1519⟩,⟨Z2330,(R Z6978 u85 85),Z2330,Z2330⟩,⟨Z3433,(R Z7524 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z628,Z4470,Z628,Z628⟩,⟨Z1723,Z6313,Z1723,Z1723⟩,⟨Z2671,(R Z7122 u89 89),Z2671,Z2671⟩,⟨Z3656,(R Z7627 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z4670,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z2009,(R (R Z6762 u4 4) u68 68),Z2009,Z2009⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7235 u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3858,(R Z7728 u89 89),Z3858,Z3858⟩⟩,⟨⟨Z1312,Z5173,Z1312,Z1312⟩,⟨Z2182,(R (R Z6848 u4 4) u68 68),Z2182,Z2182⟩,⟨Z3138,(R Z7440 u89 89),Z3138,Z3138⟩,Z4096⟩⟩,⟨⟨⟨Z377,Z4328,Z377,Z377⟩,⟨(R u96 Z1557 96),Z5653,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2359 48),Z7021,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R Z7548 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z695,(R Z4518 u102 102),Z695,Z695⟩,⟨(R (R Z1814 u67 67) u115 115),Z6561,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7149,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3704,(R Z7645 u85 85),Z3704,Z3704⟩⟩,⟨⟨(R u118 Z1137 118),Z4736,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2039 48),(R (R (R (R Z6794 u4 4) u68 68) u82 82) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7261,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z3876,Z7765,Z3876,Z3876⟩⟩,⟨⟨Z1360,Z5375,Z1360,Z1360⟩,⟨(R u75 Z2219 75),(R (R Z6868 u4 4) u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R u118 Z3189 118),Z7459,(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4206,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u32 Z1432 32),Z5436,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z6899,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3258 u111 111),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z501,Z4384,Z501,Z501⟩,⟨(R u96 Z1603 96),Z5742,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3527,(R (R Z7580 u83 83) u89 89),Z3527,Z3527⟩⟩,⟨⟨(R u75 Z762 75),Z4574,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1871,(R (R Z6730 u4 4) u68 68),Z1871,Z1871⟩,⟨(R Z2861 u54 54),Z7195,(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z3763,(R Z7683 u85 85),Z3763,Z3763⟩⟩,⟨⟨(R u32 Z1203 32),Z4981,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2131 u73 73),(R (R (R Z6816 u4 4) u68 68) u83 83),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3077,(R Z7409 u82 82),Z3077,Z3077⟩,⟨Z4006,Z7804,Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z263,Z4250,Z263,Z263⟩,⟨Z1483,Z5472,Z1483,Z1483⟩,⟨Z2306,(R Z6951 u82 82),Z2306,Z2306⟩,⟨Z3333,(R (R Z7509 u82 82) u85 85),Z3333,Z3333⟩⟩,⟨⟨Z565,(R Z4434 u102 102),Z565,Z565⟩,⟨(R u96 Z1645 96),Z6085,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z7106 u83 83),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3616,(R Z7608 u83 83),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4630,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1977,(R (R Z6749 u4 4) u68 68),Z1977,Z1977⟩,⟨(R u113 Z2930 113),(R Z7217 u83 83),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3829,(R Z7706 u89 89),Z3829,Z3829⟩⟩,⟨⟨(R u96 Z1242 96),(R Z5028 u102 102),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2167,(R (R (R Z6833 u4 4) u68 68) u89 89),Z2167,Z2167⟩,⟨Z3105,(R Z7426 u85 85),Z3105,Z3105⟩,Z4062⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4288,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1523 32),Z5606,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2340,(R Z6985 u89 89),Z2340,Z2340⟩,⟨Z3439,(R Z7530 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z647,Z4482,Z647,Z647⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z6357 u82 82) u89 89),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7127 u89 89),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3666,(R Z7631 u83 83),Z3666,Z3666⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4690,(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2016,(R (R (R Z6781 u4 4) u68 68) u85 85),Z2016,Z2016⟩,⟨Z2985,(R Z7239 u89 89),Z2985,Z2985⟩,⟨Z3862,Z7734,Z3862,Z3862⟩⟩,⟨⟨Z1316,(R Z5331 u102 102),Z1316,Z1316⟩,⟨Z2186,(R (R Z6853 u4 4) u68 68),Z2186,Z2186⟩,⟨(R Z3152 u117 117),Z7444,(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4110⟩⟩,⟨⟨⟨Z383,(R Z4336 u102 102),Z383,Z383⟩,⟨(R u96 Z1561 96),Z5658,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z7044,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3467,(R Z7553 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z704,Z4526,Z704,Z704⟩,⟨Z1821,Z6701,Z1821,Z1821⟩,⟨Z2795,Z7155,Z2795,Z2795⟩,⟨Z3716,(R Z7652 u85 85),Z3716,Z3716⟩⟩,⟨⟨Z1149,Z4906,Z1149,Z1149⟩,⟨(R u48 Z2047 48),(R (R (R Z6798 u4 4) u68 68) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3029,Z7272,Z3029,Z3029⟩,⟨Z3880,Z7773,Z3880,Z3880⟩⟩,⟨⟨Z1375,(R Z5382 u102 102),Z1375,Z1375⟩,⟨Z2229,(R (R Z6873 u4 4) u68 68),Z2229,Z2229⟩,⟨(R u118 Z3193 118),Z7466,(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4216,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1446 96),Z5444,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R Z6905 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7494 u82 82) u83 83),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z507 u73 73),Z4396,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u96 Z1607 96),(R Z5800 u102 102),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),(R Z7091 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3559,(R (R Z7585 u83 83) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4586,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R (R Z6735 u4 4) u68 68) u83 83),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R Z2866 u54 54),(R (R Z7202 u82 82) u83 83),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3769,(R Z7688 u89 89),Z3769,Z3769⟩⟩,⟨⟨(R u32 Z1212 32),Z4990,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2136,(R (R (R Z6820 u4 4) u68 68) u85 85),Z2136,Z2136⟩,⟨Z3082,(R Z7413 u83 83),Z3082,Z3082⟩,⟨Z4018,Z7815,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z285,Z4260,Z285,Z285⟩,⟨Z1489,(R Z5480 u102 102),Z1489,Z1489⟩,⟨Z2314,(R (R Z6960 u83 83) u89 89),Z2314,Z2314⟩,⟨Z3392,(R (R Z7513 u82 82) u89 89),Z3392,Z3392⟩⟩,⟨⟨(R Z591 u4 4),Z4444,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1652 96),Z6155,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z7112 u85 85),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3620,(R Z7614 u83 83),Z3620,Z3620⟩⟩,⟨⟨(R u3 Z953 3),Z4646,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1993,(R (R (R Z6753 u4 4) u68 68) u89 89),Z1993,Z1993⟩,⟨Z2946,(R Z7224 u83 83),Z2946,Z2946⟩,⟨Z3842,(R Z7711 u89 89),Z3842,Z3842⟩⟩,⟨⟨Z1250,(R Z5093 u102 102),Z1250,Z1250⟩,⟨Z2171,(R (R (R Z6838 u4 4) u68 68) u89 89),Z2171,Z2171⟩,⟨Z3115,(R Z7431 u85 85),Z3115,Z3115⟩,Z4070⟩⟩,⟨⟨⟨Z336,Z4302,Z336,Z336⟩,⟨(R u32 Z1533 32),(R Z5619 u102 102),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2344 u111 111),Z6993,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3449,(R Z7537 u82 82),Z3449,Z3449⟩⟩,⟨⟨(R Z665 u73 73),Z4494,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1765,(R Z6393 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2692 49),Z7135,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3672,(R (R Z7636 u85 85) u89 89),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4706,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R Z2025 u111 111),(R (R Z6785 u4 4) u68 68),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2994 u114 114),(R Z7244 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3868,Z7740,Z3868,Z3868⟩⟩,⟨⟨Z1327,Z5346,Z1327,Z1327⟩,⟨Z2201,(R (R Z6857 u4 4) u68 68),Z2201,Z2201⟩,⟨(R Z3157 u117 117),Z7450,(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4126⟩⟩,⟨⟨⟨(R Z401 u68 68),Z4346,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u32 Z1575 32),Z5671,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2378 112),(R Z7068 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3493,(R Z7564 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z716,Z4536,Z716,Z716⟩,⟨Z1845,(R (R Z6716 u4 4) u68 68),Z1845,Z1845⟩,⟨Z2807,Z7161,Z2807,Z2807⟩,⟨Z3722,(R Z7658 u85 85),Z3722,Z3722⟩⟩,⟨⟨Z1161,Z4920,Z1161,Z1161⟩,⟨(R u112 Z2064 112),(R (R (R Z6803 u4 4) u68 68) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3037,Z7289,Z3037,Z3037⟩,⟨Z3884,Z7781,Z3884,Z3884⟩⟩,⟨⟨(R u75 Z1405 75),(R Z5389 u102 102),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2236 u111 111),(R (R Z6882 u4 4) u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3207,Z7471,Z3207,Z3207⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z4226,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1456 96),Z5453,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),Z6914,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7499 u82 82) u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z544 75),Z4410,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1629 32),(R (R (R Z5978 u4 4) u68 68) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2461 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3564,(R Z7591 u83 83),Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4598 u102 102),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z6739 u4 4) u68 68),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2872,(R Z7206 u82 82),Z2872,Z2872⟩,⟨Z3793,(R Z7695 u89 89),Z3793,Z3793⟩⟩,⟨⟨(R u32 Z1219 32),Z4997,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2146,(R (R (R Z6825 u4 4) u68 68) u85 85),Z2146,Z2146⟩,⟨Z3092,(R Z7417 u83 83),Z3092,Z3092⟩,⟨Z4030,Z7832,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4268,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5494,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2326,(R Z6967 u83 83),Z2326,Z2326⟩,⟨Z3397,(R (R Z7519 u82 82) u89 89),Z3397,Z3397⟩⟩,⟨⟨(R Z617 u68 68),Z4454,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6221,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z7117 u85 85),Z2647,Z2647⟩,⟨Z3639,(R Z7619 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z991,Z4658,Z991,Z991⟩,⟨Z2002,(R (R Z6757 u4 4) u68 68),Z2002,Z2002⟩,⟨Z2965,(R Z7230 u85 85),Z2965,Z2965⟩,⟨Z3850,(R Z7717 u89 89),Z3850,Z3850⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5150,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2178,(R (R Z6844 u4 4) u68 68),Z2178,Z2178⟩,⟨Z3132,(R Z7435 u89 89),Z3132,Z3132⟩,Z4082⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4318,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1547 96),Z5640,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2349 48),Z7008,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R Z7543 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z671,Z4506,Z671,Z671⟩,⟨(R u3 Z1783 3),(R Z6529 u89 89),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u49 Z2699 49),Z7144,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3684,(R (R Z7641 u85 85) u89 89),Z3684,Z3684⟩⟩,⟨⟨Z1100,Z4722,Z1100,Z1100⟩,⟨Z2030,(R (R Z6790 u4 4) u68 68),Z2030,Z2030⟩,⟨Z3005,Z7250,Z3005,Z3005⟩,⟨Z3872,Z7747,Z3872,Z3872⟩⟩,⟨⟨(R (R Z1354 u82 82) u89 89),Z5353,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R Z2213 u11 11),(R (R Z6862 u4 4) u68 68),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨(R Z3180 u54 54),Z7454,(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4134⟩⟩,⟨⟨⟨Z459,Z4358,Z459,Z459⟩,⟨(R u32 Z1579 32),Z5697,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2399 u102 102),Z7073,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3506,(R (R Z7569 u83 83) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z721,Z4550,Z721,Z721⟩,⟨Z1852,(R (R (R Z6720 u4 4) u68 68) u89 89),Z1852,Z1852⟩,⟨Z2823,Z7169,Z2823,Z2823⟩,⟨Z3737,(R Z7664 u85 85),Z3737,Z3737⟩⟩,⟨⟨Z1173,Z4946,Z1173,Z1173⟩,⟨(R u112 Z2076 112),(R (R (R (R Z6807 u4 4) u68 68) u83 83) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3049 u115 115),(R (R Z7399 u82 82) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z3978,Z7791,Z3978,Z3978⟩⟩,⟨⟨(R u32 Z1418 32),Z5403,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2248 48),(R Z6888 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3233,Z7477,Z3233,Z3233⟩,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4194,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1426 32),Z5432,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z6895,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3250,Z7487,Z3250,Z3250⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4374,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1600 96),(R Z5724 u102 102),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),Z7081,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3522,(R (R Z7577 u83 83) u85 85),Z3522,Z3522⟩⟩,⟨⟨Z748,Z4562,Z748,Z748⟩,⟨(R Z1868 u68 68),(R (R Z6725 u4 4) u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2838 u115 115),(R Z7190 u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3760,(R Z7674 u85 85),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4960,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6812 u4 4) u68 68) u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3073,(R Z7404 u82 82),Z3073,Z3073⟩,⟨Z3994,Z7800,Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z247,Z4242,Z247,Z247⟩,⟨Z1477,Z5466,Z1477,Z1477⟩,⟨Z2302,Z6945,Z2302,Z2302⟩,⟨Z3322,(R (R Z7505 u82 82) u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4428,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1642 32),(R (R Z6007 u4 4) u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),(R Z7103 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R Z7601 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z4616 u102 102),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1942,(R (R Z6745 u4 4) u68 68),Z1942,Z1942⟩,⟨(R u113 Z2921 113),(R Z7213 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3826,(R Z7702 u89 89),Z3826,Z3826⟩⟩,⟨⟨(R u96 Z1236 96),Z5015,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2164,(R (R (R Z6830 u4 4) u68 68) u89 89),Z2164,Z2164⟩,⟨Z3101,(R (R Z7423 u85 85) u89 89),Z3101,Z3101⟩,⟨Z4054,Z7852,Z4054,Z4054⟩⟩⟩,⟨⟨⟨Z308,(R Z4280 u102 102),Z308,Z308⟩,⟨(R u32 Z1520 32),Z5597,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2331,(R Z6981 u85 85),Z2331,Z2331⟩,⟨Z3434,(R Z7527 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z634,Z4474,Z634,Z634⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6315,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2672,(R Z7124 u89 89),Z2672,Z2672⟩,⟨Z3660,(R Z7628 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4678,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2010,(R (R Z6763 u4 4) u68 68),Z2010,Z2010⟩,⟨Z2973,(R Z7236 u85 85),Z2973,Z2973⟩,⟨Z3859,(R Z7729 u89 89),Z3859,Z3859⟩⟩,⟨⟨Z1313,Z5176,Z1313,Z1313⟩,⟨Z2183,(R (R Z6849 u4 4) u68 68),Z2183,Z2183⟩,⟨Z3141,(R Z7441 u89 89),Z3141,Z3141⟩,Z4098⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4330,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1558 96),(R Z5654 u102 102),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2360 48),Z7034,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3463,(R Z7549 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z697,(R Z4520 u102 102),Z697,Z697⟩,⟨(R (R Z1815 u67 67) u115 115),Z6613,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),Z7150,(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118)⟩,⟨Z3706,(R Z7648 u85 85),Z3706,Z3706⟩⟩,⟨⟨(R u118 Z1141 118),Z4738,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2041 48),(R (R (R (R Z6795 u4 4) u68 68) u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7262,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z3877,Z7768,Z3877,Z3877⟩⟩,⟨⟨Z1362,Z5376,Z1362,Z1362⟩,⟨Z2223,(R (R Z6870 u4 4) u68 68),Z2223,Z2223⟩,⟨Z3190,Z7460,Z3190,Z3190⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1440 96),Z5437,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6900,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3260 u111 111),(R (R Z7491 u82 82) u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z503,(R Z4386 u102 102),Z503,Z503⟩,⟨(R u96 Z1604 96),Z5746,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R Z7086 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3540,(R (R Z7581 u83 83) u89 89),Z3540,Z3540⟩⟩,⟨⟨Z764,Z4578,Z764,Z764⟩,⟨Z1873,(R (R Z6731 u4 4) u68 68),Z1873,Z1873⟩,⟨(R Z2862 u54 54),Z7199,(R Z2862 u54 54),(R Z2862 u54 54)⟩,⟨Z3764,(R Z7684 u85 85),Z3764,Z3764⟩⟩,⟨⟨(R u32 Z1206 32),(R Z4982 u102 102),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2133 u73 73),(R (R (R Z6817 u4 4) u68 68) u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3078,(R Z7410 u82 82),Z3078,Z3078⟩,⟨Z4008,Z7807,Z4008,Z4008⟩⟩⟩,⟨⟨⟨Z267,Z4254,Z267,Z267⟩,⟨Z1484,(R Z5474 u102 102),Z1484,Z1484⟩,⟨Z2310,(R Z6952 u82 82),Z2310,Z2310⟩,⟨Z3335,(R (R Z7510 u82 82) u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),(R Z4436 u102 102),(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨(R u96 Z1646 96),Z6111,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2518 113),(R (R Z7107 u85 85) u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3617,(R Z7609 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z941,Z4634,Z941,Z941⟩,⟨Z1989,(R (R (R Z6750 u4 4) u68 68) u82 82),Z1989,Z1989⟩,⟨(R u113 Z2933 113),(R Z7219 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,(R Z7708 u89 89),Z3830,Z3830⟩⟩,⟨⟨(R u96 Z1244 96),Z5041,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2168,(R (R (R Z6835 u4 4) u68 68) u89 89),Z2168,Z2168⟩,⟨Z3108,(R Z7427 u85 85),Z3108,Z3108⟩,Z4064⟩⟩,⟨⟨⟨Z320,Z4290,Z320,Z320⟩,⟨(R u32 Z1530 32),Z5607,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2341,(R Z6986 u89 89),Z2341,Z2341⟩,⟨Z3445,(R Z7531 u82 82),Z3445,Z3445⟩⟩,⟨⟨Z648,Z4484,Z648,Z648⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R Z6359 u82 82) u89 89),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7131,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3668,(R (R Z7633 u85 85) u89 89),Z3668,Z3668⟩⟩,⟨⟨Z1044,Z4694,Z1044,Z1044⟩,⟨Z2019,(R (R (R Z6782 u4 4) u68 68) u89 89),Z2019,Z2019⟩,⟨Z2988,(R Z7240 u89 89),Z2988,Z2988⟩,⟨Z3863,Z7735,Z3863,Z3863⟩⟩,⟨⟨Z1317,Z5333,Z1317,Z1317⟩,⟨Z2187,(R (R Z6854 u4 4) u68 68),Z2187,Z2187⟩,⟨(R Z3153 u117 117),Z7445,(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4114⟩⟩,⟨⟨⟨Z389,Z4338,Z389,Z389⟩,⟨Z1572,Z5665,Z1572,Z1572⟩,⟨(R u48 Z2364 48),Z7046,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3488,(R Z7561 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z706,Z4528,Z706,Z706⟩,⟨Z1826,Z6703,Z1826,Z1826⟩,⟨Z2796,Z7157,Z2796,Z2796⟩,⟨Z3718,(R Z7653 u85 85),Z3718,Z3718⟩⟩,⟨⟨Z1154,Z4911,Z1154,Z1154⟩,⟨(R u48 Z2048 48),(R (R (R Z6799 u4 4) u68 68) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3031,Z7275,Z3031,Z3031⟩,⟨Z3881,Z7774,Z3881,Z3881⟩⟩,⟨⟨Z1378,(R Z5383 u102 102),Z1378,Z1378⟩,⟨(R u75 Z2230 75),(R (R Z6878 u4 4) u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u118 Z3201 118),Z7467,(R u118 Z3201 118),(R u118 Z3201 118)⟩,(R Z4154 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z4218 u102 102),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u96 Z1450 96),(R Z5445 u102 102),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R Z6906 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7495 u82 82) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z508 u73 73),Z4398,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1608 96),(R (R Z5955 u4 4) u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2458 48),(R Z7092 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3560,(R (R Z7586 u83 83) u89 89),Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4590 u102 102),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z6736 u4 4) u68 68) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u118 Z2867 118),(R (R Z7203 u82 82) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z3771,(R Z7689 u89 89),Z3771,Z3771⟩⟩,⟨⟨(R u32 Z1215 32),Z4991,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2138,(R (R (R Z6821 u4 4) u68 68) u85 85),Z2138,Z2138⟩,⟨Z3086,(R Z7414 u83 83),Z3086,Z3086⟩,⟨Z4022,Z7817,Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z287,Z4262,Z287,Z287⟩,⟨Z1490,Z5488,Z1490,Z1490⟩,⟨Z2315,(R Z6961 u83 83),Z2315,Z2315⟩,⟨Z3393,(R (R Z7514 u82 82) u89 89),Z3393,Z3393⟩⟩,⟨⟨(R u75 Z594 75),Z4446,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1653 96),Z6159,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2628,(R Z7114 u85 85),Z2628,Z2628⟩,⟨Z3632,(R Z7615 u83 83),Z3632,Z3632⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4650,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1996,(R (R Z6754 u4 4) u68 68),Z1996,Z1996⟩,⟨Z2958,(R Z7225 u83 83),Z2958,Z2958⟩,⟨Z3847,(R Z7712 u89 89),Z3847,Z3847⟩⟩,⟨⟨Z1255,Z5095,Z1255,Z1255⟩,⟨Z2172,(R (R Z6839 u4 4) u68 68),Z2172,Z2172⟩,⟨Z3121,(R Z7432 u85 85),Z3121,Z3121⟩,Z4074⟩⟩,⟨⟨⟨Z346,Z4306,Z346,Z346⟩,⟨(R u32 Z1534 32),(R Z5624 u102 102),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2345 u111 111),Z6994,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3451,(R Z7538 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R Z666 u73 73),Z4496,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1770,(R Z6517 u89 89),Z1770,Z1770⟩,⟨(R u49 Z2693 49),Z7139,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3674,(R (R Z7637 u85 85) u89 89),Z3674,Z3674⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4710,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R Z2027 u111 111),(R (R Z6786 u4 4) u68 68),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R Z2996 u114 114),(R Z7245 u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3869,Z7741,Z3869,Z3869⟩⟩,⟨⟨Z1328,Z5347,Z1328,Z1328⟩,⟨Z2203,(R (R Z6859 u4 4) u68 68),Z2203,Z2203⟩,⟨Z3158,Z7451,Z3158,Z3158⟩,Z4128⟩⟩,⟨⟨⟨Z403,Z4350,Z403,Z403⟩,⟨(R u32 Z1576 32),(R Z5679 u102 102),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z7069 u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3495,(R Z7565 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z717,Z4538,Z717,Z717⟩,⟨Z1846,(R (R (R Z6717 u4 4) u68 68) u82 82),Z1846,Z1846⟩,⟨(R Z2813 u51 51),Z7162,(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3724,(R Z7659 u85 85),Z3724,Z3724⟩⟩,⟨⟨Z1164,Z4937,Z1164,Z1164⟩,⟨(R u112 Z2065 112),(R (R (R Z6804 u4 4) u68 68) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,Z7290,Z3044,Z3044⟩,⟨Z3885,Z7783,Z3885,Z3885⟩⟩,⟨⟨(R (R Z1408 u83 83) u89 89),Z5397,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2242,(R (R Z6883 u4 4) u68 68),Z2242,Z2242⟩,⟨Z3211,Z7472,Z3211,Z3211⟩,Z4164⟩⟩⟩,⟨⟨⟨⟨(R u65 Z227 65),Z4228,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1457 96),Z5454,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z6933 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7500 u82 82) u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z545 75),Z4414,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1630 32),(R (R (R Z5981 u4 4) u68 68) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2464 48),(R Z7097 u83 83),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3572,(R Z7593 u83 83),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4602 u102 102),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1923 u117 117),(R (R Z6740 u4 4) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 Z2878 118),(R Z7207 u82 82),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3794,(R Z7696 u89 89),Z3794,Z3794⟩⟩,⟨⟨(R u32 Z1221 32),Z5001,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2156,(R (R (R Z6826 u4 4) u68 68) u85 85),Z2156,Z2156⟩,⟨Z3093,(R Z7419 u83 83),Z3093,Z3093⟩,⟨Z4034,Z7838,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R Z297 u102 102),Z4270,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5498,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2327,(R Z6968 u83 83),Z2327,Z2327⟩,⟨Z3399,(R (R Z7520 u82 82) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z618,Z4458,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6297 u83 83),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2648,(R Z7119 u89 89),Z2648,Z2648⟩,⟨Z3641,(R Z7620 u83 83),Z3641,Z3641⟩⟩,⟨⟨Z993,Z4662,Z993,Z993⟩,⟨Z2004,(R (R Z6758 u4 4) u68 68),Z2004,Z2004⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7231 u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3852,(R Z7720 u89 89),Z3852,Z3852⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z5158 u102 102),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2179,(R (R Z6845 u4 4) u68 68),Z2179,Z2179⟩,⟨Z3134,(R Z7436 u89 89),Z3134,Z3134⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4320,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),Z5642,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2350 48),Z7013,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R Z7544 u82 82),Z3456,Z3456⟩⟩,⟨⟨Z676,Z4510,Z676,Z676⟩,⟨(R (R Z1786 u33 33) u51 51),Z6541,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2700 49),Z7145,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3697,(R (R Z7642 u85 85) u89 89),Z3697,Z3697⟩⟩,⟨⟨Z1101,Z4726,Z1101,Z1101⟩,⟨(R u48 Z2032 48),(R (R Z6791 u4 4) u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3006,Z7251,Z3006,Z3006⟩,⟨Z3873,Z7752,Z3873,Z3873⟩⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5357,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R Z2214 u11 11),(R (R Z6863 u4 4) u68 68),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3181,Z7455,Z3181,Z3181⟩,Z4136⟩⟩,⟨⟨⟨Z471,Z4362,Z471,Z471⟩,⟨(R u32 Z1580 32),Z5701,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),Z7074,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3510,(R (R Z7570 u83 83) u85 85),Z3510,Z3510⟩⟩,⟨⟨Z723,Z4552,Z723,Z723⟩,⟨Z1856,(R (R Z6721 u4 4) u68 68),Z1856,Z1856⟩,⟨Z2833,Z7171,Z2833,Z2833⟩,⟨Z3739,(R Z7665 u85 85),Z3739,Z3739⟩⟩,⟨⟨Z1184,Z4951,Z1184,Z1184⟩,⟨(R Z2079 u102 102),(R (R (R Z6808 u4 4) u68 68) u83 83),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z3051 u115 115),(R (R Z7400 u82 82) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z3982,Z7792,Z3982,Z3982⟩⟩,⟨⟨(R u32 Z1419 32),Z5407,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z6889 u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,Z7478,Z3234,Z3234⟩,Z4178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35852 ok35852)
