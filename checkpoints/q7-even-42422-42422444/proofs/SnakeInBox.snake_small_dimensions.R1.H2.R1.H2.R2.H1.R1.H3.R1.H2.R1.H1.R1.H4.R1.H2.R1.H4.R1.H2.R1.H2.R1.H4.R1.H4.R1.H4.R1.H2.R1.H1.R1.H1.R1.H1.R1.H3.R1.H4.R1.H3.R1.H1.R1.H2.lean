import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s27503 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 8043618171436002656284) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966972615) (lf 1116994970625966138) (lf 14966972615) (lf 14966972615)) (node (lf 15503843503) (lf 1157562559026380908) (lf 15503843503) (lf 15503843503))) (node (node (lf 87420906365063) (lf 954870335063883822) (lf 87420906365063) (lf 87420906365063)) (node (lf 16577405111) (lf 6420241649148895789096) (lf 16577405111) (lf 16577405111)) (node (lf 9076770979996205891734) (lf 1117024657439916144) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056315) (lf 11007082518) (lf 2056315) (lf 2056315))) (node (node (lf 50031738724379) (lf 8043492064049366286352) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107741) (lf 1134999473530830888) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 13557309514) (lf 16980353237) (lf 16980353237)) (node (lf 3260687) (lf 1125990076863430678) (lf 3260687) (lf 3260687))) (node (node (lf 161631833489447) (lf 7822203197156533583896) (lf 161631833489447) (lf 161631833489447)) (node (lf 47834058006599) (lf 7527109350565335220276) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 137449960644730) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 1126027461198299240) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819226791) (lf 1134992876461064220) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 963880279876485192) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 16778330234) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7600842271574581174406) (lf 954875284275494988) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8120639543) (lf 7600869298665473605672) (lf 8120639543) (lf 8120639543)) (node (lf 14564384921) (lf 91270270746662) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 13288898630) (lf 2072701) (lf 2072701))) (node (node (lf 981886983952621706) (lf 7896107262643771342864) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309023) (lf 8043618180232095678508) (lf 4228309023) (lf 4228309023)) (node (lf 14967070879) (lf 891795194289332246) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 765702106941571098) (lf 3490073) (lf 3490073))) (node (node (lf 97318121824421) (lf 7822320290746845429784) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436416071) (lf 954862085505450036) (lf 5436416071) (lf 5436416071)) (node (lf 1117024664621220008) (lf 1157562554328760358) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162451) (lf 8560199068592405823526) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1400971) (lf 878288798956634136) (lf 1400971) (lf 1400971)) (node (lf 11879702697) (lf 7600869293167915466782) (lf 11879702697) (lf 11879702697)) (node (lf 117661972979906) (lf 9298276018015710412876) (lf 117661972979906) (lf 117661972979906)) (node (lf 138554908508340) (lf 1062942979675488298) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 47830836387863) (lf 131954482593904) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622809) (lf 9297996775047603634216) (lf 16711622809) (lf 16711622809)) (node (lf 138003542139091) (lf 10805690382) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527069) (lf 137450094542886) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86441664234464075638292494) (lf 7600761203478323494936) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 963864886713696300) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 765700457674129434) (lf 1827037) (lf 1827037)) (node (lf 3260711) (lf 945847192219435046) (lf 3260711) (lf 3260711))) (node (node (lf 1342104577880981547) (lf 7526983236581629083676) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1486246157188956235) (lf 9150548930943806783542) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16846250155) (lf 1157540566243360838) (lf 16846250155) (lf 16846250155)) (node (lf 3162467) (lf 9224263843047671382058) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13758734481) (lf 878296495940796446) (lf 13758734481) (lf 13758734481)) (node (lf 12416622757) (lf 9297996769550045495326) (lf 12416622757) (lf 12416622757)) (node (lf 65426781003799) (lf 8855419057754612645974) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 115458251046926) (lf 2039929) (lf 2039929))) (node (node (lf 963870386017198214) (lf 684626316653428752) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 138001528610971) (lf 9150512894450206359592) (lf 138001528610971) (lf 138001528610971)) (node (lf 1810525) (lf 1157552657113350158) (lf 1810525) (lf 1810525)) (node (lf 1056881) (lf 137452510462026) (lf 1056881) (lf 1056881))) (node (node (lf 270365) (lf 7379454317788934766616) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 7822320302841473335342) (lf 1515697) (lf 1515697)) (node (lf 1925351) (lf 91270472015910) (lf 1925351) (lf 1925351)) (node (lf 3506477) (lf 1062958374717325382) (lf 3506477) (lf 3506477))) (node (node (lf 11068532865974057410602) (lf 9297933718055750565916) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15906480331) (lf 8043708259921224646714) (lf 15906480331) (lf 15906480331)) (node (lf 130307900154029) (lf 1157560357721391178) (lf 130307900154029) (lf 130307900154029)) (node (lf 3482023) (lf 9224317903835385970762) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 837755301054070812) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 9150503904843137646664) (lf 5436465229) (lf 5436465229)) (node (lf 131957100495022) (lf 10067443734) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 113810124972175) (lf 918841538447507508) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819292311) (lf 774711503340535848) (lf 12819292311) (lf 12819292311)) (node (lf 5973401685) (lf 91270270689318) (lf 5973401685) (lf 5973401685)) (node (lf 68727732002875) (lf 134150485868566) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1270064576834289691) (lf 7379454313390888255504) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091067) (lf 7600842279266732589100) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 17248698450) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 9224119716864478986262) (lf 3440913) (lf 3440913))) (node (node (lf 100616656707719) (lf 7527082313574408159256) (lf 100616656707719) (lf 100616656707719)) (node (lf 179226167328839) (lf 7600959377255090946100) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621357445551554600) (lf 891803990382395425) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3293511) (lf 1126034058268065908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 110512261111943) (lf 3539327) (lf 110512261111943) (lf 110512261111943)) (node (lf 1450033) (lf 9150341752166807830558) (lf 1450033) (lf 1450033)) (node (lf 14027432081) (lf 1080973870188331080) (lf 14027432081) (lf 14027432081)) (node (lf 66528305913909) (lf 108862658117702) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1225023081257508878) (lf 963883583041880142) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 3825541145) (lf 7379517376979811090472) (lf 3825541145) (lf 3825541145)) (node (lf 16711885001) (lf 141300532838470) (lf 16711885001) (lf 16711885001)) (node (lf 68727731888189) (lf 15839035500) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 14832345243) (lf 9298140877041540218896) (lf 14832345243) (lf 14832345243)) (node (lf 8523341855) (lf 900814491930394668) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 1044917583901630486) (lf 778333) (lf 778333)) (node (lf 3277083) (lf 1062939682348564506) (lf 3277083) (lf 3277083))) (node (node (lf 128104447402121) (lf 918817895323631640) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098593321030) (lf 8043618185729653817398) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7315742763) (lf 1157536166317735978) (lf 7315742763) (lf 7315742763)) (node (lf 3293523) (lf 9076743931454231822374) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624270987) (lf 878304192119652376) (lf 13624270987) (lf 13624270987)) (node (lf 11879686289) (lf 7896026205547059920926) (lf 11879686289) (lf 11879686289)) (node (lf 7852433491) (lf 8043744299713359953998) (lf 7852433491) (lf 7852433491)) (node (lf 69827109511223) (lf 1044946173352017994) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047977422454807) (lf 6198790635077291409424) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 11584834534455803985946) (lf 7822320299542938452008) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245066907) (lf 90169483206670) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513899808129212) (lf 127554758180906) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 105014032031895) (lf 9297861658262689251352) (lf 105014032031895) (lf 105014032031895)) (node (lf 1056825) (lf 9298276000423524368428) (lf 1056825) (lf 1056825)) (node (lf 1826977) (lf 909815645750247450) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 1107976778805067814) (lf 3424553) (lf 3424553))) (node (node (lf 1342130966965370923) (lf 8043492070646436053020) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8043708269824413548682) (lf 9150666024534118629430) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930605) (lf 1157554859894734918) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309923) (lf 9076707904856236048426) (lf 3309923) (lf 3309923)))) (node (node (node (lf 112161729937546) (lf 900827138461597726) (lf 112161729937546) (lf 112161729937546)) (node (lf 16443154597) (lf 8043699237328807100446) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415315) (lf 9150666042126304673878) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955257345633878072) (lf 137448483930126) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10330573028833030774806) (lf 7600761199080276983824) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 138001260044443) (lf 954855488435683368) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 1125977980355747854) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 137453047332946) (lf 3219847) (lf 3219847))) (node (node (lf 1319069) (lf 7895963151853741735960) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 9298077843139431333934) (lf 2105521) (lf 2105521)) (node (lf 1908967) (lf 108862657576993) (lf 1908967) (lf 1908967)) (node (lf 3359031) (lf 1044946175231066186) (lf 3359031) (lf 3359031))) (node (node (lf 11879686315) (lf 6862999529118679597084) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 8043744288718243676218) (lf 1695823) (lf 1695823)) (node (lf 139104127393965) (lf 1157552661676752978) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277173) (lf 9224480033421971603530) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510351) (lf 8043735265026314502172) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436448841) (lf 8855365006862502707272) (lf 5436448841) (lf 5436448841)) (node (lf 13577380161132188991536) (lf 11409621034) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 96217938911367) (lf 963877534855512118) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577388695) (lf 7527055300772736909352) (lf 16577388695) (lf 16577388695)) (node (lf 8120901717) (lf 137449759055994) (lf 8120901717) (lf 8120901717)) (node (lf 13946297033705294348346) (lf 111061009776666) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 120407060603019) (lf 7895981161854204739600) (lf 120407060603019) (lf 120407060603019)) (node (lf 12684992669) (lf 783720901618548780) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 16375513121) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 9224137731262988501014) (lf 3211543) (lf 3211543))) (node (node (lf 1035927981531660455) (lf 7822239225953552613400) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 118210990497927) (lf 7600977391653600460852) (lf 118210990497927) (lf 118210990497927)) (node (lf 136905372803273) (lf 909818394999078950) (lf 136905372803273) (lf 136905372803273)) (node (lf 3244363) (lf 9224137740059081523238) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261243017) (lf 878296495001272336) (lf 110512261243017) (lf 110512261243017)) (node (lf 7583703087) (lf 8043555122140730982430) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 8855401037858544992332) (lf 1728595) (lf 1728595)) (node (lf 1675407238955171892) (lf 129753379045484) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9731956873) (lf 1080980471888609364) (lf 9731956873) (lf 9731956873)) (node (lf 12416639145) (lf 7896026211044618059816) (lf 12416639145) (lf 12416639145)) (node (lf 67626206978075) (lf 141301338144850) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672658419772) (lf 93469628776486) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 17044242358287) (lf 1134986279391297552) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819292335) (lf 9150503889449974857772) (lf 12819292335) (lf 12819292335)) (node (lf 761945) (lf 1157560354231730198) (lf 761945) (lf 761945)) (node (lf 3473693) (lf 9224119719063502241818) (lf 3473693) (lf 3473693))) (node (node (lf 128104447385737) (lf 9298239960631389061144) (lf 128104447385737) (lf 128104447385737)) (node (lf 972891882211819656) (lf 9298077847537477845046) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1941739) (lf 1157554858015686698) (lf 1941739) (lf 1941739)) (node (lf 3318163) (lf 9224434977634488516646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10537279627) (lf 954870333587488792) (lf 10537279627) (lf 10537279627)) (node (lf 16174686353) (lf 7379535385880762466334) (lf 16174686353) (lf 16174686353)) (node (lf 120960776315090) (lf 9150666037728258162766) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905775440055) (lf 1126010966644834378) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118209782161559) (lf 6862873421732043227152) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107355) (lf 900812292907139112) (lf 12685107355) (lf 12685107355)) (node (lf 138003407855771) (lf 765700456868823054) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577470014) (lf 137450362978346) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 122608365592727) (lf 6420178589958019465240) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564857) (lf 7822230230848925761582) (lf 1564857) (lf 1564857)) (node (lf 1810593) (lf 1062938033081122842) (lf 1810593) (lf 1810593)) (node (lf 3195179) (lf 945849391242690602) (lf 3195179) (lf 3195179))) (node (node (lf 1053944579064430763) (lf 711654511487467548) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1679437) (lf 1135007170112225334) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314407980) (lf 1126008769299300422) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309929) (lf 9224434979833511772202) (lf 3309929) (lf 3309929)))) (node (node (node (lf 25840603766799) (lf 981891931754414110) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 8043744273325080887326) (lf 1499191) (lf 1499191)) (node (lf 122609976631447) (lf 1135024762298269782) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775456473) (lf 8560054940210190172174) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 119309428007049) (lf 6346391609265000529936) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124077) (lf 8855419032465845207080) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 1343649) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 137455463252086) (lf 3416479) (lf 3416479))) (node (node (lf 98967590600869) (lf 7527046284777389129752) (lf 98967590600869) (lf 98967590600869)) (node (lf 1663171) (lf 9150666020136072118318) (lf 1663171) (lf 1663171)) (node (lf 2023655) (lf 111061681578058) (lf 2023655) (lf 2023655)) (node (lf 3375425) (lf 1126010968523882570) (lf 3375425) (lf 3375425))) (node (node (lf 130303739125925) (lf 8043591149838238384156) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322848423588720623686) (lf 8855419042361449857082) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1135037413930401964) (lf 1157562557281550418) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3252619)))) (node (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 8043744296414825070664) (lf 5436416017) (lf 5436416017)) (node (lf 16175177961) (lf 15570370664) (lf 16175177961) (lf 16175177961))) (node (node (lf 6420178585566483398790) (lf 918844288233209928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076653869361651826838) (lf 9150368779262130241576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901657) (lf 141297311612950) (lf 8120901657) (lf 8120901657)) (node (lf 138555311341754) (lf 135250265948186) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 837756402579759242) (lf 819734305474789392) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228341807) (lf 7896026213243641315372) (lf 4228341807) (lf 4228341807)) (node (lf 8523604047) (lf 17249026170) (lf 8523604047) (lf 8523604047)) (node (lf 3375385) (lf 9076707893861119770646) (lf 3375385) (lf 3375385))) (node (node (lf 1384489) (lf 7896044216647034552344) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 918833288486420532) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664621465800) (lf 1062940778772611105) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3457357) (lf 8707755006783841157158) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900812294652502150) (lf 954870333050617872) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288670225) (lf 7895990176750040891422) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 9298140910026889052236) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664330421) (lf 891803994811842598) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026940553) (lf 1080981571400237142) (lf 14026940553) (lf 14026940553)) (node (lf 12416622745) (lf 7379535391378320605224) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 141303619846260) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245805) (lf 127554489745446) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 52228882915343) (lf 6420169582758764707864) (lf 52228882915343) (lf 52228882915343)) (node (lf 516153) (lf 954857687458938924) (lf 516153) (lf 516153)) (node (lf 1056857) (lf 90170759266330) (lf 1056857) (lf 1056857)) (node (lf 3522847) (lf 9224434971037418749978) (lf 3522847) (lf 3522847))) (node (node (lf 8560118009301034123400) (lf 6346391615862070296604) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50033081294923) (lf 9150512902146787754038) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056427) (lf 909835981346619425) (lf 2056427) (lf 2056427)) (node (lf 3473761) (lf 8560181056392919564330) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13758603403) (lf 878288799225069596) (lf 13758603403) (lf 13758603403)) (node (lf 1523894) (lf 7896044219945569435678) (lf 1523894) (lf 1523894)) (node (lf 134155184308437) (lf 963886876946251860) (lf 134155184308437) (lf 134155184308437)) (node (lf 136356019617974) (lf 91268994875406) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 118209782145159) (lf 8043465042451602014224) (lf 118209782145159) (lf 118209782145159)) (node (lf 138001394393243) (lf 8043699242826365239336) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956933029675162) (lf 909805195020738574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 137452242026566) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104910) (lf 8043492068447412797464) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 9297996778346138517550) (lf 1548473) (lf 1548473)) (node (lf 2105553) (lf 1125988427864424474) (lf 2105553) (lf 2105553)) (node (lf 3326251) (lf 1107978977828323370) (lf 3326251) (lf 3326251))) (node (node (lf 1417261) (lf 6862963500321660567580) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 9150485882748046737466) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 1062960569982205985) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375473) (lf 9002920943954426413126) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1215997190170869775) (lf 900827139401121836) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 65424633159703) (lf 981871588641816606) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068439) (lf 9298276025712291807322) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812360888) (lf 8707754993589701623822) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878685320454280) (lf 7526983229984559317008) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094074909) (lf 9298239969427482083368) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 11408850977) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 909817294749253654) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 8043555118842196099096) (lf 1368103) (lf 1368103)) (node (lf 696393) (lf 1135002772065714222) (lf 696393) (lf 696393)) (node (lf 16577781927) (lf 141302814769256) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 1108000968060878930) (lf 3506497) (lf 3506497))) (node (node (lf 11879686309) (lf 7379535384781250838556) (lf 11879686309) (lf 11879686309)) (node (lf 14027448463) (lf 9150666026733141884986) (lf 14027448463) (lf 14027448463)) (node (lf 16175128783) (lf 1157562558757945448) (lf 16175128783) (lf 16175128783)) (lf 3375481))))) (node (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 8855274910680699322396) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 7600977402648716738632) (lf 13893165199) (lf 13893165199)) (node (lf 131957100691662) (lf 1157560360539963508) (lf 131957100691662) (lf 131957100691662))) (node (node (lf 96216999387271) (lf 963877534318641198) (lf 96216999387271) (lf 96216999387271)) (node (lf 101717107859607) (lf 7379472340983537303592) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 1135039055949430896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979499) (lf 91269531746326) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 50031738740763) (lf 8855148803294062952464) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107381) (lf 6641611587432091074604) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 17248632906) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 161631833538599) (lf 7895990173451506008088) (lf 161631833538599) (lf 161631833538599)) (node (lf 1468220762757857351) (lf 7822257255745224917044) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 62129453998121) (lf 141304022728826) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 1099008062457282668) (lf 3211591) (lf 3211591)))) (node (node (node (lf 110510650499207) (lf 3441023) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745419407) (lf 6862945487022662680606) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 8855419050058031251528) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 90170020921366) (lf 2007157) (lf 2007157))) (node (node (lf 7600842271574514024582) (lf 963882483530252364) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3825639465) (lf 7822230227550390878248) (lf 3825639465) (lf 3825639465)) (node (lf 14564368585) (lf 141298385354790) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 13557334090) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164998020239958042) (lf 9150485859658302554128) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8523341879) (lf 7527172396562072010796) (lf 8523341879) (lf 8523341879)) (node (lf 14967038159) (lf 1157533965952270358) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 891802896508174362) (lf 3522841) (lf 3522841))) (node (node (lf 101716168335525) (lf 900803496814116888) (lf 101716168335525) (lf 101716168335525)) (node (lf 5973286983) (lf 8855419039062914973748) (lf 5973286983) (lf 5973286983)) (node (lf 1925227) (lf 891806195512819754) (lf 1925227) (lf 1925227)) (node (lf 3195219) (lf 9076707902657212792870) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1663115) (lf 878296495538143256) (lf 1663115) (lf 1663115)) (node (lf 11879702673) (lf 7822230222052832739358) (lf 11879702673) (lf 11879702673)) (node (lf 119860996235458) (lf 1117004866230616140) (lf 119860996235458) (lf 119860996235458)) (node (lf 1135043461982617780) (lf 1125993374458789930) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447000599) (lf 138551552360572) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 837761898123837480) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 1157507577135939598) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527037) (lf 108863060230186) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 86441664369572614550798358) (lf 7895909108658213191704) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499745) (lf 8855419034664868462636) (lf 499745) (lf 499745)) (node (lf 1827033) (lf 1157518573057687578) (lf 1827033) (lf 1827033)) (node (lf 3309863) (lf 1044926384021766182) (lf 3309863) (lf 3309863))) (node (node (lf 10994736881380318609451) (lf 7600770212876601507868) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1486246157188972619) (lf 9298122883533751631926) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15772246187) (lf 1044943972181000225) (lf 15772246187) (lf 15772246187)) (node (lf 3195235) (lf 8560199070791429079082) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13758734493) (lf 878297595452440606) (lf 13758734493) (lf 13758734493)) (node (lf 16443187381) (lf 837756400565698590) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 9150566962934502342742) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 127552879132686) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 963870386419851398) (lf 5829873768000938803216) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550758555) (lf 927833890671411240) (lf 12550758555) (lf 12550758555)) (node (lf 6241869909) (lf 1062927584633036814) (lf 6241869909) (lf 6241869909)) (node (lf 2105597) (lf 127557442535506) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 7527028270378879615000) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 8855337970971087274030) (lf 1515681) (lf 1515681)) (node (lf 1892547) (lf 141298385584166) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1107994370991112262) (lf 3359023) (lf 3359023))) (node (node (lf 11068532865974057410602) (lf 6862972507520915324956) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 15906513101) (lf 8043735281518988918842) (lf 15906513101) (lf 15906513101)) (node (lf 139104396091597) (lf 1126010965704917025) (lf 139104396091597) (lf 139104396091597)) (node (lf 3506545) (lf 9224416983027188301898) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 10134560903) (lf 3244411) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349391) (lf 8043699236229295472668) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436465225) (lf 9298077857433082495048) (lf 5436465225) (lf 5436465225)) (node (lf 131956832059566) (lf 10335879194) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 96217938911371) (lf 954870335466537012) (lf 96217938911371) (lf 96217938911371)) (node (lf 16577454263) (lf 6641611585233067819048) (lf 16577454263) (lf 16577454263)) (node (lf 5973401673) (lf 141300800765985) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 137449020801046) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 102815008792731) (lf 7895963147455695224848) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 7822203208151649861676) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 17248878696) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 7305676347593705472022) (lf 3457297) (lf 3457297))) (node (node (lf 127004935774343) (lf 7822230218754297856024) (lf 127004935774343) (lf 127004935774343)) (node (lf 118211393167559) (lf 7822320306140008218676) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598065704) (lf 891803996489564198) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3342663) (lf 1126035157779693686) (lf 3342663) (lf 3342663)))) (node (node (node (lf 92919001391241) (lf 878285499884830736) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719405) (lf 6862963501421172195358) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 9298276015816687157320) (lf 16174948553) (lf 16174948553)) (node (lf 1675407239156768852) (lf 111061681373258) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10035389090458612408334) (lf 981897981551394894) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639529) (lf 7527091329569755938856) (lf 8120639529) (lf 8120639529)) (node (lf 14564270233) (lf 111061480046666) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366109) (lf 16375906420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14832607389) (lf 981863892060422160) (lf 14832607389) (lf 14832607389)) (node (lf 12819325111) (lf 7600977387255553949740) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 1044923634303172630) (lf 778329) (lf 778329)) (node (lf 3375389) (lf 1125990077131866138) (lf 3375389) (lf 3375389))) (node (node (lf 97318121808009) (lf 7822347312344609701912) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 8855337975369133785142) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255266891) (lf 1157540564364312618) (lf 8255266891) (lf 8255266891)) (node (lf 3342675) (lf 9224317884044176670758) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476885643) (lf 900827138058944536) (lf 11476885643) (lf 11476885643)) (node (lf 16174686381) (lf 8043600158137004769310) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 9150548944137946316878) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 1062960571861532746) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047979033116695) (lf 6346364587667236257808) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 11585104751533025091610) (lf 7896107275837910876200) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003676356763) (lf 90170759168014) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445872510601273245884) (lf 129753781469226) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014032031887) (lf 702645113209454616) (lf 105014032031887) (lf 105014032031887)) (node (lf 401441) (lf 1135001672554086444) (lf 401441) (lf 401441)) (node (lf 1810649) (lf 1157536165243994138) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 1125991177314582566) (lf 3457321) (lf 3457321))) (node (node (lf 102816082665643) (lf 8855148809891132719132) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 9298239977124063477814) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129722466349) (lf 1157559257941311558) (lf 62129722466349) (lf 62129722466349)) (node (lf 3342691) (lf 9224281857446180896810) (lf 3342691) (lf 3342691)))) (node (node (node (lf 112161730035850) (lf 918841536971112478) (lf 112161730035850) (lf 112161730035850)) (node (lf 134702591025317) (lf 918821193858514974) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 9298239994716249522262) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554793) (lf 9076473702282449567758) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1261056277933719577) (lf 7895909104260166680592) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 9224227824150619963546) (lf 8855401018067335692328) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 1125988427059118094) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 134156257230956) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 756688308737998872) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 8855401021365870575662) (lf 2105505) (lf 2105505)) (node (lf 16577798375) (lf 108862658322502) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 1062960573740580938) (lf 3359035) (lf 3359035))) (node (node (lf 130304007577771) (lf 7379508363183486566428) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535523106831) (lf 8855401027962940342330) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135039063399416012) (lf 1062964968028782625) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3309941) (lf 9224435013918372233320) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 11879702699) (lf 8043744272225569259548) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 9150512912042392404040) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132188794928) (lf 13288669254) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 113810124955783) (lf 107214598553654) (lf 113810124955783) (lf 113810124955783)) (node (lf 105015642742935) (lf 7600842277067709333544) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385241) (lf 141296774742030) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 115459056353306) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073885339) (lf 7600842263873569800208) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 7379508371979579588652) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 17248977012) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 9076689879462610255894) (lf 3277079) (lf 3277079))) (node (node (lf 1035923583082487942) (lf 819738703521300504) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393151111) (lf 7822338320538517733428) (lf 118211393151111) (lf 118211393151111)) (node (lf 136905372803241) (lf 1157536166049300518) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293515) (lf 7453376409769309945894) (lf 3293515) (lf 3293515)))) (node (node (node (lf 756688309946753158) (lf 878297594512916496) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288703017) (lf 6862972508620426952734) (lf 3288703017) (lf 3288703017)) (node (lf 50033618231379) (lf 9298122895628379537484) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028053) (lf 134151425556596) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11879456911) (lf 1117009268907638868) (lf 11879456911) (lf 11879456911)) (node (lf 12416639129) (lf 8855256902879259574312) (lf 12416639129) (lf 12416639129)) (node (lf 67626341195851) (lf 141302814539880) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658288700) (lf 108862791794726) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636696870935) (lf 5829873772398985314328) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819292319) (lf 918828890439909420) (lf 12819292319) (lf 12819292319)) (node (lf 761937) (lf 1125988427595989014) (lf 761937) (lf 761937)) (node (lf 3490077) (lf 7305676349792728727578) (lf 3490077) (lf 3490077))) (node (node (lf 128105521160329) (lf 1080947481909264408) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769480) (lf 918834387998048310) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 1157559256062263338) (lf 16846266603) (lf 16846266603)) (node (lf 3375457) (lf 9224480013630762303526) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11611021451) (lf 963877532842246168) (lf 11611021451) (lf 11611021451)) (node (lf 12550856885) (lf 7527109338470707314718) (lf 12550856885) (lf 12550856885)) (node (lf 1098999269854716114) (lf 1080977168723214414) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 1126029658342506604) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488007) (lf 7526956208386795044880) (lf 100615985488007) (lf 100615985488007)) (node (lf 16845873339) (lf 7600977385056530694184) (lf 16845873339) (lf 16845873339)) (node (lf 138003407790235) (lf 1157518572252381198) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 111063962566726) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 6862900447727854010392) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564849) (lf 7896026214343152943150) (lf 1564849) (lf 1564849)) (node (lf 1777873) (lf 1157554856941944858) (lf 1777873) (lf 1777873)) (node (lf 3244331) (lf 1044928583045021738) (lf 3244331) (lf 3244331))) (node (node (lf 1053937981860438154) (lf 6862945485923151052828) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 6241755211) (lf 7896107285733515526202) (lf 6241755211) (lf 6241755211)) (node (lf 13429734148749316948012) (lf 1157562556476244038) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3178861) (lf 9224471008630530801706) (lf 3178861) (lf 3178861)))) (node (node (node (lf 43432789811215) (lf 107212987940894) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424767508519) (lf 8855419026968287068190) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 9150666044325327929434) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 8707628892800135020558) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302635278472) (lf 6420178585559972954128) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124061) (lf 9150566937645734903848) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 11141390374) (lf 6241755165) (lf 6241755165)) (node (lf 3449251) (lf 747687708163620886) (lf 3449251) (lf 3449251))) (node (node (lf 11544101029) (lf 7600833261072361553944) (lf 11544101029) (lf 11544101029)) (node (lf 1728707) (lf 9298239972726016966702) (lf 1728707) (lf 1728707)) (node (lf 1892551) (lf 141300801503306) (lf 1892551) (lf 1892551)) (node (lf 3408193) (lf 1044950573277577298) (lf 3408193) (lf 3408193))) (node (node (lf 12684992683) (lf 6863008536317934354460) (lf 12684992683) (lf 12684992683)) (node (lf 12322848423588720590862) (lf 9150566947541339553850) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1135039063399170220) (lf 1157554862176436328) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3277175)))) (node (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 981870489130188828) (lf 11745452199) (lf 11745452199)) (node (lf 7583965201) (lf 8855401035659521736776) (lf 7583965201) (lf 7583965201)) (node (lf 16175177937) (lf 15838806124) (lf 16175177937) (lf 16175177937))) (node (node (lf 7600770206283894702214) (lf 954873085252239432) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515577) (lf 783718702595293224) (lf 1515577) (lf 1515577)) (node (lf 14564384981) (lf 88521021915162) (lf 14564384981) (lf 14564384981)) (node (lf 138555311210682) (lf 137449289236506) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 981871590655615114) (lf 8043618164838932889616) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341791) (lf 819749698637578284) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 1157516373765963798) (lf 8523603999) (lf 8523603999)) (node (lf 3408153) (lf 9224281846451064619030) (lf 3408153) (lf 3408153))) (node (node (lf 1333096279248805926) (lf 8043618169236979400728) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 8486466154191170060422) (lf 7822347327737772490804) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664621465768) (lf 1157554857747251238) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3457359) (lf 9002902911963730853926) (lf 3457359) (lf 3457359)))) (node (node (node (lf 900812294652559497) (lf 963877532305375248) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703081) (lf 8043564129339985739806) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 981896877409255500) (lf 185823505596499) (lf 185823505596499)) (node (lf 138555110105300) (lf 909818393321357350) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 7674638256168252850312) (lf 117660831432790) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 8043618178033072422952) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 141303754063990) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 129753513033766) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52231030431771) (lf 6862891440528599253016) (lf 52231030431771) (lf 52231030431771)) (node (lf 516145) (lf 8855401020266358947884) (lf 516145) (lf 516145)) (node (lf 729121) (lf 141298251284506) (lf 729121) (lf 729121)) (node (lf 3162407) (lf 765703207124287526) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034107016) (lf 6420178592157042720796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 58829979623499) (lf 954863185017077814) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925323) (lf 909835987185123398) (lf 1925323) (lf 1925323)) (node (lf 3490145) (lf 8707755008982864412714) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13758734475) (lf 878304192388087836) (lf 13758734475) (lf 13758734475)) (node (lf 1482805) (lf 8043618172535514284062) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9298239993616737894484) (lf 1761367) (lf 1761367)) (node (lf 136356019486902) (lf 93468018163726) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 819742003801809030) (lf 8855121781696298680336) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12819325099) (lf 918826691416653864) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956933029609626) (lf 909815644944941070) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056895) (lf 115462277578826) (lf 1056895) (lf 1056895))) (node (node (lf 8191210140627843072142) (lf 9297870665461944008728) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 837765196658720814) (lf 1548465) (lf 1548465)) (node (lf 1712289) (lf 1157562553523453978) (lf 1712289) (lf 1712289)) (node (lf 3391789) (lf 1125993376337838122) (lf 3391789) (lf 3391789))) (node (node (lf 59926672416811) (lf 7527046286976412385308) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432139) (lf 8043699252721969889338) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873069) (lf 1062960573539254346) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408241) (lf 9076707920249398837318) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1216014782356914191) (lf 954870334929666092) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11437260579666835849238) (lf 9298239963929923944478) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9076798002144061571270) (lf 1117012562812010586) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 9002902898769591320590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1269787) (lf 7600770206279531741200) (lf 1269787) (lf 1269787)) (node (lf 8389107765) (lf 1080956278002286632) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 11409825834) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 945846091768283158) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 7379481339386699038744) (lf 30239724216359) (lf 30239724216359)) (node (lf 696397) (lf 7527091336166825705524) (lf 696397) (lf 696397)) (node (lf 15503777959) (lf 129753378816033) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 1126015366570393682) (lf 3522881) (lf 3522881))) (node (node (lf 130304007577765) (lf 7527109337371195686940) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198023) (lf 9298239979323086733370) (lf 13893198023) (lf 13893198023)) (node (lf 16175128751) (lf 1157559260491448428) (lf 16175128751) (lf 16175128751)) (lf 3408249))))) (node (node (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 15906349229) (lf 9150422815860589019164) (lf 15906349229) (lf 15906349229)) (node (lf 14966972559) (lf 7822338331533634011208) (lf 14966972559) (lf 14966972559)) (node (lf 131957100691630) (lf 1157562559697469558) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 113809185431687) (lf 981891932828155950) (lf 113809185431687) (lf 113809185431687)) (node (lf 135802102669479) (lf 7527046293573482151976) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 1135043453995942008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827377979483) (lf 93468555034646) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1270046982769180699) (lf 9150296708473952649232) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685107373) (lf 7379481350381815316524) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 14093533217) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 7748380190965030502422) (lf 3375377) (lf 3375377))) (node (node (lf 100617059377319) (lf 8043564126041450856472) (lf 100617059377319) (lf 100617059377319)) (node (lf 179225630408775) (lf 8043618184630142189620) (lf 179225630408775) (lf 179225630408775)) (node (lf 66527500509225) (lf 765703206922960934) (lf 66527500509225) (lf 66527500509225)) (node (lf 3227975) (lf 1108015261712040044) (lf 3227975) (lf 3227975)))) (node (node (node (lf 92919001325703) (lf 3473791) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226767) (lf 7527028273677414498334) (lf 12819226767) (lf 12819226767)) (node (lf 14027432137) (lf 9150566955237920948296) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867093) (lf 91270472073254) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187857) (lf 981896882039767116) (lf 1187857) (lf 1187857)) (node (lf 3825639449) (lf 7896017203845363302440) (lf 3825639449) (lf 3825639449)) (node (lf 16711885013) (lf 93469294002218) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 14094205010) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1279072875734892573) (lf 918813497277120528) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 4228243487) (lf 7600959372857044434988) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 909815645481811990) (lf 14967038111) (lf 14967038111)) (node (lf 3195163) (lf 909817295017689114) (lf 3195163) (lf 3195163))) (node (node (lf 92919941079177) (lf 7600977376260437671960) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028807) (lf 1080962875072053300) (lf 7047028807) (lf 7047028807)) (node (lf 8255283307) (lf 1157533967294447658) (lf 8255283307) (lf 8255283307)) (node (lf 3227987) (lf 9224281855247157641254) (lf 3227987) (lf 3227987)))) (node (node (node (lf 10403045515) (lf 878297595049787416) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 8043591150937750011934) (lf 16174686383) (lf 16174686383)) (node (lf 119861130453186) (lf 1135019264740130892) (lf 119861130453186) (lf 119861130453186)) (node (lf 2023543) (lf 909835985507401798) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 5756068777307456864272) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232283) (lf 7527172394363048755240) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245066955) (lf 725164211931660302) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131196) (lf 111062083518506) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 86441664369572614550798350) (lf 8043483061248158040088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 9150666019036560490540) (lf 466993) (lf 466993)) (node (lf 1827025) (lf 891797393312587802) (lf 1827025) (lf 1827025)) (node (lf 3326247) (lf 1062940782531280934) (lf 3326247) (lf 3326247))) (node (node (lf 1342130966160048171) (lf 7822131141761518780444) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 120410416455883) (lf 8855419040162426601526) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1157552660871446598) (lf 1941613) (lf 1941613)) (node (lf 3228003) (lf 8707773023381373927466) (lf 3228003) (lf 3228003)))) (node (node (node (lf 94568470151306) (lf 878300893987373086) (lf 94568470151306) (lf 94568470151306)) (node (lf 12685058213) (lf 8043681222930297585694) (lf 12685058213) (lf 12685058213)) (node (lf 103366625961301253300994070) (lf 9298140915524447191126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955258445950812216) (lf 134149948997646) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1261038684137005078) (lf 6862891436130552741904) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16845856939) (lf 7896161319033439420456) (lf 16845856939) (lf 16845856939)) (node (lf 6241869901) (lf 1157559254183215118) (lf 6241869901) (lf 6241869901)) (node (lf 2105593) (lf 129756465823826) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 7600815246673852039192) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 9150485876150976970798) (lf 2105529) (lf 2105529)) (node (lf 1925315) (lf 93469495533610) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 1126008769500627014) (lf 3391797) (lf 3391797))) (node (node (lf 1351139265865973805) (lf 7600842270470639566876) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 15906611405) (lf 8855392020763685584954) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091565) (lf 1157562556744679498) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539313) (lf 9224434997425697816650) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 11208302727) (lf 3309947) (lf 11208302727) (lf 11208302727)) (node (lf 25841409253391) (lf 918820094346887196) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965263) (lf 918844283602698312) (lf 7583965263) (lf 7583965263)) (node (lf 128658297176238) (lf 1343624) (lf 128658297176238) (lf 128658297176238))) (node (node (lf 113810124955787) (lf 963877534721294388) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282290327) (lf 6715398561528040243240) (lf 12282290327) (lf 12282290327)) (node (lf 5973401625) (lf 141303082745889) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630651) (lf 11007115290) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 120407194837147) (lf 9150341744470226436112) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 8855220876281263800364) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 15839010924) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 7453250300183650320406) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 7379517368183718068248) (lf 100617059360903) (lf 100617059360903)) (node (lf 127007486189767) (lf 8043681235024925491252) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 1157533967026012198) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539273) (lf 7305676356389798494246) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187435657) (lf 878287698908119056) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719401) (lf 7822194193255813709854) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 1117002667207360584) (lf 14027399313) (lf 14027399313)) (node (lf 1675407239156768820) (lf 115459727884370) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10035389090458612408334) (lf 963886881576763476) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8120639513) (lf 7600878305864728363048) (lf 8120639513) (lf 8120639513)) (node (lf 16711884953) (lf 141300801273930) (lf 16711884953) (lf 16711884953)) (node (lf 68727329366077) (lf 16510124150) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224602) (lf 9298239956233342550032) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 7822338316140471222316) (lf 12819325103) (lf 12819325103)) (node (lf 778321) (lf 1157552657650221078) (lf 778321) (lf 778321)) (node (lf 3391773) (lf 7453232287984164061210) (lf 3391773) (lf 3391773))) (node (node (lf 128104984289445) (lf 7896161310237346398232) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 9150485880549023481910) (lf 128107668906121) (lf 128107668906121)) (node (lf 8255266859) (lf 1157552658992398378) (lf 8255266859) (lf 8255266859)) (node (lf 3473751) (lf 9076843010646034153510) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13624369291) (lf 918841536568459288) (lf 13624369291) (lf 13624369291)) (node (lf 11879653521) (lf 9150404802561591132190) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206611) (lf 9298122896727891165262) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975031351) (lf 1098989368880562250) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985504407) (lf 6420151563962208682000) (lf 100615985504407) (lf 100615985504407)) (node (lf 94905178124558541550600218) (lf 8043681228427855724584) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 141298251186190) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243728991) (lf 134151828045866) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 122606218076303) (lf 6198817661073102192664) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 7379508373079091216430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810641) (lf 1157540563290570778) (lf 1810641) (lf 1810641)) (node (lf 3506473) (lf 891806195714146346) (lf 3506473) (lf 3506473))) (node (node (lf 129205167038635) (lf 9150296715071022415900) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 1080963974583681078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68726792233005) (lf 1157560357452955718) (lf 68726792233005) (lf 68726792233005)) (node (lf 3178857) (lf 9002956957358282653738) (lf 3178857) (lf 3178857)))) (node (node (node (lf 112161730035856) (lf 954870333990141982) (lf 112161730035856) (lf 112161730035856)) (node (lf 134702859460773) (lf 8043708244528061857822) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 1080981566769725526) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775554777) (lf 7305604285601620901902) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101715094462601) (lf 8043483056850111528976) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548349) (lf 9150548923247225389096) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 10805755926) (lf 8389369941) (lf 8389369941)) (node (lf 3318163) (lf 137454792163436) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 6420241640352802766872) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9150548926545760272430) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15638257863) (lf 141300533067846) (lf 15638257863) (lf 15638257863)) (node (lf 3522875) (lf 1098989370759610442) (lf 3522875) (lf 3522875))) (node (node (lf 103915460059301) (lf 7527082315773431414812) (lf 103915460059301) (lf 103915460059301)) (node (lf 43435743043599) (lf 9298122885732774887482) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135039063399415980) (lf 1157554860700041298) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3342709) (lf 9224471044914414518380) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 11879702695) (lf 8855419025868775440412) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 927851482857455688) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161131920359472) (lf 13557104714) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113811198697607) (lf 954870335869190202) (lf 113811198697607) (lf 113811198697607)) (node (lf 135802505322663) (lf 7822203205952626606120) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 1319048) (lf 8120901705) (lf 8120901705)) (node (lf 138004481663163) (lf 127553684439066) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 102815008776331) (lf 7896026197850478526480) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091037) (lf 7527082324569524437036) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 17248993398) (lf 8523604055) (lf 8523604055)) (node (lf 3293463) (lf 8560199059796312801302) (lf 3293463) (lf 3293463))) (node (node (lf 1035927981128999046) (lf 7379535382582227583000) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489772093634) (lf 7896125296833490157620) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789159081) (lf 1157540564095877158) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342667) (lf 7748524314949199642662) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900803498022609030) (lf 878304191582781456) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3288702993) (lf 7379481342685233922078) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 8855419052257054507084) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028021) (lf 135250937184374) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114908697059465) (lf 116561319805012) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622839) (lf 9150404808059149271080) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 141303082975340) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 111061815083046) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52228882915351) (lf 6198808653873847435288) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819226783) (lf 7822347323339725979692) (lf 12819226783) (lf 12819226783)) (node (lf 761889) (lf 1157562553255018518) (lf 761889) (lf 761889)) (node (lf 3359007) (lf 8707628899397204787226) (lf 3359007) (lf 3359007))) (node (node (lf 6789194545579406164104) (lf 1134990677437808664) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044953874766045320) (lf 7896134305132256542774) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906726091) (lf 1157560355573907498) (lf 15906726091) (lf 15906726091)) (node (lf 3408225) (lf 7453376411968333201450) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13758505099) (lf 981891931351760920) (lf 13758505099) (lf 13758505099)) (node (lf 1491124) (lf 7600896314765679738910) (lf 1491124) (lf 1491124)) (node (lf 134154915848402) (lf 1117005965742243918) (lf 134154915848402) (lf 134154915848402)) (node (lf 135805189939383) (lf 82472901722126) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 7600743184681767469072) (lf 118208171532423) (lf 118208171532423)) (node (lf 103916399583387) (lf 7822338313941447966760) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 891790796242821134) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577273406) (lf 115462009143366) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8191075032088930599054) (lf 7526983234382605828120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 9150404811357684154414) (lf 1564833) (lf 1564833)) (node (lf 2105561) (lf 1157559254988521498) (lf 2105561) (lf 2105561)) (node (lf 3260715) (lf 1062942981554536490) (lf 3260715) (lf 3260715))) (node (node (lf 1053944578930204810) (lf 7527028272577902870556) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 7315497035) (lf 8043681238323460374586) (lf 7315497035) (lf 7315497035)) (node (lf 13429788191944845393964) (lf 1157540566511796298) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3244397) (lf 9224480015829785559082) (lf 3244397) (lf 3244397)))) (node (node (node (lf 43433863553039) (lf 900827139132686376) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508503) (lf 9150566932148176764958) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 9298239996915272777818) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 9224137726864941989902) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 972878685320454294) (lf 6862900443329807499280) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107771) (lf 9298140890235679752232) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 11141128230) (lf 8389369885) (lf 8389369885)) (node (lf 3482023) (lf 765702106673135638) (lf 3482023) (lf 3482023))) (node (node (lf 12080971941) (lf 7822194189957278826520) (lf 12080971941) (lf 12080971941)) (node (lf 5704884297) (lf 1080959576537169966) (lf 5704884297) (lf 5704884297)) (node (lf 1892519) (lf 115459727441953) (lf 1892519) (lf 1892519)) (node (lf 3440961) (lf 1062964971787092050) (lf 3440961) (lf 3440961))) (node (node (lf 130304812884139) (lf 8043600157037493141532) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448523) (lf 9298140900131284402234) (lf 14027448523) (lf 14027448523)) (node (lf 16175161551) (lf 1157559260223012968) (lf 16175161551) (lf 16175161551)) (lf 3309943)))) (node (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819226795) (lf 9298239962830412316700) (lf 12819226795) (lf 12819226795)) (node (lf 14027448525) (lf 9150548940839411433544) (lf 14027448525) (lf 14027448525)) (node (lf 16175177905) (lf 16375677044) (lf 16175177905) (lf 16175177905))) (node (node (lf 7600842263877932630150) (lf 963880284506996808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825655861) (lf 7379508369780556333096) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 11007172744) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 11141414950) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 981886983952629915) (lf 9297996761853464100880) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 7527109346167288709164) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 765700457405693974) (lf 14967070935) (lf 14967070935)) (node (lf 3424537) (lf 9224434968838395494422) (lf 3424537) (lf 3424537))) (node (node (lf 10920940896786848227366) (lf 7527172385566955733016) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 8486466157489704943750) (lf 7896161325630509187124) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080992019110232232) (lf 1157559255793827878) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490127) (lf 9076689888258703278118) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1171595) (lf 981891930814890000) (lf 1171595) (lf 1171595)) (node (lf 7583703057) (lf 6862999530218191224862) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 9150666036628746534988) (lf 120410953392339) (lf 120410953392339)) (node (lf 138555110105268) (lf 1125991175435534374) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1237015) (lf 1117024662070427760) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 8855274917277769089064) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357895706) (lf 137449759113338) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 134151559610406) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636696838159) (lf 7379400274593406222360) (lf 34636696838159) (lf 34636696838159)) (node (lf 516129) (lf 9150548925446248644652) (lf 516129) (lf 516129)) (node (lf 663585) (lf 747686059164614682) (lf 663585) (lf 663585)) (node (lf 3211559) (lf 891803996690890790) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 6862900449926877265948) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063703115) (lf 8043744286519220420662) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1925291) (lf 1157536168196784198) (lf 1925291) (lf 1925291)) (node (lf 3514795) (lf 9002902914162754109482) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11611119761) (lf 954870333855924252) (lf 11611119761) (lf 11611119761)) (node (lf 1387172460931514421) (lf 8855274911780210950174) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 65426781003847) (lf 1080980467258097748) (lf 65426781003847) (lf 65426781003847)) (node (lf 1117028512710705334) (lf 108861181181966) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 963857191877664902) (lf 9150269686876188377104) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325083) (lf 7822347321140702724136) (lf 12819325083) (lf 12819325083)) (node (lf 9224362949183415074970) (lf 1157540562485264398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056893) (lf 134153975529546) (lf 1056893) (lf 1056893))) (node (node (lf 1318945) (lf 711652312464211992) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 7527172397661583638574) (lf 1548449) (lf 1548449)) (node (lf 9445732885817342951584) (lf 91270471270433) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440941) (lf 909835987386449990) (lf 3440941) (lf 3440941))) (node (node (lf 59927477723179) (lf 7822194192156302082076) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306960629963) (lf 918836587021303866) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104127639757) (lf 1157554860163170378) (lf 139104127639757) (lf 139104127639757)) (node (lf 3441009) (lf 9224281872839343685702) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1216014783430656015) (lf 878301994572759086) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639143) (lf 1080950780444147742) (lf 12416639143) (lf 12416639143)) (node (lf 8191327264458147414166) (lf 1135026961321525338) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 9224263827654508593166) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 32437673631771) (lf 7822131135164449013776) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9298275998224501112872) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 17248370730) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 1062939682080129046) (lf 3211535) (lf 3211535))) (node (node (lf 1324087980348211239) (lf 7527055291976643887128) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521466952) (lf 819754096684089396) (lf 178126521466952) (lf 178126521466952)) (node (lf 1908841) (lf 141303083204716) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1062977066414997608) (lf 3547567) (lf 3547567))) (node (node (lf 15906250925) (lf 7600896313666168111132) (lf 15906250925) (lf 15906250925)) (node (lf 113813078204559) (lf 1080966173606936634) (lf 113813078204559) (lf 113813078204559)) (node (lf 16174932143) (lf 1157560360003092588) (lf 16174932143) (lf 16174932143)) (lf 3424633))))) (node (node (node (node (node (lf 13020250246) (lf 3187075) (lf 13020250246) (lf 13020250246)) (node (lf 8707709976289488486564) (lf 9297996768450533867548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8191291231262545068174) (lf 8855355999663247949896) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080992568866095278) (lf 9530572814) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 96217938927759) (lf 900827139937992756) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819292327) (lf 7822194198753371848744) (lf 12819292327) (lf 12819292327)) (node (lf 1777753) (lf 10805641345) (lf 1777753) (lf 1777753)) (node (lf 69827377979451) (lf 111060741341206) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1270064574955225115) (lf 6641584550441164013584) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107357) (lf 7527055302971760164908) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 14094180434) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 9076545764274534137878) (lf 3408145) (lf 3408145))) (node (node (lf 96218610196615) (lf 7379508360984463310872) (lf 96218610196615) (lf 96218610196615)) (node (lf 179226167279687) (lf 7527172400960118521908) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621361844068098120) (lf 1157518573862993958) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3260743) (lf 1126029660221554796) (lf 3260743) (lf 3260743)))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (node (lf 7010555477762724118670) (lf 8043537107742221467678) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16174948557) (lf 9298239987019668127816) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 93469495328810) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1225005489071464462) (lf 112163273293900) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 8120639541) (lf 810740300359565352) (lf 8120639541) (lf 8120639541)) (node (lf 14564368537) (lf 141298653790250) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 15570600040) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12684861595) (lf 8043744265628499492880) (lf 12684861595) (lf 12684861595)) (node (lf 8523341871) (lf 7822320301741961707564) (lf 8523341871) (lf 8523341871)) (node (lf 14966972575) (lf 1157540563022135318) (lf 14966972575) (lf 14966972575)) (node (lf 3244315) (lf 945846092036718618) (lf 3244315) (lf 3244315))) (node (node (lf 128104447402149) (lf 7896125281440327368728) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047159881) (lf 1135006070600597556) (lf 7047159881) (lf 7047159881)) (node (lf 7315742795) (lf 909820594022334506) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 8707809049979369701414) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476787339) (lf 878300893584719896) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 6863008537417445982238) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 954876379156611150) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 945866981549686858) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252030385236410391) (lf 5829855753602429288464) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67623924883483) (lf 7600959370658021179432) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003676356819) (lf 1157509776159227918) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345000124) (lf 115460130095146) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 87421577519247) (lf 9150287705672744402968) (lf 87421577519247) (lf 87421577519247)) (node (lf 466977) (lf 1080958477025542188) (lf 466977) (lf 466977)) (node (lf 2105567) (lf 1157533966220705818) (lf 2105567) (lf 2105567)) (node (lf 3375401) (lf 1098969579550310438) (lf 3375401) (lf 3375401))) (node (node (lf 1342130966965354539) (lf 7895918118056491204636) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 129207314784459) (lf 981884782781349942) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 1062958374515998790) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260771) (lf 9002920928561263624234) (lf 3260771) (lf 3260771)))) (node (node (node (lf 112160656195722) (lf 878304192522305566) (lf 112160656195722) (lf 112160656195722)) (node (lf 16443220149) (lf 9150485867354883948574) (lf 16443220149) (lf 16443220149)) (node (lf 119311441748167) (lf 981902374967394390) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445145505848) (lf 135249460641806) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10330573028833030774806) (lf 7379400270195359711248) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16845856923) (lf 8043735271623384268840) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 1157560353694859278) (lf 8389369947) (lf 8389369947)) (node (lf 2105585) (lf 134154512400466) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 7822176175558769311768) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 900815591442022446) (lf 1450145) (lf 1450145)) (node (lf 15705358530) (lf 141298654019626) (lf 15705358530) (lf 15705358530)) (node (lf 3424565) (lf 945866983428735050) (lf 3424565) (lf 3424565))) (node (node (lf 97318390292645) (lf 8043564128240474112028) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472298815690) (lf 954865384040333370) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057627309) (lf 1044950569250865185) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178869) (lf 9224471026222716846154) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 11142112670088899641358) (lf 8043708243428550230044) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 7896134315027861192776) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 11141185574) (lf 1974385) (lf 1974385))) (node (node (lf 113811198697611) (lf 107214464335924) (lf 113811198697611) (lf 113811198697611)) (node (lf 16577388711) (lf 7379481348182792060968) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 134151224172660) (lf 5973385289) (lf 5973385289)) (node (lf 69827243499579) (lf 91269800181786) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102814874558603) (lf 756683910691487760) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 9297942734051098345516) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 17248911468) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 8707628897198181531670) (lf 3522833) (lf 3522833))) (node (node (lf 819750800968704134) (lf 7527091320773662916632) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 113812943986823) (lf 900818889976905780) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608430249) (lf 909818389160312865) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195211) (lf 7453250308979743342630) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110512261177481) (lf 878288798419763216) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719377) (lf 7895981169550786134046) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 1135017065716875336) (lf 16174948497) (lf 16174948497)) (node (lf 1675405039931916340) (lf 127554355789928) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1225023082331373585) (lf 981901280086278228) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 12416639157) (lf 7822239234749645635624) (lf 12416639157) (lf 12416639157)) (node (lf 1794139) (lf 115459526557778) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 16778559610) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 1080943083862753296) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 8043699245025388494892) (lf 12819325087) (lf 12819325087)) (node (lf 778273) (lf 1107974029086474262) (lf 778273) (lf 778273)) (node (lf 3440925) (lf 7748380193164053757978) (lf 3440925) (lf 3440925))) (node (node (lf 101716168319113) (lf 954846692342661144) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044953874766045382) (lf 900819989488533558) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7181262891) (lf 1062942981353209898) (lf 7181262891) (lf 7181262891)) (node (lf 3391835) (lf 9224416963235979001894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13624500363) (lf 927848735823216664) (lf 13624500363) (lf 13624500363)) (node (lf 16174686377) (lf 819742002056183838) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716114) (lf 963883578411368526) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 1107996568135319626) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615582834823) (lf 6641512492847125954576) (lf 100615582834823) (lf 100615582834823)) (node (lf 12685107371) (lf 9298059825442386935848) (lf 12685107371) (lf 12685107371)) (node (lf 120410684874907) (lf 1157516373229092878) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728959) (lf 135251339690026) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 105014031999119) (lf 6346391613663047041048) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 7527082325669036064814) (lf 1564861) (lf 1564861)) (node (lf 2105565) (lf 1157552657918656538) (lf 2105565) (lf 2105565)) (node (lf 3162411) (lf 909820594223661098) (lf 3162411) (lf 3162411))) (node (node (lf 837765199746654346) (lf 9297870667660967264284) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8634058124478159274122) (lf 1116992771602710582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408012) (lf 1126008766681628705) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211625) (lf 9224416965435002257450) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1171471) (lf 963877533244899358) (lf 1171471) (lf 1171471)) (node (lf 1098981675520925860) (lf 8043735266125826129950) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804653068499) (lf 1117010363788755030) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554745) (lf 7748380186566983991310) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 119307280507017) (lf 6198817656675055681552) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124085) (lf 963862687690440744) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 10805788698) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 137455329034356) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 7379472332187444281368) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 963865986225324078) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 111061680865313) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 1107996570014367818) (lf 3350935) (lf 3350935))) (node (node (lf 11611234469) (lf 7822230220953321111580) (lf 11611234469) (lf 11611234469)) (node (lf 52232104501263) (lf 963872583295090746) (lf 52232104501263) (lf 52232104501263)) (node (lf 1080994218401956012) (lf 1157560358258262098) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3211639) (lf 9224480052113669275756) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 11879702671) (lf 9150566931048665137180) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 954873080621727816) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279994892218925104) (lf 14093975634) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 113811198828687) (lf 981891933633462330) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322647) (lf 8855220874082240544808) (lf 135802505322647) (lf 135802505322647)) (node (lf 5973286937) (lf 2105480) (lf 5973286937) (lf 5973286937)) (node (lf 138555311341786) (lf 134150754304026) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 120409073901723) (lf 9150404794865009737744) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 16778535034) (lf 6376054815) (lf 6376054815)) (node (lf 3326231) (lf 9002920917566147346454) (lf 3326231) (lf 3326231))) (node (node (lf 1035927981531652230) (lf 7600896311467144855576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 8043699249423435006004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835670185) (lf 1157552658723962918) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391821) (lf 8560181054193896308774) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294115631238) (lf 900827137522073616) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7583703085) (lf 7527055295275178770462) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 9150566957436944203852) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641074869) (lf 137449960439930) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 11879456905) (lf 981902379597906006) (lf 11879456905) (lf 11879456905)) (node (lf 12416622761) (lf 819747499614322728) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 134151224230004) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 115459861659686) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 34636696870927) (lf 6346382606463792283672) (lf 34636696870927) (lf 34636696870927)) (node (lf 860289795624386718) (lf 8043735273822407524396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 729169) (lf 90170288513050) (lf 729169) (lf 729169)) (node (lf 3473695) (lf 9224137733462011756570) (lf 3473695) (lf 3473695))) (node (node (lf 8560118009301034123428) (lf 6198817663272125448220) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1663051) (lf 8855364996966898057270) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1157562554597195818) (lf 15906726059) (lf 15906726059)) (node (lf 3440993) (lf 7748524317148222898218) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11611119755) (lf 1135014318682636312) (lf 11611119755) (lf 11611119755)) (node (lf 1523892) (lf 7822257243650597011486) (lf 1523892) (lf 1523892)) (node (lf 134155184283858) (lf 1135020364251758670) (lf 134155184283858) (lf 134155184283858)) (node (lf 136356019618006) (lf 11007016974) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 118209782210711) (lf 7895891089861657165840) (lf 118209782210711) (lf 118209782210711)) (node (lf 138001394393259) (lf 7896125290236420390952) (lf 138001394393259) (lf 138001394393259)) (node (lf 8191345281055680184474) (lf 1157533965415399438) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893308837950) (lf 134153707094086) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8191210140627843104918) (lf 7600770210677578252312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 8043618181331607306286) (lf 2105535) (lf 2105535)) (node (lf 1777825) (lf 1157560354500165658) (lf 1777825) (lf 1777825)) (node (lf 3309867) (lf 1098971778573565994) (lf 3309867) (lf 3309867))) (node (node (lf 1053944579064422538) (lf 8043537106642709839900) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12249124504285802504266) (lf 8855337977568157040698) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 139104396091627) (lf 1157552661139882058) (lf 139104396091627) (lf 139104396091627)) (node (lf 3285391) (lf 8560199086184591867974) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43433863667727) (lf 954870334661230632) (lf 43433863667727) (lf 43433863667727)) (node (lf 65425170161703) (lf 9298140884738121613342) (lf 65425170161703) (lf 65425170161703)) (node (lf 135804116164759) (lf 1080983765792981082) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360920) (lf 7453376396575170412558) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7969822190145161576584) (lf 7379409277394614468624) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094074925) (lf 981877086199955496) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 17248337958) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 891802896239738902) (lf 3514795) (lf 3514795))) (node (node (lf 12081004709) (lf 7895981166252251250712) (lf 12081004709) (lf 12081004709)) (node (lf 630857) (lf 1116988373556199470) (lf 630857) (lf 630857)) (node (lf 16577781959) (lf 141301338374226) (lf 16577781959) (lf 16577781959)) (node (lf 3473729) (lf 1098993768806121554) (lf 3473729) (lf 3473729))) (node (node (lf 15906218155) (lf 819740902544556060) (lf 15906218155) (lf 15906218155)) (node (lf 14027448519) (lf 981886981804605498) (lf 14027448519) (lf 14027448519)) (node (lf 16175161519) (lf 1157560359734657128) (lf 16175161519) (lf 16175161519)) (lf 3342711)))) (node (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745452175) (lf 1080949680932519964) (lf 11745452175) (lf 11745452175)) (node (lf 14027448521) (lf 9298122893429356281928) (lf 14027448521) (lf 14027448521)) (node (lf 16174948529) (lf 16509894774) (lf 16174948529) (lf 16174948529))) (node (node (lf 7600842271574581174410) (lf 109964250038344) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3825655833) (lf 7527082322370501181480) (lf 3825655833) (lf 3825655833)) (node (lf 16711885015) (lf 17248321672) (lf 16711885015) (lf 16711885015)) (node (lf 138004414546106) (lf 11409850410) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 981886983818403978) (lf 837748703984304144) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228309039) (lf 7822257251347178405932) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 1157518572789252118) (lf 14967070927) (lf 14967070927)) (node (lf 3473689) (lf 747687708432056346) (lf 3473689) (lf 3473689))) (node (node (lf 1333122668064800809) (lf 7600959361861928157208) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1646665) (lf 8043735278220454035508) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 1157560355305472038) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3539279) (lf 7748542329347709157414) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1269899) (lf 878287699444989976) (lf 1269899) (lf 1269899)) (node (lf 11879702701) (lf 7527082316872943042590) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739748034) (lf 1080976069211586636) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136355885252788) (lf 909820592344612906) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 30238650343447) (lf 1135039060579942512) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622825) (lf 9150422822457658785832) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 141304022499450) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180221) (lf 135251071254566) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52231030431767) (lf 7526974227183351070744) (lf 52231030431767) (lf 52231030431767)) (node (lf 499769) (lf 9298122878036193493036) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 1157516374034399258) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227943) (lf 909818395200405542) (lf 3227943) (lf 3227943))) (node (node (lf 32438747504683) (lf 7379409283991684235292) (lf 32438747504683) (lf 32438747504683)) (node (lf 1486246156383649867) (lf 8855401025763917086774) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16846250187) (lf 945864778902454305) (lf 16846250187) (lf 16846250187)) (node (lf 3539297) (lf 9076689890457726533674) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13758603409) (lf 981891931620196380) (lf 13758603409) (lf 13758603409)) (node (lf 1387172460931514421) (lf 9150422816960100646942) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 47834326425623) (lf 1135023662786642004) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 111060204470286) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386419859607) (lf 9297843639466133225488) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16845889723) (lf 8855364989270316662824) (lf 16845889723) (lf 16845889723)) (node (lf 9224371956382669815962) (lf 1044913185855119374) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056889) (lf 135253487173706) (lf 1056889) (lf 1056889))) (node (node (lf 270367) (lf 6420223625954293252120) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 7600959373956556062766) (lf 2105533) (lf 2105533)) (node (lf 2900074) (lf 91270472278054) (lf 2900074) (lf 2900074)) (node (lf 3457325) (lf 945864784405479494) (lf 3457325) (lf 3457325))) (node (node (lf 1351112876781576234) (lf 8043555121041219354652) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 14832738507) (lf 7896134307331279798330) (lf 14832738507) (lf 14832738507)) (node (lf 139104127639725) (lf 1157559258209747018) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457393) (lf 9224434995226674561094) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1216014783430770703) (lf 900827139535339566) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416639127) (lf 1134993975972691998) (lf 12416639127) (lf 12416639127)) (node (lf 9076798002144061571222) (lf 9298276037806919712880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 9224434964440348983310) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 50029859676187) (lf 7895918111459421437968) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107757) (lf 1116985075021316136) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 13288874054) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 1107975678353915926) (lf 3244303) (lf 3244303))) (node (node (lf 161631296618535) (lf 7600842268271616311320) (lf 161631296618535) (lf 161631296618535)) (node (lf 1630279) (lf 7379535397975390371892) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 141303754293366) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178821) (lf 1108013062688784488) (lf 3178821) (lf 3178821))) (node (node (lf 12684992677) (lf 7822257242551085383708) (lf 12684992677) (lf 12684992677)) (node (lf 13893197967) (lf 9298276008120105762874) (lf 13893197967) (lf 13893197967)) (node (lf 15772278959) (lf 1126029660020228204) (lf 15772278959) (lf 15772278959)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p27503 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb2876c6e70c4143ae1e28406a1d316f4302495792ae01c44bf50e78ee60d32800c55f20020712864d0c906994396199832f04b1438e094855ca1c30dbc1c78006a1bf101c2dd8604a1bb00fc03250db8df21efa86cc6f30ff9435e29f872d10261ed2546cab7064e2a3286ac77321a7204c3ad50d18396061c11347bb8dee1eec29f50cf8a7e1ecc37d881d0dad43362a18406a1970e3c00e429d853a19341a686d721931dc4863c81f10391c96392871190121c42862cf7b096e3dc2861c8130ec94306254867ca17f09940bb50bd82121e94393c7f10e4d42ee2d985f0a1730b7c6c1c28704b136062cb867e8ecf36046c1836c8e5f049412f872f0ffe1d9a85bc5c10acd42d62b78566a1670c2c123836c81e705ac079415382ce054a858c5b30acd33de1f6838499e733cc67b836c9b0f14143654d859b0a361c1b650af8036001a394c7290fae1d52802c717200a157a856c2710586096267eccfb19fa0db2818c5af077e40c40e340f782d612ac07b50ab82d603da854c5a91ed5429e2d481c8a14b059c1978152a147415c3d2480d8f62203237fc07f0dfe1e12850c45f20ba0e1a84fc5730acd42762e18566a13716f42b350998b7a40ea39fc73f0dff1fc437f50978b760dc481d509586e2170c1e750938ae2197a848c5bb0acd423e2de82e503ad42362dc85668dd71bfc375873f02fd0e561b783948daf1b6c36b508b8dba13d41a681250ee64226409872ca10b1b8430a9083869a1f7c3f08776a103204c3ed507f8fe2202a83ec04103de019281dc5710acd350e13882588fa7201c3e94b69a08a05fa55fc7c30abd2af62b8865c95731d04389c7d70e251e463718b0d16d11e2625c90608dd31b9c3728abf157215fc55e408f82f21b9c371854f0a8e0da41ab85b90d2e1a6417286e90c061814113808f012a0ffc26b8373000d1bb63d887888dd316e4371869905ca0b0c3c88d430dda1ba40cc8d3b207605ca808c7c50dd64042376c6e30d320b946a186e70b5e16a46a590471aa51ba62b887911aae41f42dc86e30d2e1b9c3768d4b099a353422e90810ea21ba439e878302fe41fc1c450818ae21e446ab85b90dc61a5c3768d4b099a353483e845d0d320b946a182c3095e1b9c8338cc707fe1824104817f0ddf1d1421d86ef0f55419e10681c88ddb1e442dc86e30d320b946a182c30d2e12bc37390670dce1d443ab86e90dda1cf43c9817f078641fe10483e90c113376004809a8f2316e43718cdd0d320b0c37387910c12082483f90810ea61bac3e290850abd420637386e3039207042d785a903b217b46ee507f8b721b8c34c82e519f91e462dc86e30d320b9466e85470ae6158c2ac84070f22406c653479199ba151c2b98559080e0fa42dc86e30d2e12bc34c82c305ca15a483e907f0ac605e41b4836521021bac3a98791210a071c84181d9007a05cc843c007001206e2842c5b90dc6337437385af0b5237742f682031ae5420e1e18d72a1031e141d28384a0ff1b9c6eb8dad0b5e400c833c1c9041218241f4902099bb41f42b485730ae2158c2dc86e30d320b941618697095e05e437385550a8e0da41ab84cd08f6337483f908108ba418421d83e90f461e9430486e90dd6089c39e87830e4e060c0bf838704e209e483190671a59418e37386e520c54206257907f058605e4373836906ae36d46fb90810c12089c0249083074a0e1c22f901f1a61420e3c187890dd21bb43a88743038205fc0ec906ea1031b9c37183e9078a17ac1d28dfd070a16a43c581c90eb31bbc3ac507f8dce082430483e907fe41846da820d19cd33762dc86e30d2e133434c82e505861b9c6d5907f0412083430483ff19b941fe6d586e70dc641fc2d490471bd941fe8078daaa0fb16e4371869905ca15cc6d282c30d2e12bc373907d201e16bc2d48dbd208e372283ec5730dce0824106860919ae0fa41ff8dbd0b5e408283dc5af20f30f0c81881c8a0ef40941c250758dde1d12839c745071241c6377878a8dfb202437e506f833205cc6bf505987da4162836c6e70dca16642cd839f03320e14835c17f0f121ec43a150698ad21662833c011021204bc0714bc98dce1b942c185851791419682d8388a0c7160c2c28c68a0c3117482fc38920bb10ec82dc78310121e8a82cc5a72041415e3f88790a0ab112482650498dce1b8c824505388b610ea828c3b3209f002c00347a98f621ea23e3c7c70abd41362af84390f8f1f1c825c7d70f4d41260f885eca08f0f842f550458abe1cf440487c2a087116c32b50418f8e157a81fc5a720593ffe7ff8790a07b008c05d503b83b240e680181c6a06f02c4004803d01392dde3268b7698ab192c62a502b807a40aa81ac6e50dc609a431e5021a0520f0a586c6e70dc64084586503386e6159a818c757205f1ec43c9502da0520f02815c015000d40a68058790a04f0e24812d0130f1d408e37284730cad408637386e30b9617345b94b0d961e171c586501f8022001a80ec565203700f480cc009000d405e2af8389202b1f0c809c8090f0540463a981c6a01f157c80081c8a01b1fc43a94ffd9ffa0722805c6eb20131f142af50078cae0a4423e50058dde1f2a801c55f20031d4c7ffc7f10f893ff60c18ffb8ea23fe6404873c9fef1b9c10d86049feb17b46cd4ff3882e08ec2c186149fe315642aa838b075d) (q (ReplayFast.packedGroup 6 0x189c5cc816f14d51cbe3728c430dc631142ac836b06d21d9449280bb007a2df4506806b09ea0c040b78b99054e05843974b7da2521b8c62286e7187e0174535cb330b9232d23b2c54f06d60d7c052876502de01b40348773807e04b23b2c55506d60d945cc825f16f90976378876504b9097e3728c4309320a9c3718c4505f61b9c61f841b047a059436c854706d60d5c12f87650de21c1c38d87730156039c1a6806f017a04f40ad8a6aa10f097c861871a9fef16f47fb4fff803606e261dc6e70dca2f762b4859a979f1b9c372856f034e166a3e0c7c10abd2f362af8fff077d2f1e3728c430dc631141b2835f0c46189c1378b988e5b1cb4409871a97671bd43ef4b7d81f226a258dc01301752ade34086e3188a153c2a3835f06ae0bac26d8bdd0d1630ea527c00713ee05bc029803693ef0da41af8041040d264e65483a51965246610185ec9127008400347db8026001a248c36906ca421a088c111092215542a784588c2306c40b941118dce2f343728bcf027e2ebc2bf8495082e1b8c5e888930db215542a7836b06ca0d7c3118611163608dc2e482ff0c2e1f6c3ee86f10de620443fe86b70cd213d427382ad13ee2f1c4c9812d01f203d4088904e8c23293c37286e30dce04fc31e85a10c4644c4449836906be05bc10380410c222adc4c946118dce2f343728bcf027e2ebc2bf8495082e1b6415686690ffa1bcc30881630e1227dc02e8919047a02ba308c6e7179a1b945e7813f175e15fc24a86e317a21b6489a86110b8e24640308bb2956f44bc0034a4f8dce2f343718bd122621b945e7813f175e15fc6f985c71766172458d8623092a224c2aa836b06ca0184031805b123227dc30882ad1326453c07c44918dc62f443728bcf177618943738bcd027e2ebc2bf913106ca0d7c1ba8bb3149e37ec2e48b1b00c2018c48c89f709220aac1538b7d156d293e37286e30c7518463718bd1060213d43738bcd083608f40b286e5179e1b641b5861089231b8c5e8830109ea1b9c5e6841b047a05943728bcf0db20dac31284910c2319a43fd87fd0de21bcc39687090f6e048c055853f01f604e40379103149d04fe2ac85550c2215f41da86e7179a1b945e786110b022adc3718bd10db2451c018802f132624640b1841b027e2ecc2e380af0e1a1bdc3f18612827f1b9c5e686e5179e18442c08ab7005e246401889930052452c8a386e7179a106c3728bcf0932058c44980af0e0e1c2438586f10de61bd4396871d0eee1ee4074813f13ee44e602c8006827f02f43718bd10db2151c1b5835709ea0c0429f8123069a04fc07d8157149d184689886e5179e1b9c5e686e317a2224c2ac85550a9e0dac1b286110b92171c58d8bb3227245341f3804300c2018c48c89f702ca08f427a830122921c1c378872d0246450c24c8993228a453e82780f4a2731b945e7855506d60d94156914b227145363728bcf177612443718bd10c4a1b9c5e686110b8e2ecc2e48b1b0db219a43fe86f30e12018448c823d2293018448c913f82ca44fa308d1310dca2f3c3738bcd0dc62f4436c8cb5228e18443ee86f30ffa452c8a48bbb0c4a124433451498dca2f3c8988cb522961b9c5e691470c221f743798749229212644c98031033e2ada8a5c2ab055a2adc0188992a29344c465a86e7179a451c30887dd0de61ff43728bcf0db215542a786690c461162308c6e7179a1b643085147847608f455b802f123145162aa836b06ca03e28a1c0fb0dca2f3c3738bcd0dc62f4436c85550a9e0dac1af8459025a188c4fb8669226a1ff42e485c70de62c6c5d9870900c224648a0c23d227f106c057513d8976375289dc23d0836185a89bc2fb0d6d44d618084f50cd21adc3fd913390262042898c6e70dc616c42f585ed226a17143728bcf179a1b648998ab7055608ec89d9131226e19a2898c6e70dc616c42f585ed0dca2f3c4498499132644bc898513b8dc61b945e78bd10aaa153c311862508b22eea89cc0f9132544de3fe86f30fba185c20d8061123144ce37386e30b6217b489a88930dca44cc31e856702de15a46bc47818f621e02899d1330dce1b8c2d885ed06ca0d7c89b8b7d9a2a2df289bc6e5179e1b9c371913517a2189c8348df4a26716c444991330b1f163c2b351358dce2f343728bcf0afe2ebc2c08ab70afa44ce2d8889304aa1b9c371836906ca17b42f5816f037600a4898c05b000d34560b7826e8e471be4391477f9a2a198c685460b8abe1dfc40387c08c13182c2b08608a25f15541b5836501ea002c07c512d85ce096261bc6e70dca30dc2e38c72a257011409051298dce1b8c2d885eaa24f15c430151258dc616e434c51238ae60e72890c6e5223f15c432b511d807e001a88dd04503054466371869709a2023a838c74520e20e1a88bc36906ae006c00a8226a22b0da41ab80170022089a889c045000d44462d7855ea21f0764800510d8dce1b8c2db85ea822b0cbc08a8158a217164c33f5109848e05bc0da49e1a2120bd417889e0a213276417f8a06873b0dbc1ce5107884a0ec2882d0d70249437e2a390dea1ef107c87b510386ae151c0ac5101807e01a287fc169025943f61988258a1f700fc09050f98a7e1b4c86387b2a1ef43841d850f582d20c1c195836ca1e701d40398950a1a30cb486850f18f060e1a310c6e708561882877c5470a92) (ReplayFast.packedGroup 6 0x40407e8a788eff0b1c0e3477582f6365a3b9c009008e001a13dc16309ea44c209ec6e7027a1b94640827b13660ab424c86e3190623042a7836b06be001c01f812d143e13d4180871c8ed71dfc689475b8dca15e414786588e97066c38f872d8fc21d2a38ec1630e591bee1a680e90eea1bde3ff871c8de71dd41a6466786d600f462142ff8ae6426a164d0d506990a86373857321d1062e2b4906c827b1b9c13d89b3031604f404181df810a182209ec6e50dce320415684990db215642a3836b06d20d5c05d800b001e0034011802102b624942d08a7d1a5a33846cb86f7027a04c43228d4f0cce1fe437d876b03be089c6d6820d16e9077e37186e7190606f41718bfd05ea0b220c5c6e70dca0a840c5802920d21b9c49782a1031600a461484190a8e00241ab836b0016056c53e800d001e09ec4d9836906ca06dc0ef822716ea01c417f8cc30ae21bda17fc6e7031600341b48357001224bc1508029185210641b281b703be089c00782a683bf1b9c13d89b302c61b8c64181bd03de2d1c17f823503be02bc3ad88130e0d0a9e373855921be18220c5c2a10dce24bc13d89b30ab20da41b282a70ee62bec5d281b9030e062c86f86f2974b1b9c372906895f7000437388c10dca0044009849119321bdc2b585988ee71b9c13d89b3125e0a8415387698aaa15641d846f385421b9c30484538dce0da41ab8187044e16f430142a780021b9c372854706d60da41b283570032005400d815b037229f42b684530b3231b487080c118a601cc66142a18dce24bc000827b1366058c57d82390ed20a9c3b986f30e1202bc053840f00de314c87082a08ee708e437286e719020ab424c81630db215642aa871d0e921ff407480bd0ee60ecc2be819d0cce05e432286f68ee70004373854706d60d5c870801518a6324c0ad807314f91da613d800f00761b9c37285590aaa2f741d7473582c603ac057872b8e3a1ffc38446f78dce15542a3836506ae120c14c8c6d01860442229c6e70ab20dac1b48393001e314c05d892f00e6324a150c6e70ab20da41b580bb125e155420c83b1185109ee8979143017a1b9c46086e50dc60dac0038041007a00fc02187732206287c53e8453174a09ec08880d118da145c15080fd17fa0c86129863c85431b8c3738c83060213d40b086d906be0d5c091872b0e661bec37b87351032050c359831b0d020bac5fe427b8dc61b9c641830109ea058436c854f0a8e0c8413d81230e561ccc37d86f70e6a20640a186b30a221a0426d8c7684f70c8437286e719020a843718c83060213d436c854f0a8e03fc63b84db0d02023c359827b101e207c3b44ba58dc61b9c641830109ea0dac8818a7d017a1b9464086d90a9e151c6aa8ce501fe04dc63b84db0d02023c3598d9d101e0a3437d81110ed20a8413d44538dce0dac8818a7d0dc6320c46086e5190215542a785470c4618943138c5d174a114c66380e3088a0a3412984db17fa023c07e8d3e998f1b9c1b5910314fa15642a3843d08ea31dc20380ff18a6331c6a583ed1a8d1dce2a7836b06be1dca8a1c36b06ca155407a50d7a1ae048a89bc7bd0e411f6e02487daa2630c0409251298c4e44da58dc5990052166a492c6e7124a15fc58d49258dce249461450c38a7e1c743ff87b68deb1bd43855081903e1cd2396c0eb0e5a04923f7c8090fdd310e01f9102987f014c0034b7d9b9237b422e8dfc9637161457d49f787aa3782492c58115a11d9637186e5190a1b9c64185590aaa0ed4617857f19650a9e37386e50b42320457d8c290b0a32ca12fc6e70dca15642aa836906ca06d41d8856f0b31033e06787650c460a9c2be825f0dca310c3738c3f0db227dc89789a9093219a43fe86f30fba2df458d8925202308f420d861496fb30ec15349f784be44a43738c3f0dc631145be85c9166627dc4538006978f114431d40cf84be44a43738c3f0dc631145be85c9166627dc45386e518860aac56d80cf000d1d9612f91290dce30fc3718c4516fa172459989f706be0a9c2be88a70dca310c36c8365000e44bc13789a9173212641568764963715641b5836906ca008458d81b48ecb189c17d8764819f1b94621855506ca0ab415089a90222009406790aa96fb44a412f8d7c956f1b9c372856f0352166a535c6f90e1d0a9e3728c430dce30fc1538adb141b160468542a784be44a415389f706d2229c1b281bb036e204600680068de304c467042a784be44a43728c430dc631143738c3f06d20d9459985c91be615fc2c08c0d15b606ec01786e7187e249420d91290dc6311459985c9191a0bfc11b825f0db201a45e380af0082010c01f8707156e1bc440886b084bf097c153817287070e0c397d0150abd0a9e81a81ef03b21b9462186e7187e097c56d85812252229c3718c45054e1cbc6d68df30b521a8c6fc908d0dc6158434c87fb8abe0b0c808472f8dca1b9c12f8bdc854f1b9462186e7187e097c56d858117ba37d212fc6e518861b8c62286e7187e1b6412f8c0d092a105c2bf872f166605bc5cc862705f60a9c3b2c66904ba1fea397c2370b920bfc0f2861721021d6a12fc6e3188a1b9c61f872f005e24940b2823d083602bc38386f10eb6097c5cc816f1666172417f81e484bf1cbc01889a9005e24943728c430dc63114313825e8e5f44a43728c430dc631143738c3f0e5e))) (q (ReplayFast.packedGroup 6 0x15d4667856919c231f464b4aa98dce1b945598ab50afe2aa26aac5730ad234fe5a585630ab215548284cd78aea15a4663cb4b0ac60da41b2904f0371325e66b8ce70dce1b942aa85471986120c13c846317822efc2c0857f0e1d320e63e8298990341140c04c7d9696158c8278c9296f32de4638cc7119a531de0088b5298e315d42b985710ad236b45a585630922407c6d28db506d20d5c1b2835f1b0a1b9c37285550a8e347c241829904f2118c636cbbf16df2ac42c08bc095c31a1c342907895bf2b7c570857f158d2bfe372892515fd2d4e5a58563000d2bee3728afb16de19243238b5296df1b9457d81110c962dba632c011028e028a62fd07303052de65a38b79185131762bf8aec98af31943438c6696f32d1c5bc82090aea15c42d78c530586403a629cb4b0ac60d941ab8c2698871f2c2af4b79968e2de46144c3b8ac6116c22e84451ba930a65a58563203232b2613c25917fb407c14c4b798dce18241f48573168e15d42b48b4b0ac616bc5fe8c2916f230ec2488c4322221f0c3e487c510121ec43f887830f261d4c1e183bf038e12d41d98c271b9237b42228c4588b60e22613c6e70dca1b8c2e685cb15f331fc57c8585184d0ece5a585630ab215541d94c43980240e261dc5610dce1b8c2f585ed07a207648184b798b5e2de4617c68f0d1604b2614c5af095e2de65bc83c2980307640b98d7897fb158437386e320520efc1e885eb07aa38025eed10f0bd92f462d78bcc974f08348004ba58bd60f445e64b798b5e40a25a5c04116952dde2d28b6896eb12ec2d5902c96ab157c80a8384968f15842ac8547168d2d2e2b085590a8e010c01e8b47903a15cc203481d8dce0da41ab86090c0615d411347198db61c6440f881d0da92c060b082a901d52bee5aa8b7716d92b0e7fd81c294fb0a2412c832f01b510be21782510175288618a86c8941b10748754425884a13e42ae46158dc218524dac2310c25230e31c85010d8d1ff637182bb0c6a19ea3efc0e301be002c15c80f88f6f0c0435a472181a20acc390478d8b6218323b4c0110131039e24680c101cd0f2602183c88e43128407a412d825a00f437188c32032325a387d07103010ece003800907651c3610c81d68c530104003441399ca33843318ce687530aac0cf412d88261b8c37286e706d615641b483a9126202ec096870d0ada16621d4cc97027a106c11e816508260dfc37186e5190a02bc387877d0f1a18a4617857f092a0ea2314c413025b04b437186e5190a15542a783ab0c511c3637186e5190a04b42aa854f0c5311643148c5e8e1715dc81146299a261dac224857720463422209cc970dc61b94642813d0ab21554209857d0afe0ebc61744138dc61b94642870b14fa1c2c386872108261b8c3b487df0fc220043728c850db21d945808031036226d424c86290cd11da609e86d90c291d960cc8c3a8a6f13bc38e44138dc61b94642813d0a6e14cc20d841312623114017802d00c2017c58089b51696288415582fd0e391c86333870a8e1b04f4371823b047a2c0401789308e172e946854629825a1b8c3728c850aaa153c1b2835f04de11645d3862918bd1bc63f1850d8f7a1c32192c36b0ab20da481e412d8dc61b94642813d0db2188c192857d025a44bc4da82ad093219a43fe87ff0fba1434378901112611bc637386e506d615641b480bb004600842d0450d8dc61b946428623025a44bc4da82ad064a15f436c84990cd21ff43ff87dd0e12058c09e806f015624c4041808516f2315c118840d0c2902ae11e841b015504b6192812d0a1a15f4371813d0db21bc44da802d1262059411e841b015e1c343de87e30c291bc6192857d0c461b8c3728c85027a1b640b182ad093219a43fe87ff0e121bc48a089308de31b8c3728c8509320ab409681630c460c942be86d90cd2200c3de872101d202f428683ab0dce0dac2aa854706ae02c4017815b0b3629fc2b580c1090631c2286cba5064904b637886e30dca3214311836b06ca155407c89b5055a0c942be86d9093219a43fe87ff0f6e058c461813d0a9e0d7c38587650716315c206863b08a210f463e80070a1a00fc29f812d09d228823b2c3250e1615b4371855511861b942a785470c76159c2288007088a010c01f85b909b51c2e3b486f18dca0d9419286e706d216842cc856f206a06d2192c6f106be153c1b58325025a00fc37188c3000d1bc637186e5190a04f45618765001e199a192c7650dc61b946428325027a003c56186678ab215541d743258eca1b8c51081610c461b9464288c3027a1b641b28357141a0ab424c86f10afe16046178b01005e24c411e841b015e1c14386870b103e1ef43f0876310061c7c33280e90c8a02f4003866714fe030405f8c7117a23fc414c818518ae05e45bc8073064a083a378c6e30dca32145068499055a28840b0862311861b6433488030f7a1c8407480070dc6199c01f803d14fe1bc46a74a0d8dc61b94642813d136a2bec0188a0d16012bee37186e5190a04f4561cc2f0afe342a53ec2ab055a2c0401889b4943715ac2b34a098dce1b942ac8547080e15a41c785988e6713d489886b710321ef439947f98ff2286c504810313a11fe63fc8a6301fe2fda50fc36f213d1ce610486088df31be439c49b38dce1b8c2f6492fa106185a460c13d0dca30042c08ac28ff3) (q (ReplayFast.packedGroup 6 0x1dac62f47558dca1d5463b47759aaa15a41b48357076601bc1138afb19ae1dac5548bab0ee91dae6d6820d1b2d08ee06985550a8e11ec1b2835705320da41ab83b300de089c57d8b790ad21b9411d9035124208343b58dad184e36ca490c36906ca0d7c1ab8cf284770da41ab83b300de089c57d8561168e15a437386e50dc60d940db823b0bda248458c8bbf17862f0455885c90b0237ca490c3b31ac61dae10682791a3d08ee2b086e70dc60da41af9047040d034e06985610aaa151c23d8b4b0ed608ec3c48921156b07bc0ea49218396094c0bb4789876601bc1b5855504aa096417191030fbd08ee3b5860118ae034c2aa854708f60d941ab829916f215848248b4b04b21b9c371854f0a8e0b8c0e584d9212a08ec58c8bbf17862ef42e48c6f1c0108ee2a3854f09b21e2411d8c6f18cd1dae5a5856101a607bc0e9440d9b1a09e469140d38aaa151c23d8b4b0ac2153c1b4836506ae1dac10485690c0206dc06981d505ca0b8c26c9095081a09c414c8d5518760ecc55a87551b8a365c4908dd6956b151c2a784d917de2f5c60c440d86d60ecc03791030a8e0da41b28569036e155423d840d01be44bc071440d96f20ecc2068d971a5a375c13c8dc512430fb462f440d8dca1a345d68b6f0477151c2a784d90dca1e243248c6f18c5034e1b283570ed615a430082090aaa151c23d8b4b0ac615842a781cb224a096413882991aaa034c25784d50796018411d82ab06d20d940db87551b2e2ad46f4423b86d20d940db823b055735dc22e8d6c84771b9c37286e3181e308460d8c1f183a2b2c5e98921081a1604155823b063a0bd40b2908481a72d2c2b1909517da0484069800697db0da41b281b718ba30ec5f687551bf131761b48365036e0ecc62e8c3b9ada30ec22e8df098bb2fb46078dd307da37923c4cda104f234d23b5cb4b0ac2074c0eb908f05c61e24129856906ca0d5c14c836b076601bc88185470a9e136437385590c1235543b584068eab1b943aa906318b91dae1d98b4b0ac615841e680610dc61b9431e904f13261dac5b2ca6716ca01c449147899696423c2b081d705c615a42aa854708f62bec373860907d22d2c2b1866706d20d940db800718e22aa46e28df91a9e1e246f44c718eea264c0058c7117571b9449286490c9a2eaa3bac6e518f624943ba8ad098f719243268c1c876715d41d94c778eaa30742c08aca876715cc1d94c719b2e09e46964c6f98de44f46a64c6f897212d46a54af78dca04f463d858115ed31a637386e3027a31d43438bf097af356c6f884b71bc90ece1d98bd718af1584629c6e305ca1a62613c66317812f5e1d98bd70ae2309a625c4af08751f16348907f0f8931260e585ec985316942af4ba38dce1b943718c7515e22e8c63986271be92ff63718c4d189e1a146244bef8dc6308460c8685183d2fb63718bfd185e2fbc3428bec984f087c6148b4b0ac2075c17186e70c120fa41ff8c271ba637046a38dbd097216ac8104c27989631dc6134c3b8dca30ec22e8de91a9a249425d864715e230942c18af2984f1e9c6134c4b9c0a37c46ad8de5096e4182614c563185211145a585610dce153c2a3821f0c12075c1ff8c2d85c6136a614cb4b0ac615542a3901f0905309e1c4878310121f0c2af85ab1851308e2d5855e980316ac25d83c297af15c45eb4bfd8dc6315c5f44bd797ae333c1d9836b06ca0d5c2b48ce117fa0b8c8818c8306d6155464b87df04a92ff61b28357190609625ebc5550a8e31f4241480ba016202a578c6e70dca308c639858515e12a5e37386e5152d2d8e2c08bd88f8f00443e34aeb8f4e2bac6e647a78f4e2d8a5e4c20922351d4e1d2838687670ecc3a985750ac21b8c34c836906ae0d941af8d8505ce023a3a9c5710aea1d4a5dacbb50c92312a5d6c6e70dca31a43248bbe9757418c5764b798f4e2bae6e084611a451e9e22e84631a4d1d563738aea8ea70ecc5bc85610dc61a5c257869905861b9c2b982e7011e367c6c68753099a0ffc6ca860908ba082421d87a70fae1d540e481c10b5207647fa47538ac21b8c34c82e7011e1a5c25782c31b2616bc2af85af0dce1f243e287b10fe21e4c3a983c303921ce61f4873896f3158437183b30d2e333c04784d3168d2dc649286e70dca2be434386e917f216145eb4af98dce1b943718af896c737bc22f8d3095ff1bb41c44aeb95d6418c60d49258dca04f44928aff0b0630b2577c5810b062d920e1cdc507121e0c40487511802070a54bcb71152e16145b14ab38ac6133c22247c7828e038a346c6e5027a31bc2c08aee87670ecc63846898d121a3409643b38aea15cc2b8856916f22d2c2b185610dce2acc1ff8609079e08242578c27099e314c08b83b31b42367c6c68d950b5a1174377c7c708750ece2aa854708f60ecc2b18b4b092215841e784af1ffa1bbc6e68bab04e209e47f88d228ddf15842b18b4b079e12bc5d582711fe21b9c3728bad04f2349c22e86ef02fe418c60d858118392eb66988def08be1bbc21d817f0f46418c40490f097572d2c2b1836506ae2ff4554c6e70dca2aa45e48bab0b022eb27fec5550a8e11ec6fb8dc51bd21174377818304e209e46968ff18022038a613c563169615d42b8836506be0d5c1758c269bab37e46a785ad058e3ff255ac6ef03052ace2ba857106ca0d5c64185730ae2) (ReplayFast.packedGroup 6 0x28a423246679b6e08346d0446589b21b945b884650afe160c40e446596e2249437286e30dd22d9209fc5750ad204fc6cb85711b3e15cc333868d1696158c8278ca2827f034c2b09119027e15c42328e0504121cf40e5825904e2060c3a2876f0f962832374c6e90b021a1c567473d81a6158488c8e050dce1b8c2f6906f16ee37f2325ca4d00e6245a232c0d30ac2446409f856904122d2c2328df90c96075412c827103061d143b787cb0fbd192e0698561223237e41048b4b0ac61b9c37181cb0bda192c3e188090e7a060c13c8d2d209e32ca232c0d306ae04fc2b985710ad218041048b4b0ac615841b2846505c6243412c82710532060c69f87450f061dbc3e587ad14721d523d6c92501a6158488c83b30c8e1eb46e98c231b791eb637286e307da0e046f28bd90d0e30aa232c5730ae22d2c2b186670d1a11943d68a3904b11eb61d9806f027e180406985612232199c3c185710ae61a341b5910304122d2c2b186e70dc6072c2f6904f0f5a09c40c187450ede1f2c3f649238cc6193a3f6ccb5185232fa3d6c6e50ab20ecc037836b06d202ec49285730ad22aa432489930f11122e6b990351bbd11961d9806f027e180406985612232199c49287830a3215c42b9868d017a0dac881820908622d2c2b186e50a9e151c3aa84450882193432384db088e2aa40c183b707961d143b787ed1246075403087890702102c24583f108ca1e6c3f087ac92470ecc0378b4b0ac6158437386e50dc60dac2ac83690396094c2f6863d209e02ec3c483811ba6372c6e486a30c551e26533807312451e0e37387890f0616142c08c108f071b9c3728c510b06304a346c9250aaa151c1b2835709060a64192c3250ea9199e2b985690ccd04fe2b9813f0d1a15c46cf468d8ad204fc069856122321b9c2b886091bee373470283e90d1a116c1c4878310121f0c506c5610abe35fc2d290491bf91a366e683e901a6158488c8e05076601bc2b18547088a283488683a51bfa0e142d2872e827f15cc2b4868d027e15642aa8d97075e1362486c4cf079d1a362b480d30ac244641d9813f0c8a2d2c0e9806f0ac61b9c371854706ca0d5c304868d04e20a640c18d550e8a13643b78df9121a1f2c22d864b088a28342f5468d8dce18241b583b300de2d2c2b081d705c6440c32281d30aaa151c57d868d0906355426c413f8ad204fa514d04f017504fe2b9813e8f8b034c2b086e3099a1a5a09fc6e70c8a18241f48b4b0ac2075c06983b300de158c37286e306d6151c1b2835718ae0b8c881813f1b1a365c6d087c504e20a641298d550c7a36743318a2908b61114506910d1b361a8c1d28c2a94530e2432787870fe71f5c3f947c59b2e36341f487c508b6118c68d8d5501c631c455447c598ae36846c683890f0620243e187c51852366a3e2c5612092358a09fc36b076601bc5a5856103ae0b8c88180d318ae1b9c30482c303a6158c37286e30a8e04fc6fc868d04a618f46fa890d08b611142578a0d221a37cc32585a50d461f12486cc571bf237141f483890f0620243e187df83ee192a346cdc518ae37e41f4836b0aaa09540fb864b0f8620243c1838908b6118c3ef8d2c8c9730a46f9413f86d60ecc0378b4b0ac2075c171910301a6158c37286e30aaa153c346845b088204fc129863d08b104fe09f8925064b1934554413f8ac60ecc0378b4b0dca001c192890d0c8e192c09f490d903a05ec5268071122d2076514807112191a362a386451696158c2aa868d0906355440e8a3981b2001a40ec925076601bc372836b0ab20da4554817b0c9228a4038890d0176002c5a9468d8c8a1b941b283570eaa1a346aa82990eea05ec3248aec81a715cc2ba80d28f4f2ed462744d98dca13623c4c6e70dca2b7a3bac6e70dca31b2374c6e516c61ba2344c19916d10aae6e28df708ba37a2069c57101a508ee1af8357011e0baa069c5550a8e11ec0698dcd04760ecc6cf8db5041a0da41ab806f044e15843728569103a37dc1f482ab0f4e355466384d9952e2bbc54c857f151d0aae37386e516d62db41c4858120d508ee0698c571c0a367c6e685550a8e11ec37286e30ad237dc11d87a71aaa331c492877504121e2413881830e8a1dbc3e582ab16e2157c34486830dd216045ff42ab9bee315c7028def0dca1b8c2a7854705c6072c12984d91aae41bc31e84b905562e8a3bac5691bee315c7028def076601bc5a585630ac21b9c372836b0ab2153c2a381d303ae1824171840709b2440c6ab83cd0972018457882ab0b02160c5b242ab95e615fc566423b81a615a46fb8dcd0aaa151c23d823b0556355466387548557315c70283b31696158c2b0854f0a8e0d941ab8299055618043ba83ed1bc20f3c26c892785c609623bac6e30a9e151c6278c4d17fa1a1c26c82e317bd0aae69883b300de151c1b5835702b62d2c2b081d714720b8c0988d568477315c7028def0aaa151c23d83b300de2d2c2b185610dce0dac2ac854f0412074c0eb860905c6101c26c91031aae0f3425c806114e201c449340d381a60ecc03785550a8e11ec2b086e30ad220741f4823b1aaa1dd41388cc715622dbc5bc820d03061cf4404875105562eac34c8173076608345a5856303b2071482785ad197d2eae1618253038207640b84b799b1a11746ca4b6f9b5611746d24ab18eaa24861d98dc51b2e)))) (q (q (ReplayFast.packedGroup 6 0x724161900920ae16e44094d8789a21112579c2092012415c3e683d517fa0f041f484af0b72182457986969b030dcc88e4d5b86e6444a6abc30b047e0db26aac1a502e5353e2b983989a9b1a7c34c84fb18b918e631c869c9a8f11243184d3f8cc618b2691c6891a45349e21390ec9a47443c0b94d1b8aa2156c0b4816d07ce019a66bc4491d79331e13282e0997f129c07a4c97836205d23a0c7f30e8131de2b78c7699070fb41df4c2388c2308a63ec45d070d31ee210839898ef069c0c94c71a1921b52636c4b72012157c82b87a916c9319e1358174984330843ca4b47968e0f0a632c5751875318e10481c898bf1a7c34b83090d95317618786ca98af0ad433d4c5588b60e1a60dc20d1835314e2dc857320653146257845b088906ce0d9867a989f15a461d4c4d8982131c2ae4c3b8b7240ca615c7d30f8102ce059806496a72d4c21d4aff87da2bfa614c3c3214610e2613c6a10d35309608d816921c52d8e25b8b62984709e40654c218eb2071260fc20d183b09e40c14c1b84f2446a60cc20d0305304e55f855f202630463d4843706f20e1a607c72f070d2ff61ea8bcc97df16742cc82bf093e19ea5f6c20d038929361878a4c97bf05b40324bd986de42325ebc1a502e12f4e331862e95db2bb42af4bc187da409c1df4bbf870e2ef682d8436976b051c3b442e185a6095a16cc2d905c12eb61f48bcc975710a405d42e185c20db25d1c7590586071a5bcc575042a06840c94b7787da1a325b8c45d08c23bda5b7c57503261834302842116dd204e1ea881307812dbe12790ec96db0dbc2b34b6b8036448a5b2c9b50786116c1f4839c96c70f0c85189b496a7428c5244b4b8446064a5a3c3e907311aee35d869c8fdf0a34896464f8cc62afc3f7864e9603112421b4afb8f76209a579c6a10c1e173a578c26915dd287e2dc8a1e95df0b9c12b4aed8f5210da56fc3ed070e40941df4acfa1460f02566c019156f0dbc88e49b5896e10ea4abc3ed0711204e257869e853b0c8c14e480982c24412399c1610e65201e36e91348fe305848454537892614da3f4d0f312ad1f9e2498b008fc31b844da47d7975a04f2073c16301cd1ede36e87b68fab1b7c894445381a6114a3dec6e522151ec615b90b28f3b091c868477d8dca3602334c6df0cd1048e0b08122824b058409246d38db61b4a36ac6db0da91b4636d86d0814f059405340a982ca02a2332c6df0cc91ac636e86b0815f059405746178dc2185a075c16301d503960b180e481d3058c07446b38dba1aca35bc6dd0d6d1abe36e86ae8d6b1b7435a46138dc2184a3b6c77d0ed91dbe3de879c8e2f1dbc38b47158f621c523cdc7e10f351e663f087988ebf1f843af47af90261eba3cbc8130f2d1f3e3eb87e88f9b1fc43ea47c990121f3a3dfc8070fcd1ee640387cc8abf1f242af453f8f7e14fa3dac7b90a7d1ece3da853e8ef31ecc29f434d8ef20d323bbc77706992ace37380d30c0505060af81408287057c0a1414582be0512056c1650159230e37188c295631b948604a218dc628821e4c371079102ae0b280aa95331b8489d42a781a60a9a54bc4a3220d04560b3811494cf0adc8844a4d8dc6361a05dc16d01750f2e1b883ca82b7059c0ad415782ce055a220c373088110fe1b9843e949316bc1e04a398dc23fca1cdc36f07350e5e1b7839687330dbc1cc444386e6110a222c37308890f3e1b883ce81f305ac07c40f582d603d21e6c37107991b2e37186ca8cff1b9433f467d8dca19f233dc6e50cf519e637286788cef1b9433b415582ce05520acc16702b11b2637186c88d8f1b8c36346c58dc61b123b5c0410ed510be0b6842e8e4305ac39042a185420eca514c04f212928361d98da48fff15d47fb47498ffe1d22490c6a10d391dee1a6853f21b61dea48bc3d5077d24561cf83848ee31dc41a6490d869a1df43bd481f8ae6100c00a839c903b00f40588068901b16e434f47ed828e44aa3efc5ab0b5a16947e247cb808a31923e1c45d0f851f161ea903e84bf2f3c06986e70dca166c55b825e8ec7207c3b147658eca05fa386c0470e191f0e25a905e8f5b117c80b466781a61b942aa85470ccd1e9e2e08c528387070c37287a68f2720343c9476b8b6e07dc0ea4745a04a0f0a39ec00b22391c0e1d2837c8dd31ec4381468d88c60e22333d0070cb119360698566864b0c944924465897210ea1d9c0d30dce16f43018605043e151c2ac840706d70dc42b3423b949201cc48a413f801e001a069c0d3027e158c2aa854f0a8e0da41b285690aea15c42b98cc7036e120c81a84590881070e37281c318aa04420e1c6470c9a2ee209fc5750ae6034c1b5813f06d20d5c1d9806f044e1b9c2b48609168e365c6d6876b07d21f146fc85ad04762acc22d8921215a070a11dcdad0476350c6ea436b8ae60dac232857d06d20d5c09f83b300de089c06985550a8e15c45a38db51b3e2acc10684831a7e13621b5c13f076601bc2b88b470f8a0daa232c13f076601bc5a385730f8a034c322857d06d20d5c09f83b300de089c5a585630aaa151c1b58ab3090634fc26c86671472034c2be85470c8a155455984831a7e24942678aa90c9211945a58563209e264a232c6e50dc630ac3428c2486d715f41b48357027e0ecc03782271696158c1b5855906ca0d7c88182eb04b20a6469f84d90cce) (q (ReplayFast.packedGroup 6 0x4f434286810dce15542a7854707a6043c26a8c69021627dc53986cf0c8e050c63080bd08fd043e0688321046e04f434286e70aaa151c1b2835706e6122c087810b022629cc1948143017a27dc3248647178a318414c90af0905122e19080d1046e04f434286870d021b9c63489f70c8e2fac48c837517c90f4e4018827027a191433283390dad034619085a5046e04f434086e70dca1b8c36c854f0a8e31fc24a83d309aa31d4617850f18de1f045fd80fb0fa6173c2e8841109ca034432284b3143a042c2458a7a8967058417e90d689171b640af8329219d034637386e30a9e1a042a384d518ea139463780fb027a143c3728c7f0db215544fb86cf0c92191c5e58c6b08fe02f406880d7136229ec0b181430df214fa1e9c6e30dce08dc45f80d307a6159a209c3d51bbd0f4e2de86e30dce08dc45f80d30ace15f4190839f15f20f4c340835f06ae12cc5fd82eb09161b8c37286e718fe0e7c069854706d20d941ab857f037206ec00d903507360e6423a84030bfe056c81384130c262dca2bfc0fb0dce1b8c09e839f01a6151c1ab800f07360e6423a84030bfe056c8138b7314f624b4193851b083201c4117873689671b8c3738237117e034c2b386810afa0c841cf8af90dca31fc1e985a50a9e151c1ab8c2f0f8231d43e984db0b9e17441e881d9096615fc007839b0732246423a84030bfe18ec0ad90270f22104c309ca7b00e224b22bfc1d907a20e7c2be80d306d20d940dc801b0732329c2ff81bf0f2112ce1cf8af90afa122e4c985590a8e40746c08417854e101c22943d38dc61b9c45f85a50d02034c37286570ace0f4c5fd8c2f0f8231d43e989190b9e0dd462d43d38dca034c32c870b07660da41b2835f06ae0bac3ad8253036e06e40bb8d81203a1e741534321846e193437386e31bba0f4c20b8c75096a30bc6f68bfb18421b8c37286e718fe04f432686630c9237ec1908bca882f1b8c37286e7046e0f4c63f813d0d02193420b8dfd0cc6191c6fd8c6b123218ea20bc54f0a8e13543268b4887a719346ee85ab046e04f43438685074e36c41e985850ffd0f4e34086e70dca153c2a38c73185a2fe21d3c6870b561b9c8008c4307d21d645ff423789160e7c2c183d3136619342bf8db1191a16ac20b80d30db2157c8178a4f09e22bd411b86130fc60e946e483a7196a1eec00784b3168d293e2d5855f205e310c3ac8c2a8aff15fc2e486a30b8e293c32686e50ab2153c1b4835f206a081c1f38b30949f2bd46d949b39366171c2d585bd175a2aca4d9c5ab0fff193415087ff04122da46cd43d3891615fc32686e50dc615642a789b3149e0f4c57ec5cb15f930ae2d586e7077e29241f48c2f17ff318c30443d38afe122c3268bff07a630866fe8b498e160e946e443d38afe122c4d98a4f046e1b943718c85082e19342ac854f0d9a184c3f183d315fb0f9c62043d38c9a323436c83a707a61eea527c6e50dc615f45a48afd149d2ffe340864d0dca1b8c2a785471bda135425a8c78949f19345278af51b612bf62d583d515ef30ac2ea4af58b56310c804875920ae405c39c4a4f86d20d940f78af48e731b9c0e287390785190e1f486088c5705bc103448b8afe0e7c2be864d01a61b9437185590a9e37742d28dd707ce0dbc656800f0736190c620837520821f3c315848a8c8719346ee86810dca1b8c2e486a30b8e2cc46ef80cf0d0a30dc48c8a4f0c852b0681984d68e6f051405686f50e6d26ce1cf86e50dc62be42c1857f15f924662a78547087a1352326cff10dc6153c2a3864d086224642d98ba48c17182c1be491992322bdc7e282090dce1b8c2d88bff07d226cc2f581d907a207dc6db87a78b5e2b02326caf70c9a24647e282090dce1b8c3d38db70b5e402480681c503b217cc1e88bcd07d22ffe06986e71be91e9e57b864d1be20dcc06985b70acd193648c864d17fe1e9c6d54bff9f8a08242d78ffc8c9b16cc1b9864c92333fc457b89191bc92f76138825b04a924667f885b3123235ca5d2c6990d2e0b9c26b4af7974a16b47e282090dce1b8c2d88bdc958330841df48c1958223046178af6974b2e942db8fc50dce1b8c624876b17492bd63ff81b695831b9c37286e315ea30bc3428bfb17fe16045604af58dc631a4828858115ea1a1c55d50518dca1b8c63c868717e52e9606986e70b62180c1f48ff11b5216ac37386e31749246637386e3123141262d88566a02340443095047977a0e22155c0d30dca116c32b82aaa07f0e945aa407f826201fa81ec44915d910d62248434a07316dc0fb804103a5409e1b7855906d202ec01f813ea04b44cc3d95023896a10ea80cc4b50ddd405e61781c69a27012c17481d69a13344c2248d088fc30b8c0eb47d9803606d2354c2310fc21f643f187e5218e24343dd86a90da9405683b83bea0232ecc412500b895e0b0c34d5007834a3fca800c68520413ff637386e30b662f726ebcdd7074a36f27fbcdd3074a37e27fac5b500860f841e54ff3801a064a3cdc79b10493fc62da86e70dc6411a248c01309213f1606986e70b621812702c009006d37d62d886029bdf0ad433e4dd589ee136a6e6c049000d370600d81969b4b116c2204d9d89a2110a6cac39f0b3934b622e83889a5734b4695836c9b2744cc8734d23841a348a6c6c45b088e1102579c5690acd204e5799009201a) (ReplayFast.packedGroup 6 0x4f60c382a68053020c0de80d30dce1b941b4836506ae089c09e845b031a00a42cd8d790286006489082991afe0c941c786088053034c37386e506d20d940da8029036d04f60c6808301a61b9c372813d028605f458d8d78805300a42cc413d837a0da41ab82270dce0064007813d02fa18241c990cb0ea906360de808306d20d5c11386e706ca05cc4d981bd010602461b48357044e0a9a041c0911a0616bc001800101a61b9c37285550a8e004c00a80110012050c0be8173033212440418599073e0634241865904e21aa20c6d1211976303c1b2835722420a643eb864d0dc6372420685c9178505f606986e70dca0da41b2892c8107020c00480150dce034c3728003000205cc24885990022116c8908aeb0c12021436c40838022005422d912115d6002437380d30dca000c00081730922166404186d88123340c2d780030002034c37386e5136205cc0cc818d0026005400880090922166435382090122020c0e287511ff205f422d912115d61b662208a9700d105f62aa83652156034c372854702fa19642418a2f16822cf44bb8b19017e1924698417d84e205f465146a7831a002400a85550dce034c3728003000226c40b984910b320e7c1b280112156050c00981991a0627dc30286090b720fa404980850d4e196432b827108b61aa6651870f19511a9e2d785550a8e0d941ab848305321a9c5758445095e0f0c12c8ba30f291a9e37386e50dc61b64517891116822cfc59e8b3b12ee2c640af83290a36106c11e8499055a421405f86a90d4e34d24fbcd0316221b8c58785af0c9a034c37386050c1216e41f487a715c22c34700418d936205cc0de86e706d20d940c6801b222e26ce00781b9141218224d8c9b1031a003c64f49b181a61b9c372836906ca004c00a8009028624b60da859b1af1063668185af037a034c37386e506d20d941af835702860a9c1048227030e44540c681c50b3634ac32c875119c237146fb901316ed24662e08d12917f034c37385bd1792181245ecbf501fa2862405c6a310161a423ffc5a920111f6688e82ea8f3b11d4222479189760b1c83d47839aa636046f64767808201a22e3c4b7087104f61b48365001e1f62096c13d0b8e04b2392c13102121c940654737a00a032a367c6e90abd1b363428a628d4b013c0ea46678086001a316c04f03ad18ae1f68b54846f0fb480a41438286199c31680d10afa193437285590aaa153c1f383af0c56116c11b83d5019e302432391211c0508de2ac854f0c9a0f9c2aa857d075e0ecc11b462b81a2199c2ac854f0c9a0f9c2aa857d075e18b40a183b30d4a1b3411bc3d50c9a1b9c37286e306d20d7c6038c0b181218ac3138581164608dc5c346cd86e615542ac857d075e169c37386e51b960f546038c0915be16046728ac5007a124400346a58aaa15642be83af0a9e113c1ea8d091809199e316814301a219346fd83b31b6216bc06986e50d4a116c33386571bfa198c2208abf2082111c3e487cf0b1618bc0cc825b02ea35f2333c64d0cce2df2352c3b30c9a36c42d78c0f1b9118b63268d0f02860ecc068857d0c9a1b9c37286e30ab215542a7836906be18b41f383af07aa301c6048b230b02081c562816f0c7918b62be85590aaa0ebc0a180d10c9a15642a783e707aa18ae37386e3180e1724605441388ba2bb21c1c5cb18d108de3158ac4828703441d98da90c9a37742d4814307d208dc6f08abf20821f243e78ab30b7237941c18ddf0d46198c316858b04b606640ba8d72870703446de82371bc219346ee83b31b5216a455f90130f92050c1f486e70c12104c55985b91bca157c3c09009201a1b94371863b088e0e0c09685c706f90e0e1048de11b7a0e0c1d98da90c9a37742d486e50dc615642a781c9038a1a1c57e4413827a161c1c1c647070d08de6de80d1046e034c3728c550cad08de1d98da90c9a37742d4872e828703440a141cd8c8e0e0a0a1c3b31b5219346ee85a916aa36f2068c0d101a630ec06885b90dc6153c2a38ba481a308dc1cf80d10966050c3268e011bca169c2098bad01a61b9c0e641438c9a050c700461380360e6a2e8c0d30dca19622bfc1ef02e512ce0698bd8892b15f40878782891716bc3718c430abe1d6481781c920160f0a209c36f01a6426a1e9c3290da90c861b4836506be0d5c3b342a18c8a1b4a11bc57d01a23fda0e6c399222e1822087c0d306d20d9408741cb9886157c3ac902f0e71050e1ea8de4821f0e640078ffe81a31b943718681046e04f419085a501a21a14351810f0286072c816863b1bbd072e37385590a9e19341f38c35027a034c37289190cae30c4323902d1bc1050e32686e70dca15642a783e71879043e19080d10d4608dc09e86870dce1b942e6810f17f22d1437286e7117a1934069836906be159c0e68207206a104a087c0d10642173411b813d0d0a1a04373854f0a8e0d7c1ab810f01f6136c6348b4305d6072c150410f864215f411b80d1027a043c36689f70d461b9437185550a9e0f546eb8ddf0e162f1a087c32101a20f4c245849508221a9436c87b3021e42240a1448b87aa322a1e9c3d51a95050e340839f046e0c8409e80d10d0a1a9435381430d4615f406986e50dc60f546eb8ddf195a18ec00789190735050e37381231429043e19080d10d4a125436c84110ef242043dd86a3046e))) (q (q (ReplayFast.packedGroup 6 0x191c2af8bb118661e0414c837d08ea32e42248cb0812b340c047903507aa15642a7864d010600a41f386e701a61b942cc83ab0d02340c3718547197632e438586a309aa32c425a8c38811f00a4041864d0dce034c3728599075632d2014c08306de1934069808f0052426c6d840298052023c68580d11a0616ac37286e3012a36cc31d8447025b0f543054029811e020c014870b1a16034468185ab0d4602546da8663157e41043e487cf0b1634fc0cc825b02ea359a014c08f0c9a00a404a8db08053023c68185ab012a36ac25a80830052340c06983d52012415c820904b025a0ef204ac0290082020c1b78006811f342c681808f096a06f42578c2f097603442d586810052402455f900d20ae1f240e38095118206642c4813d0b9630aa09ec64d0f050256041836f00520d7c1ab87d8811f1a04014854f0a8e023c26d8d8109a9023e68185ab205a340c2d5864d012a023c6f68d03010600a406990090abe415c3d483c3025b0fa4829839c811f16ac04781cb05860e0a04ac0290d0206f4681813d18d2360409680950b962bd204acd030c9a050c04a412d8c9a04b45fb8143858e354a09ec35f06ae360417540958b5640241d3907f0d21023e804907f201a071c2e686908107050c0418d03076636b42d790030286020c68183b31b5a16bc8148d0302860ecc0418dad011e37e404a8c2a82230b1c0e440838106044409e4083810605e41d986e70ab2151c1b48357080e089c304413d828635e41d9835f06d21934103808302f2034c37386e50ab2153c1b2859b036a0f9c40e408f8106050c68180d30dce04f4047817d0b72181410483e9030e062c6b641878766122c6d6413d8ab2151c203817c811f050c1d981111b5a020c0478111008a050c0148d030dc602540038d5b0aca37a41558697095e2d4a088c0d30dce1b942ac85550b3616640d883b081071b9c06986e5022216642cd85590a8e020c203855504be358c01e81b121ed044604181431b2e050c2ac8547080e00a40698223032e340c1d98dad0b5e37141f4836906ca0d7c1ab8095077e1e3c809875b051a37dc3468d2a812b19346f983d51a05020e0a180831b2e0254088813c82fb16e4559413d8c9a050c6f983b31b5a340c2ac85550a9e0f9c1d783d50f4e300c1048993206e0a9a088c1431b8a340c37383ed0c12088c670410f84121e9a04ac14303b235e46aa8cb28107020c37286e701a6166c6b181b11945020e37380d30dca16641cf859b0766340c5e78609156616e41048223030a168c32c8083141a18ac6694083864235fc0148d031ada020c3e187911aee360469d40839ada0fb4666402981a61b9c372836906ca0d7c1ab8029010602541d981431b0a36b4009817c812b020c014836906ca0d7c1ab801b1b0a02548908393030d0256041801b002a333c2ac8369001e02ec2a383570032056c06986e70dca0d9414c8d9f012a0e4c1c88599021e365c0688495124a2aa43248788812b020c00d836506ae006414c802906be0da46c280d30dce1b94088859b012a0e3c0c3411180360d9400a800f0dce0da40dc8a090279020e06986e70dca020c2cd8599022200541c7813d88a61822088c6e701a61b940418599073e166c0cc80290766283408880111a3e04f46da91210ba2116c138870e827b118c13c870e82231b9437380d30106166c2ac8547082d020e01480830766050c6d6408382f200a42ac854706d20d941ab8019001e00540ad80bb0372020c1c78391027a324c1b2835702f2448414c8111031a1dd2088c36506ae05e414c8111031b326413c8cba82231b9c3728111176e2ab42c08bb882230444372864b0c8e36d40c3c5bd156504f61b2835702f2448414c854702b61b941b4835f19c234ac6fb81c304f2044411d86470c95020e0bc808322420e4c1b480150006034c37383570ace18242de822681070da41b28179001e06e42ac80150176006401480031a06034c1ab829901060e4c09e80d1092a24945548567030e16f46da41878a8e0d5c0ad86e504f219243c48cc2827b19341b4836506be0d5c6d68df31a5637dc2d38279117d020e1b4836502f2003c0dc80191a061934069839507d2020c6f980918b4e2ff2041c36506ae05e414c8325197500a6373836906ca0d5c0de80830122006488b800f002a00a43048a090726432c0dc9121053202541068ce1064a339a04acd97064a367a014c091001e020c6518091001e06f488b808306d215642aa8365005206e465983b509b100a6681802903b216bc0e287511ff21d92048c0830052340c0a18091002204f41048095156616e40ec85af038a1d447fc80d30dca0da41b2835f06ae061c6cb8d2b030609c413c86591bed061e0ec85af038a1d447fc80d30dce1b942cd819902fe061a09ec0910022050c01481d91a06034c373813d0c0a18242dc8093010a06343c2840d15ea374a206c0d30dce1b9420689150b31103606986e506d20d941af83571a561a341c490431bed06361af802903b2340c2d780010a9e403482b81c70e720efc16184af07a244ac87f8066830f2bd46d0413d8dce190a048c083037a0242041c1bd06be0da43268029040e0764681801b00262f3c0a18dc519c237cc1f682a704120f543d34029810600a400d8187027a05ca0c3c0290036050c04180d30dce1b946bc817d8b36) (ReplayFast.packedGroup 6 0x2edc2cb8032976f05b40b58034976300240058ceb026234ca5d6c03b19792e962dc869c92b305b40b388f5047a29723f2c16702d2297c07f8a0481a7059c0b480d28daf059c0b4816b127603fc4a94683942e03f453a438b81fa13d453b41b582ce05a40b5895901fa2512054c55106ba1a04364816d02ce05740b4855b06ce05ac3fc86db16fa2ddc52d891b17ea28044cd851b09ea0e2c11e8239045e2fc455d81b521da164c2ca85fd17e62f545f08499083201cc3da86f501510e2e0b48a010aa20d7434086c917ea13d4180816714b6146c194816b133605b448d86db02ba156c1b38ba5069a243441488050dae19143f28bf121da15f41c58bf30b222f5420c84970ef50e2e0b48a010aa20d7434086c917ea13d4341816714b6146c0b5899b02da246c36d815d0c8e12645f487bb0cd2106420786a317aa07345f0838b1b8d1f960ae890d0fca05ac4cd816d1236155c1b1841b0e561dec2be84990cfa2fca5d2c16714b6146c194816b133605b448d86db0aae0d8c0ae82a9053e0ab41528abb17522fcc5c28ba317e2106c5d2867d168619143298be30dae2fa42448afa974b15f42cb861517aa1f8c24b87ba9747156c1b3859321d92df60b381690d1e1a1c0e14b7782ce05a434280d381a629825b9c2af05312d6e27e90fe96b31124755442589fa10925aac2d104ad2d4e0b0816502be238c01689be9697147423e4b49874a303a5a3c2b9094e03e25a2c03901751ce62e1873896870aec31b867e961f16f45874b41a2460aac6a7439b8736107c1ce4b3f8b661a7a59ec465097242f259dc3cd083a0f3a598c5b30d721a7258dc257055e096258cc5bf18bd196e19581770cb605d2587c21f03ad136620e8365088a13642214b0d8b760f3a57ec2df0516096257cc16d02d2019a57bc00f22452bd6008809a95d7117422f8d2e95c305b40b38cdc95bf05b40b5803287fb05b40b3801507fa026a55ac00320752ace3518af6955b1bdc37941458a360ca40a24aa986021aca54bc5570a9215e42bd848285a70b4c34c4a7b856e0abc0ca40d1840605da050c4f70a3a034204fc09f00020282534c2d103d5298e1d5800f07311cae11e841b0c291216156849901d21cac0564481890a150c2404a4f86e60dbc1b88523080e154c23d4a3186de152c2a683ae945f0dbc1b8841f080d28ae1b785450a860eba50ec2b1048206140dc4665855a1992506c6ed1821038e00580e29413283412c90a5065e05642388a08941b0ccc06b8159141314842224a07897210e24fbc4a309360e6a100c20103f607aa0fcc1f903fe07aa310c62118f643b22aec57b003615741ce849d076926e60098575169526ce2dd83ff07950a4e00b8293032d26c622f843693270f841018068925b065419882af005124960208ab4922b15741ce849d08fd244627d86c89183118c2a747b183de1ec245fc5c306620cac316481d8c061834409c24521d90aae28e82aa8c631a8c31847eb896a30a23ecd0250d651f2625a84388f6307540e9817302ee1ec418187c88faf16f40e947c9865a09040f547b182ee0adc0b94791835e05ca3c4c1af02e915fe0f7857f056e05da3c1c4450886126c241477d8a4a05622aec01b0ab91dd60d2875a8ecb004c2ba8223032d1d6e0b9830b02e91d560d381728e73013c1e5470d860605da385c6590cbe127c33f46e7860e0192353c57b1b8116262c4858a8433011c10c80130b7a15d4353870c8dcb16f40ea46e38aea06a47f946d98b7a15d430642ab893a0aaa354d0a308751a962bd801b0d490b5e16b81d48d4b064c35281d682270c1c08990fe8d4f064c352c1d30656196e158864881af0ccc06b852502b519362de821b0aea1944326832f022a056c0e98017032e064c14186488c9b16f410d85750ca215640eb83330c991946293860c8c9b012c0ac464b8b861a92324c247060a07aa321c1a70ade167a305c16d02d600340d280328ba305b40b382190131172622f905e8b1b17b42f7830f0a0a1b1a2c4c6ed0fa115762bd83988ab3086c2ba81d70002065a2aac52502a9153e06583890a8f1c5c3c544d9893612ce291823a892b0a4432d4491899a0f3208bc32f0a42045c0ab448b807a02c440e845380ce109618890fe882f315c32890b0881b127c33e43bd8b722bca1d9c2bf0ef90ec606680f4874f028404e852501ae0ccc0228156872716a40e24391895a0b0407c438f895a03d21c1d0ed0d921634846436d895a19fa1b4c6190ad2180a1b2c4f909fe110a1afc06b00ce092405d43578c3217ba014c0291aad0c960148c24864300a462642d980520b62155c02908490a9e01487b084bf00a487a423b805215720f5c02906d9072e0f581d28393023c09141c7895e28a20e1c8bd14ed034e07f8a06805300a41b880d3212106d65ac8b5b0d0a2d5a0c6c7a90fd5020e1f483848053020c014410f87d2043a0c5c51b065243e20c3ca0b14d203f45ed4029805234620bec4d10235050e2d38812827b26e451881011455020e259808281a310f426b40cf80e601c43d34095816200d2047c6f50e6100a6014808f0dca1b9c069859901060eac706408f811e020c01486e701a61b942cc83ab179e40d404a80cf0d4632e2067c5590a9e1934041802907ce340c1ea80cf0c8a1b9c06986e50b320e7c1d585ab0dc60d941ab8c410c92)) (q (ReplayFast.packedGroup 6 0x106c1c187f9101a0c7436486d5139e208441290c709ce0bd48998bb30ef21acc30a84990c4615f433f89cc8753165c3da438382d20ce40b3848c86770ce40b38169091a0ce417d810302020e0c19d816702d221642ad836721da1f644e782f509ce1b740b6816b015205743dd88190e9a1acc1d483b3139a2e8c01d869b19790ece311816702d2155c2a8862508b227121d4c16702d2156c1b390ed0afa05b447186ad142e27344db823907510e0e0b3816b02d224cc24b8499137e1ab44e6433b85f6059c19c8103020205a442c855b06ce43b43ec89cf05ea1b740b688e302d624cc054815d0a5a103c20c89c3137e17f435687f91376273418e822f055a31c217dc339015205b40b3815d02d20d742ad855106ce1b5c1d98867137a23d453a82fb0fca0ab419d852d0836103c20c8a5d14aa29442fe83830ff228cc0698327045e0c04638433b86721b5c17d87e5093229d40b38169076626f4274816d11ea02a40ae87f90a1e1eec29f88270daa0cec53580ae85f729d40b383b3067205a442d82fb0c6e123628787f885f7059c1d98169137a0ce436b855706c6124c246849714ae296452887f90d5a256445e867d0cfe2d0c3298633147a291c06982fb054a0c8c3f848bd8d5a25640b38a5d10b605b447a857d015e14343f186148d5b156c1b386ac90b7059c0b688f50ab60d9c20d841914ba2944356c59121d918de19c816702d20ecc4de84e902ba1eec3d9853f10324224391833902ce05a41d989bd09d21b5c054835d0aa218dc31186cb04f6034a31bc16702d226f41ae8551155229843658635147a13b615280ea876705b40b4833901fe23942768a03083608f40b387f90db60ecc28886d70152155c1b1815d06ba154436a8825104e2ecc30a857d101a1b2406984e70f7612643f2867f0c462084899882702ba05a427386b30f760bec24989e90c6e27fa276c16702d21fe436d83b302da0ce407f885b0a221b5c054855b06ce05ac876857d0fb21b54069869b1046209c41484e71bfe436427687e5174616445d644ed82da05a4472815d055a126433487bb0d5a103c48689fd045e17f44f143b382d2059c5db433982ce05a419c8a5b176e05a419c8a0102ce296c44b855b06ce13b45f890ed0fb222f418084f502d6266c1d98bf309320ab453a816d123602a40ae87f90a361b5441388290f762434207822f15f72f842fe8b5687a7146c1e947d986ba15441de86c889db05ac19c899b07662fcc24c82ad02da246c11e841b0e6904ee11e834d0a1a44dc055813101d104de11e82ad060204dc09d8139069a14340554137860213d420d823d09320ab43bd853f026e29ac05543b394ea0ce40b5899b02d228040b6891b02ce296c054855706c605741ae855115f613b415482a515762e145d18bf10ff2106c28d87d90d9619ec1d988bd0c8a2f5427a849703151f660b5899b02d228040b38a5b02ba188c31b863517c622f427784930fb129d60b38169144f1b6c3fc44ed86722ee457d84ed02d6266c0b48a0102da246c0b38a5b0152155c1b1815d069a439c2869137100a44cc5ea8a7515761f9c5f18a270cfe164489f8bf094eb0ce45dc8afb09da05b448d80a9174629d420d8bf09773059c52d8169176f0ca43fc4afb82d20ce4500816714b60d742a882f906022e1457d88bc94eb05ac4cd8169140205b448d816714b6155c0ae834d21ce44dc899880517aa0ecc5138be309de124c3bd813501d120162868804944f188c31988bd09ea1aca276c16d123608e411e8abb17462fc219cc0a902da059c0ae8169036a13b407e82f312020ce429585390a62124c24b849914de299453a85f70ff22864556890d047208f45138a1714e52ab62ab816705520a945138a450c6e0eca50cc55706c6059c414881b0da6191433d86230c662ab22fbc16702d2286219cc16709da03f405481690672289c2fb87f88da3143405745f7836a0aa40b6816701fa240411c82f302ba1b6c18e890d069a20a428680af0a5a1b5219cc16709da03f40b68901036a02a40ae816906ba154436885f706720a7c15682a5149629d45228ba314e6106c3fc8a6d0c8a194c53885150da6209c3dd838b15f718d43654a6d82ce03f40b6890105e6155c1b187fd0cfa315c1c58a770afa188c359881717661caa2fbc16702d217dc50cc31d0ff117de27680fd0da205b40b38901015205740b4835d0aa22864117823d147629cc2fb8a170bfa299453687f90d3e106428c86c90daa0e2c57d4aad8d6629da50cc15d09da03f436882f30de61bdc07581b4942f156c1b3859521d9201620c80ae8da3059c37086df14e62e8c53a46ab955a03aa2cbc6f5015d13b60b484ed143215441ae880d0d9113b60b3816913920c6c0da82f509da285c1568499184e1b740b4816d11da059c4e480a902ba156c1b38dff0ff2146c2cb857d21da285411e8c708b2f059c0b489c90a361b740b688ed02ba165c50a823d083624343bd88050d5619a22cbc16702d2272428d86dd02da23b40ae86d51046209c41490d9121a19a411786ab13ce1eec2fe840f141d13b617a86dd0d42059c0b489c9063605b447681b50152155c1b1815d0ab60d9c34d87f90b2e43b433e867f142a1914311823d0da220844149133121a1acc15284ed13e22ec631b8a108b2f02a40b48167139232f40b6816b1762) (ReplayFast.packedGroup 6 0xc0486382a0860306d40b480fd1402070c17a86dd02ce272418d816b128a023c2e2855706c60574383850d22660d3435882ad0c4619ec341429f81fa05a40b389c902da23b40398a0f00e2279c08e87f9036a04dc500808f0b8a17f41e990110e99061e34182ad082d04ee0b480fd1402070c0b3811d030e04ea0dac16702d204740e180fd1402061e34387f8827705a407e8a0105ea1b7409b816713920c6c0b58945023a023c2e2855706c6057435a880f1032206c863890d055a0a9434189f10ff2146c36987bb0c8a124c5d8867a826f05a407e8a0102ce05b4476885f023a023c20a841b081e061c3a68a0f0bb213d207ec11d026e06d407e85f7027503f60b68167023a04dc07e808f02d21b8436e874d14ee178c2f2806c836b05b40b3811d026e03f4480823d0e9a023c0b48235027a176c1178a3b10e217ec2b3413b82ce047409b80fd05e606d40ae816906ba154409d852b0a62124c24c849714de1a0c5328aad0ff2243450c868116fa18cc363413b82ce047409b80fd036a023c2e2816902760a7c15682a514961a0c52287f904f6070c1c58b7d0f6e206440790c70602145453886530d6629b43a6430182da059c08e813701fa24040ae87bb08361b4c3a686450d6509ee047835d0aa218d4312413b823a04dc17981b502ba1aaa09bc11d011e05b40b3815d02d205ac44b8a5b1336246c180813706921a0c36f84990ff20ca409d8bf10b6209ec5f084f58bf2159a13dc15d023a059c52d816d123605ac4cd83490d061b7c24c8137060205a404787f9065204ec5f8851b04f617142078073082e08d459085e5038613d43dd88190d6d105e3bb86f501590d2609b827b060205b448d816b023a023c2e2855706c605745dc8349191e19fc2be882717e21ef42c8803b196d0d2608e8bb9026e09ec180816d123605ac4cd816714b6023c2e2815d02d21fe436d834917e208f409d890d0a62124c40d8be30d6e18cc5fa4349811e225c366413784f60c040b5899b011e17141a482ad054a1a0c5c281370c6a1ccc0e1413782d6266c1568683053e1aa41548abb068a225c047855706c60d742a887bd082e2fc43638137038509ee047835d0aa2188c13d8bf50c4b2cfc363427b84f61a0c3128be30c46189e2ab855108b109ee311816d123609ec5908235026e2fc436e830102d6266c08e855706c6057433f8bb90f7a164455d8bd5055220141a6427b8c4605b448d855706c60d7445e81c304f608e411e8abb17e21ef434186271a2a2e1213dc8bd038605b448d816714b6023c09b8bf10bce2f6c20a827b0dea02b4038807315f509ee45e81c302d6266c398827a826f1b740b6891b02d6266c0b38a5b023a023c2e2855706c6057409b841b0d0619fc2be86d195321b443f148bd811e0d742a885df0d3e1b1a180c08f067e0d0417e82f906022c845c28bf50bca2fc40b6891b083605ac4cd808f0b8a155c05787350a1a124c24c87e317c61a0c30b857d1685216e35b84152049209e11e841b125d20960b4816d11da280408e808f046a08f44ef85e50e991ffe2f18b768fe310543d9879707ad1f6608e808f1662345c25d810f1a011d3e0478b31023a059c0b487f90d1e345a12ec16702d204743fc89c9063606d4311815d058a2df431a89f1054a0974873474d82ce05a450a80fd14e51b362e986b38aae0d8c33e8619011d1a0e08e868317e5070e08e816702d2070a356c1f103a11a0e0b381690d051aa608e816702d22ea452380ff13e504760b38169023a33ba34dc047161d1a2e23984448ba716c481d45978b622bca1fec3ff16190bee2eb856683930dcc12c8567088a0a3454b410f8b6a010c1f083cc8153095c4618442811f0d7404780a902ce05a408e816d0aa220343648d59021e07243458685123d072648e868f1261048e2ad855106e20f9a087c0a902ce05a408e8d590aa20d74364808f02da246c49486871255023e054816702d204742cb82fb011e0f446a88d410b5205b40b4806d03b2019c01e8cc500e2071480687fe811f059c0b4811d015235442cb8d410b520bec0b6808f03b2019401e8043198a35240398bcc811f02a40b38169023a165c6a082fb02da023c6a480cf198a00f464d800915c2043c04c408f82ce05a408e80a91936059c0b4811d015235442cb836706ba0ecc34d805b040e35042d482fb06aa182c69e8095198a089c0388bed0e9e1f4c2ea85d3047a106c057808f13ce2d5c17a84f50391023e0b38169023a02a46a885971a8216a41b3835d0766081c3058d3d0d36016c04a8cc517da1d3c3e985d505f61aa4047409582da155c2ad816b07fa002404a803303620eba047cd3d1a8216a40b4836706aa3314113807120ce278c3a784e90fa617542e98301047a106c091808f015d0ece0b6816907651aa634586a90b7e3562354c16702d204744908d588d3702a40b38169023a165c17d8d4115f200f40218cc5019e352231bc66b0b31165e0b4816d02ce0474054907d1a710f0635483c0891b169455943b3808601921c1c0050acd0cee1f68339841a1e9a17dc0a902ce05a408e835d0aa220343648d5905f629dc530868f14fd0bee0b3880d015205a408e8d5905f61b3452d42fb82ce1a2c3438a788153155c1b1816d02ce05740b4835d0aa205ac054833905f6040c080893311c60cec4e586e1047a))))) (q (q (q (ReplayFast.packedGroup 6 0x105420d89c10bc6272a054cb3f015102b607286df01fa047404785c502da059c0ae81690dae12640998623015a03fc27488f50ff2143c09c8419026a04dc3dd8341046a206435b813d0bca034a09cc0fd02ce05a408e808f02662cc405680ff10ce1fe4287816d11ea13a431180e50dae126436f85c502ba294409c83d1082a1fc43dd84bb07720eec401881914aa1994357806d039a034c2ef8567071a374209cc0fd023a02b407f816714a205a4047813310ce1fe428784e90c46039436b82ad09321b7c2e285570ab6294c09b85d90bc6034c403857d213e0eba09bc16702da23d40ae8a5d12b2106c1d440ad82ce05a408e808f02661fe407e89bd0a2205b4472862301ca1b5c15684990dbe17140ae81370272280c0568341046a27642f385e513f6216c06940ad82d2057436b816d11ca059c4de85110272280c19480ad082a070c3ff89fa827308f420d80ac826f04740478133166203f42588d168267047407e8133036a03fc0b484e30c4e27fa099c16d02d203f408e81b501fe23940998a03083608f428880e50dae0ab424c86df02ba02b2099c16901fa04740da80ff0a22039436b84990dbe023c0ae81c90266274c09b853f0f7629ac40c813b0272276209dc1c902d217141b1835d0bca034c3ea8d1513d104e60b6816911ca08d4057413781fa04740da80ff02d205b447280e50dae0ab436f808f02ce10544fd85e713b208d43fc83290276070a099c08f023a03f407f81c902da05a4472851101ca1b5c15684990dbe059c0ae8139082a27ec2f180d302661a143fc413381fe05a40b688e502ba1b5c28881c9027210544fd85e301a6179c4f082390b8a070c35a8133026e20520e4c16909ce139406985e313f504e611c80ad827214fc53580ac838705b40b488e50b8a0574299841513f6179c2f189e101a6243440d86b4836b059c0b688f5023a023c0b481c312b208d409e85e714a610540da41c381fa059c0b489bd09d205b447a80e5023a1b5c15686df011e17140ae87f9027606d420a841b081e294c52e8a550bce178c2fe813d01a628cc17e86b5064e364a0dac11d01fa059c0b487f90276143c4de84e901ca1b5c24c86df011e17140ae835d0aa21eec40c87b70c4a034a09dc35d0aa21a043638b76826b10641d440e581fa047404785c50aae0d8c0b6816701ca03fc08088f514be04d409d867f0f7a15f452e8959036904ee3ec80fc826b03f408e80e501fe059c0808a230fb2047407e80e50202059c07f816d11ea08e452f855706c619fc09a80af02ce155c0b589530aa21c2437b87e708b2295a09ac41b083229742c88a5081cb03f408e808f0b8a155c1b1816d02d204ec3ec867f026a070c36b88e501ca072420d8419140616444fc41c982da05a447289d30472072405640e582da05a447289d30552059c4de83630aae19fc2be85c5026218645018a990fc644dc07241c982da05a447289d30472059c4de851106c6155c33f857d02ba15440b5850d14d61f8c30b8a030b2200ec4fc8c87092e14fc271845913fd070e1b1855701fa1f6433f857d023a023c0b38169020626dc0e186191395070e0b38169023a03f4081816d11c608e404785c5036904d608e80fd02760d8c2ab87d90cfe15f404785c5026a07240b6816911ca070c50141c986c6155c07e87d90cfe15f408e808f0b8a05b40b381690206238c4e581c3847a06d620d86d08277059c0b487e50206273209ac0fd0aae0d8c0b48135140a1f643de413581fa04742ab836302ce05a408189cd0e9e1ef207ec11d011e155c1b1816d02d203f442f8a0111da04d411c823d13ae1d3409d86830b26174c33e413b811e03f409a811d02d228040b688ed047a1d3411a89df0bb608e44eb822f13ce0d140b389c902d6251442f836306aa126409d80e9017a02fc06089f51426061414c86550acd04ee07e8135104a070c0b4816d11da08d44ef808f023a280411e874d0bce282c27883410b8a1c6c89981b50d6904e60988139218603a209ac16702d203f44e4816b128a280408e813b026a04c412e833f05de27c413d8683093203a40b480fd026a059c4e48a01023a1fe40e4813906361c6212ec16702d2047407e813b026a27243fc86db039204e40988a01063605ac4a2855706c605740c3868305421dc437990c70dee1b4c0748645092619ec3198a10839305a407e8167139204d408e81310276280418d816b128a05741ae85510d020b1436387f90db60974341818789320ab437d41378dee03a209ac13b026e05a407e8a01023a059c4e4831b02d625140b688ed02ba0d742a881350d020b1436387f90db609740c34135827604dc0b480fd1402059c4e4831b02da23b4047855706c60574056850d026a0724341867b05421ff459889f119220bbc1a641c982d205b407e88ed026e02b4286813b1402059c4e4831b02d6251404785570a920d8c0ae83550dbe0ab4242834d017a02fc06082f113ea284c4ef829908fe177c0e4413582d205b407e88ed026e02b438290c70a1a28040b389c9063605ac4a2811d0c8a0a7c3418485026a1b4c3fc429f827605a407e8a0102ce272418d815d05420c041a682ef053d0c060b4811d02ce289a150c16b02d203f44a282a5053f09ec4f8413b826e05a407e8a01023a059c4e4831b02da23b409d8529036a1fe414f80ad0e0a) (q (ReplayFast.packedGroup 6 0x16b408843a98b821ac216bc041075107d602581f48433086400982d693e302c470249e9803615ec3ba481f86de40aa354c00f016200f440f8403013640dc29286a887f7010c1fd49e7843615d40c94213842607aa1ccc01b0af61ff44dc83990c43093c31049e38d721a5a4f0c5af1259164e2b781a90b251ec602087b08fff01043ff48038082200a4efcf6d0b5e3d5a4ecc003034d275e2578b0c93a7112476e47db86e21f6a4e7c6b92175273630c85989393170440149bf874a04f248fd0131ff20e1448f817e937b11245df49b1a10e03aa4cdc55f0dda11741c3837915d9264e0ba817703320764561817e92b3117421b4931895e043a352c6ed0f521a941bc89b0923b07dc48e41a78ade069a30ac5a50c2924be2d587e2925b117c5768abf20260de4352492b92563f742d78fc0925716b42d58fb48fc712dc3f1904c92371a0c34341b58ad206d226ec46109b91f8e1bd902c8f5716dc48d41f58b6e07d416a81d48f2b04c459e451b896e1eac3ca8b648733100c40f82230fc60e6424e851b076924a62b99048924316bc2d58f108b3b18642ce491f8332365248ec3e10be1246e0fb83e10bdd06ee0dd86190ff9245e35c864091cb3d9c2d58f7a918716b42d78fe0821304c408448bd912e1f7c7e848978b5a16bc7f2485b84b60342413c5ab096a4152412c50308a1206e25b8fa4903316b478d4815858e419a402c72310511dd630587748df31be441447ff8ffe2012407c1ef02ed202e3358656900f17f42ce47758eea401c0d28d55032a05d411f833114f607aa0d3cc77034e05d44968172900b16f43d848038f621ffe0f786268ffb100c111860884db09b40bb43fb8b760fea36fc5bf0acd061e36f818687cb0f8c1f247f9816219923fac4d3021d1fc68228c188fcb02c403341bb903e100c111876513721f8c0dd83a68fc7207c20182230eca26e41d3802f07311f8625b87c48fb31ea43fa47bd8662089a3a0c5a70e81122e2a5855307ce122a3a0c3d50e811ede15a867e8e8b0fb43a289568ef30fb45b1440f87aa157c8168a0d0866103a3a7c763041d1d361d286a48e8312dc56785c68e7f0fb404845c78892171a041c083206d1b7609886dc8e67149c0ab473187d2311238cc44913611c2622f8449177a1a92383c5a510151bfe12590ec8d9f1124766407b8d9e01ea37dc6ff07091bd603c873f03051b860dc81708dbb118c06546d98b5216b47c346d79e6e169479a46d18b4a157a0ddc24d03751b3605880328d6f02c403246b59dea16a477e46b3874a38ba0ddc193032e0ac40dd46b185ca075209dc13b006d1abe07980328d5b090c0f546ab88be41944d846a9866a055a352c45f070d1a4610d819681e703cc07a84ab006d1a1e24d84508d0715042a5847c8ccb0194034850721fd194e0f481d48c9b07ac877855708f90f961f2823a8c6f147c6ea462f80ca2eac035462d857619fa313c16917bd189610a81908c37126c22c461786160c0c32546158d461a42309c291225917de19880288bd30f8c05c80688bbf0cac0f543bb87b60eea2edc30721fd176634983090d8d12ce1e78b3b096517462a0854308b1166e2a6855308b1164e00681948ab300346c04533856603d2298c98b0182290a288c4410a221112295c33502b5146e1fb861b0c11144627b84588a1f049c0f54137808204da0fec20503fa07aa27ac1d90586192a1fdc3fb079e2d041e544f1851e0952229c45300d113a6172876a85930b240f144e789ee13fc1e644df894a19da26ec27903021d0449144d9871212461f48c4b079d12161728256830b0e940c242f5899a0bd423fc4d9079d115e330911e88ab115c2a584548837116c5a4441788be2d22207c5a707aa157c3c0837d01220e0450643d3896a16ac82641c787d2071a09bc1f3026d0eee1ef823a831b063431743b1876216b42d48e7e876339d42d28e72875307a410981d2871f16bc691429d8db60a720c3c163030d0e361958a688317057c0c54325807e0c921c5c6a50d4d04e62b4813886db16e481d43698b4e245a1a4c5b70d59040631a8100868b15ac31b433f8b72449a18ec04313250c6e15983b0843308643b243018b620da217ac5bf09210b5e02385d0858b059c32642ad8b7a1562150c21b0db10a7e2d783be84f7012c3f0425d857e1ef211ec4a5168508e62b68a62846b15ec309423185820db20e6c2c1071d07262e1862c8387142451041b586e242720c2c449027b31f422e8bbc82770af407a41398c32166a09bc5c105ad04d626f854109b904ce10a8196823b118c1c3410385220952080c30f05761b1c2a5867e81ff13ec36340fd847e089a072c163054a439a069c20302e502b61188614815309041988185044d023e0b38169023a1fe4072811d01fa02b4080816702d605a40818933055a12640b688e30dbe023c2e2815d0d1e143c18e80a9139e139c17a86b51032206c3dd890d082a106c11a89c11396179c09e40a9815a0c7407e850f0d1e039408e810102ce05ac0b4810312660ab40b688e30dbe023c0ae80a909ca27042f185e9139604f411e82f118e102a6047811d01fa02b4080810301a60c74287868f01ca059c0b5816912660ab424c86df02ba0d743bc853f218e1c8c36986450c8e271c054816702d605a449985570a9211fc05e80e881a705a40b6816711c6) (ReplayFast.packedGroup 6 0x1cf407a84ab094e23dc1ba88fc80af016402b800901620b560b2815f105e001a0f1c86d000d04ae434800680b300f402bc1e300b2007c02b82b3010e057c02880b704be04ac16a81bf06350b5643380068257016405b805103c6007c16a830d02550c6e4308006825701640f1801f00a202dc09582d5856605740af81eb0662218c003412b83c6016402f80b700a200b400f815f069e0c5409582d5146e0ddc51a42d5810e06f411382d5094e001c1b9845085ab057c32082d50ca621b440842d58e42110202cc16502be0b5447c80590a0e015c478882f010e06f433285db069e0d6c47a81bf11e60c46408822685ab05940af805703c60b5447a82530e42176c47f850309fa23f421f8901062210cc0b88d74862305940af88fd00620dd447b42d580ae0f44034800102ca057c47881e3010e06f40df88f3015200dc255815f02ca06f447881bf11e60cc4159872101ea0b541ad82e9851a089a16ac15f02ca23fc1e888f102ba27d487f89030a0613f428485cb11fa10fc48085f3086637aa02bc1e3056605940af831100ba20bc02b90ff0a96413c07a42119b32083467141e382c605940af88c700ba05940af8163118e021c0de834b068e0cf4297815d129e078c4a981bf12a202a41988243044e25340bc827d03d60c340cd874917ae34dc41182c70daa25720f1c15f02c605944638841010e06f4195825300a202dc00388110042089c0b88951026f33241068d5c810f33e4020813719f2058c0b08211107e1dcc18d816102c604dc108883f010e078c1998cf901ae0b54827815a85ab058c0b085410a42149c08f894114520ba416a86c90bee33a46f183ed15ee373a18dc16102c6059409b8211118a20fc0f182cd81621bd2108c1e3059a0844199813719f2058c0ae80b100be056437a85210a4e0dc42b2884d10aa213c3d883b91add0b3610881e319f2042c18d421199f204dc0f1833304220b340b18165060f20ac00342cd801600240a9810b0dc908460f18333026e33e40b1815d02ca0c440f4824903d6002c00482b502a62374086821111b1092601982b1049108461998343067a14bc0b1816501ae054c46b80fb02162384468868f0c8e0b340fac1f50da5021e67c80870ed507d63b68828810f33e40fb8cf90b6e17140f18333026e0d2c1a3834302c605840ae81d304220c1c0438581107e24dc37a81f503d60ad41588947126a07843ae8749033e161449e8023000d1bd6199904f02a5160604383330216097c0a98159056a0ac40058545168a04e45158006860f171409b8cf90a6a0d2c1a3834302c605840ae8165118a232c183825f0bbe0ad415888cf11ba23240f0875d0ebe1d2440b819f0faa160446f88db0bc61d9a108c16302c205941218211118a042c0ac85410bb5078e4a4894b0b8a058c09b816102be24cc1838165118e33e41a583470686057413880b1016e017481c825f0bbe253c10482b101a2078c4a6875d0e92332437a819a9297058c09b816102be24cc4a4830719f2252c28481c305d243fa4a5c163026e057c4a4895b02c605840af8933060e0594463815d016e017c02e825f0bbe25544a782b102e217346bd494982c6057c09b8cf902c224cc0b288c7063716f402e81d4826f33e4159815d026e0ccc18d80cd0a86056c0ab89490aca1dca4a4c04705c609ec12b802903a904de159816102be04dc25380f5001625244a588590c51252e02080b700ba001c12f856503a925260b2815f105e18a209bc15f026e059447e801f10da18a209bc1370e421104329cd050892344229dcdc31a52117c6f3413782c205940af813711c6216400f8628826f04dc18683150c8104de0b0816502be010409b88e310b2206a09bc2b30a76194c12f81368ca707a405b8766826f095c0ae853b0566094c4a480410ed604dc0e1863b039a0a2482781eb0aca194a4a4c16102be2d4c4e283751381200602081ef039d19a60d581728a77188c4a4894b0a760d2c1a3816502be002c012801f039a23bc47b89050b0a19a4400872d033d252e0b0816502be0104003885900be20ba4a4c16502be0e7c016802716a620bc89c4249862207ac12382490065206e00f80068d0b113422145f782c605844a289490d0a252a2efc2af0bbd17062d8861d0b190ea615783a90bee423a09bc5c105ca010409b86531036423a50cc6b9142f16cc34c429384420a4a10ec25504ae0ac412f4213843a084a50aca151e563c9c25a8f24942b431425d84b91ecd186e222861b0885206e19881ea89cf139c7d58f2f09763e7a273c4e7097212d479644e790363cc2259c4e709650f1627c83c509b5284e02785c303a52846130828104a9283e148865e941b2d1c06f4a0b851e15e432f4a0584b22dcc12b4a0399ae3ada500c27f0572036a4ffc60d0c1215a487649fd82320ccc12c41ed83da42fa399c0990e6602724fcc2ef13f127ee28190fe93f30a8c3b8418f802e0a340c7465b84d2095432d825693eb0cc412281ea86bf019c211808506bd0c4e30c85ef0bd60c4c28086c688ff158423f83cc8967126c25946978b721a5a21ec4f7087a1a1a4f9c4491d8d27262d487f0853b145414e41bb8ae606ea0c5c6db0315225e02089c88dbf0dc436f4775801a1dd217ac5bf05e9025602180948eff16b43bf46b18b52225a348c5750d21194e02086528223))) (q (q (ReplayFast.packedGroup 6 0x80c68d812302b2058464a809501fa064c0c78d1b099e133404a800706aa0d74175836306ce002c67e836302ce0d741b38355198233cc68b8ced19de083416381311465063e68d8095000e002c0078d07033a063c6768cff0d4a1d5a0cec36306ba0d9c1aa8cfc8327080c68d81370aa20f3c0c9855708a2154458c855706c602b41de903b0cf9064e2ab8551088611148278459000e159c134800f04aa19540464137811e155c2a4816706ba156c1aa8136831f0d8c1ae836706aa34346608cf30b522fb20b0c0f302bf182c64a41598aae15240b3835d0ab60d541e385bf011e04de19282ea81e703cc1ae8367040e0f846b840f383b20f442a4855b0aa20edc1f3820303ee17842f3805b01e604546b28d6b026e332c20383ed0f4e08242ba8606826f05b40b380130446026208ac36f215d03ce2a8855b076e0f9c2f385e103ee080c0ec83d106aa03cc07e811507d2357c6b283391995045630385731abe3594665833b1ad503ce2a8855b076e016c1f3820301e62b8464e40f387a2156c2a883b707ce080c0fb805b03b20fa407982090f4e3592079c16d02ce02640048c9c81af00246e640cd834609840ba40c78af21972056c2690c7d02a60ba864902ed023622284430936148c241408b8d8a1b2c26085010885021e241851080f719f420684a50881018e00d82150326093c304405f8d8a244434286c880b31284253844080af12ec3924055893e18b2028c5d321d9011624d8501047500be01f804309b5009600580da803f05940b08025005e007c004805506660334058882d00ae00c400388e7011602340228049074e23a4028815711d60e042908db91a8a111447684b71b7d015e02a802f0566033400f80b1001203ca02ac01f004a05840b2815f0162238a029c38107e5007e0178053003e0ccc066852702b5007e029802f004a05840b2815f11c621645a9802b136e007c2c189cb0bf217d42b3401f82c200940af802f02ca238c01589b7016e007c5a98053010e06f402a81790f7a26ec106834b068e015c3a4819e80af337c0b0815f10b20fa429e87dd015a272c30c82110122199c66c405582c2057c4db834b068e06743a38749218e1d8c3ee816102be26dc1f4834b067a14bc0b28a39139617f44dd89d1041e1b542d6807a80a701540b0815f004a00bc0298721138d015622d8051005e009404381bd02c205940af805511c62d4c4e1802b016e0e0466a805713761ef4043802f02ca00940af816111c600ac02b827100f21c04389828d02c6057c0638d2080af08241068d890aea3fca02ac02f00a70ccc066805902b5014601782b3004a003c1cb839d16d60e7c2bb8b530666033414c402f82c600940b0815f12660144199802f02a6021c06b894302b6149c01f8165118a02dc4a0883f037a014c188893880a7058c0b08165118a20fc0038811001e008c49e838119aa08346c4402f804a05840b18165118a20fc0058007005e014c49b402f82c2058c0b28025118a015c017800b107e057c499808700a2001c19981bd016e1cf402a804302b224fc2908527128a25041dc8cd900be0ba449c405f841208340c78d8e80af002c0b18161004a20fc0af8933010e014406b8943000e059446281bd127a00e40548939037e24ec08a85210a4e25144a0839700aa010c1c0893f077236e2028c16102c6059401280b111890096012833302ba014415980cd00ae02c405b850f02a5015e0128051019a0acc02b8333010e05740b2805f02ae056c0858127203620d40f580f3048e090441881bf1065017e012805100b303342a1853280a3015c0b1816500a202c401e830680a30094199815d00b2017402880b700be018c0f58127062a0564290852707920b340b18565109a21544218857109e17c42e683b91bb1018e04381bd004a016405b806300a2017406b80570666058c15782b102e2092409b80071b020dbc42981f5044e35a46ba82850506117c5b88efe849302dc1998087037a058c0a982830f7a04dc16681f5908606fc42241379092001a031c3330216097c13f815280b3015c0128333010e06f40b1815d02ca092401988cb056202a446681bf11a2042c12f8159049e149c3044057804a0ccc1a1833d0a5e058c0b2800d001600240ad81530a86148407d810b0a66015c1b080b70532236446888e10c8a1a3c0fa82ca80af009400583330012054c0ad85430a66049c08580fb0a4e148406b800d010e06f429a833d0a5e058c0b287bd21de0abc158805711b2235446888e1119a1a3c0df86d51196208403187af11a60ee425e4057801e058c02e805f004605c41e4813700ae25f44bf8983130a01644bd413782c625e44b9897712e225bc02cc3b9070236e202bc163037e26544cc8059132d009604381bd02c605740b2815f00ae0094463812700ba02c405b894f05aa00343de8951037e254c2ef802102e204da16ac163004a057c02b803f1082001a02cc3811ad1009e19886ac804b1c841598057010e05740b2815f024e016418d82d5001a003c0058027004a007c0e680f511ee23bc47f8905094e1614220853b0b4227d4479859f037e15ac47a832b05310b5602b803f05aa015c15980590636049c043815d02be02dc12f81eb0662447443381bf10c50c6e01f816502be23c4430881a80b3015c159816502be018c02e88f9105e) (ReplayFast.packedGroup 6 0x386206ac45b041a04c406a8e1f08e61d14709432586d214bc2998081049202842e8859b008a1a5a06ac279064102066c38d9d1b0200fc268849b0ba2166c06a8459064a0d9428180670102056a29ac511094a447a297ce210a5e14ce02d8e0c8a5f3834707850f1c2214bc0ec82031c3638742d69009091a40341e883d517da38540cf8e068a5f38340b981770332143c70885ad06d20dcc7078b69157e08347fc8e07030200f42978007156a004470f82791c1114be706850f1c2216b482087cf04b60da42d885bb1c3638543e284af0886111c02d86311c39143e2de88031c190da670b83691c22383444b88031c42170c2db8e151c3612d43e244cd8b5e16a470a8e1b08db3fd41f08203063a0ffc21785ee86d3385c1b48e0e81f31f1c06d846d01f10df63e587310f8d0da6706850d00b6387422484cd04e2415481e8abf0abe12bc7fc8781205e30640c08e070332057c40f80d31c2a384c70d83d506d20e041be450d8b5e16b42d48e151c42386c1b88043198e043c3fa850c899b096412a8303099a16bc2d685a91c2a388470d8371008644b4087850d9fea0f840038b5b06bd1336706805b1c3a096416190550abe403c25787a9041a381c0af8e15096a171c710912d1c1512f60b681f9035b06b40b944b3853206840b6447f8aa6433221fc57708e610b6222842b8882107e1ce839b0a3e13dc4fb818e883311cc28843fd84660bdc1a643fb85fa20220e5c5b703950fde254867a85070a0c85a424980860922107c32b02ee05d4158820e87e715ac40543e5869e0d6c11340f78ae203da1e7c2e50393095c0e48258879340e43d585fd1fe90cfe2218441097e11a40c741c9855e072432588bf005105f62dc833f103a187c693415b8236056c08f40d58002361c6ce846b01aa1164281817c878316ac7e943bf8b562d22155c4450556110a1ddc257163600a21d9c24f056205b207bc5b90c09008e2168023017500b601680f68753102c02943a785be1a7a1cbc00100d502ae39586f101550e4e2c88ab082b70cbc0ad40538a26014a1c6c0c101d10e2e20c82a50e690e26181832d02d90e162b08bee87071cbc63e43678ad216721b1c14701b50d763598e2886ab148c306434b9e063c1c22e8f04824b0be4279812519ea4224072434795ca13ac56b434387ee063a19ec5af20a90cee2bd8b6b0736147c0c743398a421494222432183062ae4065431b8a120c5487f4311888218dc222430786e642c217ac00f06de18440d88c3f0756003c01b42e9896a408216cc6b10fbe22f42d38fca85ab0fb482342cd883e10ac19f42cb9132159a02dc05b0cb5009e02d80268427016c109404580b60112155c05b09650a9e02d847e850b016c1d440a980b602a2141c05b13b109a602d83e4834f016c0d3424980b60bd211dc05b077508de02d83fa83fb016c0fe41f980b607e210ac05b0719080602d82008423016c155420f80b619220fac05b071500a602d802883d7016c19041c180b60b620cec05b054d063e02d823a82db016c0f5416b8b5612d41e0416985ce1a7a0b0c29104b1057e02483fc81e70bdc48640cf8aee195a047c5af0785016e067808f00b60eca067cc950aa2156c047818f008200fc2ab816d02d6000401a805b033a0f9c07985b302be05841d7408f819e05b40b4806d00ce0104047419f809226ca0c7c18f15f1067600286268327111c823418f80b6189a0acc04702b1059e224904682bf05b40b580350b1e00ca0aec2e504b1056610f908e826f1e1c3f9892282470dc433340df9ff203763ac80d7983242b483340c5818a419a067c04315f101f6375807c811f33c40af808e815f16bc3a2408f811e00f40ac85490ab6101c1aa80fd015e33c42b08367040627fa062cffb183102be04780af0a9215442dc802f026d02be1c1808f82b2155c2a4816d02ce05ac057808f00221da406b85ff0c02036c06e8291206611ea047c18f02b233fc04780af00123252047c159015e340467881d906c605b40b3835d06ce0d5404c809b041218041f485ff018a023c161856706e6193467d85af0382264c3a8816f04a6404c56f909307122bac65740c58a921544560816702d204648198122815f02bc66d80df1b22083467881d9018a0e4c1018dda818b02bc66d80df1b2208340ac8dbb06aa03f43a890131ff230640bf8199195605b40b3816b007600cc1cf800b070e349406180c512a102be678815906aa03f42a4855b080e037c66080af07da33fa057c1d9032606740cf90310f4e0a7c06782f306320834105878f1b16404c0b3816b0fd20e14644816d02ce05740b5839f08323284057803b0a1a05bc1a682a51481067e1e88af8833b059c0b489e500e2270a0c9c16d122608340c7c36306ba0d9c1aa8cf281bf05642a4855b080e0d5407e8cf106c605b40b3816906ba0d9c0b58da71b0a368c66883ed031e23ec46a820300ce36bc1e885a7046e2f041df839f08b603043c78d1d1ff2037c1388181033200ec652418f82ce05ac3f483ed02da05a40b5820300ce36bc1e885a7046e2f041df839f0f1e32947fc80350076002c0cc8d1d018606020acc159143e03ca0b0c573216105666788203007e346a091c5490aa2135c17384d481e715242a884db026d016e02d81ef19e1035e0b6816715e902561b880d680b707641aa805b01e6)) (q (ReplayFast.packedGroup 6 0x267c4ce82f709d61464204819b1aba007c14d419b864e1b6c160807b0ef61d24243819b1bde0a6e0bd898c81e708cc1168b0480eb058c160850d09be0d1c1518075180a2c8c6068b5d053a0bdc37b807a80eb058c160850d09be0d1c151829b053a1bdc03a8b5f182a2c9417b807a80eb0a7439184eb0926058c204807507162d9a03ac29d0e3e1cb42498163054603cc1c58b2900ea066c311817b0cf20ad45d7438b8db6146429f429b85362c9a079c1630e460e2c14e8c17164e0c9c079438b8a7213b21a3cb8b130e2d345c78b1317122e1c2498163055208b419386db0812146427587b30ef61e5c17e82f113d62dfc2848113171a0c8e1dc83d6854b183c71a8e2f1c52161c3e886ed18fa0e1c6d28e2c85370a8c17b81e50ec21d7c89b829b182e0a7624984ec8537058c36d8777064e2d845ae8b5f092613ac20485190f75091628784950ae21434160824b04a205c401d8e0c81cf0a8c4d4897112fa0c9c1fe407b8db60c9c379407585520bdc4d840538a1e12542b884df0a1a0b041c9807b06c20944206867d0a96014c0b281631191014e11482510a56014c4b48aa50716242a029c251048a092c1ad82290c3a1b242fc85730d020d1c03a8a8b15422a9c029890680eb1a0403a83470a56039c5448a81064e1b5440284ec80eb0d1c4b2896b12be2324029c40b00ea0c9c029879b0da9039e17b852b054a039c1c5890e81cf0d1c340803b01ce0c9c54983811c25039e36d8c7080f715c416084df092a143c1c9852b0a1a43b42fc85e30bca17ec14d854b0a86127c19180e715aa2ba44b38a9515462b745438ae508221b6c193851504560a941c082f7121a0a7428188290f3e2abc24d86d507e20ad434083b700f61352073c2c109be0c8c295850d06ea2a7c548896315a62a1456d8ad7054a08ac20582f70db60c9c281829d0de613bc55586f713aa0ad40738315144a142e199816c868f144c28a8ae28647058c4b3837512c50a6e16084df0a1a19f433b8def05361b040c78511068e0c8c0b1837512cd0d1e36d837515d10c8e208852b06ea142c1918ae9152a2a8c54382f704560d1c3bd452b891e125c4b3434789d6126c557851d053a0d1a288c50b06462b5454f8a9112c62b4c5428aab15b6123c0b1840b04560bdc14e86db0ef62b5c28e849a8a1f12a42b983ae892b15c4286824f21da17942ba81b6872715c428682c112c22a740b182a507262b142f18d27102608a41ad824b151e17e45418ad1158e0bdc36d83270ee2431c28286c90a321a0436a43938ae20b044b084df1592124c0b1850d09d60e4c87685f90bca17ec24a44df8c66137a286c2bb0c6a19e2160c4ad058219f20dbc2bf02ee06da24aca83158e2b445478a9d12c2146420486db064e08ac1528494872708a41b0824b048a0944127840d0cfa0e4c5478a831596121c2568a9d1212258415282f702ca105456885038db60c9c28a877a86472a34191831f153513367a183a51e79125617b877a88db2ba40bd8bba85f73d442248f56838727cc3678fcc80a301441b682fa80a30bec028856706b6092c12885d708da070c03642fb85f619f42a585670bae43b41ad85b909290bee1b082fb21d9126e24d84e509d62b9a24dcad909c62b5224ad0490d9111b628285dd0d910ca619486d2884b005c146839a8837127424f89cc880315142a9847c87c716cc4f1439b84aa0da61b4825887330e9408e43698266065c53d83888687019c2128068864b080c1f189ce846b0a3c8964031801e15ec11a80310329025e29380970a550ba62d582e8846f10041a141a78b560fb4174416b86e20dbc72240c584aa095c16182710189050e49180cb0e2e1fda063c0c71c7e16a472540c78b5e169c72040bb89761f12017c3a5005d02b652487930c2900be2d7862a800f02ec706832506d2050c71080071c262dac11a857b00360e6c1f481a7076a128c2548441015a385c70e844921c21fac0218e14800f001c70b80bb1c1a0c941b4805b1c3a11242098a0b1c3d001e0a180bb1c1a0c941b4837300b6110422285110ba2129427b84a3005e190c0038e19002e2d2470484631c3e0a3c0634143864a383406690b9198e07e40b681a102e504561d28c7c8177116c08a80bb1c210456706832506d207bc02087551c322d2408a8e128177116c706832506d202ec70d81430b7216ec7108e1507aa2dd455f816b1c16404c70b8d810036004c70989571c0d050e05d8e1b064a38341b481431c26106c1418e1882870c941b7801b046e001c70a803f07aa382c0a18b751c4102ee22d8e0d064a0da410185b10eaa386422c8e1501760e645a48e128177383419282030eaa034c0d083691c0e02ec21483d107c62f04709855d07d22f42214c06d0be2440418d40bb885e02ec21485ee88b316c423643698b460da42668e1086d3168c40143259c1a03561b4850f1c2214bc28680d5064a116c23a8458864b03541b4852f1c1a14cc1248e150a1e38442868e1d088a144422084af094a111c24a849a81ab0da42978e0d0a66092470a850f1c22143470e80d5088a11042578447064a126e70f8c4f0f821f1470c87bf1c36216c5e9432586d214cc06a8535088102ce01e80b281ab38241b4852f1c1a14cc0408e0b049238542878e110a1a383c22d8325088612bc06a8e07103e11667098c4f1692) (ReplayFast.packedGroup 6 0xe5214dc4c505350c861ee83d9031d06b602183ca834706b40b641a18342068c0b6431d87aa175218dc5e314990c5616d816c862704c41068320861f11744ab42fd874a0e0a0c6c449031a2c02178c65d06060bc202ac0550cb1093e00d824e826f09e423181370ea50be62d58c4285a71afc16941cb839605b217bc04f05550bc615d826e85df2c043ec892285c3047413c85470db9022e045830f05c10b5e2d48abe85ab0fb43e1412d8b4e04b2165c2b707110b260158024858b0ae401442c1856e0952152c3530549057e2d88356822f013c0af819f07fe1a6c10f81170fae018404f42bf87d2275a15ac5b50acd0a96126873282ab15540aa852707390a8e3ac851a853b0cbc04c429b897e063a14ac57306de42c2121c63d0c8212946f7411389fa044a11fc23f04861992127c4f713ee093a107c257041e0952149c3a50e0636341c3428f88920b520f0c1e104a901d62de807482fb15c40be4285856212ca12ec00106bd09462d88312849f006c19d424b85ba27f2031c57500c506ee00981ba848b15a420d40c386e2030a119c569139908b628f83c4802b100c00a422989f617620fec575052507962de82d683c7086416241e1801600442208a091419074e00b828d01c1073632f86590d06100429281bf893e063a0dbc5af1f49066e19a833101b5065e210860c8317148c3014165813610140b2417b869605ec7ce845f1f5105ee23084631f2905961fc818e82831ae450b86b9122e18ec15d814105be07f20a0c5b30d721a6448b83030d7218ec2d985ed05760b7c0a04163872212b40e680e30a42063a0a2cf131e320fb473541418c3a05b2095c4f1051e15e41b4410d8a3a120c2a584da8203057407dc2850909012e02582e304f60eec0ea40f384c6099c0b640e989a2367457782e70b7218e2073c2b9197d03960ec86108187010c0698893063901ee0b681f9035605c203ac21f008e074c030809c802b00546a74053801200f4058873280a30dcc2e9401f818601ec072825100ea007c00280e706e2014c035831b0a960c24074867505ba0142074caef0d8d039600f837100a6039c002806880f7007c1b8805301ce0014034807500f637bc12a407b84a203cc2a080c3061201ec36386c9003e158c337805106560cb432f85230f1901ee079801f06e603a4072836f075e030c1b8805300ea039c0bb80030aca158c340869301f61ae440990ed103a1944114836104a2148c33e80370c8a0404086807b1135043600180370ac61594086807b10f20b2c43a887f106e227c44e82f70546059420a84890a05043627584e311490406443888b1112223c432848f082213ac0c540fb80ea19fc15a825481e7007c00280e706e2014c0c7850900d503a63198501089d014e282805281cb039c03a801f0006158c15f824f04ba06dc33e8051044203940cb40e78496179487640e5856a01d412790ed00a2179414a81b6818701d412b407b86de0d7203ac01f061e0aec080823d0c6a1434118867f0a96127c2548c5d0bc6179403a817304dd01d624385430a961914340837306de15941b88563049e05b4849833106560ccc306869f08fe135c03780fb00ea01ec45d851710e501ee29685290316145443740758006001403d80c306ea22b40f188b500ea2142061c003000a2274095889f00ea212a03dc8a3109a21ac453807581820ca437c814080a7178c1f34051a1da1b0c0b6401f80a215842b8850d09be1254029824521da17e42e285e30bca17ec2b9857502e201d400f80e700f6030c58a8375162d030e28684df01e6125c15481630b8a030c36d832701ca2cb459a84110a3203a43bd87b505f20bbc3cc89dd163e14240898323166d03a619386db09c213942798b3713ba044c18d8b1f01f604344fc8a2d210201dc0a240e58db6125c0b1829d226e1c8c1a682f905de0dd459589db163a102c1c585090226138c59740c396660dd459c407b8b8a039c28684df01e601ec26681e10186137c2368c47056a103433c8c590d860e040b6832b03a22f9c0df8f4c81870bdc36d832702f6039203dc4970552058c2e284df0a1a0b0403d8b9317422e6c20886db064e1464061838b0ef61c8c17e82f101d227bc5c180bd0636079408585311739030e27084e509e62e7c4f7811317060bc40df82c880f7125c15481630a1a030c37b8723045a01ec17e82f106ea2e444f68b8108160e2c284811309c62e5a061c2a90fce125c07480bd09be14340cd831503ca0dd45ca80c3071a2dec51f82b50a1508b61ba8b9883cb127c24184810a3a110a0cdc37513d9039e28684df01e6039c0cd8b5106ea2d3a0cdc497055203ac17b819a83c30bdc14e819b8e3605ee86981e481cf125c0b180e681e7125c0b18233045a039e5858b0716122c0c588829d082213ac391838a803f0b0400f8233045a25b200fc4df0582007c4c0837512f9007e1ae84df0582007c4b8837512e9007e26f850d0582007c4c583751311007e16082a305ee13340bd80e706ea26bc4c889ab0db60c9c15a801f121a439c206879f21a603cc4d640e782f60bdc15182c1135226944c786db064e0ad400f80e721ce10343b790d3134e03ce1d4820d03c101d624a85710a1a091487685e502e2143c26f85e30aea15cc2fd85c50bf2014c1608661054a0d1c15180f300ea25ec4b789a11346)))) (q (q (ReplayFast.packedGroup 6 0x3a7c22c8f751efa3ca41d284b90392428416d82cf03760794079816d04fe0952081c1cb0b4a040c1e48f751efa3e0c1d29097137a11747c241038b5a3d447a98f5705f60e945df870908b6117477a8f5902060a440b0857105e1072e11483810b4a16b474f804f03920b2c16d82cf098a3aa40e5832104c619d4225863e845308a41c0c0df1d5d08a61c083910b46072416582291239072e10981ca86430c8404e43918b5a3a7a1c0c5a51d510d961d58e3685eb0bd4750435fa03638a217acea305ea425c7568383074a3a9a1a5c3e1021e07dc11485f0857f157c3d4845f0f5a0afc21d42f59d4e3a942dd903f052606b61f483d103590a4e2af86ed0f020a4a155c3ab1de9050e098814281f3040c1488011028e280407c41bb9dea0f2477e40158376005213ccfc70b5a3f9a133c03d09f213f43f24111841a044202bc81f00ad093e0488f44836f16b40db42398b5e16b47f4423386963f0a0e8c31d1e9d04ee1e08fc6819f054c199865e80af0d1c02b8e5f0276033c17a8006819f314c11c80570ae6033c22c82331dbd033e629823903a204ec067836f0ae6412416c8057071a3f2211cc1d100ae0dbc2b983932092314c17f82d9188608e406e82791e1908e616c87f11d89074602b8eb5072a04ea026c4cf009a0aaa09dc057068e3a8a066c365031d017e05c813a80af001c02b85730725015e50f800f1b0210fc1b78629076e015c17a805b00be069422d857320920b640668e831caa3a2c1338e84819b0edc16c80cd03a2399c7318e5904723992066c0cd1d1d08e613c864e83a30edc16c813104723afc77881d11d9d08e611c82790e6d08e676080bb1d75074625d8380834b11141c88440819b3a6413c823880bf003c2bd824f073603340d29007050e1c840fc8171006609940134057801e36041b786291d1a3a7c74080571d3a0d7c72b4057801e0dbc3148e9f0b5e3a0421f8ead1b023a3450f857b049e0e6c22d827103a2017c755864f1f020b1c02b8e5686bf10fc756835f08b615cc2164381841a0d5a067c38108e61104107823d019d11362d7838c869716ac7e742ff86de0bfa18ec5af0b563d6a133c0dd05f1090e2d58fd4846f169c2d58f8680c71a8c18e405f86de15ec824834b00360e6c12784671bde09f4143805f04ce095c184824280bf017c0b6863b00c6113411b421584fa0a1c5bc821502da099412b44598b7a012a20cc5af1c850e06239805b083219c406742a584820a9211fc35b047d0bde2b58380802b15ec00a41d18ade0742165c5c305ed030e0618458837f09041654163837e058a025c92700960cc413d4457807e150409484c302b510ae01e901e883f0dbc494441b81621aba1dac4b71d190d163e28fba853f1ae435f826e838b0fb430c8569041a16bc48f87510f1e07141da829e842316cc35c83f307c60d1410885ea861f117414741978e5e0c3a045c4d101d22bbc89682e7174a0abc13786bf011503de2dc8571032e03da20ac37306d9050e23182790285104614b9092881b1084203440387da1722047c08f0805102e2dc880d0d3213ec365401f84e2060c10480f70c1a108400f84070a3e1a5a1ebc5a707ad102605b8664827f0dbc09f44038b5e100a1decd4d04ad045e1b783bc81bf092475283cf01be3a3203ac117002201d21ffc45f0a9d0f3e26985bf02d10ef62b690b081bf10c406f407587fe01d40cf43139c620eac77e42e1868e3d3216bc00f00163bda0bec55f0f521bb422e84d881bf037c1b8901b1c19037e72b83bd05ae037c7b983a500860dc4716904f1df60b841b68f7881bf0dfc1b883cf1d3e037c1d5835d06da38d422e8383177e26f42d484471c66050471840df8b7e0f3c74f8043041a0dc406f845f02620d7c189827104b20b0c20583a50e9a1bec3c2878b07d2403483a8ff50796429c0be840888170db47bf40df879e3a7c2058efd0d6a037a205c371021e3fd425783e920c20db477f438da0120e3462142d7868e3a8206fc2d701be310a204cefd183e3e12201c7430eae035a1fec4570b150ef61b883bc87eb09e436e43a98ae20ea21f8c00f02450eae0058122808f011c10f87d6811f40bc047419388ba064c0a041d780820402014c02903ad0ca657f855e84733a6474a864f1d2d07460d486e30756201c11c4015803600543fe8329137106760ce81d087bb0fa418043a99ff2404c2dc818102fe09c410490930e62183214dcc5112ad08ce239868b0622110420f8dd5001e0a6a02ac10305220154507415d88ee0ea207dc0fb02b906ce1b381b304650f662d5845d20310f5e1ea8c82879b010482740fb81f6001485b43b587a20ed21e2c44702810ee62248412876b07640af43ad84b6040a1d4c29121250e762ba8774872b27a4003439388ea0064215879c872317446ea438da01a41d406b438b894e128c01a43818ce20eb42cc413b827600d20dfc51d037d05360a6809a86d712ac0c74369884218121a1c6570f6e197a19fc33f098a110a191c04306850a6e2a28322813f128c24e8440813b16ec1e583cd07ea0a6a049c09d013e0044872815681130224049803486bf09e41894357858e04443948108869b0cc4304424f8af611041278444869715e43458473049e110206ed07501b90d1e2b9833b8b760daa194c5950c410c9e12c830304a90c8e2a1851d076a) (q (ReplayFast.packedGroup 6 0x3dd47a886a313922e9c02180cb04e609dc0ed81dd07d20fac84283cb07a2173a057c01706fe01fc1db81030b7602ba027c01700fe013402781bb020a042406480ff1e963d1408386d0821316ec7c58f850b4a0e4471a83ab1dfd0326027845d01fe041c3a1855f02ce0fa451484af086a1e8c38880c9183a01dc611410788ba1bb43d48d2d038e10d207fc5bb01fe05f2082cf771ef63de47ba86d10dda032c1f48a290e7212bc1e8829a81971a3471683ab1df501fe00b804d020a10fc083807f0196157c81787a9023a0422065c43f006210fc7a08f671ea20fb40e2903f01950416026810508da157c817812f1ede0f5c7c2412f88da157c81781090f5201fc08ec45d160104267b383d71ee904160268109020a005c1bf804d00fe11741878103137a0e7c71581b308fe0c02018c3c1006104262de8f6711ca0fb4810804b1429041e7bc81059ede069c7c5407f80fe3db207fcf890b4a3e0a065cf7305aa3e0203fcf7705aa3e22026c0571d4201fc74f81d7009a032c07f83730b4608dc02b80171436040a07fc04d0ae20dcc84882051d45032e1b985d30099032623683130b4a0d9478040af8c320f8407f810e809b005c02b8373009a168c0578af3020502be2d58eae809b022c00b807f00ae0dcc10281030ad2426c1028f591e9e157c2dd804d0e2a389c79083f50555022e00b8e9c80ff022c00b80af082a01fa057c017037a02bc233838d019201fc84b8f3e81930fb406480af80a201fe02b807f1e7a02bc7b085a9071902be02b807f1e7a02bc7b280df089a3d72057c0571e7a0dcc2d6859701ba0be4081407f837a0dcc057807f0ad242c421680cb0b5204ac06f8f448197310c06e82491e7d02be0de8373015e01fc2cb8467019603cc62180dd1de60eac71240f3837a119c0e540cb87da0326047824e80ff015c03f408f8b5e0fb404740af837a032c23380af2012310c2af8727201a03743768f4b1ac23d2478f811d058e1a340988109020a1dfc1d183a107de12c41fd40af819602bc06485bb009903260de84670191032e02b83730b2e01fe08185af00fd032679f8c1b1edd02be0de8467040901fe02b82050205005e72b80171d4a01fc045c0571d4101fe03f8017015e3a942ba8425011603241508ef4819315d4212842d07323be2045c575084a022c12183991df210fc10240af80fe02bc06483991d450326064857507da3a340988007001a0e6c13888c11d5903262ac8006815f005c752407f856a383200bc2cb002e395a00dc5af0451005e756843105ea15d400d80171d1a11741bf807f017a04c424080af2172054c437908c815f3a340988431142a04d42018a71125a3dc40f185ad03a101fe2ba80171d1a117403f8425033a3be477a84b7015d01fe00b8e8d08ba0dfc2188a1500fe121421d843f051a001c3d28b490b26415c1c94017802e44b413882e70486032409782191e9d03262ba842504863be477a85af08e5005e121843f125a090c21f837f0aea121400b828d032a00c40d48e0c8063065c1c183a51ed1006e00d80071d42003455b401b8862123417a85751d1a006c03f843f000e0b5c0188ef718da3be2018c57503fa0a34018813308b603cc5ac8aec80630a340e980311d4101fe241821b0b7a121402081f480370bd4746848d026a28542ba80bd08c204c421d87a30f4a1bf4388872701960324084810704e209d416182f3055a0ffc00d81550d4e29c4104807f07d211dc29b85410d0e29ba246c5b90aea2db475042f585ea3832242cef71e020b5477c43ff9e463d341ff8f6485430e640ce82a08883110411e8abc854315d42128057043616f4242810d06220a82242c057088a0d543c143ff858e121213dd061095e12dc0b48e8c825f0fb420183ff095e04bc87d4243843616f413d42398472090a244c78b02bd0f061e0855e8487090c7e44487890e16b42d48f1c890f3c442d28f0e890b11843ca4419890a16ac20c44859ca216b471f4483802e0a34348419d8202000485c85b904360b944f3819d090911de00d891487273da41c98f8088eb40fc7bf44739df2065c77f412b8256118c7a7446d846e3dc42d28f6a88cf1b647ad85a51ea9118e09585a71ea910fe18e81d10b5a3dc2216c5af040904ee1db85af02750f7636b85a90b5a3ce21e4c5a90b5a3fb21e0c6ed02bd084630c8210840b0fb41948c512041057e1ee8d2c81ff057c2f5820501fd0e661b8857521210e4e1f68c0085a73fa47ee8fe307323c6a00ac015072642e411185750eca0b4c4dc4393802a16e4111801316de088c3718e0c85a716e430282d3076508664f08ea2825716bc854401584320054009812b07263d7c1c987db12560f02051c03d01450f067b18f651eba1d941468b7120310e5627c84d487273a9474f87db002604ac75785ad2082412c756845d20463a8a1c8c45f20821eb4825849087030e94724434b840217ba190c9fb08850bd6006812285c30d4417042f1894a195a0ddc5b703750b861b0827f01e50a6e38384f50919023e06e808f0f160a6a165c007056b003409540f381e60952024c3710092407a131c56b06e20ad2114c45f0ef1072e1c68f3e8393004c6ad410385ea040c7ae8f3d01be3d942d285ad1ec20f2417041039d463a7408182f483770d2c3b5410381be3abc0e585ad02063a7c1e485a50b5a) (ReplayFast.packedGroup 6 0xfc88e873d08ae186c25784d1099201f4043809f00b200ec04780d301a2080c0cc81ab035e0084132816d00d20b741e8825904e206043a190750dda40bc52482d30b5a310a047c00700da016c1b9873d2036115c30d84c900fa021c04f80590076015c23f8553007e06f40bc83e7011e2814089806b0dfe03f4304408f86a60b74876834d04b100ee01f8c9703621844130803b03f20174125407d80b60dcc39e901b08ae186c508807903f201f412b8265034501f6168811302da02dc86e407985160652036c373000e406c0de805b00ae031405680d301a2080c0cc81b1035606bc12d826502da06ec0d485b305be0e9c12c84c704e20a2419880870d3211fc3508609063601b405280791cba306439d8ff90f7e2afc2d780dd1fb234fc7eb407984b20a245048057019e1d0c39d86e90f7e0714106808f00f201f47488131028a3c5469f8f16838b39547318e67026e39920d4c373203628240d281b508e211ac14482c904d201b2056c007018a02b46638179035207140e8c259140a09fc0d141c58352001c0568cc7038a073c03dc27f04a601ea0e7ccc704aa09840d141c5835206f41b98007203603140568cc70376016c02b817900fe13042638695010e154c23f83e7038a0d8411389fe838b07e40b680b700d906a60e280ad86e6001c80d805b00ae0694358845b035207441c68e7d1cda0b1c05641a9800e016c06281b50d62325c308826103b207e414481a8818b001c1b981b30ba603120d9ca11039d03165088373000e406c02d80570d6206cc0e981a304ca095c06282c30159074e358805705160964161838d015b39f473c8e6d1cf639dc25d80ac8367016c0d986b106e6001c80d81a508b607461c68e691cc60efc72f41b38d622844003861103b206cc0fc41cf998e2bf40d141cb84c2083a0e3c20f04c212f20e2c05b05be095c2dc8d4c83772d6c19041b580fe015c08681a480ff110c2e8807e810f015c04341b3851606a63fd8258834705b40fc8668832b0b7412c415f82be06520cecd231cc1065e1c78e64832b15c434b84f7087a0bc422841938b5a16bc770417f868e3b0a08ec205023905f61ad83050dc1059e2dd815e820f06c4083415f86e640ea0aac4871242030c40c8f0c82a708e40618fee8277079c0b98241039d04e62a1851d068502b61ea80ac815f0dec057412f840604bc0684133896a0cf2097c5b10c321632096cf0d026e3f2208ece731ce20f54149410987da2f341bb862a820f0d9c1fb8138820b07e40b940fb874a169c07d8b4881ff0e942b880ff04e2424c32c845b0cc216243a940ff83021c3c39d845b0f720ff207dc12d08661f12079c225029e026206ecfbf0b5e3f6a06bc2010345033e0c0817f04e2082419b40cb8c0a1834213840681933c2c7de8fb91f6e13747df40af896a2922050c209044a085c0b686890eb50246004841a80c71694031408d88820952045c3b708c501fe02b8782809f00f43f2404d827609e201cc0570119007e00486cc802b005400b40199cae00640268ea48033005c74e801f1d420bfc1a38019052a04ac1c68e9e80330d1c751804d068e00e450a8e8d087e15cc00c800f1d3e3abc1518814803338dc713820d102a0d5c3ac8e230032146a01cc03f027e3832018c555019d007e0268ea5002e3a740188039009e007c03f83ed1d5a022c0cb407f8b720fb413d807f05ca2862045c3b70b5e04ac0c98f5880ff02447c2401f806200e402783b70ae201fc0458403003e16bc0958ef502820f8c50786130141022e25784b7101a0b9c746407f8072035c027401f8ae216e41f683b706fe0f0c3a2878f08b63fe488f909307e6007a027c1a71d5d00e603f837f002e00e4027810300aa3dbc21f8f4f01ba122407940558ad20cea027c37f0b7a040c0da8f711ede11740258e8d08ca1e8c809838702be0de42368aec8073425c7514031809a3a94045804f009a037c05780ff007200c42d789df061e3d62018c03107da024407d40398ae216e41f680df019200e406581c508920a3c355845b141e3bd201cc57107da00e42d782fb00aa1aac77a40c982560ef481082e7076900c601880c9038a3d6207fc0af009e04142e280fe820b035c2dc80fb00960ed482c40ff815e013c06b84e901f73e141878f8281af15c407d40c987da065c23a403986da000c1bf855f157e0ca437683a908b633dc0cc911f073e0d741188038815f013c03fc0df1d45013e1bf804d002e013c03f80c9015e0edc081826308ce157c62190410f521f3c06b810501ba3d2c7a287190d4603fc77941059eb63d5438c86a31dea03fe1d68d4681af3d1c06e8f56815f10fc62180af20ea1d6479f80d71e9d032e7ab81c51ed903267a08f7b1ea216b41c640af98861d6483a83ed05d23d2c06b8f5a80ff013c026807f212e3a94057844908da16f40258a15209902be7c481a71ed901fe027837f002e02bc00b804d009e032403f85bd0ae20dfc0818f6d0c3211242b38459142a04d4457825109fe38ac17b844e8193005c026804f00fe15c41f682e91f12112414786ab08b6283c780407f86fe116403f80af876e098c081407f9ece239450a83ed2041013e026801700fe013c05780c90196010c08440cb88ce117481e804301fd032623390090f9a157c376837f076e040c2be85bb1e8235d47bb8f7b1ef2))) (q (q (ReplayFast.packedGroup 6 0x6c750407f86be0062033c01b00ce0dc403f4067803602140338ea3003616c404181410d72111c0af80810036157c3d48ead12b23a92041c0830036024c2af40118522058407c83270021024e3d4902f1d4a3abc05787c880cf006c0038019011e000c03380b104e20954193826f05720adc019408f803601fa043c01920360d72042c01b01063a8c00d8ea90036103c7524083803602061b9807f8032406c003407d8c3216c42b48245031611ea03dc13504ce00ec26a4011807a02c40084067957e32048098ff90332060c4f88209073e020a008c07d0022019c076807a80fb0894197876880f70bac0b682171769019e53e836305d5018e004818f016a059202cc3310cb1013601781f904da068a020c5b90d72050406880d30406010402685f109fe09ac0d584510a860f8c34c81c109ad01360a08325089607ac1f140418b721ae406880d3040617b4135861d037100ee01f80b1001210140a6402f835e319a00ec03d0d6d006e020805900b6006c17281ed03e20d2412c81730562084a00dc0590186010402c80070036034c0d881990042007420f806301260322010c05100da331c01d401b80b2001c02880410036019c083401b800e008402c8051008216cc20f80d101a6080c12d8265033200ec02682df00da1a643508d43003a060439d87bf005e351c74b8ed71cca3b7400d8e88805f3b6c76a8ee3005e3982010c04100b216cc0038051009200ec1d384cb05ce44b434c8331083e034c101803f009a17a420386090c1a178c2b1842900424472033c1cb198e2bf406b406380a2331c57e803a80b3016c020800700a20164132806280b301440bb81f903fe0162031c1a300b30b7c20540418ffe018c02083710b76010c06180591da205fc76585a5072238448278e8480b30164031c041068e01041b880c300f6018c0218007209e406c033407b8b5a16a4776406780ce348c15f8e5c80cf348c72a4063803a010477485ad000e007404a819c80830104762805b008200740e1806307a63b42031c04100b30074763404180b6010440f80590326348c72f40598082016440f8197103e16bc0998d231cd1010602c804113a63b4c76e8ee1032641048258719140e3a1c7488c130826116c76f8d2305221f1c72f404180823b5c0998ed8808305e40318eef096a1f1477580d301a2080c1328261025e01040dc816d034e013473240638b5e209c3f1840f02120ee4820855f1d363bb47348ef120961bb4068871904c23a2c050829106f9013601e80b100120894026405980b200744618ee9201240340318e93007e04fc70b40638222207c7304059803a3b6c00e88c31daa3ba477387c10fa60164771812f1dca018c0728e1680b3157c376801d074a40fc67b83e91c2e398481b80a100a309843c4404d8132052c332404984ca2d52020c1fb0b8100ee0b682010cd10076020801d007e0b8c0f6857f124e200409d833102d9007602d80410102007402b8373000e406c39e807d00fe133c2648087013e016401d804901a603440cc81af04ca068c16e825904e232040aa892b009a08e409b82328093015c16c8ec3023a0272020c0410092203c0f78a130c2e098410940498082015c00e8007075601240338ec3003a016c049404180b60dcc0038051101e0f340f7804104ca040433281bb034a06d405c806b08d211bc0664051800e016c028815d00f6034c0688203035e09940d181bb00da06a203dc00700a2015c00e817900f602147da8f331f8202ec7dd4085803a021203dc15d198e01b40e7807b03a102161b9901b01090146003801d00b6015c04780d3036201440498ec2811f007402d8057011e06d403f8c4f095e024c1a28fb4813b3f0c0968fc681273b3c7668e85026e3b22047c01d06e6001c80d805703663b0c042c2d91d8a081472d406d85120b7c12c401d80b601b40918043003a133c30d820f07be04a41308397049607e200ec06d00ae030c12481bd00b60dcc00e901b075601240338085071a071472e408d865a068a042c1bd02aa16b42d483c907620f740a98fdf02863faa033c0431422019c12c8257051609940fc840902d9019e50880490086092402d808d00ce07e437382ea80cf010c1a7808503760cfc1ed8066811b284402480430246092402d80b900420cfc04281f905d609940b8408585160234385843d054d01261b980238b762bca00ec02302f206f403681230086015c1248049003a0214047825904ae09fc06c826503f211140dd816d0cca01ac11f842f045a1822042c17900da048c02b8049003a010c14481e108e211ac11d809c8093008c0bc81bd00da059c061824900b601240428a05011f0bac1ac808e810b012403f84c5010e154c021812304920d4c876809304b20cc40424093809201fc26280870aa60d4c876804302460924196808583be024c1914023841e09940e38353037605e403681670246010c02b80c300b6008c12c82890662021400e4023841e09940e38353037605e403681670086048c02d80570656029400e81e108e211ac11d825d00ce0f2c2178023070902961078265038e0cb40368353037605e40b381230086030c02d8049010b01fc26280870aa60294533866500d602141e389fe814b1314021824902e6067c0308093845a024a047c2eb04ca05f2036c05b00ae0dcc003901b00da) (ReplayFast.packedGroup 6 0x2c402780110531007e005803b0032096419382550006001403d82a506a6007c02982c50ff1007600e8069003100761b0825504ae007400c400b807600a4005827f00d20952014c0050aca01d412c82570512019c01481d480cf002403a8161010e019c1b7808900fe3d32044c08b010d01d6043803b00ea0224045c00900ce0dcc7634089801200ec03a808700ce0dbc7a6801100ff01fc7ac4075800a0b6c167807502d9021e1b980851d3901ee03d8255003b007415982b1003d0076195825f02da0c1400e407b8162000c002830300d20e2414e816c80d30ae415b801e80c70c3400e404f80060014027405180121f8a027c3310666026201dc03b0031012e0048108807700ec001800501622ed404c804b06c2013c08580890165013e0258361000600ec00280b10132052c5da8373010a096414c836f1d3a0024008404b800600ec00280b10132052c0258257163605b4093830b0039012e001803b000a02c404c85650096158c168810b009e007410385e70c0900ee2b2804b06e6021400283710ac6021c028836106b22c6c11382e700f601a4103803b009e046c2f38147012e180a01dc08706e602142b2804b06c2089c01d8b1b000a04a40314069810e0dcc042856500960d84113803b01622c6c002806921ba141c031c10b00c603c400f81bf04390146043856500960dcc0428051044e05b4168812707760072028c2170031012602880490345021e1988194810b158c04f408385521c7407583410e9501fe004899a80fb00242af407583d2102201ec2b9057a05d2011c0232119002e1a8800b04fe03b4070877d01b5002601e85a31006006401e8075007a087c004807d007a020c2d5807e810701f401e8e510b4a40e4725407f8b4e40e472940098d360b6c171821f00120214058805304fe03b4160803280fb01f401e807f0b46249203fc2e5007901f604e803c808b01142cd8442808b110c22285d10089011e22a8481140605ec456403d80fe006c047807f0036022c06f812b007a15f400c806f0b463d3c7158009022e021c2cb8c4f0c323d9c058807d13be08447b7845d008d01f6311844901060e2c22784ff00f9020e45880ab107100f601e807f0116006c06f8019012a3d740418e2a812b00f403f801b003216bc71380831e9900f603f817906fe006c08185af0079022e045803d00fd022e03f801b0b5a3aba03fc00700fe022c1ce80168117022c3ed807e811701fc0458007073a023e2d78e9e811701fc04582d9018e15d41ce8094811701fc047808a813f1dd400a408f8aea1dd400a83732036005a045c07f011610642ba808f012b30ec00a408f8aea393c2d18283011e05ac846408f8aea0c1c7238e490702061409e83c51c99022e2bc808b0eea001a045c5790b4640cc00a407f9d6201fc2d78eb480ff3ac403f85ad1d8210c401186de80ff3adc75885ad049238f404a85ad0b523ec4061801880fb1af42f540478afa186403e88b9015620ea011c023008e006c75240478046006c2b88563008e38d480d8018808f008c2b980470ac6006c03f4087803616bc2d68f5d01be3d92023c0230036023c2b985690aea1174043809f074a2efc223804702060c740a0808a808f027c08a87872096021c22e8023003615cc2b48575003201d4023821f014207dc23640a18036246474689b50205027e0438023003615a404f809d0ad2008c043809f003600647c080750b563da204fc01b1ea6027c00d85ad1f01027e00d80df1ea616bc7b440878046006c2b985690ac6021c1c1409d82b20062011c0ad0046027404f85ad1336029204fc09d004602b4057809f011e15c42ba8ebf014215a42ba8eb8814311742ba811516921e1c2d4904b086e111c050409f8ae215a42ba8fb31f5e0bf42d48fb11262027a057c0ad004602742b885690aea02bc0db8fb305fa3eba057c5751d6a15d474e809d015a15a42ba80af1d7203ec75d40af811e15a42ba8040804715cc2ba80231d6502b62b985751d6502962b885751d7d027e22e905d0229008e01185751d62023c03a805b0031008e047809d014a008c2ba856100b63a340258f3a804715d401181d700b63cea011c4b70ae215a42ba809f074a24bc7c887e121423ec478482e10045029604e85710ad215d47d18fa11f1e117422c8e9103ae3e9423287a320260452050c1411d75027e7d683d91f5d02762ba8eb6811f15cc2b885690aea158c047809394063adc2b180931f2e3e747cd809d02f6027c3d087c1087212bc0508f8d079a38e2050c5a90b5e3e640878f92813f1efc5e98f3d04b6083a049c0931d71027633182ef17ba0632049c9bf1d7d02467cf8f951f4e1cfc7374089848e0242042c1e5008e1a6c0f9831480471dac81c82cf042500462b88067003605e400c8011020602147a783710045004600d80190ae2019c008803d010b0794023869b03e60b6c0b682810ce6196201ec01b1d3d00461db801b0032004470681e50d360b6c02381f302da07dc10f8459007a02c402990370ed2122c07683f9075e0222008c067010a006c7a68e2700ce006c7a980190ae2004484680ff033227c400f8a31059a28ac1b540119ea6006420b87e31dea0044790408580ce0212011c0231e9d021600d8ea500320dcc80d90991c4d020e007836f223a10ac35440678036006440f80670103)) (q (ReplayFast.packedGroup 6 0x3b0400282e715e23af450180130012001c00780028027007c025801d095e39643f68e82800b006c0028e8f0e823aea005c01100363b0400580511d1d00360178011005e004c011801b00fa1ea400a8a0700863a3c0038021027e00347414015800200bc00d80288027000400d801100520f4a008c00100363ada006c01d0013001c0408001002a3aca002c05b1d79000600280010032006c00680091d6a16ec02a8eb9004e06b40124009801a0004002801900360022006c0570002001400c801b1d650006000828704fa0034008821503120412008c011001b00041438575084a0b2c018800d05ea005c009822318ca00cc051400d801a0004143827d0152095a006c57500020a1c13e8265059610941428104800315d43b28255064e0e6c00b8001001a098401b8353006a08840dd819102de18ba01bc765002e15d40d0862502d900ce0198310806b0b746c14005800a001a019c057021a00e2018c33902ad00be00c80051c1900260048e58805b006c741400380064472011c01b1d6900561ce801480430dc439e80068027004c00b40118392005a005d12d0b660b9c57782af00160a7c34c400b805e331c578801b099612bc2d9802d15de44b415783cf007e034c00580110fde2b34036802102da035c1d98a1d049a024c1a58bb50195004606985b3005a2bc4663801b225a0a1485c803b0045002e0698cc7003616cc577912d055e0f3c03c823500160ecc008834a805f16cc0b4402d85ce03a426880450d39007622f801c80230f44008400980120812015c0090721009e0048292804b002481f401f8012415200ec00915d90046004902c801701e40248e3a800b406c001c00306e60214005801b000a06bc01e8791005e1e24019805d00c2115450182bb10ba21444508877116613cc24c8082800b0dbc2b283710ac6009400e8005066a00d42938030800b002c00d8373010a007472c836f003e00440bd8481004a3a0c4378005115201dc039888310760cc444880bf10a600b4015889d02ea05cc0738061115a0dd44514005803e00741b7800306e211fc0028407145e017a002c36f06e2007423f8373003e004424080850016006c0bd886f004a3a0c00285650a3e22dc020832b112202fc07a8852803b009411280b1004a013c037836f003e0dcc042800b003600440bd848100a6220a008c025003e000c002801d0162009c04c814b0021009e00e822500490076012801d00ea43f200ec00b00360dcc0428025003e3a0c00e802706de15941b88563006a00c61b48406804f0dcc1b780050aca0dc42a180f5108a009c018833310c603044418b4b00822212018c37306de158c0e68336804f0cbc1958863017e21f200ec36f06e6159400f80250ac6007419586590cbe127c1aa847c803b002c00d801f06e6021474180251cb215944018eb104160074013802980b6280a00ec31706e600142b283710ac632fc22a8029006e19b441284510a8213dc35d84ff02b600c4335823d09ce007442f8855024a229201bc5630cad00a61b9836f1235009e1b980850016006c00f8e831d6e0dbc759837306de15941b8856308be22b4200860d06aa101a012c00b03f242fc0d1401f8aca002c401801b06e6021400280bd0052007c026810503f2068c0238037036205dc17683e5061a19e422a8a0300ca220444a887b116600ac18c822b030e214200fc0290aca158c00f80250292054419a80670c19009602c80250052007c2b28563004e096403a860c804f0d3c2b28563004e183202cc029003e293c14480e2804b002c00d8373010a00a400f8e5906de00142b283710ac600940718331065600d43028421080e147c020888510e201c441e40358aca158c30640258052000c01280ef093a00d2012ca4f0016006c1b980851cb20dbc002856506e2158c23d851d004a010403a835480831a7c09084e6804b22ac43880731079007e058814f009e038c00f84a1004900a60018005005202c40798037801607e40d1806302ed00a601b800b06e600141b8856300520164026810503f2068c02381b102ee0c340208139072a01aa02cc36f0aca0dc42b182970cbe183430283550819011e00581f90e1a068a020c029006e002c00d8373010a00141b88041009a07e40d18177061a011a020c5650ac60a5c32f83370c1a05240344029806e002c00d8373010a39642b28803000a0dc42b183e500ea068c1a9833500b20a5c32f84790082048403484e70c0622ac438802900e619ac41e80b90592034c876404186e600141b8813509aa04a408c40378aca010403a80370d3d0106005836f0aca0dc42b1804101ee18344068697080e0c241aa8411034501d62b2800b10060dcc04283e5011900de01b804186de15941b8856301ee183428f8406806f12bc1b88373010a159400588030036000c1b7856307ca068c34c8059052e066c27d865f02c6116c05c82cd006e06c43858041012200243774047823e011a033c36f000a0dc4033406986de00141b8847900cf101c2a68423083a114a029c37306de12040bd883b112208bc053831f0e9e1c12023c4e7005100ee1b9836f008d00a61b98a0308aa22ba00fc37300060dbc002809b01c6148c23d401d911a2194060884680230dcc001836f000a158c05880530132013c0e6400b80120dcc042836f010e002c00e801f0032) (ReplayFast.packedGroup 1 0x802f073a001a000c02f001a0004008802300363b042df80d500860fc41d58009005600b2000c02f001a000400580110036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27503 : (runProg 6 (evenMask 217) (s27503,get4 s27503 0) p27503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h57 h70 h73 h74 h89 h98 h114 h119 h121 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s27503 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,Z5143,Z1139,Z1139⟩,⟨(R u119 Z2020 119),(R Z5751 u127 127),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 Z2832 119),Z6688,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z331,Z4396,Z331,Z331⟩,⟨(R u89 Z1390 89),Z5313,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2239,(R Z5870 u127 127),Z2239,Z2239⟩,⟨Z3105,(R (R (R Z7174 u10 10) u18 18) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z628,Z4779,Z628,Z628⟩,⟨(R u32 Z1535 32),(R Z5417 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R (R Z6202 u10 10) u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3386,(R Z7319 u18 18),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4972,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5599,Z1770,Z1770⟩,⟨Z2646,(R Z6398 u18 18),Z2646,Z2646⟩,⟨Z3639,(R Z7556 u18 18),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,⟨(R u119 Z1192 119),(R Z5192 u127 127),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2064 112),(R Z5778 u127 127),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2892,(R (R (R Z6763 u4 4) u10 10) u74 74),Z2892,Z2892⟩⟩,⟨⟨Z351,Z4596,Z351,Z351⟩,⟨(R u32 Z1420 32),Z5344,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2275 112),(R Z5978 u4 4),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R (R Z7206 u10 10) u18 18) u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z670 u73 73),Z4862,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1578 32),Z5459,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2431 112),Z6257,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R Z7399 u18 18),Z3437,Z3437⟩⟩,⟨⟨Z1016,Z5014,Z1016,Z1016⟩,⟨(R u34 Z1819 34),(R Z5637 u127 127),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2680 u114 114),Z6448,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3697,Z7606,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4056,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u96 Z1232 96),Z5239,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z5814,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z6824 u4 4),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z519,(R Z4720 u127 127),Z519,Z519⟩,⟨(R u96 Z1458 96),Z5371,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2327,(R (R Z6102 u10 10) u74 74),Z2327,Z2327⟩,⟨Z3201,(R (R Z7226 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨Z746,Z4913,Z746,Z746⟩,⟨(R u32 Z1633 32),(R Z5498 u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),Z6302,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3503,(R Z7494 u18 18),Z3503,Z3503⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5064,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5695,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2725 113),Z6576,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3765,Z7659,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4196,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u89 Z1335 89),Z5266,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2205,Z5853,Z2205,Z2205⟩,⟨Z3052,(R (R Z7046 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z562 u73 73),(R Z4750 u127 127),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1508,Z5394,Z1508,Z1508⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7271 u10 10) u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4942,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5544,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2511 113),(R Z6351 u18 18),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3533,(R Z7534 u18 18),Z3533,Z3533⟩⟩,⟨⟨(R Z1117 u18 18),Z5100,(R Z1117 u18 18),(R Z1117 u18 18)⟩,⟨(R u70 Z1960 70),Z5727,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2770,Z6624,Z2770,Z2770⟩,⟨Z3830,Z7802,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z5147 u127 127),Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z5758,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u119 Z2837 119) u127 127),(R (R (R Z6748 u4 4) u10 10) u74 74),(R (R u119 Z2837 119) u127 127),(R (R u119 Z2837 119) u127 127)⟩⟩,⟨⟨Z335,Z4436,Z335,Z335⟩,⟨(R u89 Z1398 89),(R Z5326 u127 127),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u48 Z2243 48),Z5903,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3114,(R (R Z7185 u10 10) u74 74),Z3114,Z3114⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4789,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1549 96),Z5423,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R (R Z6208 u10 10) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7331,Z3394,Z3394⟩⟩,⟨⟨Z970,Z4982,Z970,Z970⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5609,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6413,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3649,(R Z7565 u18 18),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z177,Z3886,Z177,Z177⟩,⟨Z1201,Z5205,Z1201,Z1201⟩,⟨(R u112 Z2071 112),(R Z5785 u127 127),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2962,(R (R Z6797 u4 4) u18 18),Z2962,Z2962⟩⟩,⟨⟨(R (R Z375 u4 4) u6 6),Z4628,(R (R Z375 u4 4) u6 6),(R (R Z375 u4 4) u6 6)⟩,⟨(R u32 Z1430 32),Z5353,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2285 112),(R Z5996 u4 4),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3168,(R (R (R Z7210 u10 10) u18 18) u74 74),Z3168,Z3168⟩⟩,⟨⟨(R u70 Z706 70),Z4896,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u32 Z1582 32),(R Z5472 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2456 48),Z6269,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3446,(R Z7406 u18 18),Z3446,Z3446⟩⟩,⟨⟨Z1025,(R Z5028 u127 127),Z1025,Z1025⟩,⟨(R Z1843 u4 4),Z5658,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2688 49),Z6464,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3704,Z7616,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z5252,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u34 Z2144 34),Z5823,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3006,(R Z6857 u4 4),Z3006,Z3006⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4735,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1487 u25 25),Z5375,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨Z2334,(R Z6113 u18 18),Z2334,Z2334⟩,⟨Z3208,(R (R Z7232 u10 10) u74 74),Z3208,Z3208⟩⟩,⟨⟨Z762,Z4919,Z762,Z762⟩,⟨(R u32 Z1638 32),Z5506,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2476 112),Z6318,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R Z7499 u18 18),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5068,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1919,Z5702,Z1919,Z1919⟩,⟨Z2749,Z6584,Z2749,Z2749⟩,⟨Z3773,Z7665,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z4216,(R u70 (R Z296 u66 66) 70),(R u70 (R Z296 u66 66) 70)⟩,⟨(R u89 Z1342 89),Z5280,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2218,Z5857,Z2218,Z2218⟩,⟨Z3078,(R (R Z7052 u10 10) u74 74),Z3078,Z3078⟩⟩,⟨⟨(R Z590 u4 4),Z4760,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1512,(R Z5402 u127 127),Z1512,Z1512⟩,⟨(R u48 Z2352 48),Z6165,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3320,(R (R Z7277 u10 10) u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4946,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5557,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6365 u18 18),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3572,(R Z7540 u18 18),Z3572,Z3572⟩⟩,⟨⟨(R u70 Z1124 70),Z5116,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z2780,Z6632,Z2780,Z2780⟩,⟨Z3847,Z7817,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1177,Z5173,Z1177,Z1177⟩,⟨(R u48 Z2041 48),Z5764,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2862 u55 55),(R (R (R Z6752 u4 4) u10 10) u74 74),(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z343,Z4492,Z343,Z343⟩,⟨(R u89 Z1402 89),Z5331,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u48 Z2254 48),Z5951,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3130 u57 57),(R (R Z7194 u10 10) u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z653,Z4807,Z653,Z653⟩,⟨(R u96 Z1559 96),(R Z5430 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R (R Z6221 u10 10) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,Z7342,Z3424,Z3424⟩⟩,⟨⟨(R Z984 u81 81),Z4995,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1800,Z5617,Z1800,Z1800⟩,⟨Z2671,Z6418,Z2671,Z2671⟩,⟨Z3665,Z7577,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z187,Z3992,Z187,Z187⟩,⟨(R u32 Z1210 32),Z5217,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6801 u4 4) u18 18),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u70 Z380 70),Z4660,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u96 Z1444 96),Z5357,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2305,(R Z6004 u4 4),Z2305,Z2305⟩,⟨Z3180,(R (R Z7215 u10 10) u74 74),Z3180,Z3180⟩⟩,⟨⟨Z735,(R Z4903 u127 127),Z735,Z735⟩,⟨(R u96 Z1603 96),Z5478,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2461 48),Z6288,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3455,Z7422,Z3455,Z3455⟩⟩,⟨⟨Z1031,Z5052,Z1031,Z1031⟩,⟨(R Z1866 u98 98),Z5678,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6476,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3756,Z7626,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4096,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u96 Z1247 96),Z5258,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2184 u74 74) u98 98),Z5832,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3034,(R Z6862 u4 4),Z3034,Z3034⟩⟩,⟨⟨Z548,Z4740,Z548,Z548⟩,⟨(R u89 Z1498 89),(R Z5381 u127 127),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2340,Z6122,Z2340,Z2340⟩,⟨(R Z3233 u55 55),(R (R Z7237 u10 10) u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z769,Z4923,Z769,Z769⟩,⟨(R u96 Z1644 96),Z5514,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2480 112),Z6330,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3519,(R Z7505 u18 18),Z3519,Z3519⟩⟩,⟨⟨(R Z1090 u81 81),(R Z5072 u127 127),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1924,(R Z5707 u127 127),Z1924,Z1924⟩,⟨(R Z2756 u50 50),Z6598,(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3799,Z7681,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z308,Z4236,Z308,Z308⟩,⟨Z1360,Z5298,Z1360,Z1360⟩,⟨Z2228,(R Z5862 u127 127),Z2228,Z2228⟩,⟨Z3086,Z7112,Z3086,Z3086⟩⟩,⟨⟨Z611,Z4769,Z611,Z611⟩,⟨(R u32 Z1521 32),Z5408,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6178 u10 10) u18 18) u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3331,(R (R Z7292 u10 10) u74 74),Z3331,Z3331⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4957,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5581,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6370 u18 18),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3614,(R Z7545 u18 18),Z3614,Z3614⟩⟩,⟨⟨Z1128,Z5122,Z1128,Z1128⟩,⟨(R Z1998 u55 55),Z5743,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2785 u114 114),Z6652,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,Z5185,Z1186,Z1186⟩,⟨(R u48 Z2048 48),Z5774,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2867 119),(R (R (R Z6758 u4 4) u10 10) u74 74),(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z347,Z4556,Z347,Z347⟩,⟨Z1411,Z5337,Z1411,Z1411⟩,⟨(R u48 Z2261 48),(R Z5968 u4 4),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3153 u121 121) u127 127),(R (R Z7200 u10 10) u74 74),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨(R Z665 u73 73),(R Z4848 u127 127),(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1574 32),Z5448,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2409 48),(R (R Z6232 u10 10) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3432,Z7375,Z3432,Z3432⟩⟩,⟨⟨Z989,Z5006,Z989,Z989⟩,⟨Z1814,(R Z5624 u127 127),Z1814,Z1814⟩,⟨(R Z2675 u114 114),Z6429,(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3675,Z7600,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4024,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1218 32),Z5229,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5809,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2991,(R Z6809 u4 4),Z2991,Z2991⟩⟩,⟨⟨(R u70 Z392 70),Z4680,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u96 Z1451 96),Z5363,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,(R Z6020 u4 4),Z2314,Z2314⟩,⟨Z3189,(R (R Z7221 u10 10) u74 74),Z3189,Z3189⟩⟩,⟨⟨Z739,Z4907,Z739,Z739⟩,⟨(R u32 Z1628 32),(R Z5493 u127 127),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2466 48),(R Z6294 u18 18),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3467,Z7482,Z3467,Z3467⟩⟩,⟨⟨Z1040,Z5058,Z1040,Z1040⟩,⟨Z1873,Z5684,Z1873,Z1873⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6569,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3761,Z7654,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4124,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5262,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z5842 u127 127),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3047 u121 121) u127 127),(R (R Z7040 u10 10) u74 74),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z558,Z4746,Z558,Z558⟩,⟨Z1502,Z5385,Z1502,Z1502⟩,⟨Z2344,Z6137,Z2344,Z2344⟩,⟨Z3264,(R (R Z7264 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨Z774,Z4932,Z774,Z774⟩,⟨(R u96 Z1648 96),Z5540,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2484 112),Z6346,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3525,(R Z7510 u18 18),Z3525,Z3525⟩⟩,⟨⟨Z1095,Z5091,Z1095,Z1095⟩,⟨Z1953,Z5714,Z1953,Z1953⟩,⟨Z2763,Z6609,Z2763,Z2763⟩,⟨Z3826,Z7773,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4332,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1380,(R Z5306 u127 127),Z1380,Z1380⟩,⟨Z2234,Z5866,Z2234,Z2234⟩,⟨Z3100,Z7140,Z3100,Z3100⟩⟩,⟨⟨(R Z617 u74 74),Z4775,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5413,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R (R Z6185 u10 10) u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3339,(R Z7312 u18 18),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4961,Z936,Z936⟩,⟨(R u34 (R u2 Z1727 2) 34),(R Z5586 u127 127),(R u34 (R u2 Z1727 2) 34),(R u34 (R u2 Z1727 2) 34)⟩,⟨(R u113 Z2616 113),(R Z6380 u18 18),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3618,(R Z7550 u18 18),Z3618,Z3618⟩⟩,⟨⟨(R u70 Z1133 70),Z5138,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R u119 Z2013 119),Z5747,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2819 119),Z6672,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1140 70),Z5144,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u119 Z2022 119),Z5753,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R u119 Z2834 119) u127 127),Z6704,(R (R u119 Z2834 119) u127 127),(R (R u119 Z2834 119) u127 127)⟩⟩,⟨⟨Z332,Z4400,Z332,Z332⟩,⟨Z1394,Z5317,Z1394,Z1394⟩,⟨Z2240,(R Z5871 u127 127),Z2240,Z2240⟩,⟨Z3107,(R (R Z7175 u10 10) u74 74),Z3107,Z3107⟩⟩,⟨⟨Z634,Z4780,Z634,Z634⟩,⟨(R u96 Z1546 96),Z5418,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R (R Z6204 u10 10) u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,Z7323,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4973,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5601,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2647,(R Z6400 u18 18),Z2647,Z2647⟩,⟨Z3644,(R Z7558 u18 18),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z174,Z3883,Z174,Z174⟩,⟨(R u119 Z1193 119),Z5197,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2065 112),Z5779,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2946,(R (R Z6765 u4 4) u18 18),Z2946,Z2946⟩⟩,⟨⟨Z352,Z4600,Z352,Z352⟩,⟨(R u32 Z1424 32),Z5345,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2279 112),(R Z5980 u4 4),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R (R (R Z7207 u10 10) u18 18) u74 74),Z3163,Z3163⟩⟩,⟨⟨(R Z695 u6 6),Z4865,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u32 Z1579 32),Z5464,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2432 112),Z6260,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,(R Z7402 u18 18),Z3439,Z3439⟩⟩,⟨⟨Z1017,(R Z5020 u127 127),Z1017,Z1017⟩,⟨(R u34 Z1820 34),Z5643,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2681,Z6458,Z2681,Z2681⟩,⟨Z3699,Z7610,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4064,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u96 Z1235 96),Z5240,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z5815 u127 127),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2998 u114 114),(R Z6828 u4 4),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z522,(R Z4732 u127 127),Z522,Z522⟩,⟨Z1466,(R Z5372 u127 127),Z1466,Z1466⟩,⟨Z2328,Z6108,Z2328,Z2328⟩,⟨Z3202,(R (R Z7229 u10 10) u74 74),Z3202,Z3202⟩⟩,⟨⟨Z747,Z4915,Z747,Z747⟩,⟨(R u32 Z1634 32),Z5499,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2473 112),Z6304,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3505,(R Z7495 u18 18),Z3505,Z3505⟩⟩,⟨⟨(R Z1064 u17 17),Z5065,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5696,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2726 113),Z6577,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3767,Z7661,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4200,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u89 Z1337 89),(R Z5267 u127 127),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2209,Z5854,Z2209,Z2209⟩,⟨Z3054,(R (R Z7047 u10 10) u74 74),Z3054,Z3054⟩⟩,⟨⟨(R Z564 u73 73),Z4751,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u89 Z1509 89),(R Z5396 u127 127),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2349 48),Z6149,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7272 u10 10) u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4943,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5547,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2513 113),(R Z6352 u18 18),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,(R Z7537 u18 18),Z3536,Z3536⟩⟩,⟨⟨(R Z1119 u6 6),Z5104,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u70 Z1966 70),Z5733,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨Z2774,Z6625,Z2774,Z2774⟩,⟨Z3831,Z7807,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3869,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1151,Z5160,Z1151,Z1151⟩,⟨(R u48 Z2035 48),Z5759,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R u119 Z2838 119) u127 127),(R (R (R Z6749 u4 4) u10 10) u74 74),(R (R u119 Z2838 119) u127 127),(R (R u119 Z2838 119) u127 127)⟩⟩,⟨⟨Z340,Z4444,Z340,Z340⟩,⟨(R u89 Z1399 89),Z5327,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2247 48),Z5922,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R (R Z7187 u10 10) u74 74),Z3115,Z3115⟩⟩,⟨⟨Z647,Z4793,Z647,Z647⟩,⟨(R u96 Z1556 96),Z5424,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R (R Z6212 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3395,Z7334,Z3395,Z3395⟩⟩,⟨⟨Z972,Z4984,Z972,Z972⟩,⟨Z1796,Z5610,Z1796,Z1796⟩,⟨(R (R Z2652 u50 50) u51 51),Z6414,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3651,(R Z7566 u18 18),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,⟨(R u32 Z1203 32),Z5211,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),Z5786,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6798 u4 4) u18 18),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z377 u6 6),Z4632,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u32 Z1431 32),Z5354,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2286 112),(R Z5998 u4 4),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3175,(R (R (R Z7212 u10 10) u18 18) u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z717 70),(R Z4897 u127 127),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u96 Z1599 96),Z5473,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),Z6270,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3451,(R Z7410 u18 18),Z3451,Z3451⟩⟩,⟨⟨Z1027,Z5029,Z1027,Z1027⟩,⟨Z1854,Z5668,Z1854,Z1854⟩,⟨(R u49 Z2698 49),Z6468,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3706,Z7617,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4084,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1242 96),Z5253,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,Z5825,Z2165,Z2165⟩,⟨Z3009,(R Z6858 u4 4),Z3009,Z3009⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4736,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1489 u25 25),Z5376,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2337,(R Z6114 u18 18),Z2337,Z2337⟩,⟨Z3210,(R (R Z7233 u10 10) u74 74),Z3210,Z3210⟩⟩,⟨⟨Z764,(R Z4920 u127 127),Z764,Z764⟩,⟨(R u32 Z1639 32),(R Z5508 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2477 112),Z6320,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R Z7500 u18 18),Z3512,Z3512⟩⟩,⟨⟨Z1070,Z5069,Z1070,Z1070⟩,⟨Z1920,Z5703,Z1920,Z1920⟩,⟨Z2750,Z6592,Z2750,Z2750⟩,⟨Z3774,Z7666,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z4220,(R u70 (R Z298 u66 66) 70),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1348,(R Z5284 u127 127),Z1348,Z1348⟩,⟨Z2219,Z5858,Z2219,Z2219⟩,⟨Z3080,Z7066,Z3080,Z3080⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4762,(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,⟨Z1516,Z5404,Z1516,Z1516⟩,⟨(R u48 Z2359 48),Z6166,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,(R (R Z7284 u10 10) u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4951 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5573,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2603 113),(R Z6366 u18 18),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,(R Z7541 u18 18),Z3589,Z3589⟩⟩,⟨⟨Z1125,Z5117,Z1125,Z1125⟩,⟨Z1984,Z5739,Z1984,Z1984⟩,⟨(R Z2781 u114 114),Z6633,(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3848,Z7836,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1178 119),Z5178,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u48 Z2044 48),Z5765,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2864 u55 55),(R (R (R Z6755 u4 4) u10 10) u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z344,(R Z4512 u127 127),Z344,Z344⟩,⟨Z1403,Z5332,Z1403,Z1403⟩,⟨(R u48 Z2255 48),(R Z5960 u4 4),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,(R (R Z7195 u10 10) u74 74),Z3141,Z3141⟩⟩,⟨⟨Z654,Z4818,Z654,Z654⟩,⟨(R u96 Z1560 96),Z5433,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),(R (R Z6224 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,Z7368,Z3427,Z3427⟩⟩,⟨⟨(R Z985 u81 81),(R Z5001 u127 127),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1809,Z5618,Z1809,Z1809⟩,⟨Z2672,Z6420,Z2672,Z2672⟩,⟨Z3668,Z7597,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3996,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1212 32),Z5224,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2084,Z5805,Z2084,Z2084⟩,⟨Z2984,(R (R Z6803 u4 4) u18 18),Z2984,Z2984⟩⟩,⟨⟨(R u70 Z382 70),Z4664,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u96 Z1445 96),Z5359,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2309,(R Z6008 u4 4),Z2309,Z2309⟩,⟨Z3181,(R (R Z7218 u10 10) u74 74),Z3181,Z3181⟩⟩,⟨⟨Z736,Z4904,Z736,Z736⟩,⟨(R u96 Z1604 96),(R Z5480 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2462 48),Z6290,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3456,Z7425,Z3456,Z3456⟩⟩,⟨⟨Z1035,(R Z5053 u127 127),Z1035,Z1035⟩,⟨Z1869,(R Z5679 u127 127),Z1869,Z1869⟩,⟨(R u113 Z2712 113),Z6484,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3758,Z7632,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4100,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u89 Z1281 89),Z5259,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2185 u74 74),(R Z5834 u127 127),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3035,(R Z6877 u4 4),Z3035,Z3035⟩⟩,⟨⟨Z555,Z4742,Z555,Z555⟩,⟨(R u89 Z1499 89),Z5382,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2341,Z6124,Z2341,Z2341⟩,⟨Z3234,(R (R Z7257 u10 10) u74 74),Z3234,Z3234⟩⟩,⟨⟨Z771,Z4926,Z771,Z771⟩,⟨(R u96 Z1645 96),Z5526,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2481 112),Z6332,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3521,(R Z7506 u18 18),Z3521,Z3521⟩⟩,⟨⟨(R Z1091 u81 81),Z5077,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u34 Z1929 34),Z5711,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R Z2757 u50 50),Z6600,(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3810,Z7686,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z309,(R Z4252 u127 127),Z309,Z309⟩,⟨Z1369,Z5303,Z1369,Z1369⟩,⟨Z2229,Z5863,Z2229,Z2229⟩,⟨Z3087,Z7113,Z3087,Z3087⟩⟩,⟨⟨(R Z612 u74 74),Z4770,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1522 32),Z5409,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R (R Z6182 u10 10) u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3333,(R Z7307 u18 18),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4958,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6372 u18 18),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3615,(R Z7546 u18 18),Z3615,Z3615⟩⟩,⟨⟨(R u70 Z1129 70),Z5127,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R Z2002 u55 55),Z5744,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2786 u114 114),Z6656,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u119 Z1187 119),(R Z5186 u127 127),(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2050 48),Z5775,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2869 119),(R (R (R Z6759 u4 4) u10 10) u74 74),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z348,Z4564,Z348,Z348⟩,⟨Z1413,(R Z5339 u127 127),Z1413,Z1413⟩,⟨(R u112 Z2269 112),(R Z5970 u4 4),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3154 u121 121) u127 127),(R (R Z7201 u10 10) u74 74),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨(R Z666 u73 73),Z4854,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1575 32),(R Z5453 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z6244,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3433,Z7376,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z5007,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨Z1815,Z5625,Z1815,Z1815⟩,⟨(R Z2676 u114 114),Z6432,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3684,Z7602,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4028,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1219 32),Z5230,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5810 u127 127),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6810 u4 4),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z404,(R Z4692 u127 127),Z404,Z404⟩,⟨(R u96 Z1452 96),Z5368,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R Z6024 u4 4),Z2315,Z2315⟩,⟨Z3190,(R (R Z7222 u10 10) u74 74),Z3190,Z3190⟩⟩,⟨⟨Z740,Z4910,Z740,Z740⟩,⟨(R u32 Z1629 32),Z5495,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2467 48),(R Z6296 u18 18),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3498,(R Z7489 u18 18),Z3498,Z3498⟩⟩,⟨⟨Z1041,Z5059,Z1041,Z1041⟩,⟨Z1879,(R Z5692 u127 127),Z1879,Z1879⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6570,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3762,Z7655,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z4148,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1307,Z5263,Z1307,Z1307⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨(R (R Z3048 u121 121) u127 127),(R (R Z7041 u10 10) u74 74),(R (R Z3048 u121 121) u127 127),(R (R Z3048 u121 121) u127 127)⟩⟩,⟨⟨(R Z559 u73 73),Z4747,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u89 Z1503 89),(R Z5389 u127 127),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2345,Z6138,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7265 u10 10) u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z775,Z4935,Z775,Z775⟩,⟨(R u96 Z1649 96),(R Z5541 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2485 112),Z6348,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3528,(R Z7511 u18 18),Z3528,Z3528⟩⟩,⟨⟨Z1099,Z5093,Z1099,Z1099⟩,⟨(R u70 Z1954 70),Z5720,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2764,Z6610,Z2764,Z2764⟩,⟨Z3827,Z7774,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4344,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1381 u25 25),Z5308,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2236,(R Z5867 u127 127),Z2236,Z2236⟩,⟨Z3101,Z7142,Z3101,Z3101⟩⟩,⟨⟨Z618,Z4776,Z618,Z618⟩,⟨(R u32 Z1532 32),(R Z5414 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R (R Z6186 u10 10) u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3341,(R Z7313 u18 18),Z3341,Z3341⟩⟩,⟨⟨Z941,Z4969,Z941,Z941⟩,⟨(R u34 (R u2 Z1730 2) 34),Z5589,(R u34 (R u2 Z1730 2) 34),(R u34 (R u2 Z1730 2) 34)⟩,⟨(R u113 Z2617 113),(R Z6381 u18 18),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3619,(R Z7551 u18 18),Z3619,Z3619⟩⟩,⟨⟨Z1134,Z5139,Z1134,Z1134⟩,⟨(R u119 Z2015 119),Z5748,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2820 119),Z6680,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u70 Z1141 70),Z5145,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u119 Z2023 119),Z5754,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R u119 Z2835 119) u127 127),Z6712,(R (R u119 Z2835 119) u127 127),(R (R u119 Z2835 119) u127 127)⟩⟩,⟨⟨Z333,Z4404,Z333,Z333⟩,⟨Z1395,Z5318,Z1395,Z1395⟩,⟨Z2241,(R Z5872 u127 127),Z2241,Z2241⟩,⟨Z3108,(R (R Z7176 u10 10) u74 74),Z3108,Z3108⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4781,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1547 96),Z5421,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R (R Z6205 u10 10) u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,Z7325,Z3392,Z3392⟩⟩,⟨⟨Z967,Z4974,Z967,Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5603,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2648,Z6402,Z2648,Z2648⟩,⟨Z3645,(R Z7559 u18 18),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z175,Z3884,Z175,Z175⟩,⟨(R u119 Z1194 119),Z5199,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2067 112),Z5780,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2958,(R (R Z6793 u4 4) u18 18),Z2958,Z2958⟩⟩,⟨⟨Z353,Z4604,Z353,Z353⟩,⟨(R u32 Z1425 32),Z5346,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2280 112),(R Z5982 u4 4),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,(R (R (R Z7208 u10 10) u18 18) u74 74),Z3166,Z3166⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z4875 u127 127),(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1580 32),Z5465,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2434 112),Z6262,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3443,(R Z7403 u18 18),Z3443,Z3443⟩⟩,⟨⟨Z1018,Z5021,Z1018,Z1018⟩,⟨(R u34 Z1821 34),(R Z5649 u127 127),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2686 49),Z6460,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3701,Z7611,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4068,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),Z5242,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z5816 u127 127),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2999,(R Z6848 u4 4),Z2999,Z2999⟩⟩,⟨⟨Z531,Z4733,Z531,Z531⟩,⟨Z1476,Z5373,Z1476,Z1476⟩,⟨Z2332,Z6110,Z2332,Z2332⟩,⟨Z3206,(R (R Z7230 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨Z748,Z4916,Z748,Z748⟩,⟨(R u32 Z1636 32),Z5503,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2474 112),Z6313,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3506,(R Z7496 u18 18),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5066,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1899,Z5698,Z1899,Z1899⟩,⟨Z2734,Z6580,Z2734,Z2734⟩,⟨Z3769,Z7662,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z4204,(R u70 (R Z294 u66 66) 70),(R u70 (R Z294 u66 66) 70)⟩,⟨(R u89 Z1338 89),Z5272,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨Z3075,(R (R Z7050 u10 10) u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z4757,(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,⟨(R u89 Z1510 89),Z5397,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2350 48),Z6160,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7273 u10 10) u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4944,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5548,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2516 113),(R Z6354 u18 18),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7538 u18 18),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z5107,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R u70 Z1970 70),Z5734,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2775,Z6628,Z2775,Z2775⟩,⟨Z3832,Z7811,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3871,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1160,(R Z5164 u127 127),Z1160,Z1160⟩,⟨(R u48 Z2038 48),(R Z5760 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u119 Z2839 119) u127 127),(R (R (R (R Z6750 u4 4) u10 10) u18 18) u74 74),(R (R u119 Z2839 119) u127 127),(R (R u119 Z2839 119) u127 127)⟩⟩,⟨⟨Z341,Z4448,Z341,Z341⟩,⟨(R u89 Z1400 89),Z5328,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u48 Z2249 48),Z5934,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3120,(R (R (R Z7188 u10 10) u18 18) u74 74),Z3120,Z3120⟩⟩,⟨⟨Z648,Z4796,Z648,Z648⟩,⟨(R u96 Z1557 96),Z5427,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R Z6214 u10 10) u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,Z7335,Z3397,Z3397⟩⟩,⟨⟨Z979,Z4992,Z979,Z979⟩,⟨Z1797,Z5612,Z1797,Z1797⟩,⟨Z2660,Z6416,Z2660,Z2660⟩,⟨Z3660,Z7569,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,⟨(R u32 Z1206 32),Z5215,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R Z5787 u127 127),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6799 u4 4) u18 18),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z378 u4 4),Z4652,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1432 32),Z5355,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2287 112),(R Z6000 u4 4),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3176,(R (R (R Z7213 u10 10) u18 18) u74 74),Z3176,Z3176⟩⟩,⟨⟨(R Z720 u74 74),Z4899,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5474,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2458 48),Z6272,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3452,Z7415,Z3452,Z3452⟩⟩,⟨⟨Z1028,Z5036,Z1028,Z1028⟩,⟨Z1864,Z5669,Z1864,Z1864⟩,⟨(R u49 Z2699 49),Z6472,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3721,Z7621,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1244 96),Z5255,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2168,Z5826,Z2168,Z2168⟩,⟨Z3018,(R Z6860 u4 4),Z3018,Z3018⟩⟩,⟨⟨Z544,Z4737,Z544,Z544⟩,⟨Z1490,Z5377,Z1490,Z1490⟩,⟨Z2338,(R Z6116 u18 18),Z2338,Z2338⟩,⟨Z3223,(R (R Z7235 u10 10) u74 74),Z3223,Z3223⟩⟩,⟨⟨Z765,Z4921,Z765,Z765⟩,⟨(R u32 Z1642 32),Z5511,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2478 112),Z6324,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3514,(R Z7503 u18 18),Z3514,Z3514⟩⟩,⟨⟨Z1077,Z5070,Z1077,Z1077⟩,⟨Z1922,(R Z5704 u127 127),Z1922,Z1922⟩,⟨Z2754,Z6596,Z2754,Z2754⟩,⟨Z3793,Z7670,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z4228,(R u70 (R Z299 u66 66) 70),(R u70 (R Z299 u66 66) 70)⟩,⟨Z1351,Z5287,Z1351,Z1351⟩,⟨Z2225,(R Z5859 u127 127),Z2225,Z2225⟩,⟨Z3081,Z7073,Z3081,Z3081⟩⟩,⟨⟨Z599,Z4763,Z599,Z599⟩,⟨Z1519,Z5405,Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R (R Z6170 u10 10) u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3326,(R (R Z7286 u10 10) u74 74),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4952,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5574,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2604 113),(R Z6368 u18 18),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3596,(R Z7543 u18 18),Z3596,Z3596⟩⟩,⟨⟨Z1126,Z5118,Z1126,Z1126⟩,⟨Z1990,Z5741,Z1990,Z1990⟩,⟨(R Z2782 u114 114),Z6636,(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3849,Z7847,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1181 119),Z5183,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2045 48),(R Z5767 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2865 u55 55),(R (R (R Z6756 u4 4) u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z345,Z4528,Z345,Z345⟩,⟨Z1404,Z5333,Z1404,Z1404⟩,⟨(R u48 Z2259 48),(R (R (R Z5962 u4 4) u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3151,(R (R Z7196 u10 10) u74 74),Z3151,Z3151⟩⟩,⟨⟨Z658,Z4843,Z658,Z658⟩,⟨(R u96 Z1561 96),Z5434,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),(R (R Z6228 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3428,Z7371,Z3428,Z3428⟩⟩,⟨⟨(R Z986 u81 81),Z5002,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1812,Z5619,Z1812,Z1812⟩,⟨Z2673,Z6424,Z2673,Z2673⟩,⟨Z3670,Z7598,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4008,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1215 32),Z5225,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5807,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2985,(R (R Z6804 u4 4) u18 18),Z2985,Z2985⟩⟩,⟨⟨Z386,(R Z4672 u127 127),Z386,Z386⟩,⟨(R u96 Z1446 96),Z5360,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,(R Z6012 u4 4),Z2312,Z2312⟩,⟨Z3182,(R (R Z7219 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨Z737,Z4905,Z737,Z737⟩,⟨(R u96 Z1606 96),Z5481,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2464 48),Z6292,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3460,Z7429,Z3460,Z3460⟩⟩,⟨⟨Z1036,(R Z5056 u127 127),Z1036,Z1036⟩,⟨(R Z1870 u98 98),Z5681,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2713 113),Z6488,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3759,Z7652,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4104,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5260,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z5836 u127 127),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3045,(R (R Z7037 u10 10) u74 74),Z3045,Z3045⟩⟩,⟨⟨Z556,Z4743,Z556,Z556⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨Z2342,Z6133,Z2342,Z2342⟩,⟨(R Z3235 u55 55),(R (R Z7258 u10 10) u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z772,Z4928,Z772,Z772⟩,⟨(R u96 Z1646 96),Z5529,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2482 112),Z6340,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3522,(R Z7507 u18 18),Z3522,Z3522⟩⟩,⟨⟨(R Z1093 u81 81),Z5079,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u34 Z1930 34),Z5712,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R Z2759 u50 50),Z6604,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3813,Z7687,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z310,Z4276,Z310,Z310⟩,⟨Z1370,Z5304,Z1370,Z1370⟩,⟨Z2230,Z5864,Z2230,Z2230⟩,⟨Z3094,Z7117,Z3094,Z3094⟩⟩,⟨⟨(R Z614 u74 74),Z4773,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1523 32),Z5410,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R (R Z6183 u10 10) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3335,(R Z7308 u18 18),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4959,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1723 34),(R Z5583 u127 127),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z6373 u18 18),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3616,(R Z7547 u18 18),Z3616,Z3616⟩⟩,⟨⟨Z1130,Z5133,Z1130,Z1130⟩,⟨(R u119 Z2006 119),Z5745,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2816 119),Z6664,(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨(R u119 Z1189 119),Z5188,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2058 112),Z5776,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2870 119),(R (R (R Z6761 u4 4) u10 10) u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z349,Z4568,Z349,Z349⟩,⟨(R u32 Z1414 32),Z5342,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2273 112),(R (R Z5974 u4 4) u18 18),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u121 121),(R (R (R Z7202 u10 10) u18 18) u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z4857,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1576 32),Z5455,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),Z6246,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3434,Z7391,Z3434,Z3434⟩⟩,⟨⟨(R Z1014 u4 4),Z5012,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1817,Z5632,Z1817,Z1817⟩,⟨(R Z2677 u114 114),Z6440,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3686,Z7603,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4032,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1221 32),Z5236,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z5811,Z2110,Z2110⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6817 u4 4),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z512,Z4712,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5369,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2319,(R Z6026 u4 4),Z2319,Z2319⟩,⟨Z3192,(R (R Z7224 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z741,Z4911,Z741,Z741⟩,⟨(R u32 Z1630 32),Z5496,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2469 48),Z6298,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3500,(R Z7492 u18 18),Z3500,Z3500⟩⟩,⟨⟨Z1042,Z5062,Z1042,Z1042⟩,⟨(R Z1892 u33 33),Z5693,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6572,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3763,Z7657,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4164,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5264,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨Z2203,(R Z5849 u127 127),Z2203,Z2203⟩,⟨(R Z3049 u121 121),(R (R Z7044 u10 10) u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z560 u73 73),Z4748,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u89 Z1504 89),Z5390,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2346,Z6144,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7269 u10 10) u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z777,(R Z4936 u127 127),Z777,Z777⟩,⟨(R u96 Z1650 96),Z5542,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2487 112),(R Z6349 u18 18),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3530,(R Z7531 u18 18),Z3530,Z3530⟩⟩,⟨⟨Z1104,Z5095,Z1104,Z1104⟩,⟨Z1958,(R Z5724 u127 127),Z1958,Z1958⟩,⟨Z2768,Z6612,Z2768,Z2768⟩,⟨Z3828,Z7775,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4376,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1388 89),(R Z5309 u127 127),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2237,(R Z5868 u127 127),Z2237,Z2237⟩,⟨Z3103,Z7144,Z3103,Z3103⟩⟩,⟨⟨Z621,Z4777,Z621,Z621⟩,⟨(R u32 Z1533 32),Z5415,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R (R Z6188 u10 10) u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,(R Z7315 u18 18),Z3384,Z3384⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4970,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),(R Z5597 u127 127),(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2628,(R Z6384 u18 18),Z2628,Z2628⟩,⟨Z3620,(R Z7552 u18 18),Z3620,Z3620⟩⟩,⟨⟨(R u70 Z1137 70),Z5140,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2016,(R Z5749 u127 127),Z2016,Z2016⟩,⟨(R u119 Z2823 119),Z6684,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3866,(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨Z1143,Z5146,Z1143,Z1143⟩,⟨Z2025,Z5757,Z2025,Z2025⟩,⟨(R u119 Z2836 119),(R (R (R Z6731 u4 4) u10 10) u74 74),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z334,Z4432,Z334,Z334⟩,⟨(R u89 Z1397 89),Z5320,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2242,(R Z5875 u4 4),Z2242,Z2242⟩,⟨Z3109,(R (R Z7180 u10 10) u74 74),Z3109,Z3109⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4786,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1548 96),Z5422,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R (R Z6206 u10 10) u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z7330,Z3393,Z3393⟩⟩,⟨⟨Z968,Z4981,Z968,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5608,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6404,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3647,(R Z7560 u18 18),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,⟨Z1195,Z5203,Z1195,Z1195⟩,⟨(R u112 Z2070 112),Z5784,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2959,(R (R Z6794 u4 4) u18 18),Z2959,Z2959⟩⟩,⟨⟨(R (R Z374 u4 4) u6 6),(R Z4620 u127 127),(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u32 Z1426 32),(R Z5351 u127 127),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2281 112),(R Z5984 u4 4),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,(R (R (R Z7209 u10 10) u18 18) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u70 Z705 70),Z4889,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u32 Z1581 32),Z5466,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2436 112),Z6268,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3445,(R Z7404 u18 18),Z3445,Z3445⟩⟩,⟨⟨Z1019,Z5023,Z1019,Z1019⟩,⟨(R u34 Z1832 34),(R Z5652 u127 127),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2687 49),Z6462,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3703,Z7613,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1238 96),Z5247,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R Z5822 u127 127),Z2136,Z2136⟩,⟨Z3005,(R Z6856 u4 4),Z3005,Z3005⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4734,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1486,Z5374,Z1486,Z1486⟩,⟨Z2333,Z6112,Z2333,Z2333⟩,⟨Z3207,(R (R Z7231 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z761,Z4918,Z761,Z761⟩,⟨(R u32 Z1637 32),(R Z5505 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2475 112),Z6316,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3508,(R Z7498 u18 18),Z3508,Z3508⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5067,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1905,(R Z5701 u127 127),Z1905,Z1905⟩,⟨Z2748,Z6582,Z2748,Z2748⟩,⟨Z3771,Z7664,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z4212,(R u70 (R Z295 u66 66) 70),(R u70 (R Z295 u66 66) 70)⟩,⟨(R u89 Z1340 89),Z5274,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2217,(R Z5856 u127 127),Z2217,Z2217⟩,⟨Z3077,(R (R Z7051 u10 10) u74 74),Z3077,Z3077⟩⟩,⟨⟨(R Z588 u10 10),Z4758,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u89 Z1511 89),Z5398,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2351 48),Z6164,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7275 u10 10) u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4945,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R Z5550 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z6356 u18 18),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3566,(R Z7539 u18 18),Z3566,Z3566⟩⟩,⟨⟨Z1122,Z5110,Z1122,Z1122⟩,⟨(R Z1971 u98 98),(R Z5737 u127 127),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2776,Z6629,Z2776,Z2776⟩,⟨Z3842,Z7816,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u55 55),Z5167,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2039 48),Z5762,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,(R (R (R Z6751 u4 4) u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z342,(R Z4468 u127 127),Z342,Z342⟩,⟨(R u89 Z1401 89),Z5330,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2253 48),Z5943,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3121,(R (R Z7189 u10 10) u74 74),Z3121,Z3121⟩⟩,⟨⟨Z652,(R Z4798 u127 127),Z652,Z652⟩,⟨(R u96 Z1558 96),Z5429,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R (R Z6216 u10 10) u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,Z7338,Z3399,Z3399⟩⟩,⟨⟨(R Z983 u81 81),Z4993,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1798,(R Z5616 u127 127),Z1798,Z1798⟩,⟨Z2664,Z6417,Z2664,Z2664⟩,⟨Z3663,Z7570,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,⟨(R u32 Z1209 32),Z5216,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R Z5788 u127 127),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6800 u4 4) u18 18),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z379 u4 4) u6 6),Z4656,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u96 Z1440 96),Z5356,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2295,(R Z6002 u4 4),Z2295,Z2295⟩,⟨Z3179,(R (R (R Z7214 u10 10) u18 18) u74 74),Z3179,Z3179⟩⟩,⟨⟨Z724,(R Z4900 u127 127),Z724,Z724⟩,⟨(R u96 Z1601 96),Z5476,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2460 48),Z6286,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3454,Z7416,Z3454,Z3454⟩⟩,⟨⟨Z1029,(R Z5041 u127 127),Z1029,Z1029⟩,⟨(R Z1865 u98 98),(R Z5671 u127 127),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2700 49),Z6474,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3735,Z7622,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1245 96),(R Z5257 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2183 u98 98),(R Z5827 u127 127),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6861 u4 4),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z546,Z4738,Z546,Z546⟩,⟨(R u89 Z1497 89),Z5380,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2339,Z6120,Z2339,Z2339⟩,⟨Z3224,(R (R Z7236 u10 10) u74 74),Z3224,Z3224⟩⟩,⟨⟨Z767,Z4922,Z767,Z767⟩,⟨(R u96 Z1643 96),Z5512,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2479 112),Z6328,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3517,(R Z7504 u18 18),Z3517,Z3517⟩⟩,⟨⟨(R Z1089 u81 81),Z5071,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1923,(R Z5706 u127 127),Z1923,Z1923⟩,⟨(R Z2755 u50 50),Z6597,(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3794,Z7677,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z300,Z4232,Z300,Z300⟩,⟨(R Z1359 u74 74),Z5293,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2227,(R Z5861 u127 127),Z2227,Z2227⟩,⟨Z3082,Z7100,Z3082,Z3082⟩⟩,⟨⟨Z600,Z4768,Z600,Z600⟩,⟨(R u32 Z1520 32),(R Z5407 u127 127),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R (R Z6174 u10 10) u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3328,(R (R Z7291 u10 10) u74 74),Z3328,Z3328⟩⟩,⟨⟨Z920,Z4956,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5576 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2605 113),(R Z6369 u18 18),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3613,(R Z7544 u18 18),Z3613,Z3613⟩⟩,⟨⟨(R u70 Z1127 70),Z5120,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1995,(R Z5742 u127 127),Z1995,Z1995⟩,⟨(R Z2783 u114 114),Z6648,(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3852,Z7848,Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u119 Z1184 119),Z5184,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2047 48),(R Z5773 u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2866,(R (R (R Z6757 u4 4) u10 10) u74 74),Z2866,Z2866⟩⟩,⟨⟨Z346,Z4536,Z346,Z346⟩,⟨Z1405,Z5336,Z1405,Z1405⟩,⟨(R u48 Z2260 48),(R (R (R Z5964 u4 4) u10 10) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3152 u121 121) u127 127),(R (R Z7199 u10 10) u74 74),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z660,Z4846,Z660,Z660⟩,⟨Z1572,Z5436,Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R (R Z6230 u10 10) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3430,Z7374,Z3430,Z3430⟩⟩,⟨⟨(R Z988 u81 81),Z5004,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1813,Z5620,Z1813,Z1813⟩,⟨Z2674,Z6428,Z2674,Z2674⟩,⟨Z3672,Z7599,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4012,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1216 32),Z5226,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5808,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2988,(R (R Z6805 u4 4) u18 18),Z2988,Z2988⟩⟩,⟨⟨(R u70 Z391 70),Z4676,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u96 Z1450 96),(R Z5362 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R Z6018 u4 4),Z2313,Z2313⟩,⟨Z3184,(R (R Z7220 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z738,Z4906,Z738,Z738⟩,⟨(R Z1624 u127 127),Z5489,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2465 48),(R Z6293 u18 18),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3464,Z7433,Z3464,Z3464⟩⟩,⟨⟨Z1037,Z5057,Z1037,Z1037⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6492,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3760,Z7653,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z4116,(R u70 Z281 70),(R u70 Z281 70)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5261,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z5837 u127 127),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R (R Z3046 u121 121) u127 127),(R (R (R Z7039 u10 10) u18 18) u74 74),(R (R Z3046 u121 121) u127 127),(R (R Z3046 u121 121) u127 127)⟩⟩,⟨⟨Z557,Z4745,Z557,Z557⟩,⟨Z1501,Z5384,Z1501,Z1501⟩,⟨Z2343,Z6136,Z2343,Z2343⟩,⟨(R Z3236 u55 55),(R (R Z7262 u10 10) u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z773,Z4929,Z773,Z773⟩,⟨(R u96 Z1647 96),Z5537,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2483 112),Z6344,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3524,(R Z7509 u18 18),Z3524,Z3524⟩⟩,⟨⟨(R Z1094 u81 81),Z5083,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1948 u6 6),Z5713,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2762,Z6608,Z2762,Z2762⟩,⟨Z3823,Z7770,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z320,Z4288,Z320,Z320⟩,⟨Z1378,Z5305,Z1378,Z1378⟩,⟨Z2231,(R Z5865 u127 127),Z2231,Z2231⟩,⟨Z3099,Z7137,Z3099,Z3099⟩⟩,⟨⟨Z616,Z4774,Z616,Z616⟩,⟨(R u32 Z1530 32),(R Z5411 u127 127),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R (R Z6184 u10 10) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3337,(R Z7311 u18 18),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4960,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u34 (R u2 Z1725 2) 34),(R Z5585 u127 127),(R u34 (R u2 Z1725 2) 34),(R u34 (R u2 Z1725 2) 34)⟩,⟨(R u113 Z2615 113),(R Z6376 u18 18),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3617,(R Z7549 u18 18),Z3617,Z3617⟩⟩,⟨⟨(R u70 Z1131 70),(R Z5137 u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u119 Z2009 119),(R Z5746 u127 127),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2817 119),Z6668,(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨Z172,Z3881,Z172,Z172⟩,⟨(R u119 Z1190 119),(R Z5189 u127 127),(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u112 Z2061 112),Z5777,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2876 119),(R (R (R Z6762 u4 4) u10 10) u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z350,(R Z4588 u127 127),Z350,Z350⟩,⟨(R u32 Z1419 32),Z5343,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2274 112),(R (R Z5976 u4 4) u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3157 u121 121) u127 127),(R (R (R Z7203 u10 10) u18 18) u74 74),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨(R Z669 u73 73),(R Z4858 u127 127),(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1577 32),Z5457,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),Z6248,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3436,(R Z7398 u18 18),Z3436,Z3436⟩⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z5013,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨(R Z2678 u114 114),Z6444,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3688,Z7605,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4052,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u96 Z1229 96),Z5238,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2131 u73 73),(R Z5813 u127 127),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6821 u4 4),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z518,Z4716,Z518,Z518⟩,⟨(R u96 Z1457 96),Z5370,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2326,(R Z6028 u4 4),Z2326,Z2326⟩,⟨Z3193,(R (R Z7225 u10 10) u74 74),Z3193,Z3193⟩⟩,⟨⟨Z743,Z4912,Z743,Z743⟩,⟨(R u32 Z1632 32),Z5497,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z6300,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3501,(R Z7493 u18 18),Z3501,Z3501⟩⟩,⟨⟨Z1044,Z5063,Z1044,Z1044⟩,⟨(R (R Z1894 u5 5) u33 33),Z5694,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2724 113),Z6573,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3764,Z7658,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4172,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R (R Z1333 u10 10) u18 18),Z5265,(R (R Z1333 u10 10) u18 18),(R (R Z1333 u10 10) u18 18)⟩,⟨Z2204,(R Z5852 u127 127),Z2204,Z2204⟩,⟨(R (R Z3051 u121 121) u127 127),(R (R Z7045 u10 10) u74 74),(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨(R Z561 u73 73),Z4749,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u89 Z1505 89),Z5393,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2347,Z6145,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7270 u10 10) u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4938,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5543,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6350 u18 18),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3531,(R Z7532 u18 18),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1116 u6 6) u18 18),Z5097,(R (R Z1116 u6 6) u18 18),(R (R Z1116 u6 6) u18 18)⟩,⟨(R u70 Z1959 70),Z5726,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z2769,Z6620,Z2769,Z2769⟩,⟨Z3829,Z7790,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4384,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1389 89),(R Z5312 u127 127),(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2238,Z5869,Z2238,Z2238⟩,⟨Z3104,Z7166,Z3104,Z3104⟩⟩,⟨⟨Z622,Z4778,Z622,Z622⟩,⟨(R u32 Z1534 32),(R Z5416 u127 127),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R (R Z6198 u10 10) u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,(R Z7318 u18 18),Z3385,Z3385⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4971,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5598,Z1765,Z1765⟩,⟨Z2645,(R Z6396 u18 18),Z2645,Z2645⟩,⟨Z3632,(R Z7555 u18 18),Z3632,Z3632⟩⟩,⟨⟨(R u70 Z1138 70),Z5141,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u119 Z2019 119),Z5750,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 Z2829 119),Z6686,(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27503 ok27503)
