import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s38635 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3277077) (lf 9395404812) (lf 286731)) (node (lf 61026049777679) (lf 1135024762163740707) (lf 8781695121958818873412) (lf 61026049777679)) (node (lf 50033081278475) (lf 9150548923247225389096) (lf 50033081278475) (lf 50033081278475)) (node (lf 1810641) (lf 945844441829752844) (lf 1810641) (lf 1810641))) (node (node (lf 11745353871) (lf 3440961) (lf 8560172033800502018062) (lf 11745353871)) (node (lf 65424767508519) (lf 9150503874056812068880) (lf 65424767508519) (lf 65424767508519)) (node (lf 1712209) (lf 8043618181331607306286) (lf 1712209) (lf 1712209)) (node (lf 69826572574799) (lf 1157533966220705818) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10404369013426501148682) (lf 3309929) (lf 8781559988681230073878) (lf 10404369013426501148682)) (node (lf 1126003273486450842) (lf 7600869292068403839004) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 65426780905495) (lf 9372080996614564446262) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461781291188) (lf 17249026170) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 1315079681447600162) (lf 927827290380328988) (lf 111061815083046) (lf 1315079681447600162)) (node (lf 2105505) (lf 9150422816960100646942) (lf 2105505) (lf 2105505)) (node (lf 122610245066907) (lf 9150548944137946316878) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227553852) (lf 1071934785767456782) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 13490069641) (lf 3277083) (lf 115458116829196) (lf 13490069641)) (node (lf 7583703087) (lf 6198808649475800924176) (lf 1071984262045859944) (lf 7583703087)) (node (lf 128657491869899) (lf 7527082324569524437036) (lf 128657491869899) (lf 128657491869899)) (node (lf 15638241445) (lf 909805195020738574) (lf 15638241445) (lf 15638241445))) (node (node (lf 7674638256168252850316) (lf 3408201) (lf 10066509844) (lf 7674638256168252850316)) (node (lf 135801968418983) (lf 8043492068447412797464) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948557) (lf 9371909855430677545006) (lf 16174948557) (lf 16174948557)) (node (lf 140203773255855) (lf 141298250907684) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 51129237020685) (lf 3506545) (lf 111061009776666) (lf 51129237020685)) (node (lf 16980091067) (lf 7822338307344378200092) (lf 16980091067) (lf 16980091067)) (node (lf 9076798002144061571270) (lf 8043744288718243676218) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310421719) (lf 945864784204152902) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745435815) (lf 1080956277062393896) (lf 11946262578) (lf 11745435815)) (node (lf 116561924391109) (lf 9150566932148176764958) (lf 116561924391109) (lf 116561924391109)) (node (lf 8389369941) (lf 9372026971011221946454) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889951) (lf 1044917586049695766) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 24740957888523) (lf 3227943) (lf 909805195020632078) (lf 24740957888523)) (node (lf 16174686353) (lf 7600770206279531741200) (lf 16174686353) (lf 16174686353)) (node (lf 112713566560397) (lf 9371783753541599313964) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803241) (lf 2105364) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1252030385236410391) (lf 3162451) (lf 15570108436) (lf 1252030385236410391)) (node (lf 3825639465) (lf 6715326497336932417564) (lf 3825639465) (lf 3825639465)) (node (lf 133055269994707) (lf 7896134304032744914996) (lf 133055269994707) (lf 133055269994707)) (node (lf 1153054011731804368) (lf 11946696754) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 34636696838159) (lf 3244411) (lf 91270471270436) (lf 34636696838159)) (node (lf 8523341871) (lf 9150666010240467468316) (lf 8523341871) (lf 8523341871)) (node (lf 8120901657) (lf 8855365006862502707272) (lf 8120901657) (lf 8120901657)) (node (lf 16712016089) (lf 1107996569813041226) (lf 16712016089) (lf 16712016089))) (node (node (lf 128104447402121) (lf 981880382318731310) (lf 130855172161606) (lf 128104447402121)) (node (lf 48933166964805) (lf 9371756729744811786280) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376087639) (lf 141300800765985) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 1071947979906990118) (lf 2105593) (lf 2105593)))) (node (node (node (lf 112161730035853) (lf 3277107) (lf 107761669537806) (lf 112161730035853)) (node (lf 29140480991253) (lf 8043564121643404345360) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912858300615) (lf 9150566939844758159404) (lf 114912858300615) (lf 114912858300615)) (node (lf 13355992209000642732106) (lf 1157522970835828758) (lf 13355992209000642732106) (lf 13355992209000642732106))) (node (node (lf 972878685320454294) (lf 3318163) (lf 90170020102166) (lf 972878685320454294)) (node (lf 67624059232307) (lf 6641602571436743295004) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510330785989) (lf 9371846809433940754486) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712097973) (lf 17248698450) (lf 16712097973) (lf 16712097973))) (node (node (lf 270367) (lf 711647910458277904) (lf 7748434241857140441124) (lf 270367)) (node (lf 466993) (lf 9297942726354516951070) (lf 466993) (lf 466993)) (node (lf 52232909840411) (lf 8043735291414593568844) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067163867) (lf 1157560360137310318) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 59927477723173) (lf 1080973869248479267) (lf 135255500439656) (lf 59927477723173)) (node (lf 128107668906181) (lf 9298059825442386935848) (lf 128107668906181) (lf 128107668906181)) (node (lf 14967038111) (lf 141301338144850) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 909834885995774020) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1237129) (lf 3211543) (lf 8781343810401557757964) (lf 1237129)) (node (lf 131403384938639) (lf 1135039055815114787) (lf 8781596043866528170054) (lf 131403384938639)) (node (lf 99739700883462732043010058) (lf 9298239969427482083368) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105561) (lf 1107974028415385612) (lf 2105561) (lf 2105561))) (node (node (lf 927837191354318991) (lf 3547567) (lf 9224254820455253835790) (lf 927837191354318991)) (node (lf 65424633258023) (lf 9372080975723843518480) (lf 65424633258023) (lf 65424633258023)) (node (lf 5436465169) (lf 8855337970971087274030) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 141297579819034) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120409073901723) (lf 3195245) (lf 6125057707475405668378) (lf 120409073901723)) (node (lf 4094124077) (lf 9371765730346996776988) (lf 4094124077) (lf 4094124077)) (node (lf 103367511432038389123694614) (lf 9371846811632964010042) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1157552659529269298) (lf 2023543) (lf 2023543))) (node (node (lf 98967590600869) (lf 1116978477548462108) (lf 130853024677926) (lf 98967590600869)) (node (lf 614467) (lf 9150485867354883948574) (lf 614467) (lf 614467)) (node (lf 120410684874907) (lf 9298239990318203011150) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598973) (lf 91268592222228) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 135249326424076) (lf 110511187435657)) (node (lf 3288670225) (lf 6715317483540607893520) (lf 3288670225) (lf 3288670225)) (node (lf 42336231399437) (lf 8043591158634331406380) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 1157552657113350158) (lf 1908841) (lf 1908841))) (node (node (lf 46731190542357) (lf 3539273) (lf 1107967979624251412) (lf 46731190542357)) (node (lf 135802505322647) (lf 9371729699350954491928) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948497) (lf 9372062977818008420398) (lf 16174948497) (lf 16174948497)) (node (lf 1144046262788145326) (lf 11141128230) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 121506572230797) (lf 3277175) (lf 130852219371546) (lf 121506572230797)) (node (lf 12684992669) (lf 8043708243428550230044) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061472918) (lf 8855419042361449857082) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1117028513516011702) (lf 1071965573770756166) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1384489) (lf 927836086473351212) (lf 108864805060676) (lf 1384489)) (node (lf 1630279) (lf 9298239963929923944478) (lf 1630279) (lf 1630279)) (node (lf 8389369885) (lf 9298239996915272777818) (lf 8389369885) (lf 8389369885)) (node (lf 140204310257855) (lf 801725405194502170) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 42334217707533) (lf 3424553) (lf 7231799294908138962958) (lf 42334217707533)) (node (lf 1378133375302656034) (lf 8043537100045640073232) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 990906280989769924) (lf 9150503889449974857772) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117024664621449384) (lf 111061479538708) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1252047979033116695) (lf 3293523) (lf 16778215444) (lf 1252047979033116695)) (node (lf 8120639529) (lf 7600770212876601507868) (lf 8120639529) (lf 8120639529)) (node (lf 48933972369477) (lf 8043744285419708792884) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023667) (lf 13154394180) (lf 2023667) (lf 2023667))) (node (node (lf 86441664369572614550798350) (lf 3416479) (lf 9224119724561060380708) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 6862945487022662680606) (lf 12819325087) (lf 12819325087)) (node (lf 14564384921) (lf 9298122893429356281928) (lf 14564384921) (lf 14564384921)) (node (lf 69827377979483) (lf 141301337915474) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 128105521160357) (lf 1144009971319988270) (lf 127556905664586) (lf 128105521160357)) (node (lf 12101532530700077023300) (lf 8855256902879259574312) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 6376054863) (lf 17248092180) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 13288669254) (lf 3195139) (lf 3195139)))) (node (node (node (lf 43432789811215) (lf 3424565) (lf 127552879132686) (lf 43432789811215)) (node (lf 11363464596172608782356) (lf 8043591143241168617488) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131405532717255) (lf 9372026947921477763116) (lf 131405532717255) (lf 131405532717255)) (node (lf 137454927306954) (lf 88520753250326) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 32437673631771) (lf 3473761) (lf 97866601611286) (lf 32437673631771)) (node (lf 67624193450011) (lf 7822194192156302082076) (lf 67624193450011) (lf 67624193450011)) (node (lf 14832804037) (lf 9150512902146787754038) (lf 14832804037) (lf 14832804037)) (node (lf 16980582629) (lf 884769) (lf 16980582629) (lf 16980582629))) (node (node (lf 1319071) (lf 954842291477438480) (lf 7453367401470543560740) (lf 1319071)) (node (lf 1564849) (lf 6863008537417445982238) (lf 1564849) (lf 1564849)) (node (lf 67626072694811) (lf 9371909871923351961676) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 909804099670196236) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11068532865974057410572) (lf 1135019264605519907) (lf 16778215532) (lf 11068532865974057410572)) (node (lf 8560262142083443769540) (lf 8043699242826365239336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9371950412022486253726) (lf 141303754063990) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3358987) (lf 909835985507401798) (lf 3358987) (lf 3358987))))) (node (node (node (node (lf 1368207) (lf 3408153) (lf 6567779557548658819084) (lf 1368207)) (node (lf 1071953480082833550) (lf 1135043453861691427) (lf 9076870049835984470086) (lf 1071953480082833550)) (node (lf 120410416455883) (lf 6641611587432091074604) (lf 120410416455883) (lf 120410416455883)) (node (lf 9445732885817342951584) (lf 9529729038) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849072140) (lf 3293509) (lf 8781559984283183562766) (lf 82209907429036952849072140)) (node (lf 93696104730989123407855654) (lf 7526974227183351070744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583965257) (lf 8855355985369596788782) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735787) (lf 11006148641) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119859250954395) (lf 3244399) (lf 6567788572444494970906) (lf 119859250954395)) (node (lf 4094074909) (lf 7896044218846057807900) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415303) (lf 8855355991966666555450) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 1157536168062566468) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125356406571173) (lf 837756396606275614) (lf 7453367402570055188518) (lf 125356406571173)) (node (lf 11953868503918762827842) (lf 9371864810638310735902) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 8191345281055680184474) (lf 9371927890719907987540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243728991) (lf 111059801817108) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1006739467) (lf 3522847) (lf 801717706734059532) (lf 1006739467)) (node (lf 11879702697) (lf 7822122127965194256400) (lf 11879702697) (lf 11879702697)) (node (lf 59929625468997) (lf 7896026213243641315372) (lf 59929625468997) (lf 59929625468997)) (node (lf 66527500509225) (lf 1107963582316724238) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1243039678521868309) (lf 3260747) (lf 90167201529876) (lf 1243039678521868309)) (node (lf 9076653869361651925142) (lf 9150666008041444212760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1522263958689046594) (lf 7600896326860307644468) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 62129856946225) (lf 891803996489564198) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 990895282853224588) (lf 3408249) (lf 9076599809669085937690) (lf 990895282853224588)) (node (lf 4228341815) (lf 8043744272225569259548) (lf 4228341815) (lf 4228341815)) (node (lf 5973401673) (lf 9150666026733141884986) (lf 5973401673) (lf 5973401673)) (node (lf 13872528070710259417144) (lf 945866981079924810) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 57727649128487) (lf 1144008871808360492) (lf 13154222148) (lf 57727649128487)) (node (lf 1468220762757849154) (lf 7527046293573482151976) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 14832853149) (lf 9298276037806919712880) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 801730902752641060) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9887797121271134789642) (lf 3506477) (lf 9224047654872394416142) (lf 9887797121271134789642)) (node (lf 1089973376620331187) (lf 6862963493724590800912) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 44535523139655) (lf 8043708252224643252268) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052578913616040) (lf 17247862804) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 118209782210711) (lf 3539285) (lf 127550597431316) (lf 118209782210711)) (node (lf 12416639129) (lf 8855148809891132719132) (lf 12416639129) (lf 12416639129)) (node (lf 46734814781461) (lf 9372080995515052818484) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846348531) (lf 13288611910) (lf 16846348531) (lf 16846348531))) (node (node (lf 122608365592731) (lf 3539325) (lf 111061680865316) (lf 122608365592731)) (node (lf 17114325175) (lf 7527046288075924013086) (lf 17114325175) (lf 17114325175)) (node (lf 16711885001) (lf 9371927884122838220872) (lf 16711885001) (lf 16711885001)) (node (lf 69827243499579) (lf 141302814310504) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8560118009301034123428) (lf 1144014369366499382) (lf 137452510462026) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 7600896320263237877800) (lf 119310502125765) (lf 119310502125765)) (node (lf 6375989279) (lf 1319048) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 1114220) (lf 3260675) (lf 3260675)))) (node (node (node (lf 43433863536651) (lf 3424567) (lf 137448483930126) (lf 43433863536651)) (node (lf 12685058227) (lf 9371765723749927010320) (lf 12685058227) (lf 12685058227)) (node (lf 131405532717199) (lf 8043591159733843034158) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 1157560354231730198) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 50031738724379) (lf 3162467) (lf 115458787917846) (lf 50031738724379)) (node (lf 103916399648923) (lf 6715398554930970476572) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106587159) (lf 9150548930943806783542) (lf 48934106587159) (lf 48934106587159)) (node (lf 16711983285) (lf 15973228654) (lf 16711983285) (lf 16711983285))) (node (node (lf 303139) (lf 702645109250031640) (lf 9224281854147646013476) (lf 303139)) (node (lf 1548465) (lf 9371765731446508404766) (lf 1548465) (lf 1548465)) (node (lf 104576584825608357357895706) (lf 9298239989218691383372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9372081034555501134010) (lf 9530572814) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 103365905588388) (lf 1080977167783411747) (lf 882803390747803698) (lf 103365905588388)) (node (lf 1663051) (lf 7822347321140702724136) (lf 1663051) (lf 1663051)) (node (lf 729121) (lf 9395511308) (lf 729121) (lf 729121)) (node (lf 3244303) (lf 115457848606802) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1630375) (lf 3522841) (lf 97865930522636) (lf 1630375)) (node (lf 1450033) (lf 6346364587667236257808) (lf 9224444004624952574026) (lf 1450033)) (node (lf 1053962173398221003) (lf 7822203208151649861676) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1990891) (lf 882794047180668942) (lf 1990891) (lf 1990891))) (node (node (lf 114908697059469) (lf 3227975) (lf 9224317870850037137422) (lf 114908697059469)) (node (lf 135802102669479) (lf 6420178589958019465240) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448521) (lf 9150512897748741242926) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735727) (lf 882795697723179044) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 33537051025429) (lf 3408241) (lf 9224119719063502241818) (lf 33537051025429)) (node (lf 8389107741) (lf 9297996768450533867548) (lf 8389107741) (lf 8389107741)) (node (lf 135804116164807) (lf 8043708259921224646714) (lf 135804116164807) (lf 135804116164807)) (node (lf 1684415537855774774) (lf 1157560357318737988) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1324083581899038754) (lf 981871586225709086) (lf 108863597101106) (lf 1324083581899038754)) (node (lf 117111747322053) (lf 9371873817837565493278) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869901) (lf 9298140915524447191126) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 693636815114158102) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 5033287691) (lf 3309861) (lf 9224281840953506480140) (lf 5033287691)) (node (lf 11879686289) (lf 9371648630159615164432) (lf 11879686289) (lf 11879686289)) (node (lf 100344827939109294114897932) (lf 7896044227642150830124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621361843598065704) (lf 141297579147284) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 30238650343447) (lf 3457357) (lf 13153894420) (lf 30238650343447)) (node (lf 3825655861) (lf 6198817663272125448220) (lf 3825655861) (lf 3825655861)) (node (lf 133605361361107) (lf 7896125296833490157620) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279994892218925104) (lf 141298385125414) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 52228882915351) (lf 3506553) (lf 7748524308352129875994) (lf 52228882915351)) (node (lf 4228309039) (lf 8855419025868775440412) (lf 4228309039) (lf 4228309039)) (node (lf 8120901717) (lf 8855355999663247949896) (lf 8120901717) (lf 8120901717)) (node (lf 16712130793) (lf 111061479817290) (lf 16712130793) (lf 16712130793))) (node (node (lf 97318121824421) (lf 918829986596020270) (lf 111063962566726) (lf 97318121824421)) (node (lf 14430101703) (lf 7600842277067709333544) (lf 14430101703) (lf 14430101703)) (node (lf 16980353229) (lf 88520216551438) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 801732002264268838) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112711552966797) (lf 3506479) (lf 91268994875406) (lf 112711552966797)) (node (lf 1482805) (lf 8043555114444149587984) (lf 1482805) (lf 1482805)) (node (lf 61028197556239) (lf 8043735273822407524396) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315742795) (lf 10066599958) (lf 7315742795) (lf 7315742795))) (node (node (lf 31337759301653) (lf 3539287) (lf 6567734527049943171094) (lf 31337759301653)) (node (lf 16711622837) (lf 6346436651858344083484) (lf 16711622837) (lf 16711622837)) (node (lf 12544200349672429731860) (lf 9150422830154240180278) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16846315699) (lf 13557047370) (lf 16846315699) (lf 16846315699))) (node (node (lf 8191210140627843104918) (lf 3441023) (lf 130852890460196) (lf 8191210140627843104918)) (node (lf 9371806279240076607646) (lf 6862972508620426952734) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 51133398212635) (lf 9372062992111659581512) (lf 51133398212635) (lf 51133398212635)) (node (lf 13946297033705294348346) (lf 130850541650028) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 8560118009301034107016) (lf 1080966172667043898) (lf 135254024044626) (lf 8560118009301034107016)) (node (lf 128107668906183) (lf 7600959370658021179432) (lf 128107668906183) (lf 128107668906183)) (node (lf 17114587355) (lf 141300532838470) (lf 17114587355) (lf 17114587355)) (node (lf 3326211) (lf 909824990391124018) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9961593105864873598986) (lf 3506491) (lf 9076599803072016171022) (lf 9961593105864873598986)) (node (lf 846777897163571364) (lf 9150485859658302554128) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8781587041621250719886) (lf 7896026214343152943150) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13429734148749316948012) (lf 10805788698) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 50031738707979) (lf 3309923) (lf 135249997512726) (lf 50031738707979)) (node (lf 855787295844221082) (lf 8043564128240474112028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 65426781003847) (lf 9150666024534118629430) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980287669) (lf 16509837430) (lf 16980287669) (lf 16980287669))) (node (node (lf 29140078370853) (lf 774704902311346204) (lf 9224443983734231646244) (lf 29140078370853)) (node (lf 1515681) (lf 7822257243650597011486) (lf 1515681) (lf 1515681)) (node (lf 138003542139083) (lf 9372081008709192351820) (lf 138003542139083) (lf 138003542139083)) (node (lf 9372076526007534436538) (lf 909805199181824014) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 846773498580074636) (lf 1144027563506122819) (lf 7748542345840383574084) (lf 846773498580074636)) (node (lf 58829979623499) (lf 9150512894450206359592) (lf 58829979623499) (lf 58829979623499)) (node (lf 1827025) (lf 1157522970164740108) (lf 1827025) (lf 1827025)) (node (lf 3490065) (lf 1108013060809736296) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 548875) (lf 3293461) (lf 82472767504396) (lf 548875)) (node (lf 11142328850567662002190) (lf 1144031961552699459) (lf 1071964470836559940) (lf 11142328850567662002190)) (node (lf 58829174300683) (lf 8855419032465845207080) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105565) (lf 1157540562351046668) (lf 2105565) (lf 2105565))) (node (node (lf 13892837519) (lf 3473729) (lf 882783599538503694) (lf 13892837519)) (node (lf 65424767508503) (lf 9371864802941729341456) (lf 65424767508503) (lf 65424767508503)) (node (lf 5436465229) (lf 8855274920576303972398) (lf 5436465229) (lf 5436465229)) (node (lf 69826572574767) (lf 1157536165243994138) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008792731) (lf 3342697) (lf 9224281846451064619030) (lf 102815008792731)) (node (lf 1126004372998078618) (lf 8043591149838238384156) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 103366625961301253300994070) (lf 7527172404258653405242) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1117025763797401780) (lf 1157533967831318578) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 99517413531813) (lf 954848888547205148) (lf 115459861659686) (lf 99517413531813)) (node (lf 9445588753034933305504) (lf 9297996769550045495326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003676356811) (lf 9371909873022863589454) (lf 138003676356811) (lf 138003676356811)) (node (lf 14020102025499227422780) (lf 1107963582786486286) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11342651529) (lf 3375389) (lf 127552744914956) (lf 11342651529)) (node (lf 3288703017) (lf 6346382602065745772560) (lf 1126030756914511980) (lf 3288703017)) (node (lf 1679437) (lf 7600869300864496861228) (lf 1679437) (lf 1679437)) (node (lf 1876165) (lf 909805198712061966) (lf 1876165) (lf 1876165))) (node (node (lf 7674638256168252850312) (lf 3424585) (lf 882787994900283412) (lf 7674638256168252850312)) (node (lf 135801968418967) (lf 7527046284777389129752) (lf 135801968418967) (lf 135801968418967)) (node (lf 14027432081) (lf 9150666020136072118318) (lf 14027432081) (lf 14027432081)) (node (lf 1144046262788374734) (lf 1157560355171254308) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 85837127663781805736280084) (lf 3539313) (lf 115459056353306) (lf 85837127663781805736280084)) (node (lf 12685058221) (lf 7896125283639350624284) (lf 12685058221) (lf 12685058221)) (node (lf 8191327264458147414166) (lf 8855401027962940342330) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 1157540566243360838) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282306727) (lf 1144006672785104936) (lf 130853829984306) (lf 12282306727)) (node (lf 125358017413317) (lf 9298140884738121613342) (lf 125358017413317) (lf 125358017413317)) (node (lf 6241820701) (lf 9372062999808240975958) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889919) (lf 1071939183813967894) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42334217674763) (lf 3260711) (lf 78072573493262) (lf 42334217674763)) (node (lf 1466419) (lf 7895918111459421437968) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 7527172396562072010796) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789159081) (lf 97867339808788) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047977422454807) (lf 3195219) (lf 884756) (lf 1252047977422454807)) (node (lf 3825639449) (lf 6862900449926877265948) (lf 3825639449) (lf 3825639449)) (node (lf 133055538430163) (lf 8043708256622689763380) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153054011731607728) (lf 17248436274) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 52228882882575) (lf 3277179) (lf 6567788577942053109796) (lf 52228882882575)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (node (lf 14564384981) (lf 9150512912042392404040) (lf 14564384981) (lf 14564384981)) (node (lf 16712016057) (lf 1157560357721391178) (lf 16712016057) (lf 16712016057))) (node (node (lf 97318121808009) (lf 1080959575597277230) (lf 135253218738246) (lf 97318121808009)) (node (lf 57729259987013) (lf 7379517376979811090472) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376087631) (lf 137449759055994) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 1107976776926019622) (lf 2105585) (lf 2105585)))) (node (node (node (lf 918828892453732493) (lf 3309875) (lf 108861181181966) (lf 918828892453732493)) (node (lf 31339638464533) (lf 8855220860888101011472) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967755) (lf 9298140892434703007788) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 909815645481811990) (lf 16846282987) (lf 16846282987))) (node (node (lf 7969822190145161576584) (lf 3375457) (lf 6567779563046216957974) (lf 7969822190145161576584)) (node (lf 67624059232283) (lf 6862963500321660567580) (lf 67624059232283) (lf 67624059232283)) (node (lf 14832804051) (lf 9371864823832450269238) (lf 14832804051) (lf 14832804051)) (node (lf 16980533461) (lf 15570575464) (lf 16980533461) (lf 16980533461))) (node (node (lf 270365) (lf 774698305241579536) (lf 8560090981101837107236) (lf 270365)) (node (lf 96718788214909369626001440) (lf 9371729702649489375262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626341195803) (lf 9371900864724097204300) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067032763) (lf 1126030759531855982) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 59926403915789) (lf 1144024264971190339) (lf 137454523727976) (lf 59926403915789)) (node (lf 119310502109321) (lf 9371846801737359360040) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114587343) (lf 141302814539880) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 945863683014803524) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1368201) (lf 3277079) (lf 9224065668171392303116) (lf 1368201)) (node (lf 131404458745999) (lf 1135039055815114819) (lf 9224317901636362715206) (lf 131404458745999)) (node (lf 99740291179273090748661770) (lf 9372026945722454507560) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1777825) (lf 1125988426924900364) (lf 1777825) (lf 1777825))) (node (node (lf 1187857) (lf 3178821) (lf 7748524301755060109326) (lf 1187857)) (node (lf 65424633258007) (lf 5829873772398985314328) (lf 65424633258007) (lf 65424633258007)) (node (lf 5436448841) (lf 9150485876150976970798) (lf 5436448841) (lf 5436448841)) (node (lf 13503584177088541573198) (lf 1157555956453589018) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 102265185861787) (lf 3244397) (lf 90170288537626) (lf 102265185861787)) (node (lf 4094124061) (lf 7527109337371195686940) (lf 4094124061) (lf 4094124061)) (node (lf 119311441748167) (lf 7600977394952135344186) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827109511255) (lf 141299190431794) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1026919682631073957) (lf 1134992876326379548) (lf 135251071254566) (lf 1026919682631073957)) (node (lf 680003) (lf 7600977379558972555294) (lf 680003) (lf 680003)) (node (lf 138003407855771) (lf 9372026966613175435342) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606779068) (lf 1114132) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 110512261177481) (lf 3359007) (lf 137448349712396) (lf 110512261177481)) (node (lf 7583703081) (lf 6862891436130552741904) (lf 7583703081) (lf 7583703081)) (node (lf 59928551710733) (lf 9371756731943835041836) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 141296774512654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46732801155093) (lf 3162443) (lf 10334978068) (lf 46732801155093)) (node (lf 135801968320663) (lf 9371765728147973521432) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 1144045712696787118) (lf 17248337958) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 990879889489084556) (lf 3309943) (lf 135250265948186) (lf 990879889489084556)) (node (lf 16980091053) (lf 9371873816738053865500) (lf 16980091053) (lf 16980091053)) (node (lf 9076798001593970114710) (lf 9150566947541339553850) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050661371592886) (lf 1157555959406379078) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 26940786663461) (lf 963864884028997667) (lf 111063828348996) (lf 26940786663461)) (node (lf 47834058006599) (lf 9372026940224896368670) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853205) (lf 9372026973210245202010) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099734106334) (lf 945840593270620186) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 42334217805837) (lf 3457321) (lf 7305586271203111387150) (lf 42334217805837)) (node (lf 1378133375436873762) (lf 8855193839290336739344) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 990906280989769868) (lf 9371864818334892130348) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1080992018976014504) (lf 141301337702420) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 100615985504407) (lf 3342675) (lf 945863679390810132) (lf 100615985504407)) (node (lf 8120639513) (lf 7822131141761518780444) (lf 8120639513) (lf 8120639513)) (node (lf 48933972369429) (lf 8855419039062914973748) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056435) (lf 17248583748) (lf 2056435) (lf 2056435))) (node (node (lf 86441664369572614550765582) (lf 3441021) (lf 97867541135396) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 8043537107742221467678) (lf 17114325179) (lf 17114325179)) (node (lf 14564368585) (lf 9371909869724328706120) (lf 14564368585) (lf 14564368585)) (node (lf 69827377979451) (lf 1071972168693039186) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 128104447385737) (lf 837769590745808950) (lf 13556875338) (lf 128104447385737)) (node (lf 12101532535098593321030) (lf 9150404808059149271080) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 8523604055) (lf 141297311612950) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 13557104714) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43433863553039) (lf 3506485) (lf 9530343438) (lf 43433863553039)) (node (lf 11363464596172608667668) (lf 7527091316375616405520) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 113813078204559) (lf 9372062976718496792620) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722712109) (lf 141297311383574) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 50029859676187) (lf 3490145) (lf 107762206408726) (lf 50029859676187)) (node (lf 67623924949019) (lf 7895981168451274506268) (lf 67623924949019) (lf 67623924949019)) (node (lf 990910679573217476) (lf 9371873831031705026614) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16980582613) (lf 1319020) (lf 16980582613) (lf 16980582613))) (node (node (lf 1319069) (lf 963849490866397200) (lf 7453376408669798318116) (lf 1319069)) (node (lf 1564833) (lf 7896026205547059920926) (lf 1564833) (lf 1564833)) (node (lf 67626072629275) (lf 8855419052257054507084) (lf 67626072629275) (lf 67626072629275)) (node (lf 138005018534075) (lf 1107962483274858508) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 90673421238059478307602444) (lf 1135019264605519939) (lf 135255903092846) (lf 90673421238059478307602444)) (node (lf 7969930299079227113608) (lf 8855355982071061905448) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778321) (lf 137449759113338) (lf 778321) (lf 778321)) (node (lf 3178765) (lf 1044943974328762438) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1630351) (lf 3424537) (lf 91268860657676) (lf 1630351)) (node (lf 1071961176731410574) (lf 1144050653250650179) (lf 1044946171472969802) (lf 1071961176731410574)) (node (lf 129206509478091) (lf 6862972516317008347180) (lf 129206509478091) (lf 129206509478091)) (node (lf 194620672196642) (lf 10805690382) (lf 194620672196642) (lf 194620672196642))) (node (node (lf 10035389090458612408334) (lf 3342661) (lf 9224281842053018107918) (lf 10035389090458612408334)) (node (lf 93696104730989123407855638) (lf 8043483061248158040088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436416017) (lf 9298077843139431333934) (lf 5436416017) (lf 5436416017)) (node (lf 132507192090831) (lf 11006910500) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119859250970779) (lf 3285391) (lf 747682207786909722) (lf 119859250970779)) (node (lf 8389107765) (lf 8043618171436002656284) (lf 8389107765) (lf 8389107765)) (node (lf 122609976631495) (lf 9150503897146556252218) (lf 122609976631495) (lf 122609976631495)) (node (lf 1684415537923154006) (lf 1157552660737228868) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1368103) (lf 927828389891956766) (lf 909818391442309158) (lf 1368103)) (node (lf 1459208065542299714) (lf 7896134291938117009438) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 9224371956933029675162) (lf 9372026969911710318676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243728959) (lf 127552476479508) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 1812045835) (lf 3178789) (lf 7748524300655548481548) (lf 1812045835)) (node (lf 11879702673) (lf 7895909104260166680592) (lf 11879702673) (lf 11879702673)) (node (lf 59928551661581) (lf 9371765739143089799212) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361844068098120) (lf 1157560353694859278) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1243039680132481045) (lf 3293515) (lf 11140382740) (lf 1243039680132481045)) (node (lf 9076626847213796245654) (lf 9298239960631389061144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1522266157712302146) (lf 8043618184630142189620) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 111225898279995991999184944) (lf 1157533967026012198) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1302559) (lf 3424633) (lf 9224173762259030786074) (lf 1302559)) (node (lf 4228341807) (lf 8855401011470265925660) (lf 4228341807) (lf 4228341807)) (node (lf 8120901719) (lf 9298239979323086733370) (lf 8120901719) (lf 8120901719)) (node (lf 13872528070710259286072) (lf 1157540566511796298) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 57728185999399) (lf 819750794189783086) (lf 130855037943876) (lf 57728185999399)) (node (lf 118211393167559) (lf 7600833269868454576168) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832804045) (lf 9372063014101892137072) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 945846090828759076) (lf 2105473) (lf 2105473)))) (node (node (node (lf 95118293082253) (lf 3522861) (lf 84671925010446) (lf 95118293082253)) (node (lf 133053122248883) (lf 7527046280379342618640) (lf 133053122248883) (lf 133053122248883)) (node (lf 61028197556295) (lf 8855364991469339918380) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 130852689133588) (lf 1925227) (lf 1925227))) (node (node (lf 14429905047) (lf 3359063) (lf 130849266565140) (lf 14429905047)) (node (lf 16711622839) (lf 9150296715071022415900) (lf 16711622839) (lf 16711622839)) (node (lf 48933972254741) (lf 7896044233139708969014) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880275) (lf 17248600134) (lf 16577880275) (lf 16577880275))) (node (node (lf 122608365592719) (lf 3359103) (lf 115459727441956) (lf 122608365592719)) (node (lf 12819226783) (lf 7895981169550786134046) (lf 12819226783) (lf 12819226783)) (node (lf 1794139) (lf 9298239987019668127816) (lf 1794139) (lf 1794139)) (node (lf 67627146502203) (lf 1157560359734657128) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 8560081976655523119240) (lf 927843783054745658) (lf 127557442535506) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 8043618178033072422952) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523603999) (lf 1114241) (lf 8523603999) (lf 8523603999)) (node (lf 3285391) (lf 15973023854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 43433863667727) (lf 3359035) (lf 7231925395697705566222) (lf 43433863667727)) (node (lf 12148170917) (lf 7527109330774125920272) (lf 12148170917) (lf 12148170917)) (node (lf 131405532684431) (lf 9371756733043346669614) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792233005) (lf 1125988427595989014) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 32437673615371) (lf 3195235) (lf 127553416003606) (lf 32437673615371)) (node (lf 105015911276699) (lf 6862972507520915324956) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106488855) (lf 9371909859828724056118) (lf 48934106488855) (lf 48934106488855)) (node (lf 16711852213) (lf 15972966510) (lf 16711852213) (lf 16711852213))) (node (node (lf 319523) (lf 783709902542848024) (lf 8781596025174830497828) (lf 319523)) (node (lf 1548449) (lf 7379535385880762466334) (lf 1548449) (lf 1548449)) (node (lf 121510733439179) (lf 9372026965513663807564) (lf 121510733439179) (lf 121510733439179)) (node (lf 9372081034555501002938) (lf 801718808124735502) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 96768634421388) (lf 1080977167783411779) (lf 1071954575231909938) (lf 96768634421388)) (node (lf 50033081294923) (lf 7896134297435675148328) (lf 50033081294923) (lf 50033081294923)) (node (lf 106390194915959185433296928) (lf 10805673996) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 1071972169162801234) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 891803995751956616) (lf 3162395) (lf 107761535320076) (lf 891803995751956616)) (node (lf 3288719405) (lf 7526956208386795044880) (lf 9076843034835289964626) (lf 3288719405)) (node (lf 119860593524939) (lf 8855220876281263800364) (lf 119860593524939) (lf 119860593524939)) (node (lf 16242262244) (lf 1157532865903755278) (lf 16242262244) (lf 16242262244))) (node (node (lf 114908697059465) (lf 3260743) (lf 1044913186124136462) (lf 114908697059465)) (node (lf 105015642841255) (lf 6862900447727854010392) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948559) (lf 9298086850338686091310) (lf 16174948559) (lf 16174948559)) (node (lf 132507191861423) (lf 1157532867380150308) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 51129237069845) (lf 3441009) (lf 97866870046746) (lf 51129237069845)) (node (lf 12685107381) (lf 9371783744745506291740) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 8855364999165921312826) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672215) (lf 1157562556342026308) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1324087979945549858) (lf 1080950779504255006) (lf 111062620389426) (lf 1324087979945549858)) (node (lf 125907840344261) (lf 8043735266125826129950) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369947) (lf 9371927891819419615318) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186097745982) (lf 10067443734) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 5033385995) (lf 3326245) (lf 9224443970540092112908) (lf 5033385995)) (node (lf 16174686381) (lf 6346391609265000529936) (lf 16174686381) (lf 16174686381)) (node (lf 114912724082885) (lf 8043618180232095678508) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803301) (lf 270356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 47830836387863) (lf 3490125) (lf 13288128532) (lf 47830836387863)) (node (lf 3825655849) (lf 6346391615862070296604) (lf 3825655849) (lf 3825655849)) (node (lf 133605361377491) (lf 8043699249423435006004) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507192074449) (lf 1157555957258895398) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636696870927) (lf 3539321) (lf 1071941381092376602) (lf 34636696870927)) (node (lf 4228309023) (lf 9150566931048665137180) (lf 4228309023) (lf 4228309023)) (node (lf 5973385241) (lf 9150503904843137646664) (lf 5973385241) (lf 5973385241)) (node (lf 16712130777) (lf 141300801044554) (lf 16712130777) (lf 16712130777))) (node (node (lf 101716168335525) (lf 927837185984978990) (lf 115462009143366) (lf 101716168335525)) (node (lf 117661570236615) (lf 8043564134837543878696) (lf 117661570236615) (lf 117661570236615)) (node (lf 14832738461) (lf 10805583892) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 882796795557085222) (lf 1056881) (lf 1056881)))) (node (node (node (lf 94568470151309) (lf 3522863) (lf 7453232281387094294542) (lf 94568470151309)) (node (lf 31339638579237) (lf 9150359758868735950864) (lf 31339638579237) (lf 31339638579237)) (node (lf 61029271330887) (lf 9371900847131911159852) (lf 61029271330887) (lf 61029271330887)) (node (lf 8255299691) (lf 10805755926) (lf 8255299691) (lf 8255299691))) (node (node (lf 84628054252200188107210772) (lf 3359067) (lf 7231817313704694988822) (lf 84628054252200188107210772)) (node (lf 12416524441) (lf 7527028272577902870556) (lf 12416524441) (lf 12416524441)) (node (lf 12544200349672429617172) (lf 9371783759039157452854) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16309182643) (lf 17248632906) (lf 16309182643) (lf 16309182643))) (node (node (lf 8191210140627843104910) (lf 3473791) (lf 135250937036836) (lf 8191210140627843104910)) (node (lf 516157) (lf 7600842271570151194654) (lf 516157) (lf 516157)) (node (lf 67626206978075) (lf 9372081006510169096264) (lf 67626206978075) (lf 67626206978075)) (node (lf 13946306040904549089338) (lf 141303216980076) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1417261) (lf 1135009369000796218) (lf 137453047332946) (lf 1417261)) (node (lf 128106595147913) (lf 7896107275837910876200) (lf 128106595147913) (lf 128106595147913)) (node (lf 14967070879) (lf 111059802267722) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 945853787410153522) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10671497359) (lf 3350935) (lf 9224173755661961019406) (lf 10671497359)) (node (lf 1499191) (lf 7600977371862391160848) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297806) (lf 9150404811357684154414) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788191944845393964) (lf 17248239642) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10404224882845128286218) (lf 3342691) (lf 137449020801046) (lf 10404224882845128286218)) (node (lf 1126004373065261234) (lf 9371729701549977747484) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 47834326425623) (lf 9298239977124063477814) (lf 47834326425623) (lf 47834326425623)) (node (lf 15369674933) (lf 17248993398) (lf 15369674933) (lf 15369674933))) (node (node (lf 10773132750418941878306) (lf 810733699330375708) (lf 97867675353126) (lf 10773132750418941878306)) (node (lf 2105529) (lf 7896044219945569435678) (lf 2105529) (lf 2105529)) (node (lf 121510733373595) (lf 8043735292514105196622) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 945833996200853518) (lf 2072701) (lf 2072701))) (node (node (lf 1433647) (lf 1144030862041055299) (lf 8560199085085080240196) (lf 1433647)) (node (lf 50032947060747) (lf 9371873823335123632168) (lf 50032947060747) (lf 50032947060747)) (node (lf 2105567) (lf 882794047046451212) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 137448081277036) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 141841429446666) (lf 3326229) (lf 6567716507153875517452) (lf 141841429446666)) (node (lf 91277957943850287122137102) (lf 1080983764853276707) (lf 1107993268392394820) (lf 91277957943850287122137102)) (node (lf 58829979607051) (lf 9150566937645734903848) (lf 58829979607051) (lf 58829979607051)) (node (lf 1810593) (lf 88520082161676) (lf 1810593) (lf 1810593))) (node (node (lf 13892968591) (lf 3506497) (lf 8781532962685419290638) (lf 13892968591)) (node (lf 34638307680295) (lf 8043708236831480463376) (lf 34638307680295) (lf 34638307680295)) (node (lf 5436465225) (lf 9297996778346138517550) (lf 5436465225) (lf 5436465225)) (node (lf 62129856700463) (lf 1157540563290570778) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 120407194837147) (lf 3457387) (lf 8781596017478249103382) (lf 120407194837147)) (node (lf 1548349) (lf 6863008536317934354460) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 8043681238323460374586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135040162306883764) (lf 1157540564901183538) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 125905692598437) (lf 963856087936163868) (lf 127554489745446) (lf 125905692598437)) (node (lf 565315) (lf 9371783745845017919518) (lf 565315) (lf 565315)) (node (lf 122610245001371) (lf 8855419053356566134862) (lf 122610245001371) (lf 122610245001371)) (node (lf 14020102025498287898684) (lf 82472499068948) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 13490266249) (lf 3391773) (lf 9396125708) (lf 13490266249)) (node (lf 3288702993) (lf 6420169578360718196752) (lf 9224480053213180903534) (lf 3288702993)) (node (lf 44535388921925) (lf 7822230229749414133804) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876133) (lf 1157536164438687758) (lf 1876133) (lf 1876133))) (node (node (lf 7674638256168252833928) (lf 3457353) (lf 891795194289242132) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 9371720692151699734552) (lf 105015642742935) (lf 105015642742935)) (node (lf 16174948553) (lf 9298239972726016966702) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262788374702) (lf 11140382753) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85837127663781805736280076) (lf 3211639) (lf 127553684439066) (lf 85837127663781805736280076)) (node (lf 12685058205) (lf 8043699236229295472668) (lf 12685058205) (lf 12685058205)) (node (lf 9076798002144061571222) (lf 9298122885732774887482) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050661371822294) (lf 1157552660871446598) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 12282355879) (lf 783720897659125804) (lf 135251876560946) (lf 12282355879)) (node (lf 125358554284229) (lf 9371927861033094037534) (lf 125358554284229) (lf 125358554284229)) (node (lf 8389369933) (lf 9372081014206750490710) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 1107967980832997398) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 24740957921293) (lf 3309863) (lf 6124994650483552600078) (lf 24740957921293)) (node (lf 32439284441139) (lf 8043492064049366286352) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912724033677) (lf 7600977387255553949740) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835670185) (lf 108862456250388) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10256777044239291973655) (lf 3227987) (lf 15972810772) (lf 10256777044239291973655)) (node (lf 8120639541) (lf 7379409283991684235292) (lf 8120639541) (lf 8120639541)) (node (lf 133055538446547) (lf 9371873829932193398836) (lf 133055538446547) (lf 133055538446547)) (node (lf 9445818464106941382832) (lf 13153894433) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 52231030431767) (lf 3342715) (lf 7231871364596804927524) (lf 52231030431767)) (node (lf 12819325111) (lf 9372026939125384740892) (lf 12819325111) (lf 12819325111)) (node (lf 14564384969) (lf 8855401035659521736776) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302006923448) (lf 1157562556744679498) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 128104984289445) (lf 1116988373153112110) (lf 137452242026566) (lf 128104984289445)) (node (lf 57729796874309) (lf 7600878305864728363048) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523604059) (lf 141296640524300) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 11946491954) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1171471) (lf 3326259) (lf 111060204470286) (lf 1171471)) (node (lf 33538661720085) (lf 7527082309176361648144) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858300559) (lf 9371927868729675431980) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 1044923634303172630) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878685320454280) (lf 3408225) (lf 91269531746326) (lf 972878685320454280)) (node (lf 34638576115739) (lf 7527046286976412385308) (lf 34638576115739) (lf 34638576115739)) (node (lf 14295916741) (lf 7896134305132256542774) (lf 14295916741) (lf 14295916741)) (node (lf 16980533429) (lf 15570313320) (lf 16980533429) (lf 16980533429))) (node (node (lf 270361) (lf 783705504496336912) (lf 8781451909986754379812) (lf 270361)) (node (lf 1564861) (lf 6862999530218191224862) (lf 1564861) (lf 1564861)) (node (lf 67626072694859) (lf 8855401037858544992332) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578791643) (lf 1126035157578367094) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 59927477723149) (lf 1080976068271767587) (lf 15972810860) (lf 59927477723149)) (node (lf 128106595131529) (lf 7600977385056530694184) (lf 128106595131529) (lf 128106595131529)) (node (lf 14966972575) (lf 17248092268) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 1071964472581406788) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1630345) (lf 3293463) (lf 6125057699778824273932) (lf 1630345)) (node (lf 855780697969049742) (lf 1144046255204073507) (lf 8781695123058330501190) (lf 855780697969049742)) (node (lf 99740291233316286277107722) (lf 9372062974519473537064) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2105553) (lf 1157562552583929868) (lf 2105553) (lf 2105553))) (node (node (lf 10035244966473436872716) (lf 3195205) (lf 7748542316153569624078) (lf 10035244966473436872716)) (node (lf 65425170161703) (lf 6346382606463792283672) (lf 65425170161703) (lf 65425170161703)) (node (lf 7583965261) (lf 7600977388355065577518) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666798638) (lf 1157560354500165658) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 119857371906203) (lf 3342701) (lf 6567779565245240213530) (lf 119857371906203)) (node (lf 8389107771) (lf 7600896313666168111132) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415315) (lf 7822338323837052616762) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827109511223) (lf 1157560356110778418) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 125355869667493) (lf 1144000075715338268) (lf 137450094542886) (lf 125355869667493)) (node (lf 1613893) (lf 8043699237328807100446) (lf 1613893) (lf 1613893)) (node (lf 138003407790235) (lf 9372062995410194464846) (lf 138003407790235) (lf 138003407790235)) (node (lf 2089087) (lf 107761266884628) (lf 2089087) (lf 2089087)))) (node (node (node (lf 110512261243017) (lf 3440927) (lf 7231925394598193938444) (lf 110512261243017)) (node (lf 7583703057) (lf 7526974222785304559632) (lf 7583703057) (lf 7583703057)) (node (lf 59928820162629) (lf 6863008545114027376684) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642281) (lf 1157555955648282638) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 3195211) (lf 882790193923571732) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8043618169236979400728) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 50033618231379) (lf 9371765743541136310324) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1157522971909570598) (lf 1974385) (lf 1974385))) (node (node (lf 990895282853224602) (lf 3342711) (lf 137449289236506) (lf 990895282853224602)) (node (lf 16980091037) (lf 8043735265026314502172) (lf 16980091037) (lf 16980091037)) (node (lf 1777753) (lf 9298140900131284402234) (lf 1777753) (lf 1777753)) (node (lf 1144050111280234678) (lf 1107994370789785670) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 31338833174565) (lf 1080958476085649452) (lf 115461874925636) (lf 31338833174565)) (node (lf 1468216364308684866) (lf 9372080983420424912926) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 14832853197) (lf 9298276025712291807322) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 1107970179856252954) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9887652997286160605194) (lf 3391789) (lf 7453160223793056235534) (lf 9887652997286160605194)) (node (lf 102816619602099) (lf 6420241635954756255760) (lf 102816619602099) (lf 102816619602099)) (node (lf 990906280989720716) (lf 7822347323339725979692) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117020815994978472) (lf 141302814277652) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 118209782161559) (lf 3391829) (lf 1107993268392067092) (lf 118209782161559)) (node (lf 12416639157) (lf 7895918118056491204636) (lf 12416639157) (lf 12416639157)) (node (lf 51132995625029) (lf 9371927873127721943092) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990867) (lf 13288128545) (lf 1990867) (lf 1990867))) (node (node (lf 87421577519247) (lf 3473789) (lf 107763145932836) (lf 87421577519247)) (node (lf 12819292335) (lf 6420241643651337650206) (lf 12819292335) (lf 12819292335)) (node (lf 16711885013) (lf 8855419050058031251528) (lf 16711885013) (lf 16711885013)) (node (lf 68727731871803) (lf 1108000967859552338) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 128104984289417) (lf 927841584031490102) (lf 130855440597066) (lf 128104984289417)) (node (lf 12101532535098593321028) (lf 9371765736944066543656) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 6376054815) (lf 141298385354790) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 14093975634) (lf 3227907) (lf 3227907)))) (node (node (node (lf 25840603750411) (lf 3359031) (lf 130851414065166) (lf 25840603750411)) (node (lf 101716973740197) (lf 7896026197850478526480) (lf 101716973740197) (lf 101716973740197)) (node (lf 131406606491851) (lf 9372080991117006307372) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727060930637) (lf 1071945232067444758) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 32437539397643) (lf 3514795) (lf 108861718052886) (lf 32437539397643)) (node (lf 11584834534455804051482) (lf 8043555121041219354652) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1761367) (lf 9371900852629469298742) (lf 1761367) (lf 1761367)) (node (lf 16980582581) (lf 1056876) (lf 16980582581) (lf 16980582581))) (node (node (lf 1319065) (lf 1080943082922860560) (lf 7748542328248197529636) (lf 1319065)) (node (lf 2105535) (lf 8043600158137004769310) (lf 2105535) (lf 2105535)) (node (lf 104576584825608357357961290) (lf 9371927886321861476428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 138004481663163) (lf 78074452541454) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 97318390243469) (lf 954876376337989699) (lf 137454926381166) (lf 97318390243469)) (node (lf 8560262142083443769480) (lf 9298077839840896450600) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 761945) (lf 1157507577001721868) (lf 761945) (lf 761945)) (node (lf 3244301) (lf 1071967771116290122) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1368215) (lf 3473689) (lf 6567788564747913576460) (lf 1368215)) (node (lf 8781505959783715618958) (lf 1144052852273938499) (lf 1071967769371443274) (lf 8781505959783715618958)) (node (lf 129207314784459) (lf 7527055302971760164908) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925349) (lf 9530515470) (lf 1925349) (lf 1925349))) (node (node (lf 10035389090458612408332) (lf 3162439) (lf 8781596013080202592270) (lf 10035389090458612408332)) (node (lf 135802102669491) (lf 9297861658262689251352) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583965201) (lf 9371864819434403758126) (lf 7583965201) (lf 7583965201)) (node (lf 132507192090799) (lf 17248321572) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1286173) (lf 3309935) (lf 8781397861293667696666) (lf 1286173)) (node (lf 4094009373) (lf 8855274910680699322396) (lf 4094009373) (lf 4094009373)) (node (lf 135804653068499) (lf 9371864826031473524794) (lf 135804653068499) (lf 135804653068499)) (node (lf 1684415537923153974) (lf 141300398391364) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 30239724216359) (lf 954849988058832926) (lf 9224281855247157641254) (lf 30239724216359)) (node (lf 1459212463588810818) (lf 8043708244528061857822) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 9224371956933029609626) (lf 9372081013107238862932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69826975227999) (lf 130851011411988) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 5033271307) (lf 3195173) (lf 8781541968785162420236) (lf 5033271307)) (node (lf 16174686383) (lf 8043483056850111528976) (lf 16174686383) (lf 16174686383)) (node (lf 100344237589254090412032012) (lf 7600896322462261133356) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621361844068098088) (lf 1125988427059118094) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1243039680132513813) (lf 3342667) (lf 1125991174495322132) (lf 1243039680132513813)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1522266157846519874) (lf 7600977391653600460852) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 111225898279995991998988336) (lf 909818394999078950) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 17044242358287) (lf 3449251) (lf 7305793443383040573466) (lf 17044242358287)) (node (lf 4228341791) (lf 9298122869240100470812) (lf 4228341791) (lf 4228341791)) (node (lf 5973401625) (lf 9372026955618059157562) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445145505848) (lf 1044946175029739594) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10920940896786848227366) (lf 837765192699297838) (lf 135253084520516) (lf 10920940896786848227366)) (node (lf 13893181639) (lf 8043555127638289121320) (lf 13893181639) (lf 13893181639)) (node (lf 16980353237) (lf 9372081028500401651824) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 1125990075923906596) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112710479126669) (lf 3359023) (lf 90169483231246) (lf 112710479126669)) (node (lf 133053390684339) (lf 7600833256674315042832) (lf 133053390684339) (lf 133053390684339)) (node (lf 43435743043599) (lf 9298086849239174463532) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 135250735710228) (lf 7449976939) (lf 7449976939))) (node (node (lf 963870386419859607) (lf 3424599) (lf 6125012669280108625942) (lf 963870386419859607)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 12416622761) (lf 12416622761)) (node (lf 51132995510293) (lf 8043618185729653817398) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 13556596769) (lf 16577880243) (lf 16577880243))) (node (node (lf 7010483411371519295630) (lf 3383707) (lf 127554355527716) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 8043555122140730982430) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978131) (lf 9372026963314640552008) (lf 67626206978131) (lf 67626206978131)) (node (lf 13946306041455445884986) (lf 1126027460996972648) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 8560118005452542083208) (lf 963872580610580538) (lf 14093746258) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 9371783751342576058408) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967070935) (lf 2105480) (lf 14967070935) (lf 14967070935)) (node (lf 3293443) (lf 16509894774) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9961593097067841052682) (lf 3391803) (lf 7453286324582622838798) (lf 9961593097067841052682)) (node (lf 12416622757) (lf 7600896307069098344464) (lf 12416622757) (lf 12416622757)) (node (lf 8781650092566125297862) (lf 6863008546213539004462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408012) (lf 1157516374034399258) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 50029859659787) (lf 3228003) (lf 10067214358) (lf 50029859659787)) (node (lf 138001528610995) (lf 7527055294175667142684) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232641470535) (lf 8855419040162426601526) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980418773) (lf 17248927854) (lf 16980418773) (lf 16980418773))) (node (node (lf 417827) (lf 927825091357073432) (lf 1071946878650515492) (lf 417827)) (node (lf 2105533) (lf 7527109338470707314718) (lf 2105533) (lf 2105533)) (node (lf 138003542139091) (lf 9298276018015710412876) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372081034554964132026) (lf 882783601417551886) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103365905588364) (lf 1117005965339246659) (lf 7748524331441874059332) (lf 103365905588364)) (node (lf 58829174317131) (lf 8043708250025619996712) (lf 58829174317131) (lf 58829174317131)) (node (lf 1827037) (lf 9396297740) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 1108000966181830738) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 10268844169) (lf 3195163) (lf 108861046964236) (lf 10268844169)) (node (lf 3288719401) (lf 7600743184681767469072) (lf 1108000964973789266) (lf 3288719401)) (node (lf 128656686547147) (lf 9371729710346070769708) (lf 128656686547147) (lf 128656686547147)) (node (lf 1908965) (lf 891801246435426318) (lf 1908965) (lf 1908965))) (node (node (lf 114910844559501) (lf 3293511) (lf 9076842997451894620174) (lf 114910844559501)) (node (lf 135802505322675) (lf 7600770210677578252312) (lf 135802505322675) (lf 135802505322675)) (node (lf 14027448465) (lf 9371900848231422787630) (lf 14027448465) (lf 14027448465)) (node (lf 140203773485263) (lf 1157536165915082788) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 33537051025421) (lf 3457393) (lf 107762474844186) (lf 33537051025421)) (node (lf 12685107373) (lf 8043681221830785957916) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164759) (lf 9371873833230728282170) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672183) (lf 909835987185123398) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1324087980348203042) (lf 1144001175226966046) (lf 115460666966066) (lf 1324087980348203042)) (node (lf 125908377247941) (lf 8043744273325080887326) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869853) (lf 9150666042126304673878) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711701987074490430) (lf 882787999464062998) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9814001127880497659915) (lf 3162407) (lf 9529622542) (lf 9814001127880497659915)) (node (lf 11879653521) (lf 6862900443329807499280) (lf 11879653521) (lf 11879653521)) (node (lf 114912724082829) (lf 8855274919476792344620) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 1318932) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47832447000599) (lf 3539277) (lf 13556596756) (lf 47832447000599)) (node (lf 3825655833) (lf 6420178592157042720796) (lf 3825655833) (lf 3825655833)) (node (lf 1089990970954121427) (lf 9371864822732938641460) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 132507192074417) (lf 1157560355305472038) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 52228882915343) (lf 3187075) (lf 1125984577426128922) (lf 52228882915343)) (node (lf 8523341879) (lf 9298140883638609985564) (lf 8523341879) (lf 8523341879)) (node (lf 8120901705) (lf 9298077857433082495048) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456473) (lf 1071967772794011722) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 92919941079177) (lf 954858784151855150) (lf 127556637229126) (lf 92919941079177)) (node (lf 1646665) (lf 8855220874082240544808) (lf 1646665) (lf 1646665)) (node (lf 16980353181) (lf 1319041) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 891803994811842598) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112160656195725) (lf 3162419) (lf 9076545759876487626766) (lf 112160656195725)) (node (lf 33538661834789) (lf 9371720687753653223440) (lf 33538661834789) (lf 33538661834789)) (node (lf 61028197523471) (lf 9371909854331165917228) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960523) (lf 10067386390) (lf 7449960523) (lf 7449960523))) (node (node (lf 10330573028833030774806) (lf 3391835) (lf 8781343815899115896854) (lf 10330573028833030774806)) (node (lf 1531963) (lf 7600815248872875294748) (lf 1531963) (lf 1531963)) (node (lf 119311307530437) (lf 8855337975369133785142) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980582643) (lf 14093533217) (lf 16980582643) (lf 16980582643))) (node (node (lf 8191210140627843072142) (lf 3506559) (lf 137449960325156) (lf 8191210140627843072142)) (node (lf 516153) (lf 8043564129339985739806) (lf 516153) (lf 516153)) (node (lf 67626341195859) (lf 8855365009061525962828) (lf 67626341195859) (lf 67626341195859)) (node (lf 140204713140467) (lf 141303753916524) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 59926672416805) (lf 1144016568389754938) (lf 15570141288) (lf 59926672416805)) (node (lf 128107132035269) (lf 8043681228427855724584) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967038159) (lf 141300801273930) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 1071954576976756786) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11745239183) (lf 3375425) (lf 7305793436785970806798) (lf 11745239183)) (node (lf 31339772796967) (lf 7896125277042280857616) (lf 31339772796967) (lf 31339772796967)) (node (lf 8781650092566125265038) (lf 9371765740242601426990) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1157532866709061658) (lf 1957999) (lf 1957999))) (node (node (lf 10404368998033204142090) (lf 3178857) (lf 7453367393773962166294) (lf 10404368998033204142090)) (node (lf 9224227824150620029082) (lf 6862999529118679597084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 65426781003799) (lf 9372026953419035902006) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461781422292) (lf 16778215457) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1315075283132653602) (lf 819740898585133084) (lf 107763280150566) (lf 1315075283132653602)) (node (lf 1450145) (lf 8043618172535514284062) (lf 1450145) (lf 1450145)) (node (lf 122610245066955) (lf 9371900865823608832078) (lf 122610245066955) (lf 122610245066955)) (node (lf 68727732019293) (lf 1044913188003184654) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 26941189316623) (lf 1080981565829988387) (lf 9076707919149887209540) (lf 26941189316623)) (node (lf 58829040082955) (lf 8043735271623384268840) (lf 58829040082955) (lf 58829040082955)) (node (lf 1826977) (lf 1157532865769537548) (lf 1826977) (lf 1826977)) (node (lf 3178773) (lf 78074720927756) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1171593) (lf 3162391) (lf 84671790792716) (lf 1171593)) (node (lf 131403519221903) (lf 1144034160575987779) (lf 9224444001326417690692) (lf 131403519221903)) (node (lf 99740291233317385855918146) (lf 9371927866530652176424) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1777873) (lf 141296640294924) (lf 1777873) (lf 1777873))) (node (node (lf 113811198828687) (lf 3522881) (lf 9076680867865308987406) (lf 113811198828687)) (node (lf 30239992635415) (lf 9372026932528314974224) (lf 30239992635415) (lf 30239992635415)) (node (lf 7583965263) (lf 9371783754641110941742) (lf 7583965263) (lf 7583965263)) (node (lf 69826438324271) (lf 1157552657918656538) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120409073885339) (lf 3178861) (lf 9224443976037650251798) (lf 120409073885339)) (node (lf 4094124085) (lf 8043600157037493141532) (lf 4094124085) (lf 4094124085)) (node (lf 103367511432038939215052822) (lf 9298059835337991585850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043460841767092) (lf 1044932980890206258) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 125906229502117) (lf 981870486714081308) (lf 11140956198) (lf 125906229502117)) (node (lf 581699) (lf 8043681222930297585694) (lf 581699) (lf 581699)) (node (lf 138003407855819) (lf 9150666037728258162766) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599005) (lf 90169080578068) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 92919001391241) (lf 3440925) (lf 130851279847436) (lf 92919001391241)) (node (lf 7583703085) (lf 6641530507245635469328) (lf 7583703085) (lf 7583703085)) (node (lf 59928551710789) (lf 7896017206044386557996) (lf 59928551710789) (lf 59928551710789)) (node (lf 15369543845) (lf 945844441963970574) (lf 15369543845) (lf 15369543845))) (node (node (lf 29139004497941) (lf 3490121) (lf 1071939182068416532) (lf 29139004497941)) (node (lf 135802505322663) (lf 7600842268271616311320) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027399313) (lf 9372026949020989390894) (lf 14027399313) (lf 14027399313)) (node (lf 1080995317913600174) (lf 11141390374) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 85837127663781805736230924) (lf 3252619) (lf 10335649818) (lf 85837127663781805736230924)) (node (lf 16980091061) (lf 9371864809538799108124) (lf 16980091061) (lf 16980091061)) (node (lf 9076770979996205891734) (lf 9371909862027747311674) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050661371822262) (lf 141300532609094) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 100067236446375) (lf 918828887084392492) (lf 137450899849266) (lf 100067236446375)) (node (lf 125358554316997) (lf 9150666011339979096094) (lf 125358554316997) (lf 125358554316997)) (node (lf 6241755165) (lf 9150666044325327929434) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388927) (lf 10335879194) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 42333143965709) (lf 3326247) (lf 82472901722126) (lf 42333143965709)) (node (lf 1378131176279400482) (lf 7527028265980833103888) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 121509793800333) (lf 8855355984270085161004) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621449416) (lf 141300532297748) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1252047979033067543) (lf 3277139) (lf 16509747220) (lf 1252047979033067543)) (node (lf 3825541145) (lf 7526983236581629083676) (lf 3825541145) (lf 3825541145)) (node (lf 1744981) (lf 8043735278220454035508) (lf 1744981) (lf 1744981)) (node (lf 1153054011328954544) (lf 13154656324) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 86441664369572614550798358) (lf 3391869) (lf 8781397866791225835556) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 16711885015) (lf 9150548940839411433544) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 1157552661676752978) (lf 2056315) (lf 2056315))) (node (node (lf 101716168319113) (lf 1135002771931029550) (lf 115462277578826) (lf 101716168319113)) (node (lf 99135754527527676485877828) (lf 7896026211044618059816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6376087583) (lf 141296774742030) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 13154451524) (lf 3187075) (lf 3187075)))) (node (node (node (lf 25840603766799) (lf 3391797) (lf 115458251046926) (lf 25840603766799)) (node (lf 11363464596172608782372) (lf 7600869285471334072336) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 122609439695047) (lf 9150666019036560490540) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846250187) (lf 1157552657650221078) (lf 16846250187) (lf 16846250187))) (node (node (lf 1269787) (lf 3440993) (lf 7231871356900223533078) (lf 1269787)) (node (lf 67624193450035) (lf 7600833263271384809500) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368581) (lf 8855364996966898057270) (lf 14564368581) (lf 14564368581)) (node (lf 16309199029) (lf 17248878696) (lf 16309199029) (lf 16309199029))) (node (node (lf 270353) (lf 927820693310562320) (lf 9076599815166644076580) (lf 270353)) (node (lf 1564857) (lf 8043591150937750011934) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 9298122895628379537484) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578791611) (lf 9396355084) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 11068316686594672459788) (lf 1080976068271767619) (lf 16509747308) (lf 11068316686594672459788)) (node (lf 128107132035209) (lf 7822338313941447966760) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114587295) (lf 141303217193070) (lf 17114587295) (lf 17114587295)) (node (lf 3383707) (lf 1107993269600436292) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1237135) (lf 3326231) (lf 90169349013516) (lf 1237135)) (node (lf 1071961176731410598) (lf 1144046255204073539) (lf 9076843028238220197958) (lf 1071961176731410598)) (node (lf 99740291233317385788735498) (lf 9372080988917983051816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1712289) (lf 1157507577135939598) (lf 1712289) (lf 1712289))) (node (node (lf 10035389081661512728588) (lf 3260741) (lf 8560199055398266290190) (lf 10035389081661512728588)) (node (lf 65424633159703) (lf 6862891440528599253016) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436448785) (lf 7822338317239982850094) (lf 5436448785) (lf 5436448785)) (node (lf 13503584176538449985582) (lf 1157562553523453978) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 981886983952629915) (lf 3211631) (lf 91269800181786) (lf 981886983952629915)) (node (lf 4094074925) (lf 7822257242551085383708) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748119) (lf 8043699252721969889338) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440148023) (lf 909834887673495620) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125356406538405) (lf 783713201077731358) (lf 7231925408891845099558) (lf 125356406538405)) (node (lf 46734412161093) (lf 9298077834343338311710) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 9372081009808703979598) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243729007) (lf 108860778528788) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 900812294652559497) (lf 3490079) (lf 7748434228663000907788) (lf 900812294652559497)) (node (lf 11879702701) (lf 7600761199080276983824) (lf 11879702701) (lf 11879702701)) (node (lf 44535388872717) (lf 7600878308063751618604) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1107974028549603342) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1243022086335823893) (lf 3244363) (lf 11006148628) (lf 1243022086335823893)) (node (lf 9076653869361651925158) (lf 9371864807339775852568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12470404365078758056002) (lf 7527109350565335220276) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 62129856946281) (lf 1157532867514368038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 8117414157133615939724) (lf 3375481) (lf 8781451904489196240922) (lf 8117414157133615939724)) (node (lf 1564735) (lf 8855392004271011168284) (lf 1564735) (lf 1564735)) (node (lf 5973401685) (lf 9371927876426256826426) (lf 5973401685) (lf 5973401685)) (node (lf 2039929) (lf 945866983227408458) (lf 2039929) (lf 2039929))) (node (node (lf 57727112241189) (lf 1135001672419401772) (lf 127556503011396) (lf 57727112241189)) (node (lf 1468220762355195970) (lf 6862963506918730334248) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16980353243) (lf 9372063002007264231514) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 11006967844) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9887797112474236461066) (lf 3457325) (lf 9076473702282449567758) (lf 9887797112474236461066)) (node (lf 133603213615283) (lf 6715389541134645952528) (lf 133603213615283) (lf 133603213615283)) (node (lf 1695823) (lf 7896134299634698403884) (lf 1695823) (lf 1695823)) (node (lf 1117024664621220008) (lf 10805411860) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 12282224791) (lf 3424597) (lf 945864778902454292) (lf 12282224791)) (node (lf 12416639145) (lf 8043492070646436053020) (lf 12416639145) (lf 12416639145)) (node (lf 51132995624981) (lf 9372026952319524274228) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990835) (lf 13288874054) (lf 1990835) (lf 1990835))) (node (node (lf 105014032031887) (lf 3506557) (lf 108862657576996) (lf 105014032031887)) (node (lf 12819292319) (lf 6862963501421172195358) (lf 12819292319) (lf 12819292319)) (node (lf 14564368537) (lf 9298140907827865796680) (lf 14564368537) (lf 14564368537)) (node (lf 69827243630683) (lf 1157560358258262098) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 6789194545579406164104) (lf 1116992771199623222) (lf 135253487173706) (lf 6789194545579406164104)) (node (lf 114912455614661) (lf 7527109343968265453608) (lf 114912455614661) (lf 114912455614661)) (node (lf 8523604047) (lf 1114145) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 15570370664) (lf 3252619) (lf 3252619)))) (node (node (node (lf 43432789794827) (lf 3408183) (lf 135249460641806) (lf 43432789794827)) (node (lf 12416622771) (lf 9150404794865009737744) (lf 12416622771) (lf 12416622771)) (node (lf 122609439694991) (lf 7527082325669036064814) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727060930605) (lf 1157555956185153558) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 50029725442059) (lf 3539297) (lf 111060741341206) (lf 50029725442059)) (node (lf 11585104751533025091610) (lf 9371720694350722990108) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 48934106587207) (lf 8855401025763917086774) (lf 48934106587207) (lf 48934106587207)) (node (lf 16711983317) (lf 2105452) (lf 16711983317) (lf 16711983317))) (node (node (lf 1319057) (lf 1143993478645571600) (lf 909817291930681380) (lf 1319057)) (node (lf 1548473) (lf 9150404802561591132190) (lf 1548473) (lf 1548473)) (node (lf 104576584825608357357961242) (lf 9150666036628746534988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372081034555501134042) (lf 675618018558132238) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 103915460010125) (lf 963883575726948419) (lf 137455463252086) (lf 103915460010125)) (node (lf 8560262142083443753096) (lf 9371864816135868874792) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1056857) (lf 1157516373094875148) (lf 1056857) (lf 1056857)) (node (lf 3211535) (lf 1044950571398529106) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1630359) (lf 3490073) (lf 7453232280287582666764) (lf 1630359)) (node (lf 1071961176664227982) (lf 5756068777307456864272) (lf 1126010965705195594) (lf 1071961176664227982)) (node (lf 129207314800843) (lf 7600842279266732589100) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990885) (lf 17248141326) (lf 1990885) (lf 1990885))) (node (node (lf 79724190736521) (lf 3211591) (lf 9076743918260092289038) (lf 79724190736521)) (node (lf 101717107859607) (lf 9371648634557661675544) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 8043708253324154880046) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735759) (lf 1157522971775352868) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944730714125) (lf 3342703) (lf 9076545766473557393434) (lf 15944730714125)) (node (lf 8389107757) (lf 9150422815860589019164) (lf 8389107757) (lf 8389107757)) (node (lf 122609976631447) (lf 7822347331036307374138) (lf 122609976631447) (lf 122609976631447)) (node (lf 1684412239320891446) (lf 1157555959272161348) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10846928735012546469922) (lf 963857187447791646) (lf 107764085456946) (lf 10846928735012546469922)) (node (lf 1459212463857246274) (lf 9150512888952648220702) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 6241869909) (lf 8855419057754612645974) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634747966) (lf 135249057988628) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1812062219) (lf 3227941) (lf 7748542315054057996300) (lf 1812062219)) (node (lf 11879686313) (lf 9150287701274697891856) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939109294114947084) (lf 7822257251347178405932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621357445551554600) (lf 141297310679060) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1237015) (lf 3391821) (lf 11945787412) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9372080980121890029592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410953392339) (lf 7822338320538517733428) (lf 120410953392339) (lf 120410953392339)) (node (lf 111225898279995991730552880) (lf 1157540564095877158) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 34636696870935) (lf 3473785) (lf 8781532969282489057306) (lf 34636696870935)) (node (lf 8523341883) (lf 9371909845535072895004) (lf 8523341883) (lf 8523341883)) (node (lf 5973385289) (lf 9372062984415078187066) (lf 5973385289) (lf 5973385289)) (node (lf 13872528070709319761976) (lf 1157552661139882058) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10920940896786848227364) (lf 900815587818102830) (lf 137452107808836) (lf 10920940896786848227364)) (node (lf 14430052551) (lf 7379481348182792060968) (lf 14430052551) (lf 14430052551)) (node (lf 14832803997) (lf 9372081032898448162936) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 11141185574) (lf 1056893) (lf 1056893)))) (node (node (node (lf 112711552868493) (lf 3457327) (lf 6567779558648170446862) (lf 112711552868493)) (node (lf 133053390700723) (lf 7895981161854204739600) (lf 133053390700723) (lf 133053390700723)) (node (lf 61029271330891) (lf 9371873825534146887724) (lf 61029271330891) (lf 61029271330891)) (node (lf 8255283307) (lf 1157516373765963798) (lf 8255283307) (lf 8255283307))) (node (node (lf 1253401) (lf 3490135) (lf 84672461881366) (lf 1253401)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 12544200349672429731908) (lf 8855274924974350483510) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16846315731) (lf 13557309514) (lf 16846315731) (lf 16846315731))) (node (node (lf 8191075032088930599054) (lf 3408255) (lf 11006738468) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278171) (lf 9298276015816687157320) (lf 51133398278171) (lf 51133398278171)) (node (lf 13946306041455445753914) (lf 1157562558757945448) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 8560118009301034123400) (lf 981886979388497978) (lf 130855977467986) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 7527172394363048755240) (lf 128107132035271) (lf 128107132035271)) (node (lf 14967070927) (lf 141300398620740) (lf 14967070927) (lf 14967070927)) (node (lf 3318163) (lf 16778330234) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961593105863934074890) (lf 3473723) (lf 801718806245687310) (lf 9961593105863934074890)) (node (lf 12685058213) (lf 8043618164838932889616) (lf 12685058213) (lf 12685058213)) (node (lf 8191291231262545068174) (lf 7600878309163263246382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788193594314407980) (lf 10335035418) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 50031738740763) (lf 3260771) (lf 130851950936086) (lf 50031738740763)) (node (lf 138001260109979) (lf 7600842270470639566876) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232641470487) (lf 9371927874227233570870) (lf 52232641470487) (lf 52232641470487)) (node (lf 16980418741) (lf 16510099574) (lf 16980418741) (lf 16980418741))) (node (node (lf 1351717) (lf 711654507528044572) (lf 1125990074984267812) (lf 1351717)) (node (lf 1515697) (lf 7600896314765679738910) (lf 1515697) (lf 1515697)) (node (lf 121510733439131) (lf 9372062994310682837068) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 891790800672309262) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103365704188044) (lf 1135020364117164099) (lf 8781541999571487998020) (lf 103365704188044)) (node (lf 43435877294091) (lf 8855364989270316662824) (lf 43435877294091) (lf 43435877294091)) (node (lf 1827033) (lf 17248124940) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 1071984263790706792) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 11342585993) (lf 3244315) (lf 111060070252556) (lf 11342585993)) (node (lf 3288719377) (lf 5829873768000938803216) (lf 9076870056433054236754) (lf 3288719377)) (node (lf 128657491853515) (lf 6862999537914772619308) (lf 128657491853515) (lf 128657491853515)) (node (lf 15638241477) (lf 1157533965415399438) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674566190327676371080) (lf 3342663) (lf 1071934784022609934) (lf 7674566190327676371080)) (node (lf 100617327796375) (lf 7895918115857467949080) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027432137) (lf 9150548926545760272430) (lf 14027432137) (lf 14027432137)) (node (lf 140203773485231) (lf 1157552658589745188) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 51129237069837) (lf 3482023) (lf 108861986488346) (lf 51129237069837)) (node (lf 12685107357) (lf 7600977378459460927516) (lf 12685107357) (lf 12685107357)) (node (lf 135804116066455) (lf 8043735281518988918842) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 1157536168196784198) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100617059377319) (lf 783718698635870248) (lf 127555295051826) (lf 100617059377319)) (node (lf 1026937276964864197) (lf 8855419026968287068190) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6241820749) (lf 9298239994716249522262) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889967) (lf 945838394247364630) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1155085) (lf 3211559) (lf 882783596853755918) (lf 1155085)) (node (lf 16174686377) (lf 7526983229984559317008) (lf 16174686377) (lf 16174686377)) (node (lf 121509793849541) (lf 9297996777246626889772) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803273) (lf 1056788) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447049751) (lf 3457359) (lf 14093533204) (lf 47832447049751)) (node (lf 8120639543) (lf 6641539521041959993372) (lf 8120639543) (lf 8120639543)) (node (lf 119861130461395) (lf 7822347327737772490804) (lf 119861130461395) (lf 119861130461395)) (node (lf 132507191877809) (lf 11945787425) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 52231030431771) (lf 3219847) (lf 9224443978236673507354) (lf 52231030431771)) (node (lf 4228243487) (lf 9371927859933582409756) (lf 4228243487) (lf 4228243487)) (node (lf 5973286937) (lf 9371864833728054919240) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456441) (lf 1157555959674814538) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104447402149) (lf 963865983540813870) (lf 13288439878) (lf 128104447402149)) (node (lf 44535120453701) (lf 9150368779262130241576) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826911) (lf 141300398063649) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 945847190340386854) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112161729937549) (lf 3195187) (lf 97866064740366) (lf 112161729937549)) (node (lf 33538661834773) (lf 7527055287578597376016) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929465414) (lf 8855419034664868462636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255266891) (lf 17248206870) (lf 8255266891) (lf 8255266891))) (node (node (lf 10330573028833030774804) (lf 3490139) (lf 9076491721079005593622) (lf 10330573028833030774804)) (node (lf 33539064487963) (lf 8043537106642709839900) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564368595) (lf 9150485880549023481910) (lf 14564368595) (lf 14564368595)) (node (lf 16712098005) (lf 14094180434) (lf 16712098005) (lf 16712098005))) (node (node (lf 1318945) (lf 3539327) (lf 7231925407792333471780) (lf 1318945)) (node (lf 516145) (lf 8855220868584682405918) (lf 516145) (lf 516145)) (node (lf 52232909905947) (lf 9298086866831360507980) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204713140459) (lf 137449758998636) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 33538124849165) (lf 927851479636181059) (lf 130857453863016) (lf 33538124849165)) (node (lf 114912455598217) (lf 8855337967672552390696) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114587351) (lf 115459526557778) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 891820487486259268) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13892722831) (lf 3408193) (lf 7748515294555805351950) (lf 13892722831)) (node (lf 31339772796951) (lf 8043699229632225706000) (lf 31339772796951) (lf 31339772796951)) (node (lf 8781650092016033906830) (lf 7600896323561772761134) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574827) (lf 891801247240732698) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10404369013426366930954) (lf 3211625) (lf 8560181045397803286550) (lf 10404369013426366930954)) (node (lf 1126004373065261210) (lf 7527082315773431414812) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65427317907479) (lf 9372062982216054931510) (lf 65427317907479) (lf 65427317907479)) (node (lf 1135043461781422260) (lf 16778535034) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 1315079681179164706) (lf 837755297094647836) (lf 108862791794726) (lf 1315079681179164706)) (node (lf 2105521) (lf 8855274911780210950174) (lf 2105521) (lf 2105521)) (node (lf 138003676356819) (lf 8855401038958056620110) (lf 138003676356819) (lf 138003676356819)) (node (lf 68727732019261) (lf 78074453262350) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34637770711055) (lf 1117010363385823299) (lf 1044942872938086468) (lf 34637770711055)) (node (lf 58829979639883) (lf 8855401018067335692328) (lf 58829979639883) (lf 58829979639883)) (node (lf 1810649) (lf 891801246301208588) (lf 1810649) (lf 1810649)) (node (lf 3195157) (lf 6567680478356856487948) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p38635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17cc9938798a65317cc96b932792a6238a992d2ff25b14c8e0b5831f068a0e0a988d3110b212a66035806915314c86365861aa63f08bc0fa531987320faa987c4990bae4c6498786110822152c1d346c78f8612943634dfd8342073a6fdcdfb1bfa0e0a98ec6d105614c6e3e186c6a63316ac2d683a6a62f104423b4a9d953a019c553531590fe0d8a989c6af0d194c3e24c930f0c214c4625f84c10dae165297fd2ff06c54c3e1e88476a61b11dc23e86650d494c2e334861aa6131b4439253078fca23ba982c7df12654c0e2f9882512922392980c1a1041923ae4a488cc91771f8c47585f290a30c5c2d2867303d610e442888ed11754bfe43e895392aa254a404c93f10114bf64a48866a5f7075c00c83eca5f315443a24e9b918a207e493881e9d333a6c74c8382a5ef187c1d2429b85ea0a6c36c8256a5eb05b4972860907054bce093826b104e21a649a8868a5e31b4430d52ef8c4e11220aac16902a94bb67618ec107054bae7538eab07054ba632c90c29c8338f47208382a5cf1b6430d52e582da038a971c16906920552970c07911324b7e49387f08f3b1ed42e5879c89e313dc27885f2a5bb1e7c396487392aa21ca96dc6630c354b663da85cf0f394b5e3da879ca5ab1edc2d48363024e21fc969c94910494b463dd86b706c6247448f88829233252448c52cf924e2502966c3d307754b2e312861aa5931b5430d48d392aa234a483c93d120d4b1e950819891e723cc30952c59086202e489880aa57f1f0c3df87bd1b1e1a0c6c452918402385a328c6d3252112ce0c987c30f7e1ef41bf836d0966198c32886d90ede154c35186a5089e083423984711cf64afc76d86591ddd2276470889ca57f48d40b98edb007649b295dc7cd103d4ace00381d6a53b1f0c3e092be8fb71f6c4234f05908e0ec4781c7db113d19462598663032605cc3e187c10f7e1ef430185fb0ca21b443b7877125221a8c39287270aa60b742c8844f09da09ec2348f0304964a6c42f8f230f971f2c1c3889707613c0e7828f03251f0e2c95b46518966198c3df87bd06ea0db432886172539207609a810100f220743f7c93f0fdd194625986630f861ef432886a2a4af05cc947819c8ca30db425986630f7e1ef41ba865124ad3a361c381730f861f043238649077a06a41d68199107f227447088448ca3113c959819306da0dec15784b302e61f0c3e092bb0b0e11c423484111da60e1c3288e8d1c6600dc3e487cb112e0eb41de883f0c8e3d4a41fc3bd07860e8c78c46518cc605cc3df87bd051219443e5885f04960b7436587708ca30e1c0b987c30f8220fc44b819b07620eb40d484f9077a33e43288f46a58721843e992c18fa2001295dc36d0966198c3df87bd0c0617ec1ba92bb0b2133e63e187c10c5e18c467c52b987164ae295fc62f0c623672959c4b30cc61efc3de837506da4acc78292bb8dae4a72959cf0d09664afc95984ab0c0617ec2a992bb0b214afe33192bd8f861ef435152bb8716113c2348f03257313e495bc3b1096a4ad644b893f11854ace25986630f7e1ef41ba836d24af0be43ba48af924e22ba259c7bf0f7a0dd41b6925709661dd43b786d905f14a7e0199287872e49ae44587c70f8b1f14002522f82e64a1a259d26b253e12cc77a483b8fb620ea259cee10c2e154c0b9861d0c4a48bc74a923107161f043df861311e223dc3e387d31066231c0bf84b304b2131c380529fa53e495c30d86d91d854ac622083a6a55f0e2c25952ada4c62302955c03324a1494e002925303011ff649e87fc81ff00cc08b80fea52f05cc94b52a991c22322952d2a50c254a9e30984b3254b23dc951c913118d4a7e365929ea543184c41f893f11e54a7e12192570f7e1ef41ba836d253b0be43b8529b871612d4125929991922384431529784020672935d2570dae161c9355295835e066a949c173051249e6309927904954a463e087bd06f60db439287270a3a0ab2947c83f0f96217c125528d822e02d2945d23710bd4a26123885f0f9620fc0cd4e71850e39c2943c28904954a1647b8612a5072174940c93d106549fe1c481730f9d1fae49e87eaa4fb0e2432c87cea4f748ec457527991ee49de48988608f9b249c3e652758e2232a2939c70f1b1949be3e087bf04e61bfa936d267081d49ae2a981730c363bd4917926b0c3e49b2459c8e1116549ae93592310aa605cc313926ea4e30e24213840ca4df48bc936ce7b1db63bbc765803b0712109c3e7526b8c4a0dec1bf819303a20db410787c30f7a18342fd8eef1dce1abc6058bbd04021a2470b8bf7002611d23e7c40d115e1f3c934c7cd0009499e92288aea4cb491c4565263927a222a930c7c10f7a1464392525f8712184a92ec3990891496e3e187bf0ce219cc6525259833a492e925883ea4af199c76d92571cf51f5e30988f90fab1f5c3ea8004a4af00ec1c4865302e6184c47c87d70faa05cc0025255800a494e419893d0f89494608b8050a49f0ec4926c89724971f2c3e4c7c9000949264799247927e225a91cd2391da549163e7924391ea184a920c7250546148a91fc619247b146c262523b924e23d291cc4531db548de49f883ea46b0e1c1c48f1ea46705cc75552319dce06bc74a522f8caa3bba916c173033948ae0ba8246895f0e2c2575229892208ac31786b6a44f183430483b307d1) (ReplayFast.packedGroup 6 0x1efc6bc87c31ae6014c625866f1bc909ae463808b04d6060c02f426b8f7a18241c0837b197a33fc082c7c10f7a35dc16287bf1af20c4c3e18d73045a059c0bb87b30c060e041ba854104d6029c593812d26861f74433894704ce04141b188810fbe24cc43f410584861ef43df8d790f6632545c88103020a34546b682e70b361e0a64ac7bd06f60db419f833b192a05140d0933505594d0e3e087bd1aee0b143d9893110ff1cdc314922684d71f043de8d770a820b143df8d7906261f0c6b98495045a059c463803f02ee1ecc2fd838106da09ac43387dd0fe6204443f809101b60d8c03280b7028205745c848c786fe0dd40fa88c6a44f1834304837f06f6009497d48c78f7a1f046bb87c31ae6231c3158d3f0c5a2fbc9978a830f7e35e4301838106ea312c3378e07008a489a997c60d07020dfc01580a4a44f04c459348c7a44e1ef431087c10f86180c1c0837502622c9c32487bd118e32f491387bf1af21f0c6b9860d07020dfc0c181cb189602946768a82a56718843e187c1037e1922463d2270c421f043df87c306f60db412c88c724de1bfc78586c90c923d740df927b1d71231e3de87bf1af21f0c6b9837f06ea231a93dc2af05120512913c37506fe1ef43e18d730f7e35e47a888c78cde07d4625486190c2231c123870f09613c5647886129baf184c93d840a923b1f8448e4cff81ca2aba67ec011014533ce1bf837503e133b608a81db0cde01140318e0699c337646eb83c31bc5229639b83cd126e1c1e48f88a48e031c1c30b870098671b543934bcd802614a2584c8a3126a246a555c37f06f64aca22bc1cb031905163e187c1028a1acc22b4a71830607c222bc7bd0f8633f43df8d010f8233fc0a28ce10c563d443368ce30cde30cc29e860907020dec5e6803f00ae01645388b0908ae0b2c9a18aaa979b1ef43e18cfd0f8233fc0a28ce10c561efc6808f510cde30cc1bf837503e92dc631183a48d67187432344578f7e1ef468083190b521f0c67e8495045a059c3e08cff0f660e0439b893112661f743ef88250fea239c09280910be6039c09e8065265e2dc21edc01903ad05163de87c119fe1f0c67e87bf1a021834304837f06f60f6c314862d179a05146f283ef03b219bc33686271866338c0c183990e0d05163de87c319fa1f0467f83db0c5a2f3431487bf1a021ecc9b79373005a00ac5558a7102ca150424a814519c6169433686b3007e02543f987f50fee1fe43ee87df0fc21f8c45b881311d2248421c843701ba17cc35a838d08ae33ac9138cf30e5613fc7ae46b38f7a1f0c67e87bf1a0219b470380471e2905163de87c319fa1f0467f83db0c5a2f340158a71005a2aac9b9936f0c1a180c0a2844d07320e6c3598ced1866011478ad341161133b63de87c319fa1f0467f862d179a1efc1bf837503f2060c38346b38f7e1ef468087c10f8633f41bf83751c0e19bc3838c33030607e20a2c7bd0f8633f424a87c119fe15040b287bf1a0200fc04a87f30fea1fdc3ee87df0fc220944268813110623a406e814516120164619866f062e07a20a2c0b70f7e1ef468087b30bf60e041b685a9063217cc0928363028a039c0ac8b7087b71ef43e08cff0f8633f43df8d010c1a1824301838106f60f6c337866d1866338c78a8ced26d6113401f805700b229c45848167045a16a418c86b30fe61f744128125024e4d842a08aab26da00240704f158f7a1f0467f860907020dec165937326b533b63de87c119fe33b429c87bf1a021f0c67e83db0cda338c3378c330f660dfc1ba873712661f7c3fa8f151bc64d64538861d045a1c1c35981f90306192278ac7bd0f8233fc67685390f7e34043d98737126e1f8442589330fbe1fd43e18cfd07b619b4671866f18661834301837f06ea4dbc359844d03f20e6c0bb81b70e0e060c5e646b3807e015c538816726cd0f6e3de87c119fe1f0c67e87b31bca3d441ed83e526de1acc48d87df12664dcc78a8ced0a721cda78ac7bd0f8233fc6f293731ea20f6c1f28f151e4e0ef44e884c726e214cc1d7839526eb498c44a537385920b2c5e6802d15554dc66f28f5107b60f943de87c319fa4dbc359891b0fbe24cc3e08cff0f661cda359c7bd0f8633f43d9860d0c0617ec35c86b3091a121c24a867d19c633ac538844d012e11f29b7c22b045a2f340158a70a6db18241c0837b01c94dae3de87c319fa1efc680839919c619b46f283e51ea14d8607387bd0f8233fc3e18cfd0f7e34043d9860d0c060e041ba812d16121cdc9b08117126619bc33687df1866338c3fa844d00ae29c49b4c22d26cf125404a53658ad63cca9b1c22d092a1ae29b0c3190b521cdc3c2935f92624d764a48946a6b7039455553598c1a0e041bf805701494d5e26c88eb12610e461c88893107606029aac8391123238444853538d9a186a9a8c7e510314d3e0c18278a69b0bfc12b534b87264d26309888b268f24f447853458c120e041bd934381c2002407253418c060e041ba8130a67f1b6417b8256a67b185c12b533b871200e4205526f8c4a1b3c9375339896a1f4600288c712261f42781c2f702150676950819c908f211c78183aea66f0dfc1b680190026083299ac37f06da0054007820ca66708dc0c181cea633127c98c5331a606049a986c5fb0f7a4c32997c36d0bf6056a996c6d505594cae0b5812ca64f)) (q (ReplayFast.packedGroup 6 0x449b68629001e01943e08db3059615040b2803f0f7e36d43d9860307020dec1ba836d26d602e438481450e6a0ab449789310fce1f7441588250292039c0968b450b5203a46bb8d35014e0934667445b8f7a1f043e18db30c1a0e041bf80a30042007c5f1864f1dcd02063e187c126e6020401286b30f861ef4040800b06fe0db40038a8726e600946aa8493041a0034306930d08b64922046c7c30f7a183498686a881034dcc3de87c3150e4d1455a860d06fe0dec9b080811aaa124c04687e11556075c67081a1261a116a555c7c30f821ef41bf837b0c8e18543108dfd0d491f866e38dd90f861ef430685fb08fa379c22e8d8a811b1f0c3e0837f06f60044555935b039d02069b98e370f7a1f0c54387c11b664d1455a82cb0a8205943d9860307020dec1ba92270c521f840328011011a362c2448e25194e02045d585d11c3e0d7c1128c692666333c0538737168a24bc09687e701ce3c3270fc7bd0f864d1455a8165007e387a712c7bd0f864d1455a8165007e087c70fce1f012102363f0806526e6489c31487bd0f864d1455a8a8702ca00fc0428ca7043e023470fc7bd0f821f0c6d982cb0a821ecc3fa87df12661cda3f0c7bd0f864d1455a8a8726e64d84304860d07d60dfc1b6935908b64c04986445ba6e61ef43e18a870f8236cc9a28ab50a82059401f87bf1b6a1ecc6c59379194e1aa4035821f1c5a387c048845b08a61fdc71287e1088223a408285a50be54de61bf836d26014d863e187bd0f8217ec1c0837f06f60db400b8013003205740eb81cf175618849b086471b420ed405d8d8b00d2383a9b9c7bd0f862a1c9a28ab502ca00fc605822926e633f49bc87df0fea0254046848900ca362c1da9358a6f308a43de87c10f8636cc165854102ca1ecc30686091026212449980dd016e4ddc1f68629036a1cd40c9870926d54dde3e187bd0bf60e041b683b50026362c6e3815d00d22eaa9b9c7bd0f862a1c6058229268a2ad43e08db3059615040b2803f0f66001c004800d001600bc9b980950fea1f7c409893301ba4dac3848732a6e71ef43e187c10c1a18242fd848f091204146c5847708820fa430e86489c6f1ef43e18a870f8236cc9a28ab5059615040b287b30c1a18242fd937926e6123c2448493020a362c6aa83b501be372440b80070012002c3f184771c6e24e4220936b26ee0fa29bcc7bd0f860dfc1b6821f0452329c60581a11b92001c10653778e1218a439a53738f7a1f0c54387c11b664d1455a82cb0a8200fc9b8c16501be02549b7c813126a1fd29b6c60d0c120dfc1bd81d707da33f29b5c7c30f7a18242fd837b06da14a415a8da1017a05129b3c56b1b554d863e187bd0c1a0e041bf83b9001a362c0518a8700d2371a9adc6210c8d4d663de87c30c1a0dfc1c080a3150e18242fd84890926123c6c58d55020a11dc22083ea90db2554436534387020dec30480e0a6074c0c092534189f63682979c2cb0e66037c49c928991da205a924cecb1da60f0c77342098f861ef410486a49aef0c640934be38f861ef45f1862b1aed2f8e3e187bd17c635527a8c62d1bc53d2675e88e29e871f843fb4f0d9056052275ec95510553a8638c885f124b24fc4924e9785d649e2744c17102ea3a5a738c1bd03d5091e0ba87c10f7e1ef436487250e4e1bfc276827b04b212c494c82468a3f1f043de851e9cd71f043de837b06da0ab415786c90a3f147c3924e5182e64a2267fcf271e9213e47ae4c958f861efc3de8c9519fe36d2715c6190df935de3188c0a9ae73c642138f4297c718b45f14d6d8f7e1ef43e08db70f8636d4306860907de356c3158de29ad3148c3924d3f8f7e1ef42fd836d070205745d687c11b6e1ecc306860907d238a47898f251cce356c0a183c10be61cdc98288e699ff19c46364c958f861ef464a4cfd8f861f0432787bd1b66302c6aa86311bc533b67868e711d793256336867318d1061e3e187c10c1a18241f58646820b04143de87c31ae61efc6bc81870cde33cc6254b918c1a0e041bf837b003e33f40e74aaf85561caa0c3c1871e16041475087bd155e32f41308e50955f0dec1ba827892330f941d141c18f861f040e08648830f37940c387bd0f821efc30485fb07020db40068009000e39ac715815d1722187436781350dfe1bf47449345155e02e405d81451ad2093429188c7896e044a433c7e50ff51fce1bf81050f7a1efc6bc87c31ae60dd40fc8c4b0cde3bba0c3c10519e604143de87c11aee1efc6bc87c31ae60dfc1bd8c4b0cde3d44315862d1a7e2fbc0ec802b150633b4593805f268104163de87c11aee1efc6bc87c31ae604145f7862d030e312c0c6866f0c423d4218bd2490c25061e3e087bd1aee1f0c6b9810517de18b477387c1062e061c3e181050c910c5e08281eb8c4a063a082c8c7007e05dc3de87c11aee1efc6bc87c31ae61ecc0828d3f092218ac0f58c4b030606141d1826b8f821efc30486030dfe1c0436684ea83d7089c337831703d61ae448c884c820b231c01f81770f7a1efc6bc87c31ae609ac0158a8302ce08b424a80950fe61f744268105197a060c625866f062e07aa082c7bd04d600b4557802b020a2a0a135c8c7007e05dc3e087bd1aee1efc6bc860907020dec1358a8310ce2c9c03085a90632060c65e82c510fe029c67f487f82c64bca433c8c70f7a) (q (ReplayFast.packedGroup 6 0x5e474f48cd83b60182414c61d0c4a20a43df87bd0f8236dc9a28ab70596059430e862300f6183430483e91ab63384248862b0012001c7268f1309aa34fa45bce4d1e2613447a3488b9e4a3d1c73384fb1b492186364884d8c3a186a418c7c30f8218342fd8477076a191a414c7bf0f7a1f046db807b06fe0dec00c800d03a220967a88c0e8fcf188c3f347f391da20a23f2c38526951f8e364861a8fbf188c30d42b185622cfc58d80f715ad0ac61588b8501d634ba3eece8b0d5e3a1a1c8c17107211f1e1cc844c8a7339ec78082eb1d8510d63f28830856303c40748ba483cf079c51c804b14b9079e023804915dd01ee3e187bd0c060e041ba807b03ce04c45a241e780f61ef43e1860d07020dfc0f380a5150e37b4306807b0562180c22541e7856201ec30686030f8e18341bf838100f61ef43e181630f7e36d42d48319086a364c0f38539024a011c54387d3800e02823e3c44b0fe514e641487e3129e20943ee89310f7a1f0c21a8d9318d22ad43df8db50b520c640f387c11b6615041658d55014e333c158807b141e28343d9860d0c060dfc1bd837506da1cdc39987830f0a195c309844b11e223dc08287c70fa6325444581f90306302c31883950a7237ec93784e51bf22184701453980f60ac4301860d0896329c08241e783ce02dc3e187bd0c1217ec1c0837b06da039c0ac8bab01d6251c6d544358562079c05b87bf0f7a1f0c6da83190b521f046d987b30c12180c2fd838106f60db429c843501ce05645d580eb1b5616542c8874709561e0c4a587df119e136405488cc886b1ef43e087c31b661efc6da81e7016e0c642d4860907020dec466853902c60b2c0548aaa8563213421a87c30f7a0ac46d5858903ce02dc3e187bd0c1217ec1c0837b06da001c006815d0a462eac6d080bb119921363e187bd086a079c1588dab0b122f343e187bd109a33f46c9484d8f7a1f043e18db306fe0db41ba837b03ce02dc97a8ab5059615040b180a9109a22da67ec7bd0f8618341bf838100f6029454381e7016e18246e29377008e4c643f94bcd8f7a1f0c1bf836d06ea0dec05b92f5156a18341c0807b014a2a1c30485fb19fa4d846f0852326823762158c553086a04540888553086a039c0f380b7022a1f0c3de86090bf60e041bd836d056235dc086815d01c234d455a80a7199e09341278145017a36843e087bd0c1217ec3938bcc9aef0dd41b682fa9a6b079c05b87c30f7a18241c0837b01c235dc55a42b18aa610d40f380b70f7e1ef43e186090bf60e041bd836d05ee199c3b786d10dae0ac429281451b4202f4466443583ce02dc3e187bf0f7a17ec1c0837b06da05645d584351b5603ac6348ab5017205146bb80a7199e34d474786670eea1dbc126931c9a6b1efc3de87c31b6a0dd41b687470e9a34d412682fc9aef1ef43e087c31b660b2c2a087bf1b6a0c642d48d5582c62aae0918825109b1f7440880de886b079c05b87bd0f8618241c0837b119a1ef43e18435109a364c0548e38886b1ef43e1836d0bf6079c05b838102b22eac1ba813901d234d45558d9318d22ad405484350e8e0bfa634c1e7016e4d0a555c7bd0f86079c05b83810c120dec4a3c84d119b038455a484d8f7a1f0c1b685fb03ce02dc1c0815917561efc6da87c11b661ecc30486030a820b2c05d8da1096e14942c987090e8e0c642d4878326be1cca21ac7bf0f7a1f0c6da83190b52058c03d87c11b661ecc306838106fe14e43c189471296253c3ee87df0fc6204447288cf105217cc26d8d77085e1fcc2088d8b091212145438d55014a4cbc0148c0b156a0b2406f41e780f637dc21a87bd0f8601ec1ba837f03ce07e463481e31d2910d63de87c315561f744a387bf1b6a0c642d487b30f09079e0f3843515561f7446687bf0f7a1f0c6da85a900f61f046d9860d0c060dfc1ba884d089a0e341cc86271b2614e426d80a9156a00b40fa818c909b041403d837f06ea329c4268e06994f01ec3e187bd06fe0dd40258dee909b07d464a484b8c4e0e920f3c7bd0f86329c42681e7199e029c4254def83ea31a2426c4350f861ef43e08db317c6193c0048e6683cf10d40bb8aab0fba21343de87c3030631a400387bf0f7a1f0c6da831900f618341c0837f01422a1c022822503cd329e1bf837b06ea0db472044358f861ef455587dd116e364c306837f070201ec0528a870c123724653843507de0e646f6c105008e3712653c7bd0f860e041bd860901ca2ad40538ccf0c1a0dfc03d80a5150e33f46538183008a31a245bc7bd0f8618341bf838100f6029454388cd104a1efc6da85a902c61f046d986030a7222dc6bb84db008e0e346f648b78f861ef4304838106f602a445b4ca780f6371245bc0e5156910d695987bd0f8618341bf838100f602945438aab0fba22dc41287bf1b6a0c642d481630c0617ec653838d07320414023848f024a37bc21a80e709660fc4706859526cd329e3de87c30c1a0dfc1c0807b014a2a1c304860307d6329c0238ded889a1fca653c0171bd92aae3de87c302c61f046d98811268a2ad42a082cb01b9212e9a28ab490571f043de82a11865204e48f884a8fcf1f043df84e50fc31b3437e46b3926a204a22dc88106c5020630f864680f7020422d800f1cbe1ef43e18081268a2ad422d807b175601fc6c585d100fa329c19f8013000e) (ReplayFast.packedGroup 6 0x2daa56bc7c117c64a7456b4ca188aa3cfa125c1750495225e49f8897075b0e1c1d64bdb97c6351c3168bda9067060430993471065327e64f93651d09327e2b485651d0532663e187bf00f636a43a58d28992b0e1c1d8868d191731e444c456d8ada1e6446f88ed12b9322601d87d098f70e1c782922c956b1efc3de8ab5150e349c3a48d2498f3249c4884c6da46e2232634c66d02092ad63df87bd156a3482631c75b128349144a04c1b82ea49e2601c7c30f8235346d3863118052f363e187c11799303e1c38173033930360ba8e969817249c488868e98133d842808e6e9803363464c86831b0d2ffe3e087bd00f6368c3158d4a97f333943868d8097c71f0c5f14bf789d61bf25d6cbad1cae33b41458eac95571f0c3e087bf15552f8e5ff929d1a892d163e087bd00f62f8c5a2862f1ab12f66316862f19152f366518bbd0c6232225e5ca0d0f861ef468d86831a392f1e1c3924e97874a9425a4bab8f861f045d58cf919ba18b466f48c9919212d25d6cced05120a3c7304bab8f861f045e48bcb0c562f0a5d2d2a103352e1677d837f06da0dec1ba92eb24f64bb25afccef178e18b46784b4797ee2fe43158bd8968b1f043de8be318192c6e3c7868e81c71f043de80e316361c343858c7896371ef43e080e3028a1c3c650490f927e243a56bc62b18012ade7a787e71e312ad66cc874b1b3523ee47d8612955736c460486311aa52a2675c8f5d05123c2a543c7510e9a00a2531c4271cf929863408a6300d22d7a52fcc1b0d02305a51ccc3b0e96318a506c6890d0a01ea47ac8f524bd252e52f8a7b00e628fa4a3c173258d24ce48d8a4500e6298248dc06900d62d723f8c1050f861efc6ae8681188a19bc6af47cd826a01e400287cd0fe120660b180a9058e037a110c0df0796088440c46e3844a01149b846b98dc61bd430d422b8f7608ac31786b8814308e405049198bb21ec2071cc7b24ea327a011c02301c523de2548241014523c6196878a918f125c98b48a5893e16b430846b78f761ada098c16b0261222e36a84c4908f187c48c47d3819a0b443e948298bea17e422548258a8a177424c861088730e3c2458438902f17cc7a4814a87030dcc30283810ec61e2a093c167008e169c09347fb82c60c5402281268ff30164194931e8fef001495d80fa8fa715240704731908e066a012c02507d902063e187c107a6020227fc2c9036d13c6369926084d7110402e4221911222a2096c06b1c59029647687f880531efc3de87c11b6e01ec3d980290c524d1455b81650596150439b8933126a1fd4052803f025a007c9b48a88803f1f0c3e083810c1a0dfc0518021003e193a096c0a5007e1efc3de87c11b6e4d1455b82cb005218a43d985410e6e24cc49a891b0fea059403d806502422a2403e807f1956363c11084870d0a1ada090c22d092a0242052c7bf0f7a1f046db9345156e0b2c01486290f66150439b8933126a1fd40b2807b014a2a2411684950242019404941218f7a1efc0528a89025a01ec24a83750c060e040988b470f8236dc9a28ab7059600a431487b30a821cdc49c88ed102e24cc49a88e702ca17ec1b68dc71b8a372406e8121016e17cc0ae8143175904b603d822d0f661efc3de87c11b6e4d1455b82cb005218a42a08737126624d448d84950d6e19f43fa8165070218342fd837f06da00340058009000e024c0ae847d042a2eb46c78073195502961c0860d06fe1f4c052402d8d921c92014c3750c060e04014812d10521efc3de87c11b6e01ec3d985fb06f60db49a28ab702ca0b2c278800d00160024003815d175a13fc6ad84910c5622947268e67071a02ec05c826b1a7e00b46d28d0109aa0ab46ca824d118d13fe2788009001a1efc3de87c11b6e01ec30686090bf60fa401287e7181e148c316888a89e31ef43df87c11b6e13c403d40298f7e1ef43e08db700f600a4278c4f11ab6489c41240298f7e1ef43e08db7268a2adc1658b4700f61ecc1c085fb06da0034004800702ba2eb40148d5b0c5622947268e671c520e3405480bb026a00b46ca8da51d0e12dc08640298c1a182401483e889e31ef43df9345156e35b41c687c11b6e0b2c03d87b3114900b63df87bd0c12180c27588b71b2900a63df87bd0f8236dc01482c90596303c0168ab680530f543f387bf0f7a1f046db807b0f6618242fd8029156e1504278862d181e00ac544822d092a1cc439987090a42369427f8d79073236540548e4b11e2391a27fc1630b4e011c04a87fb0fee222448f88ef102a17cc27f80dc8e6301ec24a822d0f7e1ef43e08db70a82058c4998939126a23b43fa8817012a037c02380a91af20e646ca44f18f7e1ef43e08db700522adc2a083d50fce058c03d87b30c1217ec7268f470e6e02a449989391b2a24d4476839911ce205c6bc80dd091a169c05b84f10a463692014c3d50fce058c41487bf0f7a1f046db807b0f6600a40168a89181e08b424a862d1e8e3c944788f530e621b2449986fd126a0e643fa8d79008e0252478c7bf0f7a18242fd870909f214846d248a5892218ac29e88a490531efc3de8625105233cc63648298f7a1efc41486fb19a2189430e86230f8236dc306860906fe0dec47b800d00160fa40e888f091ef1efc3de87c11b6e1834304837f06f607641f788f1981e2f8c47848298f7e1ef44148d9491e3)))) (q (q (ReplayFast.packedGroup 6 0xf3438388e28aff0ef41d145758aea15fc3084f0b8c3e0f4c1d14f05851e34ba75cc9071e293ab627284c09d571b5c2624e9fa4c60e4a74bd26b07253a2e22a8e87913a0ec2742c259245523d620588af11e939f625086c29cc3126c3614e578cc6356a726c6af0c6d04a6086816b02521842725c6cb1099391e1f292f68eeb0a3c06447738eea18643b94317862e38e622983b09c6f0e243ea4e258026005c8244e1f851e48b2706c809019120be41783629c0f4994207428d905e21e2140c28d0502221a45fc8bf11c537f618b83ae9bf3108c26383a69baf0e242138dd69bdf187c97b83a30a8616cc3084ded8aa612d26f0c61f0c3537661de84c70749372638b8631033537161e183ae9b6f189c0ed8db7035206326dbc4230ce20e8c1de8636927b24f43094db588aa102c93283b09b67131c1d78daba56a12c26d2c7d51b47218c91547898d96198c3bc87770f4a1e241c14da184ea06ec0f54d9b91c60f2e38383ca9b3348ac05584b09b2b189c0c84d938946028a196c5bd065a04c2498c9311b1f4d743c14d8d888e0e9a6c5c34f02b9360e22a8bc69af309643814d77884e13441cb417b835205ea6a0c1fb1a8135761308d5c9adb12c494c922a9ad313444934d5da4564a0c0c04d5b8d961f7a6acc8f31aab249438b4d538cc6244a676c8bb12b92a763bd86ad0ce92a6642b87d894c3189c1d34955871600124a4c427072d24fe36c82f704a924f695484b0926b102c1de84230745249e258891fa55a0e5a489c6cb2595242e215840a920b159c25a48ff88aa0ec247ec91d11c5088629f822091f3058c99846e389261b8a477c68914c121fe188887e848f0e2c12348ed8f724bca470c16325a9237e54c8a9c9113194467648198a762062011c2db004510e62cf8438872f0e141cb47378f721cda39ac7b90e6904960b181248247058c09147998f6a1e623cdc7b50f351e5e3da8796811f059c0474395870a0e521c9c38507251cce3dc87328f031edc3c0417d82e205f21d7c387075d05fe0b8817e82f705c40bd409582ce0252048c1670121037e0b280de81b7059406d40dd82ca03723c1c7b70f051e163db878488170e24205440d87121032204c3890811101e1c48406881f0e2420746b58f761ad242dc88910b5214e444885291af23b446f48a791da235a43dc8ed114d20be476882e800b21ec002486590f62192407c87b101d201643d8804901b2384406480391c2200a330c91f0cc122fe48f88be9173247c45c4857923e215a427c91f109d235649a88d4919f24d446748a3926a228a438c93510e123764a488dc90eb252443a403d92aa00f246dc95511b5208648988209003244c40048e9924e242a3f6c9270fd9239e49f88fe91cb24f447e4661920a1982309c8f90c2517ce47785f291c723a42f9488591ce17ca441c8e50be51fa647185f286c722141b147d991060d8a01ec7e9007900163ec80048adb1edc2e287490b3615b2258c38b096112d61c584b4828f05840a3414982c20522049c167012509260ba8248833705cc0cd419782e6065a0ccc17303310ec61c383b0829705840a5447f8cb611fa115c4910455231e2eb88c692331ef448c4d4d8f824be2478c7bf11e102860b780a08243059c0904d4b8f764d8a6a3c54b2631351650692be813f05bc04f40a382de028a095c16b025504be0b5812e82bb05a40ae415982d20562362c7c30d891b0e3e186c28d831f0c3604d438f7648a2072c16d01c903860b680e08f631ef43d847458f821d120abc16902ad056e0b4815a8f5f1ef43d747ad8f7a1eb23d5c7bd0f551e2e3df878a91ef05bc47b47d382da1f4a440c1b506c62204424c93510913506356844f0d4d221e1b185f3260e221a43ec87d06c534fe1b18889110d34d604b805e9a5f05cc94a49118cbe195c8e5447f8caa47a223cc6132476244210bc47f0bf211e2108c21106d2085a693c20108ba1f32692c03b084e49f20e0c65d0caa3cea0c3c1c1030d2c6e32d8b1a9a3b2fe450680e29a030e1c680485592aa215268dd247106934060b9873099fb1c9c1558d6899b305d494d48c982ea1f043de872704f62322668c7c10f7a18242fd8cd897f333443e087bd17f1232630988f924f2238454388c8833b0e1c0b9865b19fa06741d84cfd8cb60e1c0b9831698c7196c3c78c62833b28340ce4cf98f1e01ea677c6570cb63d6a676c7c10f7a18242fd837b06da0ab4291872a99cb1f043de87270e4a337e13d84ed18f520ce0b8883299bb14041d84cd98daa49043934ca199422d12669c38707163c8a5b5c36d06f60abc3e086090bf62eb4294814519a61c2c66c4a6d96d601a453647cd806e1f32668c7c10f7a3344939814499a31c2c3888ce897c32d1c7734b899e561abc7934b6f8c5a2f82537cb6f00d229ba53ccb8900d229e25a3c7c3168e3344318862d1a8133463e187c11b0e18bc6a14ca199422b5a667c5890841329e3df87bd0b0e1dba494c913125106060b881809287244c4a14ca18e222eaa602c58d09652fe65fc8d8297bb1a0c7b04bb78f822eda5a3c7c30f822d1a5edcbdb1df52d7e3e187c116bd2f662c6876e979b1f045ee4bbf994e32847954bb7979a2f645df862b176d2f766018c050c562f72655ceab04023bd25edcee109f23b4a56bc7c115ae2f6a653c45908ba3c7a5f1ca6d00ce) (q (ReplayFast.packedGroup 6 0xb49578ab6886b1d1c30185fb1a6d0afe03d87c30f82183430185fb1b4e34c46b78595020e0424225844901ce2d045d3803f074a0d0c2e981251d86208c9a28d9d1d7a2ac405d814682073bbc0668a1100f61d2c3a387c30f8219cc0818d3118ce0dfc1ba836d05f649bc0f84103819a284403d87490e8e180c2fd837506da040c073859505fe3262081c3bd08460e8c7658eef0c520ef45088423074601ec08187911ae61f043df86090c06109c78f84f10d922fda081ceef077a108c06683a3086a1e4c29e848b0efa1ecc441810325a60afa3c9cdbf084e370221aca631d050afe3a383bd14223bbc03d80cd0e921df43bf82bf0c5210d42138f1f097700346ee44358c0617ec2c7807b0f861f043df87bd1e2210ac36686fd024a3b0c3928b330e1635ca15fc4230f862ce41d18125086610ac78841039dde03343be853d0f66122c3f48ebd117618c43398423142201ec3a48747077a1f0c30486030bf60afc21a858f19320e8c0818d73173e1e4c38581471b2e02dc2924435819a3bbc2118a1100f61d241de87c30c1217ec1bd836d086a040c0838b9f0686051c1d180b71ae61c343858cf51b2e0ad400c8528886b108c77780cd142201ec3a4874b0e8e0ef43e187c10f7e32641d18d730e16348c25d8ec30df90afe49c895d00f61d1c30185fb0e121ccc1ae82bf058a4b5c33e84350b1e1b4c98544358f860dec1ba8bcd1932317c67a8ccb049a4d3a066ceef0cae284403d8747077a1f0c3e087bf0f7a1ecc30185fb06ea0db45058db1141214f4555858f1b522a1c2e28c9f1e2a34cc07389070cea19dc211848b0b320e8c066870915662d0c0818ba9086a1c9436a82fa9567058c18a804b260510d63d9860d0c1217ec0b0834311761fa44ae8ebd25ae05240a3867d00ca02dc23d85231a8a4db492d40cd8f861efc30187470bf6163c6d48599193e039c03d85c50f8236c43d986091ae61e4c386870b19f6367c29280b7019a03445598ba902ca051c21a85f295574d4c30c8aaa98930dfc1bd83db801a0f6a555c7bf0f86284430d87470cd23bbc5048a0b0cae23cc78a88e7120e19d433b8aab001a3752555c3bd155618a41bf837b189233846db81d89893001c9bc808c942328446248eee98c31b6c17d4c498c5619bc3368c6b0e961d243a387c10c1a180c2fd837f06ea0db46d782fb24de07c4630938f189136be3a387c10c1a180c2fd8d131b5e4e3e2248d378fce163a635c7470f821ef430686030bf60dfc1ba836d18d604140f8844924de1f9c17d858f1a6d1c4e3c787129b5b4db46004a119db618ac3a383bd0f821efc30185fb14223bbc338938f0b1e36b42b28ee0a71f183430187bf0f8235d43f3844894233bbc3e087bf1422197c1c4938f1d733ae433d538f8846109c1d18ecaa71b0a2463d4eaf9d5e12cc78d538b835e0662042c08508ed3b0e30185fb096e163a123c7c10f7e1b2437e84c71dc2091c7615317a62e09223e7c3890f9d4e2613d825904a549560d492549e670e2c1c487e71e6536be3e087bf1b5a1d2c6954d378f821ef46d78a871a6d4cc61d68ed29aa34cc477a4d4f8f7e1ef46828d510e96353a9c3c17126c14e166d583b0a7071f0c3de837f06da083c10684710d45329e36b8ca6a7034d540c0537f8f861ef423486a2a6fb20ec0c0537b913a0eb29bbc21326e70044107536d86fe0db49b5c013003208529b4c42307254d9e41c817ca6cb08040cc5363806e1f529b0d34907294d7e9ae8882a6b7191c7734ca382ea184a600cca30f861f043de8c00a6b3159425a53478d0232929a1c9292509320e0b9924298ff31fc3e187bd1906321a9a0c65b26670a1c60d529186fe0dec1ba836d25224baa998cf010f1e3bea641c68119054cbe7ab878f1ea519fe33f8612a63b00640e74b859df63b9c3c792b317094c664a992d6a62f4a64957530782fa20d641a923703353a36925819a99572efc6554897912e22b2655ccab1d19297e3e187bd14bd32a62298ed2994728343e187c10f7a328c3408ca89e3f3cdc78f83c31e21297e9838a5f18394c1e50687c30f7a314c3418c56976f2edc5068b469d3f0f0c74f5301a6ea0eb274fc3ad1d3e22526f1c3c3269537366f181af1b991e1618c85a9129e1e1297fc6a10f614be6169874486c3059c47188851e861acc049836101bd4bd619481f4a5e7006410852d58a96150c1dd4e1b8d5e3ae433c4e199c32386c30852cb8dae162c26152c7877a192a95fc45308154aee27c83b09ccf178c23a4e659cce39941c152a58f064d7498a529b89fa12c2793c4271e4d4a562a984c2a5070a240cd527d851e066a93dc4ed11af131c260487991ae21e293cc58b1d5549d6145824a9c070c8c11783829c03380c7008382a4e71b2c37c8776832f0a240cb526b851248aa932c4a1263549862a780e0a4bf08ec361525584b2063a927c2891d0b066c0d48e84a48b24a44214e859d0a063a920c13301911dd627e8774a47713e41d75229a5fe1e6a913c27304a51b1e31386c7047e08ec0c64f5b871249ac6bb41c9839209d613a81ea9ea3154c9574f4f894602827a4c4ed07613d1e36b84c30982142c2ba4935a4aa05f215bc45512690ace15b8367056524d649a83ac9e770f0c1c94f27881a154c26184c7072d3c9627283a49e47188c27283a69e1b154c2768eaa8e0f) (ReplayFast.packedGroup 6 0x39c17f80d30bf605643c9867d0f86239c5258b7e955718747734a898f2619f42788d50903b18545558ab08f271f8455a85530c2a1e4c558844f01a6329c1ba836d1512019417f8ef508d202340fd9383103a14e40d2933c903b397c73d803710392ad630a8793083d2ac62c4841e8f271f8455584710f252aae30686170fc2104426280d30c2a1f0c3e087bd0c1217ec1dc8529261a1c9c0d2938295133bd43f084711c2d298e5bd8b69017a2a6a3f0c615194e0dd41b68ccf05fe185466792bd194e1f84525c6170f821ef41bf837b06ea0db477a8f010a724cf413d89e109e21c944158ed309da067497549e19dde3bd46a8807b11cf1874458c6af1dcd1f863f088b106da185495e837f26ed1f8630a92bd1de9034e30a8ca706fe0dd41b687e1257a333c17f80d30a72003c1098ef511632f2c63f40d38fc2034a44bc44108391f8644b851d0fc1225e30b87c10f7a1c943f0c6150f86183400b87e1002a4e0c98640d38c2a329c1b68375199e0bfc99e861704aa034c37d84c08fc3185465386170f861ef430485fb06f60dd41b68011001e4e0c15a85290d4a13142c482ff267a2eb429c8b6b028a335c5ee8c748a3f183421186590bf611ec3e180390a3e1abc458451f8c1a180c224851f0eff187c773451f8c1a180c22484230cb21f0c3e08ee70102191c76983bd053d12ce32c88f487b71834301837f06ea07d42258df708561fc477a429f88aa225c99d41979dde3b6c01686290f861f043df860d0c12180c1bf8375032e0f6c2248ecb07d2109c69c8d3b188618b40f88bd703061bfc366829e87b73b4c3e087bf0fce3b8414f84730dfa2f6c6d941978c521f043df860d0c1217ec0cb83e90fce0a7c37e839908e614845ed83db0cde19c46b3447399a2091a1edc7c30f821efc3de872517b6367c3398d64853f182430185fb06ea0db436486cb0d9e14845ed8f010b1e0bec55a41979db6196491a802d0f86065c3f3829f03520f6c4f0863711ce23ca1edc6af0cde3bd41ed800f266a02321edcee11da61efc30485fb1cbe148c27d8d48853f076c3e087bf031a0a7c3378b6f1aad0a7e31487c306fe0dec1ba836d17be48c4104d2eb001637520cbc60d0c06112476584270f861efc69c866f1a7903362638394805b1f0c3de860d0bf6033401692350efe0a7c1ed86630d4a1a8c0fd847704123b6c3e086090bf60dec1b6861b0dae1b440cb852119fe0abc5448cf0832f196491986090bf60dfc1bd837506da1b5c36888f30a4248dc5ed92ed1df64bac94e819687b700b41bf836d019a18342fd84751dea4ddc600429f8efe00b406687c10f7e1ef430685fb06fe0db436c851f0c36198c23a829f10561c941ed820f0ee6300417b84b31d750a7e525860d005a17ec3bf86d90a3e186c3318475019a1f8427684c50eda162c12b84b308e63cac75d829f181111ce27683bd0f861f0430185fb06fe0dd41b68c01041e067c14f8b45168e11cc0ac86811d022e9c69880e926562d02525c60d005a17ec3bf86d90c36198c23a80cd06fe0db479f8c0114c637723f0c02d0c1a17ec3bf86d90c36198c23a80cd0f861f045258d8715561f847954aab8f821f0c6548d869497183401685fb0efe1b6430d866308ea03343e0860906fe0db45c487e11b0214a452586af18023794531c0070425292e0048de68fc32efc22987e08a3f17ec016860919a214843bf86d9019a0ef43e187c10c1a186c331847517b62ffc6c08d9d0d023bd2239c3bd15ae0eac5a3402d805a11cc78044b98f821ef461944738972198c95e847325b61b64777837f06f60dd41b68edb25da385c1c4865902ea184c01c8e3689733bd4066860d0bf62ac46d6412d8c5231245a3410385163562066c10314c612e431580cd0c6200b478085530f821efc3de837b06da1dcc76d812d09e21b44393851f055a0bdc2598e750ace3ada096c62906ea0db4096926f05f104b63e1837b06da0bdc1578017175a31245e4410394c618a41bf837b03a212e4318862b077a1f0c3de860d1556040c5a38013001a4cdc05186a9177a04b45254aab805a298c78084b90c1a17ec5558ab1802611ea555c7c30f7a0dfc1b684730cc608343524a63803212e2508ceef1d2a078c6fb4a05808e4c0a25cc0cd0aa618a43e087bf0f7a18242fd84b90efe1dcc36887270e4a1bfc12680d30a4622243f389f180163382458c9f111e91f867168793800e379a3bfc02d1e0112e60168f010d961efc06685530f7a1dbc769862b00f6198c77d870b0c1a17ec23a86290f8618249248edb1dea114c3f385211afd0f6e01683bd096e162c1d284b31d5e0f0c75941038c52312499b8bb6819b3bbc08183bd019a108c1d183da886b3d142138f1a87b73b6c15fc4271d95040e32c8eda819b3b6c1c4862b0c620ef431487c30c1a180c1bf837b02064a1495180cd089249241ed8bea819b0e9426380cc82071f0c3068603000227942068449074a22c426392a3019b4abc3f38ee0805b0ef43e187c10f7e183430185fb0e8e284403d8eef0cae03343a587490efa1dfc08182bf005a11246b5858f0fc21f0c30686030892279c4f28f1524c617ec6b5858f00f61f043de84c709723b0c3928d650e160e5c78c402d874a10d479987c3140a4a1495184c7071a1f9c01684ed095e3b82016c07b0f861f043de8d970e16))) (q (ReplayFast.packedGroup 6 0x5c016808707720dfc00987c30f7a0db4096820d0d5104b61bf837b001a075c4fe8de6805b0dfc1bd8193001a075c30680130146005c02c836d056a08241dc8ee7005a04b45a28bab1df617ec1b6815d0f820a3c3868a791c1d08261bf837b032600340eb80171dce0dec1b68193056a32846f440d3877a0eb204bc38511f5021e3e087bd06f60db4395932d0e49021669680e91679016630a87c30f7a021c35286a300b218342fd93370109021e02c8edb010e016430686030bf60dfc1ba836d012e187c310844903e23bd45c880d300be11d45088a5f0342083a0e0d28102fd025e7778623012e070478b409784121abc04b42098c46070478940978c4a183402c86030c46112467982bf012d070677a86230c4a33cc213860d00b2180c22488b1012f021c1bf837b03b201643e1860d0bf60db46238a111a6a11ec10987f1141a3242043ceef0c62021c77a86af0976109c04b86231e25025e30f82be810f3bd421a86311dde1abc312805903821f0c3e087bf0c1a180c0438e9d1e6e05c430f864f08923c441de89eb2695021e77a8435005218c43418eef0d5e1ac404b877f0c4a016430b87c10f7e1ef43d9860d0bf60e2447389ab1abe324c5f68d7513d211ec1d9808705921c946b38b8f0e1614cc0b083431d461cd449d8d3f03c208224d5c0590c1a180c1cd844891cf1f0c3e0864f1dea3bbc45886318c1a01642fd87bf0f8610d404b8d8908f6004c3bf45398e163bea21acef51dde239c21a87bd0f7e185c30a876f0aa614e430680590c06188c22480971dde3bd40e082bf07121f0c4f283ee886b01ec30e85390712183402c86030c46112404b877f1dde189477a81c10f861f04318932f086a0e2402c81c10f1e1d247518d7302e20fba318c07b0c3a0e2430680590c0611243e185fb09e2163c3188f131eae109c3a48d6a8c63180c02c85fb09e2163c30b87bd0f821c9403d860d089207043e189ab0e9210d678d84351ade2fac5008631072526ae3e18d850766300a3f2c03b081d0fbe9338406812f1dfc00980970c3e3bd425d8459089e1dfc71489fd07aa371a04bcef500b21f0c3df860d0c06112404b810513561a046b840978fca183402c860308923bd425d8459089e1dfc77786250c1217ec1bf837b06ea0db4213842b1c323c4c6fd89fd07de025c679805e93573bd4777860d00b2180c22489ab141a1dfc3e1936d192128064f293488fcb183402c8603089212ec3bf8eef0c4a3bd43e187c10c9e0ef450089ab0c1a0164301844908b207043e1837f06f60dd41b68aab1d32109c4f287e4955701640e081711556109c3f24aab8c1a182430185fb00263862504d305110928063e187bf00521a0415f8d7093fb4db45db49ab8d0231a225dc77f00b212ea3bfc0591dea48e4312837506fe07c402c860d0bf611d47778ef50f861efc30189ab18aa362435786710efe357a4d5c62506ea0dfc0f880590c1a17ec23a8eef1dea180c4d586730fe211241cd861f17c126ae312837506fe07c402c860d0bf611d47778ef50f86180c62986af0cda1fc43bfc77f089123260b88e9488f311e458d4713a6861c4a40ed28524ee48aa29cc0591db5034e1bf837b001a4c7202cc05906fe0dd429c4059903a0e2c02c86170c2a1f0c3df87bd0c1217ec069937f0d461a94769844f27063bbc464852117b60ec49238a090aa61dbc780865711e628044d5866f13f9282630a80d326fe3b4c3de87c30d46113c02c86170d4a4e0c4648bdb251e2072069c0d31de92786317817c91931f043de86090bf633f240ec0591dc1034e02c8ee10c2a3bbc32a80d3103a2aac1c587c30d5e1efc504924311d219d4211861713c21ef43e0872509da23241bf837b06ea0db420f8553156a4bb24f0c0d30e8e19f44f0481d81a63bbc55587470cfa2784357807b0e92195430b87c10f7a1c94276881d156b1f043de86170e4a13b4415923315130e2c5e14a4b80521f0c3df93471935207625a92a30716189474492848fc301ec33680288413195470d861d1ea5034e30b87bd0f7e1854069876f1e01034e10480d31e01082602c86030bf6164c60282088fbb1abc4d6420986fe0dec1ba836d04111e4e0b992a1252d034e30b86150f7e1ef45ec40599dde1e4c473805902661e4c33e87e10c2a329c1ba836d0fba0bfc069841114961f0c3df837f06ea34cc6888673187a14e631281f081a704cc3ee807b0686034c30a8ca7151201ea069c6170986131430a8ca706da0dd417f80d309560fc430485fb0a521c2440e85390df6095240ec07b0f861efc699856d1a511f763f080d30c2a329c30b87c30c1a18242fd837f06f60dd41b685891562044c40e84c509860bec2358529073a20ac003861d0c4a0fac0e78ce11d2a37345ef40598fc2034c2fd836d156a1f7402c8ab70c2a329c3e187bf17522b5c2c48b9f0e923c0256bc7c30f7e2ea41ba836d05fe3a3c3a58b7e80b32ad473d87dd0f261a0c56b87e101a6185465386170f7e183430486030bf60dd41b6858915620434089881d098a130c17d846b0a520e74415844d270601645b0866f16992b5e3f080d30bf60db455b47dd956a1e4c33e87e101a617ec1b6807b005219b408284110fba2ade041815c8fbb01ec014866d020a19bc3de837f06ea2d5c0f881f500b2188408687dc956b1854653836d06ea) (q (ReplayFast.packedGroup 6 0x4a3c043807b1df61b4c7708619003e05ec9bf8ed30f861ef4352938309da13ec0168e5e80f7007c0bd80870c324af49bf8ed3070e3c040148a87089e1c243018ee117b64ada014c029020a1cc2014c029030e3c04777865706ea0db4479924700f60bec082c24306f501ee7808eef005201ec00f80870c321f0c3de817b0d4a4e0c95e937f0f7e0dfc1ba8d330e9234a42088d110ce630f40f881bd256604149244187810e186400f817b26fe1f0c1ba836d19a631844ec40299dde00a44648187010e186400f817b26fe0e1c76941879e02195c02c87c30f82061c32383bd11e6491c0dec01f02f6021c30c92bd089e4dfc99841878052007c0bd80870c324af4227937f1e02016477786571dce3a547698171070e23cc78a924725020eb41de92490c5e0e8c2208a1102f900a6777802903b6007c04386190f861ef40bd86a5270601640d0818c805300a40438619003e01643df837f06ea0db40c381bd020a154c20f844103ea194461f41bd8c12183400f80870c321f0c3de817b0d4a4e0c959937f07d201643df837506da002c6708d0705f6093c0d0818e830f00a4780801f010e18643e187bd02f61a949c192b3257a11c49bf860d0c120dd41b687490cda04141f486cf05f6061c46392491a09061e1ba836d010e1b3c17d86090c1a007c30c87c30f7a05ec352938325664dfc1f481871ce2338468141878c12183400f80870c321f0c3de817b0d4a4e0c959937f07d21f041ba836d0d9e1b3437382fb1a1a340c689862b116d041600f80870c321f0c3de817b0d4a4e0c959937f00b218343048105074629841f681bd0dce063a082c01f02f6021c30c92bd08e24dfc78080590f7e0dfc1ba836d118e11040fa8651147100a600f80870c321f0c3de817b0d4a4e0c959805906fe0dd41b68029020a19bc0c3844103ea3104328c191049e0bea0c3c18706f7021c1bf837b06ea0db436792ec830f182430680870c32007c0bd937f07d21ef41ba836d04860bec9248d0882f73bd404386cf0e6219441c58f0119de23ec309883b25523bbc3bf802900f61f043df86af0cde061c263870104b2021c36786c91e0201643e187c1170a3b9c74a817b0c91061e3bf807b005219bc357837506da021c36782fb0d92194478087bd06fe2e140f892af1882154c0c3477f810e1b246a8473186fe0dec1ba836d02ea4bb2358c4230d53113c20e46519dc2180e36680868bf7080492b44f1810a2e8a239c0eb16310e4601887d4810f021c7774247990a321c3a48c80830f1ef4543874b18c9021e0438186833b25043ac41878d52016430d40879e02021c0c3874900f61f8408286af0cde01643e187c10f7e18243018ee70dfa1bfc32384c704b20ef41cc8ecb070a0e4474a926f170a4acc32884ea830f3c040438a870cfa007c3e187c10f7e1ef41bf837b06ea0db40148d510e4a1c9c276827b030e1a0c6a28d3305f620ac975929108d6067476941878cfa00a46a880590f861f043df837f06da091c1078187194a113c357847326b5091e33e8029048e3542239c7bd0f821c9433e837f06f60dd41b6820f25d6061c67283b31da5091e7808087150e195c02c87c30f821efc3de837506da1c9c415827b05f6321469989db033e1abc3248c1b1e11061e6a28a4a810f016400f80870c3619f43de837f06ea061c6a8926f00f600a408281f10cde091a0c3c0871e02195c3e087bd06fe0dec1ba836d0e4a1c9c41584ed04f648cc9758f01033a3b4c2788a891dc1021e3e087bd030e1c9433e8f01003e01643de837f06ea354477d807b00520414043866f170a186c0f88247882a31920c3c3751e0201643e087bf06f6061c37f8efb010e2e1413c41878f821ef43938059030e19447358472830f1f0402c87bf0dfa1ef4393837506da0bec78082ab030e13c4123418780b2183430485fb0a461f9c25b818707d227c46a746a9803e199477a4631872a4d540bf45398882211a299c1a9031d147e235842089770e143eb44b98db6131221ac5d306864c9a071c0e3072d0f6e3b6810a8593254c3cd42bf964a2e340748d0e832f162c086414595762d540788b4e825b036444341058fc20412071c171269102360b98ba4810f1abc67c408187124a9a016c7c10f7a2aba00fcedb00b21f0c3e0837f06f60dd41b6802d0102065c7698eef25d63b9c0088649256620c400f8e17034207c422a808d07b63bd428f805e810300b41bf837b06ea0db400c92ea805b3b6c02c87c30f821ef43068603032600b43248647025a005c0098081076a0edc00f93790892021c35480e31c663d747b08d730402116464640e386f60db40c98087056a1f0c3de86a90bf605745fc80e31a3a39bc716828f028a2f8a096c0590f861f040168647077a19240d4819302e63b6c1c48ed3025a003c72f82091df6222404384b909da09ec398420982e614041478730825b3b4c3e087c300b200b4324819326f2385c0468caa805b016401681971dcd00b60c9860d0bf60dfc1bd836d002e0034009815d0146075c01683b5076e04b46e3837b06da064c04382b504120afc5af420986f60db40c982b504120afe6e5828f1bd108263e187c1028a339c5e2862d19d105160a287c10a7229ba096c37b06da064c04382b50bf605743e0837f06ea38a47328f5317f20a3c0a28a6d0e1629ba016cee70326) (ReplayFast.packedGroup 6 0x4b5c38489231a524c6c3148d031a5618fc68284930a7e221a681c16d155a33fe2a087369247057c69f892302da2ab40b78a770c160de424a8b8f110e18a42a087451a5533f60b48b7d0ba60d0c0b68aad02de29dc3da860b06f2057c16382bd05960b0c5e98cd51a5632cc67d8d29092a33f43a286f30e121c7c68f92d71a4214bc6764cfd8c52191435b8d05124214fc45d4cfb8c1e0df467cc641263533d630283730e8e1e2c0b4816b056213c46778b131a5a0c645be85d3068605bc53b87b50c1e0df433e86c31a521a0c1168495048e05b4556816f14ee05a45be815f06fa0dac107821300ca33c466a819f17a60b1c679c0931e861f62678c0b9057a20bc0a544f182d205ac3a8874b09e133be0b4816b0e9211ce2398b8299d30dcc1be81f099cf0a8436a82530daa0a84672c6630f3e1c9c378861a99c31b5412b4cd79922227c1d64cd38aa61082668c5b10e61332e3e892ae99570bc412a4ca987160e147f14ca7903e03f2652c387078637f2650c54f01c9327e3d686030f61034606885e102b1326601b80049927139c274807a992305cc0024c8d883e125c2104c878b5a112a642c8b5081d31fe2f387ac956b16b4425849f156931ae13986cf0e0931a6667858918cf18642624c618c32185437e82d90e091f0e220841a863b0d140c8831d03d50dee24b86d706f61b5c75587c309850fd61c983f50759317e26e92f698ab13449574c538caa3c52624c6650841038e1c280e2987f490c1c0cc7926250a361c592a682930cd4177828d029100062a986050bfa0e0425580010b22163c61f816b02d23c0c760816b001e396c0b4810b05ba00440098ea717ee3b3a623c1bf0c95310e30786050892310261fc00117bd2fe60f1817c800300042088c4117f2003c61f8001089e0e042a9928f09f6396a620c16f02d6017261fcc3f17f2004c7674c3f82de05ac000841100b900065f08000980b1e7c3514bff84e607aa001c2dd04910006602841d08462ffc0b7816b0002000c5fc826b1d8e384c01b8e791dd63b8c2c68eff0cae3c549318393078630f67678c33801a3742604c6551c3530160b7816b082a1994601805d17f1300e0b7816906fa0dac9b9808897ff17f41c084ab0c3a1814725861b0b261b3c5ff4c018d9e186a5fccbf91be52ffe0b4816b06e60dac4444bf98062384a5fbc4fb050e33625f6c3bd035219325f5c4c10dde1c921c0c38117c2384a5f1c16f02d6016a5f0c0071ba10e061c080371cf2162476f4bdf9dae00e47094381870205bc0b5805d17992f76130824887030e045edced7007639e25ecc7390dfd2f5e369861a87030e045e6cdf3179700d476b438182d605a4085816f00b60e045e543ef8002000c32f83ee9797183c302844902d205ac1b9837d06d63b7c0f8819725de0bec36d84e504e61c125e4c6b308b52f162e9834302912f0e18c8782977f187439c864c977b02e472d4bb78d9e094a5d6d2c304952eae05484b097530e143ea4ba78ad212d2370c6e10c9107de75a828f1cc507ce0f9837103ed06261bb836f059a07d40c44ba588ba0f0c1d64b918cba4afa5c7c22d092a1ada295c2cb0a8203749b780928a4f14ac2fb8526971b019c19f814a97130b2c3994b858bce057228bc6db1712095c971834902b6145c5c24b898db60d3c4d5815b170b176c26241ef8ad24aba0f6c1ed03de01625b7c4b1255a0e525b5c46b08392d8633392f096bf1994238841c96af199420e4b5589f612c25a0c175169a2d025a7c49b0d812d360058fc4968f189c0c74b4586ae179c0ad45af8b5e1e2a5a1c3510f5d2d060ba817322f52cce31287e295af1b2c3bc4ab78d461aac11a931a956b175403d85450a86212a557c17b0bba212c2a1807a9557189c530841f0746152c2eb85ab093201ea4f4c5d513d12a269af8782950f16ec0984a798b6e04c2537c4a50d8929b62d9807a94bf0634191818e949706fc0c64a11909e21da506c5e30f5d28062f192fe904b209431c49fd8bae177426249f18b0e3aaa4f4c545030d279622c840e93b310fc1e8807a863b0b3c18e49ab869e03442f0815c863b08dc18e8058928306fc32648e7876611da464c37d02e60dac1bc837325d6231e0058dd0916322c41cb48b788460e5a458d2ad255d229627d928e91130bec08548318db61302104c387041120ae1e18637075a209644e89008fe317840ab47e781920ec43f0c80f113d1f0e2a187c18bba01ea3dfc79f0e4915ae32f856b081d1ef61c4926c8f6748dc92383af0e1e066a3c4c6d904a51dfe0b982871d191cc6194932a8dcb19bc37246e78a8e1d122f8c5ed0bde17c43a583372549038628e86d30981032e06580e08dcb089c35a46958bbe0d4439187ac8ca30cac3c546118d2a1b0a306d31b0d8618263c586038cc6392a2bac6e5064e186c1c1c6630f150dfe2c3841e86f716b42d984c286eb018402e823901450db633284430839007e00f8e028607007c3c44301803e37ba094c01f0251093e00f8f46837b007c2ba4187803e22920bdc01f1049041600f930e810f007c991407b803e184202cc01f070500b61808365060500a6388868e803f00a4365802d003e00a433387bf0f7a0dd41b6876f0ee2163417c402d803e00a4333805925cd00a600f8f01010e18640bd937f257a113c0148a871da601ec77d86d31dc2))))) (q (q (q (ReplayFast.packedGroup 6 0x23c0af816b06e6183c302837d01da087c1168b5d173e18443618a630cfa1a6c34c8b87172a0ac456b84930b9e1e2c3cd864119d903b612380e902d22b3c5b384f102de29140af83e90616116c3598363014a28043f98d3f11a225444cc80ed11922a8437c8b9b0b46049a567c15f048e03a41f4830b08b61acc27880a701bd049e05481271d2e136a550c247061603a404781690c8229c63c18ba294c7183c1be864326352806249893781be1e0608b809487d305a43dd87b9173e33ec5d0424789e205bc0b4815f02d62b3c51a8335048e2cf41f486ed0dd62c0c5968307058602ac29d8dbb0f2e2b7c67d8b39045a1e023cbc2290f032f2406f43e98c0a0dcc0b58247167a1e2c0b48acf066a05bc51a84f10c1e0df459d82cb0a820fa498d8b39045a12543c0875f0f2e0c2418382df15da2c0c5008adf0c5a1cdc783893704e63d0c0fc803f012928061b9837d14e11e5e0b5816f146a1254116854105961ee40b48acf0bfa057c1b58d3f10fa0d8c49d8855014a1cdc5c4862d0e122b7c3d88a630f2e019c0348af914022ca23cbc67d02d205ac567815f19e2080c583879715f1298e0b5816f146a05a4567813d01251e5e1bc837d033e074648981d08f0305ac1be860f048e2cf42788b3b059615041f4931b167218141b9878b0d961de433184499de23b8c3578eea87d305ac59d87b90c0a0dcc3c58169159e0cd40b78a3502be183c1be86290c06187439b86c312762ce41168d3f06120c1c5768b0314e2192215fc5fd06d61d7c4308c9e848f05a40b58acf066a05bc51a84f10c1e1dec186824716760b2c2a087970ee60afc31483e9044a087c1168aed15f22ce434c925e87d3150416587b702be298a15fc77b059615043cb87730f6e05ac0b78a350bfa057c307837d06d64c6c59c822d092a34fc49d82bf0e6a4b44384867d0f610afe4a8877b0ee6023c3c0816b06fa183c98d8b390c562c744a8893b02d2023c33682bf0f06150430585fd02d6183c302836b0b422e24596870907321ec422483e9141311a462447978f6e05ac0b78a3502d22b3c04785fd02be183c1be836b1ebe1e5c3d682b10ba62824314931b167208b43579228941305ac3db816f146a057c5048b39045a298e69f893b0e6d28260b4816b159e174c307837d0d8619f43cd8959125f4c1439b47978f6e05ac0b78a35011e05a40af860f0e1228243148735125e24ec4a98d3f044a087c1168aed15f22ce492f86990cfa1e5c1584a098e121edc0b5816f146a057c307837d2636282459c488b8daa095c391888a848f1dec1238773011e05ac0b48acf147337ac00380091c6a04d4739455b805e37aa123c77b0bfa0dac12387b10f5a198c3658776848f05a40b58acf09e205b438e871b160e03545de408f8bfa05a40b5836b02da1d1c04787ad048e1c7438d80d50ab628e42788a6301d22cc458380bf1cb5298e0b4816d01aa2db45ce80bd1cb528e60b4816d0c0a0dcc3a3878b02de057c0b5860f06fa2df453b8d2d16262ab46908cd50f6e16a418c85350b9a0af419d8739263634a41168495110d156e3a385fd06d61eb438487af0c0a0dcc3c5816902be05b42ad85690ac62a843be84730f6e2c5c0758a3914c62dec29a8b81910a23542824b1782d205ac5618b05162202e415e85350a0a2bc646c935101b92a860b4816b15e1091e047860506e61d1c3c5816902d6091c5508af181ee03c43a68ad495431d1c2fe836b0f5a1c243d7816f02d62a3c5508a3901d628ac24a8489162a1a5c5864aa18efa1504165860506e61d1c3c584730f6e158c2ad82e382be0b8a54dc16f02d228f41168b7e951f05a40b58b8101d62c5a239c16902d611ca51cc16f02d228f424a848916fe1a5c5bb477d82d205ac0b68a8f01d62a6a171c8bb12721cca123c7470bfa0dac04787ad0e1218141b9878b02de05a40af860f06fa05b4123931b15420b8c5be8a771a5a2ab46958d290f6e0c641658541045a1df443393511a7e04ec09b82e98242045c06d42e382de05a40af82e305d213c40748ba11746291451c8b9e954305bc0af816b02da2c4c59e8b3b146a2a4c59c82e305d228e63db82cb0a82282611689239a7e1df649d8732848f1d1c2fe836b011e1eb438487af0c0a0dcc3c5816902d618a412382eb05c60ba43be8923167603a45d0492389e21c240b7815f02d61ee416585410e6a24bc49b893b10da247469f892306c2282407485d10b9a04e451a8b2916620a4c10f86a10e462bc2504c67d02de05a45228b8f043e2e7c34c8b5c924719f40b78169124603a45228b8f09122e7c34b8b94924719f40b7816b146a2e3c2448b390d2e2ca23bec60506e61d1c3c5816902d6190459e877d1dd5190607485a9174513c60b4816b02da2a840748a9286c31ee4165854114121cd2123c67d02de05a40af816b02da2df453b8d2d16262ab469587b70b520b2c2a08735126e24e448e8b8f1a521a5c68c85d1091222ea047c60506e61d1c3c5816f02d2057c0b5860f06fa05b415887b509e233bc5be8a771a5a2c4c55685d30b5233d44918225045a08a410f8a391a522f4c123925f26361904321869b1a56341468c8541092601a447183611e86045c047492382d62c4c30283730e8e1e2c69685a9063205a45be85d3068605b4556816f14ee1ed40af860f06fa33f469f895f1276) (ReplayFast.packedGroup 6 0x28f40b58ac30c1e181401f80470f8e2dd2076c60f06fa03b208ec16902de28f4307837d092a124c5bf8b7301db18fc98d40eb810a05a40b580db158616740b78a3d0efa057c307837d1176220c2f9894f25a623ac433935101d62dfc98d8cfb0c7e2d245b98229058e2802075c08502d205ac06d8ac301de16740b78a3d0efa023c116816902de28f40b58ac3132223245e18b830dd61bb45bc8b6505860c44500812681b702143be816f02d2057c0b583730c0a03ac2e38a2b01da0ac43da811d162a125408f878b15ae199c06d8a8f0dd61bb45878afd0b2e14ec05588831c9223ac2b384d881b705ac04280eb023a2c542e3816901da0ac43da860506e6047c3c58ad70cce1df416585410c2a04fc06d8448827f1cbc0b7816b14562c5424a815f0c1e181431486470e6e24e445d85990b2e2c2c92e8b0e823f03b404787731471036e0b7816b010a03ac515811d162a12540b480ed05621ed406d85c70efa023c0af83730c0a19f43cd895d027a1e2c239859b1176150408f8a8e827b198c56b411f92ae4d744ae815f02d6166c3c188bb062614ec57e86f3161d04760b4816b01da0ac406d816f010a171c3be808f0c1e0df40b686c3263619f431481190f361dcc4ac9305023a2a3c67d863f0ab504761658cfe81db05bc0b5808501d628ac04781690c1e0df40768b150d864c6c22d869715e6022403386031c6903b606d816b010a03ac3be808f0c1617f41bc816906d605b4076811f023a2a3c15783e9160a035405c8e730f3e074208ec67d02de05ac0758a2b15e6019c24a822d0f7625fc07a85c70efa23240af8541023a22ec3f4885912423af410286b7171a18b405c8e8c823b05ac1b986050b362c6408e878a823f0214075816b0bfa0dac08f40ed81b6021407585fd02d60dac076811f8f621ebc384811f151e04f42cd8b19023b1d7c08e413d810a1df42a082cb02de05ac0758a2b092a1eec2e382e2823f17f41b587b102d603ac3be837902d20dcc1be816d055e0fa458280d5017239a473686af0e723992076c16f02d603ac51584950f76171c3be815f0d3e1a845868069023a03b454782af07d22c1458880b90a6a205a076c54101d904760b5859b0b2e2c6435c8b0e81db05bc0b58a2b092a08b43dd815f0be6219c04940db82de05ac04280eb14561df40b4835f068604ec09b833f06760ac45798b0508b60abc58a8a8f092a14aa042c16902d603b45be80db1a5202141a1833f0562116c640408582d603b4589816916fa183c1be80db1a521b0c98d8119010a0c642d4867d02da2ab40fc8d2b0a820b2c123816f14ee023c0af811d0562174c3cd895d12be22ec69f8489043e346434d8c80823b183c1be86c302de29dc0b48b7d02be116c34b8c811a32087c2e88489110d046e498873682330dcc302860881b705b40768aad03f234ac2a082cb048e05ac589816f14ee05a45be815f045a125408d80db023204749b8411b82da2ab40b78a7702d22df409d81370a55036e09e8495045a221c1b1811b023e02949448121026a036a09ec22d027e04f409c8363014a4a2417441f9848e03b40b68aad02d605bc53b816916fa023c2f681f9058e0af41618bd319aa32cc67d82af1a520ac424a85d302da2ab40b58b1302d22df40af86f30dda347c04285a30a762a22123c0ed02d22df4047816b0c1e0df43dd87b50f6e370c69482b1010a1d7c725931a83f303b42f785ed03f205b4556816b162605a45be808f02be0d8c98a928926ba13fc5e98819048e347a27fc0ed0bde17b40fc816f14ee023c67d84ff092a34a22f7c16916fa05ac1a1833b05620abc66a45ed82d603b4589816916fa0c4418c8cb30dda021227fc16d155a05ac589816916fa057c1b1931525124d741238d1f0b4614ec05488870272036a278d289014a14fc50042478dd602142d4878283f305bc53b8229045a2f4c67d8d2881db023c0b7816902be13c412380e90616291407685ef0bda14ec29f854117362e1c5d081f909fe184469f8229045a2d2c5318b9e8c2305a416186f316cd13fe0b489510dd629c21f4c60b0bfa0de41b5871b03a107e60b4816b06620cdc5b682af056103b60b4824701d205bc522830b09e2023c0af816b01da2d2c11482c707d20ac43088b9f0f761254320833116da0abc5d0862d03f2025449787f483f30b1c114816902d60dcc1be803f008a045c0a280df03f220540bb881309fd1906163822906c61e5c05287808c2305bc0b48a4502be183c1be86c30d2e116c5ca808916ba122448d83331b7233ca1f4c4f1058e05bc0b480e9148a08a4185815f0c1e0df43da83370f2e34fc1b1811712be029404a85eb092a1e6c5cf867d0d8503b60b4824701d205bc52284f1011e057c0b583e901da0d7415e82cb05862db45d08b6719f62e7c24a82af05621844384871f173a172c3cc895d11761bb4320461182d205ac07482af056205bc52284950616182c1bc815f0dda1d143208ba30ee618a47b28783129a253c48e88bb0f2a2e3a157c60b0bfa0de41b5871d03a3327c3a240ed848e03a40b4808f02d603b41998331066e2d745b682b1033e0744308869f11a217f41bc836b0f5a0abc36c877691a31e7c77f461186fa0dac10741d1833e0de41b9860506fa1e2c3af82bf03a1116e307837d0d321b0a076c24701d20fa40b78169148a)) (q (ReplayFast.packedGroup 6 0x154c27684c4861b0cac174c5b50f150b8e24c82bf8c460e8a15ec45d040231ea158c501075d0abe10092970caa1a3c123cc79108108a636a82a304a507e6117820c83e31da40dac5d90f5d061630583790c1e0df497d40df81be136c4758810828b064c0b4816b06fa0dac0328201042a2af209fc19f041d04f636b861a824f125447e8d4a824329640238aec823b1d746f0411b82de05a45ca8a8500ce325a08cc6d30a321312087c471189103be3c7871881db236c41140eb8b361d342b840db8c3a1ce432340a58c3a1ce4324408f87de1f3a042c4f9271900960b4816b021e39e40b4816b06e61814047808501b603dc0788025014a19f407582b1027a0cdc3c5879b15aa255c2cd830d1b1d03ae052867d004a05ac04280db01ee05bc0b480f1143e03ac56884950f76057c1b9860501de03b45c789211176166c2cb8ad515961e2c3af86b881db021406d80f701e203bc052802502d605bc0b48a1f01d62b4424a87bb01f2023c0af83730c0a03b43cf878b15aa166c1868a8881db18a40b5816902da2a2c30585fd06f20dac3d687450cc62b4c16580ed0b36165c56a86b9159503b6077867d02d605bc0b48a1f092a08b43dd816d151625dc464815f0c0a221447186b31e86247406f80950d6a49a43f6811915aa03b435c8abf01562b2a08cc6e50cda0142077c16b02d205b454585350a822b341f48ad2814b00940b5808501b603dc0b7816901e2287c0758ad1092a08b43dd816d1516023c0af80a515aa166c1868783129e22ec29d85350a822b2c5668ad30de60fa455f82b1058617c2052c02502d6021406d80f702de05a40788a1f01d62b4424a87bb02da2a2c0af80a50dda1be45698acb059615042cb8885260a1cdc3148448814b18141b9878b004a05ac04280db01ee05bc0b480f1143e03ac568822d0f7605b4545808f02be183c1be836b157e0c1c16180ef05622b5c19b866706c634fc052895f0f361a0c55e821300ca048401f844b03ea2b1c024814481df05ac0b48abf0c0a0dcc3c586cb02de287c24a816d151617f40af836b0f621d7c384861b0d721ba45658ad30b2e02ac72783610d5e394a012c08501b603dc0b5816901e205b454585fd06d617042e285610abe170c56682b1159200943d887af0e461c8409f8ac10cce186c3bb86f50dee2b2c55f825101560914721402582d6021406d80f101ee05a43028025061a0c1c56a8abf01db1bdc2ba402581b6021407b80f102d205ac2e282b10b862b243508abd066619f40b68a8b0b822b341f48ad3059605bc50f80eb15a21254116860b02be183c96886290c5618b45628ab907660092075c08501b603c407b816902d6183c1be86c301d617142e182b10d2e2b22075c08501b603dc07880ed01d605a40b5860f06fa1b0c98d811915aa0c342cd87b7011e057c54440ed82d205b40b58a8b0a7e150456280ed15a503ae06d8169010a03dc078816b0c1e0df4361931b02322b5418687b70cfa05bc50f816d1516023c0af85eb0912124c5648ac5023a1a6c07682b1157a2b4c19b821f059648a206dc085011e05bc0b4815f02d60dcc307860506fa1df406d8ac3147a049c0758a8f059603bc2f5849509122dfc5bb86c3023a1a6c306867d05622d642398341043e0c6491440ef810a1df40758a8f0a820b2c093816902d6036c561859d02de28f4047815f0c1e0df408d82b10b8a22ec2f9895d01de1b0c33e879b06be0612077c0850efa03ac547854102be05a40b580db15861674093811b0562171445d8921129e2574077816f147a264404788c906e618145bf87d503e206d433e813d0f361e2c1ad878308e507c633f8b8e836b05a406d80850efa05ac56180eb151e1504093859d02be046c15885c516fe22ec0778991011e23241b98605036a1e2c56b81d18ca61f5a0dac4730ee61e143578f628237049c042877d01d62a3c2a0816902d6036c561859d02be046c45d89390596183c1be81b5263618a439b41b582d2036c09380850efa03ac547854102d62b0c2ce815f023617cc165816f147a2a6c0c2d35110ce24da08dc08501d62a3c0b4816b01b62b0c2ce877d011e17f41b9860506fa0dac2e085610abe170c5bd8b77023a2dfc08d81b50d3a07e40e8878b1ebe1eb47aa84730cde1c8431681450c362d240c281f083a31e7c0e841f982d20ecc2348b730c563cd20e8c60b0bfa148436b87770d72130a0dac54102d205ac56185fd06d61ec43d787090e4204fc33387770c361bdc37a8b6517122de40539356827f17f430784750a323cba08dc0db02d202142e18b77023a2a6c2e08b7b0efa03ac5478541059605bc51e816b158617f4307836b0c52046c3d887af0e121cd449c84f116e60ecc733811f8cce218208dc62901b605a4042877d01d62a3c2a082cb02d62b0c2ce808f023211cc18c811a823b183c1be86970d8503ae093816901b602140b5811d023e03ac2e085c516f60fa4158412782d2036c047816b0c1e0df43dd87b50f6e370c5bf82b117060afc98d411f82d2036c0b58ac3010a1df430583790a7614d429f8b7916f62dcc1f482b101da2a6c08f81270e8a1bcc38f86eb16ca2da42398313014e0b0c19e88e0824f03b454d816916fe04740b78a3d06fa0dac314864516920b1c04a87f5014a212449081b50d6e064c33e8683041e2d6208fc16902de) (q (ReplayFast.packedGroup 6 0x19549894acb8caa2b2a6abc65d11f535466a291ca9a9f00ec8e54cf58cb233d26a5c3c5085a0e4a6a4d24b26c934660b88d189a8b19748f24d3d82e212ea69dc65d0c2534e62c6841e88f3196c23c4d37908a066a69ac385086600c49434d338cb242f2525ca390b0615e45254d31806e1832696c385250d34962b38d24817f040405f824a9a5720840804a39884228e420f4d29869a0832693d2a1117d348e27e862a9a430e5c34b92ae9a3b00dc5be48bf850e4a5a22fc8bf08bd34661c28b6c9a2703d425a4d118c3a477a687c61d237934263948351141933ee01d85670cb249c2644cc8919f5321601d84551676321249ac1af1269341e22a8e0711fd2b2e3578aca9a0713ec6814d058c3a467a681c3870c2622749548abd096a10043eb4cff8f761ee431a4cfd967a092a67dc4fb120933d632a91cc8f9b0e1c22a87cc99e7187431191fa99e3058c0b280ae99df0f0c54d4cdd8c4a455a467c61d23b9136646784d899b30e1c9268a9a99ab18748aa4ccb870e17b422a88b526752e4645a8b90993f0e1c6f14c97913a2a6a63fc26121792e0e09a8b8298f7078c9be4c6d80664472635c44f1e91317e58e81af107a4a045bc4acf959e474a61fc7ed0866078c0284c0d8f3e1de2602c433253d2f4e01980048fa305d41c387d090bb1ff442e4bc989a243025e1ca9b15e622542a9926326d2107a5d1c23b26352e8694380050846232c7a8841e95ab0f0c56a4b9f88663cea5cec0330fa92e6e8c381e320252e569458b1c971f1fbc03a4b8d90c609225c4d2e107592e1e2ec8592906b20d45bc4b85870e349a5c1c50101912dfe422922c96fb19543eb4b4b82e20e1c5a54b7b8b1a10825bcc26102fd2dd630b873b0e492dce41a817e96db00dc3eb46a988461aa41d64b678786227c44983ad0d623cea5b2c65718192be62c3842315f1034e44e80d296bb0e1c9b14b4b967623ea5a4c1af02fd1efe27c87be9687195432b9206960f2c1c8d840d3898e034a3e3c7c710892c760d78b1c8f7f49ac42f87bf10c52cf6706885e96770e1c64c4b39a3ba19548ef4b3183524a0a58ec28703352c6644f88cb0f652bce27d8af315352c5e0d78e4c962b4684588c655234518ee278863b07dd2c3e58786550cb645da587d1750cae45e2583c6552365034e06983a093c3184c9218f15112223a494089e1072520de41b8678960b230c66c880915fb03cc0644af98842113c74f4af3a56a12d24a2c86512892b5e1f183a0917716a445d4ad589a20e5240ec4fb070e2072569c4271d3d2b462b3803b19952b3e30f91ac959b19548ea4acb8d1a091c9c54ac5835e3efa561c5690cb60a3255fcabf237d2b0626890ba957f19548e049e193c219e255ec4fb07612ae687b865521e92ace22787948feb225c220844f0fea107a3e8c7d116a912be2b38819119612ba556c4d107862aae1ca937515352a861e1928124c623940be8f3b0ce218da54dc4fb075d1efe92387be8ee31ba43b84a8f8bea17fc2914a8980b6017c2dd932a94e300ec8294a638846038a52cc1af1ef9292e21e807b08c21072522c421083a17542d685929473119c21e406180b6364c03043178cba0c5a500c31b06c1276615081a69333419432c906a906f23a441b495587860e149b0495189da1ca2476c61711d9253e94c84b0929b4e041cb4941913e0eba49ec6070a511ad61a28058887b10f435a47318e62017a49cc31f26551f062108c8d0f8124de3cf876e9263185c261492f91260e5248ec5db02ad246e1aa87ae91fb042c2ca48f18f1a1c9a476c79f0e4d23861c28659269235da46dc2a104a5234616e835a919b1c945a1872887f713e431540818c2623ec4488081072e0fec4aa48bb907205fa42cd06d0caa41aa424c5ab0b66107a203c427080d207640c88cb1209206601d8004902b005c823481188c610f420e450f8a1e13023fac553251d1f1e44e87bfa5521ece1d8879b889e1e5e6f684208f2b4c041ca4785872a4dd41d747838b0e0dfc1bd84208f031534260477d801a3de23bbc72f07dd1b96372922a8ed322d4206475d98da0e523a6c659084e038a39bc52b11f51cd61fc83fd19951c8613d871d89da112238dc5650cbe0a32389d0630def00347b84631835e0f0c31846f584f61cb2372c27b0e511b8e3c6872c8d6f0bac2b48cd88d6b110c03d46a18b26009234fc2eb0ad24c5a34ed0710cae41aa34dc41d0842108c2a988b08d2f154c341c423083d19fe08a88cc856f00e415b465182ea2072320c655187d040e0ba81028c570e2c49e46118cb61c4a306c3851d2d049e3dd81268c1305d499c45f38072360a21ac161086917c62d38ab28bdf19646eb422182ca08822f6c17519310c76312831c8bd70f3c4ec45d3955610722dec38524d116a60b887d48aeb00e46da4303804a0c0a2b5c53f0dc5156e0b288ec85c7125c17145358d9a3ab20a2c67d028914ae1c38c9083130b3c0c445218cc64bc227fc38719b907563128c6a83a707541bb81d289e3198c60242d187c2317a065c2d10195136e3108a4a88e700ec2b5445b8c4225021bfc66706fd112636892dc87df1b443df402382da008a0f8c34b03e103461a780d086af0d5c63f43e986ae2e121b1c5b90ca10d8636d825686bf189c1d1435b8db609521a1c5bd11e10cee3d98638865748ec27c8daa8627) (ReplayFast.packedGroup 6 0x5d496086091d122eb23acc00720b11a1e57e824a833b1a1c00c819c8dcb05d46da419d870a05d40ce84fd051636dc34386b78022418a0cec19d23851a1e0ce83850d0e1b9427e80f30d6e39448c046b791a603cc27e828b0d6e4632079c4fd02ea344c703886324ea03cc07c8809118612d2372c175070a1b948e78819116a33ec8f346e58dca234c8f746e582ea15a41758d2b002641ba343c19d070a470c27e828b0d6e471430191c322fe0a2c27e81751a261a1c6d840f38eea03cc703419d8eb21b440ce87390c3a00ec0ba83850dc91d666d58019033a159c01d83850c3a1b2456184c709a21c0c3ac82591abe42d2372cac3098e1c0c12c8ba90dca39423acc65f0eb136ae0ce856707e20e147198ac3098e47143acc61d05d61d62372c4ed10c61b926afc1751abd2b0e0ba8ad0833b06744698bd91585360632981751b0134860e5818e97b300347e54ac3833a234c8dc48f18e720fba469c6671c95231612d8daa8d3f232c4498d20833b1a7c0ce91d10cca21823abc55318911a7e30e82eb0ad21b2434f84c70eb2194c30d469f8e721b24175856903de1a7c46288cb04b24b3c4328bc504961dec13d88f10ead067630e819d23da067446980192381234e175856911a6131c3ac865310c1234e17581ef1196219412582872311067646984d1033a43224a2c0b702ea4b0493b8db8833b067446947598d921c0c72482590ef609244a28758833b0bac2b484c702ea0e1432d819c91a72f6456191d102ea0e148e2801311a6232c44988fb18aa0e5c329869697b34324561c1751585233639c80db0c9a08fc00c86c30bf2181c29188cc978b1b245ec4317870a0c5a1e2c3c517893a7627c8e99123d1aa644e86a89d374c4c64583ac95672acc48f4e99889e4e1274bc3c324763a5644d889f24ee3a3e3ed924e8a6713e42994bc5a48e48dc1d68bc503313a36862865521850ffe27d83ff0806101445243ff82ea2f1c1ff86089a73199c69c4b7b8cce2dea0a4c28702ea13ec94286130fae306c328880b113a0c1c0648abd0ba201bc0a44081870a0202744c80b01ee03225e1c3c317852cf627d828b1c0e2c1407c80f5167a49d2582c4fb160a12d2742c1af229d1a1e422892b23821a1c916494fa5e2470a299c94f0962230c465923710ca14cc9354e8390e60bba38bc717077a3a06397864c9cf70a1c7424e7582c639d2299c259048a14ca73ac1650161253e27c894f245d39ce2a187289cdf063c0c881bb03d939b68dc8035203939ae0b08165018139a625087529ccf1ed43db87549237177c48d4dad901e1f6c6d64e658c9a1d4e11f86c28e9f13f425a87530e9e3a841254e6389f212c272fc6552075394e1c783ab0811394601d85670c11393633287e29b8f371c859414b9d7a052a5e9c38517a506760ce8e498d921ce437e4e438cae46fa71bc6650d8524be295892e9c6b483443092109c67471432f91b89c5b471432d91c09c5313ec2b28453251d386e27e8da69a27344c3ea47e58ace1f9270cd29720a5385e11e80a29c1f177c3d54e0d8cbe43ea5e2c1a9258d2e761c28b9c905f09640d48e5084bf19748eb40d9850e05d427e84b11186232c4049237124a21940028775018e387c0cd871924d649d40b0833501b201b410e87b5178a097c4174d1389fa20349548d128d0f1a1c38c4e0789fa0a2c0ba92c10c12202c93b80c901ee49d26b6c28b09fa35b26d3c65b1b4d0f16356868c820713f41458175020506ce0ba83850efe2eb4943860d0c1206c40d982e505be0f14701c4f71b5537f674d80fe923f134448f841c96d713442358b6b123f10842118553123d37ee48990709bef0a2494b4defa4964a5a6f6c031200537ae26890bc923f247c62a4daf850e36ba6f4c5910049379e8c6865b2311379632d8fd690bb21749154de3807600dc8464ddda38e197c8ed4dd7a3a2196c8e64dd5922247a26e6cdcd0cbe19749114dcda42e196c90a455b8a82156a5d6c175175936068a88d812301372e17591e8817f207c93b80be91a717b4838450791a6141a6e3c26109a21a7a350c5b709d50bf61b5860506e60bf43504dc38cb643ea6e0cdc10cbe196c8804dc1a20619748834dbf8f621dba41bc83702f936ee2ef87ae9b73092491582eb21f60a1c8c64d73851635ca09ec6630279344e68987749b6f00dc09a8da9258135e636591ec8207348c3288103098e35e243cc57110f20bba0cec77b033936d62b482eb1a5700dc09a8d2b2581342668487249b671ce406d864d047e39826d8c4fd051605d49428c1b10164a8c3ba80f7096936be46188cb246e21940cd925524d536b63ba8e1f00da00126d5c4cd0992221a6bcc72f1af136a640580c89b4f4a1449480ee9b4b199c2104d9f8c0217e424f85930835367601c90589b2f1b243814d938cae47b2381c7390e05363e39c87249b131b6496d430d8e720644381830d0dfd361e33392e68a6714cc0cd4d8582ea36069508d809b0700e48334d81850e194492a819a9aff0b643734a4b8cce292a5b6c17316d935de33191cc9aeb19648e84d73a1be0a1c88b4d6b8ef635aa6b8c2eb22b935be333813c9ad709643824d67850e49626a4c171035e35224f0c3850866078c4f04d6585ba092a602c3851809357e1438da4870322fc1008655070221025d6c287175903361de80cc9ab3)))) (q (q (ReplayFast.packedGroup 6 0x25141c28173020623ec32a84c8899b1f6c58e88c48993317c86141498206456462f90c48207040c0a484c909f62c643ed88650c4a39ea0a4c1490206132630a8653070a361212dc0830225052607c814904b6040c19ac62508d20cd427e8daf0f2d0cd6234891f0fc6431a0a4c0f90292096e8de877501b3036485d41498026040c14380f9070a05cc1f8825b066a4a5c1008845108648dc92b880d255249dc479922b0cb619541838625029213f43f191e68293052426684b0866b41a44308dfb1c3641ba12dc28702e6477c8368d1110c2186c8f58d791b5a232c3a788fa81b30e1406c41b78062403a0bac4ed2481052606484b5066a171c43c40d989a20362081c28701f20e140c9817302ea13ec0db86530c2a18640a4915502061944315915b04b2131c6cb414989f60a1c1c2817311f619444798149183618ac40787db04ba096c130924705ce133426480c91cd648b40cd83b1075e087424285d11c7e221a0dbc19302ea06dc27d83851a0e19f44098b19050e05cc40787db10ca001406380c91cd648b40cd922b058e0cfc036821d04ba080c42a8e1510f9204e6838471123e092e0038f8a836f13ec1438b19101e1f6c43280c7019239ac916819b2456092c163833f043a0c1c74987d9102606da462c7db1189341e1c28d071a3a13ec14381731632203c3ed8005019248b4036906c9a3b13ec14382bd16322194689d22b04c240f2683c4fb050e001c58c8cfd90ca48ac1308f8a99bb12646cf4cd78712355a644c0391a0d2f161c48d3a970b05cc5c24ba9870e1f5240cc389103118261c58608824f059c0934ba1870e335a370c6170dc110d63da84348f07199c3c14ab5956a29825cac61d17892dbe30e8e48967b199c6bb4b058cb23512579c6d311b529c601c8a70902319944084ad18cb23c9a4a7c7db002623124a2c65522ad0d4e1a98214924f22449548393096a13b41de83ba82eb05d48bf88cd801a3eda0bac175229e08860068fae82eb0884006817508d219940cec91f1f1505d6009800d02ea0e140ce86531ee2349c7e9419d801a067427e8fcf105f21847ea419d801a0a1c0ce86b789a23e2a110c6b70cca088427e91bd0eeb21848e146b78d6e1dc60038fc88d6f05d41c2877109fa418c35b8175070a38d445f923711e6343c4a78e2c8ee305d41c2906304421ade3298d2723810f661ec81868d07154c08942c3801a3f4a110c287158206720d8c2612175067634f8b6f124e203c432848b018e48ac1618261044102fe05f80f9036203e405f819d02ea0e1464491c883630f0c5568af30ace42f207cc0bf09f605d40d880f885bf00dc83440f981f206740058fce8367098486040f9817e13ec0ba80f903630f0c6778ca515e62254329855324c61a0c79d40f9833a02fc4a2918481e70644417818c817f03e40d88019070a06cc01d82df0ee206cc16f8385017e0bac01d819d02ea03cc40c87c923c247bc6ab923723d62c746a9915a85bf0e1416f86870bda22d467d91868d0f004c82c42df870a00ec0ce817510321f2445a923719f6477458e87d719ba194c9788686836706cc8c08385033a472416f9151122618946c042df98be42f20d9d181070a47441758287175a2d946a741b1870a06c42f688b5036633ec8df41b18d6e06c20d9c0f9237106c607c819d02ea0e148dc803b0ace02fc17282df22fe46f47688ecd1abe1dfc0d98ad11ca20b040d884251c0513de0ba8d66817f159c01d81751ca249a405f92c083a3113420d40f981f2006427b81d10dcb00dc83141d1870a05d40e88ac102ea0e145d044f7802203e607c84f70dca004c57e83850ee3381c8c546e5a2fe13de07c838501e6470c0068fd483bb06bc98340f981f213dc0ee86252281077627b81dd070a2d8400990590dca463227bc1dd01f20e143b880130eea13dc46680370ded23360ba87c9246e1894462d055117e45623bac2870eea00dc8388b6520d51dd65d686251ae11dc65b0838501f2077434380371c9a0e14009907120da0bac9a04687975a357c3bf92551ae107760ee80f90c4a453a0eed17f01f20e148a781dd238a148455f8d8483bb0a1c1c28b65237d03e658288cd01f2004c0ee84f720b200dc0ba838523122df48c344f78c2a004c30b84f683bb18540098617033a077427bc4690f3e13c43558235041a0d341a3877111d907761c2817503ba2c740d792370efe23cc01b885883bb233c8348d1d1a2103e68bf8b05033a0e1414387751a1e3b4476691bf05ca0b7c58e81af108a20f4421877f260e203444892a9250249dc07c81dd0d0e352c957817f09ee2312582cb6111992bf601b90589587317c85d48cd833a0e144668ac3231a0e140ce8dc715872b0c8f181af0efe00dc009907095870a1c17586e50496217c0099237163a41a2466c19d238a0bac8bf8775850e092c5ca91bc8c03129492f419d8c020e140ce8b3d15863f52300c385033a05d464487750c021c0e0058fca8c0318743ba819d075202dc255838d16c22b0c36488610cca23341de8aab098e392438183270f1617fc30083ea9587002c3bac775033a25141c28b3d231525161c280f48eeb06740ba8385191203d48c08385033a03d47db8385033a1dd407a80370eb11dd6364861d0fa2131c381825916c2251207ac4fb050e1dd458280f901ea33f23bac28709f6) (q (ReplayFast.packedGroup 6 0x11644778f4103ee31f2499c20125d5046e0b781691266046a735c45308b23872724c455075937a617c8de882e30e1c1c48f1c818305c4060439182e20e426cfc1711b3d0fee0b883fa862f05c418b408182e202026d6c1711b592f4e0b88bd29b4f05c46d34b9d82e22e7239bc1710e6d12ee0b884ba812f05c404b471b82e21c6a692c1711a49348e0b88d2299af05c466b4db782e236da5bec17116f930160b88c049a6b05c469a4bc582e22f12698c1711a6132160b88c84926b05c449a49e182e22782681c1711a0532660b88c98993f05c464f4e3582e2494a3e6c1710f992d760b88b5c967705c459d4cd982e2336270dc171250d2ea60b88ba8895f05c4257481982e2206240ec171103923860b888e0994b05c4652473582e21cd270ac1711d711f5e0b887d68be705c42f9428d82e20a32629c17118a519060b886408f7b05c43de44b382e212ca315c1710c5511e60b884788c2305c430847cf82e21f3a604c1711811318e0b88c6291eb05c447a45ef82e217ba2dec1710b79381e0b88f5a8f9305c43e447c582e21f12701c17124d137ee0b892c091f705c447d4def82e24a126e4c1711e29371e0b892428c2705c430948f382e223ca002c17100092f1e0b88bc68fef05c43fb4db988ba0ec2695c1711a5524de36889368c1b05c43064db58216164a6a7c37306fa07d269bc38d084633a46218d4f118e374469b8db5071a310c2c3817106d60dcc000838506f20df40068eeb25d63bfc76786570e6d36d60038db49a6f244c012860b0bfa05a41b9860f06d634da3eac1710fa934b60b88d2c9b6b05c41c2860b0bfa0de40b483730c1e0df41b58e131dbe39042689287000200dc0948e789a9f182c2fe816906e6183c1b584150cce353a6d8c55305ba00923b5cdab0bfa05a40b583730c0a0dac6d7876b0dae0bec47e476b8bfa05a40b586050b22163c3b5810a9b5f182c2fe816906e6183c1b5802502520be26d5c60b0bfa05a41b9860f0c0a0dac36c86db0b1e353e0128d3782520bfa690cecf06f205a41b9837d06d605b477892eb1c26396c32e8459040215d455380bb16b5023e0b8865f011d2d063108d20952f1c9c3b38a9586960bfa549c6d504a52a2e00c90ec940300648e1482b8c3e19323c2c3c30f0916c60048fb682e71b6c1a48d4e82e305cc41581710b6245024d5c0071f6d24e61508a0115e520ae2d8882a9233176425c48c9897235a42a185dd0a5122f60058fd08f031d14373878091071174347485d8b5e10dc3c548538f6224642ef84b8905705c440dc00b1f5d15262a4854f0981201e35791d48fa71b5446d46958016460a2d8cb4111920c7222bc62108ad123644188dd0ae10ff630e864a864b1b34382412f868a0ad2050c6270319014e02980a080ab015409741098ace03f200ec01d020d03061c88d36815f08dc97a401d803a3b7413d8e3b1cd6201c40587fd113639d426384d11d8a188c1d283bd07aa2a6c766401d84f6007475f80c1015e002472c8e3b04c23a4473881eb1d4a06a4735880b1086066a057c27b003a02bc75f40c1803a3afc13d8259015f38ec0b2816310ba02ba00ece3b04f6007412c8cf10ffe20240b281610012030472c41078012396204dc32514f100760b1816106b60b7400e8e7701a203ec40d87fd013624e42d8848c81a300dc062c0071c21026e71d801d0db60314068809a818b38ec36d816502c6058454587d3013713042638e74803b0d6c0b2816302ce058449f8efd018a026c0848a8b003a287a04dc16502c6057c0b38161097235a434a87d30a86285c54583fd135617842da809b00f5031671d835b001239640b2816104f6041c25c8d6909da131c06288070f2b1ff473a448d8b6e35a221bc4e30d310ff60b2816315262a543a48a96844f0e1c0d7817107863a7c4158dab075a1e5444a92470b3e4a040bf830f1742010c11383fd11e5089e2468227086e22f442981e89b573a7c338882a8d6b0b3435a4d9f87161f526c0c925246e491c27c82891b9248ea6bcc6cf04a935de30f83dd0c9516ae2d585d900f535a636d84c2958721245614d6785461cb26abc6d505421cb26a7c34f04ad34ee1838d3a9a971b6c1294d458b6e4caa097c5bb025d34ee160887c9a4f0dc4995485b90b6257a18ec6cf04e6094c18e82549a3b1b34260862311891a6636684c2834b1ce43648011034a068439380a50d320d5411a82129a231d0422d4d078d961c1437e855105b21d12600c05d093a01fc1ba495582e22552561c5430f8124de331893694db16ac2a185d500f5231646283a4929f00d4214840c928b098485949279ad242ca462c3a713d2130a43cc2eb231921561d283a30a8629b2409c3c307e91e5e22083a28eeb46cc100917c8b8f078c0c044c982e600c46f743358402468a0a4c03120bd040e30e8c0081f3188430d40d9870a05cc08180d90ca6185447d86130fb6227458e8cef1b0a19944a7914e81b3040c5e1814909920cd407c86250fc603648e144c9870a171c264874f8ee2418a264d1c1050e05cc26492968b8f0a1c009800d0b8e1f6c35b869e8b8f48b47b882011fa5052608181490b8e2b0c8a745c7820611a4210841d0aa6108c0068927108a2c747d744cd88d6453a0a4c385020605cc0a4914f163a132691b8abf11e505261c2810302e6052400984cd11f6) (ReplayFast.packedGroup 6 0x102c11281e5027204dc244812c8217042c76385bd948237ca25dc16f02d623bc6f9440d8aca1da2085ce71007e042c25d8ed71d8e10a45e6881f0aa6042c76b8ec708523bfc32f803f179a16f42064b7f870a001240fcd69098e34b225dced7179a3bfc76f8565103d042e7638daf02d205ac0858de91dbe04342a980010976199420e84691d263b3a25dceff1de2196c25d4b5185fe36d2085cbe11cf23b1c1c2810b1b5e0dcc1b582ff1c2600942a98d2a957713f45124a3b82de05a40b58b511576011c51d4a7b82de05ac53d8c45008a2c7a46fc16b02da2a340238aa2903f237c7638eff1d1237ca085cec702d605bc02e82dd1ce205a40b5810b103e3a9c1c28e7905ba36d41b082a1004a0d6c12c80010aa636bc1bc837306fa0dac7208df3022e2dfc0098e13188304d46538e0296ff04a430585fd0a5220c42638b7e903f310416e802502d205ac6da810b0bfa18142ca836104f60b740128001070a380c40f8e9b17c23a866f98e1309923bc274dc2dd004a00042a98daf06f20dcc1be836b0cca10742388e791c8237cc7098117026a03f26dac0250bfa05a40b586051b693a4e27d8a249ce30dcc1b582fb02d205ac0858e709d133b5c214865f0ed139c61b9836b05f63b0401280010aa636bc1bc837306fa0dac7638eff1cf20e141758d2b175a384c00892ea9297084c4a54e6b85fe009272dc83b11f537fe6ff804e9c8b01346ffc7ed1c0537a62c487ca9b9b0ef4425405b8236016a6d7c1291cb536ae32a8e9a9b4748dc479490b806a19644854d65806618226a7c4fb163134de32c8dcc9a4300cc3ea4ce9806e367a63ec037192131de1c38b5b0331310e22c8bff8cba1f925fbc4d11c3505160a28bdf9cfe2ef672281171bfd2e2e3078605148211325bfd28d0ffa1f125adc7d510892bde6cf884494fb154c512c38b1449295e5198a57009629f24a5ce131be615d60b7816902d615d44a58af7182a011457a4af780ce01ac5c54ac98faa2dfa553c2dd06c1293692388f2948305bc0b58be31a6e0172512c933096903fe07f881f1c0528763ea8da291df046c03147cb82d205ac0864609870e23ba1edc7cb10bd0bf630487d50aa6218c6b28024842b0bf45b083da828b3ac479485fd02de05ac307837d06d6387423e821504020514512806915ed25061e992f69267001446548fd8eda392a17ec5fd05f923be002894091bf0e141c48f0e8ed71dac08d827303211da60028768918f1c9c34886468aeb05bc0b48575118e237c0258a3b00e6293246fc16f02d205ac5128073143d231e0b4816b009201a40238aba8aeb22240238574911305bc0b58a55009628ba23dc6d508f51dae29088fc8237231c08d447b8da61b4423d45bd915e16f23b3c4fb0a023d32126c24d081d163e0df81a6841f083c78e8e6b1e51083e22a845d1e7907e605d8bc6823707e40078ea702363b3c08d8ed70ece05c40b4816b06e60df42c78553041e042c72d876b032e3bfc32f8c91116a10342118c4103e9083e2c7820f0bfa18140fb85910cc622222c7c20f02d205ac1b9836b004a043417c81f70db2163a444c6d716b51dae16e855311de3b7c5fb8ec08ecf05a40b58001021a2f6a2bac16902d62bdc0338ac8853f0eb4002889e849b22bc70141f9823617f4307847706d607e41bc816f02d205ac1b9837d02da3b5c9758ecf1c2611541268a41143a353c02e8eeb0846196414f857526760ef427680bb115a396c91b80d504f6066c0d4802f1ba119161d183bd174109360b4837306fa05b446f81f508aa05bc0b5816d00ba3bac2118659053e15d499d83bd115a374491b802f001206a472d80bd0335083e2fe860f023611d4601837d02de05ac1b981f500ba108c1be836b041e17f430784751dae3484094c0091ba1046e674824d06e60df40fa812903ee046c62186271b123bc2126c12903ee0f6c36b824d0b1f198c5ad424d82363bc20fbc5fd06e618141b581f682530614753801706d609341bc8129056a33a41b9837d03ea36ac913412980ca2f7c30585fd02de05a40b583730c1e0df436a81f500ba04a45ad84230aa6194c93f8ed6849b046c778824d08f6198c5ad876b1a9d11ee2fe83730c0a0dac17d858f00490f6e2fe83730c0a0dac6f4424d82d205ac1b9836b032e22220fbc2ff0b2a009208dc11b030b004c709411b86fa0dac33e820f0bfa183c032847b03ee0f6c12681850c8a009408d82f7126519162fe816902d61814477810b0b210616674851907760034553818517fd09360fb83db0daa17f4307867d00ca11ec674816902d618141b587af0ece14641dd872d0e4a12e4006859516b6042c30a824d031e19140c2476786d617f433e860f00ca11ec1be820f0c0a163c08d8ed71dbe159477f43db91fa07dc368801706f20dac15687670a320f6a5adcce906e60df45ad43db99d20dcc1be83db16b7186c0fa862718850f6e2fe816902d60dcc302837d03ea36bc1ed85908ecf1b44674872d12261d9c3b28024954f0dcc1be83d3188607d20fbc60f0cfa005c92f81f691fb17f40b4816b06e618141b582fb11fa0092499ced71dbe159c73c48ef8bfa18142c882f70b1d07de1b585fd0cfa1ec4477860f00ca11ec1be820f06f205a40b682b503ee2a9c5ad8bbd18ed23be1bc837306fa0dac49941f786f20dac15a816f02d2))) (q (ReplayFast.packedGroup 6 0x10f641f83b087b320442bc807a86fb1e7c1f78b750dd201ec2bc893686f7438418ec0091f5d0006000831c86f300044624373800221521b5c00115850c0600087c0858f000468e4283800216aa135c0010d69093e00083d8849b0004737420f8002292a0fcc001147107de000878283db000421e41e58002324a0dec00103d9067e00089e8832f000455a418780020dea0c2c001155d05ee00085ea82e300042e9401f8002007a0b7c001060105b6000824e82d700040de41698002061a0afc00102f50416000810480f7000403d4059800201620a1c039000904e6000814102724b320a0c43b083904e65368420826f0a8c670412d870a042e1cb92631b9102e632e805b8ace1f3a012c65d0f790006085816b02de016c30280b90c1e112c0128de91dbe30f46d784fb000104a61c3812c8153188c3f14001800229f4054411b88aa4cea05cc1691c2637cc6198169004a04a430585fd06e60df405c8de90a4607d461e80011b5e04dc0b6806903f209aa05ccdaf0252182c2fe816f02be05ac307837d06d6046c23b813703ee15d40a18141041e01a4106867d027202e40b685290e1211ec3b5817114a6288c52784830b4e1c7c3918a5b03ce1ee42a08ced25b105c6384816d026e36bc09c80b902de057c0b58171145a29ac18a819f0e3e1c8c5238a8115060b1c11187b9264905c6384837902de057c0b58373009628a40cf871f0e460a845108a3703ce09e416382230f724b64513895f061e34fa0b6cdaf026e04e405d816f02d6295a09cc16f02da07940c2813882d305c40b78169049a113c04481fb1be6046c0b7816d026e065c6d78c3d070e00043ea8845002202e49168ea6849b046c0b7816d1be604dc126819684d7079402488de849b30f46d7800103f107de0b58a7b111201240238ae682e336bc0128c3d16be300c2278de902e213ec76f4171987a2f1c000c0010151016e135805a828b1f54431927481531f2c012c0a903ee051477b8c331d9e36bc73c810b02d605bc13580a906e60dac1c3850102e21f5417f80250aa6093414180a91dfd0a0e054860506e61e2c3ea8283044a393a141c5fd06d6051405487ad0c1604a4619852902d6045c07f8b370e962cd2126ce0b044a38120b8c10b02d605bc13584d4815302a473c412d800a2c62054c1451dee051430581290bfa30cc2948171015227c46d7810b02d605bc1358a3f06f205a41b9837d06d630f43b38595178e2114227808903f6004470f92ea8153042c0b5816f02e209ac51f81450c1604a42fe8c330a5236bc0b4824d026a12bc054812d177a25da096c1450c1604a42fe8c330a5205c4085816b02de09ac51f824d095e28ec054cdaf026a042c0b5816f04d60fc40b4816d070e2cec280812d119618246db8a9f050627c42b58117015212c450b456b82d205bc521816d153e0dcc1be856b03ea2d4a257c10b02d605bc0b8826b147e05146198f2d070e12ba126cdaf021605ac0b7817104d628fc33381450c1604a42fe8c330a52387471783870a0200144f88b191c4d05c61268170895f38247178e55022e04b20b8c10b02e213944774171947e23bc2638c3302e205146d7894b1e5a3c8473f8f1d09fa12ba51fc4d51cf1252e0a28daf0ece30cc0b88dfb254612c476f48ef9296051430581290bfa30cc29488ef147e3b3c5ed8daf186605c40a287670f92491c08583af14830ef41d24a3f8dae12f251dcc331cfe2f7c0968e1c91df051430581290bfa30cc29486052621093608d8be2842b33d46a84145842a0514126810b14761db630a86d50a6a1394261876d0ec223bc1b04a3b828a356c0854a1f88a62f1a126ce791dbe0514126810b0b23199c6ad424d828a17f4302859117b609340858a1b8c461482126ced70716159c50d844f1de219741264a1b98060e2c6d7802505ba159c6958e12828b0dcc1b5814516a128665268abc942f042c1bc816f02d60dcc1be836b1e5e09ac70045958faa367c1c38f20828b0dcc1b58e6b042a1b541b9836b028a0a849a641459ba2042c10a894b0bfa18142ca876902d605bc135837306d6003400382ff06c209ec0a28ea7070e3a824a5c62302150856085862304290be6332861a842b042c10a86d30c3605bc0b5837306fa0dac17c8025142e09ac20a8665082e07d4601894a942f046c5f1810b042a0dcc1b582f9004a183c6438f2291df1c7c37e481f88b2102e582840a8ed7042c313861b0cca1daa3b4c6652591042e0858b8b1d8d16f61e1860c89ab00cc6f944bb8caa184a17ec4ed178d089632b8612832f079409c8047030b012c50c413982de05ac0b681e5151a012450b412d9b5e37ec410813882173b1c6d7837306fa16f401f8185021604d40fa81368217042c0968d391cf10616085812d1a7239e4085812d06fe061471380071bbd06160c28daf032e13ec7674197825a042c333841f0aa616f40198a24825b12ec5e5812d085210cc79c412d825a042c6d7811b03ca04dc05d80b91cf20e140b4816b032e3c0c76f82fd1d8104de09b8a3a83cb05ac0b68a9102de05b45518045143504e609a80fb1b62310209bc16f02d205ac09b8ac7008a28fa09bc16f02d205ac0258049143d04b625d811b1b5e0e1401987c50fd62f4c45a816902be05ac0b68dbd1dae38f47758429022e301432c8ae5158e013c54884d309aa) (q (ReplayFast.packedGroup 6 0x1d14662487f9506312c6b18793858205e4056804510fd136652e8aef18ca317462d8c5702ce123c05684ad07e63cc426c46dd965635f45fd8383815a0b043c94251834e094412982fa84a30e0c03182510dba338c67b8ceb03ce1d161f9901e8dbb018c36e8bef17aa079c12290188dbb018c2ce86dd1a2a312c122817922951b7615c81e70e8a065480a900d0dba09140bc8c3a8e8b307457d8c9d02f202b443f46dda02e40341f9817918ad0e0e0318bc1197a33346568c73198a079c0ca83f3202d0dde37483770e8a17fc36e861b26361b041b8838286ef0ddc98d42c98f6a0cdc1648d3a8b7316e43c547638ec616ba653c5f90c0e148a649c761142d322e0af83a2990f3d9c620c0350e4530f621d807a9523199c44b8797256212645484c33835e2dca606c7390c2a036c326823f039d300e1c58dc88c8308043204a19871628620e8c57d0bf217d40e84be18afa17e42fa84b90bba07425efc4e50d312f6e1c38612828311840a04ac79bca3f4a55ec7290e4e0d2c6dd4aa78a261ffe270807a8fef00cc07f405d80ba334402f453b85424cfa001c0b5022a000c08840df8a76037a3cac3a501b612840f2457f8976117474341078786235c6e240c5818a373a068c6231e49031600e800d1d9900766e780c5089e00740838ec5012e3b740688e770afe2af476a8ccf0836186421184c3098e0e5c44988051cea38ea2bfc0971dba162456340c59c76031400e8387012e3b7401c80371daa39dc0fb85891dfa3ba432b8613113a200c1d88e75080313b42bf401d8ffe373c00e84011da915fe26384be803b0e1c5ed8e59003a13b43ca401d9b9e00741c3816702c215fc22787c90fde01d4062457f812e3b740b1816118d227c473b8efd0afe3afc55387f68f2b05940b08bde8aff058c0b082eb0fed041e08383870afe37c43ca8e1100622f841d3842302c6059c6ff4be182c6059c3138ee91d22078c722457f8afe1e54708457f820e373c04b8edd0afe2f8401c80370c2a3b5473b844115612f869588ac79daa2af601c80c48aff041c3ff844f0afe3b54447d2b10882202630a841c8fff0e1c0b381610f2a2b1c7084795800e373a2bfcdcf080311540624107812e3b7471d84c71b9e0e1c0038e111cea041c3ff8031006e00e49238df11cee3b542c4857e820f1e543e2409782ca2f6c72c810702c2223c76680c31016226c54d83bd157a2f8440488c3101e025c7628b55096a131c20083a51daa185458c4bdb8012373a084c16302c204222b5c65f0ad523060d48b46820f373c4478ecd09f6041a447c00d1b9d0fe632f84550ad5025e71d84d117b62004447839708462f6c3fe88c1100a134404b92af0ca60fe42a9841f1da92f8e12c8bb697c30e2c0b2816109f62f7e3e4880901852f6e2688e7497a7297c0fa4bcd8cc613c435582351a512f2e7e58bbd8cb23f425c7c55319111e0e1e1878285570aac2244b8b87862dd2259c42709652dd622e8daa96a70f0c91d4b5180322cde0058fc8966b322c1d84b2d8ca6184a302c0310c092b4e01c8ba893cb00e432e89e4958f2e3c3e44ac380660e1c07f4ab58cb6184a135c31b04d528162478a04955f1ce430e86c91a120ecc6d94aa38a9a39ca499c93309612a7e2b392af00760e2c4994a918cce07941cc8583083d2a361c48932950f0d941b8820c9503131c6e64a7d8da6130c26085730a1a01ea53dc589088210ec21f84dd00f60c7c537c5e10bca31a218fc113021a0c7c54342a78b12290c1538399076e12fa153c43b087e0e9426e807b0a26119c1dd429985320a9c0de46bf8f3e198c2788ab70d7e499246ac8d512b129b63339320869304341a4811094d71a9c1aa86a291af13b446b839494b719642138c9e94af114c5694a5388a64dec5e24a4f88a617ba525c89d11220eb435883929487185c2c48a43098912ce22a84b29487185c30a858906d6130a51fc587098515fe3e18441089e107c1d686150afd28ee260857302bd257e25c836b1ad1216e2e5895e861717143da81630616216a51cc23f19f11a963cf86630d491ad633386b48043129c01080a290b71d449144205a5ae216c10242f585ea1de41a8825684270d941b8821286ab0d543d64a3789c20e9c27089309453151403d4643806a386a2d3c23f0c8629ba1f0c3e125ed168e00483e882b7176c0ad459d8b3a168c59085971649168e2cc859f165916762d185a70b3a35822e8c161091201a42e84817895a17045c045d18ba2205a50bc6151c550d261a4815c93d316cc24f807a92bf1c443cc4093892a024a4a5d14f237e078c80e49118aca1f3a477c4dd00f5237e3328171888205c2462c387149a48ea444c28f0a02031a163c4e5058d215613082891f2d20fe0d78f888f970bac7eb47c186160c541888c1e8f2705e443f4783949a0eb23b5c38911e6491c39b83f707591d9e59d906e8e970f0c8f0472387121f5a35ac579083d183e8cb91b705d64472305d10b200e078c89344d98b8212b429784d9110918261b8837704f108b600988f6812708b40494605822e31022fed22d258a03222f5c65b0f25174e42f88c31b3116ae9588897098e3a622cac6d10cc630322bac3dd074505be30f83a3088a05ba2b5c5650f7915064888d751ba913568a7915b2572454a1bcc379098112be30385f90026003c291447b8332) (ReplayFast.packedGroup 6 0x29962208b5e94bb11b403d4915922a35620a1c14319ad295622383a0946300cc5184a51871646ea2d4c1af0b51293632c87e4949318948b445a98b522de2523ce5b16f128fe57b938a8d1b243c346442b8cb210ac02d45a98b5220e251cc03b0e4528d61c487d5178928ce1c4865911f528c60f18e34945f00e43ea4a2d8c9a39a43234a2b9cca191a3bac77520c1289e2b9807a9447109c4a483931443131c1de856e940b1cbc32741b58e7221a4394835103691c1637f87050a9a4be24f4c00d1f99256e01b906692b31af432449578a960a0a4a9d00720320bac81548e78bba239a119c22f04662a22499c7390c3a029432684a507d51ba629786e8918f1854463429f870e0a7a05cc03b01711aa644586a88ae30e1c2b8457f870e15fa488c6d30e5123e601c84b291bb197c48840f5870e03d246dc3891ca122e630e8db2911702dc6b941098076042243fc6d51acd101e32c840690e30e1c25d43d98b060f62435c62519a921a63648d8e90b71b5c51f433d867a216a41fc3f11a6d209e30e8d968ec70c843b148238a9627a204bc0971db9205e00e8ecc8e6b0e2439a4737870e1cda3fdc7390d92187437e83271b2d06960d281a68fe71ca42ef87268057129c0158e168fd313ec65242f58db20bd46df47c1871624ca2f0c3a30f2a036c39c85f90ea620aa248c72d0e4e2a3c65385e10a8e01ea206c4a7013d0f1e1c58657085600d4206422b892218bc1158b09078d1e760f1906a8f27126c355477383c647923a8c545094e01ea3a2c4d107f51ba62cb88168dbb11c45bd46c59a3605f2354d0d50512437a349ce8310f919de01c919a8b8b0e2c6cf8ca28a0f141c3f4401f868e007a2dcc23b0d8916762d685d500f5162e2eb857908c201ea2b8c45d0cb629341d8456f96de2a7406d45518a320eea26cc2a3026e14740f884398db61cb21f9c79f152909c6137827100b10f862c592cb127e0bdc99f86f924e61dcc1a886631116214a1c1c6670b0e106208ec75f02390dde233846100f6153453e435d8942497a1a0c6d3098907be2b48dfd03dd0b5e16b9260866f0e141e18c9f0d52184a02dc03b00b50c462a683e0840b17e43328204861f224c41d888d246e066c0bf823184f62f8a09fc231069a04fa185c5850f850bee3138d8485231624558841b0c32119c23084c3098a0d242a185b700f509a659a8b1a84cf140414782bc84a315441f54241870e1f5a11ac37f0cce2be2025c711009508162368ab683cf0ac444e8bda82c73e4c41f8f8682471ed41a085cb110d04862cf853711c622e421c40ad835e3f3a048c201208d018e7e081af1fed011602283770dd21484360404586ee1b24022404b867a1e72022c6ed06ee1c243bd86ad0dd21bac98d8a390c360da410c8371047608d412085b903161b041a185af0cfa1a44726869303ce1ed40258045182a30845728bb1188a0d040b1831105824c92022c7b50b3a1c2404885c500c60bfc17d80e70486094c38f804515ea2c845168b1f16460d040b38120808b058c18a8123015a291c5f3804504a1048e3da8c6f197232dc5328cb5068204862978489265102b618a81630f6a0b040bc826710d64bf43f9931502460d040568c8e80c7018c09040918b3a2c9465d8be91ac21e4c53f40638122018a090ccaf179e3434585879314e502463da83370ea24b644ab895310ea0d7456d829115fd018e5f28b1f196a342c16083370615012e031859d03161c2409082050122012c1f9826914ea32c468b8b0d061e2f42134c3f30b8a1ed419b875125ae255c4a9887506ba09a41488b0086bb0c2407882ee8097407c02580491456289c510875102f245c2048c35d01220cdc1a08c8081231ed496c895701224b4c5898cb31a3e29dc05687fa86bb2a145948cc317ea35ec187c049070502464ad8f4312a6120c187829115be29240488bba861f120c5818a6918e20246025806b01210a460bc8e911a7508163da8709040a2bb461d8c29176a31440b183370b9e4c6469d42058e1217141ae871f040a0c3c148420594a230d46168baf182601ac19e819504090a462e283370ea24b5c4ab895911ba21c42b883f318462ecc60b8c2f05820654122829086bb17143da835d066e1d4418792d712ae23742b8856f07e6313c2568c4c86bb30e45288c1f15c630dc297848f0f82011c05688f8861f17143a880f115c22b64511816705910486031859d03161c2417f82fb01ce236c1218d6904a609ec38f830f02420d742e284d915d22bac57384ad07e640da26cc7b502c613646088c23184e30941a084830a5e4ca226cc311024a09444118c1912a60d0496b435d95da3164614831104a1048626c812107e60d7226ccae7008e29521aec65306ba13648c981dd2425136632984330cee243441d817d230206bc1d391fa86bb45bc8b68677071623a46e3430f861e012c0248a31146628d45138a21145e12b40bc83f322d90c3e3da901f201e0c3c1ae8b03198e33245348163062a14bc2e58a0486bb1ed42e283f31602330465f8a6702c60c542978a04861f0c3c0bc826904a22ff41f98bf084d32b7c1f98adc84a302b40928823104e254c434826906ba0b0496b92d90b962fca0f3c0630b3a094438f84bf03ce2fbc593887f1979079e0f386dd09b230aa36ec745203e1b741f98b3f1b220e0c6034745999a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a1c52a861f07d92a4646282c7141124c62708931150d29562708a54950f13846c64a6d826a264c4b0806b131d29261e783a4942f487490f86af24351e961e9861f14551e1e1c391b88dcf0e9c0cf83a487bf0f7c03d420f8f0e083c2efc387071246e2107ca6d0f0e0e241c2820f23560f4c068420f841e1e1c536851907120e142ef91fb19e613946ad875f1a0e03422efc20f0f0e29b428c85df07120e1437387b11cae46aa373c6cb041e1e1c53685190a361e341c4838509da0d9c37380190f4a186c3af8a1709ca46aa3d2c389070a188c52491fd21fa46440d787a494db23143c3c1f714da188c351420f841e07dc1c4838523561e1c1078389070e188c2728a911b1a3c8c1d284450a8a01ec28991b88f0f083c1638a09041e0dfc10786670b0e2f7c365876f0f0e323422645ad870a0e1c1b691a88af3188c548420f8eae083c2a285f70c0e16b43118372841f0e241c2838b0af217d42fc85dd150e47e4333820f15c92a1e2c888c48af315e44628a6b8d46294621f8c3c8af30e241c591c70d96199c2bc84190ede11843c3807a8af3199c1c2838b0af201ec0a091ac948b14648d64a27805a26d2504c389070a46aa462c3890716471a3abc38714a11cae51b807a8e470e2c8d646a387160e148d64605870a0e1c8d445ad870a0e2c28591ac8b2718ac6ec88c48af719643914491916a1d5a234c87108ba4dea1f4c3e909210db600b819c841b10cc1c9419d88d200343328139033a093a0ddcf7100623d9a09cc24f09560834234866503760db444b8a09148a04e21b6c1bb049e12ac10684690cca43ac2bd859310220db455b8b871891164e88e801320c2093c10691b70ad20e2c80d8605217115ee23481bb223a004c830803721d6093c10691b70ad212ac6248593157646d20ddc4690cca31242c2857b083a06ec288c00d1f8d04e623486650b5a04e420e8205087e06ee2348665028204e40bd807b077614440dd45ad849e12ac10684690cca0eec66e8c49083a16b4226463f84ae0c6c12944eba5aa13aa2ecc1e32041164e2348665083a16b400c820d002629142c983bb0bb21aac35186bd0c7e34a43954355a3aa195c8ed42058bb208120ddc20d08d219940dd84a10f59093e12789e88377083423486650d4e1a8c0dd83548e7b15f4513449f8e7a093e2348665083a0834234866514d60eec24f8c490afa093c4118a7d0f5b1eb455b4a6b841a11a433285190a26142c624859d094229aa39ec46918921cf410684690cca16b45438585235a050409c817b00f62adc1dd85110f5b0d543d686a706d24992543c73d0b5a08342c985d9040a04e48d6473d88d22d5a116c4d11a5908362348da50af2160c00b81f70cca1074573807b08462dec009800d041a1cf411684ed07760ef40bd8a8715c613f448f90ea95c73eac7bd8d311fc52a1e7d68f831a623f9a116c4690cca10746d285790b06005c0fb8ae700f61cf4106855316f6004c006822d1fea2a1c8278ae321bd2a1e1c5842316f63eb47c180370c0a3dac2208bf71fcd1cf635f879f0a221cf4984422d841a11a433281f7001a005c1168a87123e3e7a543c22d002e07dc0068f9f045a11a46d2855316f60e2c25a88cb1cae005c00c90db1c4a31f4873422d841a11a46d28583002e07dc332841d15ce154c00680190b22180c55b878d150e08b47f14a8783ee003400c846916f619940098385123e3efc1478f7b1b6e3eaa119c28f0466387a116c4b51186249438c828f22f908362348da50b06199420e800d041a08b41dd817b1f1908b62348da50af2160c00b81f70cca1074573807b002614445bd855304591e96147927d0467491438c422d8b22428c865903f215a433401b8aba841b0e342348da50af2199420e801703ee160c573844d001a2dec106822d1c9649945d1837115110836234866500322dec00986a70d461e94543823304192b9e30384a1093e13c429283ba95cb01ec22685d508312b8e01b8a248f3b3ff43ce9054837711a42ec8c4882730f4c30f83a50cca11a409c41b9837206ec312824d15c309dc02c4a73953637645aa4a3b89f223fa4fec83f1bad11d630b861513fa11d44248a3b098527f630b89fc909321242a5807a8de31bc45394adf806e090256ec83b0fb6185c0d78d2f15b74e240bf4ad9870a372447d928115a31f6c0bf819b1593096413d8d4a91af185c44e889111ae0eba517c389145d0a7e01c8455053d1f86158828f0fc22e0a54ec1af051e2dca348c6d30982131430e886110d206d439c84df0d220a0c1f38646952b35a41ad809b02212a165218768950713e458c4a7f8a6a2f7c2768b8e94ef04d427d80c8895b12b4204478189a21a7a38fc7db1076185c0bf938903351c0636d84c11a961c04169871f0f0122de30b8229054633923f3c6171c060014457875791262b4216dc4a30b39009e16d802725c9015e02b8f4e8de30b3c16a8d4a8a47151429145fd898e22da2e8c44f0ead01be312935280db0e1c03685fd01921f9c40580711bf501b61c3806d113e0ec4039806f159101b63ed852b00da48b2265c6f10e4d0b9622e84fe81ff114c27f40fd87860a7a027c03319b2045c26584cf0716359414f8dfb0f8a12b441087eb01fe03f402782e50ba129d6237807a94e7073402c4a6989be143425e4a678ba6031a37ac4ed0de9) (ReplayFast.packedGroup 6 0x186437e8c611a990396092801301260344092813b0f1a17a42c1841507760f542fb843b07160e1424f92cd0d82006421f844123a6027c18c8b3301ca03b40bdc3630f160c9c6ca40e5871603940cf40ed871603b47f940e583f205ec4f680e512d105ee0fc85a10a5e05ea072c16700d226544cd85a10a5e03920fcc96b13de01a44cb417b83f227cc4b3816702f507e60fc896d12c2058407241f982ce01a40bd899a833f425484c878f212d05ee1c58a1701ca27bc388870b139a4be44fa40e58f6a121c072413b82f60eea092c0930a6a1d5a07bc32303e903962e7868108bd03460fc8441033e11bc2f285e308da17dc2df85f5024a104c208809307160e1c18f812b09420c44819908b219e44e408b8977131a261409a813b01ee1d1c1e483b30e12034438886ed0dd625f44bd898325f20b4c0558e4701ca25c21d9c38b070e125207bc11712ee261c07b897f131a0e2c1c3920b0f1e18f41d943118126104418881f889430e2c1c383112411125628488d50f310f26365876e8767045c1c4838b12ee26344c3898b027615b2188c4e50d9a12f20cfc19f03f30494302419f824a0e2c1c38093082229440cf91ba824b10440498467062204940cf8a50824b10441888017012604943a3846707160e1424f83b30bfe07e41bbc6d306ee34220fcc4b9001a0e1400c84bf0a9a07e47f243b388220c442338497012601ec2d984be83f31d1c1c287ab05663f9c3c781f914061c3c4e8435d893e1dd2188c01908ce29ac188800d19510c46233838b070a127c24b817b045e00341a984e7109508be18887a4824b119c1c58385093e1044049812502f6294400c819f045e212c00692f706a70e2c5a78fef06330d4c1c581d306323fc21a9c38b1fe50c661c58fb30d5e2b144d0422f824a119c2738a5083f3284c4ff8711139d067e26e84be824b0e1404986a313e246da078cb610f6103464c2898d0e162622049c38b070a1d2424f80d12366024c068820f070a03c43c791b681e31d240688385071646b428c91b481db14fc505409381a20e141c380932352083c06883850716127c5228e0e812707e4068838507160e1c4d88093141e12845d1823b06ba38dc24f91f501d71b34426409381a20e141c391a903f226c401389a3070a0e2c24f80eb0822067c00c89f913c6004c3178487070a0e1c02b896f079222a443d88671242024c6a1806902ca2674117835281d703ac10781f913620d8c50a802713460e141c583870a3e281c02b859b12de125421083b313c60dac31789fb079214dc45088eb09ad03ae1c58385093e009c10781f91362034430a8413082a27e450385c301d605948d940eb940e0d8c50a83890ff208bc4c68791007e03ac4ee834726d503ae18c859b01e203ac07681248f2307cc52f931e83f31d2406881f90ffe246c0688385071646b480d85130f21246e30a81db004e0e140f1818d22991ffe1c280d1236107e61c280d123620e2c1c280d103f2078c8d6806f229907e6068874903f20e141c591ad20361e4628581ec8ea71e3c119474981a21812373c441063d034621d838b070e0edc8dd80d1033e2f7a1dbc3b701a32dc42a1838b01a22a9c4f440d187160e1c06891ba8c7b0c843c5459f8476193a1b9c6190985065e30a83a4804f2a4401382db032e17742cf86850c7a10fc208815f0986185c1b9463d804e0b6c0cb85dd0b3e1a14548863d0a8a057c39e8a368d0b150c3ff463d8742009a2cfc197004e126424b83a1004e065c24b849915220b6c25b836b0b3b18541d14197804e188c16d8a91004e065c2a186e709861864210419785b6009c5488197087616745ef453f942a1a044fb4291870e47020cbca91032e106a0b2c68102c9065e013853f05b62a4420e86650a360e1c2ea8589096e15cc39e819725620e7c0f9894b02561d44023c4a5134e26a44bc8963135a011c14890348a7f202454845258cda26b228dc50b0a26294429284190c2a146a292c5130a16294423083b3154e0e8228dc5130a16294428d83cf0745146e289850b14a21cf420d441982821cf420c448187720edc44b86150f2d0b6e1c589e90ead0a4610786810d0a26c448d89a4849f0f3c21d835e847f057c3cb4027870a0e2c8d680270c0a146c1c290ea804f18141c58385148a0e148da820f070a46dc05b8a91004e08fc12782910a5217d42fc85d51c6e0c02148c0b7004e093c293823f1522181c71b931b0c7a4d4a127c23f1522083c1c2838b049e383c3a98e611cfa17e430384a900321494009821105222ada013c0270d4507e62fa85f90bee17542ee81f915c9059634289c8804f18141078a551c1e02dc54883850a160b6c3a48589082e12dc20a873d002612043f892f314da00ac01380190eea270c4e489b7137625cc4de89b90f761e443c7853f02ca167c22f47498a2602dc1078749150d270623582908e930e1400c8013069208443ba8343139227043a489c6950f02dc5488a8708c2004c3f892f314da128c20d4a878a26142c54342db94aa1814289850b041e383c54882db08c22a4439e8a87886e01ea16dca910026142c05b8ccf0fe24bcc536842105b61072536ca8714da1e3c507868513f129b61c2913714da4212543c385150d2ade3f88775150f26ec4b289c9131e1e3c034908494ab16b4548445f87120e1c22f43ed80f6)) (q (ReplayFast.packedGroup 6 0x4fc167800d137225942478f0b03ae074c10c823702ee29846ca89a50df2012442889c6804304ac0258021059e00ac11e800d06be073a010c12b07160e1424f804b001a0844010809f081a014e2ce8140804304ac240800d11ee012c785838b070a127c0238067133e270c02989bb0836223c1dd854b079e0084141823902ca0284031917280a7003447b8067138604ac24089bf00d2012c1c2838708c20ed460089b700a60d0c29880f1045504ee050813a80d3012c333841d00d2012c1c58385008e0ed41d091ac827707cc1c591d723aa454c8e985d90fb904ae1c58385008e46b2034c38b070a127c00c82110cce012c20f841d0b16153c0338973041e26fc2338d39008e0e2c00b8157131e02ec87840478096011c009837f00d20e2c1c28047093e04ac2da813b04261e2a09dc0690df2012c023815b00e6057c1ad8d4b06420d1417f412b8096011c0ad80730256057c033812b008e0e2c1c2849f0096056c03489c70276118423383b9137e26e42d287b70972145c2b984170e7a263c1bb88490a5a15342a781610b9a1eac4db89c512e60ab44e4415f80ce0e143078a26827701a4025813b096e106a09dc04b00ce04ac4e3804700e60e2c1c2849f0096019c4dc838502be270c09d89a50ce646c20afc04b00ce26e41c2866d236104ee30083ba8257011c1c58385093e4bca034c04707160e1424f801325e60e2c1c28047093e012c039815b06fe04ac2be801302760ba420b801702be055c03389b91376263c4e386730cda26944e1925f095212944b2806903110ba603383850ec616bc1098327136a0d6c307413b809604ec20e415f870a46c209dc04b0256011c0ad837f00e60e14230873d0a1620c4307804b06fe04ac1c58385008e127c230873d02b6004c285883100ce00b497989b48257012c1b9841e808f012c17480470b120dcc5584047870a0e1c8d4815f00962d5c174815f111e057c174804b083615f4530813b070e04ac0f9894b083a012c1c386150c3213041cf85450ea2011c03d415f8096181409d815e860b1b4c53e857d09850ba6272860485a7319c55842cb88c6297215fc32105d10ab638580bb09162e020afc62309ca14d40af839e81e3012c07882ad0cde19cc4f342ad809627ac3388a0a85230bac12440ed89c20a4415680ed00ba129c24e880907450ab626e84e109720c043e1815f0b390a462c48a430972322c3e141f987420e9c24c847482b3119453a406780ce05640258f2281e3012c4d78525134d019e033875681130d440788a0c80cf0064033801307120224832820123010226009815900ce012c1c5819f00e70224039419fa3060804833417b80163fa20adc5891562106c91f89c082b328240bd815b0c09019e1c4838500ce05648d5415b8b5a0e1400c877482b3019c2d68385236503462a585451061019e025806701a205640ad81fb0eae04ec33283a1074e185c26184c10afa15140af807b094a1a9a0adc38b070e46ec02584dd01c905660338290827715cc51b412581ca137456b40e58cca107420f84630e7903462ef806780ce188c06883cf0a6a012c2898685074d034602582be811313741e883a080e701cc0a084190e7a119c39540738a361864260859d079e03b42624067918a0e2c1c2849f23ad012e025807300ce0344044862309ca2922068c53500cd024e0068fd881130edc033404b80962312039c38900961e1a033c389070a012c8d54057897220c42c088ee80ab0224007817302b1012e072817b01ca0e141c583870276056c09d804b012603440928c690a2e12e42be883110461b6c1c5838700e627bc4c989df0b9a058419f80670a62259c25180570e7a26a42a4854d043625d44fa80bb0f720b2c28188d91a7e0c1418a8055130101ce09d804b012603440928c690a2e12e441880730946137c39e413b8096024c068812518d2145c25c857d1062208c36d813b13e203941c58387137626fc4c789b70b9a14c40c4806912ca128c39e85490a9a25cc4e280bb05962bc42814189870a0e2c1c3907d2112127c2a890850f56421c3c789c8809704ec0688093024a27c463480e5070a0624025860f005a067a039c07300d625820cfc38507160e1c4c889b513a601cc0add07d00320d72025c18902760344049812513e231a40728385033e00b430780b7168a0e141c389dd136a274c025868913960d3c0ad8017098a47dc30c86aa80970e2c1c389dd136a274c4ea86890e22172402588d50a11067e0c4809301a204946348b4513e203941c48385071624740ab815525c617d41978365069e183c4e589dd13ae2754388856d0f16276a0c4c0e502f70e141c38013000e3f7a09dc385071605ec24f813a82f70394302413b8032004c1084125870a1c8c072c0d1012604940728399077503b626e873c81cb04940688093027603942be84be81cb024c0688441024a04ec1dd83d500264b341c58385093e006421d80e50b7e1b041c591d3013e08440bd819f0312176c2f380ec833f0e2c83341898716201c4f9899b00d225b20bdc38b23ad03b650389fb140627e4507896f0b2e14bc24487bb02ca059c22f40e581260344092813b01ca176c210843b024a024c06883bb07aa11041c58385093e4b34360801901ca474c18c878d073610fc30c8667002e05ec076872d069e062400082ac81db) (q (ReplayFast.packedGroup 6 0x134441391e123ce06bc5504827913e2d4c860474b9cc61d2c1ca4809a3d62e1440447d5835e1f5486047b984b21ee2404c00921f11ebe0d787ae87930e842a983c88d73234c35c800d00260db47b88fd3100f1e847e747ffa36641843d091ae8ee706bc3d08d9f204e1dcc9b347f98fee367c41c879d02f91fde01980371ff91f9e86090c50f4240f23eac4d1204630148ee46e58caa117a03fc441112e107c03f805c8d731dc446986b90dca1f548cc91bd0b5242ea082c441112e107c30f810507451f761448d5c8faf211c7e447d58dca46f43e4c1af0f8b367c2ed884504b2066c3dcc27b0f111ec687f87a120951ebe0f186af0caa20da3d0c0370a7d1e6601b82128f2300dc69645f78bee066a3c3c5870cce257a3c1c0370a3d1ae60fb89e923750bd64f885130b0e046442d86670d720bd23bfc28f0a5918f632e863c8d270c24349475f8cba1d7a3b7c25904f630ca3b6c6ad14091dae1008b1a8ecb13e4377475f88a61be23aec65f1a051d5e56984ba8ea3108c791474980722aea395c5010be50ade44e88b3056d1c16145823c84f30a8436a82790e091c8e145840c8e233a2c5ed470f800a227c23a926307860fd4023470b807211543de4705854224e41b0836780160bfc1b38369068e07644ec46f9978e3c343de46ef8ca238e20b2c03902c91bae32c86c18072011a353c6cd0c211a8e0058fa68d233554209468995a62f6a2b5c4530ad51a0626086ef07dd066691b92470f3e198c0cd819904f607ec2248c6b0d5519c636486230c364c243d0875f03ca1bf2336c83b08bd194692384128c871b4c534873b192519061bf8b8c8c7b114c50c4315801a0f4c16a42cd8daa2af412b427986c218fc18a411d8c3e4bc4368873909ca1db43fd8b6f104e09e408e82cd0e4d177e27685de87f300e41fc462f84c248aa187c1af061d18b62958b908c27498c2104611800a1242302c13705462af22fbc37f108917b60f184bc847309ec11c45eb878a104a2f3c2590451177e1518728804300843c145a9804216a22edc0211175173e01086408b9b008452345bf804228c22dcc0211b45050e01081428b6b00843fb42fb80420bea2d7c021156912ee01084ba828b00840a245ad8042190a2d3c0210bd516960108a1c844b008411245a180423482060c02101810e4601083908b27008469544f7804213da1ffc02107fd163e0108d5e8b17008499944c9804213222b6c0211b59153e0108da68a9300845d645458042361229fc0211a9114b60108db68a4b00845b6451f80422df2284c0211269140e0108c9889af00845b244bd804238d2254c0210bd912960108e1489430084629449f80421dfa23cc02108f112660108c82892b0084308448f80423022244c02118c5121e0108c90890300843e4447580421f12231c0211c0511860108dfa88bf008447d443d804237ba210c0211b9110660108dc6882f00843094413804223ca002c021000910460108832881b008460d43e380424a4a1a9d1272242196401083530fad0f7e01087e687ab1964446890914450f4628e82ad09890f1648783c4879f131c4a043c9898e0a321dbc8dd1bf21c6a1c5c38b1c8d0ece0d48e80873f13e4512416d949205b21cdc0210cbe184c4598def2546300c9318565084e101c1c983ab26b10e2e263871a87131344040438787861dac64f4385884e046a1bfc0210fa9019e03383ba86e709644684363898e154c6b4435f9c3244a2040c0810e6a34b420288b086bb18c4892430f861e3cea1a9cfa7000e29c21a8c28f01190cfe0d7808c865f00347d3432989f2164a193cc9710e10c8e3678d7904a61c1416e877b0ea90c661388d7885ab1b2439c8861181a20ac1b382cf05aa1fcc39388c7172a04743d743159bc21ce454b43118c4e3a543138533150248ea174c45d040211ea16dc0210c4a2ccc3298d8483d700841448a1d0faa09644228b3103d50236010808c82170084219810a855b1a44141c8610eca21a2127c00b037e0b1c499423d8042194200fc58f003e136a115d247045508e60108bdb11e62274115d237075e2fb40cd421987ce1aec327421380422d6c94b420f80422cb20ebc20116e9062626f830482cb11642f7416187c60f7a0afc4ed0a69055e0cd83c30eb905061e1829e827f0a3c036413b8baa28a2095ce43238903c60108946817b1ee412e8922814310f40cd409f84c242aa034c2eb20a5019e1de8021270d018e36984c306d60d02029d1a11b96449a023c7d700430e241c28021008e46aa025c5810225011e16382da804f0ca453c40238c46139c9584021808e0e1c1c591bb00260034010804b025601241c58385093e019c0298063004e0064966821103a626cc1af8a6107a2019c1c58385093e169c4e18027137e26ec023804b002e008c20d897312ae02f40b2910480c7014c095838b070a127c033801900c608444cf8069009601241c58385093e011c78586c103e604ea034c38b001a04ac0238481259a01a2029c00d009604ac1c58385093e011c00c83b51e160d7c1a94049879e014a010c01907160e1424f82110042019c024899f00c604ac006838b008e012c78580699f7e3fbc0d78fb280c704ac006838b070a127c023806700962984050824f168e3c2c10885b90de6267c4e189c50c5a3fba024c12b07160e1424f80670096) (ReplayFast.packedGroup 6 0x33641bd46b1803a415435a86b1006e0074333852b150621848ad46b5803a415401b801d229e0db48ac851f22ad0b8e35886b905c61fdc00e914d003a199c35a86bf8152456a35cc8d305c600743fb900f22aa16f421991568d6b14ac54146b1803a454a171c07f003a088203fd14f003b07dc00e807f0cc1035e30187d4803b01fc0fb86b901ae1ac4333801d05c6356c83f42e38efe256c24091d3093a209c8ec401d803a07dc35c807f01ae1ac433380e7235a43c4220889705c6002420f86b501460172358c66703ee256c8e98b7f16cd035e03f86b90c06035c0fb849da0ce2e148eb40d781ae07dc87840d7801207dc7e6408b8eee18e203fc6b9003a035c33380f5093a039c03f86670d72035c07a849d0116001c05686b10d7e42e48da8773160e173235fcf8b1f9e098426886308117199c003808b0d632a0c1448cfc8b0709843df449d8b221272051c3751a4e028a24ec6b90b06199c7e38f8b093a3dc22c1c6670b06179e00490ea8b0700248509047093b134459d869e85bf21848d240d78cce356c35c80d7093a0b7c19d866709a202c40038583155a3f3a2c1c0071faa160c00790e88b073f3c2c18f9a893b035c35c824b0676199c058800701150cee0038fc685bf092c06bc6b90cce21ec19d80d7093a1e0416f906109f6064c3338037170a2f1c227841d0d7e1dd451f920085bf13ec2688aad05be2f1c3588d2c893b199c27d87ff1631035e19d86670d72007443d87e7093a418401b80d7232d127633384d10ece12742f385210cce00dc450848109da066422481af21e60a8c682449d893a179e823906920be160e2f38630893b0ea433380e70f22108c20f841d0b0611f424e805c8ecf1d9c34f47e78676199c35c887b111a1f9c29090b7116e4282450c0370f221ac45e3478189f61d9c58c433b8d72199c430833b0cce21ec8da87670cce1e0219dc66710f60cea446d0a900123e5a43dca830ffe2a0c59d80b120c11ffe59d903c809b1954813401d809a00740038f66809b007402687fe90b7098441bc2890b491ffe0fb8661800e3f32026c04d003a198401986b91b3e20e43ff8007106e3e2a424c5bf106f20cc0d785a917f24682419d19f23ba202613085ec8fff00cc333852b1506187c97891a501ea1f1e00790f88cc30074330804c8ee72d7c23886be8cc300cc6cf88390cce1b646f08007015a2fe43e491dc8b7f430442d90c2809b01342df81f7204116fe02685bf20361ae480c85d9a002199c2688261016218c48148861204516fe02686b920361b64333900109a202c481488612046055e0d786312712055a058c4d11d39013635c804d016207dc8d640b180660e0c2df404d809a007435c80330bb202c431dd1af232e16a485c40b18066199c2958a830161176601986670a562a0c2ec803308c22004295889308ea18ec2688395251a0f0c130919e8c7743040d78aa121851766314803308c2200419d84d1180a4a34467826125e24692026c1f7009a46b42dfc03308c61fb485f91d5006610cc2ec9250809b007435c804d000e00cc41940d78f9246ba026c04d0cce00cc2958a83011502c68da866725e214ac39b8b19160e13b4238863a8117199c417404d8cce00cc2958a83112616fc0178861236900be08b803308c2200423187ed0f8a13440d48395251a02c41de817901ae0134045802e8b7f199c19dc861218d0ae627d87c71639077e44e92a9109500762df8809003a1fdc82f90690b5240f200ec8090b7e0cec35c82b9003a1fdc3b98391108a077c9c586230f421fdc3308521066a1fe62d490c48cc335bc3fc41df906e474a00ec7f70e8e0fc400e919720363b248d7837f0f4206bc41c80c102fa31dc0238bf9067209f410d81df0cc10ae635c833b0b7e20243ff87f705721dce80c90230b52400215cc623072221144248d2f107206bc0bf82b902fa077c9c581ff03fa2fe43d087f70a560074333874707e21dcc5418ef9008e198633087d89093188c3fb852b0cce1dcc54191e08fff1fdc8cb91af0ffe12040d78d81033246d2404c5bf067620243fb906120d21f24424486788ba173a404c8090c46361a42dc1af17f11dce3fb85210ee5214600490f29097398c6ec923a901316fc3fb833b203646bc0d780c10f731ee42ed45bf8676199c2df88090fee418482f861f25e20dfc83788630512344a404c33b10121b2c3338de09013180c58385248b7f0cec2df880920c2212683388378b0e2f7a404c5bf0fee0cec35c86d90cce37848d68587097213b45e3845d0c0646ca2dfc6d90676199c2df8de11f8d16fe19d86b90fee16fc36c86671bc241822dfc6d90cce20246f0901b236216fc12c8a93045209ec87584fb0a59202633386030a562a0c4044833815a1f123bfc5010efd1d2e1478b828677234c3a587f70d720cec41b8383106520de3fb83830ff340848ce91d920ce474c14481af01810cee469874b0fee1ae419d87f91067419c8e981af0fee12043d0819923ad0cee35c87f923b2474c0d783c30a561204481833a870727c442d84ed098e0e0a3fcc5871ad2131c25c84ed07072f1c696844f08460e0a3ead19d23b237dc8eb474b91a61d2c83481af0ff11d2e3a588d30d721fdc24087730faa06623b9cd9f0ee6477c43891dc904f06bc0cc474b91a61ae43fb852b08ea224c46586b90e96)))) (q (q (ReplayFast.packedGroup 6 0x14403f811f16f634e42c6844f0846061c74f815791a6474a08fc01d00a207dc891407f80a201fc2c68b7b1a72061c00b91ba822b16345bd8d39030e021609c919c80ff014400e9123223e161c36b923c80a3014403f8d3908822dec2278115010a1b74007811f21d646c415c91b2823f003c067800702ad021669c844108462dec2278139023e021483090eb232e08b627d81dd850e01b2042ce9f0cce077411680d9208e218430190f921ee0804042422da0be43a427d806d051e0b7a08fcd39088200247e38d3908462dec2278e9f0cce3dc47e88fcf105e13e42bf86031fa50456028807f1a7211045bd811508d646a40078b7b08d6033c08f411580a201fc08a81391a72110412d91a920c2465c1b6822d160e16e212dc11500fe04e408f800d02af3f1406c8f9a822b005c041c0091f9101fe03f910b0b2201fc041911d022a055c1ae408384b601fc028808320a6099c8948fa70012435c27d806d04f60a3c1ec912a84cf01fc22e82011f4e449c00486551596435c89284fb04ce11ec64a912b03521ab4052422fa23e0db48944083865e447a028c22f010601441af8b7b0dba113c8ac9157001e195450c90e086f70f34451882c845f0144807805101060d7c82a803116f6113c5e384fb06f5020e0288773010601441af8b7b1a72113c24b914f06da119c2e7822f14a1020e028808306be13345bd435f80fe0144885408380a24154807914d0ece00c4358405180a20d7c007846516f6113c36e8083204a409c80182b98caa2862041c46501060d7c69c81f308462dec2278051019e1b740098667001e149c3688de10b06078c2df848f05720a1c6ae90c0891f43dc24790f28b7f467c3d791a28b0746848ee82b921e9149e25581930566149c2c181e30b7e176427d82871861176685087dd21f116fe8748b111431160e8d091e70b06430a232c0510106004c1af8d391296108c5bd846508de1b748e091bf091e3f248de81e51c8d0d7e028807f000e3e9a12dc0130f6507768cf80d921e5033e2c68b7b05ee096a041c0cf1a7201445bd858d01060c7a08fd0ed01b24662067c11f019e01fc0ee911d06bb42ac268911b04c20d720eec07f019e447403f81158cce218408a411f819e01fc08f911d02af1b64855912509a2055a08fc11f00fe44743338115a15602c489540cf80a201fc333911f08d6447448f90aa80a30144067811503ba04e433390191ffa40941af90230572400c0048f6686bf199c30f92f1205213e42bf8603204d077608a8139019e014480c85d92035045603f9007019f0144067811506be16fc018879d20d618ec83481dd050e1dde7b886b98012411a31dc6670c3e4bc4837855b10e2182e301906c8b7f2dec2278243178e13e427d837f1072199c2df86d11bc221222dfd0f9088700247ea435f822a34e42118b7b019e01441af803120c240f426882610f3a25321afc44f06fe20e4121835f088620cc2df444397420f0c31d435f892e0ea422685f50c0611f208ac05100fe414c01883911072045488e80050cce2c6489384f917f244ac0d786d11bc2449208ad053006200144498d3d224e19545cf91290c064492067c051019e04520a4c61f25e1033e09c8149019d04e62c68b7b0cce0d7a067cb7b089e16343338bc709f604e400480cf1f890d7e067877882731de48744115822a01fc333911b20a61b64018860b1bc21424892411580a201fc88e911b20a61b640188391000a20e442288930c16449c0c08b9f04b24494301825304f60d7a028c07f0272110c028901d001a3d9a028cd3908462dec2c686b908ce003400b8349022a3dc401884630fda01440f18fd08d73252c7e4800920c643b401882870a1213243bb4443a00e414c018877e8273199c09c8b7b0b1a1ae43bc9199033b00347e24139833a110c3d9838d027201fc80390530062446c33386d91bc21e423d9c07f223d1e46894853f22491e0614384c8845b43ac45f91b2833b08b43c0819c8ef31b6417b87910bc61de23c8d33f05ee362c08947819a722dec24b858d0f020d242dd844c8f03125c2fa844c833b08b403f911f200e01fc0ce90530062199c894853f1c964492116c07f045a1e045bd8d390b1a113c0c99061203646a4018836d08c61dd496f807902660c7a3c0c01722691dfe88f836d2252147c893422d888634e4211822d002e3f223bbd1c10c0646f2116c00d20c6407485d80310459110e03f84428d73033c00b9198819f163499f82f7019e044a221c017223d0b8e2688ab280ff12ac1718443095601fc35c47738026453a35cc2e30d72110e00e80f506f50f663338521089223b42a383d9083e110c18046b98d720b8a2e7c76722aa41542e791568d7300743b3801d0d720a1c3cc90548d73007435c4767a29e0db48ac46b9a29e1ad600b90e08d630014333869f09a2147c858463397b6156e954889d09f21eca278c00f21c10b8e171801d09ab001c7d7407f802601fa171c01d20aa1ac435a801d05c6458426a859122bd135600e9163006e0f0c7d8800921c613ec09a8aad19de1f8444a889b22ce239440580c90186156c31986390d5a06545c4844f08ba13c48b242e38d621ad4171801d0d72454c00e83a90cce45348aa8441112e107c2278d8722ae154c26a8867114a456445b90e08d731ac435a801d22a6007401b91550786) (q (ReplayFast.packedGroup 6 0x91601b822e80a300dc240923709520914004835f070600340288b1d0b524292028c6d721fe4834028879f0a4213b45f54383806e120491b84a9116a22fc4f287b10aa604621afc037090248dc1af8b1d0b5242a21afc00d241d0916240923705124a0c51985a5035e0984868422fa3c216a486341b3806e120491b8289250616940d781b28333233c30d414b806e052c22a86f90ca619744308603218a216c8f5414b801200dc2409237029622fc00686032381052e01b8245008d047e6fb90f8822b061c00e814b006e1204117811f239a04540cc422f801208ba0ccc037217a216c8e7414b803a052a0c3c187005200740cc8266856f06bc22a83c3044e1b147244267806e466c22a86f904b719648d042458cb243d20ccc187006e00a400e824503320d7c01b82668333187c09e800904b60662122c029030e00dc12282b706bf115437c8157059319648ee42b7848a00dc00e826782ae4722122c187006e00a400e8009048a46ac22a91b10cb21be2122c629006e1b5c00e824504b604f430888ce84b7115401b82150df1091600e822f8c0606668778b852399061e0068187006e46640ab91bc830f00a400e81870c3e04f44238423001a00dc8dc8005116a207c8e04187805200740a5800d0dae00dc00291bf092246a20a5c00d2371048639c886919be1c9a017c38323ad00a60179067029600a40c3801d005e471c6f181990241011613d922d03f61a94355849b008a11dc2eb8936824312043848747233a474c41381208333471c6f181988433196451141998be613b43848747233a23c4090c29f0be614c424087ef0a56245c22a825f23ae321466582010241052e0148187003a00bc8e38de302ae474c2f984ed1bc614ac48b88f10be613b422a825f093a475c87882010d1e1e3443f4109856e105a014c029030e007401791c71bc60422090c0790d1e122c2ac84348213115408486631ab646b42f791d48213120491b87d4805300740178de30052055c8e94029830e007401791c71bc600a2080c6631bc100a629588b5122e1b642f9845523b200a43318de123aa46b404bc659070900a612f91d7040200a43cc402f830e007401790650076120404b81010e6e197432c909f104e426a080c03b08c220840848d9f108a20e429588cb0ace0e7c84e8e31035e1f24697938b0bb605f483c827d050a086c12e8245103a241443e810109ea052a04bd065007614ac46580970242197432c8905213e13b4478412180761cda04bd0650076159c1cf906e805f061c00e803716761184240889f116a20840178219012e17cc22a8a3b053e159c6218109045e13d452683bd0812108c39a84c7071e479c0908199035e0e848ff4121891600dc1338f590241025e00e8097006e120408f91cd022b096c0cc40978e8e025c8e781152335086600e8187006e2cec45a889f0432115451d829f0ace08bc52684090ca61cd41c791e70da237848d84219805e00dc2408b5d0e8e025c8cd91cb10e2473408a91cf033206a43cf81930d9618747e5873907de1c9c5e6864d0432239a08acb5d1256218c422803709f20e7c2af8114845f159c642402f806e055c59d889f005e08bc8e491df0be628ec27684fb23c20b24879402f805e00fc59d88b5006e025c1af85f308aa0a7c2b384f5149a1f942048eed0e6a122c090435f806e0d7c39b43cd88ba0e0e10083c486bf187436c80370326194c10a8de123561f140d48fcb06be473c39c879f07de193410c89590e4e239c69486aa86bf2cec4658deb1cc50b7e7e5800921dd00be59d8893116a227c01785f308aa28ec62184ed09f629348f391e5059243d2017c6d9006e472c80f81e31f9612f412c878904f61e6459e8de1235600bc85e42c9854611220abc37f02ad061e00e81871bc600748e382b98af647520abc84502ad061e00e818720ca00744cc8a38830f061c01b8005116a007415c8c43059215ec72b91e48593007415c8037059215ec01b91dd2342011c2d492e8859300dc00288b51886367c4228157059233ec8d742c9a442233c6c442b9806e472c8e482b92336011c2d48d32830f007416482df030e00dc00288b506be33ec288435f806e001445a8c430c06479216fc01d05bd0d7600b90ee85bf472c01b8e4b0a3e2cf2164c037000a22d416491b91886395c8e042c9a37200dc00288b5237e33ec8d44157835e055a15cc0370f924722133c42b000a22d46218d9f107247cc91081af16f2434a12dc1af239108be00288b51886047a0c3c3cf153d055e3dc819a823f14fc8e44115851237dc941922f24d61c640d582c8810b19648ea407f885213442d64051850e14b200ec1f7003a01448a9401d823e16345bd8d39030e00740288660803b07dc028906700a2007403f91231a7211048d68051003a448c0428d3908462dec227866713d246ec74f91d31f9a0024878828700da140443091d8810b0214891407f80a201fc08f81150b1a2dec69c81870272419c810803123aa078c0ab91bb1f9a00248788287175214242648845159e474c8eb852101ad055e2c68b7b1a72061c4f4407f80a201fc1178b7b1a72163409c818720ce467481090f1050e0e444228d2f02ad08be00e8051045e448c803905300620e0a117c07f003a096c86b822f200e1e04829425b803a0144891822f223e446c33e82f480ff) (ReplayFast.packedGroup 6 0x42dc874818710322aec45a81490026198c8cc80e92345016e00e835300b602e42b3803b073e14ac45a80e902fe07fc72b822d9fa6083e30e83e50bc107fe40e90ea81730074014835300b6004c05c405b8c3a061c02d41df802646e20eec01d028e00a20e9cfd302023f1a0bfd1b523d6187c6c440b9a352187c6c491c102fe02e20d9c00f0051061e2b3803b151a31520bfc4230fad051e0038fca80b73624862865d00b6109c86141378072471a08ac031203d01e627d85f2805f04547c54029803a00a41a9817f005e01e40a39065133204da0a3c35f20cd04de6818776823b00247b840d7880a100c95c4079805e1c4a03bc28906fe20dc422886304ba4a0c916922f0356011c19982ef0cba080c42b8876805f061c0bf8137003a00a41a9802f00ee01e401c820f0be613b493c91d91436474c29f91d680f3472485e8c5f05bd01de017818702fe0e3409b801d005208b403c80d70072115414f8a2f0be61204298884509ea1fbc1178a1b00ee08043fc91de80ef4e2c03b40d782fe188c00e8029026e061c0178079239e08b429083a9042e064c8e491cd21de08440d7820108ba2ee400481d280f3083c133402f803a00a41a9813702fe061c03c861f01ae047401c84550be61204276927923b24bc42908653005d047600e91cf023a471a06bc2430e12051c51785f3108a13b493c80d6828f187c0ee8df70366471a03cc61f0c520e340ef822d03fe00e422a829f145e17cc2958481108a13bc27a8a330fde01dc10091e70a42479203bd22d00f201dc142814709260dea0ffc61f239e4bc43298b3d040211742f541df89f2077c1448747108a218c4959283245a49ac9178719035607fc12e87b505de03141c1420f807228bc42288630741061e0c3817f145e083c6ad43a18e8e0a2441b9283245e48b412e81ab035e07fc17780c51dca0e0e4398d3a86bf13949654309800a0af651991be84cf0a248e481af106a42f20eec84324ee31fc935417f82fe04dc00e903d04c23dc40049047050e266411e417f803a05fc8d58039071d05fe00e802906a605fc09b81dd007200fc3a38a2f000a218c13382611466430a0eec1dd2179099e00284bd0bb616941248a3303560a1418481e914220bba0eec7471daa3b6413391c724f213b47e5800d001246e40ee90ee84cf098426882bd1072218c5bc8181035a06ac13342bd91224aa41cb839509620d7c9574267a4560924142869282ff0074133801d00520d4c0bf813704c20af401c8a2f10720e0c1c7c005146646c21c2c1330d050e0e21481811a5a078c26384d12596475215ec13702fe007415e826686bf17042cc85310916123215ec391107209840c081e323950ade22a80390102001414f85f3116a0e3c2564267a03e00e40238659204906ce09e91cc82ff400400e90bd1f1600c400288b5001a42ec22a890b218504de09b817f20be04dc0bf801d04ce466a0bfc01d00520d4c49f8259036626640bf41b3803a00a41a9893f04b24cfc13d8c3323921bac8ee417fa0d206bc336817e829346940a49196826f04dc82f81370366099e01c857b234104de0d9801d00520d4c36c83e104ce04dc3318de120ce41ac83088e1207904de00e802906a6099c4cc83e1056e0bdc09b9066856f099c3894137a0da114c50c8413208e491c09b8e3909f241ba133c2670db2198c4264267803a085436041b3803a00a41a981b307c2466a0d9c01d20ca00748cd8187003a471c00e802906a6187499f82f71b1209ec8e682bd09f613e48778137239d061e00e816397b246e2012c453004903a62298bfe80a3116432e933a805301440748029003a061c0b182b700760dfc42281b3058e0d7c824418780a200740c38163803a0144832803b0052058c3af80510c1503a60288383003a00a407490650076099c1c280e109ca00247ba438586fe21140048f831ee6296494142678076014401481b38dae18441c6909b036606bc1334383803a01440c380e982c6014401480e900761b5c1bf875f07060e143318de1210619645ed438580123e021c1c03b0dae1844301909e86bf41cc58e9080856f4104826908f18be41d20c3c18720c9099e1bf88390c222de483b41b3a07e1844821416380a200a400e81631eee3de401d8f6d04ce3dcc0d98f7d18be005c7b741b39ef21b5c0d942679ef21b5c0ab8f7d036705b47ba86111efd061e01d815720d1058e028800d20c503a600e906500a306cc0c38051006e00a436b8193000a12041bf889f246e20e413382b708aa23fc37c84ed0cba130426380e902c6066c0bf827b10aa11247ca42b7806e120491b8fcf163a16a47c780171f09099e0c380510052007415b803704ce055c7e742b7806e061c0288807056e3f1401b8481246e061c028802902ae3fac00b8fa106be3fe4056927c86bf362436b85190d010ade7ee81571fed061e0c38051005206cc22a8037177a1be2122c65d1fa506ce0288195803a3f2a0c3c051005200747e58187032a05b630f84e502d9065601480511f8e00dc36b86111fa1061e0288fc88297198c3cf87930d49045600690ba80a304540c3803700521b5c24092370296014422a85f30df213b432e86590982131c0d98245001203a486882b7163a428c50d90a681d300dc1bf883909021fbc2309277100209845bc80b50b4a0924074819500f1))) (q (ReplayFast.packedGroup 6 0x35a425c850b0a260d2441181ed145a026c54a874304a60bcc15a43d791a6146408c88310ae60ddc2a892d507ad0ee6469836d0032379c68c910e874300648be40cd80520e541dc84910742127c06685890232257c3298436819b0db42588519023200342b98377019a224c2818fa6896347ac8f087a12255127e1d0849100320ee41ca8029093e162408c918a893f462c88785190232140c2b9889306ee03321d0c029072a0ee400c849109620ee400c849107420f6c24f801721e5127e014839506da06bc56c865b093d12f670789190f5512c605b870906da1b6c25e84bf06ba0a3c8ef8c33035e12c2266c58912bd12fe1b68de708be140c887858902b635a421184c7025912f638480b70db6478c8c681af153a12c612c825306b60d1415a836f05fe16244af865315b1124600c83b9072a0db43ba91b722fa46cc8d7938b0cb616e21dcc39505ea00a6014836d072b0e545ec40678402196c078403d86ba4692014c0672346019c82f80672296019c00c803d0052469c24891970cb612b41dc800d1f5112b632d852487af0f5c39e4491a34e463c32d848f07724442033c019007a00a41d480670ece41548ae914109221ad20a2c03705d60512033c0670585127e00b90f6893700dc175854880d3196c034858a892749dc21e406780ce1bda1dcc58902b6108c07184c7098612fc30c83b9199d019e00c803d0052124c24d80670b12046400b800d093e43942d382891f49127e0ad84230b120464248865b2316104c071878f051624942638719093b13b425f40678cb6005c006806708be12a47cc40678cb6127428c86d3023213042b984c706ee019a24ec49d006e222c2d3910e893b196c69e449b802e00347ce8493007a126c2c48119003246d41ae917c8937006400b800d1f3a1dd488e917d006e13da249c02908690b9e32d87228127098401b82eb0c8100f604982e7072a00f400c80290efa0e548e683950926196c22f80470fb600c445f90168927465490c8781207100f61ca9151007a024e1ca809286bb0a3c2d3403d807a0b9e1ca835c807b00fc00c8029072a124c82d8e231c42424c84882870cb608f42068047011a0bac173803d035634ea249c02900320e548e89181239a124614385a6891f196c246c50308bd11ee01b906480530e540fb801922a200a48c044778b7237da235c7f1123a3aaa22cc65923610f66144839f811a495411e43958dee0e5458286c08583127c160858e872b0e7c6a983d8855f1e3c14482ae823f047c87b43338c260e52183c83725060b0612c88c0843b127c0d4818f04b2163a057c18f015e064207ac21d06660c1c16080f4873f11641cf805b0441119e32f91b688cb224c066445987b21bda21bd1e1035e2b648da4435801a3f5a215c3f10a81066632986590331102632f915c880b00d401c8ffc87b328bc1ec4403807241821fad1130a3e44521ddc659084e04b2066c831019a0eea1edc01721f50f661f88541082d0f4632f91a6873f00641cf43a1802e43921cfcd9d0af6461a1c7c7eb08e90dde1b6837686fb0df472642bd8d920af2117c5f5045d0e0e36a8604855b0ab41a0424f8032093a044c5e301110dee26f864285eb0db417a431580320c521afc6d307a10c362c486e685a7162416942a7854e056a177c621188d033e0678138809310ec024405b82ee016a15ec62106190ae630e85e084cf187c3ca422f8aee35a42db834883bf15dc21b41dd898e038a0d9c01d22a1055e44d92471016299a02dc15700b6061c01441578366055c62f824b0051074e00b90e8836700a40cac00f017105fe0078f9a82af00a40a4805b005207740c3801d02ae00ec0bf4187800e3f3a0bfc353127e1dbc99f416d801e43b207aca990405035e32e91b280ef2efc30080a480b7016c06b927909da1b5c014801d01ea01dc1c680071f96074c074c65d0ddd01de07a805b01ae49e4965854307c2039c0148065003a051c0a4817f0752031427687471f16374c03b8fd50a3a3e6c1438835035224ca03bc07705120984074922b08060f6a07ac0d7005203d40b6877081eb05fc02d80d7030e4b2c2638fc70e9a3f4206bc1b3032a00a402d80f5003a077c06280070c3e039c0328fcb0e8e3e2c6e980e90ca64bc47ea80d700ed07fe01a9002832b00a40038fcd01ea00a400781df000e065430f8fc51f3636245828d0283bf00a400380131f9103d607a81b382fe3f3207ac17f1f8e05fc0ca83891f1503a61308421087a08f49409277050a09f45bc8181049206ac349405b803a0d4c07a805b005203a40a3803b0c3e04f43af80071fa503d6074805b003a05b41a991b90076187c09e8a35238103a6074801d06a600748d5803b071d03a600e835303ba00ec02d86d70c2205fc7e8405b803a0d4c02d91c700760ae202dc01d06a6016c07a85670076187c0d9852b073e2a7c45a8a33098e03a472391e50a423f520d9c0290076001400982bc80b7016c00e835303ba00ec2b381b30a562a7c46d839f146613b40ef81ff11e248120ffc03b0a56224c45a889f0ace1cdc72983f483bf00ec29588b501d228cc901838921a506ce0ee801d06a600a400991a91a4a46fa07ac01d06a600a402d818701ea003c8774187803a077c014417f800e00a20a4c0071f8902e60038f9a80b706cc00e83530052077402d85670076) (q (ReplayFast.packedGroup 6 0x43848ab81f922a2003c3ab905483f3206c0fc422f89f203ba0fcc1f9229645048ac801d161e08bc857915d0602454c134915b041e0b541de838320aa13c41438a9b09f6055a1c1c6c908ba08041d6812111321e346054269851213e413480ef20aa24ac492880d0ba6222427843018c3e007427286cd2562403c178910b1ae24a542da422f860245520fcc81b07e20e0c11783a907e2090c1ab861f03f24504885915b22a6007427c915d174e230c9519247076648ec80783bd0f2d08be1f88383045d0f8e237830a87af1ce455e43838752090c1ab820f1f5d0d3e39c8382845f45640fc915b019e45048ae915309f208bc134c45d040209a20fcc1f9069e1b6c3298de0869f0ea417880ed069e442a1ccc45d0ed50d9e8ae910b0b4208920fcc3a904860fc41ab81f90f0e2c3a178c58917bd09e622e92ba84af13e42bf41f984ae09e40fc915322ba199c319427984f2095e178915b0b220a8436a863f06ce095a178c1f9019e002c178915b04f23ed2178c0cf0daa005415087d300220b341f486f30152188c1d392b1082a0c7a13cc1f922b2454c27c8571045f135482a41f983f208bc3c3915c845f455c3a3827922b245548ad86af0f1e106463c868b08ba004482a41f98b1207e407680151ad212e454a822f14f60bc4098841b0bba0d221abd15122820e641ab42e38ca60b8a1dcc8cb10950ece0198460873300741bbd15d0cae455a1abc37706ae45ac33e876686af0ddc1ab9150872b188c1944357872a0e641ab91548743105c95484fb1432174425a4399882e19942ad86be81370a5404d4395872a450c8b0839922c6105c8af83c30cca292a1ccc41708be0e6482b810f14ca162480885a122190e6644e86650732443401b8486873316246678ab1089e29ec24e83b083131994408806303121cf21cac39522163ebc003848d20a90e5633284cd22a50dde8a0915522b20c048a74357a29a42bc1e1832f89a20cca180c4d5065d07e62c48d690972150c2708a7b060103b622080ed03f2223a1a7d00f0b422f6a197d05510ce455a180c15908350b9e36d851d09b21312035c4fd00d50b5e01a9000856b197c7eb42a78aca1d22137c0351ecd084e6ee804683df00e401a8ffe83db15944a741c389a21c6a060c0c124aa16920b4c4d105d607ba0adc4d1251905564328e8e829f19648c34029802600a20a2c033022e30fc2314119877a01aa066cda908c102ee01a901a813709bc1294073851e153a035c45f0fb60a3c93e83b30d2101a6204915080a7070c0c6403d829e044a014c03d000200a201ec017072a00f41b6906d007a417c01e806b0136014c823839505ae41c4034905880d701ac01e809b20a501ae0358072815f00cc0234073807a417a035c03d00d60e541b6906c80d700f4029806b05d6196c039904f07c64112039c2eb01ce0b9c034905c80d700f415a907080a700f40c980ba807b0e541b6802900a60a9c28d8017003227c401e806b222a44fc89790dd2276195c17d406b807a014c1ca80cd0032005c153806b00e644c4888835d21b101ce01e839500a6005c0398019019a0a9c354844106da0bd410983f480d700f41ca8053002e033428d8073003211044f882a72266446480586a9099100f61ca80530a3627c400c801706da00f48f691a3006e0bac8c4854921ed00f602983950a3627c4153802d06da006410880cd002e0acc03580af22f600f487440af85d604642fd8287015d04668c590e505d604d4145878f16d20d5c66d406b872a014c00b851b003227c415391a7231a43ec1ca836d050e0ee2029c11900a6005c03541198032014c15a8017072a0db487290f7095a43ea057d0e521f243dc87d828904020bac63a406b8136435a029c0b701360cbc05b809b015e14643698145072a0db415a8019042200b409a8155023213042b9857d098e0ddc2a892d502d21cf4253806b00a6301402e895280d72d645bb806b14790556108802d0eea183c5ac4145968a05541a7872c815f02dc04d80af22560ad400c80af234a00dc1ca836d06fe21148c5849b117e4892057c39506da0ad400c80b7013602bc887912d06ba44a2057c019016e026c15a839506da00dc1bf8845015e45ec19a8e1e815f0a2c0a283b92319026e1ca858901361b34262409b872a290c0ad85890052142c28981ed069216ec18086190986026c05742f58062401a16bc51913e10b0e0189012856b0e543338913005108ce0188046819b146c03989f1087e01241bb855107320c12014c2c700521bda05dc01920b100a61ca80cd017600a42c4811922b500a60148395019a0ad405d915b023200742b9915b2216453428c83770a06119205dc3a900520e541b68233019a0ad416186b5003a1c2425e87670cb602ea161c0cd072a0ad400e915c84671b6c28b817314de162491e815c81770a3c05b81930db608043c792970466210427692cf097220c42a9875b05ba095416b8211155202ec5b142b580520e540668019228a0bd48a4836d228e16bc44882b5221216240ad85fd1ad10ad60668029072a0bd400c914906da123c8a340cd80520e5406682b511a60f5c00b83a1058610de0068f9a85870db4161912b23d61e0c8f342c3851e0db41dc835d05850ee6896879923d90e860148395019a0ad41dc83a0856b0f5c00b836d0db616240ad8a430032) (ReplayFast.packedGroup 6 0xfec44e84c7002a3dbc1588487077a065a13ccb51092a119420b889d04f23f4a24ac003002a125427c8fa30afe43d224ac0cf0cce12342538486891b199c59d8a8288db12543978a2c856b0ad47e542a7a38a470c8dc82a721d9084e09b8212887f006428491b8861b123488f41079126227c083415d8a4e4542001c00b000504c63328589199e2ac4236830d087e0d240ae83650261149e32c91568a33195c243400380063eba23ac65901d1119e27d8ba688b347348e78279238d0ffe8d88657236d0fd601b911a8773234c892431388aa242a042c085238d0bf622c91aa8557431c43090c081270014049425b8212466a0ccc25b2335057e3fb90528007002c001412989f604a206bd1a70cae4682049c89f0771000e7e28f7101262d4406b800302bd03a622a83f481b71aec06d405181d20c4c01240038556115401c86cd145e11d424088630ffa498c923805103321ef42a98699098e000c85c86112185066623388130331000e130800280a300e400282ab07e201447e342ab88aa00e417e415f81ae024c5a882ab02bd0ade39c86cd0dfa1fec42e42ab8d9a0aac22e82b685570b1c366819305560ade7e5827f1fa50aae366865b0ae210f421084ed100249dc94084c50b123e441308cf117ba2de40c0922b06620b8411182bb1fc2376c010888082bf057c7eb427f94860be20afc1f71f95035e5a8827f07e228bc06b815f007212049238a3b008e194c32f82b723de02a423340d79f9a00e40238039146a12049238a3b07fe17cc15b84ed01ae395c8da82ab21d5035e32991eb0152035a13fc27f1f962d441a085190a4e3f3229fc01521f1149e33286331faa02a44308fc7066e3f3a28dd1d910c2474a28ccfcd095b0d0423ecfd308ba286400a8f9a88e70d04023440b802a43c21efd02b0cae40921bed1ef0cae479a1a0cfd70cae3f4213fcb51012609fc7e58b510126234c5bd8d39089e108c023803106fa15e47b3427f9f96234c5bd8d39089e108c13f80310682188c1becfc71d3e3f3a1a0cd3916f6113c46986cb05f212b421191dd204a3a7c2208b0684ff2dec22786530b1a32344698005178e13b413f86230a320d041ef846d06f90f7e00286530a36477a1a0c6530cfa19545838b67119d09fe0028b7b0ca6163464688d30d960ea43f182f90a3211f42bc85e505a9069e30f834081bf06a40d340c38302078c7b340bf806217b2049c0931f89028e051873106e9024e7b88b5101860d4c05f84a9116a00dc06f8051012611cc7eb4093806e12a40498051916a3f2c0288fd3027a0f7c7e8405180a2109c7e840df895222d406f809308e60b1c8db40df895222d401b80df08aa09fc2058e571f8d102e8d98751081509fe01b875e81bf46ac06f8e572399057e6ee8bda8127474404990bc81f7005487b40c39f4e2d4406180be81bf00dc0af831e8187030c7e384a901be3f4c33280eb16ce3f3a06fc0c31f8e12a444f8ba51f9e234c7c580931fad030e01b82d31f163d9c4048fd0817f3e9c0618fcd002a3e6c05f8fc681873e9c5a88015006e1184410880b0952232c1c68f9b1f9a04d427d8a7704fe030c18f80df17563f4c07d8e570f95147e87988d321f5037e01b8461101604d474987d109f6155c06f80c28a3314647f78a831ff114665b3851915063f9a28dcb671fc914665b38fe288e7115423941058cca0412286c50d1265145e7198046805700ac02f45138d8246e2287c01521d90c5e36683170d310b4e31184e5256108fe220858914860b4c498823f0f85142e32b8e5e8a13050c8e043ed87da1d9a27bc03120410bf617e853489e338e47e944ef800e3f5a23fca5b21810ff60d483bd0d5a0ff2232c47f08c9138638c892508250b5e16b90bc89b300d480c44bf806a287a25ecacd23ad0136026902489633f44256c6551fa5129e894849f8caa449a24ec00b1f99126e8e1848923810f461e8919a89231a34209448789f610f450c92a30f3511be2808717056111966c991e4870b370c20b40878226021c08640cd89fa03341c28aba87db19f41f64445891a442a1f6c22107d9105600e9140881300a48a744078c4636345b787fb0f150f261da83c887db01cc8a743798a0215fa1a0c6d306f213740b783410b020fb4134c4450ae905be28a826902dd0fd601c85f306261ef2031c58900c50fa622988711166101a112cba90449023e2b2808f1bf20a321eec03117510e6601b831e80e701cc8ac41f987860f12039c073073207e48a681f722a2135482a8039149e455a1ccc1f9229a2c3c26a8398878b104c92383af24f60cca1ccd05508ba00848aa881b228208042098cd50789091e6fb824707310ece36684df0a1d0dae1cb83b10846113c20d41d18b12130c26285430a5217740e8431786d6131211cc4c70aa61a62039d15922a60c747d781f90766438427d831721c213ec12183a922a2002c8a08357003a18a4587915d10d601cc11c915a80e713ec03942398e7208e416643b3863a3ebc0fc914d2296438427d831722a203640059140862f0c5c8a643a384e22eda18fc45d178d0b5669c858d063d09a61ee868483f345640fc826922a6454416a8fae870714741a043018da61ef41898bc685ab0b5401c800720a90b5632e84530826009452988f5248e154c1de84231c720e8c2768617098909a60fc91510c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2487040bf804a450204ac4a9020d01e632f80e880eb199426640259036000e20e800300ea02fc1508af3004a13b441886f31221009603c800300ea009405f80950be61c0a05fc00300ea009400a80790db602fc1f0827f01be04e407490ee81bf000c01280bf00ea1b6c13f807901be03ec2768501106212e48e784c70aa600e422a840f1156498c29a91b51292479a07dc0df0006009405f80750db609fc03c87110e05037e0018025017e01d436d827f07c2150205fc0df002a02fc86b803707be011a06fc0bf00f2037c1a9854115bd037e0128079000601d436d82f901be13b42808831097244ac2a9859305ba1bec1ad40df800601d405f86a3006e037a05fc00300ea005403c81f706a602fc87780150db611d487a40bf806e07dc05f84ed0a0212e48e7855308aa1ef432c91e6817f17cc0fb8702804b005405f90f7017e01e403a800301f60f840938dc1025213b425c855321de00e401241278b1212e400a90f709da36e444e838481f701d403c80bf024e0d4c07d80151b822b7a094c6511b7103ee07d8037002a1d7c8774127817e005487b80bf000601d400a878721ae123c87d40ed8db603a206fc6db0a5a09ec6a583610c7e096417f85db068e037a05fc079000601d405f800b01da049c276812906a60f840b389fd0aa632247e54129824e13b45798259001600dc2ed831f035227640fd87cd1fd9049e1508361097207c46ab40ed800601d405f80ed03ee16240b340ed95e60a840fb82cd05b20d84005893905fe0da41a389d90e72076205fc0bf019b002c7ea40bf80f201d428080bf07e2115447f889b10160334280883f0e21033601482170a0202dc00183e1053611ac1a98853026a2e0c5cc8b9304f61c346a58361172e35fc37988fd1ad102fe03c850100ea02fc06682f70a02000c1f08353006e129a066c0790a0201d400181f7019a03b48f440cd816e00a406684cd0b12194c09440cd8a02033432b857f08be033e2819128819b1404896839923d902fe05f870300f202dc0018075005207dc06685892362033c6b440cd8a020334076c57123c9033691182e50a0644f205fc079017e0de48e640bf80f2140405b807500061e1c09380bf006e00c4066802901da15fc8044127805216246b488c9083629ec07ec57f236502fe03c8501000601d401480bf01da2d0c5a580cd8afe44da05fc501017e08942bf913e817f140405f850b15bd02fe05f8ac90a590256150836112722bcc36d827f05f20fcc2654079812a01d400183f100f200a4719802907e2144a04ac00300ea025436d8029019a09fc8dc40cd800601d403c8029223e00dc01491c51c86011a03cc3e103ee0d4c01b807900520c2204ac09500ea00a4284409580ea03f403a802902f6025409380750052000c06685892386059e6b48af305421bcc16640cd8052470c88f8af312720a8401b825906c2176c17f81a9068e276204ac127019a000c03a8029237200a47168709016e02542c481299ad223242638a630835049e03c807481fb00a428740cd819a01d2067c8c914f6106a066c029012f0b1c8d44095805238b41864079805207dc8dc407580f2419c0cb80cf00f2084c1538079000611f415380cd00f2033c0948003238e01d41a9853b23b101d612f84550072140c09a87cd08c61ef445a891725be15642b08097023601d42148425043e059c07e8bc709e602540938f4311c61ed43458f4a854f065c0668501054d065e03c840a819b0ee403cc41d019a065c03c820485ef47442b891cc819b0bdc06680cf000610fc22c80390032145a22ccce714010bde06780192371033606684f9054f17cc0cbc0cf0e05033606780cd054e065a066c0151516000c067801908b24cfc17b827b237200e40664459802a1c24094801908b10a9e05b870900320a9a21fc0cf087d11f667391d8819f033c24e42e5913e0b921dcc0192375033e0678205802a002c7cd40cf8772033c10286650252000c23e8bc30a32233c36782f888fb19945e1810323c50ee6102836d166d033e10286650252000c00a847d019e411c5e188d320d1033e6738665002a033c3a383b921ae43e459d889f16a6147a1dcc0cf091a2f0c1dc448d9676123444f8cef11a6478223ec36d20c60db40678ce7002a11668e1911f21da00dc27e8ac10f810816102841d80163dc2102c20516a2002c256420596a2000c0058f71001600547cd800b019e13ec351803708b1065e00c850e825304a40a1c00b1f8d04a60058fcd00162d440a18129032e3dc40018ce70a821b047e541979ee22d440a18129179612547ea41399c1a43ba094c1391ee2000c67380150252005423e8f9a825304a41ef41399ee2065c09c81050cca187c24382050c660ac2102c0930a7d04e60cb800308be105c44e8b3b1f4e04e4102844f25763f52102c66518921074102843b0f59065e0018197025200541efd0fb0cae43d2094c66509f604a401887f507bd065e33280cf002a3e9c01b81291f35050e5a88143032e3dc223ec4fb082e18ac243889d098e18545208a9a832f065c23e4459863e3f4a0cbc6530151050e5a8819708b241bc8f58143239d129e2f9831f2399116622c821520da1d948324459842a13e43888417113a116224ac4f90e223f2a0cbc1971fa90ac6018902884f3479c32a91ea832f09e45a88859082e) (q (ReplayFast.packedGroup 6 0xc1c29090f886930d241cc81b3113a4aa453983550dba12f21ccc009061a1b7455c4349957e1b7409540df804e0b2400484c90ca60d240fb8063000e04ac1ef869d01be0df21a4c009073234e45bd858d092e11342fa85bb000e0d221ccc3ff091a0d52164c4c9004e0b242a082150a4207d418391cf0af6479a164c4c9095a04542a0821506120bf42958603113e224c16488130731132e1c491d28183407483190ed00620302264c0270012105c2a290030722001c82340c1850e0302256c007004d0c3600483de84df0f0c17141f5800e04520dac1cb08ae1ce452f895903e9009e7e28027036a189c7e341b5804e06d47e382c71ece12b41378fcb16c2004c7ea830d1ee109be7b384ad04de1322256cfcd1f920c447ea86d10a423f4c2568fcb0cce37847e78fd10962219c243817f1ee111ce7c2800f1ed906d60138fc71ece06d4239826f00663f2c1788fa6836b3d9c0138fc7036a132c01880131ee1132e0138fc71ece06d4264c2c1046506d67e68f8b1f9206d40188f71001e04a47cd41b59f9a3f440da85c4895b00d424044a9a03a408418890288903114c240862c83ff07fc8774495817646aa240c4230c8911d61e982b8862f194c112c0a906f9055e112800f21e904a614384fb02ae04a40d942d58cca01ba013c625004d04e6171919c804f3f1409c80271f9200a47e68f8b1ece0b54333836d16c23f4c7ea8b6b051213247b842d580523f347c58fcb054323847e84233802e3e6a09cc0271f9200a47e68fd71f163d9c26881391fa107b628e814c837743240f690bc82f7194c5eb4111a1760db486240b1a17e036485040279ece02c40888fc5004e3f2c5de817a804f009c09e84b0831722740d9411182220ad40c58c871ed1062e15a817b98823f2a0a6c6cd02f61312088cf6701623f14013865317ae3f540888589062d04467d38b9d0f9611d2013c047006200cc7b88fa70b12003c7cd82870b1608f404682dd04b206a40888699004e062a058cfcd03763f147c584d1029a194c0408fcb25e202c47ea414d9f1613440a680811f9505367b380d91f3605341508fa6829b3d9c16a8233029a3dc20ddcfcd037642dc8d3901909a204e48d041bb8902134425482b5092a06ea254cf67090213440858fd08903400486484810cbe42f406c849d0375120624090c2894f4494430912a893b003c85044958ca61a6c2388ac683773e2c7e684d10ca61a7c0dd852a891f0f0c7e7448d81b243d485090fb2006134409c448182161adc7e6447d81d2418223dc589021d11d6431922e81f31b4c07c446b822a011a049d1b521d646dc04991b288b3477432b91e288930f648e74347868e4662222c33b20c110fe8cd854521dd10ee8d584532365014601d805088530b241b68b38884b2c541b68198873347241cc901e883b0de48d44415810a0db425e440f8a8a43aa205d047006e435a202c01302290fce6f69046823f047c82343efa03600c483043ed837a06321f0c3bd08d1022e1e1879f011609ec224872709da1cbc4128dc48117066c680883d09da239404543c99672393416443b98d4a052c5d1439da36a46b46c091ae87331c3c2de843323950e1680e839120c50b2616491c886f346bc83091b110ce46ca0b2c16523710d1e83191c3203a0c36144830c863f05545414165a0c647048df816523510c1e2409237060d0c3601880c0861346fc32c91b8860b0f648e141718cce05c217fc19911be2c5217bc2f50cb2021418891e685eb471c18891ce85cb419c188906e85b30ebc1d684ed089e17a2162c4bd04f20c4458a42a78a8a43b2150c0330e6d0a6e0c3906884b7096c82f427f8daa4762097c253025e095212fc3f920d108968df91e923aa472c1fc906a822b101408a9064843f07ec105820700b2297c0d480f0842743a48cc81d9882610f4951924714e506de8f791c50622476a0dac6571fad06ce42288631cf5069e3328de0826308fc09841978052069a0bdc6c90369057e0bd815e820b2994082409b8d92026a0bdc03705e9059e01d847a800705dc00141358022009205ec2c501790486364812080d3415401280692281024e27e875280d301a40d985270d8101a60498069026a011a09cc657021502fe22080bf0c2a167495883b5098e3d443e140bf8882225c1e4841e81270fb405f9153004a450404985270d11011602285530b2a0b743888721081901163cf8663007211541f883a9081e322445684ed246e0fbc22488690089024e0d9809322a201cc33283770c66456a049c09300e60ea4012813906ae18740b34139827201cc726866506ee453419b886a812705ec8a880730cca188c8ad84f90b5606dc049417b8c4601cc0b3ce4d22a104e609a80690b8904d601c915081a7113c2a9841701a60a32094d2a914e503b636a8de0817f102403980ed0cca049c05f40e58cca1b4c30d8129060a181c21d80e4825313741ce80e4824f1b343ef40ed817e057453f9150817f00a48a78025017e1054076914c817f0ddc8a680ed017e1b4c03986650c36290c22240fb88aa00e418040ed81da454206fc2890a0201b205fc0df01f602fa08cc5010232079a07dd14b22ba456c14486cd229a01cc07691510cca455c26b910b1486186a076c455007217bc8ab40df86ee02fc03980ed22b645445ed8665099a20347d7910b0e96) (ReplayFast.packedGroup 6 0x52c3558a8f0276113c5df81a9014103de2a084128117189403f86c90e12011407b91ab239203fc09e808b238e06a42688aad04ea0fb43c290ef05521c7207fc3c3008a472c76c80012336205c31285410a8a32940108c9f06661724241843109a20bc207bc625008a000472b8541087e02960048fca80a7071c31281bd01ee09dc6ca404580a618940808215014a01142a2816d02c901160298215020201140038496808b01fc109804500a6020405280ff042a040431283d91fa903fe3658739070a1e8c0a0872709da09ec03b81a90336211491b889d09e246a41ea91be80ef189403b818c814b189403f821300a60114040810104d207bc0528fc90c4a05ac0c8803905ca003c094831123ae43c40c580fe8253476409490f883231894240830723d505ae36584e505a205ac26140a586d21b0c3658739057219c43d180a5077a13b439381a904f634047e441418f4621a2040c1c90c4a06f41f68191038a2b82029c2130c06011602283091f92105c00382a6808b0404109825b058201140298215070e085421d91ad143243ac0078378808b0114029c4cb235d01160298141008a0f0c14f83d120cd011617e804520c1014e17d805314b60e1c8ea84d10101014e0e3862505fa104c10f839d0296014a17dcfc707123f32160c25b02020b0410a82fb000e0c5c8d791dd23be0c4c8344317862e0f0c14f906d14ae41aa18bd1b120c246cc21d83810bcd0bee7e783871f8d0b0610986250279050631282c105120e7c4cc814105f90b068da91e711f241ba12dc10104b60b1c1608373000e096e08082c70582096c312834884b7003c17d40538d4a0ee4029931a8203118c03f821304b604040009197065a4684213831711c2467218bc625000204f400391a320be19dc31641018d9604043128269065a07be22b81cb1682391c1f2925f03dd096e000919904b60004196919f232e0f0c14f82a1800e417a12dc07f0c4a000417f831704b5084e10982a11c66105c153ca2f20c5084e10982a11c66003c31282a687a3238483542a187a20a841098541092f1a2431285450d710f4600382a0856b46b41c391d28543084c15a84971f9a0f441508fc684bf478c12f91d2892f3f5c7b883f91f990f46094817e856b084c1e886cd056a03a47b843d1801e189415a83468427084c2314313884e00e4316421384260cb4000800720be468433b84b2842700048cb800107a20b1c312832d0426467203fc46100fd08e63e78239025901fe2318001009a01fa019c43300650bc62698b80833314ac696860d121a288203fc0012336000402683130002066417891f100fe40c2178c00103320bc401a8e07232d0c4e00091a1000206641c780350a5622d41898027233a1b34003861120e5118e000919888c30004026438f800240620f7c6f30c9d04a6312812881830e4410080c0838f071c13a419980020134000919900020b1c0cc81ef23350b8e26883c305c6042a019c033071e4aaa0f7c047006a07bc817800f1a064012217cab902e5084e0048212879300048cb43a7802e2ae2042c269108e028a040c08501020bf2164c0071fa1046e20c8427115e3e2c08d82c88733150409e821486e7189c2a281090d710d260848f70868f15147cd42fb85f63e6a196c0011f890c5e00081488583189c2a0821505820c22179c00920a10bc6470902c8597431486190c12176219c164c00720790b1624390f285230db47e4426f89a20fec7ea424b872240f210ec00921f505ee7c58009214105ce096812b8d2e0a32068c0290c9a03440954169849640f20afc65f0e6d056e0039062822f045c41884b9098e154c05a83730b6904ae324864d0d760faa025c17305e6012a07cc6bb1aed03de02c81bd00a5030622e8914812b072c5e98456809b1894026800d004d013e24e903c809b025416380f705e2025406080f9009a013c0199123062204aa026c4a90a420132027c0c105920bc4013809501be03dc07c83070256118c3f6852b11962d8416290c71df2479c8ec8653009e131c27384e9255e0b2c669404f822e0e9c1d28d0708460ef4363832d2556013c3358b2e8257127c14840f986aa0c4418b40f785e2025416485910255037e0e5845716820f9472380f70de6167a057d01d015e447a04ac2c90182009c178816902b6037c0af86d70b0e08741bf884510c6493c07c817b001e0e0c83791b5225602548f0417ba1d608d487940f98ca603e409e827881bf057c32980c5043a14ac1bf889f11262114431924f01be05ec8da91ef23c244ac86390291df20bac1e18f3b1b8a2b0c497842f0dd1037e5a080f904b2037a0adc02702be0dfc4228863249e0d1c0ad91b50a422c1a0adc65302be1184400815b069247648f0826f218d0d2629083c91d1a09bc25e415b96824bc412c91d9236a44ac863815b20510d1e0af837f108a218c92786530fc60df20b4c2f10ca60304013901d223e00cc10e90ed02d246ec007817b068d05a688f901d217646a40b48007238a4bc41a342f18182009c1a482f0870b072c03b84568693057c39b42f798da406a0afc00702bd0bc60138007070a105a160c52105ed0a468948521225506d60e58457036a01da06fd12b052247ba060c02709920b2400480df05e20d240608399058206cc44e92a914e6123627b9066873300241f9830d1572))) (q (ReplayFast.packedGroup 6 0xf60008045005a008c0198625216e46648ce803d232e13441fd807d234900f60008045004e417c019862508824ac43cb88df04d213a426383bd23460cd40f280850656117418585e302424692016c023007a022c0118193008a00cc016803d088601ba016c2d5005900f602282d50002466482f91a3066a117401e91a508f207dc8d3403d808a00cc16a8193005b0e1402940238046022c0168023007a003c0374095808a18948d691a9236a0a2418f84f902aa199c332892d236e03bc8d9403d808a189401986c91c9a218439c80770cce0af40c180f304f61fcc01e8728804700040228027005a00cc0c990b72332467404a8023234a1d148cb4095808a0004312803300fb39341c28fc4805b009c0198045001e001c016832d0c4a0f64037c6250a8a43e2016c00705aa0b4c04083690c4a01dc0fb82bd01ee060c016405d962a180c06b405390c2199c0f6801a807b003c2578523145500b643086670e7239341b2802d1512026451583eb0bfe1e2c04a402d8b1200f2011c0810c4a15e422092b10f2e008c13484e903ca05641f181530f8600b402e8957001e0acc03e8358809b2a8c350402b888200ac3cb40338c4a0004029803323c2467c144804d237a10a41cf404d808a00cc000919f00a647841448625073e194c59c831f05aa474a019c04500020134019806f00520db4212841501b20e9a037c0330ca6244c037804d0066028c02980450c4a11941be835501b23a5c186829080df00cc329806e8147011400090b701ae46641e18235027100ce02280530c4a00cc051836d0026104c2a28017246e047a051c033009a014c31280c1082e22441ec80a28183117c4328413246e00cc25580c10c4a493a060c04d00a618940198545102e479c8e18ef901bd028e86391c315aa4762019c033001a0cb2019c001008a013402991a50146417c8d091990786075c8d186650065028e000801323320f0c00781e721d101360298045004e189402680a30ca603040b891b5160e0db48d4831f05aa46b2060c46511be0ffa051c04d008a014c013862501460db4060807f236a46cc23b90608183004c051c045004e013431280c10f2e237c05183bd07b2014c8f391c323d6075c83740c180a618941ec91b481470134045804d00a6028c86391b52386003c09440a3808a009c31282d3001e103a026c045004e1894000919723421e5c46f804d00fe0ef48d1905f08d2466203fc00d0145013601380450c4a4ac4274802302b21f0c2a9800105a6001c26382ff051a0132029c07f001a01fc02286251c9a0b2c02286251c9a01fc0298b390002467c312854510a1014e02286251c9a01fc0138193018203fc029866702e207dc080841d01b21344004842e8203419c8dd91ad23aa475c0cf8b8a80a703fc06080450c4a393403f8465023604ec029841d0a8a0404209924707862e9419984d120cd014e060807f004e014c3128045256213a43cb81610f520ef472684650a8a040420992470d9218941d786f5073d04ee23286250a8a002487b411b808a1894726802708ca03fc060807f0d920b4c2a2841d03f2040600490ec81ff001c03f40df878632940108c9f06661724297848308622e02060c07f008a18947268027000246848cc91a3000e417c0eb83bd07861e5c8cb407f80fe0cb416d8232814711049588797009213a41da81e50616028a03fcfcf008a1894726807f1ee23f4c7e488671fa101fe7e7804500fe199c3128e4d018212c419b8fc88183011401381711f8d01fe0078625008a39342328347065901360008fda8067466419b919e804f0004026807f08c200040198425004e0e3c20b839105410256364873b09be1bf2019c0012332030404a8001004e037c1e48625036a00cc58a919d0e8a469204ac0450c4a000417c802708ae072c5a0809504761b82060c0012332000407f8027233e40648d091a301820a8207fc0012332011407f8001006646748cf901923420b8c8cb40ff808a189472685910002011401980d7233246748cf9019234246941718395232d00ce07f8001008a009c22b81db0c4a06d436681010792046c0009019234200cc88d411b80120742080c00101be009a07fc04501fe000416383c9233208d48cf40ff8002035c16383c9082e22448cc919f20322e7c8d04045808a42f402290c3027a04ec0808045023642e400986590c4a106420b854511d2224410c80ff03d6431a08dc0452176196409d8045023642e209ec045027a00347c5413d808a430c022813b217211fc85d413b808a430c09d800d008a3e2a09dc1010276011485d8659008a18942a2849d06e504ee08080452176011432c86250a8a1a242394101808a01fe00090b6808b011403f81011aa60854045c2890115040602282890a82022e312839e808b022c8e780450002022c3128b330ca6005c21f40ff80722052050d263120e0862045c07f008a003400b808b0c4a0d1a045c6590cbe09146a98ffa80ff00040ce8045808a46e403f80a10116011431291c7239e0bd429984d12355022e050804500fe18941cc844880ff011403f808b070a3f2a07bc6c904d60f5a050c0450002466a045c045237201fc02291c9239a472c433814720c901fe02291b90c4a01fc364808b0392020439c83690f4e1c9c392827b068a0aa41a684ed045603dc331813d0606) (q (ReplayFast.packedGroup 6 0x22c0118099003a016c0ae40998132027432980ea8133022c011837708b202640518653013a022c2328bd70da600a404d81af0ca60f0c08388d710761f6c480817d271618dc6a082268147027401480990116008c1bb809b08b20df41e181af04120f7c004834081431b6c022409d86aa150404c808b0682194c232836d01360c3406c8bc301ae040c22c409b9c86015a04cc5410132022c1a083ff0ca611941b68355013600241ef809d1c86353c3ed927d044902761b68653238a353c3ed927d015247ba04dc02306ee11940d481af08b2187c17c8e4707ca1b7c415409987fe194c093408f8012001c098408b8116002c1a086530116023c4898024811f0044045c08b1f6e023c1b6917f013245f404d9183230e195c8c6809d221e34e4211800921ca13ec493409d8136460c1b6917f000e02648be865315fa00248728b7f1a9d026e8c3865703ee463204cce57231a195c8c3408f829e4602045d1890caa461a027c2c70116013c02386611b05013e049808b009e3f5c681821c809f022c21e92a307f24d6427d804f0c46022c049843d24ee01f43178285008e17340d581ad035e1c6c26792a326b213d427d852f0102106447483a9102e0fc4047845308a20fdc44392d102ae1edc33a4095882648dc206823d01ea48b2049c05b00f9022e011842b00b6149a040c2e104ba092202fc28f2385015e011914f00b64712026c0392301008601083f7193d009e013807d009a015c02f91b90ed2117c56e8d0e80bf1b5404080930ed21994015808b00be3f3c00482c481271b548d5808523921ce46f5841725521b545aa862b0bbe43ba040c0810cca110444b80d3083d020631181d905bd015e02b901d082e0e443a740578daa015c04086650056022c0428bc902e5022e04291ae8103015c02d901f2356105c459808109a206ea040c10b2395015e36a8057034e0e8422f883b007a21447e740578e6e051c08a404d804e01f4040804d237206248dd404d8e12015c02687690cca06248d6851b00bf06bc38f8b66809b015c02d86d5238e46ac02291c90c3a0adc27184df1f96013415640578daa0e3402b876901ca017c5674081804e02048dc91bb150a02ba040c02700fa1b5438480810116024c3b48665005602640228095119e408c0a282aa8133146c81091d508660c3a04ac6650daa1c245428045094d024e02d86d5238e407c02291c92396187415b84c70215022e8d591ad150a0bdc023408180ae188c3b4405f88be20ec01e4057858e471a013c07d0102009c02f805680c3070c85d405f80be34f401c8061237e0284601406180b6018404381c30736430a043c00720e10186030839b1fa1018602d8fd680bf016c8db91a907f2111202bc027010201f402b805f00b601848dd91d5235a109c0cc80071b05018630e82b7055a138c26f804d8a2a013202fcfcd0046016c0c987390c3a026c07582b701a230346a384df039e0fac11b809d00bd015e03e80270102016c02380350176408481284270c3a077415b4027810201f40138057000e016c1c586c120e1015e02b805b1fae016c38d84c7080d015e1f88057108e0f94414826680af016c7eb8fd1078e3d9a013c027010201f40308007108e391c22380470c3e09a46c18a7102de015a030c06107e200ec1a981971f99018602d8fd702be3f22013c08100fa1b541f88027108e391c2d9844b01f207d40d48060804f016c0138fcc810301f404080870daa001c0238039010a41a2043c6d51f9e021660192810079020603e8081010a021c15a91ba810f1b540038087237a418c0d7803900c1021e36a808701f641a2043c04508f9021603e80810daa0b1c8e981af000e360c030408181023f3405686d5010a2b648d440859f9e01147e34081858e3f3203fc00700d101f6011807789aa01a2037c4411e1501862fb93890bb50176286814c805b06240164053912222742c484b91ad213b4263836a809b01ec1f380da808b06bc083883b15a100f60d78adb067d00ce2208124805b1b34332810f08e22d7c01588110afa1eb2015c61d05f1009e31184e5056d008e022803300460db446984650c4a00b41ec8023004e0114016803d002e00cc015802923b2036487c403d808a009c01980230c4a00f403f80290056234c1b68193235a1dd400b8092807b004c011402d800201140138033004600ac0148625216e46748d2801300fe465c2688d2303a500ae006836d005202041b4862500ee2d8423a8aaf057a060c009806106862dbc2db84ea804700cc02286250002008c329805d005600b401e831f157e390c30191c4807b12f43018354805b194c430837d0c0609e2015c04500460b540fb84648047189401e8023060a00f431283d9005a00f4011802b218e4764037800904dd008e015838d007a0114013802d00461894019808106d21b247268861070a01dc33382bd03060184079834304f601345b7402b807a0114013802d004600cc04083650392189401580950af21104958879711be09a42748539036e0dd46508d45077a079418585e3089e061402991c3237e4704157906280a701142c28027006602040a883690392189416c889b113e227493b87db0366493c87c808701a900ae01e8045004e008c31280330d923934430873900ee199c0d482bd030600ac07991a920c246cc13d895105d1) (ReplayFast.packedGroup 6 0x740478287004601a401b8239013d01160118239221500ce03c8033008a12ac8a08087012307d48c34087a02619948c3808701d64612043c161047500ce7db800700f204c40228069010e12ac8be90b3006607bc8c3408780d207dc25590b3024a21e48879187014a07d2022cfb7000e416403c81f7011e04c411d8045230a2d0412c82d5231a46242b881c709da05348c54045808a186405d407980f200a48bf80290046453c047828700fb088c85d407980f2023c7db80072302416403e86d30e56462a03ec00720b203a48c04079811e008c03e8093028e021c03e8287044601e2043cfd7036a021a03cc6cd00f205a2047cf9b005243b404880d121de43dc08c866521c2023c87580fb04d2001c205408f811e001c2058046812300a48768119026a439404990fb029e31e405c90470122091c2d3857103ae43e413d84ed0f1a1b4c39641198046002c87240d181f20a82052c66504d1025630e83b30d9a0b1c014851d0e7224cc39482cf039e0dc4304885d0dfd020e010801502b2008c007905900720b1c8be86a7230d012e01491a88077008401d8029010500ee01080a50d9a00ec0078020807703a40124021852a09e40688029012a09d401d9141229e4384013915b004221ac08c9154807709e414a8095007609d4068802900960a9407d404b851a1b340508029004e077c0cc80f9037a06a401283bd030e1874326864b0e821d0c35e86bb025e01ec025827084eb0b1c014914d22fa46a48758027236a0a3c0db91af0c3a046204ac29504f20b1c13a809522fa465c875822b21710256068829504f209d4014829f012a45fc87690bb04c2163c152c0390e9d025614f867d0d9a0254146c6cd0519025604a828701d20a8605c9046812b03141118e3f011a03a404a429fa34200a48cc829791f205260a4905e852b04d413cc27900460a460148b3722fd09e601180d10d9a0b1c13c917d051b461c30889ab1b3909e600580d10d9a03a4135c0111ee108d60df862504d50346068823484d7093c15b854b177d08d616390ef005246e40a3919b026a460413580270c3a04648e74147a2a243bc09a9181050e088c85e40d180461c0c8c0403b807603441a9403b80220d4c014803b230208d48bf403b8052047c01d8819237100ee083803b028d09d603e914084df0dbc18d8321172a04ba135c243005246041ab91ab01424722134c0f5248e333c5588589089e108c1d88401025905766b5815c84cf0a24111425d8d9a02ea113c11f107600f210ec007004906d602d809923de474401c84550369015e02d91db0052015c113805b0439089e12e805b23a2089c02d822b01be05948d3805b00a644b2113c00700b6089a12ec00700b60974113d099004a41ec130822705e5097601c800d020e015a12dcb9d02dd094614a873f059909261dd836307d102f614480bc83e307c41a58dbb0989091622d86010c91016614b82a500b10906448816e847b1b241eb415980464602063c1d3230102ae05580c6813f027c0ac413d89da1b8c09e423b858e45f211cc2eb02d508de08f848d000908d601d80d28383070407242338d5e06bc58b86350a7a1cca115c2870445089e14381588043037c010837e824b098409242258046016c039422384c2056210fc2c3008d0866011914a842b0bbc1288648842713ec0aa4209805246620fcc4d923350496092824883eb42cc0f7d189230600a48bf8871113a1b94432883b1d523a941308b7902b209240c082bb04460cc40f082c722fa3edc4408007174a41620f5cb9b01de25140c041e789a202d2045c627032d00f6045803c810b022c042406b811601aa0f2c08b188107760458744812b022c04a4021811600820edc08b047105ce045817283b3022c38541d78116220a05fc08b017d074e04586888233022c08c41d1811618ca084c08b021103a604580e88393022c24841c781161c120e2c08b09c1070e0458486837b022c1e241bb81160f320dcc08b074106de045833e836b022c18041b381160cca0cec08b06a1042e045810a8337022c191419981162b620cbc08b0651064604585cc831b022c3f4418b8116300a0c2c08b1431060e045894e82e3022c2b7416f81162f6a096c08b025905b6045895482d7022c2c541678116399a0b2c08b0a49058604589e082bf022c681415d81161292071c08b01c50566045823c82af022c1464155811618aa0a9c08b09310546045843c829f022c20c414b811619e20a2c08b0ce90506045867a827f022c3aa413d81161a3a09dc08b0d1504e6045840c826300a48bf412b81160cba094c08b03b1049e0458394824b022c249411f8116117a08dc031008d041e0458736811b022c04640f1811603c2080c67720bd03fe0458c0e81f7022c69e40f981161b02013c08b004d03de045846a81eb022c20940f381160fea077d28101cb022c21040df8116105a06dc08b0256038a022c08b066d00960149063058e1b34000802500d2416402290611ee20024823808b0c3a1b3456c83c503520ef45df811920dd0116011806920c2011483440d78002009206ac08b0821034e045824081a3059c02340c18116329205dc08b03f102be011805b00d1011e04580468153015c8bf4037a25a00dc83840a3856241ba04ec1770269026e3128da103720fb204cc501027d0076011801c8117)))) (q (q (ReplayFast.packedGroup 6 0x12c02c8361047a01cc2558081004a01b404391b700ae4322043c04508ba080402c8479236a002487c814101f501b600e806d1fad020602e801d006e0b1c025805906c208f4277800700db3f440118059018a0114039801d0096352c12c836105ba1b6c01b8dd31f8e3f544388151038206f406a878f0912014c4a181a903560efc1e080bd03c204fc2cd8fa70ac60a0202ed18903ee4634025805906c21b6c0f88fb7001243943ac804501be227402c804b08ba15c427684ff0872462a02cc059008a020408e4059808a02047e28037008a02041639197043201b48cd805b234e468c02580070012417c874833508ba0d745c291a5223608f409085890b46044a025c0450102016402e804b22f501b60228081052e468202cc05d008a0204064805d006e0114040805900e6016c025827b21d20acc0a684ed00da052202ec05d058e0274022804b04f6033407f405d808a016403980d3058e027402d827b006e00a40438007011a06a402e4087810e027413d8025008a03fc06f811f0402014c06740d380b20b1c04e804500e6016c04386db009609ec01b80ff01be03d408f808d246e06a40668053037a02f40038025252e033a05ec3bd01ea243c0a889291fae3f5405e8fd2819b0cec3ba40bd8a9e1e3c1d587150eda04ea04ec087058e0114025917d1f6e001c01280df023e014c281910e810f021c04dc2c71f963f1c0228fd104923f4a043c04b010e460402282c70123461c8be88f90eb1021e01b804500b201cc02d866901d50166000805880f7008c7db4059809601140408086809704d401b80eb0096093c1bd823480970b1c08c807b058e00dc09a81bf0c4200a404d836909b6063c122804b0d86016203dc045010200868d091970042406202cc1bf0016188410a404b8d9a00a413b86f300b20244260401f826a09b400f4045805201140668001026a011601491c1015245fc7e4804504f6169c0ad4045808a00a48bf8023229e02a43a391c3017608248e08153259e46fc25092810f1e0d846a582dd04b2039409f85531ad2131c163804b030219cc0964045805245fc01180a90e8e00dc369804504120b9c128861d10c21ce40a682b7059a14542a184e3053a01ec04e8bbf181a1bc40e6826f0631027601483e71f91011601983830a3a00dc14181ec806f00dc04e8029233246f436d8045017a45fc011822700d102f6022809d005200dc06b9198808b02740038044806f00cc00780368177008c01491c301a6453a01bc09d0052470404e8029023e1f6c8de9063006e45fc0118e8526c90276163809d00e6008c05d814322f9027605d8125013a08ec16380bd0d9a089c8cb412581760b1c8d740bb817609748ef8125230a04cc8e4813920d23f3c004803321e6467c5c291250283014c06f413984ba061a099c8f90535049612e91df01760044834800b091e11a2001c00320b102ee05d8125026600dc8d041338046461a092c38d00e6049409a91dd230e02f48d04125a3ba01cc45e80a1230d02ee05d91dc80430084263810a804310cc0108241072500860a3877b07860ef42198699026605040f1886b024a0fc49a987610cd219f4041802102b23eba092c4330ef604cc0a286ad0282078c36684c10d32096c09c817104b604e42ea87630d9a00a432385470dda14a41ad81250cfa00ac0ac8fca824b02040928072828f04cc0b788b307860ef4219825b00521b3434c84c10aa617540c181390c3a05c437e83250a8e0964294816b028e16247e5811f18f605620b5c61d064a096433e8081023e20ec2e3807303aa04920acc31d0046002c0419188828f4494894802b06a504e68e48589224904ce474814e826300cc8744125804604765a6917a81771b6c05d41198022035a07dcb85013244aa072c02909364712069c02904ce42ea068c1af03620702066c037233103260048fc4817b01e406281af036e03c408f80e5050a1dd441d88e5078605b40608b4902fa18e4297821b017902960148e6c812317e449e4087804645ea040c033001e02440118073010e00cc04080091fa502060628033016e12ac049820108ba037c08f814f01fe03c40e4889d10ca31e4144828504fa06ac3dd8db9075a075c1e085cb0a0a23644538d3f12ba020419e4093823a00ca048c0370b6200ca043c079011e3dc404780871f8e041c0e9816500623f2c7d3823f1ecd021e0438073006e12ac048408f801200ca043c023006e08ea03cc00f006500de00a8033806604d403c8087006e06fc26d8299034900de01b803300160b1c7e34037806e00cc04386d30016123c0de4087811e00cc01b813500f2024c1458501010e071c12c824d031e068c0d0811f038a04e4407878d05ba03240998358813f00e48e74093819a00ca043c0330c4a04d203ec28b026a18840df818f04b248ac42f9247124a0a2c237407980f201f40198031001609aa03ec03300163d9a03cc0d3006d01160148fc8806f00a459b8033811e00cc1438037008a00a403e40458046102201bc033020e0b1c0198079003a023c1218037008a183c0b54045850e008c2c48045044642e201bc03300f2023c01b8589050e05ac0a8826905ba202c30c811302ea1312022c069021e01ca01bc03300f2023c01b801d008a001c0434045804601148ae4087803a0a1c11190c904723e9a01bc03300f2) (q (ReplayFast.packedGroup 6 0xbe031806102be00ba039d0b900c7018c036c06100d300e402391ab0676100a031c05d00c21344109803702ee04d400180c501c6017c095815702aa122c2cc85310b8200346e98fc511c61b5411383ca80c3017400f8177026a000c02d91db029e31e47e68007001a0024833803721e242fc02f919d0daa009c8eb85a7033e15c422e827b0279017e0bb81350456000a02ec01f02ee04d4001805d23b23f3400f8007001a00248338037013243c202ec177026a000c02d805d236e47bc0bb813500060544951805b219213440ee929b07b600da02ec05d00be431c2688fd5001a002401b821321f1017e0a892a300be13440ee929b006e005c21b405f82ee04d4001811f1f16001c004903d0ada428202ecfc7088a00e48d583f9001a00da02cc01f02ee04d4001805b04be4722018d025006241aa02bc177026a041c00140498c461b3c0bb813507a60c5402b8017034e01243d28743025e1bcc1d24057879e00347e58177026a000c02d871b086901560ff856b21ed014e0bb81350006016c87d834f23dd0146263802523561b3c0bb813500063f2c7238054804b0144268802500a643bc109816280a7005c0294055844e4722029c4d102ee04d4001805b004a00dc079816d239e4724013834e804b0e240124051804a42f2022c24b200100ee06f805b008a33a401d84ef20e101167d380f5248e00340038009006e414c86b84fb037236e4894403b82a24a8c06f8d9f007600340038009006e119c205403b82a24a8c2b48c551f1500e601c8511006d00e68d88fc7088a002487584fb037203f2001d187003e460c4668037008a462401c918108a6000c0c290e4800700e48c088cd006e074c0014039803e00e48be8051008a462446680372306188c3cb83bd064e11a401d4003801e000a028c01f008a46244668037007245f48c18b9b03d645ec2c8918d216603bc06f8151030220344948259176e09ec117918b0546439410984fb0155012e09486150385011600f88cd006e460c01c917d01be188c02291811c9a19942ad918a808b007c8c188cd006e074c0af803b8006003c8724039807216c48724039803e460c85984d1119a084c01bc037054a007c01d91bb006e00e409a80a90c460eda01dc01f006e00e409a91bb015201848d440398072008c8bf91b9002203e4831403987e200de7e48037007246f401d815b03264664011914f035e02a403381b723820024876802700bd00ee01180d1229d00de01b8039801645fa01bc007004601a400580370c5202a48d490bb003e46ec0a892a31da20314268812b18aa038c0aa85550aba46fc21685311b3500de00391b90a72418c08d901c8067007c330801d803a001c7e48fcb001e057c7cd401d805600cc00e8771005200dc0ee8135216500de008800700023ee2014c01f0cc100763b8801f006600a433080df09f2007444e92a924760ec41de844f0ab6398c25a86150cca13442a990c5219211b420d4033803e00a4314802b000e3f246e98fcd005b031406f84f9113a4aa491d83b11cc612d429b84850b86165c383402b800e3f52014c187002200a40038fd507e20d5c7db81af033a05fa014c007003e008c7de8fc31f7e13e4060808b1f7500960128023004242bc02d90c91f161594003802f03b240f2012c1192165008685f801f8066009400f8021008a011a012c6db003e0094025802d044e05940159124803f011c0198025003e00e401480091f8a01d47e54029804a00ec025801f005219dc09886650132018c8d24029804a00e401d804b003e00a403a802721de026404f4033811e00b40198243009600840578177006e3e2c130826703823f5402880ac804b0084012809320bd00ee010802920c600b4014805304121b6c0258227237a00ae36d801f005600ea029c029012e00cc02a80e1098e007c0148053005a34d480e81890e9a46e202ac0bb0095014e01491bf009600b400f82c70d9a46c402991a10076028401591dc80a700cc0048fd080a30d7c04a404b803e012c028866501d50146163803722fa008482c802922fe461c8c0804d0965012e01b823b052200dc12e9184805b0084034801f01060b5400f4021805a014401182c90042403c02981f700960d9a029c051004600b4010900f03ca4542010c053058e015403c802d0041015636682c700a200b400f803b021e2d7c238807517c200ac2b98423089a128c02a81fb0416081c138831907461d8c13d8701245a131c25b8845100622441cb901b2172045c88e40538052025c014802d203a0b242198053014a076c8dc40538d9a00a4016901d0592007c01581612379012e23d801e805b012c016803b003d014600380371f6d00b600f81f70059012e00380791f8901161fa905e806f002c00a803700663f1201bc0370022009201bc06501ad007e01b804b00b20d846a5801f00b21b6c025804500a6015c99f822523020174028910e80bb011402b82252311015e02b80530136016202bc0530cd2016436d80371bc2014c02b91810122011202bc02900b21b6c025863f10ba014c022802300e6015c00380250422085c100845d1936011422e804b00b2352c12c86db01d203540e4866f2395015e02c80450db64734074821c80a70164022805d058e015c7e991b3000e037c012805302ca44a202bc05d003a008c01b8045058e) (ReplayFast.packedGroup 6 0x160348003000a189c03b4005800e00dc0078023000a004c82c80c7000e00dc00780130046416410f80230f2e237c00691868027001c01b8129040900160078023000e00dc0088004801f000c03b400780060884003801900461a1a003c0190046001c1b69187231212ec95480bf043d00361f09188800f01340234005801e04a48724003800a01b40018fd10052000c0c5890724c64a0400d8f6702c210cc0f1820d17f2052c1fe8fce8007011c00380050052003401c80070052006c0019019216e134408591a08007004c2638177026a000c00b8029003640040c586cf2502089c860861d218610cc0f1815d0b8d004e0bb81350006001c00680170052038c0d980db02ae108c1de86190cca154c0108013044e106c00e88b92181008606f801b0089005e003800d005213440bb81350006006c02d80c50076038c0d980db02ae047c0aa80e70846166424586150c3219942a987db0a6207cc20d801704b209941318cab04a6095413d8089011a48b40d581790246316c15f8a790dfe0434577854d0196029c55240178052134400d81b302aa14c408f880502ae1704071848b01aa079c0218df50be1003600280290036125401281f8800f0014014801b008e001c24a811f100a0b5c1c48261203e035402081e6800f001c023802902ee04d4002800300360fbc06c800907e5001600b8005003603da002c0270c3e005c006803702ee04d40018029000a006c083811f01be00c441d804500423f1413080c2804300240104027802e003401b8029000a006c06f8045004e00243118021825200848744017800e001400d8f8b1f8a0984164811f1076030a006c005002e003400380271f15003600b80050036037c022800d004f05dc09a8003015a06447e2401786da05dc09a80030052006c30f83d3002e004c02383f300d611d40514021808e017c1f9400580520014024800502ee04d400180290036016c01b80210056009c1a7802d2056407c8138e29200500b60bb81350006016c014802b004e00141a78021006e00b40178051042643ba017c02900361d7402a402d82ee04d400180290056009c3848021006e001402d805323a247b427d84be8057090c0108029003600dc0bb81350006041c00e81148043001401086650205008601b8005004200ac11691ea805700a477980050c520e340164021806e00840148037000a006c0158e47000e015c26380f3014500ae1218037005200cc7ea8fd104ae3dc2010c177026a000c002820f00b60d3c12880ed005230341de8021064e3e6a010c005041e3f42002c0050036408c06f83910535001600286d50041001600d80df000a40a41c8802b20dd00160bb81350006006c0d781c104b200a4017803702ee04d4001805b086a053c96780050c4600340cd878f1fa500be06f824302ee04d400183a9020e008400e86190ab60452002c24302ee04d400180290036001401b8027005e00840838619003a04540e880a2805f006c81186230d9e186c332802e800b047c1b6801b080a0012017c02902ee04d40018085008e00d48e44029803e006c0148236804305dc09a82270005006e00f803f003643c40048fcc8037007c017803f02ee04d4001804b20ce008408f87db107602dc023805f026e467400d91d31e0a09fc01e401b80de14e400d404b803e198401fc02f02ee04d4001805d006e00fc30f812900b2012c0ca905f1ee2013c29c906480b305dc09a8003005e00fc30f805d006e03d4094810905be187c29c810503763f4a025c02f02ee04d4001805d006e00fc30f819702520164013804a80b31f1c837404b82ee04d4001805b069e0a8201fc05d006e05dc09a800300b60314030803f0096064402c91a700c643ec0ce84fb23de0ba401391ec80c705dc09a800300b6031402e803700c200fc025805900123f5a02cc19102ee04d4001814f01ea03c40468047038205949679247067207f4038826504c6061495d829310de21b443a887d05da059a025c03f00ca017401b802f02ee04d400181af015a0164004804b21e500fe0bb8135000600fc0d7829a807f01840c581c125022394132826302fa0a6c0bb81350006017401b80f10436023419c802f007e031467f8d3f0fb224ec427885703d2080c093823280c3017401b8177026a000c02d90c9218206bc0b483f900ce42f486281b902f501760bb81350006016c1d4801300ba018486490c1207a06bc06f8067022228bc85e406180ba00bc0098177026a000c030800d02a202b49518191008e02fc080406182ee04d4001805d001a02b40bb81350006023411881c080bb00bc0bb81350006016c21a806f001a2504263871b1f9500be036806100ba047c4028063005e1344071842300e6032413080d50cfe02d2039c177026a000c0a892a318aa134407185990256122c0aa85c10a62047c40280c51cba43a4442819104c21acc0d680dd01650176031802f00c201743848177026a000c06286d500da134401280731cba04ac07a80e302ae05540b985310172122c2cc85c10c2a1994823850721ee02140dd90f280e7018403184d100ba05dc09a800300b6005c1148009006e009c12c834f0c623f3a031c17b005f01cc0318177026a000c030805d005e01d47c58007001a430c81e8037004e13ec2bf90c480eb05dc09a8003016e007c85e80b1216d))) (q (ReplayFast.packedGroup 2 0x45ec2688aab1ada0ef45df918a801b00640068023119900360018220800f007c7e6801f0006454c0118694800b007c002800d2042037c0038037003e001400191530046460c1ee801120cd003600f80050006454c0119183235a004483391d50c4e001c01b8109238e1e5c46f83bd08d2475a003c01f13d2) (q (ReplayFast.packedGroup 1 0x3401b8005071a0ef42478d11002a06fc7e289331f3601f47ea4003800601fc011800d006e001c002800b001243940c6918503962d0412c82732166) (ReplayFast.packedGroup 0 0x78001000601ea000c0010006001c002812b1f15000600780010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38635 : (runProg 6 (evenMask 217) (s38635,get4 s38635 0) p38635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h4 h9 h21 h50 h51 h57 h67 h74 h85 h115 h118 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s38635 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3417,(R (R (R Z6905 u21 21) u74 74) u85 85),(R u1 Z13 1)⟩,⟨Z1167,Z4685,Z7755,Z1167⟩,⟨Z1886,Z5405,Z1886,Z1886⟩,⟨(R u112 Z2478 112),Z6074,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u67 Z343 67),Z3616,Z7131,(R u67 Z343 67)⟩,⟨Z1369,Z4873,Z1369,Z1369⟩,⟨Z2030,Z5537,Z2030,Z2030⟩,⟨Z2795,Z6316,Z2795,Z2795⟩⟩,⟨⟨(R Z644 u9 9),Z3799,Z7373,(R Z644 u9 9)⟩,⟨(R Z1517 u85 85),Z5119,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2209,Z5707,Z2209,Z2209⟩,⟨(R u122 Z2995 122),(R (R Z6492 u21 21) u85 85),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4159,(R (R Z7570 u21 21) u85 85),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1657 96),Z5265,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2334,Z5825,Z2334,Z2334⟩,⟨(R Z3180 u58 58),(R Z6744 u4 4),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3446,(R (R Z6975 u21 21) u85 85),(R u67 Z174 67)⟩,⟨(R u32 Z1210 32),Z4752,(R Z7833 u118 118),(R u32 Z1210 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5434,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2552 113),Z6137,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z403,Z3653,(R (R (R Z7176 u21 21) u74 74) u85 85),Z403⟩,⟨Z1401,Z4932,Z1401,Z1401⟩,⟨(R u112 Z2070 112),Z5576,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2833,(R Z6384 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z689,Z3831,(R (R Z7426 u21 21) u85 85),Z689⟩,⟨(R u96 Z1549 96),Z5158,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2236,Z5738,Z2236,Z2236⟩,⟨Z3037,Z6574,Z3037,Z3037⟩⟩,⟨⟨(R u67 Z968 67),Z4299,(R (R (R Z7638 u21 21) u85 85) u118 118),(R u67 Z968 67)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5304,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2360 48),Z5859,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3249,(R Z6773 u4 4),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z255,Z3501,(R Z7045 u74 74),Z255⟩,⟨(R u96 Z1247 96),Z4776,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1957,Z5463,Z1957,Z1957⟩,⟨Z2672,(R (R (R Z6188 u21 21) u74 74) u85 85),Z2672,Z2672⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3697,(R (R (R Z7232 u21 21) u74 74) u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5061,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R (R Z2133 u73 73) u97 97),Z5626,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R Z2887 u118 118),(R (R Z6450 u21 21) u85 85),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z741,Z3869,(R (R Z7489 u21 21) u85 85),Z741⟩,⟨(R u32 Z1581 32),Z5187,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2261 48),Z5764,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u122 Z3092 122),Z6622,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z1025,Z4403,(R (R Z7656 u21 21) u85 85),Z1025⟩,⟨Z1820,Z5351,Z1820,Z1820⟩,⟨(R u48 Z2402 48),Z5922,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6814 u4 4),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3559,(R (R Z7108 u21 21) u85 85),(R (R Z298 u66 66) u69 69)⟩,⟨Z1315,Z4821,Z1315,Z1315⟩,⟨Z2004,Z5500,Z2004,Z2004⟩,⟨(R Z2705 u21 21),Z6252,(R Z2705 u21 21),(R Z2705 u21 21)⟩⟩,⟨⟨(R Z614 u74 74),Z3756,(R (R Z7308 u21 21) u85 85),(R Z614 u74 74)⟩,⟨Z1473,Z5089,Z1473,Z1473⟩,⟨Z2167,Z5671,Z2167,Z2167⟩,⟨(R u122 Z2976 122),(R (R Z6468 u21 21) u85 85),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z3983,Z7515,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5233,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2310,Z5797,Z2310,Z2310⟩,⟨Z3139,Z6696,Z3139,Z3139⟩⟩,⟨⟨Z1113,Z4573,(R (R Z7676 u21 21) u85 85),Z1113⟩,⟨Z1858,Z5380,Z1858,Z1858⟩,⟨(R u112 Z2434 112),(R Z6004 u4 4),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,(R Z6840 u4 4),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3424,Z6942,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1193,Z4713,Z7778,Z1193⟩,⟨Z1893,Z5413,Z1893,Z1893⟩,⟨(R u112 Z2482 112),Z6094,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3620,Z7136,(R Z350 u69 69)⟩,⟨Z1375,Z4903,Z1375,Z1375⟩,⟨(R u48 Z2039 48),Z5547,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,(R Z6332 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z660,Z3811,Z7398,Z660⟩,⟨(R u32 Z1521 32),Z5137,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2215,Z5716,Z2215,Z2215⟩,⟨Z2999,Z6512,Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4179,(R (R Z7574 u21 21) u85 85),(R (R Z930 u66 66) u81 81)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5274,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2339,Z5833,Z2339,Z2339⟩,⟨(R u122 Z3191 122),(R (R Z6751 u4 4) u74 74),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z185,Z3456,(R (R Z6980 u21 21) u85 85),Z185⟩,⟨(R u32 Z1218 32),Z4756,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1931,Z5438,Z1931,Z1931⟩,⟨Z2628,Z6148,Z2628,Z2628⟩⟩,⟨⟨Z472,Z3660,(R Z7186 u74 74),Z472⟩,⟨Z1405,Z4978,Z1405,Z1405⟩,⟨(R u112 Z2076 112),Z5585,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2838 u115 115),(R (R Z6403 u21 21) u85 85),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z706,Z3855,(R (R Z7430 u21 21) u85 85),Z706⟩,⟨(R u96 Z1559 96),Z5167,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2240,Z5743,Z2240,Z2240⟩,⟨(R Z3049 u115 115),Z6586,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z989,Z4339,(R (R Z7643 u21 21) u85 85),Z989⟩,⟨Z1765,Z5308,Z1765,Z1765⟩,⟨(R u48 Z2364 48),Z5864,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3256,(R Z6782 u4 4),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z263,Z3510,Z7058,Z263⟩,⟨(R (R Z1279 u9 9) u57 57),Z4794,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R Z1971 u118 118),Z5478,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2676 u115 115),(R Z6202 u74 74),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3704,(R (R (R Z7237 u21 21) u74 74) u85 85),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5065,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2138,Z5638,Z2138,Z2138⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R Z6455 u21 21) u85 85),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z748,Z3875,Z7500,Z748⟩,⟨(R u96 Z1601 96),Z5197,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2275 112),Z5777,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3108,(R Z6636 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z1030,Z4419,(R (R Z7661 u21 21) u85 85),Z1030⟩,⟨(R Z1841 u4 4),Z5359,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R u48 Z2406 48),(R (R Z5964 u4 4) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,(R (R (R Z6820 u4 4) u21 21) u85 85),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z309,Z3566,(R (R Z7112 u21 21) u85 85),Z309⟩,⟨(R Z1330 u58 58),Z4833,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2015,Z5505,Z2015,Z2015⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z6274 u118 118),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z621,Z3761,(R (R Z7332 u21 21) u85 85),Z621⟩,⟨Z1482,Z5095,Z1482,Z1482⟩,⟨(R u122 Z2179 122),Z5684,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2983 122),(R (R (R Z6473 u21 21) u85 85) u118 118),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4023,Z7523,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1645 96),Z5247,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2314,Z5806,Z2314,Z2314⟩,⟨Z3147,(R Z6723 u4 4),Z3147,Z3147⟩⟩,⟨⟨(R Z1119 u21 21),Z4613,(R (R (R Z7681 u21 21) u85 85) u118 118),(R Z1119 u21 21)⟩,⟨Z1865,Z5385,Z1865,Z1865⟩,⟨Z2453,(R Z6024 u4 4),Z2453,Z2453⟩,⟨Z3361,(R Z6848 u4 4),Z3361,Z3361⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3433,Z6948,(R u67 (R u65 Z126 65) 67)⟩,⟨(R Z1197 u85 85),Z4721,Z7792,(R Z1197 u85 85)⟩,⟨Z1899,Z5418,Z1899,Z1899⟩,⟨(R u112 Z2487 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z377,Z3639,Z7148,Z377⟩,⟨Z1382,Z4912,Z1382,Z1382⟩,⟨(R u48 Z2047 48),Z5555,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2815,(R (R Z6353 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3821,Z7412,(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z5142,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2223,Z5721,Z2223,Z2223⟩,⟨Z3018,Z6540,Z3018,Z3018⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4211,Z7589,(R (R Z934 u66 66) u81 81)⟩,⟨(R Z1733 u50 50),Z5284,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨Z2343,Z5846,Z2343,Z2343⟩,⟨Z3223,(R (R Z6756 u4 4) u74 74),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3467,(R Z6987 u118 118),(R u1 Z195 1)⟩,⟨(R u96 Z1232 96),Z4761,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1941,Z5448,Z1941,Z1941⟩,⟨Z2648,Z6163,Z2648,Z2648⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3666,(R (R Z7210 u74 74) u118 118),(R (R Z481 u2 2) u9 9)⟩,⟨Z1409,Z5051,Z1409,Z1409⟩,⟨(R (R Z2107 u9 9) u57 57),Z5600,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2844,Z6414,Z2844,Z2844⟩⟩,⟨⟨(R Z723 u74 74),Z3859,Z7442,(R Z723 u74 74)⟩,⟨(R u32 Z1573 32),Z5178,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2247 48),Z5747,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3074 u58 58),Z6603,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z996,Z4367,(R (R (R Z7647 u21 21) u85 85) u118 118),Z996⟩,⟨(R (R Z1791 u3 3) u51 51),Z5318,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2378 112),Z5869,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,(R Z6795 u4 4),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3533,Z7067,(R Z272 u2 2)⟩,⟨(R Z1302 u81 81),Z4802,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z1978,Z5483,Z1978,Z1978⟩,⟨Z2680,(R (R Z6216 u74 74) u118 118),Z2680,Z2680⟩⟩,⟨⟨Z557,Z3715,(R (R Z7278 u74 74) u118 118),Z557⟩,⟨(R u96 Z1445 96),Z5069,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2145,Z5652,Z2145,Z2145⟩,⟨(R u113 Z2930 113),(R (R Z6459 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z766,Z3879,(R (R Z7504 u21 21) u85 85),Z766⟩,⟨(R u96 Z1605 96),Z5213,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2285 112),Z5782,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3121,(R Z6656 u118 118),Z3121,Z3121⟩⟩,⟨⟨Z1037,Z4511,(R (R Z7666 u21 21) u85 85),Z1037⟩,⟨Z1846,Z5365,Z1846,Z1846⟩,⟨(R u48 Z2410 48),(R (R (R Z5982 u4 4) u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3323,(R (R (R (R Z6824 u4 4) u21 21) u85 85) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z316,Z3575,(R (R Z7117 u21 21) u85 85),Z316⟩,⟨(R u122 Z1340 122),Z4848,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2019,Z5516,Z2019,Z2019⟩,⟨Z2750,Z6288,Z2750,Z2750⟩⟩,⟨⟨Z628,Z3765,(R (R Z7336 u21 21) u85 85),Z628⟩,⟨Z1498,Z5103,Z1498,Z1498⟩,⟨Z2193,Z5695,Z2193,Z2193⟩,⟨(R u122 Z2987 122),(R (R Z6478 u21 21) u85 85),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4051,Z7545,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1649 96),Z5257,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2319,Z5812,Z2319,Z2319⟩,⟨Z3153,(R (R (R Z6736 u4 4) u21 21) u85 85),Z3153,Z3153⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z4633,(R Z7692 u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1871,Z5390,Z1871,Z1871⟩,⟨(R u48 Z2467 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3385,(R (R Z6864 u4 4) u118 118),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3439,(R (R Z6971 u21 21) u85 85),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1201,Z4736,Z7814,Z1201⟩,⟨(R Z1918 u97 97),Z5424,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2515 113),Z6130,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z383,Z3645,Z7157,Z383⟩,⟨Z1395,Z4923,Z1395,Z1395⟩,⟨(R u112 Z2061 112),Z5563,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2822,Z6362,Z2822,Z2822⟩⟩,⟨⟨Z677,Z3827,Z7422,Z677⟩,⟨(R u32 Z1535 32),Z5146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2229,Z5727,Z2229,Z2229⟩,⟨(R (R Z3025 u51 51) u57 57),Z6564,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4235,(R (R Z7634 u21 21) u85 85),(R (R Z959 u3 3) u51 51)⟩,⟨Z1749,Z5291,Z1749,Z1749⟩,⟨(R u48 Z2350 48),Z5855,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,(R Z6764 u4 4),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3495,Z7015,(R u1 Z207 1)⟩,⟨(R u96 Z1241 96),Z4767,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1950,Z5458,Z1950,Z1950⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6176 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z518,Z3675,(R (R (R Z7228 u21 21) u74 74) u85 85),Z518⟩,⟨(R u32 Z1414 32),Z5057,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2115,Z5619,Z2115,Z2115⟩,⟨Z2866,(R Z6432 u118 118),Z2866,Z2866⟩⟩,⟨⟨Z737,Z3863,Z7454,Z737⟩,⟨(R u32 Z1577 32),Z5183,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2254 48),Z5757,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 Z3080 122),(R Z6610 u118 118),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z1016,Z4387,(R (R Z7652 u21 21) u85 85),Z1016⟩,⟨(R u67 Z1809 67),Z5332,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2388 112),Z5883,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6807 u4 4),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z293,Z3542,(R (R Z7095 u21 21) u85 85),Z293⟩,⟨Z1307,Z4808,Z1307,Z1307⟩,⟨Z1993,Z5489,Z1993,Z1993⟩,⟨(R u49 Z2687 49),(R (R Z6245 u21 21) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z568,Z3724,Z7296,Z568⟩,⟨(R u96 Z1452 96),Z5073,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2159 u58 58),Z5660,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u113 Z2937 113),(R (R Z6463 u21 21) u85 85),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z773,Z3883,(R (R Z7508 u21 21) u85 85),Z773⟩,⟨Z1624,Z5224,Z1624,Z1624⟩,⟨Z2304,Z5787,Z2304,Z2304⟩,⟨(R Z3130 u57 57),(R Z6675 u118 118),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1041,Z4539,(R (R Z7671 u21 21) u85 85),Z1041⟩,⟨Z1852,Z5374,Z1852,Z1852⟩,⟨(R u112 Z2430 112),(R Z5996 u4 4),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3327,(R Z6831 u4 4),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3595,Z7126,(R Z326 u3 3)⟩,⟨(R Z1354 u74 74),Z4865,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2026,Z5526,Z2026,Z2026⟩,⟨(R Z2757 u50 50),(R (R Z6302 u21 21) u85 85),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z638,Z3773,(R (R Z7341 u21 21) u85 85),Z638⟩,⟨(R Z1513 u85 85),Z5110,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2203,Z5702,Z2203,Z2203⟩,⟨(R u122 Z2991 122),(R (R Z6487 u21 21) u85 85),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z894,Z4131,Z7563,Z894⟩,⟨(R u96 Z1653 96),Z5261,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2329,Z5816,Z2329,Z2329⟩,⟨Z3157,(R Z6740 u4 4),Z3157,Z3157⟩⟩,⟨⟨(R Z1147 u118 118),Z4647,Z7741,(R Z1147 u118 118)⟩,⟨Z1879,Z5394,Z1879,Z1879⟩,⟨(R u112 Z2474 112),Z6060,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3397,(R Z6872 u4 4),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3418,(R (R Z6920 u21 21) u85 85),(R u1 Z14 1)⟩,⟨(R Z1172 u21 21),Z4691,(R Z7759 u118 118),(R Z1172 u21 21)⟩,⟨Z1887,Z5408,Z1887,Z1887⟩,⟨(R u112 Z2479 112),Z6076,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3617,(R Z7132 u118 118),(R u67 Z344 67)⟩,⟨Z1370,Z4875,Z1370,Z1370⟩,⟨(R u48 Z2032 48),Z5538,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2796,Z6320,Z2796,Z2796⟩⟩,⟨⟨Z647,Z3800,Z7376,Z647⟩,⟨(R Z1518 u85 85),Z5122,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2211,Z5708,Z2211,Z2211⟩,⟨(R u122 Z2996 122),Z6500,(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z920,Z4163,(R (R Z7571 u21 21) u85 85),Z920⟩,⟨(R u96 Z1658 96),Z5266,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2335,Z5827,Z2335,Z2335⟩,⟨(R Z3181 u58 58),(R Z6746 u4 4),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3451,(R (R Z6976 u21 21) u85 85),(R u67 Z175 67)⟩,⟨(R u32 Z1212 32),Z4753,(R Z7845 u118 118),(R u32 Z1212 32)⟩,⟨Z1924,Z5435,Z1924,Z1924⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6139,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩,⟨⟨Z404,Z3654,(R Z7178 u74 74),Z404⟩,⟨Z1402,Z4957,Z1402,Z1402⟩,⟨(R u112 Z2071 112),Z5581,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2834 u115 115),Z6396,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z694,Z3832,(R (R Z7427 u21 21) u85 85),Z694⟩,⟨(R u96 Z1556 96),Z5159,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2237,Z5739,Z2237,Z2237⟩,⟨Z3044,Z6576,Z3044,Z3044⟩⟩,⟨⟨(R u67 Z970 67),Z4311,(R (R Z7639 u21 21) u85 85),(R u67 Z970 67)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5305,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2361 48),Z5861,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3250,(R Z6775 u4 4),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z257,Z3503,(R (R Z7048 u74 74) u118 118),Z257⟩,⟨Z1254,Z4778,Z1254,Z1254⟩,⟨Z1959,Z5464,Z1959,Z1959⟩,⟨Z2673,(R Z6190 u74 74),Z2673,Z2673⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3699,(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5062,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z5627,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2890 u118 118),(R (R Z6452 u21 21) u85 85),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z742,Z3870,Z7490,Z742⟩,⟨(R u32 Z1582 32),Z5188,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2269 112),Z5765,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 Z3093 122),Z6624,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z1027,Z4407,(R (R Z7658 u21 21) u85 85),Z1027⟩,⟨Z1821,Z5353,Z1821,Z1821⟩,⟨(R u48 Z2403 48),Z5951,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6816 u4 4),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3560,(R (R Z7109 u21 21) u85 85),(R Z299 u66 66)⟩,⟨Z1321,Z4822,Z1321,Z1321⟩,⟨Z2006,Z5501,Z2006,Z2006⟩,⟨(R u113 Z2718 113),Z6262,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z616,Z3758,Z7309,Z616⟩,⟨Z1476,Z5091,Z1476,Z1476⟩,⟨(R u122 Z2168 122),Z5679,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2978 122),(R (R Z6470 u21 21) u85 85),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3991,Z7516,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1642 32),Z5234,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2311,Z5801,Z2311,Z2311⟩,⟨Z3141,Z6698,Z3141,Z3141⟩⟩,⟨⟨Z1114,Z4587,(R (R Z7677 u21 21) u85 85),Z1114⟩,⟨Z1859,Z5381,Z1859,Z1859⟩,⟨(R u112 Z2435 112),(R Z6008 u4 4),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,(R Z6841 u4 4),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3427,Z6945,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1194,Z4715,Z7781,Z1194⟩,⟨Z1894,Z5414,Z1894,Z1894⟩,⟨(R u112 Z2483 112),Z6098,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z353,Z3632,Z7138,Z353⟩,⟨Z1376,Z4904,Z1376,Z1376⟩,⟨(R u48 Z2041 48),Z5548,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2808 u51 51),Z6336,(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3813,(R (R Z7399 u21 21) u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1522 32),Z5139,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2217,Z5717,Z2217,Z2217⟩,⟨Z3005,(R Z6516 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R Z931 u81 81),Z4183,(R (R Z7576 u21 21) u85 85),(R Z931 u81 81)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5277,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2340,Z5834,Z2340,Z2340⟩,⟨(R Z3208 u118 118),(R (R (R (R Z6752 u4 4) u21 21) u74 74) u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z186,Z3460,(R (R Z6981 u21 21) u85 85),Z186⟩,⟨(R u32 Z1219 32),Z4757,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1934,Z5442,Z1934,Z1934⟩,⟨Z2645,(R Z6152 u118 118),Z2645,Z2645⟩⟩,⟨⟨Z475,Z3661,(R (R (R Z7190 u21 21) u74 74) u85 85),Z475⟩,⟨Z1406,Z5001,Z1406,Z1406⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R Z2839 u115 115),(R (R Z6404 u21 21) u85 85),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z719 u74 74),Z3856,(R (R Z7432 u21 21) u85 85),(R Z719 u74 74)⟩,⟨(R u96 Z1560 96),Z5171,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2241,Z5744,Z2241,Z2241⟩,⟨(R Z3050 u115 115),Z6588,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z990,Z4345,(R (R Z7644 u21 21) u85 85),Z990⟩,⟨Z1770,Z5309,Z1770,Z1770⟩,⟨(R u112 Z2375 112),Z5865,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3258,(R Z6786 u4 4),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z267,Z3512,Z7059,Z267⟩,⟨(R (R Z1280 u9 9) u57 57),Z4795,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z1974 u118 118),Z5480,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2677 u115 115),(R Z6208 u74 74),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z544,Z3706,(R Z7250 u74 74),Z544⟩,⟨(R u32 Z1432 32),Z5066,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2140,Z5643,Z2140,Z2140⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z6456 u21 21) u85 85),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z749,Z3876,(R (R Z7501 u21 21) u85 85),Z749⟩,⟨(R u96 Z1602 96),Z5203,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2279 112),Z5778,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3109,Z6639,Z3109,Z3109⟩⟩,⟨⟨Z1031,Z4471,(R (R (R Z7662 u21 21) u85 85) u118 118),Z1031⟩,⟨(R Z1843 u4 4),Z5360,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2407 48),(R Z5968 u4 4),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,(R (R (R Z6821 u4 4) u21 21) u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z310,Z3569,(R (R (R Z7113 u21 21) u85 85) u118 118),Z310⟩,⟨(R Z1333 u58 58),Z4840,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2016,Z5507,Z2016,Z2016⟩,⟨Z2738,(R Z6276 u118 118),Z2738,Z2738⟩⟩,⟨⟨Z622,Z3762,(R (R Z7333 u21 21) u85 85),Z622⟩,⟨Z1485,Z5096,Z1485,Z1485⟩,⟨(R Z2184 u74 74),Z5686,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u122 Z2984 122),(R (R (R Z6474 u21 21) u85 85) u118 118),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4027,Z7531,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1646 96),Z5252,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2315,Z5807,Z2315,Z2315⟩,⟨Z3150,(R Z6729 u4 4),Z3150,Z3150⟩⟩,⟨⟨Z1121,Z4615,(R (R Z7683 u21 21) u85 85),Z1121⟩,⟨Z1866,Z5386,Z1866,Z1866⟩,⟨(R u48 Z2458 48),(R Z6026 u4 4),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3372,(R Z6850 u4 4),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3434,(R (R Z6959 u21 21) u85 85),(R u67 (R u65 Z127 65) 67)⟩,⟨(R Z1198 u85 85),Z4727,(R Z7803 u118 118),(R Z1198 u85 85)⟩,⟨Z1900,Z5420,Z1900,Z1900⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6122 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z378 u4 4),Z3641,Z7151,(R Z378 u4 4)⟩,⟨Z1383,Z4916,Z1383,Z1383⟩,⟨(R u48 Z2048 48),Z5557,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2816,(R (R Z6355 u21 21) u85 85),Z2816,Z2816⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3823,(R Z7418 u118 118),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5143,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2226,Z5722,Z2226,Z2226⟩,⟨(R (R Z3020 u51 51) u57 57),Z6548,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z936,Z4223,(R Z7607 u118 118),Z936⟩,⟨(R (R Z1735 u2 2) u50 50),Z5286,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2344,Z5849,Z2344,Z2344⟩,⟨Z3224,(R (R Z6758 u4 4) u74 74),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3488,Z7002,(R u1 Z199 1)⟩,⟨(R u96 Z1235 96),Z4762,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1943,Z5453,Z1943,Z1943⟩,⟨(R (R Z2649 u50 50) u51 51),Z6164,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3668,(R (R (R Z7215 u21 21) u74 74) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨Z1410,Z5052,Z1410,Z1410⟩,⟨(R (R Z2108 u9 9) u57 57),Z5603,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2862,Z6416,Z2862,Z2862⟩⟩,⟨⟨Z724,Z3860,Z7443,Z724⟩,⟨(R u32 Z1574 32),Z5179,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2248 48),Z5748,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3075 u58 58),Z6604,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z998,Z4375,(R (R Z7648 u21 21) u85 85),Z998⟩,⟨Z1796,Z5319,Z1796,Z1796⟩,⟨(R u112 Z2385 112),Z5870,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,(R Z6799 u4 4),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z287,Z3534,(R (R Z7070 u21 21) u85 85),Z287⟩,⟨(R (R Z1304 u73 73) u81 81),Z4804,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1989,Z5484,Z1989,Z1989⟩,⟨Z2681,(R Z6218 u74 74),Z2681,Z2681⟩⟩,⟨⟨(R u67 Z558 67),Z3716,(R (R Z7283 u74 74) u118 118),(R u67 Z558 67)⟩,⟨(R u96 Z1446 96),Z5070,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2151,Z5657,Z2151,Z2151⟩,⟨(R u113 Z2933 113),(R (R Z6460 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z770,Z3880,(R (R Z7505 u21 21) u85 85),Z770⟩,⟨(R u96 Z1606 96),Z5216,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2295,Z5784,Z2295,Z2295⟩,⟨Z3125,Z6668,Z3125,Z3125⟩⟩,⟨⟨Z1038,Z4523,(R (R Z7667 u21 21) u85 85),Z1038⟩,⟨Z1847,Z5368,Z1847,Z1847⟩,⟨(R u48 Z2411 48),(R (R (R Z5983 u4 4) u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3324,(R (R (R Z6825 u4 4) u21 21) u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z320,Z3589,Z7118,Z320⟩,⟨(R u122 Z1342 122),Z4850,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨Z2022,Z5520,Z2022,Z2022⟩,⟨Z2754,Z6290,Z2754,Z2754⟩⟩,⟨⟨Z632,Z3767,(R (R Z7337 u21 21) u85 85),Z632⟩,⟨Z1504,Z5104,Z1504,Z1504⟩,⟨Z2198,Z5697,Z2198,Z2198⟩,⟨(R u122 Z2988 122),(R (R Z6479 u21 21) u85 85),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4067,Z7548,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1650 96),Z5258,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2326,Z5813,Z2326,Z2326⟩,⟨Z3154,(R Z6737 u4 4),Z3154,Z3154⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z4635,(R Z7723 u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1873,Z5391,Z1873,Z1873⟩,⟨(R u48 Z2471 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,(R Z6865 u4 4),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z139 67),Z3441,(R (R Z6972 u21 21) u85 85),(R u67 Z139 67)⟩,⟨(R u32 Z1203 32),Z4742,Z7821,(R u32 Z1203 32)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5427,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6132,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z386,Z3647,(R Z7158 u118 118),Z386⟩,⟨Z1397,Z4926,Z1397,Z1397⟩,⟨(R u112 Z2064 112),Z5564,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2823,Z6364,Z2823,Z2823⟩⟩,⟨⟨Z678,Z3828,(R (R Z7423 u21 21) u85 85),Z678⟩,⟨(R u96 Z1546 96),Z5147,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2230,Z5728,Z2230,Z2230⟩,⟨Z3031,Z6568,Z3031,Z3031⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4239,(R (R Z7635 u21 21) u85 85),(R (R Z960 u3 3) u51 51)⟩,⟨Z1750,Z5293,Z1750,Z1750⟩,⟨(R u48 Z2351 48),Z5856,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3235,(R (R (R Z6767 u4 4) u21 21) u85 85),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3496,Z7033,(R u1 Z212 1)⟩,⟨(R u96 Z1242 96),Z4769,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨Z2665,(R (R (R Z6185 u21 21) u74 74) u85 85),Z2665,Z2665⟩⟩,⟨⟨Z519,Z3677,(R (R (R Z7229 u21 21) u74 74) u85 85),Z519⟩,⟨(R u32 Z1418 32),Z5058,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2121,Z5620,Z2121,Z2121⟩,⟨Z2872,Z6436,Z2872,Z2872⟩⟩,⟨⟨Z738,Z3864,(R Z7479 u118 118),Z738⟩,⟨(R u32 Z1578 32),Z5184,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2255 48),Z5758,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u122 Z3081 122),(R Z6612 u118 118),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z1017,Z4391,(R (R Z7653 u21 21) u85 85),Z1017⟩,⟨(R (R Z1812 u97 97) u115 115),Z5335,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2389 112),(R Z5887 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6808 u4 4),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3543,Z7099,(R (R Z294 u66 66) u69 69)⟩,⟨Z1309,Z4810,Z1309,Z1309⟩,⟨Z1994,Z5493,Z1994,Z1994⟩,⟨(R u49 Z2692 49),(R (R Z6246 u21 21) u85 85),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z588,Z3733,Z7297,Z588⟩,⟨(R u96 Z1456 96),Z5079,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2162 u58 58),Z5662,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u113 Z2939 113),(R (R Z6464 u21 21) u85 85),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z774,Z3884,(R (R Z7510 u21 21) u85 85),Z774⟩,⟨(R u32 Z1627 32),Z5227,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2305,Z5788,Z2305,Z2305⟩,⟨(R Z3131 u57 57),(R Z6676 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1095,Z4547,(R (R Z7672 u21 21) u85 85),Z1095⟩,⟨Z1854,Z5376,Z1854,Z1854⟩,⟨(R u112 Z2431 112),(R Z5999 u4 4),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,(R Z6832 u4 4),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3613,Z7127,(R u67 Z331 67)⟩,⟨Z1360,Z4868,Z1360,Z1360⟩,⟨Z2027,Z5529,Z2027,Z2027⟩,⟨(R Z2759 u50 50),(R (R Z6304 u21 21) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z639 u9 9),Z3774,(R (R Z7342 u21 21) u85 85),(R Z639 u9 9)⟩,⟨(R Z1514 u85 85),Z5114,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2204,Z5703,Z2204,Z2204⟩,⟨(R u122 Z2992 122),(R (R Z6488 u21 21) u85 85),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z905 u50 50),Z4139,(R (R Z7567 u21 21) u85 85),(R Z905 u50 50)⟩,⟨(R u96 Z1654 96),Z5262,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2330,Z5818,Z2330,Z2330⟩,⟨Z3158,(R Z6741 u4 4),Z3158,Z3158⟩⟩,⟨⟨Z1148,Z4671,Z7742,Z1148⟩,⟨Z1880,Z5396,Z1880,Z1880⟩,⟨(R u112 Z2475 112),Z6062,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,(R (R Z6877 u4 4) u118 118),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3420,Z6921,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1173,Z4693,(R Z7761 u118 118),Z1173⟩,⟨Z1891,Z5409,Z1891,Z1891⟩,⟨(R u112 Z2480 112),(R Z6082 u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u67 Z345 67),Z3618,Z7133,(R u67 Z345 67)⟩,⟨Z1371,Z4878,Z1371,Z1371⟩,⟨(R u48 Z2035 48),Z5540,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2797,Z6324,Z2797,Z2797⟩⟩,⟨⟨Z648,Z3806,Z7379,Z648⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨Z2212,Z5712,Z2212,Z2212⟩,⟨(R u122 Z2997 122),Z6508,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z922,Z4167,(R (R Z7572 u21 21) u85 85),Z922⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5267,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2336,Z5828,Z2336,Z2336⟩,⟨(R Z3184 u58 58),(R (R Z6748 u4 4) u74 74),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3452,(R (R (R Z6977 u21 21) u85 85) u118 118),(R u67 Z177 67)⟩,⟨(R u32 Z1215 32),Z4754,Z7851,(R u32 Z1215 32)⟩,⟨Z1925,Z5436,Z1925,Z1925⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6140,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z405,Z3656,(R Z7179 u74 74),Z405⟩,⟨Z1403,Z4965,Z1403,Z1403⟩,⟨(R u112 Z2073 112),Z5582,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u115 115),(R (R Z6401 u21 21) u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z695,Z3852,(R (R Z7428 u21 21) u85 85),Z695⟩,⟨(R u96 Z1557 96),Z5160,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2238,Z5741,Z2238,Z2238⟩,⟨(R Z3046 u115 115),Z6580,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u67 Z979 67),Z4315,(R (R Z7641 u21 21) u85 85),(R u67 Z979 67)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5306,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2362 48),Z5862,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3252,(R Z6777 u4 4),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z261,Z3505,Z7055,Z261⟩,⟨Z1255,Z4779,Z1255,Z1255⟩,⟨Z1963,Z5473,Z1963,Z1963⟩,⟨Z2674,(R Z6198 u74 74),Z2674,Z2674⟩⟩,⟨⟨(R Z535 u9 9),Z3701,(R (R (R Z7234 u21 21) u74 74) u85 85),(R Z535 u9 9)⟩,⟨(R u32 Z1426 32),Z5063,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2135 u73 73) u97 97),Z5631,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2891,(R (R Z6453 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z743,Z3872,Z7491,Z743⟩,⟨(R u96 Z1599 96),Z5189,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2273 112),Z5775,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3103,Z6628,Z3103,Z3103⟩⟩,⟨⟨Z1028,Z4411,(R (R Z7659 u21 21) u85 85),Z1028⟩,⟨Z1830,Z5355,Z1830,Z1830⟩,⟨(R u48 Z2404 48),(R Z5956 u4 4),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,(R (R (R Z6818 u4 4) u21 21) u85 85),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z300,Z3561,(R (R Z7110 u21 21) u85 85),Z300⟩,⟨Z1324,Z4829,Z1324,Z1324⟩,⟨Z2007,Z5502,Z2007,Z2007⟩,⟨(R u113 Z2719 113),Z6270,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3759,(R (R Z7320 u21 21) u85 85),(R Z617 u74 74)⟩,⟨Z1478,Z5093,Z1478,Z1478⟩,⟨(R u122 Z2170 122),Z5681,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 Z2979 122),(R (R Z6471 u21 21) u85 85),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z3995,Z7518,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1643 96),Z5236,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2312,Z5803,Z2312,Z2312⟩,⟨Z3145,Z6710,Z3145,Z3145⟩⟩,⟨⟨Z1115,Z4605,(R (R (R Z7678 u21 21) u85 85) u118 118),Z1115⟩,⟨Z1860,Z5382,Z1860,Z1860⟩,⟨(R u112 Z2436 112),(R (R Z6012 u4 4) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,(R Z6844 u4 4),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3428,Z6946,(R u67 (R u65 Z118 65) 67)⟩,⟨(R Z1195 u85 85),Z4717,Z7783,(R Z1195 u85 85)⟩,⟨Z1896,Z5416,Z1896,Z1896⟩,⟨(R u112 Z2484 112),Z6100,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z374 u4 4),Z3633,Z7145,(R Z374 u4 4)⟩,⟨Z1378,Z4906,Z1378,Z1378⟩,⟨(R u48 Z2044 48),Z5551,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2810 u51 51),Z6344,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3817,Z7400,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5140,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2218,Z5718,Z2218,Z2218⟩,⟨Z3006,Z6528,Z3006,Z3006⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4187,(R (R Z7577 u21 21) u85 85),(R (R Z932 u66 66) u81 81)⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨Z2341,Z5836,Z2341,Z2341⟩,⟨Z3211,(R (R Z6754 u4 4) u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z187,Z3463,Z6982,Z187⟩,⟨(R u32 Z1221 32),Z4759,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1936,Z5443,Z1936,Z1936⟩,⟨Z2646,Z6156,Z2646,Z2646⟩⟩,⟨⟨Z478,Z3663,(R Z7192 u74 74),Z478⟩,⟨Z1407,Z5007,Z1407,Z1407⟩,⟨Z2084,Z5597,Z2084,Z2084⟩,⟨Z2840,Z6408,Z2840,Z2840⟩⟩,⟨⟨(R Z720 u74 74),Z3857,(R (R Z7433 u21 21) u85 85),(R Z720 u74 74)⟩,⟨(R u96 Z1561 96),Z5173,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2242,Z5745,Z2242,Z2242⟩,⟨(R Z3051 u115 115),Z6594,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z991,Z4355,(R (R Z7645 u21 21) u85 85),Z991⟩,⟨(R (R Z1788 u3 3) u51 51),Z5312,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2376 112),Z5866,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,(R Z6791 u4 4),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3528,Z7060,(R Z268 u2 2)⟩,⟨Z1281,Z4799,Z1281,Z1281⟩,⟨(R Z1976 u118 118),Z5481,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2678 u115 115),(R Z6212 u74 74),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z548,Z3708,(R Z7255 u74 74),Z548⟩,⟨(R u96 Z1440 96),Z5067,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2141,Z5646,Z2141,Z2141⟩,⟨(R u122 (R u113 Z2927 113) 122),(R (R Z6457 u21 21) u85 85),(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z761,Z3877,(R (R Z7502 u21 21) u85 85),Z761⟩,⟨(R u96 Z1603 96),Z5208,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2280 112),Z5779,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3115,Z6646,Z3115,Z3115⟩⟩,⟨⟨Z1034,Z4483,(R (R Z7663 u21 21) u85 85),Z1034⟩,⟨(R Z1844 u4 4),Z5362,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2408 48),(R Z5980 u4 4),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,(R (R (R Z6822 u4 4) u21 21) u85 85),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z314,Z3572,(R (R Z7114 u21 21) u85 85),Z314⟩,⟨Z1335,Z4843,Z1335,Z1335⟩,⟨Z2017,Z5508,Z2017,Z2017⟩,⟨Z2748,Z6278,Z2748,Z2748⟩⟩,⟨⟨Z626,Z3763,(R (R Z7334 u21 21) u85 85),Z626⟩,⟨(R Z1487 u21 21),Z5097,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2189,Z5692,Z2189,Z2189⟩,⟨(R u122 Z2985 122),(R (R (R Z6475 u21 21) u85 85) u118 118),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4035,Z7539,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1647 96),Z5253,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2316,Z5810,Z2316,Z2316⟩,⟨Z3151,(R (R Z6731 u4 4) u74 74),Z3151,Z3151⟩⟩,⟨⟨Z1133,Z4623,(R (R Z7684 u21 21) u85 85),Z1133⟩,⟨Z1869,Z5388,Z1869,Z1869⟩,⟨(R u48 Z2461 48),Z6040,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3375,(R Z6859 u4 4),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3436,Z6960,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1199,Z4731,(R Z7808 u118 118),Z1199⟩,⟨Z1905,Z5422,Z1905,Z1905⟩,⟨(R u113 Z2507 113),(R (R Z6123 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3642,Z7154,(R Z379 u4 4)⟩,⟨Z1390,Z4919,Z1390,Z1390⟩,⟨(R u48 Z2050 48),Z5558,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2817,(R (R Z6356 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨Z671,Z3824,Z7419,Z671⟩,⟨(R u32 Z1533 32),Z5144,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2227,Z5724,Z2227,Z2227⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6552 u118 118),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z941,Z4227,Z7611,Z941⟩,⟨(R (R Z1736 u2 2) u50 50),Z5287,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2345,Z5852,Z2345,Z2345⟩,⟨Z3228,(R (R Z6760 u4 4) u74 74),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3489,Z7005,(R u1 Z201 1)⟩,⟨(R u96 Z1236 96),Z4763,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1946,Z5456,Z1946,Z1946⟩,⟨(R (R Z2650 u50 50) u51 51),Z6166,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3670,(R Z7226 u74 74),(R (R Z484 u2 2) u9 9)⟩,⟨Z1411,Z5053,Z1411,Z1411⟩,⟨(R (R Z2109 u9 9) u57 57),Z5617,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2864,Z6418,Z2864,Z2864⟩⟩,⟨⟨Z735,Z3861,Z7444,Z735⟩,⟨(R u32 Z1575 32),Z5181,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2249 48),Z5749,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3077,Z6606,Z3077,Z3077⟩⟩,⟨⟨(R Z1014 u4 4),Z4379,(R (R Z7650 u21 21) u85 85),(R Z1014 u4 4)⟩,⟨(R u67 Z1798 67),Z5322,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2386 112),Z5871,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6805 u4 4),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3536,(R (R Z7083 u21 21) u85 85),Z288⟩,⟨(R (R Z1305 u73 73) u81 81),Z4805,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1990,Z5486,Z1990,Z1990⟩,⟨(R u49 Z2682 49),(R Z6226 u74 74),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z561 u73 73),Z3719,Z7294,(R Z561 u73 73)⟩,⟨(R u96 Z1450 96),Z5071,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2154,Z5658,Z2154,Z2154⟩,⟨(R u113 Z2934 113),(R (R Z6461 u21 21) u85 85),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z771,Z3881,(R (R Z7506 u21 21) u85 85),Z771⟩,⟨(R u96 Z1607 96),Z5217,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2301,Z5785,Z2301,Z2301⟩,⟨(R Z3127 u57 57),Z6670,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1039,Z4531,(R (R (R Z7668 u21 21) u85 85) u118 118),Z1039⟩,⟨Z1848,Z5372,Z1848,Z1848⟩,⟨(R u112 Z2428 112),(R (R (R Z5984 u4 4) u21 21) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3325,(R (R (R Z6827 u4 4) u21 21) u85 85),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3591,Z7120,(R Z322 u3 3)⟩,⟨(R u122 Z1348 122),Z4851,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2024,Z5521,Z2024,Z2024⟩,⟨(R Z2755 u50 50),Z6300,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z633,Z3769,(R (R (R Z7338 u21 21) u85 85) u118 118),Z633⟩,⟨Z1505,Z5106,Z1505,Z1505⟩,⟨Z2200,Z5698,Z2200,Z2200⟩,⟨(R u122 Z2989 122),(R (R Z6480 u21 21) u85 85),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4091,(R Z7557 u118 118),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1651 96),Z5259,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2327,Z5814,Z2327,Z2327⟩,⟨Z3155,(R Z6738 u4 4),Z3155,Z3155⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4639,Z7734,(R (R Z1145 u85 85) u118 118)⟩,⟨Z1874,Z5392,Z1874,Z1874⟩,⟨(R u112 Z2472 112),(R (R Z6055 u21 21) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3394,(R Z6867 u4 4),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3443,(R (R Z6973 u21 21) u85 85),(R u67 Z172 67)⟩,⟨(R u32 Z1206 32),Z4743,(R Z7825 u118 118),(R u32 Z1206 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5430,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6134,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨Z395,Z3649,Z7161,Z395⟩,⟨Z1399,Z4929,Z1399,Z1399⟩,⟨(R u112 Z2065 112),Z5571,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2827,Z6372,Z2827,Z2827⟩⟩,⟨⟨Z679,Z3829,(R (R Z7424 u21 21) u85 85),Z679⟩,⟨(R u96 Z1547 96),Z5152,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2231,Z5731,Z2231,Z2231⟩,⟨Z3032,Z6570,Z3032,Z3032⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4251,(R (R Z7636 u21 21) u85 85),(R (R Z962 u3 3) u51 51)⟩,⟨Z1755,Z5298,Z1755,Z1755⟩,⟨(R u48 Z2352 48),Z5857,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3236,(R Z6769 u4 4),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3498,(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z218 u21 21)⟩,⟨(R u96 Z1244 96),Z4773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1954,Z5460,Z1954,Z1954⟩,⟨Z2667,(R (R (R Z6186 u21 21) u74 74) u85 85),Z2667,Z2667⟩⟩,⟨⟨Z522,Z3679,(R (R (R Z7230 u21 21) u74 74) u85 85),Z522⟩,⟨(R u32 Z1419 32),Z5059,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2130 u97 97),Z5624,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2873,Z6444,Z2873,Z2873⟩⟩,⟨⟨Z739,Z3866,(R Z7482 u118 118),Z739⟩,⟨(R u32 Z1579 32),Z5185,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2259 48),Z5759,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3086,Z6614,Z3086,Z3086⟩⟩,⟨⟨Z1018,Z4395,(R (R Z7654 u21 21) u85 85),Z1018⟩,⟨Z1818,Z5336,Z1818,Z1818⟩,⟨(R u112 Z2390 112),(R (R Z5907 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6809 u4 4),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3553,Z7105,(R (R Z295 u66 66) u69 69)⟩,⟨Z1312,Z4812,Z1312,Z1312⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨(R u49 Z2693 49),(R (R Z6247 u21 21) u85 85),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z590 u4 4),Z3735,Z7303,(R Z590 u4 4)⟩,⟨Z1466,Z5080,Z1466,Z1466⟩,⟨Z2164,Z5668,Z2164,Z2164⟩,⟨(R u122 Z2973 122),(R (R Z6465 u21 21) u85 85),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨Z775,Z3885,(R (R Z7511 u21 21) u85 85),Z775⟩,⟨(R u32 Z1628 32),Z5230,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2307,Z5792,Z2307,Z2307⟩,⟨Z3132,(R Z6684 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z1108,Z4551,(R (R (R Z7673 u21 21) u85 85) u118 118),Z1108⟩,⟨Z1856,Z5377,Z1856,Z1856⟩,⟨(R u112 Z2432 112),(R Z6000 u4 4),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,(R Z6835 u4 4),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3614,Z7128,(R u67 Z332 67)⟩,⟨Z1362,Z4870,Z1362,Z1362⟩,⟨Z2028,Z5531,Z2028,Z2028⟩,⟨Z2787,Z6312,Z2787,Z2787⟩⟩,⟨⟨(R Z640 u9 9),Z3793,Z7354,(R Z640 u9 9)⟩,⟨Z1515,Z5116,Z1515,Z1515⟩,⟨Z2205,Z5704,Z2205,Z2205⟩,⟨(R u122 Z2993 122),(R (R Z6489 u21 21) u85 85),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4143,(R (R Z7568 u21 21) u85 85),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1655 96),Z5263,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2332,Z5822,Z2332,Z2332⟩,⟨Z3166,(R Z6742 u4 4),Z3166,Z3166⟩⟩,⟨⟨Z1154,Z4677,Z7746,Z1154⟩,⟨Z1881,Z5398,Z1881,Z1881⟩,⟨(R u112 Z2476 112),Z6064,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3412,(R (R Z6889 u21 21) u85 85),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3422,(R (R Z6934 u21 21) u85 85),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1184,Z4707,Z7765,Z1184⟩,⟨Z1892,Z5411,Z1892,Z1892⟩,⟨(R u112 Z2481 112),(R Z6084 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z346,Z3619,Z7135,Z346⟩,⟨Z1374,Z4900,Z1374,Z1374⟩,⟨(R u48 Z2038 48),Z5541,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2802,Z6328,Z2802,Z2802⟩⟩,⟨⟨Z654,Z3810,Z7394,Z654⟩,⟨(R u32 Z1520 32),Z5133,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2214,Z5715,Z2214,Z2214⟩,⟨(R u122 Z2998 122),Z6510,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z927,Z4171,(R (R (R Z7573 u21 21) u85 85) u118 118),Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2338,Z5832,Z2338,Z2338⟩,⟨(R u122 Z3190 122),(R (R Z6750 u4 4) u74 74),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨Z184,Z3454,(R (R Z6978 u21 21) u85 85),Z184⟩,⟨(R u32 Z1216 32),Z4755,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1930,Z5437,Z1930,Z1930⟩,⟨(R u113 Z2558 113),Z6142,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z471,Z3658,(R Z7184 u74 74),Z471⟩,⟨Z1404,Z4971,Z1404,Z1404⟩,⟨(R u112 Z2074 112),Z5583,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2836 u115 115),(R (R Z6402 u21 21) u85 85),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z697,Z3854,(R (R (R Z7429 u21 21) u85 85) u118 118),Z697⟩,⟨(R u96 Z1558 96),Z5164,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2239,Z5742,Z2239,Z2239⟩,⟨(R Z3047 u115 115),(R Z6584 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4335,(R (R Z7642 u21 21) u85 85),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5307,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2363 48),Z5863,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3255,(R (R (R Z6781 u4 4) u21 21) u85 85),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z262,Z3506,(R (R Z7056 u21 21) u85 85),Z262⟩,⟨(R (R Z1278 u9 9) u57 57),Z4790,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z1968,Z5477,Z1968,Z1968⟩,⟨(R Z2675 u115 115),(R Z6200 u74 74),(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3703,(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5064,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R Z2892 u118 118),(R (R Z6454 u21 21) u85 85),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z747,Z3874,Z7497,Z747⟩,⟨(R u96 Z1600 96),Z5192,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2274 112),Z5776,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3105,Z6632,Z3105,Z3105⟩⟩,⟨⟨Z1029,Z4415,(R (R Z7660 u21 21) u85 85),Z1029⟩,⟨Z1839,Z5357,Z1839,Z1839⟩,⟨(R u48 Z2405 48),(R Z5960 u4 4),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,(R (R (R Z6819 u4 4) u21 21) u85 85),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z308,Z3564,(R (R Z7111 u21 21) u85 85),Z308⟩,⟨(R Z1329 u58 58),Z4830,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2014,Z5503,Z2014,Z2014⟩,⟨(R u113 Z2724 113),Z6272,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z618,Z3760,Z7322,Z618⟩,⟨Z1479,Z5094,Z1479,Z1479⟩,⟨(R u122 Z2176 122),Z5683,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z2982 122),(R (R Z6472 u21 21) u85 85),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4019,Z7520,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1644 96),Z5242,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2313,Z5805,Z2313,Z2313⟩,⟨Z3146,(R (R (R Z6719 u4 4) u21 21) u85 85),Z3146,Z3146⟩⟩,⟨⟨(R Z1116 u21 21),Z4607,(R (R (R Z7680 u21 21) u85 85) u118 118),(R Z1116 u21 21)⟩,⟨Z1863,Z5383,Z1863,Z1863⟩,⟨(R u112 Z2437 112),(R Z6016 u4 4),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3341,(R Z6846 u4 4),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3430,(R (R Z6947 u21 21) u85 85),(R u67 (R u65 Z125 65) 67)⟩,⟨(R Z1196 u85 85),Z4719,Z7785,(R Z1196 u85 85)⟩,⟨Z1897,Z5417,Z1897,Z1897⟩,⟨(R u112 Z2485 112),Z6108,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z375 u4 4),Z3637,Z7146,(R Z375 u4 4)⟩,⟨Z1380,Z4910,Z1380,Z1380⟩,⟨(R u48 Z2045 48),Z5552,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2813 u51 51),Z6348,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z668 u69 69),Z3820,(R (R Z7411 u21 21) u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1530 32),Z5141,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2219,Z5720,Z2219,Z2219⟩,⟨Z3009,Z6538,Z3009,Z3009⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4199,Z7578,(R (R Z933 u66 66) u81 81)⟩,⟨Z1723,Z5283,Z1723,Z1723⟩,⟨Z2342,Z5837,Z2342,Z2342⟩,⟨Z3222,(R (R Z6755 u4 4) u74 74),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3465,Z6985,(R Z193 u66 66)⟩,⟨(R u96 Z1229 96),Z4760,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1937,Z5446,Z1937,Z1937⟩,⟨Z2647,Z6162,Z2647,Z2647⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3665,(R (R (R Z7203 u21 21) u74 74) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨Z1408,Z5028,Z1408,Z1408⟩,⟨(R Z2105 u9 9),Z5599,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z2841,Z6412,Z2841,Z2841⟩⟩,⟨⟨Z721,Z3858,Z7440,Z721⟩,⟨Z1572,Z5174,Z1572,Z1572⟩,⟨(R u48 Z2243 48),Z5746,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3052,Z6602,Z3052,Z3052⟩⟩,⟨⟨Z993,Z4363,(R (R Z7646 u21 21) u85 85),Z993⟩,⟨(R (R Z1789 u3 3) u51 51),Z5316,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2377 112),Z5867,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3261,(R (R (R Z6794 u4 4) u21 21) u85 85),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3531,Z7066,(R Z269 u2 2)⟩,⟨Z1287,Z4801,Z1287,Z1287⟩,⟨Z1977,Z5482,Z1977,Z1977⟩,⟨(R Z2679 u115 115),(R (R Z6214 u74 74) u118 118),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R u67 Z555 67),Z3710,(R Z7258 u74 74),(R u67 Z555 67)⟩,⟨(R u96 Z1444 96),Z5068,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2143,Z5649,Z2143,Z2143⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R Z6458 u21 21) u85 85),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z764,Z3878,(R (R Z7503 u21 21) u85 85),Z764⟩,⟨(R u96 Z1604 96),Z5211,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2281 112),Z5781,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3119,Z6648,Z3119,Z3119⟩⟩,⟨⟨Z1036,Z4503,(R (R Z7665 u21 21) u85 85),Z1036⟩,⟨Z1845,Z5364,Z1845,Z1845⟩,⟨(R u48 Z2409 48),(R (R (R Z5981 u4 4) u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,(R (R (R Z6823 u4 4) u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z315,Z3574,(R (R Z7116 u21 21) u85 85),Z315⟩,⟨(R u122 Z1337 122),Z4846,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨Z2018,Z5512,Z2018,Z2018⟩,⟨Z2749,Z6280,Z2749,Z2749⟩⟩,⟨⟨Z627,Z3764,(R (R Z7335 u21 21) u85 85),Z627⟩,⟨(R Z1490 u21 21),Z5101,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2191,Z5694,Z2191,Z2191⟩,⟨(R u122 Z2986 122),(R (R (R Z6476 u21 21) u85 85) u118 118),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4047,(R Z7541 u118 118),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1648 96),Z5255,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2318,Z5811,Z2318,Z2318⟩,⟨Z3152,(R Z6732 u4 4),Z3152,Z3152⟩⟩,⟨⟨Z1138,Z4627,(R (R Z7687 u21 21) u85 85),Z1138⟩,⟨Z1870,Z5389,Z1870,Z1870⟩,⟨(R u48 Z2466 48),Z6052,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3384,(R Z6863 u4 4),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3437,Z6963,(R u67 (R u65 Z129 65) 67)⟩,⟨(R Z1200 u85 85),Z4733,(R Z7811 u118 118),(R Z1200 u85 85)⟩,⟨Z1911,Z5423,Z1911,Z1911⟩,⟨(R u113 Z2508 113),(R (R Z6124 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z380,Z3644,Z7156,Z380⟩,⟨Z1394,Z4920,Z1394,Z1394⟩,⟨(R u112 Z2058 112),Z5561,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2821,Z6360,Z2821,Z2821⟩⟩,⟨⟨Z676,Z3825,Z7421,Z676⟩,⟨(R u32 Z1534 32),Z5145,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2228,Z5725,Z2228,Z2228⟩,⟨(R (R Z3023 u51 51) u57 57),Z6556,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z958 u51 51),Z4231,(R (R Z7633 u21 21) u85 85),(R Z958 u51 51)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5289,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2349 48),Z5853,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3233,(R (R Z6762 u4 4) u74 74),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3491,Z7009,(R u1 Z205 1)⟩,⟨(R u96 Z1238 96),Z4765,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1948,Z5457,Z1948,Z1948⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6172 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z512,Z3672,(R (R (R Z7227 u21 21) u74 74) u85 85),Z512⟩,⟨Z1412,Z5056,Z1412,Z1412⟩,⟨Z2110,Z5618,Z2110,Z2110⟩,⟨Z2865,Z6424,Z2865,Z2865⟩⟩,⟨⟨Z736,Z3862,Z7449,Z736⟩,⟨(R u32 Z1576 32),Z5182,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2253 48),Z5751,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3078 u58 58),Z6608,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z1015 u4 4),Z4383,(R (R Z7651 u21 21) u85 85),(R Z1015 u4 4)⟩,⟨(R u67 Z1800 67),Z5330,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2387 112),Z5872,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z6806 u4 4) u21 21) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3540,Z7084,Z289⟩,⟨(R (R Z1306 u73 73) u81 81),Z4807,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1991,Z5487,Z1991,Z1991⟩,⟨(R u49 Z2686 49),Z6244,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z565,Z3722,(R (R Z7295 u21 21) u85 85),Z565⟩,⟨(R u96 Z1451 96),Z5072,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2157 u58 58),Z5659,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u113 Z2936 113),(R (R Z6462 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z772,Z3882,(R (R (R Z7507 u21 21) u85 85) u118 118),Z772⟩,⟨(R u96 Z1608 96),Z5221,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2302,Z5786,Z2302,Z2302⟩,⟨(R Z3128 u57 57),Z6672,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z1040,Z4535,(R (R Z7669 u21 21) u85 85),Z1040⟩,⟨Z1850,Z5373,Z1850,Z1850⟩,⟨(R u112 Z2429 112),(R Z5992 u4 4),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3326,(R (R (R Z6828 u4 4) u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3594,(R Z7123 u118 118),(R Z323 u3 3)⟩,⟨(R u122 Z1351 122),Z4854,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2025,Z5524,Z2025,Z2025⟩,⟨(R Z2756 u50 50),(R (R Z6301 u21 21) u85 85),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z634,Z3771,(R (R Z7339 u21 21) u85 85),Z634⟩,⟨Z1511,Z5107,Z1511,Z1511⟩,⟨Z2202,Z5701,Z2202,Z2202⟩,⟨(R u122 Z2990 122),(R (R Z6486 u21 21) u85 85),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z883,Z4123,(R Z7560 u118 118),Z883⟩,⟨(R u96 Z1652 96),Z5260,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2328,Z5815,Z2328,Z2328⟩,⟨Z3156,(R Z6739 u4 4),Z3156,Z3156⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z4643,Z7737,(R (R Z1146 u85 85) u118 118)⟩,⟨Z1875,Z5393,Z1875,Z1875⟩,⟨(R u112 Z2473 112),(R (R Z6056 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3395,(R Z6870 u4 4),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3445,(R (R Z6974 u21 21) u85 85),(R u67 Z173 67)⟩,⟨(R u32 Z1209 32),Z4751,Z7828,(R u32 Z1209 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5432,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2551 113),Z6136,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z401,Z3651,(R Z7163 u118 118),Z401⟩,⟨Z1400,Z4931,Z1400,Z1400⟩,⟨(R u112 Z2067 112),Z5574,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2828,Z6380,Z2828,Z2828⟩⟩,⟨⟨Z680,Z3830,(R (R Z7425 u21 21) u85 85),Z680⟩,⟨(R u96 Z1548 96),Z5157,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2235,Z5733,Z2235,Z2235⟩,⟨Z3035,Z6572,Z3035,Z3035⟩⟩,⟨⟨Z967,Z4259,(R (R Z7637 u21 21) u85 85),Z967⟩,⟨(R Z1759 u97 97),Z5303,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2359 48),Z5858,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3248,(R Z6772 u4 4),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z247,Z3500,(R Z7043 u74 74),Z247⟩,⟨(R u96 Z1245 96),Z4775,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1955,Z5462,Z1955,Z1955⟩,⟨Z2671,(R (R (R Z6187 u21 21) u74 74) u85 85),Z2671,Z2671⟩⟩,⟨⟨Z531,Z3684,(R (R (R Z7231 u21 21) u74 74) u85 85),Z531⟩,⟨(R u32 Z1420 32),Z5060,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5625,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2876,(R (R Z6449 u21 21) u85 85),Z2876,Z2876⟩⟩,⟨⟨Z740,Z3868,Z7485,Z740⟩,⟨(R u32 Z1580 32),Z5186,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2260 48),Z5760,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3087,Z6616,Z3087,Z3087⟩⟩,⟨⟨Z1019,Z4399,(R (R (R Z7655 u21 21) u85 85) u118 118),Z1019⟩,⟨Z1819,Z5337,Z1819,Z1819⟩,⟨Z2401,Z5914,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6811 u4 4),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3555,(R (R Z7107 u21 21) u85 85),(R (R Z296 u66 66) u69 69)⟩,⟨Z1313,Z4817,Z1313,Z1313⟩,⟨Z1998,Z5499,Z1998,Z1998⟩,⟨(R u49 Z2698 49),(R (R Z6248 u21 21) u85 85),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z591 u4 4),Z3739,Z7305,(R Z591 u4 4)⟩,⟨Z1472,Z5083,Z1472,Z1472⟩,⟨(R u122 Z2165 122),Z5669,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2975 122),(R (R Z6466 u21 21) u85 85),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨Z777,Z3886,Z7512,Z777⟩,⟨(R u32 Z1629 32),Z5231,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2308,Z5794,Z2308,Z2308⟩,⟨Z3133,(R Z6686 u118 118),Z3133,Z3133⟩⟩,⟨⟨Z1112,Z4559,(R (R Z7674 u21 21) u85 85),Z1112⟩,⟨Z1857,Z5378,Z1857,Z1857⟩,⟨(R u112 Z2433 112),(R Z6002 u4 4),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,(R Z6839 u4 4),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3615,Z7130,(R u67 Z333 67)⟩,⟨Z1363,Z4871,Z1363,Z1363⟩,⟨Z2029,Z5534,Z2029,Z2029⟩,⟨Z2789,Z6314,Z2789,Z2789⟩⟩,⟨⟨(R Z643 u9 9),Z3794,Z7364,(R Z643 u9 9)⟩,⟨(R Z1516 u85 85),Z5118,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2208,Z5706,Z2208,Z2208⟩,⟨(R u122 Z2994 122),(R (R Z6490 u21 21) u85 85),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4147,(R (R Z7569 u21 21) u85 85),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1656 96),Z5264,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2333,Z5824,Z2333,Z2333⟩,⟨Z3167,(R (R Z6743 u4 4) u118 118),Z3167,Z3167⟩⟩,⟨⟨Z1165,Z4683,(R Z7754 u118 118),Z1165⟩,⟨Z1885,Z5404,Z1885,Z1885⟩,⟨(R u112 Z2477 112),Z6066,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38635 ok38635)
