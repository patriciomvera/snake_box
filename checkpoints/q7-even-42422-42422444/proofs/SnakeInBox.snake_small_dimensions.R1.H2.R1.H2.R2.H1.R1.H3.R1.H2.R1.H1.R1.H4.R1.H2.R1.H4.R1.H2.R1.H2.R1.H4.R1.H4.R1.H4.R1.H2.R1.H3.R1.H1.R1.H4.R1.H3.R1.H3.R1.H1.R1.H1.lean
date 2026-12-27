import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s19927 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298086847040151207976) (lf 155653) (lf 155653)) (node (lf 8781505959783715651750) (lf 7453232293481722200100) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1098999269854716114) (lf 3514795)) (node (node (lf 43433863667727) (lf 115457848393736) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655849) (lf 9224444002425929318470) (lf 3825655849) (lf 3825655849)) (lf 1126021967331868874) (lf 3195211)) (node (node (lf 6107389981) (lf 8781541968785162420236) (lf 6107389981) (lf 6107389981)) (lf 1564849) (lf 16846250187) (lf 7822131135164449013776)) (node (node (lf 101716168319113) (lf 1359910) (lf 101716168319113) (lf 101716168319113)) (lf 1695823) (lf 9372063017957968363702) (lf 9372080980121890029592))) (node (node (node (lf 11208417415) (lf 9298113871936450363438) (lf 11208417415) (lf 11208417415)) (node (lf 11879686289) (lf 137449960325156) (lf 11879686289) (lf 11879686289)) (lf 135804116164807) (lf 3244315)) (node (node (lf 7600842271574514024582) (lf 9224137723566407106568) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8254873643) (lf 134156391448686) (lf 8254873643) (lf 8254873643)) (lf 14832738461) (lf 3539285)) (node (node (lf 2080563215) (lf 9224479999337111142412) (lf 2080563215) (lf 2080563215)) (lf 118211393167559) (lf 69826438094895) (lf 7600761203478323494936)) (node (node (lf 837765199746654346) (lf 137452242026566) (lf 837765199746654346) (lf 837765199746654346)) (lf 122609439694991) (lf 139105067032763) (lf 7896161312436369653788))) (node (node (node (lf 110511187435657) (lf 9298122893429356281928) (lf 110511187435657) (lf 110511187435657)) (node (lf 133053390684306) (lf 9224317884044176670758) (lf 133053390684306) (lf 133053390684306)) (lf 5973385289) (lf 3260711)) (node (node (lf 679955) (lf 9076870015751124008968) (lf 679955) (lf 679955)) (lf 8389107741) (lf 14967038111) (lf 3342703)) (node (node (lf 99517413531813) (lf 91268994875406) (lf 99517413531813) (lf 99517413531813)) (lf 14564270279) (lf 202317723467824) (lf 9150296712871999160344)) (node (node (lf 11611234445) (lf 137454926381166) (lf 11611234445) (lf 11611234445)) (lf 14027448525) (lf 16980549853) (lf 7379481342685233922078))) (node (node (node (lf 42332338626565) (lf 6272523563778688778248) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416639127) (lf 9076870034442821681194) (lf 12416639127) (lf 12416639127)) (lf 67626072694859) (lf 3359031)) (node (node (lf 7896026205551489900690) (lf 135249326424076) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 4228243487) (lf 16242262246) (lf 3391869)) (node (node (lf 127005875364007) (lf 115458787917846) (lf 127005875364007) (lf 127005875364007)) (lf 1053962173263995018) (lf 136905641074869) (lf 7896026202248525037592)) (node (node (lf 97318524510375) (lf 111060741341206) (lf 97318524510375) (lf 97318524510375)) (lf 120410953392339) (lf 1148555360443547838) (lf 9150512888952648220702)))) (node (node (node (node (lf 1204363) (lf 9298122875837170237480) (lf 1204363) (lf 1204363)) (node (lf 8781505959233624260750) (lf 7748398213060121411620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 65426781003847) (lf 3211529)) (node (node (lf 1216014783430770703) (lf 135249057988616) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8120639513) (lf 130855440597066) (lf 8120639513) (lf 8120639513)) (lf 6241820701) (lf 3342667)) (node (node (lf 6107389971) (lf 111060070252556) (lf 6107389971) (lf 6107389971)) (lf 104466222612656) (lf 16980517069) (lf 9297978747454954586128)) (node (node (lf 828759099802173576) (lf 108863060230186) (lf 828759099802173576) (lf 828759099802173576)) (lf 43435743043599) (lf 9372058511608756486326) (lf 7895918118056491204636))) (node (node (node (lf 1122313) (lf 9371909855430677545006) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 7453250308979743342630) (lf 16174686353) (lf 16174686353)) (lf 122609976533143) (lf 3391773)) (node (node (lf 44531361898505) (lf 8781541966586139164680) (lf 44531361898505) (lf 44531361898505)) (node (lf 12819325099) (lf 137455329034356) (lf 12819325099) (lf 12819325099)) (lf 6376087631) (lf 3318163)) (node (node (lf 104464276177038) (lf 111060204470286) (lf 104464276177038) (lf 104464276177038)) (lf 118210990497927) (lf 132507192058063) (lf 6346391613663047041048)) (node (node (lf 1053944579064422538) (lf 134153975529546) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 131405532684431) (lf 140204578660539) (lf 6346436652957855711262))) (node (node (node (lf 900803498022609030) (lf 9371927887421373104206) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12416622757) (lf 7453376411968333201450) (lf 12416622757) (lf 12416622757)) (lf 14564384969) (lf 3195179)) (node (node (lf 1237015) (lf 5534662810227242549260) (lf 1237015) (lf 1237015)) (lf 12685058221) (lf 729169) (lf 3277175)) (node (node (lf 12081004709) (lf 108861181181966) (lf 12081004709) (lf 12081004709)) (lf 14564270217) (lf 16577896691) (lf 9297915701458217795608)) (node (node (lf 103915460010125) (lf 6272631657866327261206) (lf 103915460010125) (lf 103915460010125)) (lf 14027432137) (lf 69827243728959) (lf 9371729702649489375262))) (node (node (node (lf 112711552835723) (lf 76974940848136) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819292327) (lf 9002920943954426413126) (lf 12819292327) (lf 12819292327)) (lf 104576584825608357357961290) (lf 3350935)) (node (node (lf 1253401) (lf 82472767504396) (lf 1253401) (lf 1253401)) (lf 12819325103) (lf 16040911015) (lf 3539325)) (node (node (lf 1035927981531660455) (lf 137449020801046) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14027432139) (lf 1117027414004367540) (lf 7896134288639582126104)) (node (node (lf 131403519221927) (lf 9224281846451064619030) (lf 131403519221927) (lf 131403519221927)) (lf 1089990970819895442) (lf 3219847) (lf 9298122870339612098590)))) (node (node (node (node (lf 2483134469) (lf 9297978762848117375020) (lf 2483134469) (lf 2483134469)) (node (lf 7583703087) (lf 7748524313849688014884) (lf 7583703087) (lf 7583703087)) (lf 103367511432038939215052822) (lf 3457297)) (node (node (lf 96217938911371) (lf 82472499068936) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711622839) (lf 9003083075740035301450) (lf 16711622839) (lf 16711622839)) (lf 14832853205) (lf 3227987)) (node (node (lf 1286173) (lf 115458116829196) (lf 1286173) (lf 1286173)) (lf 1736904) (lf 138554573144268) (lf 9298059812248247402512)) (node (node (lf 1342104577880981547) (lf 130853293113386) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 131405666967755) (lf 136905708208312) (lf 7822203199355556839452))) (node (node (node (lf 40133852209157) (lf 7822347328837284118582) (lf 40133852209157) (lf 40133852209157)) (node (lf 12550840467) (lf 108862791794726) (lf 12550840467) (lf 12550840467)) (lf 9076798002144061571222) (lf 3359007)) (node (node (lf 114908697059465) (lf 111059801817096) (lf 114908697059465) (lf 114908697059465)) (lf 1126004373065261226) (lf 6375989279) (lf 3490145)) (node (node (lf 999903581552427150) (lf 134149948997646) (lf 999903581552427150) (lf 999903581552427150)) (lf 1035945575865450695) (lf 140203773452463) (lf 6862900447727854010392)) (node (node (lf 24741897609229) (lf 130855977467986) (lf 24741897609229) (lf 24741897609229)) (lf 8781587041621250719886) (lf 9372076526007534436538) (lf 6862945487022662680606))) (node (node (node (lf 9597722763) (lf 9372026969911710318676) (lf 9597722763) (lf 9597722763)) (node (lf 16443154597) (lf 9224263843047671382058) (lf 16443154597) (lf 16443154597)) (lf 16711885013) (lf 3326251)) (node (node (lf 47830836371475) (lf 91268860657676) (lf 47830836371475) (lf 47830836371475)) (lf 16980091053) (lf 1827025) (lf 3539321)) (node (node (lf 161631296618535) (lf 134149948997646) (lf 161631296618535) (lf 161631296618535)) (lf 181424653697099) (lf 16846348531) (lf 7600842268271616311320)) (node (node (lf 6936768500368374268044) (lf 91269531746326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14027399313) (lf 140204578889967) (lf 9297978755151535980574))) (node (node (node (lf 918820095555379338) (lf 78074452492296) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16577388711) (lf 9076743949046417866822) (lf 16577388711) (lf 16577388711)) (lf 122610245066955) (lf 3522881)) (node (node (lf 101165338640520) (lf 7305676342096147333132) (lf 101165338640520) (lf 101165338640520)) (lf 12819292319) (lf 1108016365720617126) (lf 3441023)) (node (node (lf 1384489) (lf 111061680865316) (lf 1384489) (lf 1384489)) (lf 13758980237) (lf 1684412239320891446) (lf 9371873814539030609944)) (node (node (lf 131403384971431) (lf 135249997512726) (lf 131403384971431) (lf 131403384971431)) (lf 12544308438262711230546) (lf 3285391) (lf 9372080983420424912926)))) (node (node (node (node (lf 13355786375) (lf 7822347324439237607470) (lf 13355786375) (lf 13355786375)) (node (lf 11879702697) (lf 8781596025174830497828) (lf 11879702697) (lf 11879702697)) (lf 119311441649815) (lf 3375385)) (node (node (lf 7600770206283894702214) (lf 7453250292487068925960) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416524441) (lf 134154512400466) (lf 12416524441) (lf 12416524441)) (lf 14832804045) (lf 3375445)) (node (node (lf 14765490333) (lf 134149814779916) (lf 14765490333) (lf 14765490333)) (lf 1468220762757857351) (lf 138554572898476) (lf 9372080975723843518480)) (node (node (lf 102816082665643) (lf 115462009143366) (lf 102816082665643) (lf 102816082665643)) (lf 131405666967695) (lf 1702429936701104218) (lf 9297978754052024352796))) (node (node (node (lf 9740205152083120300036) (lf 9371900852629469298742) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16308986003) (lf 111061815083046) (lf 16308986003) (lf 16308986003)) (lf 1777753) (lf 3178789)) (node (node (lf 936845489248239752) (lf 130851011411976) (lf 936845489248239752) (lf 936845489248239752)) (lf 4094074909) (lf 17114587355) (lf 3244399)) (node (node (lf 2751766533) (lf 82472901722126) (lf 2751766533) (lf 2751766533)) (lf 1035945575865442438) (lf 9372026984762365821102) (lf 7822131139562495524888)) (node (node (lf 11879686315) (lf 1998964) (lf 11879686315) (lf 11879686315)) (lf 5436465225) (lf 1711436585662906428) (lf 7895963155152276619294))) (node (node (node (lf 13624270987) (lf 9372081028500401651824) (lf 13624270987) (lf 13624270987)) (node (lf 34638307581975) (lf 130853293113386) (lf 34638307581975) (lf 34638307581975)) (lf 16711884953) (lf 3506477)) (node (node (lf 10256777044239291965458) (lf 115458116829196) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 4228341815) (lf 122060556402896) (lf 3277179)) (node (node (lf 127005338443943) (lf 91269531746326) (lf 127005338443943) (lf 127005338443943)) (lf 129207314800843) (lf 2056435) (lf 8855220865286147522584)) (node (node (lf 61026049810447) (lf 108861718052886) (lf 61026049810447) (lf 61026049810447)) (lf 12470404365078758055954) (lf 140204578824383) (lf 7527172388865490616350))) (node (node (node (lf 1171471) (lf 91268592222216) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 135253218738246) (lf 135801968320663) (lf 135801968320663)) (lf 999920078253867210) (lf 3260743)) (node (node (lf 118759605084296) (lf 8781415867995595816972) (lf 118759605084296) (lf 118759605084296)) (lf 17114325151) (lf 1925291) (lf 6420151563962208682000)) (node (node (lf 92919941079177) (lf 137449960325156) (lf 92919941079177) (lf 92919941079177)) (lf 14027432077) (lf 136905775440055) (lf 8855401009271242670104)) (node (node (lf 105015105872015) (lf 9224443976037650251798) (lf 105015105872015) (lf 105015105872015)) (lf 134705007206611) (lf 3350935) (lf 7896026211044618059816))))) (node (node (node (node (node (lf 17314234372) (lf 9371873823335123632168) (lf 17314234372) (lf 17314234372)) (node (lf 8781442908838841073806) (lf 7748380198661611896868) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1761367) (lf 3547567)) (node (node (lf 1215997190170869775) (lf 1114120) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 3825655833) (lf 9224480031222948347974) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3244363)) (node (node (lf 3959676947) (lf 9076689873965052117004) (lf 3959676947) (lf 3959676947)) (lf 1548473) (lf 16846250155) (lf 7895918111459421437968)) (node (node (lf 828759099802173604) (lf 130853024677926) (lf 828759099802173604) (lf 828759099802173604)) (lf 44535523106831) (lf 9372063017957968232630) (lf 6715326497336932417564))) (node (node (node (lf 13355901063) (lf 9371900848231422787630) (lf 13355901063) (lf 13355901063)) (node (lf 16174686381) (lf 9076870031144286797860) (lf 16174686381) (lf 16174686381)) (lf 118211661586583) (lf 3277083)) (node (node (lf 1187857) (lf 7453376393276635529224) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025091626) (lf 135255903092846) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 16980353181) (lf 3359063)) (node (node (lf 10551960982613777367054) (lf 82472901722126) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 127007486189767) (lf 1648379043718479918) (lf 7895909108658213191704)) (node (node (lf 1053944579064430763) (lf 115462277578826) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 131405532717199) (lf 140204578857179) (lf 9371900838335818137628))) (node (node (node (lf 110512261177481) (lf 7896161339924160348238) (lf 110512261177481) (lf 110512261177481)) (node (lf 133053390700690) (lf 130853024677926) (lf 133053390700690) (lf 133053390700690)) (lf 5973385241) (lf 3309863)) (node (node (lf 1237139) (lf 9224443968341068857352) (lf 1237139) (lf 1237139)) (lf 12685107381) (lf 17114587343) (lf 3506545)) (node (node (lf 98967590600869) (lf 8781397854696597929998) (lf 98967590600869) (lf 98967590600869)) (lf 13490512009) (lf 16175194321) (lf 9297870665461944008728)) (node (node (lf 97318390243469) (lf 135256305746036) (lf 97318390243469) (lf 97318390243469)) (lf 14027448521) (lf 1139548161054572732) (lf 7527055295275178770462))) (node (node (node (lf 24740957921293) (lf 7305541231908302716936) (lf 24740957921293) (lf 24740957921293)) (node (lf 16577405111) (lf 7748542346939895201862) (lf 16577405111) (lf 16577405111)) (lf 6107586635) (lf 3424567)) (node (node (lf 7896026202252887867526) (lf 137448349712396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8523341871) (lf 958501) (lf 3416479)) (node (node (lf 127005338427527) (lf 1228822) (lf 127005338427527) (lf 127005338427527)) (lf 1053962173398212746) (lf 139104664330421) (lf 8855256894083166552088)) (node (node (lf 97318524510351) (lf 8781559988681230073878) (lf 97318524510351) (lf 97318524510351)) (lf 1089990970954121427) (lf 1148555359906676926) (lf 9298086841542593069086)))) (node (node (node (node (lf 9799024774) (lf 9371909852132142661672) (lf 9799024774) (lf 9799024774)) (node (lf 1450033) (lf 93469494558756) (lf 1450033) (lf 1450033)) (lf 47834326425623) (lf 3211535)) (node (node (lf 96216999387275) (lf 137448081276936) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639157) (lf 134153975529546) (lf 12416639157) (lf 12416639157)) (lf 8389369933) (lf 3490125)) (node (node (lf 1270046982769180690) (lf 8781559983183671934988) (lf 1270046982769180690) (lf 1270046982769180690)) (lf 14295867593) (lf 16980517037) (lf 7600959357463881646096)) (node (node (lf 828759099802157192) (lf 111062083518506) (lf 828759099802157192) (lf 828759099802157192)) (lf 61028197556239) (lf 1693419988130136120) (lf 9297870667660967264284))) (node (node (node (lf 13745036271621) (lf 9372026949020989390894) (lf 13745036271621) (lf 13745036271621)) (node (lf 12550856885) (lf 8781415882289246978086) (lf 12550856885) (lf 12550856885)) (lf 135804653068439) (lf 3473693)) (node (node (lf 10035389090457605734408) (lf 9076689871766028861448) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16845889723) (lf 137455463252086) (lf 16845889723) (lf 16845889723)) (lf 6376054863) (lf 3375457)) (node (node (lf 122056462221454) (lf 115458251046926) (lf 122056462221454) (lf 122056462221454)) (lf 127007083520135) (lf 132507192058031) (lf 6420178589958019465240)) (node (node (lf 1417261) (lf 135253487173706) (lf 1417261) (lf 1417261)) (lf 131406606491791) (lf 9372081034555501134042) (lf 6420223629252828135454))) (node (node (node (lf 900812294115631238) (lf 9372081009808703979598) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443187381) (lf 108863060230186) (lf 16443187381) (lf 16443187381)) (lf 16711885015) (lf 3244331)) (node (node (lf 30238650343447) (lf 78074720927756) (lf 30238650343447) (lf 30238650343447)) (lf 12685058205) (lf 1585318752055656528) (lf 3309943)) (node (node (lf 1368103) (lf 111060204470286) (lf 1368103) (lf 1368103)) (lf 972891882211819656) (lf 16846332147) (lf 9371702677753190219800)) (node (node (lf 12684992677) (lf 90170020102166) (lf 12684992677) (lf 12684992677)) (lf 16174948557) (lf 14093884496544902398014) (lf 7379517371482252951582))) (node (node (node (lf 112711552868493) (lf 8781280757807751200776) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292311) (lf 9076707920249398837318) (lf 12819292311) (lf 12819292311)) (lf 121510733439179) (lf 3375425)) (node (node (lf 1261056277933662230) (lf 8781325796003048243212) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 12819325087) (lf 16577781959) (lf 3359103)) (node (node (lf 1035923583082487942) (lf 91270471270436) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14027432139) (lf 1135041812513849524) (lf 8043708241229526974488)) (node (node (lf 131403519221903) (lf 8781596017478249103382) (lf 131403519221903) (lf 131403519221903)) (lf 1089990970954113170) (lf 3227907) (lf 9371909846634584522782)))) (node (node (node (node (lf 9597689991) (lf 7896161321232462676012) (lf 9597689991) (lf 9597689991)) (node (lf 3288702993) (lf 111061680865316) (lf 3288702993) (lf 3288702993)) (lf 119311441748167) (lf 3211543)) (node (node (lf 113810124955787) (lf 9076473698983914684424) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622761) (lf 9076870052035007725642) (lf 12416622761) (lf 12416622761)) (lf 14832853197) (lf 3277139)) (node (node (lf 1279072875734867980) (lf 8781596011980690964492) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1736908) (lf 138554573144236) (lf 7822347307946563190800)) (node (node (lf 163830319906859) (lf 135251339690026) (lf 163830319906859) (lf 163830319906859)) (lf 114912858300559) (lf 136905573990584) (lf 9297942725255005323292))) (node (node (node (lf 40134925950981) (lf 9298086854736732602422) (lf 40134925950981) (lf 40134925950981)) (node (lf 16308936851) (lf 8781541983078813581350) (lf 16308936851) (lf 16308936851)) (lf 9076770979996205891734) (lf 3440927)) (node (node (lf 936828446616682632) (lf 8781559980984648679432) (lf 936828446616682632) (lf 936828446616682632)) (lf 1548349) (lf 8523603999) (lf 3514795)) (node (node (lf 1351717) (lf 135249460641806) (lf 1351717) (lf 1351717)) (lf 963883583378350214) (lf 9372026984762366017742) (lf 7379409281792660979736)) (node (node (lf 90671650296583557193433100) (lf 135254024044626) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 8781650092566125297806) (lf 2072701) (lf 7379454321087469649950))) (node (node (node (lf 11476770955) (lf 9372081013107238862932) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675520925860) (lf 111062083518506) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14564368537) (lf 3391789)) (node (node (lf 47832447049751) (lf 93467883945996) (lf 47832447049751) (lf 47832447049751)) (lf 16980091037) (lf 1810649) (lf 3187075)) (node (node (lf 161631833489447) (lf 135249460641806) (lf 161631833489447) (lf 161631833489447)) (lf 181425459003467) (lf 16577880275) (lf 7822203197156533583896)) (node (node (lf 1433647) (lf 93468555034646) (lf 1433647) (lf 1433647)) (lf 16174948497) (lf 140204578889951) (lf 9371765731446508404766))) (node (node (node (lf 918828891648401546) (lf 78074452492296) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16577388695) (lf 9224317901636362715206) (lf 16577388695) (lf 16577388695)) (lf 138003676356819) (lf 3547567)) (node (node (lf 118757524684936) (lf 7453250294686092181516) (lf 118757524684936) (lf 118757524684936)) (lf 17114325175) (lf 1958123) (lf 3506559)) (node (node (lf 22542605918217) (lf 115459727441956) (lf 22542605918217) (lf 22542605918217)) (lf 14832738507) (lf 1684415537855774774) (lf 7896161310237346398232)) (node (node (lf 105015105904783) (lf 137449020801046) (lf 105015105904783) (lf 105015105904783)) (lf 1531287651155116117) (lf 3293443) (lf 7822203205952626606120)))) (node (node (node (node (lf 10134610055) (lf 9298086850338686091310) (lf 10134610055) (lf 10134610055)) (node (lf 11879702673) (lf 9224317882944665042980) (lf 11879702673) (lf 11879702673)) (lf 122609976631495) (lf 3408153)) (node (node (lf 7600842263877932630150) (lf 93467615510536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622825) (lf 135254024044626) (lf 16711622825) (lf 16711622825)) (lf 16980353237) (lf 3391829)) (node (node (lf 120958896808076) (lf 135249326424076) (lf 120958896808076) (lf 120958896808076)) (lf 179225630408775) (lf 1957999) (lf 5829873772398985314328)) (node (node (lf 102815948431499) (lf 1622086) (lf 102815948431499) (lf 102815948431499)) (lf 122609439695047) (lf 1702428837122097210) (lf 9371765730346996776988))) (node (node (node (lf 9740205152083657170948) (lf 9372026953419035902006) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 102266796671122) (lf 8781559997477323096102) (lf 102266796671122) (lf 102266796671122)) (lf 5973401685) (lf 3162407)) (node (node (lf 1204243) (lf 134149546344456) (lf 1204243) (lf 1204243)) (lf 8389107765) (lf 14967070879) (lf 3260783)) (node (node (lf 3020201989) (lf 90169483231246) (lf 3020201989) (lf 3020201989)) (lf 1646665) (lf 9372026984762097385646) (lf 7895918115857467949080)) (node (node (lf 103915460059301) (lf 2015350) (lf 103915460059301) (lf 103915460059301)) (lf 7583965263) (lf 16980599029) (lf 9297915704756752678942))) (node (node (node (lf 13624500363) (lf 76974940848136) (lf 13624500363) (lf 13624500363)) (node (lf 65424633159703) (lf 134151828045866) (lf 65424633159703) (lf 65424633159703)) (lf 1794139) (lf 3522863)) (node (node (lf 118209782210711) (lf 1146892) (lf 118209782210711) (lf 118209782210711)) (lf 4228309039) (lf 1925351) (lf 3309947)) (node (node (lf 127005875314855) (lf 93468555034646) (lf 127005875314855) (lf 127005875314855)) (lf 1053962173398221003) (lf 1990867) (lf 7379517368183718068248)) (node (node (lf 34637770711055) (lf 9002902903167637831702) (lf 34637770711055) (lf 34637770711055)) (lf 1522263958689046546) (lf 140203773386943) (lf 7822347315643144585246))) (node (node (node (lf 25840603766799) (lf 93467615510536) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651826838) (lf 137452242026566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1126021967399051474) (lf 3293511)) (node (node (lf 2080612371) (lf 9076563773175485513740) (lf 2080612371) (lf 2080612371)) (lf 1441185969646010416) (lf 16846282987) (lf 7600743184681767469072)) (node (node (lf 97318121824393) (lf 93469628776486) (lf 97318121824393) (lf 97318121824393)) (lf 1810637) (lf 140204310323383) (lf 9298122867041077215256)) (node (node (lf 131404458746023) (lf 9076897045045469675542) (lf 131404458746023) (lf 131404458746023)) (lf 16443416787) (lf 3416479) (lf 9297978760649094119464))))) (node (node (node (node (node (lf 1138823) (lf 7896161319033439420456) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651726) (lf 7305676355290286866468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 48934106587159) (lf 3383707)) (node (node (lf 1216014782356914191) (lf 130851011411976) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8120639541) (lf 115462277578826) (lf 8120639541) (lf 8120639541)) (lf 6241869853) (lf 3260747)) (node (node (lf 6107160595) (lf 9224263826554996965388) (lf 6107160595) (lf 6107160595)) (lf 1548465) (lf 15772246187) (lf 7822203192758487072784)) (node (node (lf 792726454291169416) (lf 135251071254566) (lf 792726454291169416) (lf 792726454291169416)) (lf 52232104534087) (lf 9150697582724241866934) (lf 6862900449926877265948))) (node (node (node (lf 13356032135) (lf 8043744282121173909550) (lf 13356032135) (lf 13356032135)) (node (lf 11879653521) (lf 9224480012531250675748) (lf 11879653521) (lf 11879653521)) (lf 135804116164759) (lf 3293467)) (node (node (lf 9346855575561) (lf 7748524298456525225992) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107371) (lf 137454926381166) (lf 12685107371) (lf 12685107371)) (lf 1826911) (lf 3424599)) (node (node (lf 105014031999119) (lf 90169483231246) (lf 105014031999119) (lf 105014031999119)) (lf 113812943986823) (lf 1648386740299874350) (lf 9371648634557661675544)) (node (node (lf 1053937981860438154) (lf 1654858) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 131406606491847) (lf 140204578791643) (lf 9298122869240100470812))) (node (node (node (lf 110512261243017) (lf 9298122896727891165262) (lf 110512261243017) (lf 110512261243017)) (node (lf 1482805) (lf 134151559610406) (lf 1482805) (lf 1482805)) (lf 8120901657) (lf 3326247)) (node (node (lf 14161207443) (lf 9224479997138087886856) (lf 14161207443) (lf 14161207443)) (lf 12685107373) (lf 14966972575) (lf 3211639)) (node (node (lf 11544101029) (lf 93468018163726) (lf 11544101029) (lf 11544101029)) (lf 119310502125705) (lf 16175194289) (lf 6715371531134182948888)) (node (node (lf 11879686309) (lf 137455329034356) (lf 11879686309) (lf 11879686309)) (lf 16174948559) (lf 2089087) (lf 7822203200455068467230))) (node (node (node (lf 95117487743115) (lf 7453115184498247565320) (lf 95117487743115) (lf 95117487743115)) (node (lf 101717107859607) (lf 111063962566726) (lf 101717107859607) (lf 101717107859607)) (lf 8255135827) (lf 3522871)) (node (node (lf 7896026205551489900678) (lf 6272568601973985820684) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8523341855) (lf 16577847527) (lf 3441021)) (node (node (lf 127005875298439) (lf 130851950936086) (lf 127005875298439) (lf 127005875298439)) (lf 1679437) (lf 1135043461982863572) (lf 9297978751853001097240)) (node (node (lf 131403519221931) (lf 9002920917566147346454) (lf 131403519221931) (lf 131403519221931)) (lf 981902380739747986) (lf 1148553160883421374) (lf 9371873817837565493278)))) (node (node (node (node (lf 872488965) (lf 9372026945722454507560) (lf 872488965) (lf 872488965)) (node (lf 3288719405) (lf 8781415881189735350308) (lf 3288719405) (lf 3288719405)) (lf 65426781003799) (lf 3244303)) (node (node (lf 113809185431691) (lf 7305586267904576503816) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416639145) (lf 135253487173706) (lf 12416639145) (lf 12416639145)) (lf 6241755165) (lf 3359055)) (node (node (lf 1270064576834273298) (lf 9076707888363561631756) (lf 1270064576834273298) (lf 1270064576834273298)) (lf 14228750536) (lf 16174915757) (lf 7896107262643771342864)) (node (node (lf 1400875) (lf 115460130095146) (lf 1400875) (lf 1400875)) (lf 61028197523471) (lf 136905775554777) (lf 9371657643955939688476))) (node (node (node (lf 22541129293829) (lf 9372080992216517935150) (lf 22541129293829) (lf 22541129293829)) (node (lf 12282405011) (lf 9224137740059081523238) (lf 12282405011) (lf 12282405011)) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 79724190736521) (lf 9224263824355973709832) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610987) (lf 9224471046013926146158) (lf 138001528610987) (lf 138001528610987)) (lf 8523604055) (lf 3408225)) (node (node (lf 122058542669974) (lf 1163278) (lf 122058542669974) (lf 122058542669974)) (lf 127008023109831) (lf 132507191861423) (lf 6641539518842936737816)) (node (node (lf 26941055131685) (lf 137452510462026) (lf 26941055131685) (lf 26941055131685)) (lf 8781650092566125297862) (lf 9372081034555501134010) (lf 6641584558137745408030))) (node (node (node (lf 900812294652502150) (lf 9298122900026426048596) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12685058213) (lf 8781541985277836836906) (lf 12685058213) (lf 12685058213)) (lf 14564384921) (lf 3260715)) (node (node (lf 47830836387863) (lf 82472767504396) (lf 47830836387863) (lf 47830836387863)) (lf 16980091061) (lf 1827037) (lf 3375481)) (node (node (lf 30239724216359) (lf 115458251046926) (lf 30239724216359) (lf 30239724216359)) (lf 1663051) (lf 16443662547) (lf 7895981166252251250712)) (node (node (lf 11611185293) (lf 8781388851895389683734) (lf 11611185293) (lf 11611185293)) (lf 14027432081) (lf 14093884496544365527102) (lf 7600878300367170224158))) (node (node (node (lf 112711552966797) (lf 9076428662987640897544) (lf 112711552966797) (lf 112711552966797)) (node (lf 16577454263) (lf 9224281872839343685702) (lf 16577454263) (lf 16577454263)) (lf 138003542139091) (lf 3408193)) (node (node (lf 10330573028832560988168) (lf 9076473701182937939980) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 17114325179) (lf 16577781927) (lf 3383707)) (node (node (lf 1035927981128999046) (lf 93469494558756) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 14832738507) (lf 2023543) (lf 8855364980474223640600)) (node (node (lf 105015105904807) (lf 130851950936086) (lf 105015105904807) (lf 105015105904807)) (lf 1744981) (lf 3252619) (lf 9298239963929923944478)))) (node (node (node (node (lf 10134560903) (lf 9298122878036193493036) (lf 10134560903) (lf 10134560903)) (node (lf 7583703057) (lf 8781559996377811468324) (lf 7583703057) (lf 7583703057)) (lf 119311441748119) (lf 3227927)) (node (node (lf 113811198828687) (lf 8781388844198808289288) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622745) (lf 9224480033421971603530) (lf 12416622745) (lf 12416622745)) (lf 16980353243) (lf 3293523)) (node (node (lf 12617752716) (lf 9224317869750525509644) (lf 12617752716) (lf 12617752716)) (lf 1630279) (lf 131957100478636) (lf 9371900831738748370960)) (node (node (lf 163831125213227) (lf 137450362978346) (lf 163831125213227) (lf 163831125213227)) (lf 131405666967751) (lf 2056315) (lf 9371729701549977747484))) (node (node (node (lf 22541666230281) (lf 9371873831031705026614) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550856851) (lf 9224263840848648126502) (lf 12550856851) (lf 12550856851)) (lf 9076798002144061472918) (lf 3490079)) (node (node (lf 936845489248256140) (lf 9076707886164538376200) (lf 936845489248256140) (lf 936845489248256140)) (lf 4094124085) (lf 14967070935) (lf 3539297)) (node (node (lf 24741763391493) (lf 137448483930126) (lf 24741763391493) (lf 24741763391493)) (lf 1035941177416278150) (lf 9372026984762366017710) (lf 7526983234382605828120)) (node (node (lf 11068316686594672459788) (lf 137453047332946) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 8781650092566125265038) (lf 1711436586065756252) (lf 7527028273677414498334))) (node (node (node (lf 13624254603) (lf 9371927891819419615318) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 8781559999676346351658) (lf 1499191) (lf 1499191)) (lf 16711885001) (lf 3440941)) (node (node (lf 10256632915856673923090) (lf 108861046964236) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 9298010295745849426076) (lf 1810641) (lf 3219847)) (node (node (lf 161631833538599) (lf 137448483930126) (lf 161631833538599) (lf 161631833538599)) (lf 181425459019851) (lf 2023667) (lf 7895990173451506008088)) (node (node (lf 25841409253391) (lf 7453376400973216923670) (lf 25841409253391) (lf 25841409253391)) (lf 1728595) (lf 140204578889919) (lf 7600896314765679738910))) (node (node (node (lf 918828892453707914) (lf 82472499068936) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015642742935) (lf 130855172161606) (lf 105015642742935) (lf 105015642742935)) (lf 138003676356811) (lf 3211591)) (node (node (lf 118759605084310) (lf 7748398199865981878284) (lf 118759605084310) (lf 118759605084310)) (lf 12819226783) (lf 2056427) (lf 3539327)) (node (node (lf 97318121824421) (lf 1343524) (lf 97318121824421) (lf 97318121824421)) (lf 13758980237) (lf 140204444672231) (lf 9371900836136794882072)) (node (node (lf 131404458746027) (lf 9003083047152732979222) (lf 131404458746027) (lf 131404458746027)) (lf 14564368595) (lf 3318163) (lf 9297942731852075089960)))) (node (node (node (node (lf 11208351879) (lf 9371873826633658515502) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 130852890460196) (lf 16174686383) (lf 16174686383)) (lf 135804653068499) (lf 3424537)) (node (node (lf 7600842271574581174410) (lf 8781415865796572561416) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16711622809) (lf 137453047332946) (lf 16711622809) (lf 16711622809)) (lf 14832803997) (lf 3424597)) (node (node (lf 120958896808076) (lf 9076870017950147264524) (lf 120958896808076) (lf 120958896808076)) (lf 179226167279687) (lf 69826572574767) (lf 6420169582758764707864)) (node (node (lf 102816082649227) (lf 130855172161606) (lf 102816082649227) (lf 102816082649227)) (lf 131405532717255) (lf 1702429936633724986) (lf 7600896313666168111132))) (node (node (node (lf 92918464454791) (lf 8043744288718243676218) (lf 92918464454791) (lf 92918464454791)) (node (lf 133053390700724) (lf 9224281855247157641254) (lf 133053390700724) (lf 133053390700724)) (lf 5973401673) (lf 3211559)) (node (node (lf 188435) (lf 135249057988616) (lf 188435) (lf 188435)) (lf 4094009373) (lf 14967038159) (lf 3285391)) (node (node (lf 3557072901) (lf 7305658328797149446158) (lf 3557072901) (lf 3557072901)) (lf 1477229061658451976) (lf 9372022478413690945710) (lf 8043492068447412797464)) (node (node (lf 95119232770189) (lf 2048122) (lf 95119232770189) (lf 95119232770189)) (lf 5436416017) (lf 16980599005) (lf 6420241643651337650206))) (node (node (node (lf 909820592747806859) (lf 5534653800828964536328) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104730989123407757334) (lf 135251339690026) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6241869907) (lf 3391797)) (node (node (lf 6715326495144419672198) (lf 130851279847436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228309023) (lf 1990887) (lf 3342715)) (node (node (lf 127004935774343) (lf 108861718052886) (lf 127004935774343) (lf 127004935774343)) (lf 981897982156300426) (lf 2007157) (lf 7600878297068635340824)) (node (node (lf 61026049777679) (lf 9076689879462610255894) (lf 61026049777679) (lf 61026049777679)) (lf 1522266157712302098) (lf 1148555360443678942) (lf 7896134291938117009438))) (node (node (node (lf 43432789811215) (lf 108860778528776) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515577) (lf 9003083073541012045894) (lf 1515577) (lf 1515577)) (lf 1126021967399051466) (lf 3342663)) (node (node (lf 3959660563) (lf 9224137725765430362124) (lf 3959660563) (lf 3959660563)) (lf 1564861) (lf 16040943819) (lf 7822104113566684741648)) (node (node (lf 101716168335497) (lf 111061815083046) (lf 101716168335497) (lf 101716168335497)) (lf 14832738445) (lf 140204310192311) (lf 9371909843336049639448)) (node (node (lf 131403384938639) (lf 9224470997635414523926) (lf 131403384938639) (lf 131403384938639)) (lf 16443449557) (lf 3449251) (lf 7527109343968265453608))))) (node (node (node (node (node (lf 1204359) (lf 9371900844932887904296) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 7453250307880231714852) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48934106488855) (lf 3178761)) (node (node (lf 1216014783430656015) (lf 134149546344456) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3825541145) (lf 9224317903835385970762) (lf 3825541145) (lf 3825541145)) (lf 8389369941) (lf 3293515)) (node (node (lf 6107389983) (lf 7748542315054057996300) (lf 6107389983) (lf 6107389983)) (lf 1515697) (lf 16980467885) (lf 7822239221555506102288)) (node (node (lf 828755251310133384) (lf 137450094542886) (lf 828755251310133384) (lf 828755251310133384)) (lf 61028197556295) (lf 9372063017957162926262) (lf 7600770212876601507868))) (node (node (node (lf 7305658333200028598407) (lf 9298122879135705120814) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174686377) (lf 7305676356389798494246) (lf 16174686377) (lf 16174686377)) (lf 135804653068487) (lf 3326235)) (node (node (lf 26939175854089) (lf 108860778528776) (lf 26939175854089) (lf 26939175854089)) (node (lf 16845873339) (lf 135256305746036) (lf 16845873339) (lf 16845873339)) (lf 6376087639) (lf 3359067)) (node (node (lf 122606218043535) (lf 93468018163726) (lf 122606218043535) (lf 122606218043535)) (lf 127008023060679) (lf 140203907735783) (lf 6198817661073102192664)) (node (node (lf 1053944578930204810) (lf 130855440597066) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 122609439662223) (lf 140204578791611) (lf 9372080982320913285148))) (node (node (node (lf 756688309946753158) (lf 9371909873022863589454) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1387141674337476644) (lf 137450094542886) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14564384981) (lf 3162411)) (node (node (lf 1728659) (lf 78074720927756) (lf 1728659) (lf 1728659)) (lf 12685107357) (lf 17114587295) (lf 3252619)) (node (node (lf 12080971941) (lf 9076563774274997141518) (lf 12080971941) (lf 12080971941)) (lf 14027399305) (lf 132507124760752) (lf 7895963151853741735960)) (node (node (lf 11879686285) (lf 137455463252086) (lf 11879686285) (lf 11879686285)) (lf 14027448465) (lf 69827243729007) (lf 7895990176750040891422))) (node (node (node (lf 112709673787531) (lf 7748263089678137262088) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669479) (lf 8781560015069509140550) (lf 135802102669479) (lf 135802102669479)) (lf 8255135819) (lf 3359035)) (node (node (lf 7896026205551422750854) (lf 7305586270103599759372) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819325111) (lf 16040911047) (lf 3506557)) (node (node (lf 819750800968704134) (lf 135249997512726) (lf 819750800968704134) (lf 819750800968704134)) (lf 1495245659191222284) (lf 1135043461982863540) (lf 7600896311467144855576)) (node (node (lf 97318524477583) (lf 9076707893861119770646) (lf 97318524477583) (lf 97318524477583)) (lf 1089988771796639890) (lf 3195139) (lf 7896161313535881281566)))) (node (node (node (node (lf 2483101701) (lf 9372080988917983051816) (lf 2483101701) (lf 2483101701)) (node (lf 3288719401) (lf 7453376408669798318116) (lf 3288719401) (lf 3288719401)) (lf 65426780905495) (lf 3293455)) (node (node (lf 113809185431687) (lf 7453160220494521352200) (lf 113809185431687) (lf 113809185431687)) (node (lf 12416639129) (lf 137452510462026) (lf 12416639129) (lf 12416639129)) (lf 8389369885) (lf 3195219)) (node (node (lf 1270064576834289682) (lf 9224281840953506480140) (lf 1270064576834289682) (lf 1270064576834289682)) (lf 1671368) (lf 16980222125) (lf 8855337954478412857360)) (node (node (lf 1342104577880981547) (lf 1392682) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 100949364644900102929465358) (lf 1121531563521802424) (lf 9371702679952213475356))) (node (node (node (lf 40133315338245) (lf 8043744285419708792884) (lf 40133315338245) (lf 40133315338245)) (node (lf 16308953269) (lf 7453376409769309945894) (lf 16308953269) (lf 16308953269)) (lf 8191327264458147414166) (lf 3522845)) (node (node (lf 114908697059469) (lf 7748542312855034740744) (lf 114908697059469) (lf 114908697059469)) (node (lf 16845856939) (lf 9224480053213180903534) (lf 16845856939) (lf 16845856939)) (lf 6376054815) (lf 3440993)) (node (node (lf 122058542669966) (lf 130851414065166) (lf 122058542669966) (lf 122058542669966)) (lf 127008023044231) (lf 140203773485263) (lf 6715326495137909162008)) (node (node (lf 33538124898341) (lf 1720402) (lf 33538124898341) (lf 33538124898341)) (lf 8191291231262545068174) (lf 9298289549712696230074) (lf 6715371534432717832222))) (node (node (node (lf 900812294652559497) (lf 9371909876321398472788) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443220149) (lf 9076689890457726533674) (lf 16443220149) (lf 16443220149)) (lf 14564368585) (lf 3309867)) (node (node (lf 47832447000599) (lf 90169349013516) (lf 47832447000599) (lf 47832447000599)) (lf 12684992669) (lf 1827033) (lf 3449251)) (node (node (lf 1324087980348211239) (lf 130851414065166) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 50033081294923) (lf 2007283) (lf 6862972505321892069400)) (node (node (lf 12684992653) (lf 6272640665065582018582) (lf 12684992653) (lf 12684992653)) (lf 16174948553) (lf 14093884494345342271550) (lf 7822239229252087496734))) (node (node (node (lf 774704907479523466) (lf 9224002615577585745928) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12282290327) (lf 115462009143366) (lf 12282290327) (lf 12282290327)) (lf 138003542139083) (lf 3440961)) (node (node (lf 1261056277933662216) (lf 90169349013516) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 12819292335) (lf 15503777959) (lf 3408255)) (node (node (lf 1035927981531652230) (lf 108862657576996) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1679563) (lf 69827109511223) (lf 9298086838244058185752)) (node (node (lf 96218744414351) (lf 134150485868566) (lf 96218744414351) (lf 96218744414351)) (lf 1531274456747122770) (lf 3260675) (lf 9372026940224896368670)))) (node (node (node (node (lf 11208302727) (lf 7822239238048180518958) (lf 11208302727) (lf 11208302727)) (node (lf 11879702701) (lf 9224281854147646013476) (lf 11879702701) (lf 11879702701)) (lf 135804250415303) (lf 3277079)) (node (node (lf 6420178585566483398790) (lf 91268592222216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16711622837) (lf 130855977467986) (lf 16711622837) (lf 16711622837)) (lf 14832853149) (lf 3342675)) (node (node (lf 14765236364) (lf 130851279847436) (lf 14765236364) (lf 14765236364)) (lf 47834058006599) (lf 138554170245292) (lf 9298122862643030704144)) (node (node (lf 163831125229611) (lf 111063962566726) (lf 163831125229611) (lf 163831125229611)) (lf 114912858267791) (lf 69827377979451) (lf 7896026204447548293148))) (node (node (node (lf 40134926082057) (lf 7896161326730020814902) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308953235) (lf 7748542329347709157414) (lf 16308953235) (lf 16308953235)) (lf 9076798001593970114710) (lf 3522847)) (node (node (lf 936845489248256136) (lf 9224281838754483224584) (lf 936845489248256136) (lf 936845489248256136)) (lf 4094124061) (lf 14967070927) (lf 3211631)) (node (node (lf 3020234789) (lf 6272568603073497448462) (lf 3020234789) (lf 3020234789)) (lf 1035945575462789254) (lf 8855513644349823500462) (lf 7600770210677578252312)) (node (node (lf 97318390292645) (lf 1949806) (lf 97318390292645) (lf 97318390292645)) (lf 8781650092016033906830) (lf 1711436586065559612) (lf 7822176178857304195102))) (node (node (node (lf 11476787339) (lf 9372081014206750490710) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 115460130095146) (lf 31339772698647) (lf 31339772698647)) (lf 14564270233) (lf 3457325)) (node (node (lf 10256777031044749778962) (lf 111060070252556) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1564735) (lf 1777873) (lf 3244411)) (node (node (lf 100617059377319) (lf 90170020102166) (lf 100617059377319) (lf 100617059377319)) (lf 120410416455883) (lf 16846315731) (lf 8043564126041450856472)) (node (node (lf 61026049810471) (lf 7748524306153106620438) (lf 61026049810471) (lf 61026049810471)) (lf 50033618231379) (lf 140204578824415) (lf 9371783745845017919518))) (node (node (node (lf 918828892453732493) (lf 90169080578056) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322663) (lf 134153707094086) (lf 135802505322663) (lf 135802505322663)) (lf 138003407855819) (lf 3227975)) (node (node (lf 972878684850667656) (lf 93467883945996) (lf 972878684850667656) (lf 972878684850667656)) (lf 17114325167) (lf 1925323) (lf 5829855753602429288464)) (node (node (lf 101716168335525) (lf 130852890460196) (lf 101716168335525) (lf 101716168335525)) (lf 1712333) (lf 136905775440087) (lf 8043744270026546003992)) (node (node (lf 131403384971407) (lf 9076870023447705403414) (lf 131403384971407) (lf 131403384971407)) (lf 14832804051) (lf 3326211) (lf 7822239234749645635624)))) (node (node (node (node (lf 13355835527) (lf 7896161322331974303790) (lf 13355835527) (lf 13355835527)) (node (lf 11879686313) (lf 135250937036836) (lf 11879686313) (lf 11879686313)) (lf 122609976631447) (lf 3195163)) (node (node (lf 7600842271574581174406) (lf 9076563770976462258184) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1531963) (lf 9003083080138081812562) (lf 1531963) (lf 1531963)) (lf 16980353229) (lf 3490133)) (node (node (lf 1302559) (lf 9224443970540092112908) (lf 1302559) (lf 1302559)) (lf 179226167328839) (lf 62129856700463) (lf 6715317487938654404632)) (node (node (lf 129205167055019) (lf 135253218738246) (lf 129205167055019) (lf 129205167055019)) (lf 113813078204559) (lf 140204713140411) (lf 9298086840443081441308))) (node (node (node (lf 92919001391241) (lf 7896161336625625464904) (lf 92919001391241) (lf 92919001391241)) (node (lf 133053122248850) (lf 115459861659686) (lf 133053122248850) (lf 133053122248850)) (lf 5973401625) (lf 3227943)) (node (node (lf 5570224147) (lf 137448081276936) (lf 5570224147) (lf 5570224147)) (lf 8389107757) (lf 17114587351) (lf 3309935)) (node (node (lf 10773132750418941878276) (lf 7453232281387094294542) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 14027399367) (lf 1974385) (lf 8855148807692109463576)) (node (node (lf 11611234469) (lf 135255903092846) (lf 11611234469) (lf 11611234469)) (lf 7583965201) (lf 16980598973) (lf 9297933719155262193694))) (node (node (node (lf 1155085) (lf 6124949611188743929864) (lf 1155085) (lf 1155085)) (node (lf 12416639143) (lf 137450362978346) (lf 12416639143) (lf 12416639143)) (lf 6376087635) (lf 3424565)) (node (node (lf 7895918115861830975622) (lf 134149814779916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 8523341879) (lf 1990891) (lf 3375485)) (node (node (lf 100617059360903) (lf 111060741341206) (lf 100617059360903) (lf 100617059360903)) (lf 1053955576194228362) (lf 139104664576213) (lf 7822239225953552613400)) (node (node (lf 91277957943850287122137102) (lf 9224263832052555104278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1522266157846519826) (lf 1148555360443678910) (lf 8043708244528061857822))) (node (node (node (lf 43433863553039) (lf 111059801817096) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825655861) (lf 9076870049835984470086) (lf 3825655861) (lf 3825655861)) (lf 1126020867820241098) (lf 3490121)) (node (node (lf 6107144211) (lf 108861046964236) (lf 6107144211) (lf 6107144211)) (lf 1564857) (lf 16040943787) (lf 7895891089861657165840)) (node (node (lf 97318121808009) (lf 115459861659686) (lf 97318121808009) (lf 97318121808009)) (lf 1679501) (lf 9372063017957968363734) (lf 9372026936926361485336)) (node (node (lf 131404458745999) (lf 6272640672762163413028) (lf 131404458745999) (lf 131404458745999)) (lf 16443482325) (lf 3482023) (lf 7822347321140702724136))))))
set_option maxRecDepth 524288 in
private def p19927 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac0548079001e00a40008243047e241c48f8a01140e065c32485e90c16184c04480d7070212a42018407141e24862778338923f0b0c12489ad01e20aac0948309028a0864395490782ca25c20aec4850202009c0888121019200ac01680a90146003c000806f00e206ac0ae818f0c9217a430586130112035c06a8255080612a422d800b06e2241c2318389123e15642ad8a41004a29ca48fc3eb048608fc48e8a03004a284248ec2c5038609240b189b4920f241c0b285550ab2156c54a840d150d05961218165047d241e5008025080e283a0b2c2c5038609244d6816385560c220aec36500f20dc4005890709ba25ec0b2816302ba090c3d5891585d604a2483c98b12f600943de838b07122cb452847bd81120d4436dc60b0daa1a02329caef0c791666341869084b31aa436d41db8112066e2568676804f076c016802b02422c9458c800d0336234c483865304b2009c0ee807f00b61ef4486890b09ca1662483c02f005a003458b88e10aaa241c27084ff0a0a237446b81dd07160d540a8891395721a02483c00d000213ac46a88fb88160c7457883de804f00a400680c9163200b40158121164a076c469819b029601e4329825903ba01fc3de800b004e23ec486891d0a0a23f627384e091f70034275859911e7141427047bd8002199e1aa8b290d020a7c2f482430c26095406a4259801a2c9412c86538aaa23822ccc90b054713fc270425980022c4c12a8243053e2b6a0cec4ff1691066e0ed802d005604845928b190192003422d819b08ca119c58b88d30cce052c03c800d00520674151800b0702009c1ce825903ba2cc22bec0890c7e12b6363860c84b324745a08912833b24345a089068337116c0ed802d005604845928b19029603240538079001a00a412c834d08c62c5c2568599033607744718b170ab2140c15785b116420904179828b04f615f42e883eb1225066e59280c9001a003c58982550ca62c84154819d033604a43de4599801a2c5c016802b164a052c06480290b320abc59d8b2103a60954589459992422d0448a44ad91f601745a088f484b300b40158121164a0034256859904b2199e02d88d684b30034016802b02422c9425686670b3209640e98b3a8ccf247c48789210c2f13f4302c5551691166647e88f911f623cc2ac8501169109660908259005a2cc212cc00d0702235c12c805b11a512b6016802b164a003400081dd02a218fc32085ed0be2183430b808901ae0e041c6840311ae0964002805b11f62ccc478425984b20a8e282836284b323f447982578a020d8a0edc02d005604845928b190222029c0518079166a074c0ee81db00fe199c50d82a3001a00045948355056e1a0434285e90be2184c36c80d701aa095c12c8b2f0c0a166437584ad0b9d0a8e015835500021a0434285e90be2184c31182a29437116c231846714360024029802d00562c940178001132a1564530831b0cf217c430b8b3c969313942704b3d81ae100c1f5898c943700b40158b250296032401780a3001e00a4037807106ca286c59e8b4786362d1633a8b438bd21a041a84a258ba213942c44a1b837a25cc59d8a1b144a2d062a9800b167e009a59dc50316752cfe21083ea967b2654530cb2d14c22622596c55909c213ec4c846678222003c59642a3821e035415b82a304b21bb43334b258002096c5924973818e25ca59dc2af03512ce627d84e0966b00b40908b31005a00ac0908b1304b62c6408880a3001e00041c08b2d07160e240a886410be2185c06b8403166e0014029837f00ee2cd45308338966f0dfc0384b35839a2812530c4e709d62982599c4eb06712cc6044860d0bda18fc0a84b2d966201bc03881c116592cc6029805513152b6e56d810e84b319ac12c4b2f891e0bec089866d0dc618a2329c2bd0366194c2fd866d04b12cb60e68375140d2cae0e681489653000408786230be21a141aa46d78d221a9e36386d688d30dfc03b44078816101c23484cb0d4e1bb43554adb95b6187a593c053037a01ba592c0d50c2e17c4320815284b3095c12c82fa9647155427046a38dda1a8a346c6ed0d192c8612185550ab2271a58fcad706a52c6658c802d1637075458d8192963b044c31585ff0cae06d258dcadb0c912c66090802b005a0754589825704b20af4007800d014e0bec33685fb0ca606d258bc0c711b1197632e85fb162b19b417d4b138002053c06a864116231af430b4b0f88ca2bca33dc6a90cf52c360ea81968bf317e43284b0b8c9e2c2600185f38bea17ca583c35515ae065a582c5f90c892c0e322831f160317e433e4aff8daa182a57ec4230046039a57dc3ed06252be618d833b061d2bde1ef8af595e20c7a579c409063e2acc578c67515df1b5434746838d8e1a0a576c55909c1191e1b883128c7318e43234aeb802a002a34ac6a90d292ba635e869295cf075c0c94ae583ba055231cc6d30c712b8e1a98ae180061a0c56fc6c70bd52b76056801300a2026a56dcab902a12b4e0288ad295b32b541aa4ad78c9e2b56354868695a7007c0054ad1870e2b3e1aa831f157e1a02566c42306712b2e061801b00152b260288ac78026002a562c05100152b0e55d81969583193c0cb4abf8daa19d2325c6c70c952af621183ea9577192455cc6d50c792ade1c3831e956b075c0cb4ab381820f7a558c4ed0b01) (ReplayFast.packedGroup 6 0x19b417d827f050a1cbc3a082770b2111a63b382c503761cc415088d28393043c348815d8d8e1882037c0290056032407b8121005e003c006802d00d2199c3938027014e072418084690316028c09080c901ee199c39387330222050403b806f0e520c2c0028055057a1ce424481130c5617fc32b81b305420572234c029005600b439383011656062a0e4c029005603dc01687270222028c00781c9120e11a416482c300de1cc402982a112d9241e3938111164e093448341c9805600b439380a3005207242348305031511a6184821f08d107260a4821f03920c22483c59505620c243988175054225ea3d9c2990f66115c079406980d21ff600688da8fb31ce42448b1c8f8713d428b47c1857a0c2c39a848d16391ef615582690f6b1564121476b8292062a3b3c24d02911d5e27a85148e9f087c164814103a1199e06480f08c9b0ae432645ed8aa21382080c50309c103de03c81290bda040407b42b7856e09f414a8299051e1eb43d7864d85b2185632e82468c1713bc27045f58592087c184415d86020324078812100f217b439387330e620f2417382e902ba01fc39b818902de13bc27483b081ef01e409582f5099e12ec26280f70eae01fc3b545f189ea13822f6c07902560bac17a84cf098a03dc3b3807f0e9d12163d882990e61070e012800a831f13ec47e415d8f82298439540698222028c0348053038201ba034c0270222048401580a300d20574004806f00e206ac0e68365000e003c000897312da25ac1b8897106a61a0434385e90bea184c32780d701aa064c205825503a625bc277816e82bb01a4090802b02ba15542ac855b0002271c4da840d01ae0f7c0b1caef0c2505760348027022204840158079000205740c781c3019200ac01680a3001e0004242825501aa184c2f4861f0c921a04087829f048217b414581ab0592064c4ff82690252058c184448581460004121829f021e188c2f8864d0d0a17b414f800f03561f620c7c15d00d2009c0888121005601e4000818f038701fc333418f819200ac0518001031e095406a86130bd2187c3248681021e0a7c120828b049a17b40d581c3032612144bd418f805a028c0008243047e0a7c48a8249021e188c2f88685031e17b603b84a986ca0d4a0c7c2c3038605043d5816585d20c220aec00f02ba17b402a897082c7085c10f87aa82bb009c088812100f2057400280550952074c0b187b50392070c0b2818e8953032401580290952052430a891f048512a600781c90386241c5078165853e12a4120415d814601bc0b2807080d3009c08880a3020201a40e9807f02ba001c00480c700de01c40d583650f7a182c26e8559046e05bc4c347bd88c624844c6460b86e225f44d6898b03b21ef44d3415d8f86118c0ae87c308c601a403f810108b6009c088812100f22474002860b00fe074c01580a3001e00044b681d90ffa095406a86130bd219243408a008ffb25dc4ca896a8c1704840888027020201a403f87c30056028c00087fd04aa035430985e90c921a043054a01832a0d440d5836500ed182e305807706ca0d42305c1ab0392070c0ca860b12f51ff603c81210222009c22d810100d201fc3e18463123a00140e980c9005600b405180290ffa01dc1b28a0112f62a1c0b34a0183a600040ec83510d0217a430980d708060fac4bf89b1132b13a40b7491d8146003c037807103560d9448e896d12430d4456b8194923b028c038836500de0324015802d005200043fe825501aa2d0c30947fd848608fc48a891c8f87044405187c30ab21ff402a89ac8ffb01c42ac837113591f0e03481d30202009c090800f0bda001402a818f0f6a28045038a1703b228543dec4fb09d213823dac1630c2b05240a2828b049a25f41348ada82c7090c11f82c3049225f44d6816302cd063e015800f000206ac483825501aa184c2f48649031e06ac0e481c3032a28a4305c25f090917b608880a3166d063e0ca8a0682cb07240e1816506e2063c254c28b12fa12161348308831f12a4120416586e20592034c4850202009c0888121014601a40038009018e01bc03881ab06ca063c231897f136a1ef41c589b1080f13ec2748aec831f048401580a900020dc44d1897d1316117c0c786490bd2182c309808901ae0e0420184071242265a254c37112fa26b40a382ab069f05dc18440698952118c034815d8ab2156c4da406989520574080802702420324015802d00f2003c00087b504aa035430986150bd217b4324860d01120d3c1c5819712f625b4034814502b62cb44ca406980d21f0c11581410ff91f0e1208147122a055c3e147b58952118c0ae80050202116c01381110242032401580a300f2003c121823f122a1ed403b8365162625b400081970f7a19241c0838b071217a430980d708060fac5018a19142213a419c4b13847e092412182c30002051454381970c9217a430980d708060fac4da816312fd2b6e0ba8308950f08fc1248243058625ec4ca816382ea058a3dac45b005e00ac016800f005206ac034891d0f6a0d3c044860b0bd219243ecc18f12d91ed63da87350fb20a4c530c45701ed2476124891d02820fa41f58727088e03da254c15d00aa04040908a0f095215644d64a1b85d20ac2507c02b0002095406a86130bd219240cb898a8953057402a8005090a040401381210192)) (q (ReplayFast.packedGroup 6 0x96c0aa4b1f8bf2064a58ec34306212c6619f8334962f07640c94b1387820c3a18cc38706312c060078b0895f707540aa4aef86220c3c223849909b1163e225858e95db0cec1f683108e6b0a7c39a4adf8ab2063a56dc1d503252b5e23180c114052b360b88144950f0a9c1204a6189f613a40da4a2989d207a40ba816a86fb0df41894a1988060e0419c4a1786aa166433f47c188c619fc2cc83528cab084432a46d583fa05aa367c1d302dd1af62ac80c30d6709bc12146b186a21ab619d8365061d04a609485e68d570d0c00c80488d53030c121467f88c62aca123c389063d029e12380a68ce7030c35845f5852617d232dc6730cb518be339862e8cd31acc33f46358d6618d2001c6690005189e33486268c4b1aa431246a58d9e1a9234ec6cf0d39198e36786628c471af431146098daa1822265c6ad099517de35584ca800717dc00145e78bce000a338c02315990bee02987c080db0b3c036402b85f6132c0158670942b0bec33986709423139c1d48a0f803e0ce2503c051015a01ca501c35307ba0d9457d4a01815a02624ffc355076f16641ef43b1881211845674209876e13441d8420384060c04104499580ae07bc00e80a08cc3015c33047418aae1382343c0210e8109662ce82590d0d1f0627c87c08bdf17bc001497d83de00740b7497b8ab625ce27c84e092db015c0d3492188ca0f7248fc46507bd15f62be81548c1f1aa4307491d88ca2aca2f5c5eb0005241e1b8835e8fb3005c00546c98d7a1b2236cc6bd0db11c0e03f80810e051f060e081a68f670c7c3d8cabf0c911b1e06085868a4b149418f46b98d8e1ae23d6cae106a91ea62318af28ed7119c1aa45f3800617cc32145258cee171c36386b90a4906560d881948e8309bc073473d88161cc236ec59d0dae0f7a328c6510b3a19a436e473584aa090a398c31f0ceb000c33a86d50bcd04a636a81288e5f171c29246b78daa1ada396c403063d1cae23383528e531b5419d867506351bb61b7835a8c7b1b54121863d0dd709540aa46e3963e0652370c0c107b91b4e05e81210c1b02240018adf0c19157e2af84e08d8b088405a46bf8a460d4456a86be8d6b12e42f2419195760642358c26b04860bac06e46af8792124c26c469f87a202d234dc5630d27126c2e1468b81ce038400a829501f119be06383ea8b6f0b042db466d889212f4335c3c309b1199e279853c8c53132c314812282270af403181128c23132c30880ea8ccb01541ae4485890a054a330c1ef035118c6029800a8c030b0424786010c61197e1a1830e8cbb152427046598686013231bc4ef0be1180e30186368c5b0a840ca453389ce14ca300c62d0c021b9c2dc4657818e002a30ec6cf0c39195633782fa8c9b180434f46458c06199231dc6ed0cc1150602c85408c630b0408946298c3e1aaa308c61d0d9e1aba2ffc5ff0c21187e37686308c0f03bc30381128c2b1b54362461382f2051a303c6290dc6186a01ec03d0015150600e800a877f030c5754215842a0efc2a045fd8dc61b822fdc141030514ee158823c8a7314ec26d85388bd3015c005458787be160e00186930d7a17ba253c4e50a6512862738338891b192c348448b807218ec3698606890b1914580831c8907008c19c446988c20f721f7c4c309b10f5e175812e875f127415c4367839a05121abc44706210c9626583250b950b6e24b82da864b06cc35542db8596046216cc2cb093a046215dc21902ae062215cc2c7023101be0378478856f156411f424780fe01f439541b58a961382094c6750639046e2278400805f0f0c25b80a9005e13641ab810b889e0c4a054c49109260c4a053c73700f61d42017c3c3005e1362037c3e507ce155c23e4069848e0bea017c341075d00b62c184dd0b0d00ae30186b4804f0324017802b005a029c0548079001e0004090802700d20bfc181812902361c6c3938293051a1cb4397806f0216187c2f4861301ae04642418497093a1cf439c84a7056d01be16c806e8237032401487b280d3009c090802b0052199c034871b036a0bf408c849d09420c4a036c4a100da046a15bc43b07ae132c1f786ad056b1b8c34d42858c021ac4265427f88ce2ca213ec3c3064a0d2a0dac121005600a4007800d0152029c01680270cce01a438d872704fa0b2c08c84a1094617d439a87430e520afc0da427d8052003c00680a9014e00b40158121004e199c03487270e361cb413e811906121284251821f0e6a1d0c39482bb036909f618282cf0ed506d624581b506ce1964359868a848f19ac0d9c6ed0dd506661ab847881ef1b543094069805200ac0138667019201e4094812b05ea0bf426684c5023201a2037c2b504fe1852034c71d00fe1c82013c121019200ac01680a700f2003400780690b2a009c13e82ff060604a4037872705260a34396872f0572193424282b1031a091c32f865d0bfa0b6c32a872b03660664394406f86060bfc13e829505320a3c15b87b10f5e1eb415882b9031a091c32f865d0bfa0b6c32a87ab036606643d4402780d2009c09080c9005e00ac01680a7001a003c01480f70cce1c9c399806f119e23440ba846906120a1439681410e520af43e087d8850b0b5c15c848d0e72122408986290bf619b417d827f050a1cbc3a082770c4311542c8448d85720b5c227830b0e6a123408986290bf6) (q (ReplayFast.packedGroup 6 0x2f406b452383b2148a615c5051855329e14b85610b250ffe11080b887fb0ff41ff84d8994b0dbc1b04ca3894230545b44ca1866e0f0c19c4c9f85a2085c0e84c9d8aa22ebe27a85b0923f2ebc0cb41c9923e11940e44c9b86c20f041b14c9989ea152c2dd85ae8a5314a41e28546980f0734595837f0a2a301c28b4b9786862e5a64bc38b0f593256249831107920d5a649c1f303c60c22648c565052e15aa647c2410516090a646c37106b92fe6173814917f2051a5fac3c10aae2f342ab8b3117ea0fa2645c4fd06c53226155826d16a91b5e1ee86d70b35321e5c584b706c132162068bb0894f1744253453789d207c429b4c838a9e08fa640c381013131fe2ac82a70b5931f6147816c98530a4c145816c813f136c0c08309037630a40d3409d813a001404f4c7b808e01341e886c498f30e243984c778516051a63ac04d008e10de22483d109b110ce21b84cf086531ce224842c85770a3415d4c71802a039a06dc0c70ab6036c1218915922a0bac097841f18e1036e2ad80c705e2036c0978c7189760faa490c0c1124131be1b8830e98db093c1844c6b889e111c19b423384660522634c4cd09aa0eca633c1cb038a0c2234dc2cd0d35319602c839f06bd318e622830f09320c425adcc3516b6151a630c21d0a5a30d460046d5803a13a436a45ed89da17b262fc4fd07460d7a62ec02104ea05ba62dc40b07b53166110814498af0f4405b4c55896e0ed2629c375039a01ca628c01718a20a540a34c51808e1a7c5d24c4f85f2131c0974c4d83da0c22625c1bf0a29178625c85a90bc1312622a84510621311e28282ef05ce2eaa1abc4b509b211241ab4c458cda12f4188844709b1310e1898361061e113c25b84910cd5305625a8c14987b0f3405c4c37837e145a5d3c4c116f906f60de8ba7186e30f40a44b2f88c22cba61fc1a7034a05140a48c3b058630fa61ec2c31879310627f81a4987f0ba461ec219061130ee0a48293028930e60c08146986f06f45d38293029130060128c00986b0f3c2a34c3382f230ba618c01d09d207f40b74c2f828a0b240a34c2d804a0ce25fec4f903760c140a482cd17f930ae02d835e98530b0c0a44c2788c20f7a612c3c107650b2e1658148984716042c4844b0b25308626185e2983f0a6406e4c1d802e05f40b34b8189de2e024ffc46113fd304602b81ef003a13fc2748c110cc1306e23b8b30983306a416281a4982f0f4c1148b950169305622486ae98270e2c1aa46bb8d921aea1b6c36d06821362608c16b034a0b9c5fcc28d181d04c60d48c0f0349036e17880db098204c236dc38b06aa1b6c04443d789fe07c42748c1107ae13fc0f884e918222fe4178812e98231314263853c975b14145d64c0f843e0b14184459d88ce1672606c3cf0695302e0b5816709b60b9c0d44c098ab60f9a603c2cd0a121a6c1894c058a2614541668c03893e170a296c3c50a5a08742a34c0189de0cd25ffc4db17fb145c2898bfb8796151a5fcc1f109d206a4002816e97ef13040954bf5888e2fce25e84d897e311dc1b04bef8ab209025f6c25104792fae2f9815297d30b3c08c4be7889616425f2c44707c210c25f1c2c9058a2d2c2184be1818a10942a983e697bf0a6c2c94bdd813e2f6e26080db05e204b25c5c36f17152f6622c829d01f12f5e22c844d00592f56224845701c52f4e2a7824f0479039622c80f481c3038400380e497a315445a44bcf86fe0c3a5e6c49309320fa25e5c07500e2088405b4bc98a8e08745e3c1b903492f160d2816b02de06e45e1c28d06112f0622d838106c51e261cf8362864b12cc17283248f070b942e6402b89660b9401547238f12032c391471f8f06033438f4bbf8aae04025dec551020118ae05680488bff17fc3154bbb8542065a242c40f04b612125dcc46705422c1a5dbc05300e52ed6012816c9767047c0e980a09763171c36e4baf964e02225d6c05b034d2eae02d81a8968f0cec1c48b469753009419b4ba7837a05125d2c01702f201325d1c17902892e7627c8b9c974319dc18d4b9f89e6138258fcb1f06a12e762a784e09737048404446518ca2065a5ccc1dd02a12e5e00c8336972b13e40e0805303492e4e2fe84ca97232b643274b8d82f22e320dac4f503692e3e27b890780aa241a5c6c01702d52e2e27b835e97130a442c84b87800a02d40598225009901be26984cf08a611340374b85892211f25c1c05900152e06012816e96ff080c1028025043205b25bec2f5025d0116022829901f12dee1a0831096f319d418d4b77814202645bac21b01712dce116814296e30e1c1a84b6f889a03e258ac5fd16292b360d58acc96db04b40504b6b8592085c1844b6989ce0cd25b3cb0b03252d961a18188950f15641268a8696c7114c07a4b6184a2051a5afc0bf16bd2d0e3e0867f06ca1a3c1878abf16852d7e206825b01b12d76204831c96b70f1419a406980d217325acc29303112d5e22484c108612c7e58f868896ab031c12146c18bf21b025a9c55707d20f9c2098b3496a30e5458c4b4f817a000a5a6c5af0b5a0bcc35a4b4b818e0902358c3890d612d0e19d831c8d631ac418d4b41820e022259ec3fb06212cde22d840316612cd6236847309b12cce1fd83129663155c1f54b2f86aa16662cc83dc965b13ec0da4a1788c6285a593c60f0c9d2c962c183da9643) (ReplayFast.packedGroup 6 0x33c62a98cf0834f140c0d34c8789ee321a6dac01f170536ce00e85e89b63005c3184daf8a0217b20f2c1e5061116ae267847884cf16ec2d5413189da00740f78267026136b61ce84a09b570e041ad427789f21982098c66f03de09dc0984a0f873e283a3e1c5bb0f850b6e00482da9b53030c4ae4da78b76144a578c3db15e20c726c5c54b1b1506460a3814902e206ac0c8815084ef09dc0fc816e949313e427b8a489a1311841c38d088b07160c6a24cbb88122ec2374c549197516e62dc81df0cb61ba26d2c00709d2345411b84e09b4711945364da18c862e6231cc5bb0a2104fe31c813e9b3f118c1aa4d9d84a205226cdc12103910b6e6528375039a0b6c5954d99844a02da6cbc4bf0bb9365626e85bb193216b45ff83010d6936262b38c391b11364e11281829b2307645dd4d8f835614526c6c5f315c935962dd8d651931362e2dd856a9b1311442c8465d89f219726c1c1bf028933ce27c8d828b33118c2cc8cf29b0f00240e68367008601ca6c2c1d9032d360e0048c3f837e30fa6c0c5f91aa135fe2308c96947b118c51e4d7d8186279a6bdc4bf0bc51d0627d87409af3030c4ad40d9824203642f74d4f8242353c2f74c21984215fa6bbc0c312cd35d606189589ae7030c4b240d9962203626b8c49d1795180e2e781230c061bd2566c1d71612190c3278acc99c30e7c6708c649adf030c4af4d6d83ae2b360c98acd02a12ce62ac8b389ad715640804b8d98662e340bc8ba302da051c10b82ef18520c226b4c25b02a5359e6148b6a9acb16ac17685e49ac715ac2b28be7852e2f9a66dc007046e08cc0dd8cda994713f46514d618716356a6afcb0b15692ef62758bbc9abb07740444115858e04526adc1d90da5356621083389aaf17cc5cc43a7874e0e5c26c4d55884e0e9c19c4d53898202626a8c4630d2e1a2433f840306720e041aa4cfd83c207b467e4d2b961234aa694c1d916cd2f7650883a903fa30c436a8d511a522f726a8ca11075207f461886d517ba010c19a4d4f8c46043a365c6950d952f6e0038009142207f461883a917b60282610c58505e6308220bc417066d353606389a29a83031c6a04d4b87121eb26a4c2910b252b3e175812c8d1b0e2456745f78806091a1c7c5f70d1a0e3a6a3c38101413516205867e9a870e2436946758cea345a698c1211a61350606189609a7f1314096472d87021cb269ec0c312c534ee68b8af118b534e6023869f009934b619d8d2c810b2bfc042462b889e114c3154d3783b60c6a69ac189028534ce1c681dd0da534c620780d89a5f2ae40a94d2d8146012a695c64f15b534a61128d2495eb2bd41ed4d278146021a133c26702dd2ace33e8697156534960b5816f051a062a691c0ad000e348a0d3c2af034d33462318cd09a4718ac66cccd90095115e22b80469a4309c44be4d1f84e2161268ec40b063d346e2058af518b5346617a812c87b3118c5a7869707b1345e205831c9a2b07c40b7445781e203d422b804a9a2712dc5c24d1188063022687c2970b2534361618b549a1702fc684c40b15ed341e1af84b708f505a613881689a0b094c157828b16a9340e1778b6a85b70b6c03a4c9b85ce0c225f9c36319362fca60fc02104ca307c0b64d0185d205ba67ec30904ce33f267fc01719fb05f40b64cfb897604aa67cc5c30a3133de14780f499eb0bdc2f141c7839e071c1844cf1818e33c2370c4630dc133ce231835298b702fc62d4cf184e208fa651c39d06c6328c1af4bc184de1202559cab317820c7a677c0c7047d33b615782fa99d7124424c836099d30abc5a54ce788ee2fc45fa836299cb116c0c34ae388c62b8a671c0bd0251338660a836299ab133c23d4cd18b060f725e2c4f9178903be22180ee996b015465a4c5182f231420e4c0c1039106f617481bc86db0cfc1b64c4398860d7a65fc3c119a131de1468c76990f0dbc6434bd189f62f42605c1ed181532ae27c8cbe8cdf007465541878ab619ba0c2c187060e061229bc4ff0a6d129e27d84a6957b031455e4c8d80aa3232629c05518a532262a98c88982330446184be5896a2f925f8c50117e128962a88a2497db153c5f64659803219622dbc48f0b6d33362828cd484f3008413c4ca78186333215ac2ed056930b62288ca6981313bc6164ba989de2ea214ec0c71811039614e80e48bc30bb42f04bab8a0a2eaa022c45700892d562ad8b549697156c5a54cdf88b6100c1f54cdd837e052266dc16d02de05dc0ba8c4c99b30a6407a4cd7878e02d266ac05b06c1334e1b7865e99a30f0c1874c93854a324a240c0c3047d11fe24084cd08fd333e207831c84f313b413c816e999b1554139823e9997153c2b44cc9892a170a663c2270a5133164a4894f070e252a30dc14d01da097431d86188b53136c1b4830f07860d7a15ac5a90972178a077c0ef07e60ad430d4cc38a922d22660c5491692151a65fc1bf034532f602a8360997713b42704b3f8aa62cfa5a4c4f31691322e1d18c8a8c0b13cc3024cb98b8e15ca652c4f700aa0dd41b045ff89ee3292055c5ff01550ede1db8352963f0e2c0ec8b1e8f0712cc3c14cb789f613a45914cb586e2241c1b08c65005e0c3a5a2c28b04f50c661c3831106260cec1b28b45063132ce63584d897d3125c5f44cb1854a090400481a6995f0a54656c45301f132ae0f7816a9953)))) (q (q (ReplayFast.packedGroup 6 0x2eb6090840b03911ec658b838d0f620c6a1bacca5171e12dc1ba8e37197e0c4c22780a909b12eae1458bab175a311c5b5422f845608bc5a6415f82be05846b34bb589de2ed261fc4f9187d168e1b78c5e8a6711bc2d184d9079e14ca5f9c18717e630da39ec0bf0e792f8606d8be098af09bc5c04bc38436315a32dc227178518463a3835a8157044c03180aa8c07089c6608bde8a6b174427d853484bb0a040a6825c8b9f12243084521802e33f2259c4b30102148430141df8b9e196c0ef44b1855616c4179824285bb0b7425881229d0f0bf418282049d0b0fdc1894c9f8a22327c28a4dfb873a13f473384e707ee0fd41b184d9000a106c6d64b9388921362570cae106a11fe62478b930b6d1ee61138c348f5f08a46fd4747897604ba314c4b10c511d161e683fe8e4f1c9c3d7874701a61d123d7c0cb019a1fe2393c7b90e4e033c3d74e83892e045a680c2df0b950bd60b782f505fa382c61481650486153c0b680dd01ce1134129817901f10596161816482b705240a3823b02b6303e6808c0e9d030094277816b176a051c0a28d6785de359a73fcb8b0bfe00bc71b4e7d87ea136273dc6471b7a323273cc4fd06e2310a73bc38703ae2c1a6e5c3fb1b9539d621383389ce70f441874395872a1362738c37f06252d9e0d8801116cd0bc6178812e9cb7126c1894db784460742589c4ef181232846db45e5896e12441fa83a709b200bc58944c78012001419c84dd07cd130606f80e708a6396a17cc4bb0982061a098ce71098e0be40988c110bc939c626382f91cdf140c27f85e29bbf0e2c6ef83548ca30a84328417d82f605f418444a389460b4c08c4e6d8aa6031c13882429a270f9c68983ea9cd715341fd8c14885b111c2164b4786260c441b28b469cd32c0c0a843639cce0d7c1b1830b1b7a0cc2733c33f06d20c3a732c01f00b20ccc6de83629cc70e6c1ce84d909361444730c5171767088c61a43b788c20eda590cb5f17662c826e9c2731ba5322e02c8c8a87ff01ac1ff4a3d838a28f26c7c6b90c960e340ec8523032614fc6c74e5f80b2321a72ec0df1cb70a3c07c4bcd818a0d0c2118333066e13743cb8311157a2f341e083f51b6d39662768b228bdb13d42f64e5786de0c4a3cbc323061d1c8e39187969cab156431b4e53870e1daa6afc36f09ee144231ecd5f03ae179c14f863c8dd71bac1214083806a020a728c4671a9d393e205858698bf016462f4e4d881a161a725c45b1a152b065848ac09c9313cc47e4e4789ee145a722c1b1032537261fd8dc89c870ac45a54bf186de2fc2720c253047d1976275865c9c7f156415782429c630abc5aa40399c6200e271ec5f302a138ee1c58d9e8feb1fd440080810f7538e612a829f16a938b67168b0c9c6f0dbc1874e35871607643974e3389d22e7a718c6090bcd38be56d8e2d95762bea5c8cb91032538ae1bf81d09c530e3418f4d4f817a353a713c4eb164538960ea81509c472c2c3164e218aaa08fa70fc21f03112e0e0098b829c3b0bb41584e1b8932100270cc1770492051a70bc4d50695385625e84309c2731242c8415b89ba056c11f4ccb9c1605bc17a830898b30944665417f82fe31640274e079c0e03d2708c147181e0522686c2711a1a33c2707c4b9030d05a627681689c1b13b41388e0b82da08640b746b58bca1ad425f81869c130a546774e07889a114c1f34e058aaa2ac46f08de58896343a4a1c0211bc924fe11280b8927b24fc4a183871279380e0a0856a9c03111c24d84d89bff015423e4dfd85de0ba417f82fd04a6153c12142f185e2038c0954dcf859a170a096cdcf025a04bc00d80e29b47005406e4a73854e2fba531ca731b46298a539c46308ce29ca6fdc21b0a7137e602a800a9bef136c2884dd785de0b9c6eb4df5879a14526f9c3cd061d37c61e6830c836f06dc6f7c17f028937b61bb830e9bd710341ed4c5b98b62bb468b4de987f2372264dc28b1935379e0608b089a07075c0a841a78516069c6818b3a98bb16ec27a8c990b5a12e4248847883f707ec62e4de5978209bc26e816c83cb07d40f24de384d209bc0964caf80420372520c26902cd28f61138144946f28f45208467146d28f62328a3c986f156c06383e897e733ac5f94c1f89f230da5f0c0c717c210941398ca7090331c465780e084c3097c0618021183e09842404de18aaa09c427685888d0f030c3434b4596aa2d145a54ddf8d02377635b872e99ab124466a84009bb70e045c54dd9815211ea130c261052a03726e7c0c302591d9e0dd87669a7f05d46e74097812e34fc04d4cef8ab633ba6ebc4f90351375600e81669ba71554121411d89460472240c4dd09011bd62aa85590bbd191632286f49ba3008413781668cb7196c37a419d8aaa06726e7c1b7028937362a78251047e2fe41204dcb8a9a001c60acc1507cd37262a683e89b8f152c2b5856508aa0a5c2c84dc58046106407c80dc9b8714542888dc185a21a4a6dfc54d07f60f9a5f9c44717e536f624884471b7712d426c4c15982a0c426dcc28b0522159a60ac313182a0fa26dbc4b709b133f62768cfc813f05fc04f45998182166266dc4dd19b52f762738bdc81df12240774da589fe36925c6c0171719338602c8ce099cf14046734c51860e314264acc95062504c602b81309a4313b46904d55803e355268ac4e91a29) (ReplayFast.packedGroup 6 0x6d4070859109b21ba45e88cc10c0613ac2bc8577097611d4105821d045208c415782b9057a1a2c031407b819e01f43ed807b103101f603e807f0f89033e38986fd0e09029e05386fb0dee020437c40ab8e461c7c06980cf0e35018e1e584d9094a0a5c2c8856d0b2a066414180630e4610140894063852e16442b683cb0b2a122415f84c90876110422180ab0e9a1bfc0318600857f1364252811285070afc751873901a61d7a0ccc96512b625644ae8e7712bd04b63cf87a70f161e4c3cc82df0965044e0898d950912121c3c580d30f31044e1f986990d4219340d9862f0dce16d409681990506044c3d38d010f310a0e38c8d010e11066640880d30f7d04b640a871702261e92070c54b0b761c042b240cd8f8613d42dd85130796152c2b28d8b01c2124c06640e18f8613d42dd851307960a5c2a58c9905860bb4184854501c218846b2402b89ea152c01584e081c3133c38340cd89721c0426c402b89ea16ec2a58565005616bc2d685750bc100ae6c582c3053e152c2dd856509ea144c01584030f860f2c14b8eb909260ae414e822b04620abc15583090a8a0af40cc8403025a0a7422d854b0b7615946c5829709ea165407080cd09b2164423a86e909d60a0a066c43908aa03320ccc493096e066215ecbd908b2039463884bb09b1038614e812d01c22582066c0cd01a6033c39b87330e360fc43a140cd8e3e112c25780cd0eb61d7415e876488971f343e587d107e312ac15ec3b90ff100ae3e184f50b76144c1e5854b0aca362c14b8eb908b6124c0158b3509b212e423a85ad036a16443748bd109d60a7c157828392fe26344d889991cee268a015c7c309ea16ec28983cb0a96362c01583050586151c2d6852709c100ae6c5854b0b76159427a85131d7213842a585bb0aca1634225845508b210e43e1849309ea144c1e58d8b052e15742ca85e10b5a0ae415e83090a52326c0b2854705d6146c141884d109e204c40f883f0ee61e8442188370fce0b04106848f00550a0e6ca878280570ee4141802a857b082c113821d04520afc6ca83f1108220543bd88090e2e1e94143803700c60af430343f18b6a1b9434e83f0857f21344278813100a207c3b987a1057e0a1c1718b150b6d3ae614b84f50a96099c64c82ed05860c242a284e10aea16442678d648c4315d427040ab852e210440a877b0c42367408c804100521e94055871680d30a040344d958912121c3d2478387e21a6432681b30dce16d43f4878310ad178627a85bb0a2617842938d949d6f13ac21083309d6b0d2418884530091109613984251d1d397e678827109da397a747ccef0ab6061c14e8c2d1d1d10d625a843509a611f2759ce31034e33a2758c02319413abe0608463192d31b61258c6c825b12ec0964d59803e13ac6ac4e4d8a0211dc1ad410b86de042c71b4b4187162d046094ddd817e39326c3c00718c60cda16ccd8503b237743244077979e0dfc59581cd06ce0c4c02182d900ed314e14a8b6285b72f3c1bf8d86807b01541b382db007a314a0dec2fb037a2e525b4c01f16d12b0e0eb8ac31a053ab60098051015a025a625c4f91b061ee46254eab8e8a39cc49f4ea984320bbc0ab82009b1f0094277816a85eb09bc70582f5061134666818abb15cd2e861c684f71c6e0dbc19d8d8f17412ece2dd830f0f862ecc288409b8132346404d4ea7801239aa752c17313013a864ae8ea112cd3a8e06680cf0f9d3a8620489608e2b11ec1ad47078ba6175c2c883070a8d0b8617084b28e03115418846fd8e2a1c0437e870705c6032c2594e9f82e6226a74eca431cb705cc45c41df9cb6170a0a6c14d03bd0b9617285ca9d370314010855b04de397c11f4e9989a2135c217466d8cda0c3a64ac3e119293a5e1cb801f067e0cca57cc36515f13a561b484d89d2711446168b89047d3a3e5aa8585005a139415a42678a9613d41334d1b871a346a684c0bf1a11397e7468b548727397c02c83fd07262e2a6bdc5850b020bb46bd4e8d9c1605bc61481649cf7031c211802309820a721f4c3eb07d22fa620d821387ee1362055c213015501c60388be900e539d62758e749c2b0f0c1e880989b3b154427084eb0695347e1c9835e985f0cdc70a833496e7006c5624395874a0e521edc40907b5057e26e816d028e05ac0af81448deb116c346427f824209fa2efc4b508f9128e03b84a30a2d08ee0638dcc84670c04134818882b3056411982f71c3207a418482c502ca05220acce8f047605640a2423b9d1e0bdc37a8e190476178c6bd85df099e347c6ce8592847708cc17b8e7b1d1e2dca119c2f71c3208cc37a8e8f047609341848b738432051211dc23d0482055c5b9423385ee38640f48309049a3a3417b8e1903d20c241268c2f02ae08ec6338232985f38640f48c2f06113a4605e89609d1f0bdc70c8c669d1b08f40ab8c2e9cf70a9c15783091c3208025bec67b15aa1ac2052c339163239ea04ac4bb014a11ec23f8059012a124c1af40a589762df2042c0a5010a179a623c559188d1e2602c87889d1713ac2108e8987d632ce1f38339194212dc2488cb281d70a0c06780ea826304c46274bc789f22f1a64dc2c31935382625b83c109b1359e05f85e68b330fb41b28598885310a41cd833299fb079c0b34ca59c0e114c67b8e088a6b139429a4c47855e2eae1208bab0485)) (q (ReplayFast.packedGroup 6 0xd6405244398012191c6378907085333ac22783a109b1105e00383f300120cd473a836d09b202a41ae441185420b62202c34108260cda078c3f101e10ffe5938086844b089404b43f38682105a095cbf70256131419c43f1853231f21ebce871a490f4e17f818a877736043164383800e002419c8d5301350dae23584d8864b159c2b5845117110c7613882e59d1a090a170c0231b8a039a16fc0050012038a10ec49118d6087216ec24117f2388216bc02509de0b065cb8343057e318c19a42bf997e2c6215ecc5d005502160068084855b156c6524287873e3992142c2711c090a0e05f8c8481b302f406c4281817e19d2133c0bf11f509760608ae28467030466840cf819e0522115c2ff046508a628088fc84431564258421d804a2c4a108c01d17b9083e0608e9083f7007467e4199804610a20a6c019179904b62738b5082470ea45b4411389263822077c0c31ba503b627481fa81d713ac6aa40e598220f5a070c585097e160206bcbcf06fe07341b38b2b0f721d5c067404387a2010c6cc40d398c2363a067c14506260c3c34d85190a2e13cc3dc40cb8186008413780e28167122c0a840ab98960c3a04cc0070012028404c80311be62dd2019c33b179d00c600380091c2a2dda014c6970176000c34780f70176102c55f8033136e345c01880d7023e0cec18f8ab7001a00a41c68381000e002418780ab0142026410d83cd179e02e2055c94b18de232a019c68f157e102c55c80f7000e00240558981063a0c7c01980310702054465481d3023e0484050892c8157003434884e908161a0c325800700122ce46d288db137a263c73c8bbb05422eb40e489a503a624b408f8d471b3d029e0c58185051a2e02040c305023101ee03d804880ff0f4c6fa407d89c629a203dc4d9089a02d4059822518e901b62718aa680d70fb40154069868e37b201acb35166100ae01580350a1a0c4a027c5af097216b201bc2e916d500d62dd80351b8e0c4201ac5bb09ea14446c5802b0592152c2b282970b1a029c02783090baa099c01a86af062100d66c5854b0b76159414b802b09ea1ba4288858d014e013c2fd82c9061217542d6806d04ce124c70482eb02ca326c16b856d0aba165425284b5006a00dc03d807d00d201ac21d812d091201fc05587f1105a216404083bb0c5102ae2e586f10de61a9431a828508220e0c1dd81230fd901fe419884b1036172c322825c80d310ec07586df0366187c31d86a30b9602ac03480d3024601fc208825d07062072034c78d0fde01a43f240ab906a1e6c034883a80fb0b2414b830905ae157407280c900fa03ac36f81b30c3e172c42387eb10520204091407d904e1fa442b82e1108901ee164829706120b5c035807b050201f42e587a31046214c42882c104ba198c32a407d8dde1bc42fe866304ba1e442db882080f720e43e7881705c220c2035c0c901c900de03588050fee1edc069803680d701ac2e586ef0de617f431a80eb10121fec3dd87f51002034c16e406b9016203c401880d0f1e10ec034c3bb0ff100d66c5854b0b76159401582c9052e13d4288858d014e013c18485d504ce16b425a84a509a21ba42fd806d09263824175816519360b5c2b6855d0b2a01ac01a803700d2172c405874b101e200c406843f033101a637786f10bfa187407588090e9201f43fd4037900e1edc3f982e10ffd00d62b6859500d201ec0148037006a36743a2870d0e161c443878113019d01ee143807b015603b430c81b30b961f4c30d87c8815710fc22187e680f70a1c03d80ab05ca1bc430e80ed087e110c42140ab850e211c40e8835087e186a03dc28700f602ac04081230c66187433180ed04ba10fc221883681571e54411882b08860eec2e7407b85ca0b84378861d01da10fc221881e80d301a438d871d0e420b84392406980d201ec3a9877505c21ce203dc48900f6032c055843b0efa0b843aa40698ede1dc43a8875d0eda0b0428e820f00d1032e1dd877f05c21d62055c07f064a1e0203dc2110e7501ae6c5854b0b76159401582c9052e13d4288858d014e013c18485d504ce11cc2d684b501c213ac25284d102ca01b42498e0905d6326c15682d70ada15742ca80ab00f60ffc03580b500521d3c03c8727019603bc0a6821d04231d0c39f873702270eec089414d8efa1de43b087550ed2084428f814c843b034c21d875d0eca1d8c0ccc3bb00fd03be3af877301a61ce2065c28701de3a8c3f380cb106d01ee0158d8b0592152c2dd8565052e0c2427a85ad00da0bac64d80ab04ce124c7048165055a15740cc8e2b1c061c9c188834b005201ea0cccd8b0a9616ec2b2829709ea16b40b2802b05920c24175826708b60ab41b2809d053e06ac49486e3124d029e1b5837309b211d42e98266809f00ac10b85350442087c0dc81c50a9616ec2b2858d09ea1ba42b685111b1615741bd837709b2174c2d68267053e116c7048063097601b404e822b04622c8c34582bd09d6013c1a5802903321c9c055892d00f7029c03d828701dd013e02781990e4e082e4418ea512e9044e21d807e81d7121c2da407f890e01fa070c2970a960c2464d82ed04ce16242c884d30b550336111854680ff132c2fe85b480fb10ec0754063892636ea015c7c3019a099c249845b1b1616ec27a854b0b5a0b0c14f802b0a260f2c2b282970aba) (q (ReplayFast.packedGroup 6 0x30b41888313079211541a546ef980230bc25e84d707650fc61f8818a8cdf009433781ef00ae0b046928c5704490c661c38af507da0c62376c02101861a62375c01d1589099e1db86ad04cd1b9e2068c268dcb13e400e81ef00ae25f460c8dd717891b7e3d686750b0d191618082e9031605a22e8c731166e1eb229ec2711c7d13ee0618559004209bc32286bc84b309641aa41a7834e38fa25ccab9157e174427d815302a209540e98a250e5a14f21f7c5790842154c59f83e707ea12e45c243c18af210842a98405066e328419c83a5166a0f0474283ee897312e41d245858b0a091a1d7c37f03820bec03a83af06251b76597835507da1a0439483108d5f15546bd82428d4b100c61346a3853e1baa350c0bf1bd5177e06385de8d3f06c468c43b1870e0ec22efc3fb1b7e37242d585de8583006416045798af2044a34ec54f173d169e02983be8b0b116c2c241a7855e069c12045858806061a2c0c0dd174e038a217c0d709e6301a13cc2710aaa13b40128bb51c1a0b5c72c818b060630a414d85a70479038627685810b0a038467a82791d3210bc577408b8f7a022a34cc55504e20b9233ac3811a2119b602b8c3e857f13ac1a18019057d109e2758007057f0cdc15f842715dd169e07085a6883300541a18b1d0cbe0aec20c8eb508a617ec033817f01be024c66b466b95da2d72257cc93055212ba094cb2515da04a201bc179002e2e8c01b81668ccb372c75386568b4f160417685a71cde3872089cdcb0b6e2ccc2028113067115e6210841b08260fec2d5857909b1198e063855b0846008c6598abc8cab33bc5fc8b4a8997154c265464d88da37a21a3c349068d16961c08e4a8ac72c8c2d283a4831f33a41578e310a06158c0c78b4c808f0074562817b02fa1f641848dd5052a011a322ce8d047d18ee50c85868c6b336402443e5884603141f24633998a18bc544838914e918be1c6838b14c912d625a8b928c53104c1d346219606054a178c2f101bd1626206800700122afc07b8ab9063e0e04590457f837e25b2250ca0913922af45024483837e033a1d2c57f1a921622109c023018a108c33883330906137419f84bb04260f9a147c423018a008c1f140f381f203cc147860685a70e94250411d85a6047230fce611bed187617685e2879f0f3c71b42d189ee357c2ff82d10a29178602a861d0bc239cc038461d87ee061c3368c8c87df0f0c1f7461b89ee370a30cc30f06262e3421cc44f06950e6e21c8ac485a30b44664436387360d8a093c0c5083e006c09384c0843b156c063821c8c0f031457e460380aa39fa2e7c4cd099e10021c8cc2b199a12dc1c883fc8a530fdc12b84d906c214d400483ea89bf031401184c1098a12ec241439b87ea0d04186436386c6399c2e7839b0a510d8e1b184db09be0c4c1fa83f7061e0cfc2f084d907d60e6c00383388ba7174c63243e39cba039a1e0c55309d60f0459f83e30616361a300c0c50036130224cc4991cf917f62ad80c7175517ee00c83328bc30fd412b45d389b6283a2dbc3fb0a9a0f8a1b1c41b08260d8c2db841b08260d8c5f483128b9f399c12b835a8b970154052800b065231ba2dbc33f061d16d60528df8886f016400f809b086e0cd22d5c54d1ac6127c599458f86f20c3a2c6c3f706f915e619f83108aef0a5c2c741998a02399c00f80590f120e7c6328ce1050e12d44838199163a02e22bacabb1a050d1e1a384d88ad70d8c1fb8e4d0cd60c3a05cc09b01722dd41808b6c8acb116c6d5432189ee395c1b78e671b7a0d6c1908e368a6b12d425e835a8a67016468f45299d0a13621b4cc6509261e220ccc023073e06641b4833308321362293c3fb0055147e1bd8e848a3b34147188511859a08ba179c4f30a2a319c17782f30a71120e55e842309ba120a1cec2a101820e7210ec4ef07ce08741f544cb89da2cfc210821d07cd11be205868c88b313741e5cb050bf212aa1cec4650db90dce008800d10ed0dae12182c3047d095e238836a84530dbc12b8229073a13f41af835b000a36b425a87150922395a1b1c3731d29095e6fd8e5684530e7422c8229000a339c011825708de11d427e835f079613641b18b7a899323340088956894f25ac224c01111a10f2e27384d707960f242538431066108a61ce84fd04521bb41ce84e7066a36b422484fd08ea14ca22cc009000e328a1b1c4e7073a13f40028362869f05d41a743a380b20dbc08585ff062602a41c98400863b1554004800506390aee1888e1b061d027e14682bb04320bbc7548183040e015c04f42c980b2317c64583a309261164093847a83e7000c55941e38812091a0b2c1e303e62dac0b2896c854b0be456741a3854a0b240d144b3854a0c2210ec025043912c61208243168a0a2c17e8252895f0a9402b8bc70611086e02d8bf2825f0bfc097408b98da10ea023c005009a011c045821b0d3d12ae586873515f505ee0bd81fa894b02fc4ff4497871a1ecc6c2448b87120ec2244cdbf1b92100c37a41b98372068a08bc117092e37a2243c37906190b96172823e88b3006c050444b851a0a4c677442f889210ba112c3010449110e0ea8e3c887f0e2c0ec8b06887729cc15b825f06110d662ac82430b5e0904166828b06110296003800906e2191c63780a50cca197c3cb8c6b067e0e7c1cd8d7109b102960038cb509b6) (ReplayFast.packedGroup 6 0x36fa07dc3890ba1013e2718a8a809701ac22c8ce91c7e0a2c12a8eb3000a0abc281818f0aae00540a580fb00221c7c33283891a0a0bf418281a3059a0d640e9804f08da05541a386430306012c3078d2681f71164035818f062a005438b83890ba202f44b1842508be3acc02982af19d2036c28182090a3a045c07d878701fa1f5222fc531177d11660c7806b0aae005422c89a5131e117c0e3845b0cf617dc1f54459831e00544d283890112263a0c7c459031e266a1e0c4eb0781063e00c850300d6155c0a58eb319d20abc71f80530516063c7138b450602381c0c18d38831f33a42818557084a108c56f83e7031e147222cc01508b2266a306cadf13d9169e57285999226304a0f1c0bd192d02260ea808903c5041e56081070f5901ae035892c8ad7194c6b443b9870e18342b542bd86860c3c2cc8b1c80d701ac00882bd0772069c029891089732df40e343b9802a0af41dc89a316fa12e44c644438ab217c21dcc01500d60af4007888108b2266215ec06b001e00441dc87170712118c2208af30e4611bc22182bd034e169c029885c8b4f069c157805301de21b215ec46f0b4e15640d38053057a23b22d3caeb00a62f4447044438b4e110c43545a792ca169c46e472380d60ee438b846307122bcc22087250e45117e1c481d508bd1c961c4855917a211744c9472388c60e244c8855908b91c865cd819b1a391c7e22188d68e3b0054529471b827604e458d471997a226aa38bc01513491c4627189e488bf2e441aa81350d022ae4712445d95b2071a22cc0190686002c5e7805c877301ac008845d0772069c0298adf11fd0ee6035845d0772116422f460d95aa367a22cc4630ab200042f884590d2e1a24501445f8ab217c4273898888bb156400883b908c6110422e81a700a6237222ec00f002211740e38ad506a60d9453a865f1171117652688f9071e2272220ce3b0d022ae409c8b9887730054007801112122994458838f86862f3a084c1711a5d02260ea810915fe02240818105160d0426324868102122c320f1c7ad0c1a041c560406b80d626ba07dc10301f61e72035c1e300d508ce22f845d077211041c741e3846600540f142bd89ca17c20f1c55903c60abc271870f057a2a2a387c0c10df3118c6a541e381821564001867d16121c3c0e38a5314b231e40f18403081629744e98273144904260848354846708cc4d7444380a6069a119c44300d700544a584e3046601ac4a8425d84660fb4189836504b9069e2ac81a68887110c00a86f906fe0c4c1f682330e211c5656f8a888df329941bf86f906251c3e06080030d12379c71d870e888726bc00a844311960304001868911fe1c5471d8adf122d1c566f380c115be1c3c4854443888624b2384c4e312a106d601585990369110e00a87090182005400186890e2238ec56f84430e27138c550471181821c422a8c55109d617c2388cb0915be2a24387c5591b1a071c12a8e3f14a5110e2ac8adf0182005415e82af00ba002c00c84430e191c2606087090e171bec2ac82bd055e26222a5c54b05791be61f68232836b156415e81b50b761f0c15782a71b6e37da37bc2551c7d03fe22d8109020a03fc2d885af189e04743c246c7855e2fba1b1c36f06c51a8e2048af0805f00bc637460d83aa18322d2c373119d12e62ac81c6802b00544ba44ab81820e6e00184b8838f190c32784aa816f2a6c5e88a96811f0dc448385a5197902065e58081016d01ce0e38072802b005402a850106e2241c65f8cbd00e21a8c047839a8d471be400ac01500b22fc41d1466b97a226ea2b5c64f0c86075c3518ab4802b1c0400a447591061bcc4db41998cf61a541c84015925a236c00a870901821bda00ac8f70332005423a456589c6296a23ac44714ad005623a801101822f4438680c10bce2bfc52c8d33071a07746ab89d316f2021c0b880151a590f762b283dc89731a5c33e80c1072111d600880c100061a5c33e8a5d072319ac1ed436d89ca12e21b4c4090d8d06661c881990e020da42b5839086d30e4438581998a021e2423a8369073e319400f819906da0cca385c70b072208a437b870f08860044382c00f10d1110e0608de70c86193c38284431a06253a387c6f701820e44114870b0e191c160b98e5b0e0a21a2386c89b128a1bcc52c470b99a60e42384c0110e150e461c881b50df7138c53b43918df60e4437fc01111fd0e4637f870909c629dc53a836f072200aa384c6fb0dee0304384805911fe292c4a4870b836234aa384c6ff1cfe168c53a46ff8dfe138c53b8707872600aa382c1b115cd1bfe37d86f70dfe1c0602d8e7e8dff292c0eb80c116ce23fa37ecde70c8604de3278d03026e2b9a2d4cd2b026e110a214c4290b511bee28084290df314042d4cc6f06e2241c0178cbc885301546378647120e16a421446f7888e26ba37ac4e3153115ae2808cb48a6b138c53e444788ee061c61b84470a020dbc29a856a8de705cc5808da08de3138c54f41f780ae07dc620465983ba377a31ac37f1765112e0638019029a2c741a183f5055a18d432c844b1b2514c626d8eb319d23a9c68281a3059a14c463f452187f62c721e4c1730d3d067e2aa82710792005c0b7816d1cb203840f68521033e2f4c11e8bdf050a133c2f143c984e215541e480071c1a05b4070829b03150f261388e210d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x18c169804b010602240a989cc8113020c16980db00c6012c2ab83d5062a0e2c04480d513921284303845b04aa169a06ac0c70aae140c71f82af01fe3aca041c06305a6031c21d804b017a048458485eb0bce190c25680f708ea0bc42108e8f0b320954002801901aa069c44a8a0d03aa020c0a742f180c60b4c09080bd0bd612b423a843b00960bc451144758716357221dc1a305a7031c16984eb069a0fba1e2c4eb018e0fba169c34d05a624ec27185df12a10b4e1a685df05a601b60368a1e85a7018c16983b3078a2874505821714410f1627185651552085c55043b38ab63922169c14b0896156c1a684df05b20b4c4e582f184b602f46c68a1c85a7138c23a88bb154202f4379416b88ea272a097c4231d6219c41d984cf098a053414740f38846008c1698023018a108c0a6840505e203cc09780f880c72604277857900c5055e1a78e8080c7018c4c0855b0c6d04b612f8269087614441844063930200942ad84ef018e0b94134834d00c625cc096805d0cad04b61b38b2b014f09341a74063825a2604277834d078a0b04012855b09de031c1728269043a106c20986630996029c600853116320fa42f484d902ae018c1be851917c605ac0e843c5930213bc4bd40a78766309463483c5014d0f5e18283d6825b2604012821d0826031c2ad812d0bcb0fa42f4806306250c361bb830c8a5f076436d44df88460a742ad8abd170a053426f43e38bca0fd410983e28987130c29783b28bef06fc66e8d8316b213e41138c0482a703140a68152842f085c0ec840319ca377a2f9c25501b114a61fa852885eb030c17a415b9c32056a2f7c36f0c35137e21184de8b570fec2d542d186de0b42112c2190449105e275841685bb155416e44cd817e393a24ac0bd1a61055e2668494813f055c04f45e987ea2fa22e8cc351c6d10ee3de843a855b031c15645998aa63a2a2c4c4ed0d3115fe27c857e8b070dbc723431d89da0c7210dc50504350fce27583f28aeb13d46d3413389da1bb2025c133009514fe1e18e6285eb008417a451d89ea2eca16cc4e70545078e23381e2842f0e2c28e8e3905b1029e0538e87040a085c67c40a79b1e029c182821f19f114c63dc80d2892b12547008c368a3b32e435d8e3482d7087c10b816a8983138c522445f8542394222cce350d822c5a0c1c0c1030503fe02982551b1a2b9407f859885bf0b7c5654397872e2c62212c007084906d60da845e86b32b4c470407386fe01ca025c359009511060288aca86b3149c1a8c4e3137106d65b988628273149c37d404b935e04e42208717036a012c1ac840b08c62b4408b41398272110438b81b50096001c004835113362ef44dd4193881a35a4329867e8273263c4cd813915be26da09cc1d70dfa04ec09c85750325110669e81b4877313d431a436d855e152a119c01f0bd106d6025820b036a003c008804b11b62b2444141b5836a0054119825d0ab202fc1b680bf1ace17bc31e8abf15d22a24302839115190db62ac863d088108ce0da871d0466080c525423388c637742a88a5c840702fc2c141b58096082c22c82330096080c1ed8559009600540608463077206d447489ed159222440b9800f06d2179c1b689f0836b2dcc0da43db80220972101c9d316e6118c47b801101820da42f58a5d0d062f441018a58846711640258079002a294c4f08b73121200442ac80c1000618f433e869715122f44546840906d22d741ed8233063d117e4738ac91119116638b845f08b106d627183d5036a246223ac4e313dd117e025801f158a005427183d5036a26e222cc9d9009600545b984e307aa06d453b44418e2a29921ecc67b15aa0f62212c62b1a4504de2f38b09157204da1ecc38715f22dc21acc5890d1e35121a8c40d0cfe285c347838101ee2ae45904347881602ec6718aed07b10bf6007887e851702fc20581288417015c0d3419b8022236a0c2c01111b1058e49b80ef128d04ae27a87c31b4e0d9429f86be820314fc291404b8096031c08041178cd626da080c04b002a26940808117125a26bc1c48463088211bc579819a822f045c4a680bb00061a24231820306d2253c5e88952822f00241c48089022e35046a181d31676295a08bc0bb0df10406080894d0202045c0078015134a04ac4a44101935e045c00a804b134a110469e80c9024204042068b5f02c619fa08bc015134a045c12e894c82570af44394117802a012c4d2820b022e29bc56f8a96822f012c00a89a50416118c14580c91bba04060808bd115be29e2080c04b000e02ec0a58a751546156427582bf020204ac74e8185022d0a2e10580c30c1a2762105c0bb00061a2471d838b03ba1b4c6a04203870e367a0cdcd7317a235da0c7c19b1735060e00186891b3d01ae1c58350809701ac02584e30a4e25420a9c55700462af4211847307ce0bc42608cad05fe1d1a07dc5f31ad1012e035804b01f6003c2718527110d045e0a5870d13da080c0ea81210f5503ee025806b02961c5c07d80bd0416045c1c480890aae258c4c780db1d6638fc00282550c42100c26083e6822f02f44cd811712c503ee38b806b01f6012c035818308ea05cc2f38ab91612155c56f81c702a61bdc52541838e2e012c0c1818f1171068e2738740831f012c56f88a683070e2c6c68d570112095471f8e9e822f036c73d40fd8806) (ReplayFast.packedGroup 6 0x19f42c24105820a040c21f42598b8e119c12c42ad84de1a1c5aa840305590c36010826f01b61a1c13080dd0617105407c42e7802e1622092c11f190103a66368c8281970e34398403b8806006c137868701960494074803b02e2250c0fd816d052a13741b5830885b3118c2374267881602fc23082668573003412e40478cca156c5e0826f06d6094c17f8307183a011c10242ad853e125a152c41d09b10a3e33e86890d6109f608f84030d0d0966150825884f7102418c4263871a07643904257871a0764292422b870e088a112c40b0631088e57086ad16f10876006812884270e342084201871a148a06fc00901bd07762c98c23099e33d20abc29f0d65054e2e88223060a33242c1414f86de17fc643847b19d60c4a0a6c36f1c6e0c4c19d83ed01821a8a097c46506d103ae131814e81bf0e8c73f40c586e2178432340b986de0e4c189409b86de2cca002c0051716042c13e8e36812711a423083ed09520c4a043c63b0f59020623085c7176219d412c407f9362330c4d9406f868600640138b97066a12f461784d700dd01ee23086de80e311846ef406f889a134c03d402780e203142118027003e01bc1cf8a0f0ba60ccc26e830b07cd01be013801f00e2031405c806f001601c421180270126084c1fa84c680df01c40628423004e007c06f828f0c0201bc1f24071804e007c03f84eb08420cdc5088d5901d6154c0408c2108aa15e40384081804e007c1e04071874a01c42c9407f804e007c0a6855b018e01fc60a808109ce19541fa802707ee0e9c00f808707d217a459a83330d360c2c6fb80cd019d021e19f8dec8103009c00f80890bd23a2203fc0c7004e007c562855b02a6055c04384e70136020415282ab054e09ec18381d1040201fc239846d025e13641fa8b52825f009c64a8e9680ff136c0138c37030e17a4196807e810f021c097407f80fe027204dc0c7004e007c75383fb0c9a36fc5a9862908360c9c6f8809a82af031c2ad8027003e10142bc808901020fa459a82e682a7031c013801f0ab613bc10e8405011217920a7c24b047d053602b8656825f031c2ad82e7010103de00f81e7044a363a079cdc30625035648c84e311dd02ae2e28666810f009c29085790156021a05cc02706862c7432f83f707ea0ddc1d385e90bf5021e0438b3d06460c9c59985b706f60dfc23e84bb006102ae05c80aa81a3171c2ce40b989b6009c00f8059073e1e241af847101360f3412b841306660d145c780b8815715340138059073e283c20d843708d60fe41ae849f1ac5022600f8396804f0d8c013407185fe178a013c0271296009c04489e1004e02ac4d5807101ee0352055c071018e156c60a865501a21a6c07982d9015503ce03880c70112156c60a865518a6019c126814f004e15b4063855b1472294c12d80f281a315b403880c70112156c32a824d029e0342038c363004e284c1b180c700e2012c06a8027009e021e2bc83fb1b7e16ac209841b064e0c3426c4071804e0d8c5098363004e28e401384ef0af2013a035cd971c1e1772031c2a1158101867058bb507a62dfa013c55b1c92018c03880c70ab60d340a68089182a1954156824d00ce08ac0ea812f01aa071c0a782f104b60cac1c58ae503ba190c31f860f15aa1ae4043806b0e5e009c030886e829f13bc01282e51d0209a41a7412f829a1954126834d0112031c07b8153025e0d340a7814c82a71ef40ab414d80c601c416982d7089501c6063855b029a139c2c68c1507ea0e541b985e900e105360a9842f029909ee13d8e40829b05341a6832f0ab619940a980d5018e137c1948187053a12445c284d101020ae4173805306fe2f2a173c3b305ce09ec18182b08103031c2ad84b080e30a740c38491029a031c2ad8e8906620014185808100e10ca61bc8329179d0de620d8413069a156c0a980d509be031c32b837917ca0df46ff43b3847e0dac19cc25305fe0ac2197c66502a6053427780250cae014c217855b018e0b9412f826907ae094c7214153818e054c2108599167e0a74002832e82a7054c063855b0672061c14e847308da0fd41b984d88673104c19c837987d20dce19f858e86732f9459a833f090d0536063814d163a0ab4033432f88e611b41fa84d9067e0de475b83c700e10cae46e800d11090bc6468800d10f10b4e2d283730e09044e5fb8cfb166103562a9842109d6044c1f7800707e6328419c84e109860e92044c08901a908ae463800d10e1085e438800f1249075643a800d1199071e444800d11c1068e3fe888281a30ecc0d1406380c624b2041c6430c9e35b2031c08301a2018c07bc42109d6155c0638187053a37341fa856280c703dc068808300c6052c1a68153034704bc0a7c5570be2031c06b8c1500ba0fd432b832f065637b401a412f818e33a471f82af049209ec1778caa81ff051c70f814881ef068c068c34d078a018c04183b3069a03542ad80c7182a195434d80d1015627c44f689f3042e274a055c4f9037e02ac6c18513044e2fea068c55b018e26ec12d80f7136e0e2c0ee8ae50afa190406886c9197226f207bc25b1612363432181c71ad205c46c18a5880cf00641a1865f0d56002c1e68067170d03ce7178e2d03560a7c0a2824304562d1206ac023018a108c0a6812f09ba0fac1f18c148113139c079408380c60b4c025893b0876)) (q (ReplayFast.packedGroup 6 0x446069810f89ee0dbc72b8d5f0abe186a080c4f50716076409581ab162e2c7c32483650d6e040431c410d94c21bea030c02509de01845c0402f8012241c1b8802f06c10206008808081ef009c52540af804e04e2045c4e30a4e2a82018c01111ad00ae0188e550055018e008800f10c900ae018806300550226008800f10c5018e0f78057167500ae031808912ea02bc04586f5006217b427a855909c2152c01585bb054e08c42b384510b220c1c5ff83b903a1022e04489750062022c37a40cd8022003c43340af8062016427a80df0e0e0dbc2ff8533007616fc2d087b517de097c12940ab801e220204bc11d022a3a0c2d74089806225d40448097080e17b453c8da9081a0e8c37d851d06ca1f0453240978062101c04489750062022c37d40898062101c04489750062037c2f689bb0176102404b81290772066a04cc01111c10226018840712ea00c4044801d0b12022c036808b012f1024271804f06462a82045c4f5003a16243de8559011600ac2dd83051d26159c117817b031607ea044c01d0b1200c4383806d0812138c3758b830182246410e88ba80c713a422180308077160c0668d5e806300c41a280310076030c0f78009003a1b9426d8661034a30641548235012e37540be87451d560c3c18980af087100c60318a5700c600ec04c808905ae13bc05d8009003a030c13c80f71a4a074c0fc8975153a0a845dd864f0c4a2b54055846717721cac086810f07020d94088811f180230241898031068210c42e780750a9e31b43058507039e0c9429d40ab960222ba04cc03b041a018c4c68063030600ec4da8999003a0264276827102de074c5dd864f15aa268c72989b0813302ac6a64063826213bc337803b0262022416b84ef0012007404c80c301ee34940e9897500c635442fc8bbb0366226a031c0bb05fa018c5294099807604c404482d7151e25d40d988be811313bc044801d073e283c04c8c01082e0e5a09ec4ed04e21b3c1444131830600ec23f80c30012080c60881ef1a4210cc09e8a6314f627640fe8a7514f210342e3813083fb06345338a6b05060a7c52481a8827b00ec0c1820312ea3484061813d03fa099c69080c304220ec44f84211982227b20fec1ef017607f420584650176161c00882fd1356235c56e8381161d07f62328c1113c6279c0fe8cba840700ec106803b0306080c1088a630176007411b825904ee13b4138816f03a6292c144cbbb0ca2193c2e286950d4a378213bca7514960df453c42599b5200ea11bc20314f508460c18997040704f4101803b0186099c4b14203827a00ec0c1846512ea002400e898b1ade0a8420584cd0392342c00882fd023e0e0450088d6827b25d401d8183135a11fc0618211186208b41388463138e10cc204882f027a080a108c0bb12d208944e04203840627ca106c4e9186208dc5cf41fd853e09da0d9c00f04b906be00888dc835b00444714195924212343164183807600241d2415d854200440ca8de70c9d02065858194807736cc4d7803b042225d46da898f018200742c484ef02ba118c4de82a1077635440d886270bf2043c5dd811f03a6315c1ac808112ca237420680511a8e285a0aec9ab134e26b42e384650ca20df40e98c5712bd021e2318086827f138c4e2412f836204fc722403b933600742c4803b135d02ae4d989b1007f0e1c12c403b8a8200ec01f81fd1862294c52e84e9015500fe529803f14b902ae12a83b4807f1ea41c389908077150423f8975007607f42748c3104de09a421980ab1d5a03c401f896711c20044101403f986209a413786d503fa1ea40ae838119ee00fc2678de3013903c634e804e815730c413786d504d213a40fe801d01e204bc219815d138e02ac2058ea08157285c1ce83810155057623182550a3610243d4867f104a1ddc1c083850d1e1a4430a864b0ae615c427185c505c6111414485390b16196c36686d1056606cc50a85cd041a18b2097c2fd09d22a3c23284cd074d00ee2a08975007604bc0ae8aab137e0a8423180c1070e394c68489ff0d0a100c311810f13e2047c1378c7082bb10243d4867f07020e1c348864b154a2eec31681d303622b7448b412f935603045478465054232ec544403b825e01e40a5815d117a118c060800f0306179c1018587070e0c5c304803b13ed057623180c108121ea433f83870d22057432586a709c62704150839d177618b42cd810d0b9206bc0d6848f0b7104be17e89ab025e2a3a1dac4090f5219fc1c0868f0c2a02ac2b943b38d3a05aa01cc0a300710e9e34e8710874b13dc0a743a189aa135c200429398ce1452113c47b00b213441d08b7683170a4c0c585f504a6089c2ba437384b610341b9891c872f030c5ab439588ca0df21c9c38b081a1292038c1d900e10df6150828286f30094277826f00c2315a04cc39f050e16d404c43738d9632e2098c13109490d8e1b7851c86bb046c18940d3804a13bc069822716b50c86280802509de0c841b78e5718122ea4635853e868b13bc337428786860b0458e8e6709b60a1a19fc0c70ab62f041378b5506d62454130866504a50cde0638db2866b31e466f87ac865b026c196413187022154098899486630e1c23080c10db90cbe1bf8bcf03822e545e18bb6865b2e2c64382d1079e0ed2194cb2f064f0fb45a3432388c62b4218cc3cb08ba) (q (ReplayFast.packedGroup 6 0x18603084ef004a13ec2c489e680c717cc71f406193aa04cc535402f8542055a002c55509da23ca000c06100de00bc4d78005002e000418a806300da04cc0a789231252249c2058463064604f44978cb7126901b60688929125e09ec49940638022018c274869d0c0a03545e7837f06760c4c1f6806d00021a8a031c005002e0c5403184ed0aaa09c4706814f0bda33fc0b780e1040a0774174823d0ac20c4c5a3837f0061018e0028063010a080c5e7833b027608444dd89b7134a11644c74085802202644844063800a15642f884f503360ee45e7837f06920c4c30f849b080100be0378011005e180c46c402f80de00440178603118d00be030806f000a00441b786031c6e0c4c19d83ed1a7600bc04280d4805f0fb430180df06de1c0400b803b0936018c01781010a9e046a031c20d11d500160558217001e023c276810d011e04cc2aa84ed001e000400285ed12e6018c09d828f045e17e44618b171141018e00780631166223c73883ed1a35001604784ed062a36bc0a78004811f003c04784e90219023e0078001011e034c066811f022a22d411788c4822b102410e88b304ae22da066c32f019a0452069c00f00221c040698603174221aa069c00f0022180c430408f801e0044000808f01a6047c09c812f118201c44494139801e000409788b5044a2302097c21d1161047e44e889f04f62262069c011001e023c15786bd0271023e069887b011e22140388890811f1404047826310d5040613780c305ca2f04121836b0d360ac46fb8301186903c605e89ea80e307641c686bd053e247c13e849680df26bc030806f09d238cc34e8555095601b2037c06f002e0184038810101e215b42768555026609c47068cff02de05b40e9820502e20bdc1748ab1184608f4122856106260c4419d837f0502058c09788c881e3040407883150c66254c3d4894a8203005c08084ed04e20b9c706816f0176081417b8de1080604a2080c0f109561c3c54640f1818207ba038c061062a053c380807101e207444a940f1855e0672038c0c100061c3c0f9406f80de01c42aa8e3280e301bc068806100de03c4274869d00da38cc2ac84e90d3a013c245807081a313a406840f1810a0c54203836f06260c3c0858c0d0bdd02162a7817c80df01bc030808501e204cc18a86330e7a258a078c4ed1b5e0012072cc7901962952042c0e5137500be137860306de13dc2ac85f10f7a1af415b802f0b4202146e840e589560182002c00509ee0dbc01d84e107ae153c0ef408586b6331c3a7851480df018418a814f00c20c540428407020203c4219806f0202101c06080030d2e07a448e8aaa80df040420384e901a2102406081f101ca31e41b4873108ca0e044f485370242305c037408580c21c040cf81e112a60cbc06088bd062a057420181e90d0e047c48d8aa30c5e02120f4c40b13e1078603081e103a307444a541e1881203040ae419f855e1af40cf831513e218cc39e419f855e1024060815d033b152c384415d819631e4544406180c2266a0abc40d1b35053e276819d1ad6067a037c7030f8d018616b806109de003c037810d89c601ee34e88ba80df018413c800f00f60434037407b84f2003c0f0806f80de220a030c06100f62522087c0bf0dcd03c602d80f081a7037c623407b80c201ec27780d18d3a1c2203dc0611caa03444a6810d1272034c27780bf12aa043c03d892880df0094277806f06862e5c2da86ee81a313bc5ce870880c3034403084e9022100be010802f06de327c1e7852d06b638dc30880a9096a1a1a088c69d0df50406010826f1a2903c627f814e81a3018406884e90d3a1bd2068c06101a203c408084e909c60ecc0618c5703d203b413780e91371040605f807a81e30184274822901e1034603084e9020201c634e813e80c3018408080d109da01c40cf8a6f02660444532863313b2118405f87ac822329445408a6d1ac2277a068c07100c2040437d8a7b14de29e453a8a650c66153c23083551bba1a144ec86d901a2030c0ab407180c204043808a7b14de292c301815d11fd018613c8111020208d44d7810d00c22a344f88aa3155602fc6bf4061821a0b5c030825500e22a244f68aa501b311846ee407181b227844f9807113a508d611a84ef173a1bd211ac4ef046a2e74036423583c204442778101173a138c027813f02d60e4c55041e1804a13bc62b80c304de07842c08bb505ae0fc2088c1010221043627782c106f104060808adf0219040611a8e550e1608dc532810114e908de72a86fa846b101c1b183210df5036620680d88077357c1e7803a845f0e24194421d871210241938af4840701a410142118276297c3d88aa4813306b42458098841b2e8447a8d1b11c9080e1bf81fa83fb39ac38441fb80a6070427c8bc90a2907be00186971c6e13dc0f741f389f21c04542804f03b61ba454641ef86de0cec1898b7907da0f72066c00f00220004066886b04f621b20edc67d0d2e0e420e8c955129a0ec44a741cf87120cd20d2c5e70bd62afc34186b0820707641c68497063e040c0ed418b871a07641ff8b168307016c28280c1081207ca0bec4e909fa13820bdc4db085100be0178df882730cbc0078011019a219416c885c82630e243b5412b800619f412380cb15250476007887c8087010c251411189de044208ac32f00c5) (ReplayFast.packedGroup 6 0x20c006892d136e2e7c088836506ee1cac26c8689024e2d3c4b14111861e30346fb410f883e1202086cc1507ee311468940f78656020c07b887a813f25cc6c18cab03ca027a083c30918ce37ba05ec1eb0f5e027203bc077017902be057842e820b0aac12140e185620c0c158824d01c102f605e842e820707fc1d585db0a7102de4cc89a3136a020c05b410186de042c71b83131c2e100207ec719134d03de00688d281d713dc1b78c4281cb2624114899081c30c141628d3481b70aa425940d58a8e2fec26a8dcf183d034e15084670dc503462b5810e819b030471140cb854a00d2064cc670289031658285f91ad902f60a580af86fe07341b38c3b0eae28f40c44099968e367c1f6868515d21b82049c173114d020e1ec808280c70034031408f94a6226c15c88f681170034145408988122d0a018c03112e101d60158a3e80e306bc4bb406f8dfe25ba036c54901d501ae6288000805700ac000406380061a2434b8092808f13e402340618452395c2f785d100760c14349405388c21172023c05306fe0bec0e0831300ea145c24e82c70b8500161c480c70ab60c62000c975000a000427186651261001600280010ab638ca002c005008e00040308be104e2018c5aa8403053e01ac24b89ec80d70004030827119e2031c2768e5f1a1a2f84002808f00da256a030c00101b6001402380c700d601bc0308071067e278c271848913e901c615680c7004e138c0388dc9086a36fa038c9fd042627ea030c04700de01ac00080050116031c3de86b500e2138c030800f027602643d88b17031610f41de833d0c9219a435b86c3042a0802030c0c700c2022407e89e48133076424b8e290cee12b43418b4112bd01be0358001008e01bc04c40898206032a037c55b018e1ef423b850118361ad42d88403053e125c045406b8002036c0028047018e02bc035806f067e27e44f184670d1a100c2718dbf13e901be0008047000a036c057806b067e031c03784031b7e05aa037ce290cee1a0c4b4813112bd01ae063806f0112256a002c00100d6018c2018005008e09c45aa829f092e031c17380bd001e221205ec001008e01ac00280630806031405e815c818b09c45aa8cf1063a031c17384ed1a1a063467386af05620a5c322406b815e0014023800100d6100c207818708b626fc09080bd071a07642978d3716ce00cc486406b808e0014000806b0cca1c4a035c38d03b2063c714406384e22d540c382b51bc10016000800500c6031c1738271008e156c74780bd080601ac0628a55113a003c0e740c58196003c43d406b883a09c45aa80c719e214f430e8e6b05090016000806319e213b413880c7063a339c3578297000a2d541738d0d0c8a0ac2031c001004e02bc1048063008e036c4c98121018e01bc03580c508060a740c3845b0192004400789c7019a0e2459487e5053e165c5a5869b0fc503260358121017a2d3c6a78689053e2d2c34d80c902622a4c1c687e50b2e1f8a064ca95192e2aba062c1210192009c0628011001e271c066838908ce1f7421a87de819b22d46d8890c818b02f40954063808e0004013840f00c60d341c48247041219e458880c500d6103c064802701b6048424a87e50fba09542b7843519de1f8461b85610aed03160138209081e032406387bd02261ad409084950fca1f7412a856f19de2f9c3f040638002018c0358027015e082402380db024226b44d3838d0b8e1f92031c0af008e000406380bd018a103c03180e4818b00c4676898a815f000404dc4470133156c042c09b00fb13dc1b783130c360f3c29440478002011c27480270221011e000807d010a011c0638027067e03144ee40478002009c53a8047069a00041c5807d0ada01ac04280270412031c19f89df0b8e119c424843509c636fc4ed4085808e000403e80850132031c01380af150229fc52682e708be003c45440af8242009c1c580cd001e02bc233827f0a5e0a7c7368a4e819b0e2c6ad81e314a102660638027013229fc062ccf11cbe13b413886af1b9637947474099818e009c1c580990022003c057827f053e2d5413889031b6222aa057c0c7004e2a0c17388ac813302f4063802703c6325c541845b19e213b413886af030e37246f24085800201f40138047069a082406d81210ada01ac042802714e902161c587e50b8e009c53d407d815e0002030c1d907160184082810680c3156c1c581d90a5e247c22d829f175d011e030807d0002009c5328001010a000401389d9018e011c186406180fa000406380db013215b46788061063a339a04cc0c7004e01bc22389d50113011c137868704c20c2c657407d8002031c013807d019a02245358cf11a1a397c2768271011f1abc6e5829704a5022600080c7004e023c07b80990022034417380c50111034601380c51205023e0638027043617f402d845b053e023a066c00100fa03340138a64819b02142b6806b004e036c06880110242034c06a82a1019a07642e387c90fae3a1c50d40d5804e031448240d3804e031447840d181ee026601380bd1612193c04c81b11a5218b45404099804e0264066c0c51201026605e8b090c9e356c6c88381171e2412042c05b0109023e6a78011001e1f640628862810b009c196407d818e009c2238e6b00f901be0638e31177e0abc281812d02c206e2036c4ed1ad5)))) (q (q (ReplayFast.packedGroup 6 0x25d2047c665011b000c1a8897480ef06b44bc404d80b603aa024c2990285010e1b381cd085e0dfc5e784f5008500ee1b381cd015e10bc1bf8bcf09ea281c0214003829601dc01d855909ea012400182af023e06fc679857f19561ed40a282ef051a08640f28206809303fc2ac82510b76159c2a582ab028e0a6c708400d861215141494003807613d42ac807700060dbc06f8109005a02a42de822118ce160a001c03b0ab217c403b814b001a000c0478069012e035c278865f163a0d0c00c85cf1c36114c026804915de0ccc0bf8171016a02345638a5701ea294a04bc08f0006003401d84f50ab201dc72480b701760b6c04b80c5055617642d885ad015211e408484b70a1e14240a2853902e2074c52581510c8626340cc8992811f052c06580af0006023a065c1030007003401d85590be2052c0698003019613c415e89a4819700ec2ac84f500ee146c72480b701760b6c04b80c5055617642d885ad08b602a423c85cf096e0c4c1b2850f0a12051429c817103a605443218b0515aa0d4c07e81db132d000e06980c10006034c0658acd01ef097454440cb829602bc00180d3134a04340894003829602bc069800d0076156472480f70346041c05d80c30346000c34b85e7157e146c1cd8c5b0196279a07bc03b0ab2034c006802d0076156472480c101ee0404083c25d14c9040607b8b090c860e6c01d8a870ab213d45468223070204043da825517d605540b881d3028a319c2ec85ad0a1614e2080c4f5053e0aac560830918ce074c51e85130b3e14e207bc14b015e068a072c63d152d0316041810718ce0a9c12685bf05a902de041855909ea2a1c08382ab0bb208843da85ad01520bbc23c85cf096e0c4c2848538805b092463b823e801b00ec2a8800d149600ec03b860501ae03940068a570182262c4c880f70455003601d80e50c0a035c2a880b7018200b4062800d159a2672006c00d132d031606180c100761814072856d018a2b3408b40c581ae0cac062810f03a900b601d8a8702220b741248309147a319c0a2817109ea144c2ac810101ca02dc3028551024218f45f582550f6a167c0168403025229d2090c03b150e044416e8249061228f4633875706ca05140b8860501ae15642f8832b018a075c68186890c7e192c0cb829f0f6a15ec64e845b06a62692072c08300d20484072824d020208b411881070baa327401680a906ad03960a480e518cd04860418a870222041a05bc03b00ee15442b68595016d047e12681bb19610036006887c82230aac13687b481eb264c0c98d7881cb1564155826d0479003600680f711a900ee072825119ba00ea072c03b01ca035627c81bf036e020c0a4824d180a041c06a82a903ea32aa072c03b029617da070c4d701e9018e65f83ac807b31cc216831080770384031803b00c6146c01e811101ca185c0a689928223040c01ec9bd007a018c1b78313019e0fb40d5819480770dbc01d83131b82033a04ac4fd1916317c1648493012a089a087c67d0d2e316a086c0c5065504261ae830e8203312468740ff81be373201ec03d01c3018c6e68055801203aa01ec06301c203fc01e807700aa191c73385cb02f60dc4637811b141e35c2070c06300ee038407f80191cce0d0c1438b1d05763ad4229817f016903fe03b8a9d00c601dc27b8e3706de0cec18980cf14de33540d5835b07020c6c33b864b0c590386031806100ee04040314083849230e2031c06314a6038404182bd085e0384031808e8107018c0418a4a81c3040c031c0830296034c0318dcd0a9e2d841288149043e03fc4cb810f0ace143c32f80e081ff09440a4854f021204345b08109030209440a481ab02e2373406180ff13be34640c98a8119862a0a07fc2510292319c0d580ff1c2631641f6819481ff0944661826d17da0a7c0c881d71339038612880e101fd018e4d280630106044403b80c3077e10644cd411181a610bc44182b911b5018e21789a50222034c15e89bd1106018c08ac0bf12c5018e03188da82271a5c3448ad68223020c4cd410f85362d942138e12821b0afc32f8b1d0a1e3622084cb6104a2052410f814b0312038617f8c7701c22fb2082c875088221c2041c083131d040e03b8a568107269404180d3020615545a489b682072d0c20489ba81a701dc4d740cb84ba2d0c19584090c0a071a03bc07700fb009c4cd40778caa0924126855b00ee01f4157809f1c6101f603b84470ab6009c0a585f1017a13c403e898f134a001449640bd8caa0924126855b018e30541fa83f719120c246338a3d0eae0ddc065407d89ea1954124824d0ab6031c60a83f507ee01f42a1837707320a4c179810480fb031c26c8b3505f20eac2eb8221017a0c2203bc55b047601f403b86550492093411d855b037e13e44b98483180a28f45fd852b06120aa46554077937a26944c78083000a156c0638c150caa01dc1fa83f700d2136417c810d125a26dc30289bb01a6095412d810f12c5034e32a8249020604441b280d30e5606ac0844111861e033c19d81ab18ce18b413581108207156c0638c1507ea0fdc03484d905f21954126824305620ba4081809d02260d94286872b02130514084868082270c3c067833b008206ac6d1862d0223258c3248abf199d01de4de89a50caa156c0638c150d360fd41fb8077004e220c4c788db000a) (q (ReplayFast.packedGroup 6 0xbe058804f0052263c01d840717b624b401789bc8053001c01d80c7005601ac05880290d021a3c0388ad701be26aa038c0290d1e1a0406380b10d422b5c03880df14c901c61f680b1018e00ec0158007018639c4049808b1106184c0bc807100be08b40fc81668127031c06f88d680532afc027899b0162031c01d802b1c32030c6678c5b067600a41888b63174a220a027c0070076031c015806b137500ee05880930186031c01d804f139e289c205805514720c8c515807904ce28b2027c093016602d42ac8055009e28e205ac093018e02d406f8a36816b031c06f80c708fe024c51c80b3007602c40618d75009e261c205855504720a84219883c8167024c01d8a30809f024c6ba80b108160c8c0278982814b037c51c403b807602c404980c701be28e423180a5016a02cc4c240b5857e0bc412e40b3857a0bc46ee40a58186024c4e8403b871e024c0528a390162024c44b81b3007625aa058c0c7135d01ae04a827100d5024e00a898e809f013c5cf406d84ba28e2000c01d00010096013802b03960b5c277802500da2ed40bb8092815302a44c040ab947a1434055405389aa0ddc08480530a3902be1d08618815b16f428781088157051461d81888147138c4ba4097812e28bc1c58a32812f0e341c48a3a812b3864276855504e238840a3823d000e303c0a44089849a09442aa82850112090a035c25109da0a140ac816e806f005c0bc815f1c32030c1378943006e090a02cc613174601ac0e2805918ce005c000817902be09a435480708127332c170408f861236e407440719c3205e400b8071174502260ac82ed069e05a2037ce1900de0322040ce19010234fc06d4085828e05240e5834e810334fc0408cab17fa3132040c1f1195501fe01584e91d35012606e80e716de0a54024407b804228a4076830904ca13a4076834f02d901e60028b3880af015c25781a902ca0902039c02b066e0002038c45718f60384362406f82ea319c1a785bf17fd01b663b827518cd017e70c8c671745016664d803680a72cb4002c04f09ce001427289bb009e016404b89af02f6014c4c788db0022060a02cc9af018226bc0298059009e000c4ba804b137a119420483df0d1e2afc5ae833b061e0d941db89a480b313944dd405389ce266a027c4e9130101061b08c5506bd00e66838360806307041bf8bcf03f60f445db401b9cce018464383fd1cad005604b8005002a00c41c7801b018200e42d4892c8073000c38d82168037007c56284410b6a006c1a184251639006e05d804109c6006c09b80f6803702ec27381230752006c1c1833b02e600e2020c00f110500c600a8097000a00c458e83ed11b606c40ca8033809626f2018c8830062236c0b9869f136d00c627384e30d3a26e200dc4e700f500560028027135d00160028015125a006c001897506ea1c6c02588db135e26f40d880cc8037156c001897500960212002c015000a266c05d800312ea006c0198928803702ec001897500362df41c486430c9e088c712813515b5006e06180c7000625d4025892b126a099c491400593360054002800312ea00c400d804b135a12e42a7813e8063000c4ba892d006215542a786f509c6270c24589a880671c6c2d44031806226941c48052806312e44d1401b800625d40258954800b000c4ba801b000a39ac027401b800607f44ba4015812e005404780df1336030c02580bb000626bc019801b00620a2c09b89e28067012c05d8003003600c41cd828b0c0a35f2018c0070176002417e80311ade26b4056840b08ca0a8457b81250391006e0618b430816258a00ac08f002a025c00d803306ea2b245b9805f009601e4020811d00b205cc4cf8997134203444ae4059914606d445580d911590106025804102e601644b180bf1ad22c140ed40599356271c13389668083012c082806f10fd00ce5648b73008222044d9896102e600cc2424041815629c445280af13ae05cc07d401b809601b45c1807100b2235402080af003621f41e4899c80832e0c038805911aa000c16985a3026e138c020854f14f901665c18059009601cc2d189b703ae1a7c0b98889111610246ed852480e72e0c02c885b11c205cc204836f1716317c1c088dd03ae39a2038cb83110205cc2d180b480db26bc4cd806d002212ac4dd406d91ae022447040418126020200dc01b0129005602080b900b2000c00a85ff05a218140a940418aaa023c0388097008201445b98ac900da2d245e7833b0aaa01cc057811d016d01ce025855500e60a044b281150c7901ce00782fd10ea01be133888a80db01b42aa8b49179e0cec0558555110205cc07280f103ae2b0c059829f0146090c13680728083012c0368555031a000c0378ca704e603bc00d824f1c3a0ac46fe867305d62f5c34580f90856010404e8cc300c50106058804115dd01be2aa800300fe01bc0578cc3016f18f44ce407f80961554001820f00fe02dc661863d0516259205bc03100ee099c264407f841e15542b681850c7a01fa05ac9b10d3e2362040c0810e6a2faa038c08f00e22b241bf8bcf02120c4c2278e1680e306340018097009601c465380ef05860ce2038c55500061814107807100de02d2038c003016a00c4008807111b2089426440b58c7a1bc429a804b09c627d45568267152102be4cc80bf12b902a602580978006) (ReplayFast.packedGroup 5 0x7c00884610cb226e400c892c802300444dd401f80660012008c9b70022008c198801e80470014001897509c6266c32e89b8803f003c4d74011800a000c0198974801f1994004c08d000b00240408004801301cc002c009009a28e40088a4708c2001400780198182012a002c941009a28e40048011148e0014060822e8023003c0048005009a28e405a80c319da250412884a70e1d00260048075005e003e0048a3f098225d4336800f009a001418a80551282026451c400f898225d4002804d147206fc0fb894107120262002ca31000a007c00c802312ea0cbc0078025009a01b2007c00f0022217a002c0bb007600940268a391462002402b8005089203040434057807602ec224804d1472009402b89411d5e290a02bc0bf1461012e27c854f00ae0bfc18383030096092c05c808f053e0a442d9856907da1b5a01dc02312e90096011800900e9008e5188009017e009458e80670106008c5b14025946202fc4a08009009a28e40de802512fe0bc47574025804a291c0048079130500962ca802f0bed008e011800b005e02c2004c0090146156c012855d015217da012c55d01aa140c08f80c300760abc124809e800f001c0124049800e0122044c0070111023e003808e80af001c02b40c3800e1b1a016c007005902fe00382328177001c31840b9800e03a205bc0070dd5019e0038066816b001c10540b3800e1ed2058c007083100d60038034814b001c1104097800e070a049c00702b5022e0038c1480ff001c3ec407b800e150203bc00717e901c60038bd480d7001c543405b800e1ef2020c00701c5002e003800a8073001c121401b800e153c02d81a70a0a006c1b785ff0072135424885c10082324402b400d89e6003202ac0971279013e03d807e8097001c647403b800e38fa018c4db0c3d00be0038dcc80530d2c15d40098cca2912003cd3d016201540148007005e031c1b640078062001c01d8029018e0024027806b01be28e41a3804b1469013e0188007018e029401880070096099c518404b8062001c01d897503660af444b4031800625d402580550062000c0148009009e01ac12e83af121d01ae1d78076809f00440258055006209745474031800625d40178029173a031c06f84db08ca00bc2a7804f006209745448373151a389c2668a64806300bc2a7804f0052004401888da809f00a40638047800a0a8a017c02f000e260201dccf3005100be02a8029005e33b4023402f800625d427188df07b626a2003c029018e001c004802b1a7e386466d876706120aa413481ed181608f40a081a0805334f4058804f007600a4277898f005e26dc1ca84431379))) (q (ReplayFast.packedGroup 4 0x7e00080ad0a0e143c28580f28017000401581491876002c166804f05ea007c60180ce80170004004802b028a05d401080230092002c2c1805d186202445ff816e804f002404b832100b90096000800f0055008e000802b04d2009200bc001041d003e01b8e19002e05e4007802300fd009670c802480130634001c98f0012153c0138002801300244c740278002011a012cc67010a029c0a2400f801e0162011c45700ca2e8a00dc24d0125004e00084f706de38dc085834b09a232fc0298dd906b5003e000802b0106004c0bc8c3300be0044520400d800200ac13880890129001604e80a100a224fa000c0050002003a002c55b001e38cc04d800d00fa00144dd89a5137a00fc4db400f801a00544c0400d801e263a000ce5f04e233c40448000800b00340028974801b147c27a85570116006c1fa800d018a01a459a80a4801b02f40118557005a01ac04583f50be2009c2788025006a0ddc2a1830f001a0f0c15582f3016500962ab85f10046009c05e84f1005a01ac04584f507c20294633800d061205141bb8499015601dc10c84bf0a71008e2ab85f11c66007e02d806e8037046416782ca803302dc021401183ce07e4184400589c619944dc400380220014001897509c6003c00d89b88023269400789af000a000c4ba84e3136e) (q (ReplayFast.packedGroup 3 0x24002802b0032001c49681a30016266c04b802700c20172005c3150016004c0068017034900360008a8480170a2c4b14005800200ac011801d000a266c5da81771702002c0084005800200ac0078001062a008c618802b00f602dc00e801b00c638640068021001600f40ba801f00220b7c0b784dd00722b3c04e8005187a39ca010c001004600ac0498e19028a059c0af8b6b05d200e200fc045195a0c4200dc00109a2133c014400b8002006c0154007800200ac01080230016001c0e5804f003e00b41bb837b00620c44038834a8063000401080230b9e046c2008aef08a60102016c00100560c3c1898031015d) (ReplayFast.packedGroup 0 0xc0008980800700540014001800200ac01780250002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19927 : (runProg 6 (evenMask 217) (s19927,get4 s19927 0) p19927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h10 h13 h50 h52 h66 h74 h77 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6209 u10 10) u52 52) u74 74) u116 116)
  have u80 := (R (R (R (R Z6210 u10 10) u52 52) u74 74) u116 116)
  have u64 := (R (R (R (R Z6211 u10 10) u52 52) u74 74) u116 116)
  have u128 := (R (R (R (R Z6212 u10 10) u52 52) u74 74) u116 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19927 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5395,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1196,Z7493,Z1196,Z1196⟩,(R Z2185 u74 74),Z3337⟩,⟨⟨Z320,(R (R Z6757 u10 10) u74 74),Z320,Z320⟩,⟨(R u32 Z1418 32),Z7793,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2347 u77 77),Z3663⟩,⟨⟨(R u13 Z628 13),Z7005,(R u13 Z628 13),(R u13 Z628 13)⟩,(R u96 Z1645 96),(R u113 Z2724 113),Z4777⟩,⟨⟨Z1029,(R (R (R (R Z7221 u10 10) u52 52) u74 74) u116 116),Z1029,Z1029⟩,Z1977,Z3047,Z5056⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5570,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1241 96),(R (R Z7556 u52 52) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2229,Z3445⟩,⟨⟨Z352,Z6828,Z352,Z352⟩,⟨(R u13 Z1486 13),(R (R Z7837 u52 52) u116 116),(R u13 Z1486 13),(R u13 Z1486 13)⟩,(R u112 Z2389 112),Z3715⟩,⟨⟨(R u13 Z735 13),Z7036,(R u13 Z735 13),(R u13 Z735 13)⟩,Z1796,Z2807,Z4913⟩,⟨⟨(R Z1089 u81 81),(R (R Z7264 u10 10) u74 74),(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2018,Z3141,Z5172⟩⟩,⟨⟨⟨Z185,Z5777,Z185,Z185⟩,⟨(R u89 (R Z1305 u81 81) 89),Z7617,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,(R u48 Z2253 48),Z3503⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z6879,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,(R u32 Z1535 32),(R u112 Z2434 112),Z3825⟩,⟨⟨Z920,(R (R Z7101 u52 52) u116 116),Z920,Z920⟩,(R u98 Z1846 98),(R (R (R Z2866 u52 52) u54 54) u64 64),Z4934⟩,⟨⟨(R u118 Z1131 118),(R (R Z7289 u10 10) u74 74),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R u112 Z2058 112),(R u118 Z3201 118),Z5225⟩⟩,⟨⟨⟨Z260,Z6719,Z260,Z260⟩,⟨(R u89 Z1389 89),Z7683,(R u89 Z1389 89),(R u89 Z1389 89)⟩,Z2312,Z3572⟩,⟨⟨Z561,(R (R Z6915 u10 10) u74 74),Z561,Z561⟩,(R u32 Z1580 32),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z3874⟩,⟨⟨Z980,(R (R Z7181 u10 10) u74 74),Z980,Z980⟩,(R Z1922 u97 97),Z2988,Z4996⟩,⟨⟨Z1175,(R (R Z7371 u52 52) u116 116),Z1175,Z1175⟩,Z2110,(R Z3260 u128 128),Z5289⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5406,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1200,Z7505,Z1200,Z1200⟩,Z2203,Z3352⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R (R Z6762 u10 10) u74 74),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),(R (R Z7804 u52 52) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2361 48),Z3670⟩,⟨⟨(R u13 Z637 13),(R (R Z7010 u52 52) u116 116),(R u13 Z637 13),(R u13 Z637 13)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u118 Z2774 118),Z4847⟩,⟨⟨(R Z1040 u116 116),(R (R Z7229 u10 10) u74 74),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1990,Z3051,Z5067⟩⟩,⟨⟨⟨Z141,Z5576,Z141,Z141⟩,⟨(R u96 Z1247 96),Z7570,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2233,Z3452⟩,⟨⟨Z360,Z6852,Z360,Z360⟩,⟨(R u89 Z1503 89),(R (R Z7841 u52 52) u116 116),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u48 Z2403 48),Z3756⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z7045 u10 10) u74 74),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,Z1800,Z2819,Z4922⟩,⟨⟨(R Z1094 u81 81),(R (R Z7269 u10 10) u74 74),(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z2022,Z3147,Z5193⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5831,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u89 Z1335 89),Z7652,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2273 112),Z3519⟩,⟨⟨Z512,Z6885,Z512,Z512⟩,(R u96 Z1556 96),(R u48 Z2465 48),Z3855⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7139 u52 52) u116 116),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u98 Z1859 98),(R u113 Z2921 113),Z4950⟩,⟨⟨Z1138,Z7308,Z1138,Z1138⟩,(R u112 Z2067 112),Z3224,Z5234⟩⟩,⟨⟨⟨Z283,(R (R Z6725 u52 52) u116 116),Z283,Z283⟩,⟨(R u89 Z1397 89),Z7773,(R u89 Z1397 89),(R u89 Z1397 89)⟩,Z2316,Z3613⟩,⟨⟨Z565,(R (R Z6926 u52 52) u116 116),Z565,Z565⟩,(R u96 Z1600 96),(R u113 Z2614 113),Z3879⟩,⟨⟨(R Z984 u81 81),(R (R Z7187 u10 10) u74 74),(R Z984 u81 81),(R Z984 u81 81)⟩,(R u98 Z1951 98),(R Z2996 u114 114),Z5030⟩,⟨⟨Z1181,Z7376,Z1181,Z1181⟩,(R Z2134 u97 97),Z3320,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1210 32),Z7532,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2214,Z3395⟩,⟨⟨Z340,(R (R Z6773 u52 52) u116 116),Z340,Z340⟩,⟨(R u96 Z1446 96),Z7812,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2375 112),Z3701⟩,⟨⟨Z671,(R (R Z7016 u52 52) u116 116),Z671,Z671⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R u118 (R Z2781 u114 114) 118),Z4866⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R (R Z7234 u10 10) u74 74),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2006,(R (R Z3103 u116 116) u128 128),Z5108⟩⟩,⟨⟨⟨Z156,Z5680,Z156,Z156⟩,⟨(R u89 Z1286 89),(R (R Z7599 u52 52) u116 116),(R u89 Z1286 89),(R u89 Z1286 89)⟩,Z2238,Z3460⟩,⟨⟨Z386,(R (R Z6857 u52 52) u116 116),Z386,Z386⟩,(R Z1516 u77 77),(R u48 Z2410 48),Z3762⟩,⟨⟨(R Z775 u80 80),(R (R Z7050 u10 10) u74 74),(R Z775 u80 80),(R Z775 u80 80)⟩,(R Z1812 u97 97),Z2831,Z4926⟩,⟨⟨Z1101,(R (R Z7274 u10 10) u74 74),Z1101,Z1101⟩,Z2026,Z3157,Z5197⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5849,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u89 Z1342 89),Z7659,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2280 112),Z3525⟩,⟨⟨Z525,(R (R Z6904 u10 10) u74 74),Z525,Z525⟩,(R u96 Z1560 96),(R u112 Z2474 112),Z3864⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7160 u52 52) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u113 Z2930 113),Z4971⟩,⟨⟨Z1142,(R (R Z7326 u52 52) u116 116),Z1142,Z1142⟩,(R u112 Z2074 112),Z3248,Z5256⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z6731 u10 10) u74 74),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u89 Z1401 89),Z7780,(R u89 Z1401 89),(R u89 Z1401 89)⟩,Z2332,Z3619⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z6973,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,(R u96 Z1604 96),(R Z2626 u116 116),Z3883⟩,⟨⟨Z989,(R (R Z7207 u10 10) u74 74),Z989,Z989⟩,(R u98 Z1957 98),(R (R Z3023 u51 51) u57 57),Z5035⟩,⟨⟨Z1187,(R (R Z7386 u52 52) u116 116),Z1187,Z1187⟩,(R Z2159 u10 10),Z3324,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5559,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1232 96),Z7548,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2224,Z3432⟩,⟨⟨Z348,Z6821,Z348,Z348⟩,⟨(R u96 Z1456 96),(R (R Z7820 u52 52) u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2385 112),Z3707⟩,⟨⟨(R (R (R Z720 u74 74) u77 77) u80 80),(R (R Z7024 u52 52) u116 116),(R (R (R Z720 u74 74) u77 77) u80 80),(R (R (R Z720 u74 74) u77 77) u80 80)⟩,(R (R Z1786 u33 33) u51 51),(R u118 (R Z2786 u114 114) 118),Z4903⟩,⟨⟨Z1070,(R (R Z7258 u10 10) u74 74),Z1070,Z1070⟩,Z2013,(R (R Z3126 u53 53) u57 57),Z5136⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5692,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u89 Z1299 89),(R (R Z7606 u52 52) u116 116),(R u89 Z1299 89),(R u89 Z1299 89)⟩,Z2242,Z3488⟩,⟨⟨(R Z405 u80 80),(R (R Z6870 u52 52) u116 116),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u32 Z1531 32),(R u112 Z2430 112),Z3821⟩,⟨⟨(R u50 Z899 50),(R (R Z7062 u52 52) u116 116),(R u50 Z899 50),(R u50 Z899 50)⟩,(R Z1817 u97 97),Z2837,Z4930⟩,⟨⟨(R u118 Z1125 118),(R (R (R (R Z7280 u10 10) u52 52) u74 74) u116 116),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u48 Z2035 48),(R (R Z3184 u54 54) u64 64),Z5202⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5871,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1377,(R (R Z7674 u52 52) u116 116),Z1377,Z1377⟩,(R u112 Z2287 112),Z3533⟩,⟨⟨(R Z538 u3 3),(R (R Z6910 u10 10) u74 74),(R Z538 u3 3),(R Z538 u3 3)⟩,(R u32 Z1573 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3870⟩,⟨⟨Z969,(R (R Z7175 u10 10) u74 74),Z969,Z969⟩,Z1911,(R u113 (R u89 Z2937 89) 113),Z4975⟩,⟨⟨Z1164,(R (R Z7364 u52 52) u116 116),Z1164,Z1164⟩,(R Z2105 u33 33),Z3252,Z5268⟩⟩,⟨⟨⟨Z300,(R (R Z6751 u10 10) u74 74),Z300,Z300⟩,⟨Z1406,(R (R Z7785 u52 52) u116 116),Z1406,Z1406⟩,(R Z2343 u77 77),Z3647⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z6978,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,(R u96 Z1608 96),(R u118 (R u113 Z2714 113) 118),Z4737⟩,⟨⟨Z1018,(R (R Z7214 u10 10) u74 74),Z1018,Z1018⟩,(R u98 Z1963 98),Z3034,Z5043⟩,⟨⟨Z1191,Z7394,Z1191,Z1191⟩,Z2168,Z3328,Z5357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z5396,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨Z1197,Z7494,Z1197,Z1197⟩,Z2189,Z3339⟩,⟨⟨(R (R Z321 u3 3) u5 5),(R (R (R (R Z6758 u10 10) u52 52) u74 74) u116 116),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),Z7796,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2348,Z3665⟩,⟨⟨(R u13 Z630 13),Z7007,(R u13 Z630 13),(R u13 Z630 13)⟩,(R u96 Z1648 96),(R u113 Z2725 113),Z4778⟩,⟨⟨(R Z1037 u116 116),(R (R Z7223 u10 10) u74 74),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1984,Z3048,Z5061⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5571,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u96 Z1242 96),Z7562,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2230,Z3446⟩,⟨⟨Z353,Z6848,Z353,Z353⟩,⟨(R Z1488 u25 25),(R (R Z7838 u52 52) u116 116),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u112 Z2390 112),Z3716⟩,⟨⟨(R Z749 u16 16),(R (R Z7037 u10 10) u74 74),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1797,(R (R Z2810 u51 51) u53 53),Z4915⟩,⟨⟨(R Z1090 u81 81),(R (R Z7265 u10 10) u74 74),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2019,Z3143,Z5177⟩⟩,⟨⟨⟨Z186,Z5817,Z186,Z186⟩,⟨(R u89 (R Z1306 u81 81) 89),(R (R Z7619 u52 52) u116 116),(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,(R u48 Z2255 48),Z3505⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z6880,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,(R u96 Z1546 96),(R u112 Z2435 112),Z3831⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7103,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u98 Z1848 98),(R u118 Z2869 118),Z4935⟩,⟨⟨Z1133,(R (R Z7290 u10 10) u74 74),Z1133,Z1133⟩,(R u112 Z2061 112),(R Z3207 u128 128),Z5226⟩⟩,⟨⟨⟨Z261,Z6722,Z261,Z261⟩,⟨(R u89 Z1390 89),Z7769,(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u13 Z2313 13),Z3575⟩,⟨⟨Z562,(R (R Z6916 u10 10) u74 74),Z562,Z562⟩,(R u32 Z1581 32),(R u50 (R u49 Z2531 49) 50),Z3875⟩,⟨⟨Z981,(R (R (R (R Z7182 u10 10) u52 52) u74 74) u116 116),Z981,Z981⟩,(R Z1923 u97 97),Z2991,Z4998⟩,⟨⟨Z1177,Z7373,Z1177,Z1177⟩,(R Z2130 u97 97),(R Z3261 u128 128),Z5290⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5407,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1201,(R (R Z7506 u52 52) u116 116),Z1201,Z1201⟩,Z2204,Z3384⟩,⟨⟨Z329,(R (R Z6763 u10 10) u74 74),Z329,Z329⟩,⟨(R u96 Z1440 96),(R (R Z7805 u52 52) u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2362 48),Z3677⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z7012,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,(R u98 Z1749 98),(R u118 Z2775 118),Z4860⟩,⟨⟨(R Z1041 u116 116),(R (R Z7230 u10 10) u74 74),(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1993,(R (R Z3078 u52 52) u64 64),Z5071⟩⟩,⟨⟨⟨Z152,Z5583,Z152,Z152⟩,⟨(R u89 Z1281 89),Z7574,(R u89 Z1281 89),(R u89 Z1281 89)⟩,Z2234,Z3455⟩,⟨⟨(R Z379 u16 16),Z6854,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u89 Z1505 89),(R (R Z7842 u52 52) u116 116),(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u48 Z2406 48),Z3758⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7046 u10 10) u74 74),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,Z1801,Z2820,Z4923⟩,⟨⟨Z1095,(R (R Z7270 u10 10) u74 74),Z1095,Z1095⟩,Z2023,Z3152,Z5194⟩⟩,⟨⟨⟨(R Z190 u66 66),Z5837,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u89 Z1337 89),(R (R Z7654 u52 52) u116 116),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2274 112),Z3521⟩,⟨⟨Z518,(R (R Z6895 u52 52) u116 116),Z518,Z518⟩,(R u96 Z1557 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3856⟩,⟨⟨Z936,(R (R Z7146 u52 52) u116 116),Z936,Z936⟩,(R Z1869 u116 116),(R u113 Z2924 113),Z4951⟩,⟨⟨(R u118 Z1139 118),(R (R Z7314 u52 52) u116 116),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u112 Z2070 112),(R Z3234 u64 64),Z5248⟩⟩,⟨⟨⟨Z289,Z6727,Z289,Z289⟩,⟨(R u89 Z1398 89),Z7774,(R u89 Z1398 89),(R u89 Z1398 89)⟩,Z2326,Z3614⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z6928,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R u96 Z1601 96),(R u113 Z2615 113),Z3880⟩,⟨⟨(R Z985 u81 81),(R (R Z7202 u10 10) u74 74),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u118 Z1953 118),(R Z2997 u114 114),Z5031⟩,⟨⟨Z1184,Z7379,Z1184,Z1184⟩,(R Z2135 u97 97),Z3321,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5488,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1215 32),(R (R Z7540 u52 52) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2217,Z3424⟩,⟨⟨Z341,Z6777,Z341,Z341⟩,⟨(R u96 Z1450 96),Z7813,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2376 112),Z3703⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z7018,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R u118 (R Z2782 u114 114) 118),Z4876⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R Z7236 u10 10) u74 74),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2007,(R (R Z3104 u116 116) u128 128),Z5113⟩⟩,⟨⟨⟨Z157,Z5685,Z157,Z157⟩,⟨(R u89 Z1290 89),Z7601,(R u89 Z1290 89),(R u89 Z1290 89)⟩,Z2239,Z3463⟩,⟨⟨(R Z401 u80 80),Z6859,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1519,(R u48 Z2411 48),Z3763⟩,⟨⟨Z883,(R (R Z7051 u10 10) u74 74),Z883,Z883⟩,(R Z1813 u97 97),Z2834,Z4927⟩,⟨⟨Z1116,(R (R Z7276 u10 10) u74 74),Z1116,Z1116⟩,Z2027,Z3158,Z5198⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5852,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1359 u74 74),(R (R Z7661 u52 52) u116 116),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2281 112),Z3528⟩,⟨⟨Z531,(R (R Z6905 u10 10) u74 74),Z531,Z531⟩,(R u96 Z1561 96),(R u112 Z2477 112),Z3866⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7161 u52 52) u116 116),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u113 Z2933 113),Z4972⟩,⟨⟨Z1148,(R (R Z7337 u52 52) u116 116),Z1148,Z1148⟩,(R u112 Z2076 112),Z3249,Z5257⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z6742 u52 52) u116 116),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u89 Z1402 89),Z7781,(R u89 Z1402 89),(R u89 Z1402 89)⟩,Z2333,Z3620⟩,⟨⟨(R (R Z613 u74 74) u80 80),Z6974,(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,(R u96 Z1605 96),(R u118 (R u113 Z2708 113) 118),Z3885⟩,⟨⟨Z992,(R (R Z7208 u10 10) u74 74),Z992,Z992⟩,(R u118 Z1958 118),(R (R Z3025 u51 51) u57 57),Z5036⟩,⟨⟨Z1188,(R (R Z7387 u52 52) u116 116),Z1188,Z1188⟩,(R (R Z2162 u10 10) u34 34),Z3325,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5564,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 Z1235 96),Z7551,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2226,Z3433⟩,⟨⟨Z349,(R (R Z6823 u52 52) u116 116),Z349,Z349⟩,⟨(R u96 Z1457 96),(R (R Z7821 u52 52) u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2386 112),Z3708⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z7025 u52 52) u116 116),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2787,Z4904⟩,⟨⟨Z1076,(R (R (R (R Z7259 u10 10) u52 52) u74 74) u116 116),Z1076,Z1076⟩,Z2014,(R (R Z3130 u53 53) u57 57),Z5137⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5704,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z7608,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R u48 Z2243 48),Z3498⟩,⟨⟨Z406,(R (R Z6871 u52 52) u116 116),Z406,Z406⟩,(R u32 Z1532 32),(R u112 Z2431 112),Z3822⟩,⟨⟨(R u50 Z902 50),(R (R Z7089 u52 52) u116 116),(R u50 Z902 50),(R u50 Z902 50)⟩,Z1818,Z2838,Z4931⟩,⟨⟨Z1126,(R (R (R (R Z7281 u10 10) u52 52) u74 74) u116 116),Z1126,Z1126⟩,(R u48 Z2038 48),(R u118 Z3189 118),Z5206⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6714 u10 10) u74 74),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1380,(R (R Z7675 u52 52) u116 116),Z1380,Z1380⟩,Z2295,Z3543⟩,⟨⟨Z557,(R (R (R (R Z6911 u10 10) u52 52) u74 74) u116 116),Z557,Z557⟩,(R u32 Z1577 32),(R u113 Z2511 113),Z3871⟩,⟨⟨Z971,(R (R Z7176 u10 10) u74 74),Z971,Z971⟩,(R Z1918 u97 97),(R u113 (R u89 Z2939 89) 113),Z4992⟩,⟨⟨Z1165,Z7367,Z1165,Z1165⟩,(R (R Z2107 u33 33) u57 57),Z3257,Z5285⟩⟩,⟨⟨⟨Z308,(R (R Z6752 u10 10) u74 74),Z308,Z308⟩,⟨Z1411,(R (R Z7786 u52 52) u116 116),Z1411,Z1411⟩,(R Z2344 u77 77),Z3649⟩,⟨⟨(R u13 Z619 13),Z6980,(R u13 Z619 13),(R u13 Z619 13)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u113 Z2718 113),Z4743⟩,⟨⟨Z1021,(R (R Z7215 u10 10) u74 74),Z1021,Z1021⟩,(R u118 (R u98 Z1967 98) 118),Z3043,Z5045⟩,⟨⟨Z1192,Z7395,Z1192,Z1192⟩,(R u98 Z2170 98),Z3331,Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5397,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1198,Z7503,Z1198,Z1198⟩,Z2193,Z3341⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R (R Z6760 u10 10) u74 74),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1426 32),(R (R Z7797 u52 52) u116 116),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2352 48),Z3666⟩,⟨⟨(R u13 Z631 13),Z7008,(R u13 Z631 13),(R u13 Z631 13)⟩,(R u96 Z1649 96),(R u113 Z2726 113),Z4819⟩,⟨⟨(R Z1038 u116 116),(R (R Z7225 u10 10) u74 74),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1988,Z3049,Z5062⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1244 96),Z7566,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2231,Z3447⟩,⟨⟨Z354,Z6849,Z354,Z354⟩,⟨(R u89 Z1497 89),(R (R Z7839 u52 52) u116 116),(R u89 Z1497 89),(R u89 Z1497 89)⟩,Z2401,Z3719⟩,⟨⟨Z767,(R (R Z7039 u10 10) u74 74),Z767,Z767⟩,Z1798,(R (R Z2813 u51 51) u53 53),Z4920⟩,⟨⟨(R Z1091 u81 81),(R (R (R (R Z7266 u10 10) u52 52) u74 74) u116 116),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2020,Z3145,Z5181⟩⟩,⟨⟨⟨Z187,Z5826,Z187,Z187⟩,⟨Z1307,(R (R Z7620 u52 52) u116 116),Z1307,Z1307⟩,(R u48 Z2261 48),Z3506⟩,⟨⟨(R u65 Z447 65),Z6883,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1547 96),(R u112 Z2436 112),Z3852⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7112 u52 52) u116 116),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,Z1853,(R u118 Z2870 118),Z4940⟩,⟨⟨(R u118 Z1134 118),(R (R Z7291 u10 10) u74 74),(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u112 Z2064 112),Z3211,Z5228⟩⟩,⟨⟨⟨Z276,Z6723,Z276,Z276⟩,⟨Z1394,(R (R Z7770 u52 52) u116 116),Z1394,Z1394⟩,(R u13 Z2314 13),Z3579⟩,⟨⟨Z563,Z6920,Z563,Z563⟩,(R u32 Z1582 32),(R u113 Z2612 113),Z3876⟩,⟨⟨Z982,(R (R Z7184 u10 10) u74 74),Z982,Z982⟩,Z1924,(R Z2993 u114 114),Z5000⟩,⟨⟨Z1178,Z7374,Z1178,Z1178⟩,(R Z2131 u97 97),(R Z3262 u128 128),Z5291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5414,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1203 32),Z7508,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2205,Z3385⟩,⟨⟨Z330,Z6770,Z330,Z330⟩,⟨(R u96 Z1444 96),(R (R Z7806 u52 52) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2363 48),Z3680⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z7014,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R u118 Z2776 118),Z4862⟩,⟨⟨Z1042,(R (R Z7231 u10 10) u74 74),Z1042,Z1042⟩,Z1996,Z3081,Z5072⟩⟩,⟨⟨⟨Z153,Z5586,Z153,Z153⟩,⟨(R u89 Z1283 89),Z7577,(R u89 Z1283 89),(R u89 Z1283 89)⟩,Z2236,Z3456⟩,⟨⟨Z380,Z6855,Z380,Z380⟩,⟨Z1507,Z7850,Z1507,Z1507⟩,(R u48 Z2407 48),Z3759⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R (R (R Z7047 u10 10) u52 52) u74 74) u116 116),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,Z1808,Z2823,Z4924⟩,⟨⟨Z1096,(R (R Z7271 u10 10) u74 74),Z1096,Z1096⟩,Z2024,Z3153,Z5195⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5841,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u89 Z1338 89),Z7656,(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2275 112),Z3522⟩,⟨⟨Z519,(R (R Z6901 u10 10) u74 74),Z519,Z519⟩,(R u96 Z1558 96),(R u112 Z2472 112),Z3858⟩,⟨⟨Z941,(R (R Z7152 u52 52) u116 116),Z941,Z941⟩,Z1871,(R u113 Z2927 113),Z4960⟩,⟨⟨(R u118 Z1140 118),Z7316,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R u112 Z2071 112),(R Z3235 u64 64),Z5250⟩⟩,⟨⟨⟨Z293,Z6729,Z293,Z293⟩,⟨(R u89 Z1399 89),Z7775,(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2327,Z3615⟩,⟨⟨(R Z590 u16 16),Z6930,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u96 Z1602 96),(R u113 Z2616 113),Z3881⟩,⟨⟨(R Z986 u81 81),(R (R Z7203 u10 10) u74 74),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u98 Z1955 98),Z2999,Z5032⟩,⟨⟨Z1185,(R (R Z7384 u52 52) u116 116),Z1185,Z1185⟩,Z2136,Z3322,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5497,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u32 Z1221 32),Z7542,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2219,Z3425⟩,⟨⟨Z346,Z6802,Z346,Z346⟩,⟨(R u96 Z1451 96),Z7817,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2377 112),Z3704⟩,⟨⟨(R (R (R Z718 u74 74) u77 77) u80 80),Z7021,(R (R (R Z718 u74 74) u77 77) u80 80),(R (R (R Z718 u74 74) u77 77) u80 80)⟩,Z1765,(R u118 (R Z2783 u114 114) 118),Z4888⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R Z7237 u10 10) u74 74),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2009,Z3105,Z5114⟩⟩,⟨⟨⟨Z158,Z5686,Z158,Z158⟩,⟨(R u89 Z1292 89),Z7604,(R u89 Z1292 89),(R u89 Z1292 89)⟩,Z2240,Z3465⟩,⟨⟨(R Z403 u80 80),Z6861,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u32 Z1520 32),(R u112 Z2428 112),Z3764⟩,⟨⟨Z895,(R (R Z7052 u10 10) u74 74),Z895,Z895⟩,(R Z1814 u97 97),Z2835,Z4928⟩,⟨⟨(R Z1121 u54 54),(R (R Z7277 u10 10) u74 74),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2028,(R (R Z3179 u54 54) u64 64),Z5199⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5856,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,Z7663,Z1360,Z1360⟩,(R u112 Z2285 112),Z3530⟩,⟨⟨(R Z533 u3 3),(R (R Z6908 u10 10) u74 74),(R Z533 u3 3),(R Z533 u3 3)⟩,Z1570,(R u112 Z2478 112),Z3868⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7162 u52 52) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u113 (R u89 Z2934 89) 113),Z4973⟩,⟨⟨Z1160,Z7362,Z1160,Z1160⟩,Z2083,Z3250,Z5260⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z6748 u10 10) u74 74),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1403,(R (R Z7783 u52 52) u116 116),Z1403,Z1403⟩,Z2335,Z3644⟩,⟨⟨(R (R Z614 u74 74) u80 80),Z6975,(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,(R u96 Z1606 96),(R u118 (R u113 Z2712 113) 118),Z3886⟩,⟨⟨Z1016,(R (R (R (R Z7209 u10 10) u52 52) u74 74) u116 116),Z1016,Z1016⟩,(R u118 Z1960 118),Z3030,Z5041⟩,⟨⟨Z1189,Z7392,Z1189,Z1189⟩,(R u98 Z2164 98),Z3326,Z5338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5565,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1236 96),(R (R Z7553 u52 52) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2227,Z3434⟩,⟨⟨Z350,Z6825,Z350,Z350⟩,⟨(R u96 Z1458 96),(R (R Z7822 u52 52) u116 116),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2387 112),Z3710⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z7032,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2796,Z4907⟩,⟨⟨Z1082,(R (R Z7261 u10 10) u74 74),Z1082,Z1082⟩,Z2015,(R (R Z3131 u53 53) u57 57),Z5140⟩⟩,⟨⟨⟨Z173,Z5738,Z173,Z173⟩,⟨(R u89 (R Z1302 u81 81) 89),Z7611,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,(R u48 Z2247 48),Z3500⟩,⟨⟨(R u13 (R u1 Z417 1) 13),(R (R Z6872 u52 52) u116 116),(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,(R u32 Z1533 32),(R u112 Z2432 112),Z3823⟩,⟨⟨(R u50 Z903 50),Z7098,(R u50 Z903 50),(R u50 Z903 50)⟩,(R (R Z1844 u34 34) u52 52),Z2839,Z4932⟩,⟨⟨Z1127,(R (R (R (R Z7282 u10 10) u52 52) u74 74) u116 116),Z1127,Z1127⟩,(R u48 Z2048 48),(R u118 Z3192 118),Z5208⟩⟩,⟨⟨⟨(R Z244 u77 77),Z6715,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1385,(R (R Z7676 u52 52) u116 116),Z1385,Z1385⟩,(R u13 Z2302 13),Z3564⟩,⟨⟨Z559,(R (R Z6913 u10 10) u74 74),Z559,Z559⟩,(R u32 Z1578 32),(R u113 Z2512 113),Z3872⟩,⟨⟨Z972,(R (R Z7179 u10 10) u74 74),Z972,Z972⟩,(R Z1919 u97 97),Z2946,Z4994⟩,⟨⟨Z1167,Z7368,Z1167,Z1167⟩,(R (R Z2108 u33 33) u57 57),(R Z3258 u128 128),Z5286⟩⟩,⟨⟨⟨Z309,(R (R Z6755 u10 10) u74 74),Z309,Z309⟩,⟨Z1413,Z7791,Z1413,Z1413⟩,(R Z2345 u77 77),Z3651⟩,⟨⟨(R u13 Z624 13),Z6981,(R u13 Z624 13),(R u13 Z624 13)⟩,(R u96 Z1643 96),(R u113 Z2719 113),Z4744⟩,⟨⟨Z1023,(R (R Z7219 u10 10) u74 74),Z1023,Z1023⟩,(R u98 Z1968 98),Z3044,Z5046⟩,⟨⟨Z1193,Z7396,Z1193,Z1193⟩,(R u98 Z2176 98),Z3333,Z5364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5402,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,Z7504,Z1199,Z1199⟩,Z2198,Z3351⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R (R Z6761 u10 10) u74 74),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1430 32),Z7802,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2360 48),Z3668⟩,⟨⟨(R u13 Z634 13),Z7009,(R u13 Z634 13),(R u13 Z634 13)⟩,(R u96 Z1652 96),(R u118 Z2769 118),Z4842⟩,⟨⟨(R Z1039 u116 116),(R (R Z7226 u10 10) u74 74),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1989,Z3050,Z5065⟩⟩,⟨⟨⟨Z139,Z5575,Z139,Z139⟩,⟨(R u96 Z1245 96),Z7569,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2232,Z3449⟩,⟨⟨Z359,(R (R Z6850 u52 52) u116 116),Z359,Z359⟩,⟨(R u89 Z1499 89),(R (R Z7840 u52 52) u116 116),(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u48 Z2402 48),Z3733⟩,⟨⟨Z768,(R (R Z7041 u10 10) u74 74),Z768,Z768⟩,Z1799,Z2818,Z4921⟩,⟨⟨(R Z1093 u81 81),(R (R Z7268 u10 10) u74 74),(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z2021,Z3146,Z5192⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5827,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R (R Z1328 u10 10) u25 25),(R (R Z7622 u52 52) u116 116),(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,(R u112 Z2269 112),Z3517⟩,⟨⟨(R u89 (R u65 Z452 65) 89),(R (R Z6884 u10 10) u74 74),(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,(R u96 Z1548 96),(R u112 Z2437 112),Z3854⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z7116,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u98 Z1857 98),(R (R Z2891 u116 116) u128 128),Z4946⟩,⟨⟨(R u118 Z1137 118),(R (R Z7292 u10 10) u74 74),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u112 Z2065 112),Z3222,Z5229⟩⟩,⟨⟨⟨Z277,Z6724,Z277,Z277⟩,⟨Z1395,Z7772,Z1395,Z1395⟩,(R u13 Z2315 13),Z3589⟩,⟨⟨Z564,Z6923,Z564,Z564⟩,(R u96 Z1599 96),(R u113 Z2613 113),Z3878⟩,⟨⟨(R Z983 u81 81),(R (R Z7186 u10 10) u74 74),(R Z983 u81 81),(R Z983 u81 81)⟩,(R (R Z1950 u34 34) u54 54),(R Z2994 u114 114),Z5004⟩,⟨⟨Z1180,Z7375,Z1180,Z1180⟩,(R Z2133 u97 97),Z3319,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5417,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1206 32),Z7531,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2209,Z3388⟩,⟨⟨Z333,Z6771,Z333,Z333⟩,⟨(R u96 Z1445 96),(R (R Z7807 u52 52) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2364 48),Z3699⟩,⟨⟨(R u13 (R Z644 u5 5) 13),Z7015,(R u13 (R Z644 u5 5) 13),(R u13 (R Z644 u5 5) 13)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R u118 Z2780 118),Z4864⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R (R (R Z7232 u10 10) u52 52) u74 74) u116 116),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z2001,(R Z3101 u128 128),Z5087⟩⟩,⟨⟨⟨Z154,Z5638,Z154,Z154⟩,⟨(R u89 Z1284 89),Z7597,(R u89 Z1284 89),(R u89 Z1284 89)⟩,Z2237,Z3458⟩,⟨⟨Z383,Z6856,Z383,Z383⟩,⟨(R u89 Z1510 89),Z7851,(R u89 Z1510 89),(R u89 Z1510 89)⟩,(R u48 Z2408 48),Z3760⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z7049 u10 10) u74 74),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,Z1811,Z2827,Z4925⟩,⟨⟨Z1100,(R (R (R (R Z7272 u10 10) u52 52) u74 74) u116 116),Z1100,Z1100⟩,Z2025,Z3156,Z5196⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5842,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u89 Z1340 89),Z7658,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2279 112),Z3524⟩,⟨⟨Z522,(R (R Z6903 u10 10) u74 74),Z522,Z522⟩,(R u96 Z1559 96),(R u112 Z2473 112),Z3861⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7159 u52 52) u116 116),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z1873,(R u113 (R u89 Z2928 89) 113),Z4968⟩,⟨⟨(R u118 Z1141 118),Z7320,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R u112 Z2073 112),(R Z3236 u64 64),Z5251⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6730,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u89 Z1400 89),(R (R Z7776 u52 52) u116 116),(R u89 Z1400 89),(R u89 Z1400 89)⟩,Z2329,Z3616⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R Z6953 u52 52) u116 116),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R u96 Z1603 96),(R u113 Z2617 113),Z3882⟩,⟨⟨(R Z988 u81 81),(R (R Z7206 u10 10) u74 74),(R Z988 u81 81),(R Z988 u81 81)⟩,(R u118 (R u98 Z1956 98) 118),Z3006,Z5034⟩,⟨⟨Z1186,(R (R Z7385 u52 52) u116 116),Z1186,Z1186⟩,(R (R Z2158 u10 10) u34 34),Z3323,Z5309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5525,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1229 96),Z7545,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2223,Z3427⟩,⟨⟨Z347,(R (R Z6812 u52 52) u116 116),Z347,Z347⟩,⟨(R u96 Z1452 96),(R (R Z7819 u52 52) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2378 112),Z3706⟩,⟨⟨(R (R (R Z719 u74 74) u77 77) u80 80),(R (R Z7023 u52 52) u116 116),(R (R (R Z719 u74 74) u77 77) u80 80),(R (R (R Z719 u74 74) u77 77) u80 80)⟩,Z1770,(R u118 (R Z2785 u114 114) 118),Z4892⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z7257 u10 10) u74 74),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,Z2010,Z3109,Z5132⟩⟩,⟨⟨⟨Z161,Z5687,Z161,Z161⟩,⟨(R u89 Z1296 89),Z7605,(R u89 Z1296 89),(R u89 Z1296 89)⟩,Z2241,Z3467⟩,⟨⟨(R Z404 u80 80),Z6862,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u32 Z1522 32),(R u112 Z2429 112),Z3820⟩,⟨⟨(R u50 Z896 50),Z7056,(R u50 Z896 50),(R u50 Z896 50)⟩,(R Z1815 u97 97),Z2836,Z4929⟩,⟨⟨Z1122,(R (R (R (R Z7279 u10 10) u52 52) u74 74) u116 116),Z1122,Z1122⟩,Z2029,(R (R Z3182 u54 54) u64 64),Z5201⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5862,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R (R Z7667 u52 52) u116 116),Z1368,Z1368⟩,(R u112 Z2286 112),Z3531⟩,⟨⟨(R Z534 u3 3),(R (R Z6909 u10 10) u74 74),(R Z534 u3 3),(R Z534 u3 3)⟩,Z1572,(R u112 Z2481 112),Z3869⟩,⟨⟨Z967,(R (R Z7174 u10 10) u74 74),Z967,Z967⟩,Z1899,(R u113 Z2936 113),Z4974⟩,⟨⟨Z1161,Z7363,Z1161,Z1161⟩,Z2084,Z3251,Z5267⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6750 u10 10) u74 74),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1404,(R (R Z7784 u52 52) u116 116),Z1404,Z1404⟩,Z2338,Z3645⟩,⟨⟨(R Z616 u80 80),(R (R Z6976 u52 52) u116 116),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u96 Z1607 96),(R u118 (R u113 Z2713 113) 118),Z4734⟩,⟨⟨Z1017,(R (R Z7211 u10 10) u74 74),Z1017,Z1017⟩,(R u118 (R u98 Z1962 98) 118),Z3033,Z5042⟩,⟨⟨Z1190,Z7393,Z1190,Z1190⟩,(R u98 Z2167 98),Z3327,Z5356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5566,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1238 96),(R (R Z7555 u52 52) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2228,Z3443⟩,⟨⟨Z351,Z6827,Z351,Z351⟩,⟨Z1466,Z7827,Z1466,Z1466⟩,(R u112 Z2388 112),Z3713⟩,⟨⟨Z724,Z7033,Z724,Z724⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2797,Z4909⟩,⟨⟨Z1083,(R (R Z7263 u10 10) u74 74),Z1083,Z1083⟩,Z2016,Z3135,Z5170⟩⟩,⟨⟨⟨Z184,Z5768,Z184,Z184⟩,⟨(R u89 (R Z1304 u81 81) 89),(R (R Z7612 u52 52) u116 116),(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,(R u48 Z2249 48),Z3501⟩,⟨⟨(R u1 Z421 1),(R (R Z6873 u52 52) u116 116),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1534 32),(R u112 Z2433 112),Z3824⟩,⟨⟨(R Z904 u17 17),Z7099,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u98 Z1845 98),Z2840,Z4933⟩,⟨⟨(R u118 Z1128 118),(R (R Z7288 u10 10) u74 74),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R u48 Z2050 48),(R u118 Z3193 118),Z5220⟩⟩,⟨⟨⟨Z247,Z6718,Z247,Z247⟩,⟨(R u89 Z1388 89),(R (R Z7677 u52 52) u116 116),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u13 Z2308 13),Z3566⟩,⟨⟨Z560,(R (R Z6914 u10 10) u74 74),Z560,Z560⟩,(R u32 Z1579 32),(R u113 Z2515 113),Z3873⟩,⟨⟨Z979,(R (R Z7180 u10 10) u74 74),Z979,Z979⟩,(R Z1920 u97 97),Z2978,Z4995⟩,⟨⟨Z1173,Z7369,Z1173,Z1173⟩,(R (R Z2109 u33 33) u57 57),(R Z3259 u128 128),Z5287⟩⟩,⟨⟨⟨Z310,(R (R Z6756 u10 10) u74 74),Z310,Z310⟩,⟨(R u32 Z1414 32),Z7792,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R Z2346 u77 77),Z3658⟩,⟨⟨(R u13 Z625 13),(R (R Z7003 u52 52) u116 116),(R u13 Z625 13),(R u13 Z625 13)⟩,(R u96 Z1644 96),(R u113 Z2720 113),Z4745⟩,⟨⟨Z1027,(R (R Z7220 u10 10) u74 74),Z1027,Z1027⟩,(R u118 (R u98 Z1969 98) 118),Z3046,Z5053⟩,⟨⟨Z1194,Z7489,Z1194,Z1194⟩,(R u98 Z2179 98),Z3335,Z5390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19927 ok19927)
